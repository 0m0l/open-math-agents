import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for fixed cells with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
def Goal (e N : Nat) (c : Nat → Bool) : Prop :=
  (∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 15) * d < N ∧
    ∀ t : Fin 16, t.val ≤ (if b then 2 else 15) → c (a + t.val * d) = b) ∨ ¬ Sym e N c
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn; left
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
        exfalso; apply hn; left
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
      exfalso; apply hn; left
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
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15) :
    Need N c j d 16 (shR1 (tiles g (low N)) (15 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn; left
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
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let st16 := shR1 M (15 * d) M
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : d ≤ 15)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let st16 := shR1 M (15 * d) M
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
  have h16 : Need N c j d 16 st16 := st15_need hN hj hn hd hd'
  have hm16 : Masked N g st16 := masked_shR1 hN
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
  exact force2_ok hN hj (by omega) hm2 hmb h2 fb
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let r := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u m8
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
private def force3Bare (d r : Nat) : Nat :=
  let a := Nat.shiftRight r d
  let b := Nat.shiftRight r (Nat.mul 2 d)
  Nat.lor (Nat.lor (Nat.land a b) (Nat.shiftLeft (Nat.land r b) d))
    (Nat.shiftLeft (Nat.land r a) (Nat.mul 2 d))

private theorem force3Bare_eq (M d r : Nat) (hr : r &&& M = r) :
    force3Bare d r &&& M = force3 M d r := by
  have strip (q : Nat) : Nat.land r (Nat.land q M) = Nat.land r q := by
    change r &&& (q &&& M) = r &&& q
    calc
      _ = r &&& (M &&& q) := by rw [Nat.and_comm q M]
      _ = _ := by rw [← Nat.and_assoc, hr]
  unfold force3Bare force3 shR1 shL1
  simp only
  change ((_ ||| _) ||| _) &&& M = (_ ||| _) ||| _
  rw [Nat.and_or_distrib_right, Nat.and_or_distrib_right]
  simp only [strip]
  congr 2
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and]
  cases h : M.testBit i <;> simp [h]

private theorem force3Bare_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
    (hmr : Masked N g r) (fr : Fact N c true j r)
    (hclip : r &&& tiles g (low N) = r) :
    Fact N c false j (force3Bare d r) := by
  intro x hx h
  apply force3_sound hN hj hn hd hd' hmr fr x hx
  rw [← force3Bare_eq _ _ _ hclip]
  exact bit_and.mpr ⟨h, (tile_bit g (low_lt_512 hN) hj (by omega)).mpr (bit_low.mpr hx)⟩

def step (_e _g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land s.1 M
  let b := Nat.land (gatherAcc (fun d => force3Bare d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land s.1 M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3Bare d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3Bare_sound hN hj hn hd1 (by omega) hmr0 fr0
      (by simp [r0, M])) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance e g (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step e g (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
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
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
private def allClosed (M active : Nat) (s : Nat × Nat) : Bool :=
  Nat.beq (Nat.land (diffuse 9 (Nat.land (Nat.land s.1 s.2) M)) active) active

private theorem allClosed_sound {N g active j : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) {c : Nat → Bool} {s : Nat × Nat}
    (ha : Bit active (560 * j)) (hs : StateOk N g j c s)
    (hc : allClosed (tiles g (low N)) active s = true) : False := by
  obtain ⟨hr, hb, _, _, _, _⟩ := hs
  unfold allClosed at hc
  rw [← Nat.beq_eq.mp hc] at ha
  obtain ⟨x, hx, hxclash⟩ := (diffuse_bit 9 _ _).mp (bit_and.mp ha).1
  have hx560 : x < 560 := by norm_num at hx; omega
  obtain ⟨hxrb, hxM⟩ := bit_and.mp hxclash
  obtain ⟨hxr, hxb⟩ := bit_and.mp hxrb
  have hxN : x < N := bit_low.mp ((tile_bit g (low_lt_512 hN) hj hx560).mp hxM)
  exact Bool.noConfusion ((hr x hxN hxr).symm.trans (hb x hxN hxb))

private def activeNext (g a : Nat) : Nat := Nat.lor a (Nat.shiftLeft a (Nat.shiftLeft 560 g))

private def verifyLast (e g M active : Nat) : Nat → (Nat × Nat) → Bool
  | 0, s => allClosed M active s
  | k + 1, s =>
      if allClosed M active s then true
      else verifyLast e g M active k (step e g M s)

private theorem verifyLast_sound {N g active j : Nat} (hN : N ≤ 279)
    (hj : j < 2 ^ g) {c : Nat → Bool} (hn : ¬ Goal e N c)
    (ha : Bit active (560 * j)) (k : Nat) (s : Nat × Nat) (hs : StateOk N g j c s)
    (hc : verifyLast e g (tiles g (low N)) active k s = true) : False := by
  induction k generalizing s with
  | zero => exact allClosed_sound hN hj ha hs hc
  | succ k ih =>
    by_cases hex : allClosed (tiles g (low N)) active s = true
    · exact allClosed_sound hN hj ha hs hex
    · exact ih _ (step_sound hN hj hn hs) (by simpa only [verifyLast, hex, Bool.false_eq_true, if_false] using hc)

private def verifyLanes (e N : Nat) : List Nat → Nat → Nat → (Nat × Nat) → Bool
  | [], g, active, s => allClosed (tiles g (low N)) active s
  | [rounds], g, active, s => verifyLast e g (tiles g (low N)) active rounds s
  | rounds :: next :: rest, g, active, s =>
      let M := tiles g (low N)
      let t := advance e g M rounds s
      if allClosed M active t then true
      else verifyLanes e N (next :: rest) (g + 1) (activeNext g active) (splitLanes g M t)

private theorem verifyLanes_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool}
    (hn : ¬ Goal e N c) (schedule : List Nat) (g active j : Nat) (s : Nat × Nat)
    (hj : j < 2 ^ g) (ha : Bit active (560 * j)) (hs : StateOk N g j c s)
    (hc : verifyLanes e N schedule g active s = true) : False := by
  induction schedule generalizing g active j s with
  | nil => exact allClosed_sound hN hj ha hs hc
  | cons rounds rest ih =>
    cases rest with
    | nil => exact verifyLast_sound hN hj hn ha rounds s hs hc
    | cons next tail =>
      let t := advance e g (tiles g (low N)) rounds s
      have ht := advance_sound hN hj hn rounds s hs
      by_cases hclosed : allClosed (tiles g (low N)) active t = true
      · exact allClosed_sound hN hj ha ht hclosed
      · have ⟨j', hj', hjlt, hsp⟩ := splitLanes_sound hN hj ht ht.2.2.1 ht.2.2.2.1
          ht.2.2.2.2.1 ht.2.2.2.2.2
        refine ih (g + 1) (activeNext g active) j' _ hjlt ?_ hsp ?_
        · unfold activeNext
          rw [tiles_shift_eq]
          exact active_step hj' ha
        · simpa only [verifyLanes, t, hclosed, Bool.false_eq_true, if_false] using hc

private def rejectFast (e N g height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M := tiles g (low N)
  if Nat.ble z.size (Nat.shiftLeft 1 g) then
    verifyLanes e N [3, 2, 2, 5] g
      (Nat.land (tiles g 1) (low (Nat.mul 560 z.size)))
      (Nat.land z.red M, Nat.land z.blue M)
  else false

private theorem rejectFast_sound {N : Nat} (hN : N ≤ 279) {g height code : Nat}
    {s : Nat × Nat} (hc : rejectFast e N g height code s = true) :
    ClosedState e N s := by
  intro c hn hr hb
  unfold rejectFast at hc
  dsimp only at hc
  let z := collect (height + 1) code s
  by_cases hsize : Nat.ble z.size (Nat.shiftLeft 1 g) = true
  · simp only [show collect (Nat.add height 1) code s = z from rfl, hsize, if_true] at hc
    obtain ⟨_, j, hj, hjr, hjb⟩ := collect_cover hN (height + 1) code s hr hb
    change j < z.size at hj
    have hzg : z.size ≤ 2 ^ g := by simpa [Nat.shiftLeft_eq] using Nat.ble_eq.mp hsize
    have hjg : j < 2 ^ g := hj.trans_le hzg
    have hM := tiles_bound g (low_lt_512 hN)
    refine verifyLanes_sound hN hn _ g _ j _ hjg ?_ ?_ hc
    · apply bit_and.mpr
      refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hjg (by decide : 0 < 560)).mpr
        (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
      exact Nat.mul_lt_mul_of_pos_left hj (by decide)
    · exact ⟨fact_and_left hjr, fact_and_left hjb, masked_and_M hN, masked_and_M hN,
        land_lt_of_lt hM, land_lt_of_lt hM⟩
  · simp only [show collect (Nat.add height 1) code s = z from rfl, hsize, if_false,
      Bool.false_eq_true] at hc

lemma branch {N : Nat} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e N s := by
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


lemma k (g h c : Nat) {s : Nat × Nat}
    (hk : rejectFast e 238 g h c s = true := by decide +kernel) : ClosedState e 238 s :=
  rejectFast_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2



set_option maxHeartbeats 0 in
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000040000001210004000000000000000000000000001, 0xcd049248241000000000000000000000) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
private theorem closed0_1 : ClosedState 0 238 (0x2000000000000000000000000012100a4000000200000000000000000001, 0x400000000cd049248241000000000000000000000) :=
(br 109
(k 3 3 0xc90ca1d4b9)
(br 112
(k 2 2 0x23641ccf)
(br 77
(k 3 6 0x2e24145988d132bf8af)
(br 131
(k 2 2 0x33c5c943)
(br 161
(br 67
(k 0 0 0x0)
(k 5 20 0x5b23a528c92421cd3b2ce11c4b87b12629c2887f1322844ec4c8470aa5ac889412aa54cb928e1d4a68d1))
(br 87
(k 4 7 0x4ea4e24e9b96d28e3443a8b9)
(br 79
(k 3 3 0x2264848e925)
(k 5 11 0x6499e93ae288848a6e4948e893a72276b397e1664384891122646c52937172689470a51a22b48f))))))))

set_option maxHeartbeats 0 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000001210084000000200000000000000000001, 0x400000000cd069248241000000000000000000000) :=
(br 118
(br 103
(k 3 3 0xb30fe4c42bd27)
(br 95
(k 3 4 0x5c9550b947464939)
(br 89
(k 0 0 0x0)
(br 161
(k 2 1 0x554a7)
(br 70
(k 1 0 0x15f)
(br 83
(k 2 1 0xc94c47f)
(br 109
(k 0 0 0x0)
(br 100
(k 2 1 0x244af)
(br 151
(k 0 0 0x0)
(br 79
(k 0 0 0x0)
(br 85
(k 2 1 0x2b513)
(k 5 12 0x46c89a4e1c45947f23a4e45048927a6188329217a4b48e8632fe2842787f2be8384b498986444b9))))))))))))
(br 103
(br 89
(k 1 0 0x125)
(br 107
(k 3 5 0xad49d2525a4cc538bf)
(br 83
(k 2 1 0x82925)
(br 112
(k 2 1 0xa15e513)
(br 87
(k 4 8 0x388ad1424b49e88313a20e55967)
(br 85
(k 3 6 0x3165f9390ea27c41965)
(k 5 13 0x568a130c30c8396523c4189d1253245f8a14e4ac92131617e4889f23a4cca38812924c505)))))))
(br 141
(k 2 1 0x9c937)
(br 85
(k 1 0 0x133)
(br 95
(k 2 1 0x139274ad)
(br 78
(br 79
(k 0 0 0x0)
(br 151
(k 2 1 0x648b9)
(k 5 12 0x4949984a91113641c4454714a414c30d714ea1892ae249caf17248cb695d25a5fc46951136648b3)))
(br 175
(k 0 0 0x0)
(br 147
(k 0 0 0x0)
(br 79
(k 0 0 0x0)
(br 112
(k 4 10 0x2469b93d14a67ca68d72fe50c8991d)
(br 70
(k 3 5 0x6488714a1cc448b3)
(br 89
(k 0 0 0x0)
(br 168
(k 5 15 0x579925fc8e8991d4264bd12a4142a88914a34429c8898615e38913)
(k 5 15 0x12f50cb926e1a2c197129a649770964ec898a551c50cd70d117a4786b91215461871))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000000001210004880000200000000000000000001, 0x400000000cd0c9248241000000000000000000000) :=
(br 106
(k 5 12 0x12747cad2561fc62895a42604bc895a9249449d330914b42b511)
(br 163
(k 3 2 0x4b4c924c47c9d)
(k 5 14 0x5348993a186a9836d3d47c29292a6224e478bf10713aa092d1960a0a4e47a7223e8e856a222ae4452b)))

set_option maxHeartbeats 0 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000000001210004800000200000000000000000001, 0x400000000cd0c92c8241000000000000000000000) :=
(br 143
(br 106
(br 72
(k 3 3 0xb911a256238bf)
(br 73
(k 3 3 0x15a2fc908c5)
(br 67
(k 3 3 0xb919215a618b3)
(k 5 13 0x24a6595a2fc3d83b24e0f62d896a562e6614db0c315b49c6d92d2569083f8bf50c2248d121121554c5))))
(br 70
(k 2 1 0x22c9f)
(br 92
(k 5 13 0x568990e2266b58b5b160ea438a3a6e042d386da4a48c57cc324e28e89907)
(k 5 14 0xc920e5aca38db0ce1944392d0c510724c9598650c48ccb09318632c1d8db132154289022cc50cbf))))
(br 89
(k 0 0 0x0)
(br 95
(k 4 11 0x13719224cb590727a474c51222e440863)
(br 98
(br 87
(k 4 6 0x27d11256a392715541c8e93d)
(br 97
(br 136
(k 0 0 0x0)
(br 142
(k 1 0 0xb9)
(br 73
(k 1 0 0x12b)
(br 29
(k 3 2 0x12326426525)
(k 5 9 0x1aa47847a6e4ccbb92b0d50beab69b93d256af8ad8919aa44c9c93e2924c49e87551c54d07)))))
(k 5 14 0x9190736cb916523a4f8af9920424e9131262547088d0f213e478d5)))
(br 101
(k 0 0 0x0)
(br 106
(k 3 4 0x12326d2530c938b9)
(br 79
(k 3 2 0x2749330c554b9)
(k 5 17 0x6193a3f8ad0e218c4c85f0a7222a894715f48c51c4e95e1864489ea8613a4388d1073842bc93))))))))

set_option maxHeartbeats 0 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000000001a10004080000200000000000000000001, 0x400000000cd0c9a48241000000000000000000000) :=
(br 150
(k 0 0 0x0)
(br 98
(br 71
(k 4 13 0xac953276494a593325e6446d8a724244446873)
(k 5 18 0x11d2ba4cd810f21949e8c90fe24c5388e95e236468bd18127430c9e9324443252507922227473))
(br 112
(k 2 1 0xaf8ad)
(br 168
(k 2 2 0x1861d565)
(br 178
(k 4 5 0x13a2bc9c91d09132449cbd)
(br 95
(k 2 1 0x30d3d)
(br 73
(k 0 0 0x0)
(br 40
(k 3 3 0xc917a92941)
(br 50
(k 3 3 0x1814946889d)
(br 94
(k 2 2 0x23448927)
(br 101
(k 0 0 0x0)
(br 182
(k 1 0 0xad)
(br 146
(k 5 19 0x284408db2220ecbf98b23a66c4f967127324444ad0ad5e420d8514e10227c3991b1c647d893021024787f)
(k 2 1 0x478af))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000000801210004080000200000000000000000001, 0x400000008cd0c9a48241000000000000000000000) :=
(br 133
(k 5 15 0x448ce408d50a22e24bc5d2ca25eac92224e4f833afe29c564870e34f42ad2b2a624a648db)
(br 147
(br 71
(k 4 9 0xc32b4bf16617c388c51c629c46953)
(br 142
(k 1 0 0xe3)
(br 97
(k 3 2 0x1562fc14cd5)
(br 104
(k 4 5 0x959226a848aa61aca3865)
(k 5 11 0xbd1ac4588d2e6578830992fc6d8569020572265795628ea984c51b28238cc9)))))
(br 106
(k 5 16 0x89122274568991da12c908812fe4aca38af08e30c4392d)
(br 67
(k 2 2 0x494a8905)
(br 83
(k 3 3 0x23611c9297b)
(br 70
(k 4 6 0x48a3654c71839a4a2bc2bd47)
(k 5 16 0xc52748d95e112568c917a2846888f07257c2bd530aa204314568a3aa66181864b98a5584f8ad13a26491)))))))

set_option maxHeartbeats 0 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000000008001210004080000200000000000000000001, 0x400008008cd0c9a48241000000000000000000000) :=
(br 137
(br 67
(k 3 4 0xbc8b304756c4192b)
(br 100
(k 1 0 0x125)
(k 5 12 0x10538c6a881564504ad2ba2ba8889c881166a6870a5e0471755309ea567685e82d9862b5470910bf30c97)))
(br 49
(k 5 12 0x4e4c329c188bf14217e4798b1c22bc5e898a361212fcd5)
(br 149
(br 113
(k 3 5 0x3a91d27a494a08b3)
(k 5 16 0x15668a4a62c525112a251ca08ed23a0d6828238421568d83c91b29c2ac8d8c52fc968618af10e314d5))
(br 142
(k 2 1 0x4f4e3)
(br 79
(k 2 1 0x47931)
(br 163
(k 2 1 0x38d31)
(br 60
(k 4 9 0xb657c448bf1326153912235426565)
(k 5 13 0x11e56c4c8971021325f84089d2cc2bcc913b66c328929562726a864868a72718929391aa31549))))))))

set_option maxHeartbeats 0 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000000001210004080000200000000000000000001, 0x400088008cd0c9a48241000000000000000000000) :=
(br 63
(br 113
(k 0 0 0x0)
(br 89
(k 1 0 0xbf)
(k 5 21 0x1d43293d2424949887317a27d1311b25cad92b0cb21c4946b2ae2ae5f8999aa54c11cab09d20c1cc8f)))
(br 163
(br 106
(k 2 2 0x2bc7092d)
(br 150
(k 0 0 0x0)
(br 94
(k 1 0 0x8f)
(k 5 14 0xa5a369c9412428989711b21cbc818a89a3661871a7a4c4478810e126223c384c32b430c30d1b15431465))))
(br 95
(k 4 8 0x4949e892ac24b48e8a722618a7691b)
(br 137
(k 4 9 0x11a0bcc511e4b89d12218a7086292559c6a933)
(k 5 12 0x12b42c4695a4e48e89109146c52caf15627a7095325a13332cd5)))))

set_option maxHeartbeats 0 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000000001210004000800202000000000000000001, 0x400000000cd0c9ac8241000000000000000000000) :=
(k 5 20 0x46cc527a6183f2ee2e45e8618fe122b68ad20a4441fcd52f61868586311a50c978ab)

set_option maxHeartbeats 0 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000000001210024000800200000000000000000001, 0x400000000cd0c9ac8241002000000000000000000) :=
(br 147
(k 3 2 0x48a765dcab)
(br 142
(k 0 0 0x0)
(br 83
(k 0 0 0x0)
(br 35
(k 1 0 0xaf)
(br 87
(k 1 0 0x137)
(k 5 14 0x15605327d772761b4a49712aa2650b1431ccb6a6e1fc26e52852a2259c338793143429d8732e42ad13))))))

set_option maxHeartbeats 0 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000000000001210004000800280000000000000000001, 0x400000000cd0e9ac8241002000000000000000000) :=
(br 70
(k 0 0 0x0)
(br 151
(k 1 0 0x63)
(br 161
(k 1 0 0x15f)
(br 155
(br 57
(k 1 0 0xc5)
(br 133
(k 4 11 0xc35648f92314a524a0969222544938c5)
(k 5 16 0x2898a1c4658bd132444648cb93a204568448f218a1c8cb8be2e496863)))
(k 5 11 0x1572b6524d52569385724618c0c649d8b41c8593b0c50c541c3c94b2264c561)))))

set_option maxHeartbeats 0 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000000001210004000800200000000000000000001, 0x400000000cd0e9ac8241082000000000000000000) :=
(br 70
(k 0 0 0x0)
(br 133
(br 65
(k 1 0 0x11b)
(br 85
(k 4 7 0x9294b2222be95895a7646cc592f)
(br 86
(k 5 14 0x137494529752d646c24a318fe1aa5e840a3e1225389b86732c4dd1130c4b92f)
(br 72
(k 4 8 0x15557cc9172274264d520a4bcb88bd)
(br 184
(k 2 2 0x2224bc99)
(k 5 15 0x2c224a25aaa8472649195d296629491515e418d3111132c4ad8b30ca1852a5e1928f88f0c31162f51b))))))
(br 161
(k 0 0 0x0)
(br 151
(k 3 3 0x7f47c538c9)
(br 97
(br 49
(k 4 8 0x24eaf9312aa1da1f8572965dc11cd5)
(br 143
(br 142
(k 2 1 0x488b9)
(br 72
(k 4 8 0x505271925549289709d414918a7)
(k 5 12 0x7f4dc458810c510249cab0d54ac5389d24a2ae838929722ba292958c946c20e238458ee29cad)))
(br 118
(k 3 6 0x1944a8c53161e43f8d5)
(br 64
(k 1 0 0x127)
(k 5 11 0x5691d27241d1348d372220f22229da0e0ce929312422421781e4a4a564c57113b2968e829495324c5)))))
(k 2 2 0xae1fd1f))))))

set_option maxHeartbeats 0 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000000001a10024000000200000000000000000001, 0x400000000cd0c9ac8a41000000000000000000000) :=
(br 101
(k 0 0 0x0)
(br 83
(k 0 0 0x0)
(br 87
(k 4 11 0x4cd4727215627d3b15a4b4cc94d2822444c887)
(k 5 13 0x1431426d9922344b54713231439a3e4ec2946491325a5545688d0f24f84f9c226c2948f))))

set_option maxHeartbeats 0 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000200001a10004000000200000000000000000001, 0x400000000cd0e9ac8a41000000000000000000000) :=
(br 151
(k 1 0 0xab)
(br 161
(k 0 0 0x0)
(br 125
(k 0 0 0x0)
(br 63
(k 0 0 0x0)
(br 70
(k 0 0 0x0)
(br 77
(k 0 0 0x0)
(k 5 15 0x27c5688f24a54c689551254ac60cc928e4ec32ca717a3364989293d2265fc9584b93e5544793b28e6292d)))))))

set_option maxHeartbeats 0 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000000001a10004100000200000000000000000001, 0x402000000cd0e9ac8a41000000000000000000000) :=
(k 5 17 0x5651f0be619551922b42e49d15e1566593b17a24cb68a3a8618c7088d)

set_option maxHeartbeats 0 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000080001a10004000000200000000000000000001, 0x402000000cd0e9bc8a41000000000000000000000) :=
(k 4 7 0x2bca988f0529965586315a1565e995)

set_option maxHeartbeats 0 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000000001a10004000000200008000000000000001, 0x402800000cd0e9bc8a41000000000000000000000) :=
(k 4 8 0x5e8ab2944798a4dc498fb0af29c4e8b9)

set_option maxHeartbeats 0 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000000001a10004000000200000000000000000001, 0x402800000cd0e9bc8a41000008000000000000000) :=
(br 94
(k 5 16 0x1947089f23e4948f1562e49191d11629c1e4af1f63244c89f0f66289389f18ca188d)
(br 87
(k 5 15 0x2ee2849394713e3b4649231d43d893095144a584713a26e4ecab13e324c525a26c468b9)
(br 83
(k 4 14 0x4991e6287b10e2b58f2865fc4c8b919226c468cb)
(br 86
(k 4 13 0x23cc3112494c287725a50c4689726e2ac4e8e1)
(br 73
(k 4 9 0x2767da7a618a69da2a64b8990c6234438ab)
(br 92
(k 5 12 0x8f19c30c751062448e8c92fe11e4388885923a4b4a09490c64f8fb18147c31543)
(br 71
(br 125
(k 0 0 0x0)
(br 45
(k 0 0 0x0)
(br 65
(k 0 0 0x0)
(br 78
(k 2 2 0x2945088d)
(k 5 14 0x1449c955067284c526e49c4d85594a3a876922234244630ed21c2c85546d94325a1e4489123b49f)))))
(br 158
(k 3 3 0x15ccb47c3595b)
(br 125
(k 4 11 0x2726198a2846487b27651c314db0c613c31497)
(br 59
(k 4 8 0x4dca398a27427cdb10e18c4d92d)
(br 80
(k 1 0 0x11f)
(br 45
(k 5 17 0x13a2acc535e5fc658871221e4469270c647c27ca528620c4d953)
(br 67
(k 2 1 0x30ced)
(k 5 21 0x2ac2aa51c892724f9862643089b0e61e430c9511a628810c547c2944f2a618c3d8629b624a47c9d))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000000000801210004000020200000000000000000001, 0x400000008cd0c9ac8a41000000000000000000000) :=
(k 4 7 0x19642c5787713a29c8d8b9)

set_option maxHeartbeats 0 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000000801210004000000208000000000000000001, 0x400000008cd0c9ac8a61000000000000000000000) :=
(br 141
(k 0 0 0x0)
(br 169
(k 0 0 0x0)
(br 70
(k 0 0 0x0)
(k 5 16 0x14a9b8539864ac4088f172196314d50c538ca386595a1aa4983b0c53ec9782f49f10223ca38b950c35527))))

set_option maxHeartbeats 0 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000000801210004000000200400000000000000001, 0x400000008cd0c9ac8a61008000000000000000000) :=
(k 3 4 0x578ab1f6628c9)

set_option maxHeartbeats 0 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000020000801210004000000200000000000000000001, 0x400000008cd0c9ac8a61008400000000000000000) :=
(k 5 17 0x2be6293e5c8e238c5089111e1eca38932b427c244cb324cf96b09f49c688730872f4a9913)

set_option maxHeartbeats 0 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000000801210004000008200000000000000000001, 0x600000008cd0c9ac8a61008400000000000000000) :=
(br 51
(k 5 17 0x1e48711223c488831561965085d1372543249d14a29c4c87b1261c6628bd)
(br 73
(k 4 9 0x52c4792b25e1ac559870c538c7d8a7)
(br 194
(k 4 12 0x12b57d3715a354b59531224b44e8770c538c938bd)
(br 101
(k 4 6 0x15a34421c8914e2447192d)
(br 151
(k 2 1 0x648d1)
(br 113
(k 3 3 0x87344b5951)
(br 86
(k 2 1 0x23cd5)
(br 125
(k 4 5 0x2463245e8a50cba6eac8b9)
(br 150
(k 2 1 0x928d5)
(br 92
(k 1 0 0x91)
(br 40
(k 4 10 0x244891064ac8e93d27234427cbd0c326436cc9)
(k 5 12 0x89354c5142274a68324d55444885592b49c4c839a3661823cc321c494a7))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000000801210004000000200000000000000000001, 0x600000008cd0c9ac8a69008400000000000000000) :=
(br 51
(k 5 12 0x13e399c62e43f8bd25e1c66a8d117766421c8f0cb44c8d927)
(br 147
(k 5 13 0x6d9aa1aa7d9a91374949591d2562b45e8c5354988a11a29c98b2a646cc28e3)
(br 106
(br 72
(k 0 0 0x0)
(br 113
(k 1 0 0xa5)
(br 149
(k 1 0 0x121)
(br 194
(k 1 0 0xcb)
(br 195
(k 1 0 0x51)
(br 39
(k 2 1 0x3f8ad)
(br 94
(k 0 0 0x0)
(br 40
(k 3 5 0x32455aa220490865)
(k 5 18 0x2b4c92420e47689d0ea24c2587911e6185f0e61dc2d87b07f2ac1fcdb07715621c57)))))))))
(br 150
(k 4 7 0x14e30c4392b28e38ca696b)
(br 73
(k 4 8 0x6494e4e47189d24653455887)
(br 92
(k 1 0 0x125)
(br 141
(k 1 0 0xc3)
(br 169
(k 0 0 0x0)
(br 29
(k 0 0 0x0)
(k 5 19 0x2943f89515651cd489910e534294cb1424f4958859a22b23449e93a14ac28ab9b61567181cccb2f427cad))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000000001210004000000200000000000000000001, 0x400008008cd0c9ac8a41000000000000000000000) :=
(br 79
(k 5 13 0xb09130ee51c438ad09b98a61496a66354648b912620c598cb)
(br 89
(k 2 2 0x14a9387b)
(br 113
(k 2 2 0x35462887)
(br 73
(k 0 0 0x0)
(br 75
(k 1 0 0xc3)
(br 133
(k 1 0 0x8f)
(br 171
(k 3 3 0x619370be0fb63c8f)
(br 151
(k 3 3 0x12527a314af)
(br 47
(k 1 0 0xaf)
(br 106
(k 1 0 0xed)
(br 161
(k 0 0 0x0)
(br 156
(k 5 19 0x2a64b4b298623caf2b64448e94129a5ac44d4705646b314ab12b4ec9189b90e192cf9af1371f64b55f)
(br 71
(k 3 6 0x3ec5596514a3148d911)
(k 5 16 0x26e20c70896a560cc5fd3715a4748d91349446d4710626c192629f6186a68619da2e4af))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000000000001210004004000000000040000000000001, 0x400000000cd049248241200000000000000000000) :=
(br 95
(k 2 2 0x1e46b889)
(br 101
(br 113
(k 0 0 0x0)
(br 106
(k 1 0 0x71)
(br 40
(k 0 0 0x0)
(br 103
(k 3 5 0x4949f14e1e439867)
(k 5 18 0x1254dc732aab69af04a0ec2ac6711620c6b97d09b9565f52b14e1563d8710ab32445d1b0c91e42ac8f)))))
(br 100
(k 3 3 0x41d1b4446a8cf)
(br 136
(k 4 9 0x3899e3d85113a23c468289ae2f46a893)
(br 107
(k 4 8 0x149255551122845e9311214f4928cf)
(br 125
(k 4 8 0x7b2b257c7193b25e48c5c883)
(br 151
(k 1 0 0xa7)
(br 79
(k 3 2 0x8949438467)
(br 92
(k 1 0 0xcf)
(br 65
(k 1 0 0x11b)
(br 170
(k 4 7 0x1070f61449591f1aa1263888d)
(k 5 14 0x12522e2f43a8be91e2345589e9c648d072360f6828958e128e6a8718cf5c4354ed))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000000001610004000000000000040000000000001, 0x400000000cd04924c241200000000000000000000) :=
(br 101
(k 4 9 0xb592e678db0ad48c6b86322e29c6489b)
(br 77
(k 1 0 0xbf)
(br 113
(k 4 9 0x1269e97e2243f8a113d2742fc8d0ad3449b925)
(br 95
(k 5 15 0x3163544986311a36c8e8d72423249893b26e58497939)
(br 151
(k 4 8 0x19e2b4709471aa2b44e8731564ac448a733c93)
(br 70
(k 2 1 0x1eccf)
(br 107
(k 3 2 0x648932b4cf)
(br 94
(k 4 8 0x11f24e46c498fb28e324488cf)
(br 103
(k 4 9 0x9e91b3ec4e88f9aa4948b9272b4558a7)
(k 5 17 0x6a89911b274530be2843386b2b4c313b29c46cfb29e4c4495372c24e48b893a7a23673947))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000000001210004400000000000040000000000001, 0x400000004cd04924c241200000000000000000000) :=
(br 168
(k 5 17 0x47c919612f235c9d88fa42524ed1c618ca993b11a2acac8d74dc4ed2b1363843b51124e274978cf)
(br 182
(k 4 11 0x49c718cb12626c68a5a2e45e89399e1fc36c8d)
(br 73
(k 2 2 0x292708bd)
(br 170
(k 5 18 0x1da484a387110613c3d93b11618c9692b1224fc4dabe41c71917)
(br 70
(k 2 1 0xcf2fc9d)
(br 77
(k 2 1 0x9689d)
(k 5 18 0x95a3e1dc3187691e15667873106106708bd17222c384e31920ed30cbf09932c4b4db0cf35c38579)))))))

set_option maxHeartbeats 0 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000000001210004000000000000040000000000001, 0x400000004cd04964c241200000000000000000000) :=
(br 118
(k 5 17 0x32c6788f11a46c9b8910cb5544c8872a21149c8c913a2fc5e965)
(br 146
(br 113
(k 3 2 0x12744449cd1)
(br 95
(k 3 6 0x1ae9389b1962b49191b)
(br 101
(k 2 1 0x8f89b)
(br 77
(k 1 0 0x159)
(br 103
(k 5 12 0x4446da4e3393b3165ac57d590e654c8d8228ba1b64692d)
(k 5 9 0x362475592d615a4ea4e2a64452d2462346c4d707f11b49cdb))))))
(br 77
(k 3 3 0x14e2f4498e3)
(br 70
(k 4 10 0x2f46785d1324dc229551921c44e8bf)
(br 150
(k 4 11 0xbd19257c679335d42296520e32c9b955)
(br 34
(k 3 4 0x9d1723245e8ad)
(br 78
(k 2 2 0x12a57d65)
(br 170
(k 4 7 0x9313732a4a8e32e24ed1b15a27c648b92a65655f)
(br 56
(k 2 1 0xda893)
(br 100
(k 0 0 0x0)
(br 155
(k 0 0 0x0)
(br 144
(k 3 4 0x5d456a7a2e475)
(k 5 13 0x991fc43a3e7098635c5f98b19e5f4658438ba99e8d8439560fe264b90284e111e3a89914132ce3)))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000040001210004000000001000000000000000001, 0x400000000cd049248241200000040000000000000) :=
(br 103
(k 5 15 0x384978b32623ec8890727a1ac2e843b321c2718db06b2ac1c8cb)
(br 175
(k 3 4 0x769271861966d8e1)
(br 146
(k 4 10 0x14d2a69393b0ab38c6b92325e39c998cb)
(br 92
(k 2 1 0x754c527)
(br 118
(k 4 13 0x619372624449e8bd2aa52c4c92f16636c738cb)
(k 5 14 0x444838991aa5f88898654c6b86328e4cc30c539921aa7085597a23e38ccb))))))

set_option maxHeartbeats 0 in
private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000000000001210004000000041000000000000000001, 0x400400000cd049248241200000040000000000000) :=
(br 95
(k 4 6 0xad41438d25222354a589b)
(br 74
(k 4 11 0x1471aa48c51cdb20a3ec558831364ac718d7)
(br 130
(k 5 13 0x16b2b4449471ae4bc33d1b13e1dc6d8619aa2e44d8c9)
(br 92
(k 4 9 0x2be928d7262504b68db2a224a93907)
(br 89
(k 2 2 0x24a3c8d1)
(br 79
(k 1 0 0xcf)
(br 82
(k 2 1 0x648ed)
(br 109
(k 2 1 0x9392f)
(br 107
(k 1 0 0xcf)
(br 58
(k 4 11 0x12730c388ab24609c7089b1da3ec438e3)
(k 5 14 0x1ceaca4e47923354c32da33c3548312624a468e10ee2467d8898d138c0a89b)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_32 : ClosedState 0 238 (0x200000000040000000000000001210004000000001000000000040000001, 0x400400000cd049248241240000040000000000000) :=
(br 182
(k 3 5 0x46d052aa3b4658e1)
(br 118
(k 3 3 0x151554a6965)
(br 92
(k 4 9 0x11155457d251124f4478bf1274145684d)
(br 141
(br 83
(k 1 0 0x127)
(br 49
(k 4 14 0xd64949b893664bc94928e674b388f2a24c4aa811)
(k 5 14 0x2a23f9271c6618e325e56c648a517aa09112622d2929471272ca678494cf47447ce1)))
(br 175
(k 5 13 0x125264c3354a98c924a1565f8d707f32c9786b12733d1f0ad18c2ace1)
(br 56
(k 4 5 0xd52ca1aa8287191e55455493)
(br 103
(k 1 0 0x127)
(br 146
(k 2 2 0x1866a8bf)
(br 83
(k 3 2 0x9ca4ecc907)
(k 5 11 0x709c648c8b91125e1c22543a95623c1c6a691d2224bd27093b324484f4414d528e0fc838fe9b863))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_33 : ClosedState 0 238 (0x200000000040000000000000001210004000000001000000000000000001, 0x400400000cd049248241240000040000040000000) :=
(br 18
(br 106
(br 112
(k 1 0 0x105)
(k 5 12 0x11f29a4148b9270a61ec5592b20e8f9860fe4456719e24e928898db17e49c4589535c4d82544d8b9504ed))
(br 74
(k 2 2 0x4bc56871)
(br 130
(k 5 15 0x264389372fa594aa9592624f43454d192284928a8af6126998ab)
(br 92
(k 4 9 0x24e3a95f4946d8ed17e1345e8ad)
(br 178
(k 4 7 0xe32a651cbe84da363845f951)
(k 5 13 0x1991f6838cb17a8f88d9262b4be82b94e236678be951236718979365b446ce1))))))
(br 51
(br 92
(k 1 0 0x8d)
(k 5 15 0x3f8bf0d621c3b8891c64f43884392a0c238c1d15a0ae38c4d0470a22343509506a2946a91e20a254ab))
(br 33
(br 26
(k 2 1 0x26861)
(k 5 12 0x1744787124a26e528ad11a1da1ec1dc953548392a184208590a22b4469250742947189a14a558b9))
(k 5 18 0xba23d0524a1c4a0955222264658ed15657ca511a1da6a8ad08d0a51843511717e32c5e92a1264949b))))

set_option maxHeartbeats 0 in
private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000000001210004000000001000000000000000001, 0x400000000400400000cd049248241240000040000000000000) :=
(br 210
(br 18
(br 113
(k 5 13 0x24a51cbf90533c6a8839c21c2b587096626c659510bf25432ca5)
(br 83
(k 2 1 0x5c907)
(k 5 10 0xed414cf2aa354175250ed26c30d370769aa65833c7107f11a49cd52622a265a3e12a2e4890499aa33ce1)))
(br 92
(k 3 5 0x554d524a2fc828ad)
(br 118
(k 3 4 0x1aaaa96512717a52931)
(br 204
(k 5 11 0x47d3915a5e48891d1122944dcc323c5e92f132444678d549c498e1)
(br 103
(k 3 3 0x1250b46a905)
(br 106
(k 4 8 0x155292494d09110c61c482893)
(k 5 16 0x14e38c9785a41c888719960d2a68c917a474b28389564941a85392f05a3a893)))))))
(br 49
(k 5 11 0x711aa4dc4385699ea88e1414354c909a2f47687194a14e4a925)
(br 189
(k 4 8 0x1072ac2551125e2e4828b29aa4c43ed25)
(br 153
(k 5 11 0x11f23c4f4e31653845591d1112e48292f12f1b644cd50a53b44dd25)
(k 5 14 0xbf4f45688d9964dc979312728f88da8e15a2649e8bd33c2b5550478e30aed88b929c768b295535447d25)))))

set_option maxHeartbeats 0 in
private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000000001001210004000000040000000000000000001, 0x400000000cd049248241201000040000000000000) :=
(br 150
(k 2 1 0x708b9)
(br 118
(k 1 0 0x195)
(br 182
(k 1 0 0xc5)
(br 130
(k 5 8 0x3549898629d330ad23c2fd1b1c6262a386aa5630a2e541)
(k 5 16 0x24e928d712624e6a8db14723c718b312526c354bf12a20e354648d73145346aaa227a5c86494746c314e1)))))

set_option maxHeartbeats 0 in
private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000000001001210004000100000000000000000000001, 0x400000000cd049248241241000040000000000000) :=
(k 5 12 0x9a4693d04d3148b8314710c2228a71052243a82518d28496893)

set_option maxHeartbeats 0 in
private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000000001001210004000000000000000000000000001, 0x400000000cd049248341241000040000000000000) :=
(br 60
(br 150
(k 2 1 0x568c9)
(br 186
(br 141
(k 4 6 0x23e33c9d9311055b4708ed)
(br 152
(k 2 1 0x9292f)
(br 149
(k 2 2 0x2aa6a907)
(br 166
(k 4 9 0xcf614448bd4cc9796d0cf4f4a38a1)
(br 113
(k 3 3 0x27ccf51c9d91d)
(k 5 18 0x61a7a45cc523e2cc7d94f13335c6d96d554928839ce2fc9d892a221aa97883a3a1aa678ed))))))
(br 113
(k 2 1 0x628cb)
(k 5 10 0x3aa5661aa6529250ed324b68bd0399da20a6795a18a508388cb2244145456d2aa49432c3d98a3851b))))
(br 150
(k 3 5 0x3848917e1c4508c9)
(br 186
(br 106
(k 2 1 0x14d3848d)
(br 113
(k 3 2 0x18a564234a1)
(br 71
(k 4 9 0xe130c224bd1662fc568ab19615641893)
(br 136
(k 4 11 0x6198a254679250a25645f8bd12627a52831)
(br 112
(k 4 12 0x559121842b893276254a691b2b251c18955)
(br 146
(k 3 5 0x554aca9e4f49d927)
(br 85
(k 3 3 0x9f1ec4a871)
(br 190
(k 1 0 0x11b)
(k 5 13 0x15a294738db2764744925e4ec125052628d83893649c2aa8398a0e24a8648ae136314cb08ba36614a1)))))))))
(br 71
(k 1 0 0xa1)
(br 198
(br 56
(k 5 17 0x614a69424943a9510a25644b89b13e2fc188a51263544a8ad)
(br 86
(k 1 0 0xc9)
(k 5 16 0x11a134aa9171866288d111294928bf184284e306211a6a8629c21052246497a0f62f4508ea0ea35c95)))
(k 0 0 0x0))))))

set_option maxHeartbeats 0 in
private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000000200001210004000000000000000001000000001, 0x400010000cd049248241201000040000000000000) :=
(br 186
(br 113
(k 5 13 0x1b6344259aa5689514a5644788399629c4c89b1c2112a692d)
(br 89
(k 4 10 0x1da2b4529171c23141e49514e1ac4789b)
(br 112
(k 2 1 0x8f8c5)
(br 77
(k 1 0 0x99)
(br 92
(k 4 6 0x11120e3a8d508d2ac62899)
(br 71
(k 4 5 0x2a6344534bd13232c2b561)
(k 5 13 0x1a2558d531e33c354ad0c55f476862ac211235c4faf214a35c6799215a4c84c88949c1fca7)))))))
(br 77
(k 3 6 0x1aa4e8e318a27c598bd)
(br 56
(k 5 15 0xf4952246894720a36c9d09a114568691aa1665284e91a31a234359920b23c92d)
(br 60
(k 5 19 0x1aa4b45993923a4946495520a4c41fc8f09a1744ac9695a22449ca511a3145e8cb)
(br 30
(br 100
(k 1 0 0x7b)
(br 150
(k 1 0 0xd5)
(br 52
(k 2 2 0x38456841)
(br 92
(k 3 3 0x1322f4558db)
(br 49
(k 3 4 0x8f10635c538cf)
(k 5 10 0xd711e32c5985d1121866881cc992b41d44c94a08f2244c97a06132c225071ae33c988d5222494c5))))))
(br 106
(k 3 5 0x898db0ea20c4e895)
(br 150
(k 0 0 0x0)
(br 86
(k 3 6 0x27c688bd14a30c6488d)
(k 5 14 0x49525274448d10ea504a8836c9d4f476888a3a20eaa8cb13d38432c47a0a19626495)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000000200001210004000000040000000000000000001, 0x400010000cd049248241201000040001000000000) :=
(br 63
(br 118
(k 1 0 0xc3)
(br 146
(k 5 11 0xc31924ac418b31c633c30c331ae29c4d8a78a71ae23cdb)
(k 5 15 0x5c93127a20c6b9111a23243556516541c30c6b0c32545283d98a29c41d2b)))
(br 100
(k 3 3 0x11a3145689b)
(br 92
(k 3 3 0x938db12535c1acc5)
(br 109
(k 2 1 0x67947)
(br 107
(k 2 1 0x2cccf)
(br 77
(k 0 0 0x0)
(br 53
(k 4 13 0x30cb28e2384b095f24a3142988311e4bc7d8e3)
(br 104
(k 3 5 0x4a9130f62ac96951)
(k 5 14 0x1e46293d25a4941c5110c30cc4688325e38c1e48283c9aa27a6292d033494cf0832ac384629f61074ac95)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_40 : ClosedState 0 238 (0x200000000000000000000200001210004000000000000000000000000001, 0x400010000cd049248241241000040001000000000) :=
(br 155
(br 113
(k 1 0 0xe7)
(br 9
(k 1 0 0x9b)
(br 150
(k 1 0 0x9b)
(br 198
(k 4 11 0x314769251f614a3a82520e51c5c8c911335c41ce7)
(k 5 11 0x889070734943d1ae32cea89f1fc0f4d50c35345c89b1561a54f4ed)))))
(br 60
(br 147
(k 5 14 0x1ac5986328e474958835d47389b1c636c0fe7199e0f6228c9)
(br 186
(br 149
(k 2 1 0x1fd1f)
(br 113
(k 2 2 0x314538b3)
(br 115
(k 1 0 0x8f)
(br 112
(k 2 1 0x10747cd5)
(k 5 9 0x710d533d0719e4c54d0398e2584c314e26c26c5451f2cc41c928cb2623b4899920d547c354cf14e32c57)))))
(k 5 10 0x14925a4e48992518a2a2718e10e63245e9252be314250fe04a494719aaa988f)))
(br 150
(k 2 2 0x32c838a5)
(br 100
(k 3 2 0x4d9423f88d)
(br 89
(k 2 1 0x6a8e3)
(br 107
(k 3 3 0x2f2284628bd)
(br 149
(k 4 6 0x2ac6797720a2344a824cab1aa38d8f)
(br 106
(k 4 4 0x4c9069c8e117220a55547)
(k 5 10 0x508fe0fe6588d095314495790950ab1fc4ca3a04a4188888e9325e86797220e44547)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_41 : ClosedState 0 238 (0x200000000000000000000000001210004000000040008000000000000001, 0x402010000cd049248241201000040000000000000) :=
(br 118
(k 1 0 0xd5)
(br 189
(k 5 11 0x4948992b14b41c8f892a5e45c7092314d14236d05092a0a6a8a093d1074ac988c511e51c4f52f22238d27)
(br 168
(k 5 17 0x8d92714e564b69372562945f8c528e524988c91a244491965)
(k 5 11 0x28e4f447d4d22627e9289fa222369188fa5e2369898d67c67c8f93d2624ad65))))

set_option maxHeartbeats 0 in
private theorem closed0_42 : ClosedState 0 238 (0x200000000000000000000000001210004000000000009000000000000001, 0x402010000cd049248241241000040000000000000) :=
(br 94
(k 4 8 0x1ce3151b1513b46b8cf26e19e6a931)
(br 149
(k 4 6 0xa3a3e33c7184a31483923)
(br 186
(br 189
(k 5 11 0x24649c6a97f0ed4bc38d310cb53423ca71ae474a38c9)
(k 5 13 0x1052262fc6b9591492aa3156924620a48d1f36223e9e8aaa3a236988b48e738c5a525))
(k 5 8 0xa495119e11292892a3a24a718bda6219e45ca392f01a54d3d14718a294a7))))

set_option maxHeartbeats 0 in
private theorem closed0_43 : ClosedState 0 238 (0x200000000000000000000000001210004000000000008000001000000001, 0x402010000cd049248241241001040000000000000) :=
(br 186
(br 189
(br 76
(k 3 3 0x18633c6a8e3)
(k 5 11 0x3884494a2a6648d511e4c47518a354828610e22b4b90a53444d8a992a25e494838bf1c632ca7))
(br 180
(k 5 13 0xbd2221a2388ed19e5046288d0ad38423cbf08d2e425452932564264d5)
(br 100
(k 3 3 0xa7136314314a5)
(br 83
(k 3 6 0x236aa953172314928e3)
(br 89
(k 2 1 0x568d1)
(br 188
(k 4 13 0x4a91b2a25648892314a494768e30f6554a58c5)
(br 98
(k 4 7 0x8924a3540c94922211a5c931)
(br 56
(k 3 5 0x5282d0d2354678b9)
(k 5 14 0x3aada3451f1da2248893114d3445c876b1e0ea67b1a262d2843a4a1b67083aa0a10e354a5)))))))))
(br 103
(k 4 10 0x1322b4349511061346887563438889)
(br 100
(k 3 3 0x8d1da1d41c4a5)
(br 198
(br 30
(br 118
(k 2 1 0x52889)
(k 5 17 0x3848b9a21964484ca825b4709532623ec6ba3e256718b31412f44dc9e9110ea628568d21c42b4b9))
(k 5 9 0x9515a234538bd1c21a2234a506a98635c4da8e14a3545c9da12a384c5))
(k 4 10 0xa891217a4a8750d21c24c94d24a4c4888ed)))))

set_option maxHeartbeats 0 in
private theorem closed0_44 : ClosedState 0 238 (0x200000000040000000000000001210004000000000008000000000000001, 0x402010000cd049248241241001040001000000000) :=
(br 30
(br 92
(k 1 0 0x75)
(br 100
(k 1 0 0x75)
(br 106
(k 4 9 0x528bd2720e48886918a33c768e1)
(br 204
(k 5 11 0x1b630c558e71da1964c83a99e18a344768e614271871868a72708345552fc26493)
(k 4 6 0x3a986294294c519e2f42f499)))))
(br 186
(br 92
(k 3 3 0x1071d4448d5)
(br 113
(k 3 2 0x5fa0a678c5)
(br 83
(k 2 2 0x54ca38c5)
(k 5 13 0xc9504679132fa236aa88fa4620a95867a2220a628b2a4a12aa4855873a3698854c8e9565853d))))
(br 18
(br 147
(k 4 8 0x2648885599e192768d50d535c1d4b90d729c474e3)
(k 5 11 0x524a088ba7aaa89ea3a36c3b56512b142828738cd996978415371726a8af895a3692931))
(k 5 13 0xd1234a11322f41a8c511218a2c84c8c5254494889ae186344b494723c314cb1720821c22c9791a22e4d5))))

set_option maxHeartbeats 0 in
private theorem closed0_45 : ClosedState 0 238 (0x200000000000000000000000001210004000000000008000000000000001, 0x400000000402010000cd049248241241001040001000000000) :=
(br 186
(br 189
(br 156
(k 4 10 0x8f22218a5595319230c4c85597a51c828d5)
(k 5 13 0x71a7a35897aa6504a49312aa35c5c86291e2226190508f51c554d5))
(br 146
(k 2 1 0xb493d)
(br 152
(k 2 1 0x4e4c5)
(br 107
(k 2 1 0xb493d)
(br 58
(k 4 8 0x2f46d8fb196704aa92b1c61aa2f4c3)
(k 5 13 0xc54f4bf067324619c11121863d8cf0d132c2d23da0a14a4c8b90cf1865e86495524e20cd5))))))
(br 156
(k 0 0 0x0)
(br 152
(k 1 0 0x95)
(br 180
(k 4 9 0x44929a22f4b08d51da11e254c51921651d4b9)
(k 5 13 0x3898a888cb2924bc9389913741447847a8e20a718b912f35462525)))))

set_option maxHeartbeats 0 in
private theorem closed0_46 : ClosedState 0 238 (0x200000000000000000000000001210004000000000000000000000000001, 0x402010000cd049248241201008040000000000000) :=
(br 186
(br 92
(k 4 6 0x1321841347120a314928d1)
(k 5 13 0x1964f89933c254a724a1c2688538f20cf18d112f212a3885e93624a6483d8ab20a5247098a292504ed))
(k 5 12 0x5e8c214e7088d19e075184b924a3248884a9a21c23c80f4ad09b2e4468e211a2e4c5))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001210004000000000000000000000000001, 0xcd049248241000000000000000000000) :=
(br 162
closed0_0
(br 81
(br 115
(br 113
closed0_1
closed0_2)
(br 107
(br 103
closed0_3
closed0_4)
(br 103
(br 131
closed0_5
(br 143
closed0_6
(br 147
closed0_7
closed0_8)))
(br 95
(br 73
closed0_9
(br 113
closed0_10
(br 79
closed0_11
closed0_12)))
(br 131
(br 113
closed0_13
(br 153
closed0_14
(br 104
closed0_15
(br 151
closed0_16
(br 63
closed0_17
closed0_18)))))
(br 143
(br 89
closed0_19
(br 75
closed0_20
(br 70
closed0_21
(br 161
closed0_22
(br 87
closed0_23
closed0_24)))))
closed0_25))))))
(br 54
(br 98
closed0_26
(br 130
closed0_27
(br 106
closed0_28
closed0_29)))
(br 72
(br 150
closed0_30
(br 78
closed0_31
(br 198
(br 30
closed0_32
closed0_33)
closed0_34)))
(br 144
(br 78
closed0_35
(br 92
closed0_36
closed0_37))
(br 153
(br 36
closed0_38
(br 78
closed0_39
closed0_40))
(br 63
(br 78
closed0_41
(br 60
closed0_42
(br 36
closed0_43
(br 198
closed0_44
closed0_45))))
closed0_46)))))))
/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, false), (123, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3.result
