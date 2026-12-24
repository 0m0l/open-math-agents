import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for fixed cells with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000001000000000100310004000001000000000000000000001, 0x10414010c5049040040000000000000000000000) :=
(br 176
(k 4 10 0x117266898a29ae49c5797535a5f45e96d)
(br 147
(k 4 12 0xcf10e45ce299d17a27cab8a72762b483947)
(br 83
(k 4 7 0x6d9e624c9596b20e46c50d3d)
(k 5 19 0x196a289f31c6290725cb994733a2f53329a22c579651174ec4ed2b1462665696d16d47c5d51b))))

set_option maxHeartbeats 0 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000001000000000100210004000011000000000000000000001, 0x10414011c5049040040000000000000000000000) :=
(br 198
(k 3 2 0xac85d49491)
(br 184
(k 4 11 0x1592fa9290534a534ca91b1ae294b29bd)
(br 166
(k 4 8 0x2162e90517924a3291f18a51cb2895)
(br 200
(k 5 15 0x1752ad591ce41c8791f37a4fcd28958e30ab695350e32ea9e89291e1c61e8a9b320e321648a3621623cd7)
(br 154
(k 5 13 0x4cc2589a928870e21144a857831264209650d75d4b68a51131c62048b)
(br 232
(k 5 17 0x1591ae2bc529255f4ca9a123641c6285d1340f5bd125244564316c41251c4828c55146d2da7048f947)
(br 87
(k 3 3 0x13b20a0da9e83d)
(br 107
(k 4 10 0x314d08d3514128ca8ca4ac8f83a5a14dc2096d)
(br 76
(k 4 6 0x127015956c51310e51c20925)
(br 83
(k 2 1 0x4d8e9)
(br 162
(k 5 10 0xf31ce2fc438294cb45c6a4e919d24445c6597d494244cf1b141c4951b)
(k 4 11 0x9393d2262adb128e5b44a90507a26eb291b))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000001000000000100210004000001001000000000000000001, 0x10414011c5049040050000000000000000000000) :=
(br 162
(k 4 7 0x1471c62f29b9352666c4928d3)
(br 216
(k 5 16 0x45d254f433d8533a5b44f54d1321844a836a6a22cca89ab4a2e48d981)
(br 48
(k 5 17 0x171494679052d64cc738db28e24c5291f27a49c5c89533ab294d)
(br 192
(k 5 12 0x9a97d31a24a1b465172b2892b2a674d29052da254414ad)
(br 232
(k 1 0 0x14d)
(br 202
(k 3 6 0x204ac8cf12622c9a98d)
(br 198
(k 2 2 0x32292959)
(br 222
(k 3 5 0x4dcc88c5a6a6748d979)
(br 92
(k 0 0 0x0)
(br 182
(k 0 0 0x0)
(br 188
(k 1 0 0x135)
(br 69
(k 2 1 0x9e8e3)
(br 154
(k 3 5 0x1b56527e47cbb8a5)
(br 74
(k 0 0 0x0)
(br 83
(k 3 5 0x264928811c69e91b)
(br 130
(k 4 6 0x5f89945ca38cf23e49d3d)
(k 5 10 0x102565250af099494218d359427a4c94a46cd693d38c6b8931a610a858bf1172ec67ae20994946d)))))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000001000000000100210004000001000000000000000000001, 0x10414011c5049040050001000000000000000000) :=
(br 200
(br 182
(k 0 0 0x0)
(br 92
(k 1 0 0x181)
(br 98
(k 3 4 0xd48da5d452885)
(k 5 22 0x89a666357129a17449892a5642c6b8811c48d91f0529bd1ae35571264d090514e4d46358132a26abc927))))
(br 92
(k 5 17 0x18a714c683105a084228368822145e8a52da1aaac8ad2ca4148f93d)
(br 32
(k 5 19 0x10a2fc4d8d70bd2caa69050c2388a732a25436cc513b60435d353a27044f5a124e5b431545)
(br 182
(k 4 6 0x1958729ab091f14a4f461)
(br 87
(k 5 13 0x368854f4528529325e4308e26545393530229e62927)
(br 158
(k 2 2 0xda5d937)
(br 172
(k 4 7 0x2ca494b38b323e29c938c5)
(br 184
(k 1 0 0xa5)
(br 162
(br 56
(k 3 3 0x1791a62f44d)
(br 24
(k 2 2 0x35c62869)
(br 176
(k 5 15 0x13313633ca78cb184928a709f8c245d2721626a684d7061176da8b318a306a68bd)
(k 4 9 0x32c8b09951c6791726634c9f84ace926662925))))
(br 166
(k 0 0 0x0)
(br 66
(k 0 0 0x0)
(br 212
(k 1 0 0x105)
(br 130
(k 1 0 0x113)
(br 208
(k 1 0 0x81)
(k 5 16 0xc51b5352fabc9c11ad594129a50e22565858d0b28c24fcb38a5266a78baa4e1020c8b085a0c4185b1)))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000001000010004000210404000001000000000000000000001, 0x10415010c5049040040000000000000000000000) :=
(br 32
(k 5 12 0x5d93d2b6634898c92e22fc3250b0e950c28ccf0c947c214ad)
(br 184
(k 0 0 0x0)
(br 172
(k 0 0 0x0)
(br 143
(k 1 0 0xc9)
(br 72
(k 4 12 0x391022f42e8d318e6a43490b10a294268c9)
(k 5 18 0x10233c094690bf27a5dac641c0a8bd19e0da1283531a27cba8212e458c851453241a4311632941a4ad))))))

set_option maxHeartbeats 0 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000001000010004000210024000001000000000000000000001, 0x10415010c5449040040000000000000000000000) :=
(br 162
(k 2 1 0x30927)
(br 172
(k 4 8 0x1274ac0f5636f46481e97a724da88d)
(br 28
(k 4 9 0x4096b2264d42049f09b0c25d88d1752946492b)
(br 100
(k 2 1 0x911eca5)
(br 72
(k 3 4 0xd334d3b28615e36927)
(br 56
(k 5 15 0xcf2c6b29722644789b09f972bc86117a44c5289ea9e5c449c56b1a27c2944d)
(br 24
(k 3 2 0x15e1344aca5)
(br 48
(k 4 9 0x4117233c6a86517a2f2bd85d94a27ab88cb)
(br 184
(k 0 0 0x0)
(br 16
(k 2 1 0x3486d)
(k 5 12 0x8fb5228c28cbb1963488f4f40a99d13d2f42044d1a926ac08568bb5e4ca85791f2363543d88f14631ca5)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000001000050004000210004000001000000000000000000001, 0x10415010c5469040040000000000000000000000) :=
(k 4 9 0x59cad8c235c419532ee44c9f907)

set_option maxHeartbeats 0 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000001000010004000210004080001000000000000000000001, 0x410415010c5469040040000000000000000000000) :=
(br 172
(k 5 12 0x95a4e55c2565cac63547d89f1e6156268c91630e4ba953)
(br 100
(k 2 1 0x12885)
(br 186
(k 4 8 0xe48517a234208ad1f65c935)
(br 154
(k 3 4 0xbc8da35c9593d)
(br 188
(k 4 9 0x19b59449d634f41726da265dc7253b32a6041b461)
(br 72
(k 4 5 0x1c881184b91ae3ec2053d)
(br 202
(k 1 0 0x165)
(br 38
(k 1 0 0x81)
(br 212
(k 5 14 0x17236d4f1661b66b93b27e1729389e9763cc4f9721cc7d8d727646c9f9812040ad19c690e436cd3)
(br 28
(k 4 8 0x8511e3cc6991b27e2ec4f8ad)
(k 5 12 0x8b35c811aa2f44b84091a0823992b1e61844f9720b931ade85c8da214b193b2c249c4b)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000001000010004000210004000001000000000000000000001, 0x410415010c54690c0040000000000000000000000) :=
(br 93
(br 159
(k 4 8 0xbca4e58c9d94f36634ccb95f)
(br 54
(k 5 10 0x6d89113d2345e9531aa27c8b95b15347c2f23cd1f22e56d1b)
(br 173
(k 1 0 0x163)
(br 105
(k 2 2 0x1722ac85)
(br 48
(k 4 11 0xf4d5294518af23626c479070d22f45f88d)
(br 141
(k 4 10 0xcd9b64297125632c799832c645c5f93b)
(br 125
(k 2 1 0x2e4af)
(br 28
(k 3 2 0x11f0f447c85)
(k 5 13 0x1345f9071ae5f4b095311e3546384590218e4291f24e42c6708b35c578639561ae8b89117e32d3d)))))))))
(br 143
(k 4 8 0x49caf32c8b0ad32449d1b2e224e79864a7e5647f)
(br 141
(k 3 3 0x24e1cc6594f)
(br 157
(k 1 0 0x163)
(br 38
(k 3 4 0x324d730256435cbf)
(br 188
(k 4 13 0x5c8bf2c62ac6495b1964bc5994b28623cc086d)
(k 5 15 0x4593722c6b35c979591a623cb89531653245588b93725e1163f9e632c34cc70c71611ac67)))))))

set_option maxHeartbeats 0 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000011000000004000210004000001000000000000000000001, 0x110415010c5049040040000000000000000000000) :=
(br 56
(br 198
(k 2 1 0x5d4eca5)
(br 72
(k 4 10 0xa520a9e852a260948d91f34a42c6b8c9)
(br 82
(k 5 10 0x22eba98a35cad96510a06b45cbb26e02235d1f1754145951b)
(br 109
(k 4 10 0x42c9d91b3a2414a68d50ba1b4308b1)
(k 5 9 0x1922ed1f5648d843862992898612160b142c638d52b647cd71452b2be965)))))
(br 88
(br 190
(k 3 3 0x1ae67c5291b)
(br 198
(k 1 0 0x1b5)
(br 82
(k 3 5 0x4f51723e2bc7491b)
(k 5 11 0x4148bb6a7446d0ca4f8cf17e2bc2cced1573142e867a3689857aea163514514db35c174c9))))
(br 198
(k 4 6 0x1aa4f46b9533322c6e8995)
(br 82
(k 2 2 0x264718ed)
(br 178
(k 3 4 0x5e8a31d27685d)
(br 52
(k 4 8 0x5cc9ea263cc858ad2364eca1)
(br 109
(k 3 4 0x6ba8a564858ed)
(br 107
(k 2 1 0x5d2453d)
(br 100
(k 2 2 0x11b44ca1)
(br 190
(k 2 1 0x9e959)
(br 137
(k 5 11 0x3b4698d2aa6354639425149599e2b29786793e08226cc504136a718bf)
(k 5 13 0x9e922214ba8bf25e654ac859a6657842a0a31485839))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000001100000004000210004000001000000000000000000001, 0x100000110415010c5049040040000000000000000000000) :=
(br 92
(br 141
(k 2 2 0x20ebc95b)
(br 98
(k 4 8 0x204cf86b0999b6428d51465545e83d)
(br 79
(k 2 1 0x5e881)
(br 167
(k 2 2 0x17676841)
(k 5 12 0x714d4be9b60e6678f3067a7a56840b2a3541ec508798d220428cd5184624bd8a126a468bd1071422eced)))))
(br 56
(k 4 8 0x2ed3d18a2fc6b8db1a430989)
(br 158
(k 5 15 0xdb6a4578971ae2fc6785d08132c6937a5cc22620c8162436cad14d0c4064a1)
(br 64
(k 5 16 0x1aebe98a6447193b22e234a691b2266249a81a46aa26768769455e43145d03498d44cbc8d709b31581)
(br 24
(k 1 0 0x41)
(br 107
(k 5 17 0x6a86d2262fc1e8bb11e654611a462836a8a534184bd0ca214c48ad)
(br 133
(k 3 2 0xd226c49ca1)
(br 139
(k 3 3 0xed28a1da3494d)
(br 67
(k 5 11 0x134469da228bd1aa14e5083503219ea288513606956d27)
(br 87
(k 5 14 0x612fc508e315a3485da3665c44cc0ab626644d790bf4dc63871a4e0da22699a5e0d20c885)
(k 4 7 0x508c51849b17629c6787695b29e8d935)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000001001000000004000210004000011000000000000000000001, 0x101000110415010c5049040040000000000000000000000) :=
(br 82
(k 5 19 0x1963143f88f29e624d591b3164ccbe9652c655cc393520a6f45791f)
(br 198
(k 3 5 0xba36caf2ae35c35c8d)
(br 188
(k 4 11 0x6ba6a2bce28f31b6114629052d61aeb294d)
(br 16
(k 3 3 0x1451b42281d)
(br 157
(k 3 4 0xaf122578823a4514d7)
(k 5 16 0x58d1b25653c8395b26626c479171a938c60d451ae1a6be820a6e29a694e900884d5a92b2208491b4af))))))

set_option maxHeartbeats 0 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000001001000000004000210004000001000000000000000000001, 0x101000110415010c5049040050000000000000000000000) :=
(br 72
(br 162
(k 4 7 0x26c6918e6ec699da2fc3b50b)
(br 210
(k 3 3 0x5d1aa31c44c69)
(br 172
(k 3 4 0x11f3ec2987694e368d3)
(br 54
(k 5 12 0x2ca678ed14e4dc4ece306b42c3b48988d2e41ad7d10728cb385d9d204159505)
(br 154
(k 1 0 0xa1)
(br 190
(k 1 0 0x14d)
(br 188
(k 4 8 0x1652763b4838d32364cc9f995)
(k 5 11 0x32c8f93319e2bc0d1aa316769373a4184a52362bc769951425343d0bd2e4295b5))))))))
(br 198
(k 4 12 0xcf2c64092b52c8391f15e0baa68a688255c69933)
(br 82
(k 3 3 0x22e4d4b28c5)
(br 67
(k 5 14 0x6d3b53b2be0bb6456529a0da9a840b4a5648282511a1045e8af)
(br 178
(k 3 3 0x73644d71a43a4b9)
(br 107
(k 3 2 0x30902514c5)
(br 54
(k 5 14 0x2044da3e27c4d8749024dc8b93f1a66a4b908d13e57874a5611e26c579e618e208ad)
(k 5 12 0xc22f40f45e8793142e86509a1175146293645c6391f15a508f32c6034678af26a6f473))))))))

set_option maxHeartbeats 0 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000001000000004000210004000101000000000000000000001, 0x10101000110415010c5049040040000000000000000000000) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000100001000000004000210004000001000000000000000000001, 0x10101000110415010c5049040140000000000000000000000) :=
(br 113
(br 154
(k 1 0 0xa5)
(br 109
(k 0 0 0x0)
(br 137
(k 4 9 0x529221a4d49d129a08524440ab231438995)
(br 188
(k 2 2 0x49ce89bd)
(br 64
(k 3 6 0x24e488cb18a6a44d959)
(br 77
(k 1 0 0x127)
(br 28
(k 2 2 0xda2b527)
(k 5 11 0x4ecaf4f49986d2aa4898d0710d2354088655342149f9976542bc7684894a414859755946a4c5))))))))
(br 141
(k 5 12 0x14e36afe3cc9589dac65541dab28bb44c47d4f1796f449d0b2446d8c5)
(br 99
(br 186
(k 0 0 0x0)
(br 60
(k 1 0 0xc5)
(br 98
(k 1 0 0xbb)
(br 64
(k 4 11 0x2453d2ca534d49950e626c768529aeb1885)
(k 5 12 0x36845c57ab22b46ba7a36c044ed2f220eca9220e47684897636c9a99937a4cc568d749c3b4a5)))))
(br 107
(k 5 10 0x48af23546356518d4f4595a9165104538c506d2c6588db)
(br 106
(k 5 15 0xa12ca41c519050ae0d4528652445e84d0e224e85811332c9127649cdab7a9e8c5)
(br 82
(k 4 5 0x579625f8cb18a27c3cd75)
(br 87
(k 5 12 0x244ed6d46d0d21e453c7109117e938698ba36c2c608a359565081daa9ab239849)
(k 5 12 0x2ac9b19e2cd5915a1941b434c56aa6488bd19611331a4897e2ca42d3b15316333c73))))))))

set_option maxHeartbeats 0 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000001000000004000210004000001000000000000000000001, 0x1010101000110415010c5049040140000000000000000000000) :=
(br 100
(k 2 1 0xba871)
(br 72
(k 5 16 0x42c328ab4d42e8da84a102de94d11b5f432d590310a286274b4a0c2678ed20a234528bd)
(br 130
(k 0 0 0x0)
(br 87
(k 3 2 0x6d6a435ca5)
(br 143
(k 1 0 0xa5)
(br 107
(k 4 6 0x3094a5f483836d45064a6935)
(br 82
(k 4 11 0x17e858cb2f24d49993d0d497e5d8c51174bc9b927)
(k 5 8 0x10ed48d48da31446d4524e195a91270446782101406579))))))))

set_option maxHeartbeats 0 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000001000000400020210004000001000000040000000000001, 0x10455010c5049040040000000000000000000000) :=
(br 38
(br 72
(k 2 1 0xd4fb)
(br 48
(k 3 5 0x498351a628434849)
(k 5 16 0x2ec6391f2be33c3b8739f621c5c8d31651da4b8bf1960a615a708290821a47693e19e628998cb2c434cab)))
(br 116
(k 3 3 0x284a11ae5d8c7)
(br 86
(k 3 5 0x1c69e850a5e41c6a91b)
(br 196
(k 4 11 0x554a10a32e4489b1322172b28cb1625b46b871)
(br 88
(k 4 9 0xe64888715e0a6ac8410c24bc7696d)
(br 118
(k 5 12 0x8cc51764dc878871ec5f8d30cf4bc2e5410b935448899)
(br 98
(k 2 1 0x33d75)
(br 131
(k 4 6 0x954cc718710d62f250839)
(br 28
(k 4 8 0x384bb26647c5f8cb19e4f424c29)
(k 5 11 0x18428d612ec3099e43cd517e132a19611a349d7913364450899849a864ac5da7a1464f447d4113d4cd2f))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000001000000400000210004000001000000040000000000001, 0x10455210c5049040040000000000000000000000) :=
(br 147
(br 38
(k 5 15 0x568a716239c7193319e2ac648690a721c0d45fa821d21281a8b93b41c4508e1114564d5)
(br 133
(k 3 4 0xb08d25e48f93d)
(br 153
(k 3 3 0xd71ce32441ccf)
(br 158
(k 3 5 0x132348ad14238455d0f)
(br 116
(k 4 9 0xa1284958d515a2fc628d72c221cbb)
(k 5 15 0x5d591282b29892c21a49b90521e0825687d9aa2b2798b098a13e3cc678ab1c22b4a11912827692f))))))
(br 157
(k 5 14 0x8d95e2fc46ca31c269cac870a7e4147d90b1ae56c9993d)
(br 118
(k 3 4 0xb91422c44c961)
(br 112
(br 48
(k 3 6 0x20c5c90f1464cc4a899)
(k 5 13 0x134b28bb0bb2c42c50f26635c2c52b27a659f64f88110f4dca98db1563cc7484f9761326b8b947c4ccc7))
(br 160
(k 3 4 0x2ca4baf250c4c93d)
(br 76
(k 2 2 0x122b1945)
(br 88
(k 1 0 0x13d)
(k 5 17 0x43c508ab19e124518d515a5c8e33225943891f27a28a9985c92223e5d4858711d235427d3320e514d7))))))))

set_option maxHeartbeats 0 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000041000000400000210004000001000000000000000000001, 0x10455010c5049040040000000040000000000000) :=
(br 137
(br 98
(k 2 1 0x13d13591)
(br 100
(k 2 2 0x3b426965)
(br 118
(k 3 2 0x2fd633542e547)
(br 69
(k 2 1 0x718bf)
(br 86
(k 4 8 0x638991f647c9589ea825b4ca8bf)
(br 178
(k 4 6 0x11b23e50c384cb1d2132c892b)
(br 79
(k 2 1 0x268fb)
(k 5 15 0x5c8cf35c598d312a32c418bf0a08c28f88fb22172508679f625e1f68fac609920ce31410cf4cd2b))))))))
(br 141
(br 121
(k 1 0 0xcf)
(k 5 11 0x294c88c2a82584194638e738428270a0e09a568c894e18a768438ad25620cb1a862ca50cc910b16141d3b))
(br 118
(k 2 2 0x192938b1)
(br 147
(br 178
(k 0 0 0x0)
(br 125
(k 3 6 0x4eccb8a528e39c828c7)
(br 130
(k 2 1 0x348e1)
(br 176
(k 4 11 0x13321658c6494713e384325790f22b44c9ad)
(k 5 13 0x3535ce11e62e447cad256254528d51c625647d0b0578d741cc51920a55e56d)))))
(k 5 19 0xc725e3cc5693d384cf987266644a0a3e41c29d6d1073ecca858ab2514b093b)))))

set_option maxHeartbeats 0 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000001000040400000210004000001000000000000000000001, 0x400000010455010c5049040040000000040000000000000) :=
(br 141
(br 133
(k 2 1 0x9b8a7)
(br 83
(k 2 1 0x2e561)
(br 149
(k 2 1 0xd0965)
(br 121
(k 0 0 0x0)
(br 76
(k 2 1 0xa3883)
(k 5 14 0x176838ed2ecb28b118a414cf15b39c0ed37161324615631072b6b98589410cf3ed2f0e350c41cbf))))))
(br 177
(k 5 16 0xa39972ee57c9f8a11ce22c538b0a1e35cc28f32b63847d965)
(br 69
(k 5 12 0x43c9f34283876a16504719471e6938732ca384a18cb)
(br 194
(k 3 2 0x244769a638479)
(br 153
(k 4 11 0x97a7e41c798b910735c529051d242c95927)
(br 213
(k 4 8 0x3b5791d28996d2b6384b28d7)
(k 5 13 0x6baf2538d09f617262ac2294489650595b15e4b1107384c0844d3f50417e314598a735242c46a5e2e4ed)))))))

set_option maxHeartbeats 0 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000001000000400000210004000001000000000000000000001, 0x400000410455010c5049040040000000040000000000000) :=
(br 92
(k 2 1 0x19471)
(br 30
(br 222
(br 118
(k 1 0 0xc5)
(br 125
(k 5 13 0xca74aca6149e84c9c2584958c90c299e6a8b09c62b2629071274ec2c4d7)
(br 202
(k 0 0 0x0)
(br 82
(k 4 8 0x4c8d50c224c718b13121d2c88c5)
(br 98
(k 3 5 0x41caf25e44c748a7)
(br 38
(k 2 1 0x458a7)
(br 88
(k 3 2 0x2e9ae24465)
(br 141
(k 4 9 0x504e92865b4aa981142644b090b)
(k 5 10 0x6549c49d6b2169e9572c6624c09a118729d1f0e91aa32c859134fc1a432a5e1425850f)))))))))
(br 133
(k 1 0 0x12b)
(br 118
(k 2 1 0x35513)
(br 149
(k 3 3 0x1472664f433cfb)
(br 157
(k 3 3 0x71a7e26513)
(br 76
(k 3 5 0x1a48d8e314e26687881)
(br 69
(k 3 5 0xb141d3d26e354b0995)
(br 141
(k 4 8 0x658cf3ec838812aa104b5871)
(k 5 11 0x5646a91f17639ce13ec4bc870d52943ecd711f15e3cca18d55ac3a56308293d384a711f0af44d07)))))))))
(br 118
(k 2 1 0x4524495)
(br 141
(k 2 1 0xa13cce1)
(br 133
(k 1 0 0x16b)
(br 157
(k 2 2 0x1aa898fb)
(br 83
(k 2 1 0x9791f)
(k 5 11 0x2a6709134cc44cab2560ba4c8791134f447d370e1132324528fb38c32c6a913142684589373463ec8b))))))))

set_option maxHeartbeats 0 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000001000000000000610004004001000000000000000000001, 0x14455010c5049040040000000000000000000000) :=
(k 2 1 0x3543d)

set_option maxHeartbeats 0 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000001000004000000610004000001000000000000000000001, 0x14455010c5049044040000000000000000000000) :=
(br 143
(br 88
(k 2 1 0x51c6d)
(br 200
(k 4 5 0x899712f2349b1172624e1)
(k 5 17 0x1131c622cac9332c64fc528bd24e10a5c85eb1228c5592f0c70e138cb1aae226cc8678e317e5c543)))
(br 147
(k 5 15 0x354cf2661847d86d0fb31cbe859a162643eca314e3a42cd4508543c514b1)
(br 149
(k 4 5 0x25e29c51d4111343c708fb)
(br 160
(k 3 3 0x22658c8588b)
(br 69
(k 0 0 0x0)
(br 177
(k 0 0 0x0)
(br 163
(k 1 0 0x113)
(br 157
(k 3 4 0x57da761c998d3)
(br 167
(k 2 2 0x34c9f987)
(br 83
(k 2 1 0x5152f)
(k 5 12 0x5c5333844c8d32d626638473a8a42c5c50f0bb21e588a69552bc43d592f21762cc5e8c72aa3a4fb)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000100001000000000000610004000001000000000000000000001, 0x54455010c5049044040000000000000000000000) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000001004000000000610004000001000000000000000000001, 0x1000000000054455010c5049044040000000000000000000000) :=
(k 2 2 0x1c230971)

set_option maxHeartbeats 0 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000001000000000000610004000001000000000000000000001, 0x1000000040054455010c5049044040000000000000000000000) :=
(br 184
(k 5 15 0x122ce8bf14e42c879171453a45054d1922c4978a51b5634ac9a1)
(br 172
(k 5 13 0x384638bf0c71942eb3aa090f192244354710d561408981)
(br 125
(k 5 15 0x19e9593306717630a5e31c51c558db49c739172b628e9f93b2c623e33d2b11f27d4112b27e088b1)
(br 112
(br 88
(k 0 0 0x0)
(br 208
(k 1 0 0xb9)
(br 149
(k 2 2 0x504308a7)
(k 5 11 0x1168f93f25e1962ec678c22ca8b85da16a0830a8e2825d94d2b6bc8595413a4bf91746c4890f))))
(br 178
(br 137
(k 4 7 0x286a1a4e31ac290f1922c49d92b)
(k 5 14 0xa0819e8fa365e52727624ea688fa9e8d91718e354658931c658c7493b2bc878b1))
(br 166
(k 4 6 0x26630a8289858a5642c5791f)
(br 137
(br 28
(k 5 15 0x5054525610487b3a6a41893330a2f2ba86912232456885)
(br 72
(k 2 2 0x162a28e9)
(br 76
(k 2 1 0xa08b1)
(k 5 13 0x1413620a863a822bcbb36247c28c6a8cb22d9d0d20c2c08a29754cc428ad10f15e39c4f8ad22e634e9))))
(br 147
(k 5 19 0x5884111e59d411725fcb18d514f3cc34867a8614ac68c91223089f21e29c8b95b)
(k 5 12 0x9593b6846115e5f4d498522e5044888b6842c5c11d26a4c294a634bc90f)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000001000000000000210004004001000000000000000000001, 0x14455014c5049040040000000000000000000000) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
private theorem closed0_27 : ClosedState 0 238 (0x200000000000001000000000800210004000001000000000000000000001, 0x14455014c5049044040000000000000000000000) :=
(k 4 3 0x226b2b525b463a9a59575)

set_option maxHeartbeats 0 in
private theorem closed0_28 : ClosedState 0 238 (0x200000000000001000004000000210004000001000000000000000000001, 0x1445d014c5049044040000000000000000000000) :=
(br 182
(k 5 14 0x41c44ccb1a4450da235450a55f52f36a284d69852566245694d)
(br 139
(br 86
(k 1 0 0x95)
(br 178
(k 1 0 0x137)
(br 166
(k 0 0 0x0)
(br 147
(k 3 4 0xe918e33c69891)
(br 196
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 73
(k 1 0 0x1b5)
(br 185
(k 1 0 0xe9)
(br 116
(k 1 0 0x13b)
(k 5 18 0xba9454bd752ae658bf1c22f4a51a655467c8516b58444db50853b44a876a0e1966b8839554dc41d3b))))))))))
(br 137
(k 5 12 0x4cccb504708709f65942554d0c751c6b93b0769874bccf1a64ac24c8b)
(k 5 14 0xe3614558e72c255d2728e1275149f8af4bc0ed49d0b2824cc578ad5d412a939c253449d6512b32c62555))))

set_option maxHeartbeats 0 in
private theorem closed0_29 : ClosedState 0 238 (0x200000000000001000000000000210004000001000000000000000000001, 0x5445d014c5049044040000000000000000000000) :=
(br 182
(br 202
(k 0 0 0x0)
(br 198
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 94
(k 0 0 0x0)
(br 162
(br 107
(k 1 0 0x107)
(br 116
(k 3 4 0x44d2f24e39c45)
(k 5 12 0x46cc71e639c2fd0722e11a9383299e34c2fd2b1921a162c298fb1a622ccb19d02ea36638bf1925d46d)))
(k 0 0 0x0))))))
(br 162
(br 141
(k 5 13 0x4dc5f88392753c3853b13b44c698ed1133ecad92b44c938bf0ca31c658b31226843887327656ccf)
(br 163
(k 1 0 0x127)
(br 185
(k 2 1 0x978e1)
(br 105
(k 2 1 0x41d27)
(br 75
(k 4 9 0x8f1145299635c709271163a4838c7)
(k 5 10 0x528d627e5d8939d244c6d93318e2f6b18c91612c642ca78672b64accb))))))
(br 139
(k 3 6 0x4ccba94b1d246cb394f)
(br 107
(k 0 0 0x0)
(br 141
(k 5 15 0x89a4e124b090a3a4be9750ca4bcca8cb20e3845f92b)
(k 5 14 0x133654ba8c717e2665797729e3ec369bd2fa294c2927))))))

private theorem closed0 : ClosedState 0 238 (0x200000000000001000000000000210004000001000000000000000000001, 0x10414010c5049040040000000000000000000000) :=
(br 140
(br 128
closed0_0
(br 88
closed0_1
(br 72
closed0_2
closed0_3)))
(br 146
(br 160
(br 118
closed0_4
(br 113
closed0_5
(br 162
closed0_6
(br 103
closed0_7
closed0_8))))
(br 184
closed0_9
(br 176
closed0_10
(br 192
(br 88
closed0_11
closed0_12)
(br 92
closed0_13
(br 200
closed0_14
closed0_15))))))
(br 154
(br 54
(br 137
closed0_16
closed0_17)
(br 186
closed0_18
(br 162
closed0_19
closed0_20)))
(br 130
(br 98
closed0_21
(br 158
closed0_22
(br 200
closed0_23
(br 170
closed0_24
closed0_25))))
(br 98
closed0_26
(br 143
closed0_27
(br 158
closed0_28
closed0_29)))))))
set_option maxHeartbeats 0 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000000040000310014000040000000000000000000001, 0x10010c5049040000000000000000000000000) :=
(br 116
(br 155
(k 2 1 0x9a90f)
(br 162
(k 3 3 0x14118666463d81)
(br 135
(k 5 13 0xc795b31ca496b15358c4e8b113e28c31cbd262246c58af)
(br 149
(k 2 1 0x3dd1b)
(br 78
(k 3 3 0x3025248f89f)
(br 89
(k 3 4 0x1492824d4c58ab)
(br 115
(k 1 0 0xa7)
(br 79
(k 0 0 0x0)
(br 97
(k 1 0 0xc7)
(br 121
(k 1 0 0xd3)
(br 125
(k 0 0 0x0)
(br 94
(k 4 7 0x8511e29cb18b11462bc23c6d)
(k 5 18 0x53c699262464d8438be4cc26d431161cc9393b15e4fc5552f16228c31cab15a23e4bca7)))))))))))))
(br 121
(k 4 10 0x2bc53852a5e27c474d324628c9b94712730c514e7)
(br 141
(br 123
(k 5 13 0x56d231560765998e2b49594315333c9d843a8e4c423c5793a4dc2cce3)
(br 145
(k 3 2 0x25e3ec21d4f)
(br 82
(k 3 4 0x23c5789ca5e17cc7)
(br 155
(k 2 1 0x4d92f)
(br 163
(k 5 13 0x14b1863ec458e30cf2b4688679a615e5e83ba162ea9389b0c74bc50ca3)
(k 4 10 0x9799e2ac52d1f1862c456858a4e21c51857))))))
(br 140
(k 4 7 0x17638c4f89d28a34c63899)
(br 123
(k 2 1 0xcf4bd1f)
(br 162
(k 1 0 0x99)
(br 113
(k 2 2 0x15a8e935)
(br 133
(k 3 4 0xc714a4ac938c3)
(k 5 11 0x1ec878c717f52d390e719e09b48cc74bc4bd1d12f316598688c327450c7d92b16648ca312f4dc43cd3)))))))))

set_option maxHeartbeats 0 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000000040000210014000050000000000000000000001, 0x10011c5049040000000000000000000000000) :=
(br 116
(k 4 11 0x28e419ee4dc538731564cc8f8e711e23e618bd)
(br 121
(k 5 8 0x29cd123c34d3714530c47caf0db46c34c830d34ac45ce7)
(br 97
(k 3 4 0x11b1ce43cb9937)
(br 105
(k 2 1 0xa491b)
(br 155
(k 2 1 0x5e90f)
(br 162
(k 4 7 0xcf23c5596323a36c9592f)
(br 76
(k 2 1 0x11b614fb)
(br 78
(k 4 5 0x46c8f1244d8b897534448919)
(k 5 11 0xaf0e7286719392bc6785d8ee48c7d89b1ce8d843cc791e399630fb04799e8d90e0bd244ab)))))))))

set_option maxHeartbeats 0 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000400000040000210114000040000000000000000000001, 0x10011c5049040010000000000000000000000) :=
(br 28
(br 140
(k 4 10 0xdb1ee57c831363228b88f26e51c2c8ad)
(k 5 14 0x58cbb0935651f14626c23e63a364dc27d2b1592bc2ece70f745c14ca71392b455533))
(br 152
(br 109
(k 4 7 0x13a58c518fb2864fc87937)
(br 172
(k 0 0 0x0)
(k 5 21 0x845e8691721cc9588309e27c2488b1462ac9b8fb15a2a4618268b90921145490a186308b59a611f24cf7)))
(br 140
(br 172
(k 1 0 0xdb)
(br 97
(k 1 0 0x61)
(k 5 12 0x264c704a36c538a38a39ee2b4690f7184c68d526628c106638ab136634568a310a0c26a8d32ec31cbd)))
(br 196
(k 0 0 0x0)
(br 123
(k 2 2 0x47ca092b)
(br 155
(k 1 0 0x147)
(k 5 22 0x54ca795d27613ea393f22e4e45e8a315a2e6618f31a613a5788f94e39c4d95513923e7d92b28a23e2bd1b)))))))

set_option maxHeartbeats 0 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000400000040000212014000040000000000000000000001, 0x10011c5149040010000000000000000000000) :=
(br 115
(k 0 0 0x0)
(br 149
(k 1 0 0x143)
(br 87
(k 0 0 0x0)
(br 65
(k 4 9 0x23c3995f1463545591723e8c90b)
(k 5 15 0x4dca1a324c8a523c5595f22e5648e93f2827b8344db21e51c9c95917a6449ba3e5541e4c308f28c3dd4b)))))

set_option maxHeartbeats 0 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000400000040000210014000040000000000000000000001, 0x10011c7149040010000000000000000000000) :=
(br 106
(br 156
(k 2 1 0x793ecd1)
(br 125
(k 2 2 0x13e46d4b)
(br 170
(k 2 2 0x50c8594d)
(br 155
(k 1 0 0x143)
(br 81
(k 4 9 0x33c479412b262c5c8771362567b8c3)
(br 172
(k 4 9 0xb598f2c62e42794b10e4aca389b)
(br 149
(k 2 1 0x7b967)
(k 5 16 0x16328e8c88f0be53c871435b4b58a508f34c47c771c623e7b93511750450c7b90b1c65c8a191726c3ddb5))))))))
(br 172
(k 0 0 0x0)
(br 141
(br 125
(k 2 1 0x11f21ccf)
(br 81
(k 3 2 0x1ce3dc51ccf)
(br 60
(k 5 15 0x3691e264718752c64ac578cf2ea8c847a7236c17a6388216420d31)
(br 156
(k 3 3 0x18e2bc718cf)
(br 99
(k 5 14 0x4797519e2648fa325b4a782ca825fcb19371721769891d)
(k 5 22 0x29619e8c89910a504c292732220c988a536d1f0cf38c3dc8f2ce1765e84793645c9b8a19ce15e618d3))))))
(br 162
(k 0 0 0x0)
(br 99
(k 0 0 0x0)
(br 85
(k 4 9 0x534cf2564cc7b8e717238c9b90b)
(br 161
(k 5 23 0x28e4755333c54d5f2aa58cb894b31619e8593f25627ca08a9a3e4e452ce30ad4dc7d8bd0cf43c738d3)
(k 5 13 0x36c2ea6899e2bc5d9b627c61873a96a68a6a5628c30d37282568b9))))))))

set_option maxHeartbeats 0 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000000040000210114000040040000000000000000001, 0x4000000010011c5049040010000000000000000000000) :=
(br 115
(k 2 1 0x24549)
(br 92
(k 2 2 0x6546d8c7)
(br 172
(k 3 5 0x47c638d52321cc91)
(br 109
(k 3 5 0x47cc728a5044c933)
(br 153
(k 3 3 0x262504c08a7)
(br 89
(k 1 0 0xbb)
(br 83
(k 1 0 0x1ad)
(br 86
(k 0 0 0x0)
(br 80
(k 1 0 0x91)
(br 87
(k 1 0 0x11f)
(br 85
(k 1 0 0x9f)
(br 81
(k 0 0 0x0)
(br 76
(k 2 1 0x4f90f)
(br 143
(k 2 2 0x3544f893)
(br 139
(k 0 0 0x0)
(br 155
(k 0 0 0x0)
(k 5 20 0x4fc8793b25e3ec8d9272860c4248430e622c3c88308f2be50497923292124c72c60d24892b1233cc2ec9f)))))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000000040000210014000040040000000000000000001, 0x4000000010011c5149040010000000000000000000000) :=
(br 106
(br 125
(k 3 4 0x2924bd4933c8d923)
(br 151
(k 3 2 0x5253738c27d1f)
(br 160
(k 3 3 0x264932b229591)
(br 123
(k 5 19 0x23e23cbb24e264ac8490c21e4458a32163cc3ccd11424dc42ccf1a613e71917)
(br 164
(k 4 10 0xa329e146ac8d327e4cc71848a4e48c8b831)
(br 79
(k 4 6 0x14746451d1f16645c28891)
(k 5 12 0x12b16626c4d43ca3e256a183c9e64dc7185652728c21d170a191e4ac8fa1e19e69851)))))))
(br 121
(k 5 20 0x6123d190424fc4c90f0f24bc518ad1562849591f26626e46c4d94321e6d8a39862cc738af)
(br 172
(k 2 1 0x8f8e3)
(br 141
(br 99
(k 5 10 0x17123e28a7b9352925b4ba8b1a824c40d49891f2ec20cdb)
(br 105
(k 0 0 0x0)
(br 123
(k 5 9 0x246569b63d8a333c344e326e1764392b1320f2578e7)
(k 5 11 0x24e6d847a8e10c458bb0cf1c65188704895e979172160e701c2cca31064ac489671b638d87))))
(br 145
(k 1 0 0x16d)
(br 81
(k 3 6 0x25e6890f19e264618e7)
(br 60
(k 1 0 0x8f)
(br 214
(k 1 0 0x141)
(br 166
(k 5 13 0xad3446991915333ca394526e31c7382aa4e2624650f07195ae4861)
(k 5 16 0x439b62cc36d2f1163dc38cbb18631d1f21e6248b8439433ec52d2b1954c46d519))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000000840000210014000040000000000000000000001, 0x4000000010011c5049040010040000000000000000000) :=
(br 166
(k 0 0 0x0)
(br 116
(k 1 0 0xf7)
(br 86
(k 0 0 0x0)
(br 76
(k 3 4 0x699eed091f1d4cc939)
(k 5 17 0x13e3a90b17a52c519e636c9991f18639c5c8d118e38c38c5783a9ee6a81eed09491aa464752164c51b)))))

set_option maxHeartbeats 0 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000040000000000040000210014000040000000000000000000001, 0x4000008010011c5049040010040000000000000000000) :=
(br 48
(br 103
(k 5 7 0x10e23c51d2f0fb36c538a30a70a31d5310a32ce5fd2b)
(k 5 11 0x23e47ca72ac3445591e39c4bce31862c65c89910f1766a82bc8f91738c6d8bb46c4c50b))
(br 58
(br 152
(k 5 13 0xdb33c4f90f22e4cc539471763dc28db52b255446d53)
(br 125
(k 5 14 0x87172524a98c29666785c9762642285694e28c4bd3308f9665648b9c610eb18db)
(br 109
(k 3 5 0xc29552723cc4d8a3)
(br 156
(k 4 6 0x23ed499e28ea48e314e54c49ca3)
(br 192
(k 1 0 0x11f)
(br 164
(k 3 2 0x1aa4bc5d51b)
(k 5 11 0x23647cd50922e433ca5a5e614d48f305c90e2b2a386a946614b88994645655317512f5b541)))))))
(br 82
(k 4 9 0x21495981312504a28fb11e28a8d931)
(br 66
(br 92
(k 2 1 0xe4bb)
(br 116
(k 3 6 0x2443991b1564ccb18a7)
(k 5 13 0xa29a228a509490b25543dca0b6a36a79861ab2142978cc8578ab46cdb12f354248208f3087284a9)))
(br 54
(k 4 9 0x1412b26a9a9232152b8834a92344509ad)
(br 106
(k 2 1 0x3dd49)
(br 92
(k 0 0 0x0)
(br 36
(k 0 0 0x0)
(br 34
(k 1 0 0x5d)
(br 84
(k 3 3 0xe633c988ab)
(k 5 8 0x1860ba8d8618e714729a698699c61cc9c91f534ac949256679226d4578ba5643b99528a21cd1)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000000040000210014000040000000000000000000001, 0x400004000008010011c5049040010040000000000000000000) :=
(br 166
(k 0 0 0x0)
(br 58
(br 218
(br 152
(k 2 1 0x8d8cf)
(br 140
(k 3 5 0x3544391b16d51cae943)
(br 161
(k 4 6 0x979c67b963312204aa967)
(br 133
(k 2 1 0x5051f)
(br 113
(k 3 5 0x23e598e7146474564fb)
(k 5 16 0x5991f3eca115a6a44c8f31d946ca08a39592e44d87d8f329cc28a311b4ac4bc598f33dc53d33))))))
(br 89
(k 5 13 0x26a4751b24e3549193b16d1ee978a31731aac18cc91956446c6ab161aa998f3)
(br 152
(k 3 4 0xba8f717358cac943)
(br 99
(k 4 7 0x11b2728f95925e2645389b)
(br 153
(k 1 0 0xfb)
(br 123
(k 4 7 0x2ed4334c2b92f19e3544d8e3)
(br 83
(k 3 4 0x23ea4a5e3cc5e8d3)
(br 115
(k 1 0 0xe3)
(k 5 16 0x3ec8f96d2925645647d90e678bd24e3cc5d88fa5e13e6d8a310f26c58c8b927146718478db14627d43)))))))))
(br 106
(k 4 7 0x8f1d238c5989124e3b29c8f7)
(br 65
(k 3 3 0x1ee29c518cf)
(k 5 14 0x14947d2f1ee62c798a328a2a68c88f9862f428cdb0f72624d823c558b334c8d8bd1ce30ce90a313623ce3)))))

private theorem closed1 : ClosedState 0 238 (0x200000000000000000000040000210014000040000000000000000000001, 0x10010c5049040000000000000000000000000) :=
(br 128
closed1_0
(br 88
closed1_1
(br 178
(br 116
closed1_2
(br 121
closed1_3
closed1_4))
(br 78
(br 116
closed1_5
closed1_6)
(br 155
closed1_7
(br 198
closed1_8
closed1_9))))))
set_option maxHeartbeats 0 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000040000000000000210004000001040000000000000000001, 0x12000090412010c5049240040000000000000000000000) :=
(br 99
(br 100
(k 1 0 0xa1)
(br 118
(k 2 1 0xb8901)
(br 151
(k 4 13 0xc2528e11b614a9a8b926251c6a84b29641491925)
(k 5 16 0x8b8c52046d85135c718cf27a284a0889a8e384495310aba4a4f4a3ae22be1aa4fa0a1c229501))))
(br 103
(br 112
(k 0 0 0x0)
(br 106
(k 2 1 0x41513)
(br 100
(k 2 1 0x3ccd7)
(br 88
(k 2 2 0x1ae798b3)
(br 139
(k 1 0 0x107)
(k 5 17 0x254732fc5fa166d8ed1f638c3cc930f6264558b312b44c4ad2f1255fc4aca10439aeb884992f4143cd47))))))
(br 112
(k 0 0 0x0)
(br 106
(k 2 1 0xa135cc9)
(br 100
(k 4 6 0x429ae1b69285f0a52fc718a1)
(br 95
(br 113
(k 1 0 0x99)
(br 130
(k 0 0 0x0)
(br 118
(k 2 1 0x9a925)
(k 5 16 0x53d2321617c4c90126a0d7495130614bc5384ca2e0be41d2710739c4d5190a520e388809d20991e565))))
(br 88
(k 0 0 0x0)
(br 130
(k 0 0 0x0)
(br 67
(k 1 0 0xa1)
(br 115
(k 4 11 0x8113638c768b311e45c4a92f27a1b680971)
(br 89
(k 1 0 0xed)
(br 113
(k 0 0 0x0)
(br 118
(k 0 0 0x0)
(br 139
(k 0 0 0x0)
(br 85
(k 1 0 0x97)
(k 5 22 0x974949392b23224c2f9672264049e8790e22142049b085294d708f09f35ca71074bc4a8e907b3ec35c99))))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed2_1 : ClosedState 0 238 (0x200000200000000000000000000210004000001040000000000000000001, 0x412000090412010c5049240040000000000000000000000) :=
(br 146
(br 145
(k 5 12 0x17729e584d757cac99b0615c4b986da5e4c4648979e645c3eced)
(br 121
(k 3 4 0x4cc7313341c9392f)
(br 100
(k 2 2 0x2622854f)
(br 184
(k 2 1 0x17335d17)
(br 24
(k 2 1 0x988cf)
(br 82
(k 2 2 0x41ca7873)
(k 5 14 0xb598f53c129aeb08510e22e69884dd312c436d850d75f44dd790e9504266a693b2fa1a57f0bb3b44ad59)))))))
(br 116
(br 106
(k 3 3 0x9998e1ae5d8e1)
(br 118
(k 1 0 0x113)
(br 149
(k 3 3 0x12339c6b8fb)
(br 133
(k 4 7 0xb394d28656435d1925e0e662941)
(br 131
(k 2 1 0x49d41)
(br 128
(k 2 2 0x4f462927)
(br 125
(k 3 4 0xe115624c528e7)
(br 160
(k 2 1 0x6d8bf)
(k 5 10 0x1231261366d9190e110e2c4d70bb2fc2945c8a12e236ce712314a62853a5e1b626698a2626631499)))))))))
(br 121
(k 5 14 0x26d4b08cbf46445cb910e504938919b64bc56d052560b1464cf0c912733c6da663162bea192f256858e1)
(br 130
(k 4 7 0x45cc94bcc71329e8b91626048c931)
(br 66
(k 4 6 0x282839ae1e51914233c5c931)
(br 106
(k 4 9 0x11349c1935d3522e604528109c25c49e89b)
(br 158
(k 4 6 0x1f626438507312564be965)
(k 5 14 0x254bc9351cc5f35c4d4e109929435c950e133c35c871192fc584b941c23d7112f62445d310999ae58959))))))))

set_option maxHeartbeats 0 in
private theorem closed2_2 : ClosedState 0 238 (0x200000001000000000000004000210004000001040000000000000000001, 0x2000000412000090412010c5049240040000000000000000000000) :=
(br 116
(k 4 9 0x13129a2ec6a97f0d759c5c52f18a4643cd27)
(br 152
(k 3 3 0xc51e44f91e44cdb)
(br 160
(k 4 10 0x6791e5c9131aa31c5d86114a25c64881)
(k 5 13 0x2e244c9e9732b641ca5a2e5345c5230c94dc628692e6b08c4a5e22e2955908d10a1c4b911329a93919))))

set_option maxHeartbeats 0 in
private theorem closed2_3 : ClosedState 0 238 (0x200000001000000000000000000210004000001040000000000000000001, 0x2000000412000090452010c5049240040000000000000000000000) :=
(br 121
(br 112
(k 1 0 0xe7)
(br 76
(k 2 1 0x528d7)
(br 139
(k 3 3 0x52d892fc97959)
(br 82
(k 3 5 0x61404e925e2fc6a871)
(k 5 11 0x21d1933c73858a0e4bc35d0117e26687898a0a1ae3245f9011aa41c9b0c926235ca7)))))
(br 116
(br 118
(k 0 0 0x0)
(br 76
(k 1 0 0x13d)
(br 92
(k 1 0 0x105)
(k 5 17 0x1b68986da1e638d720e1368c8871ce27c36c8b1312027d85d95631436c730989052eca50d72c429cbf))))
(br 152
(k 2 1 0x708cf)
(br 92
(k 2 2 0x2141a919)
(br 131
(br 158
(k 2 1 0x49919)
(br 112
(k 2 2 0x404938d5)
(br 172
(k 2 1 0x95933)
(br 88
(k 2 1 0x10113471)
(br 109
(k 2 1 0xbc901)
(br 151
(k 2 2 0x49c5289b)
(k 5 16 0x2fc429ae29c1ac99094479891aa1ae4a880b023ec4056705d92a308465011e4294c50bf20421ca1)))))))
(br 166
(k 4 9 0x192464a0905135604588879c26a4b8937)
(br 158
(k 3 5 0x5844c92b312564414d5)
(br 128
(k 2 2 0x2549a913)
(br 184
(k 1 0 0x141)
(k 5 20 0x4a9aab5a324dc7390b22ea09431612843c8812b20144d8bf14141435d810d50d5414e114a26ad48b1))))))))))

set_option maxHeartbeats 0 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000200000000000000000210004000001040000000000000000001, 0x2010000412000090412010c5049240040000000000000000000000) :=
(br 146
(k 5 9 0x53cdb14289867972136648f305fb2a27c649ae2823b4a198929458531)
(br 116
(k 5 12 0x95a7a504798859ae1aea390110129442cd51f614e6286d8c6a625c8ed)
(br 152
(k 1 0 0xf3)
(br 107
(k 2 2 0x4ac898f3)
(br 92
(k 3 2 0x1c23cc21561)
(br 130
(k 4 7 0x17125e22ea095917e3cc8c8b1)
(k 5 16 0x8c89b17e2cc628fb1b626a808a08f311e564a5162284504e1089af25652f11350c4bd711714f43ed89)))))))

set_option maxHeartbeats 0 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000008000000000210004000001040000000000000000001, 0x2012000412000090412010c5049240040000000000000000000000) :=
(br 107
(k 5 16 0xcf46474874a16284ca96b1412328091327a29cc49711354c4958fb0a527a5f525)
(br 76
(k 4 11 0x418e1246314598ab1e624e3b4bf2e22c467925)
(br 112
(k 4 6 0x1e64bc3550f2562cc918b1)
(br 92
(k 5 9 0x8b90513e3cc3cc6789f4c47383088388a45d4111a29449451)
(br 98
(k 2 1 0x98971)
(br 152
(k 0 0 0x0)
(br 121
(k 2 2 0x29c808cf)
(br 57
(k 3 4 0x294bf1aa33c494db)
(br 100
(k 1 0 0xa1)
(br 146
(k 4 7 0xb10d65d9411da33c5097f)
(k 5 14 0xe32ce53c67a3231c858ed27a3a5610c7404538529052fc388b31415c4508b1)))))))))))

set_option maxHeartbeats 0 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000000000210004000001040000000000000000001, 0x2012000412080090412010c5049240040000000000000000000000) :=
(br 189
(br 118
(k 3 2 0x6aaf228525)
(br 51
(br 128
(k 3 4 0x12723252cb6961)
(br 99
(k 4 7 0x12f2163548991716149471907)
(k 5 12 0x2be3eca083d92545c7389aa0e24a799650f351c3ece90d70d73844094e18420c6285b1c22cc99)))
(br 76
(k 4 9 0x42c9290527a5c4528e1119404678b1)
(br 106
(k 4 5 0x12b73cac94117f2868c971)
(k 5 14 0x215311311c25387b0a6a08b12f2624b0a4a2627d842a0a38c839350e91f6808414839f649471)))))
(br 210
(br 118
(k 2 1 0x68559)
(k 5 11 0x262538db2be2be7da5e4d445cd506b9aa95880a0e12f4d499080af24ac9a8e92b28c8509312165f525))
(br 51
(br 92
(k 3 5 0x9790718a494308ed)
(br 112
(k 2 2 0x4f480931)
(br 54
(k 4 9 0x2c4508c912a24a6a8c520a3b480869)
(k 5 12 0x9517e24a648988e65642353d14a17e828539c60e66785f86109a1a48719d2ca58826869262294bb))))
(br 66
(k 5 12 0xc511e1d26b84a99e39c4948712736c3151912757c33c6da0a2645f48ca0e2e2384d5)
(br 93
(k 3 3 0x2623ec538ed)
(br 100
(k 2 1 0x6a925)
(br 128
(k 2 2 0x6c44c8c5)
(k 5 14 0x21c8f584629e6684b29712b22545f4e90c524a8c8e114129422c7da0a20a3148c9aa16249499))))))))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000000000000210004000001040000000000000000001, 0x12000090412010c5049240040000000000000000000000) :=
(br 186
closed2_0
(br 213
closed2_1
(br 204
(br 146
closed2_2
closed2_3)
(br 201
closed2_4
(br 171
closed2_5
closed2_6)))))
set_option maxHeartbeats 0 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000008000000210004020001000020000000000000001, 0x10000010412010c5049240040000000000000000000000) :=
(br 95
(k 4 8 0x132b293d45c7192b0c2494918bb)
(br 85
(k 0 0 0x0)
(br 93
(k 1 0 0x5f)
(br 131
(k 1 0 0xdb)
(br 113
(k 0 0 0x0)
(br 57
(k 3 4 0x2f4d710f2944d8c9)
(k 5 13 0xfb35c8b13d494a7831a2e21e4889a9aa2623f941035c9f2c53311d2664ac98a0213e8584ccc525c2c4c9)))))))

set_option maxHeartbeats 0 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000008000000210004020001000000000000000000001, 0x10000010412010c5049240040000020000000000000000) :=
(br 52
(br 112
(k 2 2 0x45c878bd)
(br 83
(k 3 2 0x17a18c33d25)
(br 48
(k 5 14 0x2e29890138a5f491975042474104a5113534488bca4a14a628d5)
(br 57
(k 5 15 0x324678d63ec9a90b26e558a10679563b88b11e14c38c9288b1021fcbf13611e62907)
(br 98
(k 3 3 0x2646d93e458cf)
(br 133
(k 3 6 0x26a5f87f15627c5d8cf)
(k 5 8 0x1564f976214ab38c298451ac9126a718812fc22c8c86aa26678898bf1fc2e29ea4a15633cfb)))))))
(br 182
(br 145
(k 0 0 0x0)
(br 112
(k 2 1 0x9a93d)
(br 149
(k 2 1 0x67919)
(br 167
(k 1 0 0x135)
(br 77
(k 4 9 0x9e92f15643cbc8531b641c538d7)
(br 83
(k 2 1 0x13124517)
(k 5 14 0x979551565e4b988ba2657c83b0645caf87f1162245e9771ae56d4129a4dc504a6a3214a4c535)))))))
(br 83
(k 4 13 0x1c20d9171f623cd712e2fc8793704638c3990b)
(br 26
(br 107
(k 4 8 0x6b11e624398fb1161b6264798fb3145d941)
(k 5 11 0xbe5f9890ee312878fb09914a9a88990f31427ce10aa94a3ec70a0e17e3993d))
(br 158
(k 1 0 0x8b)
(k 5 19 0x35cc528e4bc8b907112244708bd0c613e5894121648c5d8ab1312025f8a697f38c35c488809c22c48d))))))

set_option maxHeartbeats 0 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000008000000212004000001000000000000000000001, 0x10000010412010c5049260040000000000000000000000) :=
(br 139
(k 5 20 0x43c9b94a494be8931c251c42d7560c9392326632a808ab112584438324bf50450d2f20e2028e959)
(br 146
(k 3 5 0x35caf9072b650c41cbf)
(k 5 21 0x5fa0236c5c8ab4746797d2da624959592c23a4a393721643c5c50510f4c4a0923)))

set_option maxHeartbeats 0 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000008000000210104000001000000000000000000001, 0x10000010412010c7049260040000000000000000000000) :=
(br 107
(k 5 15 0x27a22448d331c25d8371322325388ca1e17a4b84c97e22cb295b11340448c9f)
(br 146
(k 2 1 0x3b4bf)
(br 94
(k 4 10 0x23223c4390728259439d0517e3b485913)
(br 106
(k 3 3 0x1723ec9e905)
(br 125
(k 1 0 0x107)
(br 128
(k 1 0 0x10f)
(br 92
(k 3 4 0x919b64c4708ab)
(k 5 19 0x262605192462949d9652b65c4aa94709931449d2f1194ac49d0712318a879330c544c768e1))))))))

set_option maxHeartbeats 0 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000008000000610004000001000000000000000000001, 0x10000010412010c7149260040000000000000000000000) :=
(k 5 25 0xbd45c9f24e274ac9812624649b8a513625c5c867aca4ac5f867a1622e5889919248c5391d1b6302878e7)

set_option maxHeartbeats 0 in
private theorem closed3_5 : ClosedState 0 238 (0x200000000000000000008100000210004000001000000000000000000001, 0x10000010412014c7149260040000000000000000000000) :=
(k 5 16 0x71a2e2fc6791e3ec6b9332ca4d4a38aaa161f66d93721e4ac73919)

set_option maxHeartbeats 0 in
private theorem closed3_6 : ClosedState 0 238 (0x200000000000000000008000000a10004000001000000000000000000001, 0x10000011412014c7149260040000000000000000000000) :=
(br 112
(k 0 0 0x0)
(br 125
(k 3 6 0x1da51c9e91717a26d61)
(br 107
(k 5 15 0x15b5ad3524e6d89a92626c224bb1724f4438bd127504a792b24a27a8b89a91327a54d33)
(br 94
(k 3 4 0x11323a2fc6293d)
(br 106
(k 4 9 0x38cbb10245c9992725656c5093d)
(br 153
(k 2 1 0x558e7)
(br 160
(k 4 8 0x464db404719b52b645c95947)
(br 92
(k 3 5 0x4f4db26a1c4488e7)
(k 5 18 0xce359da53c4d92f11e4dc2326d93229c8b862ab61629285dac214a718711132849582657924427d27)))))))))

set_option maxHeartbeats 0 in
private theorem closed3_7 : ClosedState 0 238 (0x200000000000000000008000000210004000001000000000000000000001, 0x1000001141201cc7149260040000000000000000000000) :=
(br 115
(k 2 1 0x5e8c5)
(br 83
(k 5 15 0x1ae3148c8929621625e8999f642c718c921e2fc495272b238480935)
(br 135
(k 5 18 0x3551935c648a50ca244b88e12022c45f8bd10a4ac4d91712f4f49191d)
(br 142
(k 4 7 0x33d251b6b88910732c470901)
(br 133
(k 2 1 0x6a8bf)
(br 128
(k 3 2 0x22e31425cbf)
(br 112
(k 0 0 0x0)
(br 146
(br 153
(k 4 5 0x91a46b08c1a264bca194d)
(br 107
(k 5 14 0x15f0a5894f41f82052358457ccf0d625cc093b29a464a089f)
(br 145
(k 2 1 0x5e4ed)
(br 125
(k 1 0 0x117)
(br 66
(k 4 8 0x226559c636caa93710626c52919)
(br 100
(k 0 0 0x0)
(br 149
(k 1 0 0x15b)
(k 5 12 0x22e464b09272f24dcadac255caf95326e624a08af9172ee59c9bae25f963067a266a88baaa22e36c83))))))))
(br 95
(k 0 0 0x0)
(br 158
(k 0 0 0x0)
(br 88
(k 0 0 0x0)
(br 184
(k 0 0 0x0)
(br 94
(k 0 0 0x0)
(br 80
(k 1 0 0x113)
(br 145
(k 1 0 0xd7)
(br 72
(k 1 0 0xd5)
(br 103
(k 4 7 0xb19aa9a873352214648c5)
(k 5 21 0xdb2a63141ca6621cb69272ae554a794317f594958fb2b24bcd52b63b4718ab))))))))))))))))))

private theorem closed3 : ClosedState 0 238 (0x200000000000000000008000000210004000001000000000000000000001, 0x10000010412010c5049240040000000000000000000000) :=
(br 101
(br 65
closed3_0
closed3_1)
(br 121
closed3_2
(br 116
closed3_3
(br 130
closed3_4
(br 152
closed3_5
(br 131
closed3_6
closed3_7))))))
set_option maxHeartbeats 0 in
private theorem closed4_0 : ClosedState 0 238 (0x200000000000000000000040001210004000200000001000000000000001, 0xc5049248041040000000040000000000) :=
(br 113
(br 74
(k 4 6 0xaf13e15a7388f17e47c39d17)
(br 100
(k 4 8 0x488ed5943088109a1d453845)
(k 5 14 0x2945690e3ed4311e15a2386d9c22bc36ca10bf45c9985293614a4f85105297e73921)))
(br 106
(br 86
(k 4 7 0x4bd110af484529911a21c45c491)
(br 104
(k 4 10 0xf728c958cf22e4cc244af28a3ec838b3)
(br 112
(k 4 6 0x959128f9210821343a881)
(br 64
(k 0 0 0x0)
(br 164
(k 0 0 0x0)
(br 144
(k 1 0 0x155)
(br 81
(k 4 7 0x25647cb88bd14a33c448ed)
(br 94
(k 0 0 0x0)
(br 74
(k 4 9 0x83a86938d71ee51cc08839f654c8f945)
(k 5 16 0x93a2249ca52442953308a0e23095312551449caf08e42cb684d0ea604da8b3))))))))))
(k 5 11 0x952a6205452946486597a4e48886795a11c26c8595515325430c4d9272848f04491e3b47108f05d204e1)))

set_option maxHeartbeats 0 in
private theorem closed4_1 : ClosedState 0 238 (0x200000000000000040040000001210004000200000001000000000000001, 0x400000c5049248041040000000040000000000) :=
(br 106
(k 3 3 0x18a24452965)
(br 100
(k 2 1 0x294cb)
(br 34
(k 4 7 0x858e116623c194409961424e4a68492f446949)
(br 64
(k 2 1 0x9e8a1)
(br 80
(k 4 9 0xd0a724f44784e48f2f4768d12c227a7094d)
(k 5 9 0x4888d98a236528235612b28388db12988cf24a23c269611c4a68469a20cb2949f))))))

set_option maxHeartbeats 0 in
private theorem closed4_2 : ClosedState 0 238 (0x200000000000000040000000001210004000200000001000000000000001, 0x400400000c5049248041040000000040000000000) :=
(br 141
(br 139
(k 3 3 0x13148c9c92f)
(br 144
(k 4 7 0xa89ce53ca385fa3e3b467907)
(br 136
(k 3 3 0x17e354aa8fb)
(br 166
(k 3 3 0x12f20e4c45a4cf)
(br 103
(k 1 0 0x165)
(br 106
(k 2 1 0x4bd69)
(br 225
(k 5 15 0x2fe829130e24ecb492326242c2ce5390547c4998f0e72fca7851a5e17e29cc5)
(k 4 8 0x12293b42344c892f2aa314708ed))))))))
(br 113
(br 112
(k 1 0 0x127)
(br 98
(k 2 1 0x6d8bf)
(br 168
(k 3 3 0x98af649c22521)
(br 100
(k 4 10 0x47c9f851922594659170e223e4fc9c8c23b422881)
(k 5 12 0x2947695a494b689f112244d513136c828a194232c354d1)))))
(br 82
(k 5 20 0x5f89f28e5949793f0fe4e40a4768e2384a888912220e618fb354315693522849e931)
(br 80
(br 72
(k 1 0 0x75)
(br 29
(k 2 2 0xd262925)
(br 190
(k 2 1 0x524c5)
(k 5 17 0xc331423869136384d72c247c7d9071023b41d4cf1ce27c4e4659c21044d8fe09423c5e8b61c41d4ad))))
(br 100
(k 4 9 0x308c51da5948287509a32c988bd)
(br 79
(k 2 1 0x9124525)
(br 83
(k 3 3 0x2046517aa98c5)
(br 106
(k 5 14 0x5e9462cc890fe24447cbdaa245c4e5a11494bc64492a4224eb495a1463085eaca1867688392516662845)
(k 3 4 0x1c2628bd0752b433cb3)))))))))

set_option maxHeartbeats 0 in
private theorem closed4_3 : ClosedState 0 238 (0x200000000000000000000000001210004000200000001000000000000001, 0x400000400000c5049248041040000000040000000000) :=
(br 162
(br 115
(k 4 11 0xb2a0e2846b8811222cc4d8c92e23845cd31)
(br 131
(br 104
(k 1 0 0xc3)
(br 64
(k 3 5 0x5447693d3521da508cf)
(k 5 14 0x2f46d8cf0e222e6b8c312221c5289f09211b2955109517a46cd50c309b314528cf1aa54471a4217a29465)))
(br 106
(k 5 13 0x6289f117294225650fe2ca8984a8a511b594b9897a465f86291e2cc44cd709a2f47d8cf)
(br 107
(k 4 7 0x8b99630c4989b0e223423cc5)
(br 163
(k 1 0 0x11b)
(br 146
(k 3 5 0x5291b27a36c6189f)
(br 125
(k 1 0 0xc9)
(br 95
(k 5 15 0x21648cb489f2924749793b126224468c51b633caf8d1)
(k 5 13 0x415211c21c24783293e6597309133c9191d0974ac6d8979432268d8c30cb27e27ce3)))))))))
(br 141
(br 98
(k 3 3 0x711c225e908bf)
(br 144
(k 2 2 0x584a68ed)
(br 113
(k 3 3 0x2d22fc9f917)
(k 5 14 0x1ce1a4578cb22e14a8391f1361942d2388752922f42896121c28ccf111354294e116942c28cbf))))
(br 106
(br 82
(k 2 2 0x242aa889)
(br 118
(k 2 1 0x95921)
(k 5 15 0x554bf11f33c838d7048aca5783a93e2cc1d4ad1394442248891a24ad08448e21227087098a12a53521)))
(k 5 11 0x2725546d8da992494b68a11a226c628b68c532c32ce1))))

private theorem closed4 : ClosedState 0 238 (0x200000000000000000000000001210004000200000001000000000000001, 0xc5049248041040000000040000000000) :=
(br 150
closed4_0
(br 174
(br 162
closed4_1
closed4_2)
closed4_3))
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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, true), (142, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, true), (132, false), (144, false), (150, true), (112, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, false), (177, false), (78, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, false), (150, false), (156, false), (180, false), (141, false), (105, false), (159, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, false), (99, false), (93, true), (78, false), (42, false), (60, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2.result
