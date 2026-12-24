import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for fixed cells with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000000001210004024001000000000000000000001, 0x8c5049440040000000000000000000000) :=
(br 144
(br 158
(k 2 1 0x294bd)
(br 107
(k 3 5 0x4f93122e49464873)
(br 142
(k 2 1 0x2ad33)
(br 176
(k 3 5 0x2bc418cf0e361c7b96d)
(k 5 11 0x10510627c56d4511b0e6aa895a462aa388db0c73dc4dce319e12b494919171924dcab)))))
(br 152
(br 139
(k 5 11 0x38c8f0f622c649231361dc22c250f720c2ac950c915627c6d)
(k 5 9 0x2464fa5e42ca193f10b3dc5c47b9b625ea284f88b0388e64b99e21627cd7))
(br 40
(k 5 14 0x1ae9286b29e50cb69550c74742ac9ba2e5648dac26448289f)
(br 200
(k 5 11 0x678f722638c17a998ab45c2ed2f0d747c2851b2ca264b88a5)
(br 130
(k 4 12 0x2723dc8e9232846851728647c9796d2ca26e9e899)
(br 82
(k 1 0 0x11d)
(br 158
(k 5 11 0x27236c35d1725e4791d0fe4fc35ccf15e2d65583912f36d61)
(br 79
(k 4 9 0x1042846d284a59132464ac3287712ea289b)
(br 170
(k 3 3 0x2643884ca1622e38cc9)
(br 146
(k 5 12 0x4dc0fc42c978d68592f09a23c9b8cf27e4b857a46b08b0a3617a69831)
(k 4 7 0x16127e9b87da464749592f12f44d45)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000004000001210004020001000000000000000000001, 0x8c5049444040000000000000000000000) :=
(br 109
(br 82
(k 3 3 0x11f2444191d)
(br 130
(k 1 0 0x139)
(br 170
(k 1 0 0xc7)
(br 61
(k 2 2 0x474b5891)
(br 87
(k 1 0 0x95)
(br 74
(k 1 0 0xab)
(br 46
(k 4 13 0x35c8123e0843383508a23c8993f11638c67891)
(k 5 15 0xab23e224a08a70ab33c6914e3848588f1c633cc89410e21ae8f913272328559222664e499))))))))
(br 103
(br 86
(k 2 1 0x284e3)
(br 113
(k 2 2 0x32248939)
(k 5 10 0xb585d0ba2297a0f61a94132225655870851282244390651ae28a5d86d2041aeb094e28a38505)))
(br 85
(k 5 10 0x12b1c6484418a522e0a52624bd3911f4acf745caf94f25e23c4b93f1029984a859ac28e86391711e5fd0b)
(br 133
(br 172
(k 3 3 0x638ba534e1)
(br 82
(k 4 6 0x26e4fc31cf722e4bcba88f)
(br 74
(k 0 0 0x0)
(br 113
(k 2 1 0x568bf)
(k 5 17 0xbd50cbb29e4bcb187b5ac98892a4220c9f91f20a2d6958b0aaa0bd5acad26e24a342264bea8a41481)))))
(br 146
(k 0 0 0x0)
(br 74
(k 2 2 0x1c652937)
(br 143
(k 4 6 0x14e578f612ccc8d745c4e537)
(k 5 13 0x514e323a5f91e639761b45688b14f0ce4fc4b8bf2f423cd715e20a4749912117a53853a6e8b92b))))))))

set_option maxHeartbeats 0 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000001210004020001000100000000000000001, 0x40000008c5049444040000000000000000000000) :=
(br 82
(k 5 11 0x31c578f64851f2ac610ab28c2fc9b1391dc22e4890b23c4188b1390a31c49f06382947cfb)
(br 74
(k 2 1 0x2fcdb)
(br 86
(k 2 1 0x63881)
(br 170
(k 4 11 0x2ea0a4f8911b63dc6b9610e61346391b)
(br 112
(k 3 2 0x5da563280d)
(br 87
(k 2 1 0x9287b)
(k 5 9 0x26c2e93612c488ab0711cc3d8ca0e6194678ab0ae1c46d051936494810ab1362046d85f93e0f505)))))))

set_option maxHeartbeats 0 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000400000000001210004020001000000000000000000001, 0x40000008c5049444040000100000000000000000) :=
(br 48
(br 103
(k 5 10 0x458e60e28286b932176478ab0be1565786b8ca38438491)
(br 143
(k 3 4 0xab30a4b48b92b)
(k 5 16 0x2464742ad5f27e385332824b4a28bb2861ee9591b0c71ae8b8988ab1b650d7f12544c2ecfb)))
(br 18
(br 146
(k 3 4 0xcf27e368992447b8ab)
(br 82
(k 2 1 0xa2891)
(br 46
(k 4 8 0x20a3896119229c6ba8a0845e851)
(k 5 13 0x1c69ca3e5f45d92b14548c8b8a0ab21c6aa86d87147412c6449924448d1b1051ee35cc9))))
(br 38
(br 100
(k 2 1 0xb091b)
(k 5 13 0xc74c47b87f14536d7f17f2f4488a7116116244cf0cf1dc176d5a460e2294b08c724a14a3b93e19e2ecfb))
(br 72
(k 1 0 0xbd)
(br 79
(k 5 16 0x13f23e45c558e313620c8594d0a66244b80d04220498925)
(k 5 14 0x48c708a311e0f44a85d0a25544091d1ae2ec4c45f8d7324204a5))))))

set_option maxHeartbeats 0 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000100000000000001210004020001000000000000000000001, 0x4000040000008c5049444040000100000000000000000) :=
(br 74
(k 4 6 0x989c69692128a1c4568d7)
(br 86
(k 4 7 0x242328a127ca1a4a32420505)
(br 28
(br 166
(k 2 1 0x3245d)
(br 72
(k 2 1 0x25184a5)
(k 5 15 0x1b45589f0625d42886104a41434921204ac91d20a47ca793f2e22c23092d2da644708ca14a1b435)))
(br 113
(k 2 2 0x5348f8bb)
(br 143
(k 3 5 0x1224084d0d227c2aca5)
(br 137
(k 3 3 0x1ee35c9b945)
(br 38
(k 4 8 0xa74946d8c926235d0b0929b67b8e1091145194cf)
(k 5 13 0x35c5591d17656cc294f20a32433cfb1254dc708b894a12142d55))))))))

set_option maxHeartbeats 0 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000000001210004020001000000000000000000001, 0x1004000040000008c5049444040000100000000000000000) :=
(br 50
(k 0 0 0x0)
(br 86
(k 1 0 0x81)
(br 54
(br 74
(k 1 0 0x105)
(br 123
(k 0 0 0x0)
(br 170
(k 3 3 0x2161344089f)
(k 5 13 0x4b1ae5d43d8b09922445391d25a2644cc2684ac4192d1142652542c7186b91d45d8d27e25a8f959))))
(br 218
(k 4 9 0x4948285d94a3084a9ee27c564810a542c3c93f)
(br 146
(k 5 16 0x29455c649021761a92b14a85852a6638c38d1f1844c4110a50e433c1b0a20944dd050cf27c4c8ab)
(br 28
(k 5 19 0xd492a474a506214448841156534708a719e3244f84897a0440f628c108f734a0f44558440991)
(br 123
(k 3 2 0x5d4e363428505)
(br 82
(k 4 9 0x1c65d45d8c25f87195e0e24f8a298e4744c991)
(br 170
(k 3 6 0x995145d20a3846d89f)
(br 210
(k 0 0 0x0)
(br 113
(k 4 11 0xc21ec4c8831224e4968812b227c5593f)
(k 5 14 0x2ed31184a692d10217a192684cf2f45d8c722e05d33d1318d134558c24dc2eca712a4fd45))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000000001210404000005000000000000000000001, 0x8c5049460040000000000000000000000) :=
(k 3 3 0x4844150448899)

set_option maxHeartbeats 0 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000000000001610004000005000000000000000000001, 0x8c5449460040000000000000000000000) :=
(br 100
(k 1 0 0x9d)
(br 186
(k 5 13 0x2425341488b3422cca09310412e4504bd2465f463899)
(br 170
(k 2 1 0x4f4e7)
(br 145
(k 1 0 0x9d)
(br 156
(k 5 12 0x2f5536357d0720f4468b5ae227c498244a692737a9e99e384c0941)
(br 94
(k 2 2 0x4a1b53d)
(br 161
(k 1 0 0x121)
(br 68
(k 2 1 0x1c54d)
(br 95
(k 2 1 0xbc931)
(br 141
(k 2 2 0x14d274cf)
(br 92
(k 1 0 0x81)
(br 171
(k 1 0 0x14d)
(br 28
(k 3 4 0x14d2bd31052104cf)
(k 5 13 0x29a5f4bb2562cc2bce30e310223495ad66786393e26447c5188f2564991d13d1b433d25))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000000001210004000005000000000000000000001, 0xcc5449460040000000000000000000000) :=
(br 78
(k 4 13 0x648811321940a82d06a0e4a38e71265b4a08e1)
(br 26
(k 1 0 0x155)
(br 68
(k 5 16 0x3d89f5ac398d71222f4ca9553424b4a094710224c738e1)
(br 170
(k 5 15 0x7318e6488f23651c8b87b1022e4738bb1262641c8e1)
(br 186
(br 166
(k 0 0 0x0)
(br 160
(k 0 0 0x0)
(br 73
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 208
(k 0 0 0x0)
(br 182
(k 0 0 0x0)
(br 150
(k 1 0 0xcf)
(br 100
(k 4 7 0x2a633c7b94b28628463881)
(k 5 15 0x53a7a33ce89c535a654b88150cf6344951d1ce264708810c4a7a45cb88e727232a918991c22f465)))))))))
(br 182
(k 0 0 0x0)
(br 160
(k 0 0 0x0)
(br 208
(k 0 0 0x0)
(br 74
(k 0 0 0x0)
(br 76
(k 3 3 0xcf584c492d)
(br 100
(k 4 9 0x718a70d21e45091b18e20496839)
(br 79
(k 2 1 0x67865)
(br 145
(k 0 0 0x0)
(br 38
(k 3 3 0x204811941288d)
(br 10
(k 0 0 0x0)
(br 184
(k 0 0 0x0)
(br 152
(k 1 0 0x127)
(k 5 18 0x17a508830a1114188690ca474285391215343883681a27ada88107a27a96811447a7a28448b1a04a46981))))))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000040000000000001210004000001200000000000000000001, 0x8c5049460044000000000000000000000) :=
(br 146
(br 152
(k 3 4 0x2ae62aaa50ca58d7)
(br 144
(k 4 7 0x17124e62c8d97d2a62aa648d7)
(br 82
(k 3 5 0x4085d0764bc9e839)
(br 64
(k 4 13 0x4f4d723a3249794b23e50c969553125641c8a1)
(br 92
(k 1 0 0x181)
(br 143
(k 4 9 0x3989916652c1c93d11a21c5e981)
(br 192
(k 2 2 0x4ec508d7)
(br 70
(k 3 4 0x1331c642c7b8bd)
(k 5 10 0x978cf13e1ae5f8389920e2448648722cc1e44bc6b9272362ac71314324a10f710e4744f9b13224f4bd)))))))))
(br 92
(k 4 5 0x25652861294bf1ae1444f465)
(br 141
(k 5 15 0x4acd099121629c908b32c220c4a88faaa5e47684d98a29a9891d)
(br 169
(k 4 7 0x6391d08135c558c925e38c324cf)
(br 107
(k 5 19 0x4f8c525a52c959212ae474be95511a3244a923166384438a194d57c738cf)
(br 65
(k 5 15 0x3dc32a72628e711a42c909571c25346488717a204598259470ae2043d8e110e234c7)
(br 166
(k 3 5 0x1791362f4671948e895)
(br 74
(k 2 1 0x718bf)
(br 112
(k 2 1 0x174a5)
(br 103
(k 2 2 0x314558e3)
(br 79
(k 5 15 0x65594b092b1ce23e7187f1cc4691d282204448719da26455887)
(br 149
(k 1 0 0x139)
(br 176
(k 2 1 0x338c5)
(k 5 12 0x3249e890a3a29656d050c950c48c9d957554324bf9c627244c6714e484aa94318a12cc70fe47547))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000040001210004000001200000000000000000001, 0x400000000000008c5049460044000000000000000000000) :=
(br 74
(k 4 7 0x324bf4e46d88f1665346b899)
(br 118
(k 3 2 0x9e9328f92b)
(br 156
(br 218
(k 4 9 0x8ab2a62184488a11c22cc64889)
(br 232
(k 1 0 0x125)
(br 8
(k 5 16 0x244c71362f4d08d7132b28a11c221c599371924bc67955)
(br 208
(k 1 0 0x89)
(k 5 19 0x92a8e9187da8260470aca4ac308b2956246a991d29a57c38c538bf3025351f1663249785f8ab63467937)))))
(br 76
(k 2 1 0x711c53d)
(br 158
(k 4 8 0xac8d72b657c40a4a1c24c4a0959294aa937)
(br 161
(k 5 12 0x53525112aa96d28208931c64aca262a98529252e4194b3043a4a368a697a192da9a1)
(k 5 11 0x9d849c6154c2844da9a18e5e830a964eca51724aca58cf2aa21c938a122525)))))))

set_option maxHeartbeats 0 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000000000001210004000001200000040000000000001, 0x400000000400008c5049460044000000000000000000000) :=
(br 146
(br 99
(k 5 16 0x8f89f09b584a9853a4e1b67189919e6041dcd725e284174892361129b8a99551ae46cc51390e22853d)
(br 80
(k 1 0 0xcf)
(br 158
(k 3 6 0x38c6d8d726e4bc67921)
(br 94
(k 2 1 0x20cbf)
(k 5 19 0x5597e1e4be84525e18a679230c66047d8d714e31a4687b05b264438db136246314718db1022acb9)))))
(br 202
(k 4 7 0x2c24bcbf1ae3847389123a4a905)
(br 151
(k 4 7 0x504a11c49c91d1323b46d99d)
(br 142
(k 3 4 0xcf15646ca98b9)
(br 152
(k 4 10 0x20a8297e42c6291f2c223e9e85f93646c5c8d7)
(br 143
(k 4 10 0x244711564e40b4951ae2044c88709c922328b9)
(br 103
(k 2 2 0x1054e527)
(br 144
(k 4 9 0x4f8ab11a5f4938e70ca2f476905)
(k 5 9 0x27263aaa35c4e44e4bd4f446d5f10527c415231233b45c87693d13635cc5)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000000001210004000001200000000000000000001, 0x400000000400008c5049460044000000040000000000000) :=
(br 198
(br 64
(k 4 10 0x5097e2ed252ca5547088717229476889)
(br 92
(k 2 1 0x29471)
(br 155
(k 5 14 0x555612e2129412b251c29d7d2da0629e89192a17e7388f29a4bc584bd)
(br 18
(br 74
(k 3 3 0x12f2fc538d7)
(k 5 16 0x23e6494128e4bc308bb05d33c468a70bb39c314d715b24e5f86b96116112292aae2b25982cd255343ecbd))
(k 5 12 0x3245d847ac238caa8bd1325045649e9562544954d302a98e71c651c088bd1da224aa89518a53557)))))
(br 142
(k 4 10 0x55a4a534c71f64acd09472364f45c981)
(br 112
(k 3 4 0x4aa7235c5e923)
(br 156
(br 118
(k 2 1 0xb8891)
(br 208
(k 3 2 0x13d1e441531)
(br 146
(k 4 8 0x4f8ba35ca98ab0a2244da865)
(k 5 12 0x44aca47d4d1422f4c88c2a465f48d89511f1ce57c9b93d5545944c50560444d61))))
(br 141
(k 1 0 0x87)
(br 72
(k 4 8 0xbc93d12a298a51323b4d088b)
(k 5 22 0x7ba4a9991f1ae39c978a728e5b4829593422f4468950ca0e44496529a0e752c97a7a08d49523)))))))

set_option maxHeartbeats 0 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000000201210004000001000800000000000000001, 0x8c5049460044200000000000000000000) :=
(br 78
(k 5 18 0x8992523e2c2a096530e4dc9393f29655c20a638da1fc4c89514a314988bf)
(br 93
(k 5 10 0x638cf514928a70c547c4c4a0b0226233d170bd2bcc3927)
(br 144
(k 1 0 0x155)
(br 156
(br 103
(k 3 3 0x4c5911148f925)
(k 5 18 0x2945e98f2be5349793726263863a3e494828950c70ce628ab22e26e538b30439c647cbf))
(br 98
(k 3 5 0xa391720a2f4558cf)
(br 99
(k 5 14 0x898832464dc1c491132a291f0895344ed652622764dd250833b4c0927)
(k 5 14 0x38d452fc9124a3845097a3b4b093129a6945c83faea2cc4a88f90b0f656c8b92311a24ca38a71da39d55)))))))

set_option maxHeartbeats 0 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000000001210004000001004800000000000000001, 0x2008c5049460044200000000000000000000) :=
(k 5 15 0x5d94d12e51c969551f64dca28e316611f4bcbf22e39c418d7)

set_option maxHeartbeats 0 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000080001210004000001000800000000000000001, 0x2008c5049460044204000000000000000000) :=
(br 93
(br 118
(k 2 1 0x58513)
(br 125
(k 1 0 0xaf)
(br 150
(k 3 5 0x9e98b17251c63939)
(br 143
(k 2 1 0xbd939)
(br 123
(k 1 0 0x143)
(br 163
(k 3 4 0xa2ae648c53943)
(br 105
(k 2 1 0x1e945)
(k 5 12 0x9f26624c28a999b661c9f98d2e6a29870d645c829411732be8999e1b6988af0931b62fcc510513351539))))))))
(br 79
(br 166
(k 3 5 0xbc8e11224e455899)
(br 118
(k 1 0 0xc5)
(br 76
(k 3 5 0x358ab13634c5e863)
(br 125
(k 1 0 0xa5)
(br 83
(k 2 1 0x998db)
(br 150
(k 2 2 0x4cc31853)
(k 5 11 0x42c9d5c51f494698f728e5b434c62a0a052195410c718ab083588120a294a396d282068899371ee47d39)))))))
(br 92
(k 2 1 0x82845)
(br 95
(k 3 3 0x4b54524a488ed)
(br 89
(k 2 2 0x31448879)
(br 85
(k 3 5 0xbd47cc524a5e485889)
(br 125
(k 1 0 0xcf)
(br 146
(k 1 0 0x18d)
(k 5 21 0x1a63dc628db1ce4e93319e59cbc8872864dc5393b1ee2447692d0f612c4dd2312342c939210db47cc7)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000000001210004000001400800000000000000001, 0x802008c5049460044204000000000000000000) :=
(br 92
(k 0 0 0x0)
(br 78
(k 1 0 0x71)
(br 163
(k 1 0 0x171)
(br 144
(k 1 0 0x145)
(br 112
(k 0 0 0x0)
(br 64
(k 1 0 0xc7)
(br 160
(k 1 0 0x105)
(br 162
(k 1 0 0x171)
(k 5 14 0x1392fc9931d712164f43b59117e2657127a6447687a16c4b53312555cd0830b0227c4c4ab899314244bd)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000000001210004000401000800000000000000001, 0x802008c5049460044604000000000000000000) :=
(br 118
(k 0 0 0x0)
(br 73
(k 0 0 0x0)
(br 163
(k 0 0 0x0)
(br 198
(k 0 0 0x0)
(br 50
(k 4 11 0x139246694a2aca1b4ac9b518a224a0921)
(br 166
(k 1 0 0x145)
(br 146
(br 72
(k 1 0 0x35)
(k 5 12 0x9ca9644c8296b314918369365081e86d0e443862a420ba1a89911a2724484e4c50965c4e483136a59559))
(k 0 0 0x0))))))))

set_option maxHeartbeats 0 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000000001210004000001080800000000000000001, 0x802008c5049460444604000000000000000000) :=
(br 92
(k 0 0 0x0)
(br 118
(k 0 0 0x0)
(br 146
(br 76
(k 2 1 0x414c5)
(br 78
(k 4 6 0xe248448cbf11a53463887)
(br 70
(k 0 0 0x0)
(br 83
(k 3 5 0x628731ae48c44887)
(br 28
(k 5 15 0x18e2fc0f83d0661747b98d08619c368890f221c06891)
(k 5 15 0xd49021c4908a10f2084088690790a43143d0696341a41a451122368fb0810d64484dcc518e20505))))))
(k 0 0 0x0))))

set_option maxHeartbeats 0 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000000000001210004000001000800000000000000001, 0x802008c5049460444684000000000000000000) :=
(br 166
(br 163
(k 0 0 0x0)
(br 118
(k 0 0 0x0)
(br 89
(k 1 0 0x99)
(br 73
(k 0 0 0x0)
(k 5 24 0x33c4083d91a52c2393720a5ecab8971121cc4d8910c73dc2ecd31575549d8af0912649c9171ce3842bcab)))))
(br 146
(br 109
(br 144
(k 4 7 0x2351f2ecca8ab2fa3dc9d905)
(br 54
(k 5 26 0xe620c9e9132965142893b2aa2e49fac247cc888fb024c44686b99e19e508639361a43d8d320a2ac578c5)
(br 65
(k 4 10 0x55c7b91f27e4e4628ab2760a135d5f09955442d45)
(br 80
(k 2 1 0x21ccf)
(br 143
(k 3 3 0x8715e2e42ed31)
(k 5 9 0x10e3dc9195f2962bc5f9570bf4fc9e99eabaae5150b11ab08678454c4388f719f314d7))))))
(br 170
(k 2 1 0x2e8c5)
(br 145
(k 4 12 0x671222cc328391425e44684d1122e44e8bb)
(br 65
(k 2 1 0x85959)
(br 107
(k 3 5 0x5d1eeb593710e5f50b)
(k 5 13 0x4b5144388117210e468b89222660f4968ab1669c99e0caba89d1391b4578244612642ecc5))))))
(k 4 10 0x2be9394f0cf44c9b893a8e246aaac2414c88ed)))

set_option maxHeartbeats 0 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000000001210004000001004000000000000000001, 0x8c5049460044200800000000000000000) :=
(br 93
(k 0 0 0x0)
(br 72
(k 0 0 0x0)
(k 5 21 0x28248c9b8f71a64bc498e714e0fe6b92d0e72cc991411ae369330834c4908a114523e64838cbf2bca68e1)))

set_option maxHeartbeats 0 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000000001210404000001010000000000000000001, 0x8c5049460044204800000000000000000) :=
(k 5 14 0xe62946389114e2bc4e4b305d2f45148e92d4bc2886d11a274a6881)

set_option maxHeartbeats 0 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000100000000001210004000001010000000000000000001, 0x8c5449460044204800000000000000000) :=
(br 94
(k 5 11 0x2fc6386390624c7d94d2362d6698af13e0e629ccf0fb0673145794d13e4952f)
(br 160
(k 4 9 0xcf104328f715e34ca197527a0654e565)
(br 98
(br 141
(k 3 5 0x23a31c20d4514e3489b)
(br 77
(k 2 2 0x194a287f)
(br 78
(k 4 7 0x13313e27a9593712650ca3945)
(br 75
(k 3 3 0xa2a5e5d473)
(br 163
(k 2 2 0x31c38955)
(k 5 14 0x1cc6b93f2562ac35c835cc4f88b0fe0458ba1946b87e4bd9f06ba4a4dcaab02246da89e8e31b6a1893))))))
(br 50
(k 5 14 0x11b1b634c558fb5948593651c4594314e24ca693335c274b312527c9f89ea5e16531ce1)
(br 112
(k 1 0 0x9b)
(br 70
(k 3 5 0x5b0fe5f8c713a2cd25)
(br 32
(k 2 2 0x3518525)
(k 5 14 0x12f2fc2ca06a9e91d2fcba9ae36aca46c6792f0f66386713a17e4f85f8d720c55a4a081494b3))))))))

set_option maxHeartbeats 0 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000000001210004000001010000000000000000001, 0x1000000000008c5449460044204800000000000000000) :=
(br 112
(k 4 7 0x1a95945794d1a6514aa8d7)
(br 64
(k 1 0 0xc7)
(br 192
(k 1 0 0x1a9)
(br 208
(k 3 3 0x145504b29a9)
(br 158
(k 4 9 0x16631d392449b89d2ea514a68c5)
(br 151
(k 4 5 0xc25146749d18a388bf23e36d25)
(br 56
(br 160
(k 4 7 0x31c61414a290b19e4b45989d)
(br 184
(br 150
(k 2 1 0x4e965)
(br 170
(k 3 3 0x15731452945)
(br 163
(k 0 0 0x0)
(br 141
(k 3 5 0x3092326e2ccc892b)
(br 142
(k 1 0 0xf7)
(br 161
(k 4 10 0x15336c9d973494a693714a39c8b893)
(br 171
(k 3 3 0x2fcc7274c4945)
(k 5 18 0x29ea9a725144b9b535224a328a2b0a31a4e8928f66b434d4d33a4dc56d7d1260f64aca512514a31467))))))))
(k 0 0 0x0)))
(k 4 8 0x1256449c8c8a4ab284514a2cc4e8c5))))))))

set_option maxHeartbeats 0 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000000001210004000001000000000000000000001, 0x8c5049460044214800000000000000000) :=
(br 142
(k 3 5 0xe733d472423b4978db)
(br 99
(br 54
(k 4 6 0x15e494488a711f20c628c9)
(br 130
(k 3 4 0xa38bb12526c538c5)
(br 72
(k 3 6 0xe21745793124a06ca5)
(br 151
(k 2 2 0x6a4b98ed)
(k 5 10 0xfe9394d47c57d0b1551375154715e24267823eb390e9c8a28db262494670529c62bc8f9da15e36cc5)))))
(br 105
(k 2 2 0x2bc67921)
(br 103
(k 5 14 0x12738d4529a27282864a8e5cc3b8649051b4448369252444bc7194712c17a509761763284c52547c504ed)
(k 5 17 0xe71c65d4af9570da44c9b87713625c4148f99228e49c9b95b1da5791718a2ac598fb)))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000001210004000001000000000000000000001, 0x8c5049440040000000000000000000000) :=
(br 101
(br 98
closed0_0
(br 158
closed0_1
(br 68
closed0_2
(br 178
closed0_3
(br 188
closed0_4
closed0_5)))))
(br 86
(br 118
closed0_6
(br 130
closed0_7
closed0_8))
(br 81
(br 186
closed0_9
(br 150
closed0_10
(br 54
closed0_11
closed0_12)))
(br 71
(br 141
closed0_13
(br 74
closed0_14
(br 151
closed0_15
(br 82
closed0_16
(br 94
closed0_17
(br 79
closed0_18
closed0_19))))))
(br 74
closed0_20
(br 76
(br 118
closed0_21
(br 176
closed0_22
closed0_23))
closed0_24))))))
set_option maxHeartbeats 0 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000000000000000001210004604000000000000000000000001, 0xc5049040041000000000000000000000) :=
(br 164
(k 4 13 0x48ca39712c249c6d8578f225c7b96918e45c92855)
(br 79
(k 3 4 0x6792727245c89)
(br 136
(k 1 0 0x155)
(br 156
(k 4 7 0x1fcab31c4589517e2ec57859)
(br 76
(k 4 7 0x1452944d8b9156684c8981)
(br 74
(k 2 2 0x156a28b3)
(br 87
(k 2 2 0x26eaa925)
(k 5 16 0x9792e23c9589305920c494bf28e11220836936112b08c719e2425e8558a21d42563c8cf15626cb3))))))))

set_option maxHeartbeats 0 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000000000000000001210004600400000000000000000000001, 0xc5049044041000000000000000000000) :=
(br 125
(k 2 2 0x33c928b3)
(br 168
(k 4 13 0x4f91129a46c9c84725624cc88cb1062ac5d8b3)
(k 5 14 0x11e479367b96720e2e4498449324442448892b33c5a46108f1c21e411ccf2bc244ab21624642cb3)))

set_option maxHeartbeats 0 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000000000001210004600100000000000000000000001, 0xc5049044441000000000000000000000) :=
(br 87
(k 3 4 0x1551248d13254433c6d)
(br 89
(k 1 0 0x113)
(br 103
(k 3 3 0x16b26447947)
(br 125
(k 1 0 0xe3)
(br 85
(k 2 1 0xe358c91)
(br 82
(k 5 13 0x19c3889911220521216684a89251122643d86728e3085f8e62564b88f)
(k 5 8 0x1fc5d9361ee4989716742c3dc6d90b27624d5510b1768b85551720e1ec5d9470bf21ce3)))))))

set_option maxHeartbeats 0 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000000000001210004600000000000000000000000001, 0xc5049044541000000000000000000000) :=
(br 82
(br 125
(k 0 0 0x0)
(br 118
(br 89
(k 3 5 0x2ecbf18e2bc30883)
(k 5 17 0x9f2044193b4acf72fc3f94714545c4ac9b1c60e29b8c091226427cc712e23c12e5f9862ac53caf))
(br 99
(k 3 6 0x2fc4f8931862bc59947)
(br 97
(k 1 0 0x35)
(br 85
(k 2 1 0xf72bc8f)
(br 87
(k 3 2 0x3c97e2ec91)
(br 71
(k 2 1 0x5f891)
(br 95
(br 68
(k 2 2 0xfe24c61)
(br 20
(k 2 1 0x7b8bb)
(br 44
(k 4 7 0x308e30721cc8384c9ee2164189f)
(k 5 16 0x1e47121c348633222344b89b0e60e3184811060e24c8a19ee24c9c89f))))
(br 76
(k 0 0 0x0)
(br 63
(k 2 1 0x4bcbb)
(k 5 20 0x8390e2248d965272494318cb2a24ac9d92313e56c3dce308d9c63dd1726e1ee4852709b24c4ad0b)))))))))))
(br 125
(k 0 0 0x0)
(br 131
(k 5 20 0x1262465595b17e08c2c8c719e4b4bb25652c3c87f26e4bca689317e4842688d2ea31c3692519e57979)
(br 97
(k 2 2 0x45c768bf)
(br 68
(k 4 10 0x1132462449393e2ac2fc8f24a42cb38cf)
(br 112
(k 2 2 0x45c678af)
(br 85
(k 2 2 0x264bc8cf)
(br 146
(k 2 1 0x388af)
(br 99
(k 2 1 0x858af)
(br 89
(k 5 17 0x27c5f95d22644441831176514bd88f04a4845787f1451e467855)
(k 5 11 0x1c61768993e939370914bc5f95e1766d87b12617621c4d9ee1172bc7b91310236ca3893264858cf)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000000000001210004220400000000000000000000001, 0xc5049440041000000000000000000000) :=
(br 95
(k 4 9 0x475234dc50c9f2c222c3b48f13641c3f91b)
(br 123
(k 5 10 0x11d14a92a5e4840ea97a2e2564bd0b0ba2fe5d8d712f23c45c4b)
(br 168
(k 1 0 0x137)
(br 131
(k 3 2 0x1764bc2ac7f)
(br 93
(k 4 8 0x9e88f246a28fb24a4acad90b)
(br 178
(k 1 0 0x9f)
(br 85
(k 3 4 0x638ed0c73149588f)
(br 89
(k 2 1 0x35d0b)
(br 141
(k 2 1 0x7690b)
(k 5 13 0x13722e2228591d13749435d050d752c898fb0c54ac42c9728610b13d3d0c718a22e859972564752f))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000000000001210004220800000000000000000000001, 0xc5049440441000000000000000000000) :=
(br 54
(k 0 0 0x0)
(br 72
(k 5 23 0x964c92511e4bc8e8af07e48c5d9310620ec4a89f1a21cca520e26c3f81cc8729c7b851)
(br 63
(k 0 0 0x0)
(br 82
(br 123
(k 2 1 0xa188f)
(br 113
(k 3 4 0x13928652c9589f)
(br 141
(k 2 1 0x85917)
(k 5 13 0x5945c8e9da42c50d2f1054c44182052f2ec838cf9370ce2bc29d0707931c6b063a229189b92b1843b48f))))
(k 0 0 0x0)))))

set_option maxHeartbeats 0 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000000000001210004220000000000000000000000001, 0xc5049440c41000000000000000000000) :=
(br 107
(k 3 4 0x7b8af1762cc42c9f)
(br 98
(br 60
(k 3 6 0x31c2b8bb16629c5792b)
(br 76
(k 3 4 0x16923cc72465142ac7f)
(br 131
(k 2 2 0x14231ca5)
(br 83
(k 2 1 0x3688f)
(br 89
(k 0 0 0x0)
(br 93
(k 1 0 0x55)
(br 133
(k 2 1 0x398c7)
(k 5 15 0x9b8ab0e25a4142579da5145288b0fe1dc4785784494a6395b08b08f2acf712f48c25c45caf08331c61))))))))
(br 104
(k 5 16 0x42c4796b2c650c4388e9052e2978558af38ca592b2b654420cf724657c838bb)
(br 82
(br 99
(k 5 15 0x50c4bced0ae438991227b8892aa5942f88b92f2bc47843a4656c57d0b13727c45ce3)
(br 71
(k 1 0 0xf7)
(br 79
(k 2 1 0x5d8af)
(br 113
(k 3 5 0x41c53a2e56c95943)
(br 133
(k 3 2 0xa79769792b)
(br 145
(k 1 0 0xed)
(br 173
(k 0 0 0x0)
(br 93
(k 4 9 0x2368b93d1c21d44d87b0ed14e1e48120a2bd2f)
(br 141
(k 1 0 0xaf)
(br 181
(k 1 0 0xab)
(k 5 15 0xc27b90e272448af09ba5e61c911021663c88b8ce20c4d88b0f727a50c4588125c2bd8b0ab17c4f507)))))))))))
(br 93
(k 1 0 0x81)
(br 46
(k 3 3 0x6393227ca7)
(br 162
(k 2 2 0x204768b3)
(k 5 14 0x4c8b318e12f5d4ab11738c2ad5f2b648c2cd0b03aa169283b4489567b85588a24a268539233843dc55))))))))

set_option maxHeartbeats 0 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000000000001a10004208000000000008000000000001, 0xc5049460041000000000000000000000) :=
(br 107
(k 0 0 0x0)
(br 113
(k 1 0 0xcf)
(br 141
(k 1 0 0xbf)
(br 65
(k 1 0 0xbf)
(br 103
(k 4 7 0x15657c479651f65acad925)
(k 5 15 0x5acbf57ca09832ca2bc899170a750c2be9c98a534aa82f6558933dd4f14d4dc7d95b))))))

set_option maxHeartbeats 0 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000040000001a10004200000000000008000000000001, 0xc5049468041000000000000000000000) :=
(br 112
(k 1 0 0xa5)
(br 104
(k 3 3 0x1722fc538e3)
(br 85
(k 4 8 0x2e45da7a1246182498a0e4a086d)
(br 160
(k 2 1 0xb9554a5)
(br 40
(k 3 5 0x628daa88bd1265c891)
(br 36
(k 2 1 0x528a7)
(br 42
(k 5 16 0x19e3dc9187b186224528810a521c6d88d92a1cc2f497082244718bf)
(k 5 15 0x628f25e8a71221cc718b09721c6228bf0ca0e2a8853902254204db05e891684a5))))))))

set_option maxHeartbeats 0 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000000000001a10004200000000000008000000000001, 0x400000000c5049468041000000000000000000000) :=
(br 180
(br 54
(k 5 15 0x4899e30c8d88104f2e4494bf0cf21c474930a719438d170995544a8679b6256558e1)
(br 36
(k 2 2 0x156628b9)
(k 5 16 0xb92e45e88f102174a1186236489371752ca718d717e1c66889509e9421b64a976142aa88883fa7a474c5)))
(br 141
(k 5 12 0x17644c6d92722e38cbc85291d30648cbaa8e14aa08a71134dca194b)
(br 189
(br 54
(k 5 8 0x57aa236cb90cf2fc5e83c85e942b187192212a5592d)
(br 60
(k 4 8 0xe31024dc5f92b186124488af)
(br 57
(k 1 0 0xcf)
(br 150
(k 2 2 0x322488e3)
(br 165
(k 4 6 0x7f1365c8af18a25e9b8e3)
(br 142
(k 4 10 0x1562e4aa8911fc2e57d12b1acb98c31bd2045d455)
(k 5 11 0x1720a52e4551235744794d4bca39170874e42ec95956256678fe31a488e3)))))))
(br 82
(k 4 12 0x18a2847d86115e28e5385591e2458d0ca1cc3c881)
(br 94
(k 4 8 0x11e48956574cc94b25a4dc32925)
(br 74
(k 2 1 0x5d891)
(br 50
(k 2 1 0xb28d1)
(br 104
(k 3 4 0xdb1862fc48965)
(br 64
(k 0 0 0x0)
(br 92
(k 5 15 0x1111b6928550ea45c4955d1c60da9394128652c9692312566449537)
(k 5 15 0xc5176558e36342495510e30c9595638ca395525a52ca896310e5946d0f22fc1225087f17e9b873)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000000000001a10004200000000002000000000000001, 0xc5049460041000000008000000000000) :=
(br 93
(br 113
(k 3 4 0x8715656c93925)
(br 42
(k 2 1 0x5c8ab)
(br 150
(k 2 1 0x34491)
(k 5 12 0x574c523c5c8508c31844f525075254224490832942e4b284933c20c650cf2044441255922e48cab))))
(br 170
(k 5 13 0x9092529488852942628871023846b88312234431ce3)
(br 107
(k 3 5 0x5e8b922620461887)
(br 142
(br 104
(k 0 0 0x0)
(br 161
(k 4 8 0x4989b1166297324e36c9695b)
(k 5 12 0x1845e98a20c438a29720fe718770c533c295810551423c85c95e19e2e4c3)))
(br 99
(k 3 4 0x52a72344718af)
(br 92
(k 4 12 0xa188b30a24cb28a525a38c3989728a24424525)
(br 65
(k 1 0 0xbd)
(br 104
(k 1 0 0xf7)
(br 113
(k 1 0 0x75)
(k 5 15 0x5e83f98a3f9c29c89319e2ac448ea30c236baa4227ab48578da24427267a9a4b4294558c55142f563))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000000000001a10004200000000000100000000000001, 0xc5049460041000002008000000000000) :=
(br 98
(br 107
(k 1 0 0xbf)
(br 76
(k 4 8 0xab19e2fc348c318e24ca288f)
(k 5 12 0xcf0892c25588b1261b64b8a88f230cab19e6c42ad610e62e4578c70c25082a88b126124de88d4442846d)))
(br 170
(k 4 12 0x5451b27a45c6194d13d5843995326e31c4c8d1)
(br 97
(k 4 10 0x24c5d8752ca5444c8bf12a34452937)
(br 74
(k 4 7 0xa11c61b4ba89ea8a35c4d899)
(br 85
(k 5 11 0x52af28e8c24acb28972e421c6b06b2bc4c8719a21ee63841)
(br 104
(k 2 2 0x3dc958bb)
(br 50
(k 3 4 0x1325d94a38c6788f)
(br 54
(k 3 3 0x12319e92893)
(br 95
(k 4 8 0x5d93d11e5292f22e494578cf)
(br 99
(k 2 1 0x578f7)
(br 60
(k 1 0 0xe3)
(br 109
(k 4 7 0x934749b2e4a696912254c2eccf)
(k 5 13 0x1065d8e32f648c4494a1725787304f1ae1044786b2462242e8fe22c2e4910a528a172929320872949b)))))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000000000001a10004200000000000000000000000001, 0xc5049460041000002108000000000000) :=
(br 71
(br 107
(k 3 3 0x8b18a17a5d8af)
(br 92
(k 4 10 0x12117609e9792d24e2649b83a906244928bf)
(br 93
(k 5 12 0x4a92311b36c46c559860fc3c8509022341849319529c2445e90e17a2449b1132362accf)
(br 95
(k 0 0 0x0)
(br 103
(k 5 17 0x314a729a6142d88332a114a29251b619446881132164b28ab)
(k 5 17 0x3a849a42a385b26e15cbd1211c2619550af65430d5f29a186438ab08712730c910c734471883))))))
(br 166
(k 0 0 0x0)
(br 177
(k 5 10 0xdb2aa33c0ecc515d2465086da8614a61862a2e4bcc7246246628c306d2fc314cf22e498679c62aa51d2d)
(br 155
(k 4 9 0xda5587da5e45ca3863aaa30c51caf0f72442e4e3)
(br 98
(k 4 6 0x16cae8ea474c71231fc6b945)
(k 5 14 0x2565f8b9256529471863ec3eccf0cf2f421cd705b554578929c62ac36c498ab17a14a5c8c311333ca1))))))

set_option maxHeartbeats 0 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000000000201210004200000010000000000000000001, 0x8c5049460041000000000000000000000) :=
(br 133
(k 4 12 0xa494129a284b08890a26146289525e9b947)
(br 139
(k 3 5 0xe329d4719e2fccb965)
(br 198
(k 4 6 0x51c6786297e19e5e89594a246aa8ed)
(br 178
(k 4 7 0x19e4394551c5585c94e3b4a6955)
(br 163
(k 4 7 0x5c8cf1223143b4712922869b94d)
(k 5 10 0x49ca28c73064dcde8508da14e19e7d8a533e31c89a5e15b49d5d0a55c430d55))))))

set_option maxHeartbeats 0 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000000000011210004200000010000000000000000001, 0x2008c5049460041000000000000000000000) :=
(br 98
(k 5 16 0x2fc978c31165444f92b2d217e9192519e26e6b8b19512d227c4792351cb289294949c6f4978e60a54bd1d)
(br 94
(k 3 3 0xae94a9e8cf)
(br 118
(k 4 11 0x12f14225c31cbf14e51c2489f19e1744686d)
(br 163
(k 4 7 0x12f594cf22e35c9190b1134dc2bc9f)
(br 107
(k 2 1 0x2e50b)
(br 73
(k 2 1 0x2e52f)
(k 5 14 0xc712b17e8596329c8996b28623ccf9912f638d3d15b1726785f95124627d551552864bd1705ca4e42d65)))))))

set_option maxHeartbeats 0 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000001000001210004200000010000000000000000001, 0x2108c5049460041000000000000000000000) :=
(br 147
(k 5 23 0x13d14a3c94e2cc5f8af1560c41e838ca1184b283c9655844484928253431cbd25a3b4a8871b1a14a3388b)
(br 72
(k 5 20 0x25e9b9530a731c0885f9262343a8ed0fe26c718ab1ae27c5794d186104a48cf)
(br 162
(k 5 27 0x50937226b092b24a094e0845352524328411661644f8ab17e48cc69651123b42883d2e214238941)
(br 216
(k 1 0 0x49)
(br 150
(k 1 0 0x61)
(br 94
(k 5 17 0x1ee294c71666345f89f1da124578310a219447857aa233ca092b)
(br 48
(br 95
(k 2 2 0x6519ca5)
(br 137
(k 3 6 0x294558c325635c598f7)
(k 5 11 0x5ed5f48c4183187f47431caf0c7124284d7053af6618709372ce23c918fb4bc3158d0fb33c33d2b)))
(br 160
(k 0 0 0x0)
(br 40
(k 0 0 0x0)
(br 198
(k 0 0 0x0)
(k 5 26 0xc724a35c4a85d23a5cc358c319e23ca115e534249651da3c98117e5c4189510b30a531cb29c24ac5583d)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000000000001210004200000010000000000000000001, 0x10002108c5049460041000000000000000000000) :=
(br 166
(k 3 4 0x2a242ca149476891)
(br 151
(br 80
(br 200
(k 1 0 0x11d)
(k 5 16 0x4943a89514a48c9385b23a314a186794e24c8b8448bd0ea23c5985b2ba4b4f711323a63829c6d27c2cced))
(br 79
(k 3 6 0x544628950ea4b492891)
(br 146
(k 4 8 0x48cb93222bc5e8c714a1ee488db)
(br 98
(k 4 4 0x4b87123a7b9171fc584c7)
(k 5 12 0x911232ce858b92fc57a5628ea18b5a9245c4ac6792328e24c76a3a26e50c8f0ed44c33cfb)))))
(br 72
(k 3 2 0x5299e3dd71)
(br 184
(k 3 3 0x554ab1c45286d)
(br 113
(k 1 0 0x16b)
(br 178
(k 2 1 0x9397b)
(k 5 14 0x2d67b97e1fc438a719e23ca986b9429e89e9275f42f55b14f2ce91848d614dc26ca50858c22f451)))))))

set_option maxHeartbeats 0 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000000000000000001210004200000004000000000000000001, 0x8c5049460041010000000000000000000) :=
(k 5 12 0xaf17e38c85a4e4794723a4ac3f88f2ec4f93728a13e1ecc523a142a684789f1c48ba5e2427b8d7)

set_option maxHeartbeats 0 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000000000000000000001210004200000000800000000000000001, 0x8c5049460041014000000000000000000) :=
(br 136
(br 98
(k 4 6 0x494932e4a1176978db19e0ba938bf)
(br 170
(k 4 8 0x9294e3b4af8db1265345d8d7)
(k 5 9 0x594e34c4c717e12d615372945c52503a942678b907535c24e2f4718cf494bb)))
(br 141
(br 170
(k 3 4 0x13928e24c718ed)
(br 65
(k 2 1 0xa38fb)
(br 93
(k 4 5 0x24d252846289283d2bca18bf)
(k 5 11 0x172284898ed66d470ed2bc68848a160ce718448a1172628989260f636d431511c633cbf))))
(br 151
(br 93
(k 5 11 0xa1494a19051254f4688244f72f4122a2a5a24a918fb0ab1428981fd3d24a4b4af)
(br 144
(k 3 4 0x5c44d93e3c8b9)
(br 133
(k 3 3 0x6714f4dcb89222e525)
(k 5 14 0xa78ed51c5993714e28e4f8a3a861225f8a3a4626e968678a715eb88931433dc5c525))))
(br 109
(k 2 2 0x1427b90b)
(br 103
(k 4 10 0xc51861ccb894b10e2fc598ab172122284bd)
(br 113
(k 1 0 0x127)
(br 85
(k 2 2 0x24e52923)
(br 123
(k 4 9 0x10b0a548cb8a1626c5d9232fe4f8b909f21c2954f)
(br 93
(k 2 1 0x12749c5d)
(br 158
(k 3 5 0x534d71721c4908d1)
(k 5 11 0x5e8b914a2f4d712263452a9e166314418b92d65f84ec9b96127d270bf5c435d390bf2bc2f565)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000000000000000001210004200000000000000000000000001, 0x8c5049460041014800000000000000000) :=
(br 136
(br 56
(br 107
(k 0 0 0x0)
(br 104
(k 2 1 0x31ca5)
(br 60
(k 4 13 0x1c65f8af0f61b49283293e30c468b325e4dca88cf)
(br 92
(k 3 5 0x31c6185297e2bc67891)
(br 54
(k 4 7 0x19e244858e31363b432965)
(br 103
(k 5 16 0x488872ba1341888b13e1542487312618a558bb17e59432881)
(br 82
(br 98
(k 2 1 0x16455)
(k 5 13 0x15c4ac814dc638611265f84b9362429388da3a51c4844f90605e4aca10e32a251c41975242124af))
(k 5 14 0x628e328656c4994242caa848a2e3b4284c32ca194248bf))))))))
(br 98
(k 5 14 0x558e6918da5ec6b9390e31344f84faaa13e2d9421ae248a506d31c2a8db)
(br 107
(k 1 0 0xbb)
(br 50
(k 3 2 0x5c9da5289f)
(k 5 15 0x3b4a544c295372a256c938771a22e431d65126166858fb04fa2e51c939c626e9289288d939284cf)))))
(br 103
(k 3 6 0x474a38c515624c7d8b3)
(br 133
(k 2 1 0x9795f)
(br 113
(k 3 4 0x29e4398e49c898e1)
(k 5 17 0x1472f22849091d29231caa91728620c2bd311315944c55b07757c56d250c33ec3ec93)))))

private theorem closed1 : ClosedState 0 238 (0x200000000000000000000000001210004200000000000000000000000001, 0xc5049040041000000000000000000000) :=
(br 106
(br 98
closed1_0
(br 94
closed1_1
(br 92
closed1_2
closed1_3)))
(br 101
(br 94
closed1_4
(br 95
closed1_5
closed1_6))
(br 131
(br 51
(br 99
closed1_7
(br 162
closed1_8
closed1_9))
(br 61
closed1_10
(br 56
closed1_11
closed1_12)))
(br 76
(br 141
closed1_13
(br 136
closed1_14
(br 156
closed1_15
closed1_16)))
(br 74
closed1_17
(br 71
closed1_18
closed1_19))))))
set_option maxHeartbeats 0 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000000001001210404400001000000000000000000001, 0xc5049040040000000000000000000000) :=
(k 5 10 0x12744c6792b23e25a648db14d31c584c512d4dc47d79)

set_option maxHeartbeats 0 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000000001001210004404001000000000000000000001, 0xc5449040040000000000000000000000) :=
(br 50
(k 0 0 0x0)
(br 79
(k 5 12 0x730ba1ec1046d0712bcc08b91362aa828bd07228a288a5)
(k 5 13 0x648af07b41483917172514604a295628aea8c094a2aa268a297a33c24cd7)))

set_option maxHeartbeats 0 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000000001001210004400001000000000000000000001, 0xc5449044040000000000000000000000) :=
(br 78
(br 200
(k 2 1 0x36d61)
(br 130
(k 2 1 0x1e979)
(br 160
(k 3 3 0x665f4b895f)
(br 150
(k 3 4 0x2f230b2632467839)
(br 149
(k 3 3 0x19e2cca28d7)
(br 190
(k 4 8 0x36c7b99d2362cd2525e4dc4dc71)
(k 5 14 0xb094324e0714cd8530e5e49d9ae23cc394323e38ce085d8e22ac67a4a25e59867a9648c3dd37)))))))
(br 166
(k 5 11 0x9f1c5410d20526980d1341c85687147c3d83097a11424c95)
(br 188
(br 130
(k 1 0 0x143)
(br 86
(k 2 1 0x11f2e557)
(br 50
(k 2 1 0x1e971)
(br 65
(k 4 6 0xda2ac578389762cc6b8c7)
(br 74
(k 1 0 0x61)
(br 89
(k 1 0 0xc7)
(br 54
(k 3 2 0x36c8f33c47cd7)
(k 5 14 0x7110236c5188704a26ca2a0e4ec8993328647c1e89a35cbb10755c1743893e2ac554b9))))))))
(br 198
(br 130
(k 2 1 0x208b9)
(br 143
(k 4 9 0x175604c8aaa2ac678bd30a4dc92959)
(br 155
(k 3 6 0x20e718bd1565148b8d7)
(br 167
(k 5 18 0x6123c6b9331eeaf8e328e2cc919a136a61cac99d0959eeaa8aa97119ea08aab220c26452d)
(br 200
(k 3 2 0x17550450553)
(br 92
(k 3 5 0x614aa8899ee68496925)
(br 38
(k 5 11 0x25a67a2e5041fd4525a35cbb11742c6d8f704132470427d4532c674bd)
(k 5 11 0xcea0e25cc285ea6628e9592524e2cc97841c7123c2f50b))))))))
(k 3 6 0x172a29b52fa084c0971)))))

set_option maxHeartbeats 0 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000010000001210404400001000000000000000000001, 0x10000c5049040040000000000000000000000) :=
(br 89
(k 2 1 0xa3134af)
(br 143
(k 5 15 0x10e6d8ad25e52c7b91320e38c51caa97210e4194d13913e5592b0c715664895)
(k 5 10 0x11b25e15e9385d9ee28c6386d97b25e28c41a46176968639a60bb3dd2b11311323ccf)))

set_option maxHeartbeats 0 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000010000001210004400001000100000000000000001, 0x10000c5449040040000000000000000000000) :=
(br 125
(k 5 12 0x36d1f31c6b93b15627e9192f1754146984e90533c5ed2d1c625a38d27)
(br 143
(br 78
(k 2 2 0x4cc63905)
(br 194
(k 3 3 0x4d176c68bd)
(br 99
(k 4 7 0x14f24e35c5281b08321ca6861)
(k 5 12 0x13e658cf9ee4146d855aea1564b8498ad26e25c4097535c234cf1550c25c8968cf1b45349697a0e255591))))
(br 107
(k 4 9 0x22689aaa4aca688718e4b436d2308149c27537)
(br 103
(k 4 11 0xa3a264ac558e305324cc28cb32212c8d88b)
(br 149
(k 2 1 0x11cf7)
(br 71
(k 5 15 0x5d9a62b44b8ab2aa5944e8331464cc638db17232c32d37)
(k 5 14 0x12722e1ee238ad0472ec59d2d15632c4991b15526e59ce309f29ec786da7e48c4e52f)))))))

set_option maxHeartbeats 0 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000010000001210004400001000000000000000000001, 0x10000c5449040040000100000000000000000) :=
(br 78
(k 5 14 0x9b04a22c3087b866226369051132b44a8871c20a24683890212a598c9)
(br 130
(k 5 12 0x710651b6234b90b9704594cb12a2bc9519626c4799108a204329432ec598ad)
(br 208
(k 5 10 0x83a5a4ac2ed47184b28d70a3a8a4dd332863dc8f991)
(br 166
(k 5 13 0x1131b6c68ad0b323e4694522e46c9b8651025b4a192d)
(br 103
(k 4 8 0x872ca5843288d15a28cc2991)
(br 178
(k 5 10 0x12b6acafa56b091f05d9ae47cfb17a38cc88298810ca184b924e0c76452d)
(br 123
(k 4 11 0x4cccb1b4468d327255c479271163845e8bb)
(k 5 14 0x1550fe8b91f26e41c7189b9a6384b6a2628c97826a460db2b22da83a3e48d2d0db64438d27))))))))

set_option maxHeartbeats 0 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000000000000000004001210004400001000000000000000000001, 0x100010000c5049040040000000000000000000000) :=
(br 176
(br 48
(k 5 14 0x23c598a29ae2bc6383d18a28c7b8bd0ca10611a6b9231ee6b49c825ae63681e92b1924089d02128a6f479)
(br 78
(k 4 5 0xc520e2bc314d71810f6638cf)
(br 210
(k 2 1 0x174c5)
(br 162
(k 3 3 0x1a58d20462879)
(br 156
(k 0 0 0x0)
(k 5 10 0x5cab2409ee34c7d8b314b1ee204ac90b38c1b4a3058cf71b4c700fcc517621c7135c1ec4084484a28ccf))))))
(br 92
(k 0 0 0x0)
(br 156
(k 3 3 0xa9b22322ac9c1)
(br 166
(k 5 13 0x224b3564db18eb88511461b6328c9122514698448822345e839)
(br 48
(k 5 11 0x11f4b4f726e13a858c70d7515711652248392f14533c2cd23)
(br 184
(br 107
(k 2 1 0x614db)
(br 162
(k 2 1 0x898c7)
(br 198
(k 1 0 0xf7)
(br 100
(k 1 0 0xc5)
(br 40
(k 2 1 0x38965)
(br 178
(k 3 6 0x23e4e8a331e4146786d)
(k 5 11 0x9da5e8292212c913dd593022945645653b25e54d2d29e0e2275572362766793f)))))))
(k 5 15 0xac96511221c5e44e98e2bc598bd192298bc96522c4c8ac88a0a462945)))))))

set_option maxHeartbeats 0 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000000000000000000001610004400001000000000000000000001, 0x100050000c5049040040000000000000000000000) :=
(k 5 18 0x8b96d256b898133a0e432579166274a18bc9023147b92715e47c5c991)

set_option maxHeartbeats 0 in
private theorem closed2_8 : ClosedState 0 238 (0x200000000100000000000000001210004400001000000000000000000001, 0x100050004c5049040040000000000000000000000) :=
(br 176
(k 0 0 0x0)
(br 75
(k 0 0 0x0)
(br 141
(k 1 0 0x155)
(br 196
(k 5 14 0x28c9c848a86969070fc7093b27e6c4bd8ad2ea0944e957)
(br 218
(k 5 16 0xb5ab20fca189d0e25e4838a530a5f4ba9812e245c91913)
(br 186
(k 2 1 0x224e1)
(k 5 21 0x252f6ac9271395b4839790a352c2689d03f384858b9a869693b15a4fcab8ac9ad16b5c55530a594c097d)))))))

set_option maxHeartbeats 0 in
private theorem closed2_9 : ClosedState 0 238 (0x200000000001000000000000001210004400001000000000000000000001, 0x1000000000100050004c5049040040000000000000000000000) :=
(br 141
(k 0 0 0x0)
(br 137
(k 1 0 0xe1)
(br 139
(k 3 4 0x2c231c890822552d)
(br 176
(k 0 0 0x0)
(br 32
(k 0 0 0x0)
(br 194
(k 0 0 0x0)
(br 171
(k 0 0 0x0)
(k 5 15 0x8714611423c5d15a0464e8990f22551f1ae1027d97105d0f218e438b90a333c838d317a254890e14dd2d))))))))

set_option maxHeartbeats 0 in
private theorem closed2_10 : ClosedState 0 238 (0x200001000000000000000000001210004400001000000000000000000001, 0x1010000000100050004c5049040040000000000000000000000) :=
(br 143
(k 0 0 0x0)
(br 162
(br 133
(k 2 1 0xd758517)
(k 5 11 0x768cf2b615f44d3313741c708999f62b2958db14b48c4792329e3149582912eb09371f63852f))
(k 0 0 0x0)))

set_option maxHeartbeats 0 in
private theorem closed2_11 : ClosedState 0 238 (0x200000000000000000000000001210004400001000000000000000000001, 0x10001010000000100050004c5049040040000000000000000000000) :=
(br 92
(k 4 7 0x10233c769231b62ec6288d)
(br 112
(br 137
(k 1 0 0xad)
(br 89
(k 2 1 0x8b895)
(br 74
(k 0 0 0x0)
(br 81
(k 1 0 0xcf)
(br 188
(k 1 0 0x87)
(br 196
(k 0 0 0x0)
(br 166
(k 3 4 0x8f8ad20e58489)
(br 170
(k 2 1 0xc6965)
(k 5 15 0x1655848ba8a2ec7184fa3e2bc678ad2fa25e5d4a29431ae5848d896a96b6863b0a1592eab69ee22e9c9b5)))))))))
(br 196
(k 5 21 0x4b53929a0e2aa9b512d59431c9d11f4fcabae25145cd7927653c7d88134248c8d8a2a2625683927)
(br 176
(br 147
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 137
(k 5 15 0x13318e56c3b88713341c958af9ae3b42ec67a2e55c9c9371c6a28af)
(k 5 16 0x26ea590718e27cac8649574bc21cbb12f3ec2acdb27e17645d3b15538c9c8cf514246a2a5620e4dd43))))
(br 156
(k 4 7 0x2ca8fa5a6d47d8a5224d08ed)
(br 166
(k 4 13 0x6b5792f65546795736a6146996d29e2f446913)
(br 170
(k 5 15 0x11f2861769593f26e55c4b885a3625a8b88d1792b4578b3113314da965)
(br 218
(k 0 0 0x0)
(br 86
(k 2 1 0x8b92f)
(br 206
(k 3 3 0x2da4bca190b)
(k 5 14 0x13b44d1b2666789f22e4b54511336c518f7147236978c2ab22f2858ac8a19222da27c30a5e8f975)))))))))))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000000000001210004400001000000000000000000001, 0xc5049040040000000000000000000000) :=
(br 144
(br 118
closed2_0
(br 98
closed2_1
closed2_2))
(br 160
(br 118
closed2_3
(br 68
closed2_4
closed2_5))
(br 146
closed2_6
(br 130
closed2_7
(br 200
closed2_8
(br 192
closed2_9
(br 216
closed2_10
closed2_11)))))))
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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, false), (131, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, false), (132, true), (105, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3.result
