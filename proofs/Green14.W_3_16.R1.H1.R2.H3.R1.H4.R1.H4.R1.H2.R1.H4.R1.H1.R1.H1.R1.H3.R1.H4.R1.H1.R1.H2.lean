import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for fixed cells with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000100000000001210004048000000000000000000000001, 0x20408002000c5049000000000000000000000000000) :=
(br 131
(k 5 10 0x7b474cf4f48992109f50c314a193b36c4f52f15f25e7b897a4627a2d549)
(br 125
(k 4 6 0x8f444629590bb50c548cb)
(br 90
(k 2 1 0xaa965)
(br 130
(k 2 1 0xa38ad)
(br 145
(k 1 0 0x155)
(br 144
(k 2 1 0x1314c543)
(br 194
(k 1 0 0x141)
(k 5 11 0x24e4c4474b48a1aea5948581465da5e93a7a11d314555048597f08a53cb497d29a2fd5d11355449cad))))))))

set_option maxHeartbeats 0 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000040100000000000210004048000000000000000000000001, 0x20408002010c5049000000000000000000000000000) :=
(br 130
(k 3 4 0x1411f644c8e927)
(br 142
(br 123
(k 3 2 0x1962644bd07)
(br 128
(k 3 3 0x2152f24e5a93d)
(k 5 16 0x4bd4729cbd8a91c257c9385a99e27a8383c8ca1922a867ab613441c890a7ac6a1810ca72b458ccb)))
(br 170
(k 4 11 0x13329e3ec6888719230c4c95f28641c18541)
(br 140
(k 5 10 0x2fa88a6a41c858a7abe5c4ac87b97f16a9894b0b54ec4d4cf)
(br 123
(k 4 8 0x13514e4cc978d119642ca7943)
(br 154
(br 90
(k 3 3 0x2b49944491887)
(br 147
(k 4 8 0x648cf28e27ab1818a260fb1e4751854442a90b)
(k 5 13 0x28e898cb1d250c919631474c451d5b14f594af8a393355c6290b)))
(br 172
(k 0 0 0x0)
(br 131
(k 3 5 0x575012b650caf8d7)
(br 167
(k 2 1 0x97947)
(br 98
(k 3 4 0x11120250c4c92f)
(br 182
(k 5 11 0x28e4454729656c9e9812feae83aaae2821a2808c94bc7485d)
(k 5 10 0x11149cb48ea9794b15d51c708a911313d51d431272d448c978e952449d5f))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000100000001000210004048000000000000000000000001, 0x400020408002010c5049000000000000000000000000000) :=
(br 133
(k 4 7 0x4cc813142a95b20a554618cb)
(br 130
(k 1 0 0xc3)
(br 170
(k 3 3 0x5515e18a9995f)
(br 128
(k 2 1 0x628b5)
(br 90
(k 3 5 0x2c66284999e2a45d88f)
(br 97
(k 2 1 0x4e8ad)
(br 195
(k 4 8 0x6794728e538e929a52cc50a753c978ab)
(br 87
(k 5 9 0xb9a66a68cb25e25ea38e91332144cd950a698a4bd4b)
(br 142
(k 2 1 0x4d8a7)
(br 158
(k 4 9 0x14329ccf10e214a58611561ae99893)
(br 58
(k 4 12 0x50cfb11241c9894b34a314ca92f28e5b44cd4d)
(k 5 14 0x56c3ecad20e15a6788390a24c9d9234cc97897a8e28e53563107444314e92743156d))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000001000100000000000210004048000000000000000000000001, 0x400020408012010c5049000000000000000000000000000) :=
(br 116
(k 2 1 0xb2919)
(br 130
(k 2 1 0x5e4cb)
(br 154
(br 145
(k 2 2 0xaf35d07)
(br 133
(k 2 1 0x13160d63)
(br 178
(k 1 0 0x187)
(br 152
(k 2 2 0x51ca193b)
(k 5 19 0xf53327450cf731e8c8579c243ca68cb0ea23456879111574b48a191d61c4096318318351d13)))))
(br 164
(k 0 0 0x0)
(k 5 17 0x1312fd4311a57cac8e121653cb695d15f0ad4ed4d11228c595011331114c4c505553b475070c54644c49d)))))

set_option maxHeartbeats 0 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000100000000000210004048000000000000000000000001, 0x10400020408012010c5049000000000000000000000000000) :=
(br 178
(k 0 0 0x0)
(br 130
(k 2 1 0x1194c52f)
(br 180
(br 128
(k 2 2 0x214a6955)
(br 133
(k 2 1 0xb1927)
(br 136
(k 3 3 0x1a151c3a8c5)
(br 160
(k 2 1 0x97869)
(br 104
(k 0 0 0x0)
(br 56
(k 1 0 0x119)
(br 64
(k 2 1 0x31563)
(br 42
(k 2 1 0x308c5)
(k 5 10 0x4bc8384995e30c51c9ea5ec39270e9286b18cb4d45686517b1862b4af92721451ca493329a57519)))))))))
(br 60
(br 194
(k 2 1 0x13353527)
(br 136
(k 3 3 0x26a4f499927)
(br 164
(k 0 0 0x0)
(br 128
(k 0 0 0x0)
(br 206
(k 2 1 0x4bd31)
(br 95
(k 3 3 0x13242c9893d)
(k 5 14 0x464468fb25e44c4fa6a49c4d448cc54c4215a512f65450d5513125e46491926232858939130850ed3d)))))))
(br 170
(k 1 0 0x99)
(br 48
(br 128
(k 2 1 0xa68c5)
(br 194
(k 1 0 0x149)
(br 66
(k 2 1 0x98995)
(br 136
(k 3 3 0x1322746488d)
(k 5 14 0x14d43c838c90832ac274b90b935c5984e97628c38a6a13a26c3288f1963144d09a89a9885a88c886ce949)))))
(k 5 12 0xa09232fe3a4a493b27a43c43d2f10f16a8998511340441d27)))))))

set_option maxHeartbeats 0 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000100000000000218004040002000000000000000000001, 0x20408002000c5049008000000000000000000000000) :=
(br 132
(k 5 17 0x10732c628bb0f636d1d29e2b45989311e11e9884f54d44ca08c920a19685923)
(br 192
(k 5 12 0x29e3cc52d071355349f88eabe56452d3b20a19685895a46276478e9)
(br 168
(k 5 16 0x1e68386b2ce17e8c885b0a4bc499322cc479050614c4808e119214d6342050722c264e9)
(br 210
(k 4 10 0x1e62a53126629c4c854a6a15f0c445a7a4fca4819)
(br 198
(br 128
(k 2 2 0x4f4ae8b5)
(k 5 17 0x25638a0e1e69e86312f32c32d330f32ecae94111e2b4898e929242c262a691d292505191414140c4a7))
(br 101
(k 4 12 0x4093f2265ac8c8af20221cac88f14e12c4bcdb)
(br 137
(k 2 2 0x3249a8e9)
(br 166
(k 2 1 0x45861)
(br 130
(k 1 0 0x99)
(br 142
(k 3 2 0xac89a1ecf3)
(k 5 14 0x20e939672c655ca59412764c49987491926a59d23216232a7849d355941344290115a48d2b)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000100000000000a10004040002000000000000000000001, 0x20408002000cd049008000000000000000000000000) :=
(br 128
(k 4 11 0x4649513b474908a710a2349e95d18a116548b5)
(br 84
(k 1 0 0xcf)
(br 153
(k 5 14 0x9f48427cc327e44c889850c34648496719b4f4274e919b23c3145d9e609f29ccb)
(br 140
(k 1 0 0x13b)
(br 172
(k 2 1 0xd893d)
(br 205
(k 4 9 0x1094749a95d27e44c29a62a565e4908c9)
(br 100
(k 3 2 0x54461aa249c9d)
(br 188
(k 4 9 0xbf2fd1d29a53c9f94b09d484c289e93f2144d4b5)
(br 136
(k 4 8 0x7497e4acc51a20d45748f11d3ec7994d)
(br 144
(k 4 9 0x8130cbf212534c694f14e2d4c28b9)
(k 5 13 0x9a97e10e8e97e3a4428b51a259cbb0bf574a789a91d5349f86796744c36c9ab0a24647549)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000100000000000210004040002000000000000000000001, 0x20408002008cd049008000000000000000000000000) :=
(br 101
(k 4 11 0x992fc4a8a720a214c296526655c5a8c5)
(br 116
(k 2 1 0xfb4bd35)
(br 81
(k 5 18 0x59cb597e04e2f8af0cf15cbf87712f11c33c88abe11149c8f2ee48ca5833cbf55c55cf310e36c4bcfb)
(br 151
(br 121
(k 3 6 0x5049989f13255c47927)
(br 67
(k 0 0 0x0)
(br 133
(k 4 12 0x16714e324ab8730f62cc8095924624c6889b)
(k 5 11 0x939b623c61444992b44ca6a29c3ed2111d3143148ea1214e404b5113414cf09894e2d45490127c4f4d3))))
(br 171
(k 5 18 0xc191912b4cccf2162649195f1b621c688c31e688895a7e1594fd3d15d23c82913)
(br 121
(k 1 0 0x13f)
(br 187
(k 1 0 0x10b)
(br 67
(k 1 0 0xbf)
(k 5 16 0x24e11c29c930f666c29c8f2b20f6af99e2bc4ac5712730c44c59ccf34c23d01047a4e5f8a8a7a3ed11)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000100000000000212004040100000000000000000000001, 0x20408002000c5049008002000000000000000000000) :=
(br 131
(k 5 15 0x15713228c5451116a51c998c0a1e48c4d55d0d73a44f42d48b4845f89091e16a7b8d1)
(br 116
(k 4 6 0xbf42c878bb13a3144ccf7)
(br 135
(k 3 2 0xada7ea18d1)
(br 104
(k 3 3 0xbf2624743dc8f)
(br 149
(br 95
(k 2 2 0x1ee5a941)
(br 151
(k 2 1 0x59941)
(br 145
(k 2 1 0xa7941)
(br 159
(k 0 0 0x0)
(br 123
(k 4 7 0x5aaaa23a4093d19251c82941)
(k 5 16 0x1ae14cd724e2bcaf93e20cb58ab94626c308b4966216a384d9a614f42c82a8248433cb5))))))
(br 90
(k 0 0 0x0)
(br 160
(k 4 12 0x9ea4652caf8992ba4fcad9492865a497911)
(k 5 14 0x15748c9a9435acaa93d10e5251d35c5d88f25e1274f5210f726c53cb312f2fc5ad05))))))))

set_option maxHeartbeats 0 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000100000000000210006040100000000000000000000001, 0x20408002000c7049008002000000000000000000000) :=
(br 130
(k 3 5 0x4649f19e3dcae93f)
(br 170
(k 3 3 0x97a3a25e898fb)
(br 131
(br 154
(k 5 18 0x1d49d24e10cc287f152124b488d14727c1a8b527e34c18499099544ac871)
(br 90
(k 1 0 0x143)
(br 84
(k 0 0 0x0)
(br 172
(k 1 0 0x175)
(k 5 12 0x91a766294e2744ed8508d35c29cf712f23c3443b08e98a4f88c9320a231490ada1094f44c98127e54565)))))
(br 123
(k 1 0 0x11d)
(br 135
(k 2 1 0x35d35)
(br 178
(k 5 16 0x9d4d46994b0fe2bc4c89f2822869e854a7e26c4448f14e604c6923)
(br 81
(k 4 5 0x33624c57d432fe42c6552f)
(br 98
(k 4 7 0x4c44ca2226a8c88e9f65745489b)
(br 71
(k 3 2 0x9f4bc5d4d7)
(br 133
(k 3 3 0x11935cb394f)
(br 136
(k 5 11 0x24d510f64f414d9b12127a1f9ae2129889ea862869784e8ca302424b5)
(k 5 17 0x3a92f51ca789911657c4f4af90e1dc4f8af13626a9398527e286898a8a3248cad))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000100000000000210004040100200000000000000000001, 0x20408002000c704b008002000000000000000000000) :=
(k 5 20 0x15f50c888631525646492315e2049e8930c93a41eca713323c878b317e42c97887)

set_option maxHeartbeats 0 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000100000000000610004040100000000000000000000001, 0x20408002000c704b008002200000000000000000000) :=
(k 5 18 0x3ec538bb2925042498d302344292a189d4244c8af2b44d8b3068a8e6996508ca867b8c5)

set_option maxHeartbeats 0 in
private theorem closed0_12 : ClosedState 0 238 (0x2000000000000001000000000002100040c0100000000000000000000001, 0x20408002004c704b008002200000000000000000000) :=
(br 131
(br 100
(k 3 4 0x13510a1c48489f)
(br 71
(k 3 3 0x4859b444ac909)
(br 84
(k 3 4 0x2047b4d49e8d7)
(br 64
(k 3 5 0x9390f11a21490911)
(k 5 15 0xa750c9d1a61dc6b87f17e23450c6b9322bc1dc470bb59c2643b96a07b29c3698a26a2d41163da222349f)))))
(br 140
(k 4 11 0x342274568990da194ad98d11e545814448e861)
(br 98
(k 5 11 0x11e1dc4ac991ae2144f826a3a222858f711143c9395d)
(br 71
(k 4 6 0xa8a22214549590aea42a1965)
(br 136
(br 83
(k 3 5 0x3a8fb21626487885)
(br 192
(k 4 7 0x932b44c89d1a615c438fb)
(k 5 12 0x2664c9327d88b17e2cd5109a2ea2869a93a2564f84f5654244d44c96a16a24931)))
(br 132
(k 1 0 0x175)
(br 133
(k 2 1 0x5388b)
(br 147
(k 1 0 0xc9)
(br 56
(k 4 7 0x10a4d4548af2ca2cc3088b)
(k 5 13 0x15a9993d485352b22428e8650ad5d4a49652821ee3ec599212ce8989892121429c61))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000100000000000210004040100000000000000000000001, 0x20408002004c704b088002200000000000000000000) :=
(br 125
(k 4 8 0xe91322bc5989d0f623c628d3)
(br 89
(k 3 3 0x13b14e4bc2d49f)
(br 93
(k 1 0 0xe9)
(br 151
(k 5 15 0xea3dc4795d222274749350f64849889f21631489933)
(br 77
(k 2 1 0x3a4d3)
(br 145
(k 5 15 0x8890b2623dc7495518a2149088f16a10654869a1e1a624caf0f722c444ad)
(br 61
(k 5 13 0x8394b282554568c917cab9672ca1fcaf92742c698af27a44c9990f)
(br 175
(k 4 7 0x1552424d48e84f98a214478d3)
(br 131
(k 2 1 0xd33dd3b)
(br 105
(k 3 2 0x21257446535)
(k 5 13 0x13b154e910e27622c7507509da6a43c99444594650f726a388c510a26627caf09f132398aa92723cd7)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000100000000000610004040000000800000000000000001, 0x20408002000c5049008102000000000000000000000) :=
(k 5 14 0x15a98a5e678849ee2bc2b4db1a2232538c321e3cc24d230bb32c3ec9908d143464c5)

set_option maxHeartbeats 0 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000100004000000210004040000000800000000000000001, 0x20408002004c5049008102000000000000000000000) :=
(br 98
(k 5 11 0x619070d2242408e92b24bc485092222224c8939c209948cf3)
(br 144
(k 3 4 0x4cd4d28eaa8f3)
(br 135
(k 2 1 0x953cd55)
(br 170
(k 4 8 0x246899b641c5f8c32125a44c933)
(br 180
(k 2 2 0x19e84907)
(br 174
(k 4 6 0x9193a989111022648488d)
(br 168
(k 4 6 0x1010ea80aea0e65d5111e62469894d)
(br 66
(k 3 2 0x8144c18511)
(br 145
(k 4 7 0x838b314e4bd750e949c9f8a9)
(k 5 11 0x1ae5fcc6867a624bcb88f328e2268085506da024cc4c45f9ae2ca27e4995a17e79aea2864454b))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000100000000000210004040000000800000000000000001, 0x20448002004c5049008102000000000000000000000) :=
(br 166
(br 144
(k 5 14 0x628ea3ec8392f0b54cc315510d21c42d41a50726644862a1e112314af0a92742a5010f312730ce9)
(br 170
(k 1 0 0x113)
(br 128
(k 1 0 0xd7)
(br 151
(k 2 2 0x4c4a48c5)
(br 131
(k 4 8 0xa919e3cc8499b2be36c9f947)
(br 194
(k 4 11 0x12733c5a8b31a62bc7b90f19636c7994b)
(br 160
(k 2 1 0x84965)
(br 164
(k 1 0 0x111)
(br 202
(k 2 2 0x1e6938f7)
(br 159
(k 1 0 0x151)
(br 84
(k 2 1 0x988c5)
(k 5 12 0x88aca3153111115c33d0914b564c385a9193dc4395f2d23c9b11ae30c4a90922657c7d9692a259527))))))))))))
(br 178
(k 4 10 0x3a4308f321243cbc8872023ec83943)
(br 132
(k 3 4 0x889551f62aaa1927)
(br 123
(k 3 5 0x22698874a3232c97907)
(br 186
(k 5 11 0x12725e1e69994711133d5d2269889188d35c5489515524e629591332bc30d07)
(br 182
(k 4 11 0xad2ae9d9472821c43492f2a22348889d)
(br 202
(k 5 17 0xab9672f252ca897f2fa2a2998af30e5c449d4108096a5553f17d2d68795f0cf4bc70959)
(br 170
(k 5 11 0x2627995e35c458fb0f350c44d3f12f21c618ab93f50470899)
(k 5 12 0xbe90131433d1117e14723293a4e3cc74893484be9332d46253f2e218a34a88a6226697941)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000100000000000210004040800000010000000000000001, 0x20408002000c5049008102000800000000000000000) :=
(br 123
(k 5 20 0x95935264389752aa4f5070e6324ae90b282344848cf2864149888ea2626a748cb)
(br 101
(k 2 2 0x30c9789f)
(br 103
(br 130
(k 2 2 0x42c798ad)
(br 132
(k 0 0 0x0)
(br 178
(k 3 6 0x5d49390729663487951)
(k 5 14 0x17627ca09ae51861a0e23422ca90a93143cc88aba186248458ba53c28cb50b52b43146053526442d2f))))
(br 100
(k 3 6 0x1d28590f2264bc838c3)
(br 70
(k 1 0 0x9f)
(br 93
(k 4 8 0xb51164242487115a5949e8d3)
(br 90
(k 2 1 0x59535)
(br 84
(k 2 2 0x26a4c845)
(k 5 11 0x9935c4fcc30f327c8e885a4e21e519130933a444d0709d1d2264c513d2164848e8ad0e64252f)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000100000000000210004840000000010000000000000001, 0x20408002000c5049008902000800000000000000000) :=
(br 98
(k 5 17 0x9f2162986d3cc3093f2462544e90f04ea0e4c8548e220e6795d1f61ec42911)
(br 84
(k 4 8 0x605352b46d89f212324aa861)
(br 125
(k 5 19 0x4991124e22ca491d10615caf8872765546d8649461ec9186793241c6588d)
(br 100
(k 5 13 0x16625442c9f27e48c8785694623444913095a6a5749089520a2244599e3a483861)
(br 109
(k 5 15 0x458cf14c438bb15128c6044528241422c9d0c22644a88599641c28d09)
(br 101
(k 2 1 0x42c99)
(br 131
(k 1 0 0x135)
(br 70
(k 2 2 0x1e66789f)
(br 48
(k 2 1 0x598f3)
(br 86
(br 93
(k 3 4 0x10924e42c4a851)
(br 81
(k 2 1 0x9f424cf)
(br 68
(k 1 0 0xcf)
(br 116
(k 1 0 0x135)
(br 137
(k 2 2 0x24c298b3)
(k 5 13 0x4593aa09161eea193f10b4249183aa22266a493e43c4d4b287b33c21e2988b4f433c3b04da1624c99))))))
(k 3 3 0xa64444c8e9)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_19 : ClosedState 0 238 (0x2000000000000001000000000002100040c0000000010000000000000001, 0x20408002000c5049808902000800000000000000000) :=
(br 136
(br 172
(k 3 3 0x18d534ca965)
(k 5 14 0x27c4fcfb226424988372b462843966498a324e1812d48989915a4c4544fb18aa18a18a318a83857))
(br 76
(k 4 11 0x28643c938f311641c5199b2ce2a4428c5)
(br 125
(k 5 17 0x1269a9630f2194ad1665044296521244c8285718a30c4588d)
(br 98
(k 2 2 0x2cc83921)
(br 131
(k 5 10 0xb511a30c239122143b8c908927c2d45189d29e4a8a9)
(br 59
(k 4 7 0x1264bc3090916a564428a9)
(br 123
(k 4 9 0x424a19492ae1844594125e4144250b)
(k 5 9 0x3cc42d7516a79a5621e16a93a86106a38a1a261668290908989528c49cad16a51d2f))))))))

set_option maxHeartbeats 0 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000100000000000210004040000000010000000000000001, 0x20408002000c5049888902000800000000000000000) :=
(br 63
(br 125
(k 1 0 0xbb)
(br 97
(k 1 0 0x113)
(br 93
(k 4 9 0x65a0e299091d24f8d307624c598ad)
(k 5 15 0x1a45a8309663a45693f222484859230b349c32c99a1e24e4e84f9a621e518c9))))
(br 79
(br 123
(k 4 6 0x5a8aa50d071362cc56913)
(br 168
(k 2 1 0x50cbb)
(br 116
(k 2 1 0x30cc5)
(br 137
(k 2 1 0x41cbb)
(br 73
(k 1 0 0x143)
(br 151
(k 3 4 0xa19092aa83931)
(br 105
(k 1 0 0x131)
(br 133
(k 1 0 0x12b)
(k 5 14 0x8398a61899ac630cf327e5043cc8b146424bb2622a4418ad16608b132629411462b4988c310e50ccb)))))))))
(k 5 12 0x9d08720e8e8b51a6798990b536c999ee10e548548e132c4fcc314613a2d50f)))

set_option maxHeartbeats 0 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000100000000000610004040000000000000000000000001, 0x20408002000c5049008102000810000000000000000) :=
(br 121
(k 4 8 0x17e9f98636c578bb16643c64923)
(k 5 11 0x8b1465394d116678d318625e7d8519b619e35d130db22630c5daae1c2096c29131b6564498c91dc33cb3))

set_option maxHeartbeats 0 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000100000401000210004040000000000000000000000001, 0x20408002004c5049008102000810000000000000000) :=
(br 56
(k 2 1 0x618cf)
(br 24
(k 2 1 0x108ad)
(br 97
(k 2 1 0x62931)
(br 121
(k 1 0 0x107)
(k 5 14 0xa3a9e56b0249c889570af314324bb10b1a4598d30752221925d9b60f6978348950ad604a91310bb3ec4d)))))

set_option maxHeartbeats 0 in
private theorem closed0_23 : ClosedState 0 238 (0x200000000001000100000400000210004040000000000000000000000001, 0x20408012004c5049008102000810000000000000000) :=
(br 145
(k 2 2 0x28c99931)
(br 125
(k 2 2 0x44c568a3)
(br 133
(k 3 4 0x14d1e630c518bf)
(k 5 13 0xc929c62a2244ca886b1662ca544d712b34c988ac98618a5f8629312862ec539ee1664ccf3))))

set_option maxHeartbeats 0 in
private theorem closed0_24 : ClosedState 0 238 (0x200000000000040100000400000210004040000000000000000000000001, 0x10000020408012004c5049008102000810000000000000000) :=
(br 42
(k 2 1 0x61224c9)
(br 98
(k 4 6 0x26642ca19190a7264888a3)
(br 74
(k 5 14 0x85a4e1d4b995f25e2ca899510f61c47091924616688949)
(br 10
(k 5 20 0x14317e3092327e2cc5686a4c4a896506255c3f8d89c217e8881d09a23434889)
(br 48
(k 4 6 0x49c992bc5f9570872a46b889)
(br 38
(k 2 1 0x648a7)
(br 136
(k 4 7 0x2623ecb194714630c64893)
(k 5 19 0x29c57a6655c5f9192822a4511161fc5183a8e230cea8b31b10f2708c911236234949))))))))

set_option maxHeartbeats 0 in
private theorem closed0_25 : ClosedState 0 238 (0x200000000000000100000400000210004040000000000000000000000001, 0x10400020408012004c5049008102000810000000000000000) :=
(br 84
(k 0 0 0x0)
(br 68
(k 5 15 0x185314bf28244c8c8ad0553843f9a521e1243c825071254ac943)
(br 56
(k 4 8 0x28c5685f8ea22c618bb16613262895)
(br 210
(k 5 18 0x1110c6538af1862fc599570ad1fc0c4e12563c81e47517e0a48d1510944c49505112a6485f8d243c51855)
(br 24
(k 5 10 0x8314e14e20e888d72fc628d727ea893223435c6295e22c51855)
(br 112
(k 3 3 0x992260ea24927)
(br 152
(k 3 4 0xcf17e30c64951)
(br 160
(k 2 1 0x248bf)
(br 36
(k 3 3 0x13220c628ad)
(br 86
(k 4 14 0x12f5746d88b0aa49c4aa2244c3b8f716635cd8847)
(br 89
(k 1 0 0xf3)
(k 5 16 0x2ba5fa221fc459570615344f92f09950c35ca19e617e2a82a8521324684d0a71a429c3ccbf18a3c895))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_26 : ClosedState 0 238 (0x200000000000000100000000000210004040000000000000000000000001, 0x2040c002004c5049008102000810000000000000000) :=
(br 158
(br 144
(k 2 1 0x25489)
(br 135
(k 1 0 0x18d)
(br 128
(k 4 7 0x2b4db2222ea7990b1862469388d)
(br 66
(k 4 8 0x20e88aea678db1ae49cac9b1)
(br 174
(k 4 7 0x7522649c6b99528e41d75)
(br 132
(k 4 7 0x564889430c526485862a5e12656931)
(k 5 12 0x124888e91e644d312b23dc91a7e28ca38799ae2ea838baa4e0c2c68a9)))))))
(br 151
(k 4 10 0x314a0b2a3ec989135346886294e5244c911)
(br 132
(k 4 9 0x444b286ba862fc7b9571322b49192b)
(br 160
(k 3 2 0xaea22baaea264f7)
(br 164
(k 3 4 0x2326951949cb292b)
(br 186
(k 3 6 0xf333d1120e314a1947)
(br 145
(k 1 0 0x121)
(br 136
(k 5 11 0x9092a958c515a55c535271662ba87874a324c4538bf)
(br 121
(k 4 7 0x24e57c9f8d120e6148095d)
(br 76
(k 0 0 0x0)
(br 152
(k 2 2 0x594c0921)
(br 178
(k 0 0 0x0)
(k 5 18 0xa898a604388ad2da28641c4aa6634c6b8650ea114a387d98a32a458629862cd4d0c31c4549570fb3a521)))))))))))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000100000000000210004040000000000000000000000001, 0x20408002000c5049000000000000000000000000000) :=
(br 99
(br 132
closed0_0
(br 186
closed0_1
(br 144
closed0_2
(br 192
closed0_3
closed0_4))))
(br 85
(br 123
closed0_5
(br 131
closed0_6
closed0_7))
(br 92
(br 121
closed0_8
(br 109
closed0_9
(br 81
closed0_10
(br 130
closed0_11
(br 103
closed0_12
closed0_13)))))
(br 71
(br 130
closed0_14
(br 158
closed0_15
closed0_16))
(br 64
(br 95
closed0_17
(br 107
closed0_18
(br 103
closed0_19
closed0_20)))
(br 130
closed0_21
(br 154
(br 144
closed0_22
(br 192
closed0_23
(br 186
closed0_24
closed0_25)))
closed0_26)))))))
set_option maxHeartbeats 0 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000020000000000000000212004040100000000000000000000001, 0x4001020408002000c5049008000000000000000000000000) :=
(br 130
(br 123
(k 3 2 0x2664744c491)
(br 115
(k 1 0 0x9d)
(br 153
(k 0 0 0x0)
(br 135
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 152
(k 4 7 0x1222bc5f95528656ca5921)
(k 5 22 0xabaeaa197911e574da8633022ac6996329e26aa484fab22ec8e8b129648c9795b2aa09935d0b)))))))
(br 142
(br 153
(k 2 1 0x6b8cf)
(br 144
(k 1 0 0xb5)
(br 90
(k 1 0 0x149)
(k 5 14 0x4c98d362614aa9751355a4244650b10e2ab8851351242151704c5510c226c548d30dcc508b28c33d0f))))
(br 104
(k 3 5 0x2ca9888f97e43c5a907)
(br 154
(br 152
(k 2 1 0x4ac8b)
(br 76
(k 5 13 0x19b30250c3725e4cca59690c648c18d632aa43c53d07)
(br 196
(k 3 4 0x51ae62d49190b)
(br 172
(k 2 1 0x7491f)
(br 153
(k 3 2 0xc08bb53c53)
(br 36
(k 2 2 0x2b474911)
(br 56
(k 4 7 0x5451f2ae50c978bf1cea08cf)
(k 5 15 0x143484a7a3e204ad8cf2b447ce921643c22c9108b44469853d1f20e3a55113d21633c878cd98147d63))))))))
(br 76
(k 3 4 0xaf2ba33c85927)
(br 143
(k 4 8 0x4f5311655048b95f15250cca8b5)
(br 48
(k 5 15 0x45d5d1ee5244393324e2cca18d71414ac5a885b2a33c87907)
(br 186
(k 3 2 0x22c9190714d33)
(br 90
(k 1 0 0x133)
(br 149
(k 2 2 0x16b4448b)
(k 5 11 0x12112116548c93a7a4bc62892575435749b594aa8a904b604a88ada42116a08ae97e9884cd5113d48507)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000020000000000000000210104040100000000000000000000001, 0x4001020408002000c7049008000000000000000000000000) :=
(br 115
(br 123
(k 4 9 0xaa9431065444c95f1764ac8993d)
(br 98
(k 3 5 0x9991122e264878bb)
(k 5 9 0x538539563fa9e4283faca5d85d8ca2662acb50bb1562a831965274274539320934cd17)))
(br 125
(k 4 10 0x4bcc297516a2cc9995b18a45caa8a7)
(br 151
(k 1 0 0x151)
(br 144
(k 2 1 0x42935)
(br 152
(k 2 1 0x48cf7)
(k 5 19 0xbf1a68588f27e57cd715e41c8990f22e12d4f44f5334444e8564853dcc087b96a1944d4c50f72ec1949f))))))

set_option maxHeartbeats 0 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000020000000000400010210004040100000000000000000000001, 0x4001020408002000c7149008000000000000000000000000) :=
(br 81
(k 4 9 0x4bce735c6d85798a4ac53873a1e24c5f90b)
(br 36
(k 3 6 0x6041d92d2662d4908fb)
(br 150
(k 4 7 0x1793221cead9432564646990b)
(br 86
(k 5 17 0xaa6791327e2d4ad9332962ac66d072860cf5050b13d43caf8c08b52fc50c3f8b514e738134b52444cd2f)
(br 151
(k 2 1 0x4c8fb)
(br 115
(k 0 0 0x0)
(br 109
(k 3 2 0x8b4843ec91)
(k 5 12 0x34d81162274ae8c092667885b3619e538c096a15f604a58c91762ccbba86126908999f61ae5449f))))))))

set_option maxHeartbeats 0 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000020000000000000410210004040100000000000000000000001, 0x400102040c002000c7149008000000000000000000000000) :=
(br 144
(k 3 6 0x146bc99113e204568b5)
(br 90
(k 3 3 0x852ca50c42549)
(br 72
(k 2 1 0x10754485)
(br 86
(k 2 1 0x67565)
(br 152
(k 2 1 0x18d29d75)
(br 98
(k 4 5 0x1f6ca94b5458d2ca12426509)
(k 5 8 0x2d6a893219242842ab2524292a8aca2ea2fc5d8e227a2ec9f8bf30a33d09)))))))

set_option maxHeartbeats 0 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000020000000000000010210004040100000000000000000000001, 0x400102040c006000c7149008000000000000000000000000) :=
(br 70
(br 125
(k 1 0 0x9d)
(br 109
(k 3 4 0x2ba87a4249c9890b)
(k 5 18 0x16b5d53d0ab34ca59132864c493917282166998910853241ce628d32ec3152f0d742c4f8bf)))
(br 150
(br 42
(k 4 7 0xbb2d44989d3022c4a89ad)
(br 58
(k 5 14 0xbb41c73a7a4649797521634c9093f22e43c42c9596a3ec50c8c95913642d33)
(k 5 14 0xc927a5454f2be2ec9394b2126044e84caa21ce3290b5943ecb11510d41c42d)))
(br 182
(k 4 12 0x314b28d31b635c2ec8f21e32423ccf21627c488ad)
(br 86
(k 5 16 0x2bcb29f644c3a9873125dc458899275049e8b18754c49faba0854f55f23242c97909)
(br 214
(k 2 1 0x16931)
(br 144
(k 4 10 0x7527a5444092b1a642c5889195f3149789d)
(br 149
(k 4 7 0x731d5751075945189130a5644c523)
(br 151
(k 1 0 0xc5)
(br 145
(k 3 4 0x2c6478bf574878b5)
(br 175
(k 1 0 0x151)
(br 172
(k 4 12 0xc69631b6ae93f18a41c858a33025447390f)
(br 98
(k 2 1 0x99909)
(br 133
(k 1 0 0x131)
(br 139
(k 4 7 0x18957438aca989b11272d652d8d08f604bb907)
(br 115
(k 4 5 0x131595272ee6544cc8794f61444cb5)
(k 5 14 0x1312325fc9e8fb2965dc5947129e43c465851272324c99516341ccf))))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000020000000000000000a10004040100000000000000000000001, 0x4001020408002100c7149008000000000000000000000000) :=
(br 154
(br 105
(k 2 1 0xb4981)
(br 93
(k 5 12 0x8716a22c28c812b64cc488739622be978c908b33c4689f)
(br 98
(k 3 3 0x2fe474878d7)
(br 153
(k 2 1 0x568d7)
(br 90
(k 1 0 0xdb)
(br 115
(k 2 1 0x678fb)
(br 95
(k 3 4 0x4599e48453923)
(k 5 14 0x36c4c8a347c9190f2961b6a18c925614e7d95b0fb09927cd70990d722c9f89d1c43ecaf))))))))
(br 90
(k 3 5 0x5952d23a33cd0923)
(br 151
(k 4 9 0x12d2cea88b110e33c5f8bb47448921)
(br 144
(k 5 15 0x48c8e90a47cc0979185544d68c92ee674ac84d8ca98a9988ea5623a9696d)
(br 192
(k 3 3 0x175564a88ad)
(br 132
(k 3 5 0xaf9652d245cae92d)
(br 98
(k 2 1 0x48d1d)
(br 42
(k 1 0 0x85)
(br 34
(k 2 1 0x54565)
(br 178
(k 4 8 0xc19b6968cf24e57cae93312d45c54523)
(k 5 16 0x4b49e98f19239c9f8ea4cc9187d88ea7a4ac99aa2ba95f0345191d55d2da644d0917)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000020000000000000000210004240100000000000000000000001, 0x4001020408002108c7149008000000000000000000000000) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
private theorem closed1_7 : ClosedState 0 238 (0x2000000000200000000000000002100040c0100000000000000000000001, 0x4001020408002108c7149208000000000000000000000000) :=
(br 172
(k 0 0 0x0)
(br 66
(k 4 12 0x8b92116a21c7d8a723a36cad15e22c4c98f)
(br 98
(k 1 0 0x11d)
(br 56
(k 5 13 0x4d4d698d2da126a19b10568ea21c468355d4c783b99225e414548b10aa2348116636c4588f)
(br 109
(k 4 7 0x568fb4bcae96510f264c2905)
(br 199
(k 0 0 0x0)
(br 69
(k 0 0 0x0)
(br 89
(k 0 0 0x0)
(br 86
(br 100
(k 3 3 0x50d3520c8b8fb)
(k 5 12 0x1260192f23a2ac2863f9321948285a92123a8b90905d84b50c858231ae164358a616a2424156b23c544fb))
(k 1 0 0x11d))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000020000000000000000210004040100000000000000000000001, 0x4001020408002108c7149288000000000000000000000000) :=
(br 89
(k 0 0 0x0)
(br 139
(k 5 15 0x24c5d89b2b47b96518a1c43dcaf13d1ee42cb289b31e5f8490a725e4289e9565647d923)
(br 151
(br 95
(k 2 1 0xaa8bb)
(br 79
(k 4 12 0x1264c94626c9394f10e18c9988f20a55495913)
(br 130
(k 3 2 0xc698a4d4e7)
(br 76
(k 4 6 0x23e9aa6a4b458aea4ac8e8d1)
(br 98
(k 2 1 0x738db)
(br 115
(k 5 8 0x1b64ac29cab1312425886d93a212474f711d242424bb2be2824acb5)
(k 5 10 0xaa94e47c36cf7282568c916214e518aa90e60c36d0f)))))))
(br 123
(k 1 0 0x165)
(br 133
(k 5 14 0xc095a5451f29e4849f87117e4cc36d2d10a5649890f)
(br 172
(k 1 0 0x87)
(br 95
(k 3 5 0x2d44f8a713232428d1f)
(br 135
(k 2 1 0x4d8d7)
(br 83
(k 3 4 0x5ad3d0ad47c98905)
(k 5 14 0x16b1765446285d84ca125acd71a28f84fa9e2a29f86b0d723c1fce726244cdb0ad4cc2ec9b))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000020000000004000000a10004040000000000000000000000001, 0x4001020408002000c5049008100000000000000000000000) :=
(br 128
(br 84
(k 1 0 0x169)
(k 5 14 0x75164a50c61d25689d29a5d4228b2962234244850911b42b4359b614a708619232221c49f97514a2bc95))
(br 121
(k 5 9 0x55d5747c9684b4c34ac18490a463dc9793301d9169388e94b25a49c99)
(br 142
(br 66
(k 3 4 0x6c48154490899)
(br 95
(k 4 12 0xa88a5342654444c530a254b286910e2a4ba921)
(br 84
(k 1 0 0xcb)
(br 144
(k 1 0 0xad)
(k 5 16 0x29ab487653c2887131a14e588a5246162ac9a122252c38440a123625d4ca94b27e294b38c554464517)))))
(br 167
(k 4 8 0x31a118ad0763ec5888711e614bb)
(br 165
(k 3 5 0x264958b2a1232c698db)
(br 149
(k 5 9 0x4456b4b44c8b5a262be205091ee15a708ab95f2129385a48148430d23)
(br 145
(k 0 0 0x0)
(br 112
(k 2 1 0xbf94d)
(br 88
(k 3 5 0x12d5d57f31a314ac913)
(br 84
(k 0 0 0x0)
(br 144
(k 3 4 0x24ebf92d212634bb)
(br 132
(k 1 0 0xbb)
(k 5 17 0x18d2448b88b9024b453442b22444911863ec8b8afa5a24e998d3af63a4978a89ee59cc697614a24499)))))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000020000000000400000a10004040000000000000000000000001, 0x4001020448002000c5049008100000000000000000000000) :=
(br 143
(br 182
(k 2 1 0x5e56b)
(br 116
(k 2 2 0xe2a894f)
(br 167
(k 4 7 0x2f23cc628cb2a229c4c921)
(br 140
(k 2 1 0x3891d)
(br 144
(k 1 0 0x14d)
(br 142
(k 4 10 0x3625ed790b62d4519a92ca6142492b)
(k 5 13 0x569462fc5397513232c568e15446499b1916a43853f13f17e24e57c979752ca574ad17f60d79)))))))
(br 182
(k 2 1 0x5fd19)
(br 125
(k 3 5 0x57c9193f29a146c2933)
(br 149
(k 3 6 0x24e47499aa2564a58b5)
(k 5 10 0x4cc798f70b14fc359691654743a5592263065644fd195341026d48ea9e314c28a31861ad51)))))

set_option maxHeartbeats 0 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000020000000000000000a10004040000000000000000000000001, 0x400102044c002000c5049008100000000000000000000000) :=
(br 150
(br 153
(k 3 2 0x15954454519)
(br 83
(k 1 0 0x12b)
(br 93
(k 5 21 0x29a464408db5344e9a1162444b285b2f628c808c949c5295922e1d52453f24239c578bf)
(br 149
(k 2 1 0x9f91f)
(br 182
(k 2 2 0x4049f919)
(br 116
(k 1 0 0xf7)
(br 151
(k 2 1 0x8f967)
(k 5 13 0x4fd4d49c3dcb508e96a5884a8855a45287bab26842b56513f45c7d85195965c5cca5aa22ce3dd23))))))))
(br 145
(k 2 1 0x14f53d5d)
(br 123
(k 5 18 0x23a2644898131a3ccbb91310261ca595f2a2324848a72ca2969792b)
(br 174
(k 5 12 0x1594644cd113363369388b1514047995f2ca61c69909)
(br 140
(k 4 12 0x22d691a6294c095716a2fc618e72be4cd3f)
(br 182
(k 4 10 0x2d4889852ea55cbc9012ca49c9f8c5)
(br 194
(k 2 2 0x26695927)
(br 188
(k 4 9 0x13f5d51f474c68b52264cca5965)
(br 167
(k 3 3 0x1332be49c4bd51)
(br 132
(k 2 1 0x1575cd4d)
(br 178
(k 3 3 0xcda568991d)
(br 166
(k 5 12 0x5eca59ab1a645cc395f2e62564cd3f24e2ce47c95a5e1954449791f3a4484b5)
(k 4 7 0x2b257d3f22eb49952ae49c908fb)))))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000020000000000000000212004040000000000000000000000001, 0x4001020408002008c5049008100000000000000000000000) :=
(br 143
(br 123
(k 5 12 0x2fc988a4a5a1fc9192729a4d449cdb14929e5a89a9764142ec8b)
(br 147
(k 4 8 0xb1106204258c918a2946888f)
(br 109
(k 2 1 0x22c87)
(br 71
(k 3 3 0x2ea4b499951)
(br 95
(k 5 18 0x9e9573025a4bb9872ea53c5050523a5244c8d108e0eea88af1174b430d3507127a4d4568e909d30c87)
(k 4 7 0x2c4771341dcbb1172940da3b89361c418d1))))))
(br 149
(k 5 17 0x7388a4c8b296a34c4e8b125e4146887ba025041ee7389d25a34d3d2664843a4af15f42c918c3)
(br 153
(k 4 7 0x4bd4b45cab8e724e2ec6889d)
(br 147
(k 3 5 0xdb2cc739574c4808bb)
(br 133
(k 2 1 0xab8bf)
(br 168
(k 2 1 0x52cbf)
(br 178
(k 4 5 0x4c4f748cb484f5174b482935)
(br 188
(k 1 0 0x99)
(k 5 13 0x14aa5a7a2e69888f2ba50465d110f726228c889014b49a90513d4844747b8658f70929ea461a22fd83)))))))))

set_option maxHeartbeats 0 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000020000000000000000210004060000000000000000000000001, 0x4001020408002008c7049008100000000000000000000000) :=
(br 123
(br 132
(k 3 2 0x23e45c4f51d)
(br 142
(k 5 9 0x992fcaca7e3f9130fe4c92d17e9a89a8ae17e5288b90e29c464db)
(k 5 14 0x165294a525a8095129a22e8f84892d5644c56308fac69a89aa2641447c8b90225a47c8313542c47cdb)))
(br 64
(k 2 1 0xbf2fc77)
(br 139
(k 5 14 0x27e4b4a684b0a710b4b57f12d2e25f8abb366344fd1f0aa12a848295012bc8284c8a93143151d)
(br 87
(k 4 8 0x16a80a3e2c4829352fe44c998c5)
(br 59
(k 1 0 0x13d)
(br 71
(k 2 1 0x29d01)
(br 128
(k 4 13 0x2fc5a90b29657ca093d22210e9789f1a6534ba965)
(br 184
(k 1 0 0x12f)
(k 5 14 0x11d10611c2b91922627c5684f8991fc18868a124b44694e1222f8711060aa4b48709125a7494d47c29c37)))))))))

set_option maxHeartbeats 0 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000020000000000000000210004240000000000000000000000001, 0x4001020408002008c7049028100000000000000000000000) :=
(k 5 11 0x5acaf9272461d2479932ce0fd2723a36c8490b20a48cbb89face53917)

set_option maxHeartbeats 0 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000020000000000080000210004040000000000000000000000001, 0x4001020408002008c7049228100000000000000000000000) :=
(br 115
(br 123
(k 2 2 0x2643f88f)
(br 130
(k 3 5 0xa890929e484b6949)
(br 144
(k 4 8 0x5354f1462c4b196d11e26c5352b)
(br 139
(k 4 7 0x15a57c588912c653c628bb)
(br 116
(k 3 3 0x22239a7a2d43ed2d)
(br 71
(k 2 1 0x56911)
(br 98
(k 2 1 0x12b47499)
(k 5 15 0x1752562bc588bf13144c4d95a49ca797515e44c5f8d114e222588a911d264384548a325ab38854f453cb5))))))))
(br 116
(k 1 0 0xf7)
(br 109
(k 5 11 0x8f94e568569ee2649185ccfb4443ed2704fa4e4449b11f40433d131112bc27ca3)
(br 103
(br 81
(k 4 6 0x93ad68f94b2662b423913)
(br 130
(k 3 4 0x9a9752da29a42949)
(br 100
(k 2 1 0xa71c535)
(br 172
(k 4 7 0x1212d4538bf2564749a8c5)
(br 166
(k 1 0 0xfb)
(br 66
(k 2 1 0x31481)
(br 90
(k 2 1 0x63579)
(br 98
(k 3 4 0x1fc9913547438901)
(br 50
(k 1 0 0x95)
(k 5 14 0x9a89317e1c4808b32622c4468a915f2825a4b898d24445c5d424d352b48109a95a2556d0371541c48f))))))))))
(k 5 16 0x23cf729e5d8af29a3144f92b2225d44d96722628c4c8b3)))))

set_option maxHeartbeats 0 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000020000000000000010210004040000000000000000000000001, 0x4001020408802008c7049228100000000000000000000000) :=
(br 133
(k 4 10 0x26aab8a726248c9689b10e28c5f95f)
(br 81
(k 5 19 0x2fca485f5949984a99204eb391d49c3b8899623a459d0118a4b46d93d18648c438fb)
(br 109
(k 3 3 0x2024f4b2a4e89923)
(br 97
(k 5 13 0x731ce89873a5629ccf0fb2261dcaf2462328b838a5a26c5f8b3a0222ebd935)
(br 145
(k 0 0 0x0)
(br 128
(k 2 2 0x27e4c48f)
(br 115
(br 56
(k 5 13 0x5ac8b0be5fd2b2ae0e64acbf07f2b4848d10c525a7d89b11e1f97b)
(br 36
(k 5 11 0xfc4e9331764d4968750bb4745385a88f29e1cc4f8d2132688b1)
(br 153
(k 4 8 0x9392d12d23c8e8bb2f64d47d8a7)
(k 5 12 0x44cad314991360fe7d84c94e958958d219ea5866d514fc2b4d116223c31517))))
(k 5 16 0x959414ac9a91949c8e93d22e04e5687708caae49c47a7e05755c465175fccf1352bc5ac4794e19eaf887))))))))

set_option maxHeartbeats 0 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000020000000000000000210004040000000000000000000000001, 0x4001020408802108c7049228100000000000000000000000) :=
(br 81
(k 5 13 0x999ce5f8fb2664ac27cc525a5348090b3a49389599e23e6d923)
(br 116
(br 133
(k 2 2 0x47c53923)
(br 125
(k 3 5 0x44c8f8c932648c30d17)
(br 93
(k 5 13 0x5acb59ee23c9f9332821543f97b0e22bd1f17e29a564e7)
(br 89
(k 2 2 0x2464cd17)
(br 137
(k 2 2 0x29a73935)
(br 144
(k 2 2 0x25673901)
(k 5 15 0x1353dc4e89311e17e8b8a716330c3f24653c999772565048b97b15a8f84d8bf11e5784d99218645d01)))))))
(br 139
(k 2 1 0x49ccf)
(br 128
(k 1 0 0xf7)
(br 67
(k 3 6 0x30c6d8d11f64f4858e7)
(br 143
(k 4 10 0x17f16a6d8932ee3ec244cf0e242c3f8c3)
(br 100
(k 0 0 0x0)
(br 133
(k 0 0 0x0)
(k 5 19 0x1514ac9aa2626c598fb2122ae9981fa4e53cbb889b0a30c23cdb2be0b50ed210a21ee4f873a3a1ee2cd2d)))))))))

private theorem closed1 : ClosedState 0 238 (0x200000000020000000000000000210004040000000000000000000000001, 0x4001020408002000c5049008000000000000000000000000) :=
(br 92
(br 121
closed1_0
(br 116
closed1_1
(br 136
(br 154
closed1_2
(br 142
closed1_3
closed1_4))
(br 131
closed1_5
(br 105
closed1_6
(br 103
closed1_7
closed1_8))))))
(br 131
(br 158
closed1_9
(br 154
closed1_10
closed1_11))
(br 121
closed1_12
(br 101
closed1_13
(br 105
closed1_14
(br 151
closed1_15
(br 136
closed1_16
closed1_17)))))))
set_option maxHeartbeats 0 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000020000000000000000210006068000000000000000000000001, 0x4001020408002000c5049000000000000000000000000000) :=
(br 123
(k 3 4 0x1849116329c8490b)
(br 128
(k 4 11 0x9f1c260c228530c252caf94d15621c18541)
(k 5 15 0x41c2a9192625048988f2ae42ca58a7a12282b2848d091ae2123c94147c8784890b10f47d2d10f2aa35caf)))

set_option maxHeartbeats 0 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000020000000000000000210004068002000000000000000000001, 0x4001020408002000c504b000000000000000000000000000) :=
(br 132
(k 2 2 0x1fc4f883)
(br 123
(k 4 6 0x8fa7a2b29992f0a54c485913)
(br 171
(k 1 0 0xc5)
(br 87
(k 3 6 0x2d45290526a2344c89f)
(k 5 10 0x9693e8f91f4b5010431225391310b45c40496a9e2162a880a9611d58c8098a12231507)))))

set_option maxHeartbeats 0 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000020000000000000000210004068000000000000000000000001, 0x4001020408002000c504b000002000000000000000000000) :=
(br 79
(br 132
(k 4 12 0x262b1840afe5c46b9232aa4741d5172224cc89907)
(br 42
(k 3 6 0x294919351c22343c881)
(br 98
(k 2 1 0xa758d23)
(k 5 14 0x1e4b194e445312024649195742c8288729a57c4444b47911a2251711750429c85932087404af))))
(br 150
(br 43
(k 5 15 0x538e915e41ca494d29e2fe9791729614a708b314b1dc29c5a93613654883)
(br 123
(k 2 2 0x264ac96b)
(br 153
(k 0 0 0x0)
(br 131
(k 1 0 0x9b)
(br 53
(k 1 0 0xe1)
(br 143
(k 3 2 0xb521c21ce1)
(br 165
(k 0 0 0x0)
(br 93
(k 4 6 0x52aaa2149a8b54bc4188f)
(k 5 19 0x80a86208831525044095f4f4259091d23ec8c94f10b45c6b891ab6524a684bc8ba164c935)))))))))
(br 112
(k 5 10 0x47a129795b23e4d45d48710f2bc0ae8b98a29643d3306341c2bd01)
(br 76
(k 5 16 0x8594e8890929644c429194f48f8f711121c3dc6111229ac08b1a820ae62933)
(br 132
(k 3 4 0x2628591d10b22e448a9)
(br 160
(k 2 1 0x858af)
(br 37
(k 5 14 0xbb0e628cb8a7a3ec43d0111e314c092115e3dc5a933)
(k 5 16 0x872164744786ba3e23eae88b9763147b885b024d418caf12f5a457448d1729c2d48ba420c67d933))))))))

set_option maxHeartbeats 0 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000020000000000000000a10004048000000000000000000000001, 0x4001020408002000c5049020000000000000000000000000) :=
(br 158
(br 112
(k 4 5 0x2124843151d0a7244558e9)
(br 186
(k 3 2 0x19e4045ad69)
(br 132
(k 4 10 0x11145ca51ae5346796918a3ec61955)
(br 123
(k 1 0 0x99)
(br 154
(k 4 6 0x44932468811225643c8c3)
(br 97
(k 2 1 0x8c921)
(br 76
(k 2 1 0x46511)
(br 64
(k 4 6 0x2864b4275172d21e4978cf)
(k 5 12 0x4da5a5d98914336caa852ab247445d190cf5e424252a024bc33d6907f09d244ab)))))))))
(br 97
(k 4 10 0xad47cb2911156264878a723a44d35)
(br 154
(br 136
(k 2 1 0x12f264c5)
(br 56
(k 2 2 0x33c6d8ab)
(k 5 13 0x14d2acaa94f2ea1743192f089b024c87b9d20af2acfb0ab1329185682f9326d8bf9550af28ce1)))
(br 150
(k 5 11 0x46497839a2e2a493831a8614d2ed6b09b1552ec8f14b23e204809b629a29c9908122e4484cc9b24e3dd23)
(br 178
(k 1 0 0x11d)
(br 123
(k 1 0 0x155)
(br 173
(k 2 1 0x5d927)
(k 5 17 0x11f21e5ac7d8bb2ce5a4a7943123554c39752c65b46d95f15514d4cd2f0aca3e484558993024251d))))))))

set_option maxHeartbeats 0 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000020000000000000000210104048000000000000000000000001, 0x4001020408002008c5049020000000000000000000000000) :=
(br 151
(k 5 10 0x23ebc8bb14b58c988428c94044d48098a12d404791ee1c29e89d)
(br 85
(k 5 12 0x1412fc3f8a314e1462ec5394b314bda3e23e8997713339ca7917)
(br 41
(br 97
(k 4 12 0x3324623c7d94b2ae2cc89971202554bb89b)
(k 5 11 0x9192d2649b23e50439d3309f4045984f9760e74ccc909b29c47cfb))
(br 161
(k 5 12 0x5fa2e7389f25a4d45a847cb5102324bb0bb1ee47c870e74cc4d49916929cad94f)
(br 81
(k 4 8 0x5d9ce9991f0891366195514e4044f8c5)
(br 145
(k 5 14 0x4049e93133a43c4b5112664649096b24e4784198a242c9935)
(br 93
(k 3 2 0x3f49cc323d5f)
(br 115
(k 3 5 0x938c526624c618fb)
(k 5 15 0x11716b57c57d4b10e2fca59264f42d55f16620c4d90f24e4cc4c91e1869a86191f3ec27cc5)))))))))

set_option maxHeartbeats 0 in
private theorem closed2_5 : ClosedState 0 238 (0x200000000020000000000000010210004048000000000000000000000001, 0x4001020408002008c5149020000000000000000000000000) :=
(br 128
(br 98
(k 0 0 0x0)
(br 100
(k 3 2 0x5952f2744b4a5)
(br 78
(k 3 3 0x14638aea1144bcd1)
(br 81
(k 2 1 0xa592f)
(br 42
(k 4 6 0x7110a11e5a94d1e424869)
(br 186
(k 3 4 0xa78b32d49e94d)
(k 5 11 0x26c9696b2be50c1e4a1a4e2ca6b8a189991e528939a22464ccc08af14a8b8c0aae25a2d52f)))))))
(br 158
(br 132
(k 4 6 0x10b2fce70994bc899170c523c42cad)
(br 151
(k 4 8 0x1592be45c9994929e3149a957)
(br 98
(k 4 6 0x5dac65c8ab1f628c57899)
(br 144
(k 3 3 0x2956d4d4b18af)
(br 154
(k 3 5 0xae9572be4744c8af)
(br 142
(k 1 0 0x119)
(br 171
(k 1 0 0xbb)
(br 186
(k 1 0 0x133)
(br 87
(k 1 0 0x165)
(br 194
(k 2 2 0x2bea1933)
(br 195
(k 2 2 0x50ca7931)
(br 165
(k 3 3 0x12325a22e998cf)
(k 5 13 0x2c64d932a1aca35ca496d0622baa794d14357c53d1922609d23c29ca348c58cb596729e14d93)))))))))))))
(br 151
(k 0 0 0x0)
(br 125
(k 3 2 0x62a9e44d35)
(br 164
(k 4 13 0xbd99eaea6259caf92317e35cca9852da5a49a91d)
(br 165
(k 4 7 0x2664648e8cf2be61cb196d)
(br 137
(k 4 11 0x4cc998be69ccf8930ee2fc6b9872ae59d41)
(br 98
(k 2 1 0x4c935)
(k 5 17 0x93a86b296330e42c879092d22cccf1ae59caf9211635042ac990b8a62518a1a3a19e266478b32be35d4d)))))))))

set_option maxHeartbeats 0 in
private theorem closed2_6 : ClosedState 0 238 (0x200000000020000000000080000210004048000000000000000000000001, 0x4001020408002108c5149020000000000000000000000000) :=
(br 86
(br 128
(k 5 18 0x1751662ac8587f10e114bc8711925041e53d29a244294d116a4c454921)
(br 144
(k 4 7 0x1334d45989b29a474b8955)
(br 68
(k 2 2 0x47c5d94b)
(br 154
(k 2 1 0xa0975)
(k 5 15 0xa524636ca794b10a42cd09552822ea45cd094b2aa988bca0a27a548e48a927410c9107513a5c52d)))))
(br 76
(k 4 6 0x11f2443851d13d34458d0f15544c47c9f)
(br 137
(k 2 2 0x2125d8db)
(br 46
(k 5 14 0x48ca34b4879a518a1a28e88120a4249a88fa4233c7b90b)
(br 56
(k 5 9 0x11e2747b891aea3141dd3313d42431464a3e1a282935)
(br 71
(k 5 13 0x10147ca697918a33c998f721e25a20252a7a27a9389094b4c436d090bf13643d05)
(k 5 10 0x57c9097308e1dc932624b424d01356b388499e27c57843a3e0922a448881075224bf)))))))

set_option maxHeartbeats 0 in
private theorem closed2_7 : ClosedState 0 238 (0x200000000020000000000000000210004048000000000000000000000001, 0x4001020408802108c5149020000000000000000000000000) :=
(br 145
(k 0 0 0x0)
(br 86
(br 161
(br 109
(k 4 10 0x2996a4190b17635c4d8a7242404478a3)
(k 5 14 0x13e858e717653c598cf12113e5a8a710e3440fc598630e627c64a2e1a2a589910b13d08f295172be2649b))
(br 154
(k 4 9 0x1f656cc888faf24cca58392264f46c531)
(br 90
(k 5 15 0x938db1363ec3f8cf36a2244c5412964cc848b2a2e44c8c921)
(br 71
(k 4 6 0xb5a0a548550fe4048c89b)
(br 41
(k 5 11 0x9393d202484899312962a4aa89ea324cc27c8092d1ee2ccaa9192624cd0b)
(br 167
(k 0 0 0x0)
(br 170
(k 2 1 0x9994b)
(k 5 15 0x9883b15245c599331273ecad8f720226c0fd0b0c34642ac648a36140762a44b16b45d3d0a3216264db))))))))
(k 5 14 0x2125d9311b613e57d1f0bb33cba9771313148090f0cf4cc5388793342c18cd1)))

private theorem closed2 : ClosedState 0 238 (0x200000000020000000000000000210004048000000000000000000000001, 0x4001020408002000c5049000000000000000000000000000) :=
(br 101
(br 109
closed2_0
(br 85
closed2_1
closed2_2))
(br 131
closed2_3
(br 116
closed2_4
(br 136
closed2_5
(br 151
closed2_6
closed2_7)))))
set_option maxHeartbeats 0 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000000001000210404000009000000000000000000001, 0x10c5049040040000000000000000000000) :=
(br 150
(k 5 17 0x2ecd48830c931cbc8951aaa790f1254dc7185093e3ec1ec52a0214a4953d23a0f69a8e9)
(br 142
(k 4 6 0x9a8953ed5f404ad90a294ac93d)
(br 147
(br 116
(k 2 2 0x2fc5d8c7)
(br 182
(k 4 8 0x5d12a2f4ca97d1564dc628a5)
(k 5 16 0xbc93725e51c638d50a42089f21e2849b8c912e51c4a8ba9aa635592020c72b53d08f2942b535)))
(br 137
(br 172
(k 3 5 0x99947312504b6935)
(br 82
(k 2 1 0x2ccd5)
(br 116
(k 2 1 0x16d534c5)
(k 5 16 0xbb06946d8111265446d6d0a13dccf0d545c739370d51666986a8d323c224bd12515a4285697e1ce5b4c5))))
(br 154
(k 5 13 0x13b1e42d14d1a46a88924a094de84eab2694584e90da6544dd1b)
(br 172
(k 5 18 0xbb11e354979952f2614c48973365fc2156331a3526494726e5f48796d)
(br 186
(k 5 13 0x4118a2025289528e202a693d1921744f80824692a5689e8a52146a995)
(br 22
(k 3 3 0x282534d293d)
(br 98
(k 3 4 0xa6a9e4f4358a5)
(br 182
(k 2 2 0x4dc9e939)
(br 190
(k 0 0 0x0)
(br 196
(k 1 0 0x14d)
(br 158
(k 4 9 0x9296117e044249bd1aa654368d3)
(k 5 15 0xa994a3dd5f22e58c45cd314129a978c9494d28fb0c9654a39010c94dc40495))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000000001000210404000001020000000000000000001, 0x10c5049040048000000000000000000000) :=
(br 137
(k 5 18 0x1aa2eca08b119228c3f9531664dc498fb1c625c878e70e746c6d8bf)
(br 123
(k 5 16 0x699231064744b87f14e39c6da4e3149b8bf16631cb091b)
(br 150
(k 4 12 0x5292531c2e8d5192254a698714e43c748a3)
(br 106
(k 3 4 0x494e94f4bb15a4ad27)
(br 86
(k 3 3 0x8b214498db)
(br 74
(k 1 0 0x11b)
(br 116
(k 4 10 0x2fc8531c498db2c22ac8d8b31a667420581)
(br 135
(k 2 1 0x8e945)
(k 5 17 0x8d8a52824dc46d2f2b24ac9e94d13e49c0823c8a549431c519c623a2186391e18e4e8939a61a628cbf)))))))))

set_option maxHeartbeats 0 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000000001000210404000001000080000000000000001, 0x10c5049040048020000000000000000000) :=
(br 137
(br 142
(k 4 7 0x12a39c4f8d317e2ac42945)
(br 109
(k 2 1 0xab8bf)
(br 95
(k 2 2 0x49469895)
(br 88
(k 1 0 0x11b)
(br 113
(k 3 5 0x47c8b82515623e468bb)
(br 143
(k 2 1 0x808c9)
(br 139
(k 1 0 0xe7)
(br 155
(k 0 0 0x0)
(br 85
(k 1 0 0xfb)
(br 115
(k 0 0 0x0)
(br 125
(k 1 0 0x11b)
(br 171
(k 0 0 0x0)
(br 147
(k 3 4 0x479aa25c418ad)
(k 5 14 0x8f0f646c6498b30e25c4987f16615a0d623cbb1411aa5994b33c52867a1e5144ac9d8a323622567))))))))))))))
(br 74
(k 5 14 0xfb25634c9d93d23e4dc7189e9aa2c4599811ce3a44dca5)
(br 86
(k 5 17 0x6b31c718cf1764289d29a2fcb693505a24a31c269a51145d42537a35447981)
(br 106
(k 4 8 0xbb0d22cc508832c214c8f8c9)
(br 154
(k 2 2 0x3a43691d)
(br 100
(k 1 0 0x11d)
(br 142
(k 2 1 0xcf294c7)
(br 18
(k 1 0 0xa5)
(br 141
(k 2 1 0x4492b)
(br 52
(k 3 2 0x4291e5e937)
(br 66
(k 3 2 0x678e2404bd)
(br 81
(k 2 1 0x2cca5)
(br 103
(k 2 1 0x2ec45)
(br 162
(k 5 16 0x12511e5289712629c6d8ab17a09ab186118e174e91162745092d)
(k 4 11 0x23d25156274508528e94ec7196129a14c3685d)))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000000001000210404000001000000000000000000001, 0x10c5049040048020080000000000000000) :=
(br 83
(k 0 0 0x0)
(br 106
(k 4 9 0x3142f18e3dc5d84193e18e4b92b294648ad)
(br 82
(br 141
(k 3 5 0x12d16663a8a44c7388f)
(br 142
(k 1 0 0x143)
(br 116
(k 5 16 0x58c7b45c9f276234d312622c4a84093a28c17e9d9660c09025f87f2ec3c8850bf2f42fc7b9560c62f513)
(k 5 12 0x11e31d251b639c4b94710f28c13e92a3e13a515010a32ec8992b))))
(br 95
(k 3 4 0x7b99e39c6d8ab)
(k 5 22 0x22ea79412f22248b88f3dc5591f16219e628fb0cf4048e92b10655c8793708f34c7383f9d215646cdb)))))

private theorem closed3 : ClosedState 0 238 (0x200000000000000000000001000210404000001000000000000000000001, 0x10c5049040040000000000000000000000) :=
(br 87
closed3_0
(br 77
closed3_1
(br 67
closed3_2
closed3_3)))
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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, true), (99, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, false), (197, true), (99, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2.result
