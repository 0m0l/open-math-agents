import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for fixed cells with cells 0, 110, 237 red and 111, 126, 127 blue.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`rejectFast`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4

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
private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000040000000a12004040000000000000000000000001, 0x20008002000c5049000000000000000000000000000) :=
(br 142
(br 97
(k 4 9 0x156ad98a2ec8793d0d139c43c5f90e62c588cf)
(br 104
(k 4 6 0xa1aeaa88b9132564ad8b1)
(br 139
(k 3 3 0x4853d2c49792d)
(br 107
(k 3 2 0x18a2fc264b9)
(br 128
(k 4 8 0x4f8ab2ec53ccb1b61164389b14f33c294bf)
(br 95
(k 4 10 0x99314811225445c8bb0e621c908cf)
(br 103
(k 3 3 0xca1ac398c5)
(br 115
(k 2 1 0xbb2ed51)
(k 5 14 0x2a22d49f1a61c43094f0b51fc589ee116a18b5a7a0fe6585cab62aa2d4ad8b125e4385ac4b4cb3dc99)))))))))
(br 98
(k 5 14 0x2eca927c7092b1ce33c658c317e28e8789b11e2c4c0917)
(br 144
(k 5 14 0x15929a50c2c52b14a2a45c94b15148c5f88096a28e9a8678c32baad8a3a5e25a14a214c4a7a4bd17)
(br 128
(k 5 17 0x3a4a78cb1ae9e8cf13e5545a92f152174a68bf2965cc6d947)
(br 149
(k 3 3 0x1364cc678c3)
(br 170
(k 2 2 0x2a245d95)
(br 161
(k 4 10 0x9da4e43c708d11512e65d93d2b2584ae8b9)
(br 103
(k 4 8 0x6b2a22e45f94b28e4bc48981)
(br 107
(k 2 1 0x96917)
(br 139
(k 1 0 0x133)
(br 176
(k 2 2 0x3a44e8b9)
(k 5 15 0x35b425449d92f16a4fca390f17e2ca6898115233aada5a16248d33096a4622c998e109d49ce9))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000040000000312004040000000000000000000000001, 0x20008002008c5049000000000000000000000000000) :=
(br 139
(br 123
(k 4 8 0x2625345354f0cb47423d4128e52cad933)
(br 85
(k 2 1 0x988cb)
(k 5 18 0x4849e9312823289112a162498871766741626b91e1ae4e8c90cb30c5a8b3059a7a4c4bf04493e2d485)))
(br 97
(k 1 0 0x127)
(br 71
(k 0 0 0x0)
(br 144
(k 2 2 0x28e678d7)
(br 163
(k 0 0 0x0)
(br 174
(k 0 0 0x0)
(br 104
(k 1 0 0x12f)
(br 160
(k 1 0 0xab)
(br 78
(k 0 0 0x0)
(k 5 14 0xcf256558bf0ab1dc4ad270b52cc2d42993e2f2679432aa8e845a7a1626b87b8a78bf1361f8d71cc22d31))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000040000000212104040000000000000000000000001, 0x20008002009c5049000000000000000000000000000) :=
(br 97
(k 0 0 0x0)
(br 164
(k 4 6 0x998e69a8810d64c4bc95d)
(br 98
(k 2 2 0x21e3dd23)
(k 5 15 0x42cd722c9184397639c2ed3316a32c9d36a634bc95d2be14c979511764f49097e242a190f1331122d499))))

set_option maxHeartbeats 0 in
private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000040100000212004040000000000000000000000001, 0x20008002009c5149000000000000000000000000000) :=
(br 139
(br 95
(k 5 9 0xb2a16314315231ee32ccd85d4a555453d410cb0ba294bb)
(br 104
(k 4 7 0x2cd0f23ca68c309b34c738ab)
(br 97
(k 1 0 0x15b)
(br 79
(k 3 3 0x53ccb42cad8f7)
(br 135
(k 4 12 0x3c8a50f65344e8a90e72c4648b921658c698b3)
(k 5 13 0x176156558d353ca187f2ae7b873a8218a32c64aaa1ee2f82c4d31724cc739ae1ee5986bab60d353d23))))))
(br 144
(k 4 8 0x73a562cc6595b25e2fc878d7)
(br 97
(k 1 0 0x10f)
(br 69
(k 5 15 0x95a161aeb594b28e4fca18d12c662cb997f19655c478e7)
(k 5 13 0x919ae858cb2562fcbf92f14f23c5d8c224e8782950f1ee6882fcd155c344999ce17e25653c5d88f4cccf)))))

set_option maxHeartbeats 0 in
private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000044000000212004040000000000000000000000001, 0x20009002009c5149000000000000000000000000000) :=
(br 176
(k 3 6 0x5ac558b327e344a389d)
(br 104
(k 5 18 0x1762cc389492a25e4c2a5a10f4b436cbb256d88730fe2ac176544959231c4bf2ae1242757517211e58989)
(br 112
(k 3 2 0xfe2cc52575)
(br 186
(k 5 14 0xf713232c44835544588c317e33c4e8a4a2e2546290b)
(br 88
(k 4 9 0x1b124e22d2d1491246783518a26433d1d)
(br 36
(k 1 0 0xab)
(br 150
(k 5 12 0x65aaa7b97925650c938a19ce3129094f19e35c484ca9660cb2649994f24e2edc5)
(br 26
(k 4 8 0x10aa8b1230c858bb19e15c4789d)
(br 226
(k 4 11 0x11d22e11e4592f0f23dc9f9592d253c99899)
(br 92
(k 4 11 0x4f264599471ae48c4790b21e2fc4e917)
(br 85
(k 4 9 0x4cd2b30c598cb06b45c908871768e88f)
(k 5 12 0x908812ec6d8d719e1025984e9861ee33c910c322e6288ba9e14a99899))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000040000000212004040000000000000000000000001, 0x20049002009c5149000000000000000000000000000) :=
(br 142
(br 104
(k 0 0 0x0)
(br 151
(k 1 0 0x99)
(br 123
(k 5 12 0x5593f29e156528931721ce4f84509f1ce5a88719e1a6544a797e18d2d4b3)
(k 4 7 0xa79950c54ccad8999ae18ab58ba95155c33cb1))))
(br 104
(k 1 0 0xb3)
(br 115
(k 2 1 0x544cf)
(br 97
(k 1 0 0x18b)
(br 153
(k 1 0 0xab)
(br 167
(k 5 19 0x995047b8ab25e1e45293f1c25c4a59552d22c45a92718a52496951)
(k 5 13 0x2fd57166554a194b2e64149f05fa16315771ab484bf9471554fc3dd2f)))))))

set_option maxHeartbeats 0 in
private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000040000100210104040000000000000000000000001, 0x20008002000c7049000000000000000000000000000) :=
(br 99
(br 163
(k 4 9 0x9948ce119621c738c91864cca0957)
(k 5 10 0x276bfab61527392721e4f42ecc317f4cc114d714126621c4f86d186224c9))
(br 57
(br 171
(k 4 6 0x1c13dc9e90b0f74ac878d7)
(k 5 18 0x1631ee7398f13656c438b319642c548d716a0ab3dcbf1691ae3d9071952b29e86589f2768788f))
(br 154
(k 3 4 0x14126641c85931)
(br 95
(k 4 9 0xc9274529950a529c5d8c50da2d443c5d)
(br 153
(k 4 7 0xe72755919541c7b97f29e43c264d7)
(br 71
(k 5 17 0x30c53853ab21864d9a60965591314a1769194110f24c5054f0c52a45995f10f39c658d7)
(br 135
(k 3 5 0x5d8d7196324598b5)
(br 101
(k 2 1 0x184ab)
(br 107
(k 2 2 0xf64e8b3)
(br 100
(k 1 0 0x61)
(br 89
(k 3 3 0x14e50caf927)
(br 90
(k 3 3 0x9f1562245358d)
(br 84
(k 0 0 0x0)
(k 5 14 0x30c418e727cc30928387b8ee246558838c529c51d4f1260ab29c832265d8618ab28e9582ed2b50430c99))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000040001000210104040000000000000000000000001, 0x20008003000c7049000000000000000000000000000) :=
(br 160
(k 4 7 0x173544a388f2b657c63913)
(br 90
(k 5 15 0x23c5f90714a6986111220e618cb15631c5c88506220e458e7)
(br 151
(k 4 10 0x838e72ec639470a732c24cd32be2fcae90b)
(br 135
(k 5 11 0x1232e253853a7a40429869a1618429cc913b39caf94d)
(br 163
(k 4 9 0x58c699512be1a6838e7172574658d7)
(br 115
(k 4 8 0x4e9f65457f11e27c548bf22c61979)
(k 5 13 0x12734d5f15653419253a4659c22d3b12355c42c610bf20224c649864b46584e98e15630cfb)))))))

set_option maxHeartbeats 0 in
private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000040000000310104040000000000000000000000001, 0x20008013000c7049000000000000000000000000000) :=
(br 131
(k 2 2 0x30c9692f)
(k 5 17 0x25e58c96896a9a8795d116654a08a3a5625e899590e12169d89790e09f44c96abe21e9e88996b2ac42cc3))

set_option maxHeartbeats 0 in
private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000040000000210104040000000000000000000000001, 0x20008013001c7049000000000000000000000000000) :=
(br 133
(br 97
(k 1 0 0xbf)
(k 5 16 0x1470c6295312e26b93b27e0f67b93325e2ac6588713213e26a9784c9952e2b59932664fc8793d4acab943))
(br 158
(k 5 15 0x989ce30c558871c26544189890f49c51cf712d35c9d95f15156495907)
(br 150
(br 154
(k 2 2 0x172a8941)
(br 166
(k 4 8 0x3853319221c4f89943c54951)
(br 123
(k 4 9 0xa894713649ca18e12824ccbc931)
(k 5 11 0x18e35c9790f10f20e9994f1276244cd431654c420e4c5652a2324618b951c48c4ed0f4ac56d41))))
(br 123
(br 161
(k 0 0 0x0)
(br 172
(k 2 1 0x5f907)
(br 83
(k 2 1 0x48d7d)
(k 5 13 0x73a62176a08d71722ccbb8bf276262384b59512e2918cb16157c48c95a9214111e554a493348d2f))))
(br 160
(k 4 8 0x14727e4cca88d713e57c698bf)
(br 163
(k 5 18 0x1264bc938e121e30d3131a5444e8d30fb2ce53898996224958989ae41cc2959)
(br 184
(k 1 0 0x133)
(br 192
(k 2 1 0x7393f)
(br 153
(k 4 5 0x12335c4ace70e749caa90f)
(k 5 15 0x1c248d0719631c48c7091339c4c4c92aa1cec68988c32ca39d830c524c6b891a1e2d64e8cdaf21966252f))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000040000000210004050000000000000000000000001, 0x20008002000c7149000000000000000000000000000) :=
(k 0 0 0x0)

set_option maxHeartbeats 0 in
private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000040000400a10004060000000000000000000000001, 0x20008002000c7149010000000000000000000000000) :=
(br 97
(k 3 4 0x7329d3d13f2c4808fb)
(br 64
(k 5 14 0x1169197643c978c71ee2ac194b10ab2d46d89917e3447d8e1)
(br 163
(k 5 13 0x3590e68c9192f0b257c4d94f22e14e674c508b35c7d90f)
(br 93
(k 4 7 0xa531222cb08851365343149f)
(br 125
(k 1 0 0x13d)
(br 104
(k 3 3 0xa890e0d65f8a7)
(br 139
(k 2 2 0x4fc9792d)
(br 53
(k 4 8 0x3dc5fad61eeaf9b12b631c43977)
(k 5 15 0x384c529c5f8872d4da86293218aa8855a7a1ee2395b24631caa8aab12256458d7)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000040000400a10004040000000002000000000000001, 0x20008002000c7149030000000000000000000000000) :=
(br 97
(k 3 4 0x10f2762ac27923)
(br 85
(k 4 5 0x22cf731c5d8919a61eeb3901)
(br 163
(k 5 10 0x14e3299e29a6d9672aa45c2e4d708134c204991a2116544fb)
(br 79
(k 5 13 0xcf1b65a8c52a20ca7b8730db22c594b92aa16a6386393235c22d17)
(br 69
(k 1 0 0xd7)
(br 67
(k 4 7 0x1b65399e2647d8d71a626c194f7)
(k 5 12 0x5d59f2a21ac3986d9025cc41853a1e2c43ec50c6d9014b47b89118e264cf1a60b126cd7)))))))

set_option maxHeartbeats 0 in
private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000040000400a10004040000000000000000000000001, 0x20008002000c7149030000000002000000000000000) :=
(br 104
(k 2 2 0x2444c901)
(br 56
(k 5 11 0x1ae5e45893231467869a2e22e5284595139c2ac2ac8b1a626cfb09b19e8084c8a51623ecc3)
(br 163
(k 5 13 0x1191321eea887dab2172d08a509f30c484b50b538421517302404548b1)
(br 76
(br 103
(k 4 8 0x4b31c61a6a2e4cd8899561a49e8e7)
(k 5 16 0x18a18ab0b764ecaa94325e59ca68fb5448b8610f7384738a688735c34c4d96217e27c539860f72fca5))
(br 82
(k 2 2 0x25a63951)
(br 72
(k 4 7 0xc72ec9192d1012465a8b9aa22a261881)
(br 68
(k 1 0 0x69)
(br 128
(k 3 4 0x34ca73145a8bb)
(br 92
(k 4 8 0x8d184558d721e31c9e9b633c12c9b)
(br 144
(k 2 1 0x9688b)
(k 5 17 0xad8f7204204c345c4a9512d2524c294309f26c4395b106708314a739c5853d073176468d70e133c2d4c7)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000040000100a10004040000000800000000000000001, 0x20008006000c7149010000000000000000000000000) :=
(br 128
(k 5 16 0x7bab2938cf2be6c4655612fa52ca79210968d6634b097d2b2a683452d51c714b512757499917)
(br 135
(k 4 6 0x28e4cd3f13a9d8db1a62b2a68e1)
(br 107
(k 4 8 0x1522949b14722c5c863a6634c6d8bb)
(br 82
(k 2 2 0x3143b93d)
(br 166
(k 4 7 0x1211ee49c51d9b22e50c9f85d)
(k 5 14 0x17d2ec850e226cca8392422245485d96219e4c8538ba1522c49f08338419491))))))

set_option maxHeartbeats 0 in
private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000040000100a10004040000000000000000000000001, 0x20008006000c7149010000000800000000000000000) :=
(br 101
(k 5 11 0x6b56463a5a314918e114721e48d331171cc4fc8ba9a2669a89f93509f4b4ab)
(br 61
(br 145
(k 4 7 0x1f1762443993e34c558c3)
(br 107
(k 3 2 0x1322e44b517)
(br 98
(k 4 7 0x36c67870a6a1169085d9ce30c69963)
(br 154
(k 5 18 0x1ce51d791623dc6d8c3076124678ab2ea1cc4a95f17255ca7859)
(br 161
(k 4 8 0x329763dc638a71a653c6d917)
(br 157
(k 5 17 0x159534e29612ae59cc483593a6bc3c85d2ea674b194716739caf88b)
(k 5 16 0x9d5e5470e62e40ca67ab21fc1649f156172739570a8a4eaf94b2262d644ca59751329e9171670cf56533)))))))
(br 56
(k 5 11 0x176739ce6890e5889919e1769a85d11731c294c309a88094a3594f2ac156529351644cd23)
(br 76
(k 5 12 0xcf1862c46289b16a18a5c84d98e49c3853d0a898a3dd231572ac30c2d88793a2ad33)
(br 85
(k 4 5 0x4f9723f94f29a1c262923)
(k 5 12 0x4cc688b2344c30a738431cb522e186398999ce35c30c8b8e70f26284493d4845c923))))))

set_option maxHeartbeats 0 in
private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000040040000a10004040000000000000000000000001, 0x20008007000c7149010000000000000000000000000) :=
(br 135
(br 153
(k 2 2 0x1329a94d)
(k 5 12 0x294ad8b6a8e524678529652646c5210aaa8e264a4b120929e8808b11c44ec6793d1327d89090a20251cd1))
(br 147
(br 128
(k 4 8 0xb295f2a221ca794913b1c4e2973)
(k 5 11 0x6b97e30cab1ae3ec618a6b365ec5a97626a5647da561b62caa89a21aee29a9))
(br 159
(k 1 0 0xa9)
(br 104
(k 3 4 0xbb29a4aca1965)
(br 149
(k 2 1 0x908cf)
(br 168
(k 4 11 0xbf5acf72c65fc559012be33ca194d1a61232c44f)
(br 123
(k 1 0 0xd7)
(br 154
(k 1 0 0x143)
(br 161
(k 0 0 0x0)
(br 128
(k 1 0 0x147)
(br 93
(k 3 3 0xbf6dc978b1)
(k 5 13 0x17948cb5186a39692ca4cca485889f09633d1708316435d632aa14e2c4b193d13a534428712444ccc7))))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000040000000a10004040000000000000000000000001, 0x20008407000c7149010000000000000000000000000) :=
(br 123
(k 5 17 0x1355e45ad6149cac94716b48c5855d25e52c35d3312329c6588511e344b9955)
(br 139
(br 163
(k 1 0 0x121)
(k 5 29 0xaf97d2ae65cca89f36a5fcdb98f30a675b12ee909231ae245a113d6244c94d2ea4ec9f965266524c0959))
(br 186
(k 5 20 0x2c29a8d713631c5389f1354ccac9471964bc5a8fb08748c7088511e344b1955)
(br 159
(k 4 7 0x13232c878c3256214438e7)
(br 177
(k 5 15 0x1c253caf9431625e4679011014bca38978cf5844bd890cf25e56d4d4849d899)
(br 153
(k 5 15 0x9a9134d4a39555448799d14e26ab08545354bc2e8cb24626c47885)
(br 144
(br 158
(k 4 7 0x7da465f47110aaf8e119e5e465561)
(br 125
(k 4 8 0x528812aa20c708a921e4ac544cf)
(br 151
(k 4 9 0x9f555472e6404b395f29a204ae871)
(br 128
(k 2 2 0x1c4679ab)
(br 161
(k 0 0 0x0)
(k 5 15 0x12754453afe1969583599e2fe4199b09f52c918a695f246a3895a1e2b64ad672aa29e6b866c448b12ec8f))))))
(br 66
(k 0 0 0x0)
(br 71
(k 1 0 0x8b)
(br 147
(k 4 10 0x1b630c549590afb56ad8629a63eccd85fa1e9a8d1)
(k 5 9 0x264585230d34bc689514ac5a9552d2624ae8c31a25e513)))))))))))

set_option maxHeartbeats 0 in
private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000040000000218004060000000000000000000000001, 0x20008002008c7149010000000000000000000000000) :=
(br 71
(k 4 10 0x4650129a0b145d311ae26436d2d1062ec43905)
(br 139
(k 5 16 0x4bca528255ca58bf13250c57d330912ac475892ba414555311022be2fc2c4d32ec21d47)
(br 151
(k 5 17 0x8e961292156a794b13357caa8c70b551c4ac8125a574a08d113241498943)
(br 137
(k 2 1 0x5f8a5)
(br 95
(k 4 9 0x2a28e9711765548094126250c2ad2b)
(br 152
(k 2 1 0x6392d)
(br 130
(k 1 0 0x12b)
(br 140
(k 5 16 0x4cc911325595b2c2534a1899a1626aa7853a5a1624fc3d8ee14e2f88590e1b6a581fa562662c547)
(k 5 12 0x2d61fc809552be344ae94b0a695623a959492aa51d3328217c9a943)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000040000000210004860000000000000000000000001, 0x20008002008cf149010000000000000000000000000) :=
(br 93
(k 5 13 0x2951742c999352462cc4a85714e14a4088518e5844cd4d)
(br 166
(k 5 16 0x28e2641e49f2da2664184f91e244a082e9161529a90510a2542c4b30b11ec438fb)
(br 88
(k 5 16 0x46a2e60c9a94e1dc2b8b312222e9988320a21c4c8a392322e47821c6555c45c81)
(br 130
(k 0 0 0x0)
(br 67
(k 1 0 0x8b)
(k 5 12 0x1326d90b0850a64f9410c63ec244314990ae1cca706295f31c7b04ca2e458314c723423c53aae0a745cb3))))))

set_option maxHeartbeats 0 in
private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000040000000210004068000000000000000000000001, 0x20008002008cf149810000000000000000000000000) :=
(br 85
(k 2 2 0x2624f52f)
(br 98
(k 4 9 0x538992663ec899212024744f917)
(br 76
(k 2 1 0x1472d52d)
(br 70
(k 3 6 0x4f4448832424749990f)
(br 90
(k 5 13 0x10e48c988fb23257c29d4326636c465172ae204a6961)
(br 67
(k 2 2 0x14a3ecbb)
(br 109
(k 3 4 0x96a5e1e44190f)
(br 82
(k 5 14 0x1312ea4643095d0e22d62024cc8c8f28b90513d57ca08978ba94eb181e4a71145d4d11f625e1dd57)
(k 4 6 0x4fa465388917e3ec9e8b3)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000040000000210004060000000000000000000000001, 0x20008002008cf149818000000000000000000000000) :=
(br 135
(br 105
(k 5 20 0x6529c4692b2462649893d1174bc8984c90222e6887316a12c7d8b38f60f6bf84fa9a22ea1977)
(br 176
(k 4 5 0x23d3f29c4fc9f17614e39857)
(br 166
(k 3 2 0x1622ec27d17)
(br 139
(k 5 9 0x358572629694e3145984b0a71ecab8c307711a4849f)
(br 130
(k 0 0 0x0)
(br 95
(k 2 1 0x29c63)
(br 56
(k 1 0 0xbb)
(br 175
(k 2 2 0x2ccb3943)
(br 83
(k 5 11 0x2ec8525a7089131e21446923174384c311d55c3148f0ae0e64b499)
(k 4 8 0x7727c3195751c205630f22cc39943))))))))))
(br 64
(k 4 6 0x10b4fc89917131314588fb)
(br 71
(k 5 10 0x14d63d3115d4bc57cbb098a025f92345c55d21157544418d3)
(br 163
(k 1 0 0xfb)
(br 98
(k 3 4 0x27e359a65d49184b)
(br 88
(k 4 7 0x2863294e59c9e9312461323988b)
(br 153
(k 1 0 0xa7)
(br 128
(k 5 13 0x14a3c93145c4287b0558e24696129a22e4f95d0fe384618db)
(k 5 15 0x8597e1cd172a257c42c4b11730c419352461ec3f8db13212225e5f95624642c9f)))))))))

set_option maxHeartbeats 0 in
private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000040000000210004040000000000000000000000001, 0x20008002008c7149030000000000000000000000000) :=
(br 133
(k 2 1 0x9e967)
(br 123
(k 4 12 0x479432f2564b09512c64d4a392b2e64044f51d)
(br 76
(br 79
(k 3 4 0x55a2651c4d905)
(br 109
(k 1 0 0x123)
(br 95
(k 3 3 0x814f4a08d3)
(k 5 12 0xfb29c6284b22621e1721f655895474cf0d1164a08344b94b42c48f12b4142ac8e98e1ce29c9b))))
(br 115
(k 2 1 0x10f2fd51)
(br 150
(k 4 7 0xc717e53c808db2a220290923)
(br 153
(k 1 0 0xbb)
(k 5 13 0xb128e7d8bb0fb43d3117327c3ec8794e2ac27cb311341444cd314748c4047da4214e2467daa221e404bf)))))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000040000000210004040000000000000000000000001, 0x20008002000c5049000000000000000000000000000) :=
(br 121
(br 131
closed0_0
(br 128
closed0_1
(br 116
closed0_2
(br 152
closed0_3
(br 158
closed0_4
closed0_5)))))
(br 116
(br 140
closed0_6
(br 144
closed0_7
(br 128
closed0_8
closed0_9)))
(br 100
closed0_10
(br 131
(br 142
(br 101
closed0_11
(br 61
closed0_12
closed0_13))
(br 140
(br 71
closed0_14
closed0_15)
(br 150
closed0_16
closed0_17)))
(br 101
(br 123
closed0_18
(br 107
closed0_19
(br 99
closed0_20
closed0_21)))
closed0_22)))))
set_option maxHeartbeats 0 in
private theorem closed1_0 : ClosedState 0 238 (0x200000000000400000000000001210004048000000000000000000000001, 0x1020408002000c5049000000000000000000000000000) :=
(br 131
(k 3 4 0x11123a4bca695d)
(k 5 14 0x204bc95aa6a0a484a093d4bc5a84f98a29e91893a925942e8990cb3ec2669ea2227a4bd1d))

set_option maxHeartbeats 0 in
private theorem closed1_1 : ClosedState 0 238 (0x200000000000440000000000000310004048000000000000000000000001, 0x1020408002010c5049000000000000000000000000000) :=
(br 136
(k 2 1 0x524b5)
(br 166
(k 1 0 0xc5)
(br 98
(k 2 1 0x5a8e1)
(k 5 16 0x2bcaa96524649c9882b4a51e40ab4f4498ca548c92922d44f4e903c9d2ae8a308f274605070612821e519))))

set_option maxHeartbeats 0 in
private theorem closed1_2 : ClosedState 0 238 (0x200000000000440000000000000210004048000000000000000000000001, 0x1020408002011c5049000000000000000000000000000) :=
(br 78
(br 130
(k 3 3 0x2623ec53899)
(br 98
(k 4 7 0x27c4c93e8892322e3ec8392f)
(br 163
(k 4 9 0x4c5431d2264999572ba674ac949)
(br 107
(k 3 2 0xc241c45d31)
(br 82
(k 0 0 0x0)
(br 158
(k 3 3 0x4d491a2e41c85)
(k 5 15 0x15a45c98a2e59cab89f11e264a0a9a22e33d110c941c7492325e2be10a649631524652712f11950d0b)))))))
(br 98
(br 44
(k 2 1 0x4453d)
(br 170
(k 2 2 0x13e8b883)
(br 130
(k 2 1 0x6b92f)
(br 163
(k 3 3 0x26a45c3b93d)
(k 5 14 0x1962e53127c259691ae1323853d1235c4979330d71c4a48b321611727c4c8fb27a41c35d111064654d)))))
(br 130
(k 1 0 0x165)
(br 90
(k 4 6 0x23a97a622b48582b531134a494d)
(br 50
(k 4 8 0x11d2c64bcaea6220e8c8e90b94444654d)
(br 170
(k 2 1 0x613851d)
(br 166
(k 4 9 0x102989470c2164419072222a43ec8d)
(br 174
(k 4 9 0x2b5434c48891926642c88a62504850aa4bca3949)
(br 158
(k 5 10 0x2e233c8e86ba22344708988988a72b4a509920c4d435c9320e1268888394a4688892742c0d4a9)
(k 4 13 0x50c7ba625c4b491928224c7492f2166d4a4911))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_3 : ClosedState 0 238 (0x200000000000400000000001000210004048000000000000000000000001, 0x401020408002010c5049000000000000000000000000000) :=
(br 128
(k 2 2 0x2b44e8b5)
(br 154
(k 5 10 0x1524cd4d14e1ce43d4336c538cf1762d461a0e186a3898a5e32c2bce9)
(br 166
(k 4 6 0xcf152154d29950c920ac28b5)
(br 130
(k 1 0 0xaf)
(br 103
(k 4 10 0x49c998812624bc8594727a2a48c96d)
(k 5 20 0x22e51c4e95f50c388e92825c4bc90b2d2564b691d08655465911614d2842c432d41d29e95e14a57533))))))

set_option maxHeartbeats 0 in
private theorem closed1_4 : ClosedState 0 238 (0x200000000000400000000000000210004048000000000000000000000001, 0x401020408012010c5049000000000000000000000000000) :=
(br 174
(br 130
(k 1 0 0x135)
(br 123
(k 5 13 0xe9595193a4aa94b2ce19e89a625ac53d2f12f344c486893223283923)
(br 160
(k 4 10 0x10b4447495725e2ae9a947232614aa901)
(br 163
(k 3 3 0x13326a58c6154d)
(br 151
(k 4 11 0x22e534b88991d25cc8994f292204488d1)
(br 78
(br 194
(k 1 0 0x133)
(br 202
(k 0 0 0x0)
(br 116
(k 2 1 0x31531)
(br 128
(k 0 0 0x0)
(br 164
(k 4 13 0x19e8895f2b6b29871c260448957352264a6919)
(k 5 14 0x89a6a464688852e258cac850d334c4ad88ca1621652898b0e20e8b923))))))
(br 153
(k 0 0 0x0)
(br 164
(k 0 0 0x0)
(br 145
(k 2 1 0x44563)
(br 171
(k 0 0 0x0)
(br 170
(k 1 0 0x131)
(br 177
(br 131
(k 0 0 0x0)
(br 166
(k 2 1 0x93885)
(br 140
(k 2 1 0x4c55b)
(k 5 24 0x19e70a9e29e9a90f14a2fe62987594b89b535229ebc9773125aca59590aa32cb38d1216614af899))))
(k 2 2 0x2b6a1919)))))))))))))
(br 78
(k 4 11 0x8ca8226a8994b14a45c9195b2b23a480905)
(br 128
(k 4 12 0x659074f4918e91ee2d4a09312664bc6294d)
(br 42
(k 4 10 0x15a5049aad226ac494d1264c4474c50c5444314f7)
(br 180
(k 5 12 0x10a47452842aca4cc9787120a29ac08d10af5044d49794d4441e50b)
(br 130
(k 2 1 0x9894d)
(br 140
(k 2 1 0x50535)
(k 5 17 0xb8a62554a385d11e28c4c9491ee564a68989132229988ba0e2c6748b293548c26a445655043dd57))))))))

set_option maxHeartbeats 0 in
private theorem closed1_5 : ClosedState 0 238 (0x200000000000400000000000000a10004040002000000000000000000001, 0x1020408002000c5049008000000000000000000000000) :=
(br 154
(br 167
(k 3 3 0x1b12f254444d85)
(br 159
(k 3 3 0x23a52c54913)
(br 84
(k 1 0 0x12b)
(br 185
(k 3 6 0x604898cf25e574b6919)
(br 42
(k 4 8 0xb586b1513ec7b8b52ea604ae8c3)
(k 5 10 0xaf8f72ca48cc089ea262969581da92076ab95d15eb58fb1d25a53318a3ec748c34ac649493025dd51))))))
(br 158
(br 66
(k 5 13 0x9930a49ca78fb11e594b397511366c8b84cb1a5a4564e9)
(br 98
(k 5 12 0x186b499f2ea7387091d33c67cf714e12a8c88f1692ec5647b9272048b8a9)
(k 5 13 0xa49c22947d97910248429551151132475850fb5a43850904a9c2b2825565444274b1)))
(br 178
(k 4 7 0x3364756729e4cd3f2023a4b6917)
(br 140
(k 4 10 0x344a89492be2a4588cf12a404b694d)
(br 82
(k 2 1 0x9092b)
(br 132
(k 1 0 0x149)
(br 182
(k 0 0 0x0)
(br 174
(k 3 4 0x1211923dc9f985)
(br 90
(k 4 7 0x9b534d892130a2a46d923)
(k 5 20 0x5acaba6629c6792130a5dcde9871d29588b1a657c8b8f724623a97849d332a24054912f59c5453f))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_6 : ClosedState 0 238 (0x200000000000400000000000000210084040002000000000000000000001, 0x1020408002008c5049008000000000000000000000000) :=
(br 84
(k 3 2 0x629ee79933)
(br 121
(k 5 15 0x748474744c89b15a0e23588730a1325886293a2be908889593a52b11e1368b8bb)
(br 136
(br 149
(k 5 13 0x10aa892f262634b389d564c29313025d4a589d314b68998cf534314e913527e484a8a7a29e498b5)
(br 93
(k 4 6 0x126a7a9e2bd3324246493917)
(k 5 13 0x11d3ed594cc9a99b07f1f69f92118549ca583d9362e2478ac8c54bc2c6aea2e1334bc4bd3d22623c93)))
(br 178
(k 1 0 0x15f)
(br 172
(k 2 1 0x7491d)
(br 76
(k 4 9 0x18a9e88311d524ae94129a4644f8db)
(br 116
(k 3 4 0xae91903b4d4908a3)
(br 98
(k 0 0 0x0)
(br 61
(k 3 5 0x14f534fb14e20c4f8bb)
(br 125
(k 5 14 0xad55cb895d2da524bb9312ce58c959212be4fc2ed17)
(k 4 9 0x1131354ad3116a3dc418bb2424cc9330a08f4bd17)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_7 : ClosedState 0 238 (0x200000000000400000000000000218004040002000000000000000000001, 0x1020408002008c50c9008000000000000000000000000) :=
(br 103
(k 4 11 0x4095a58c6489945c8e92b2ce55c85919)
(br 101
(br 71
(k 4 10 0x4cc9f9510b2264829091062c448919)
(br 137
(k 3 3 0x2024d4988af)
(br 132
(k 1 0 0x9b)
(k 5 10 0x14f1174c44fc9e8b54ac808309361fc911311242d4b115e2a416c9793508a4ca3a25614e98a0a2624bd5d))))
(br 109
(k 1 0 0xa7)
(br 153
(k 0 0 0x0)
(br 87
(k 0 0 0x0)
(br 137
(k 2 1 0x7492b)
(br 132
(k 1 0 0x12f)
(br 83
(k 3 2 0x5da6a8c92b)
(br 171
(k 2 2 0x2567988f)
(br 93
(k 2 2 0x23c978e9)
(k 5 15 0x12b1d24049897f2be79895858c150922a4a88b12029396648cf31fc34c9f11723c4ac9915d46423d67)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_8 : ClosedState 0 238 (0x200000000000400000000000000210004040002000000000000000000001, 0x1020408002008cd0c9008000000000000000000000000) :=
(br 116
(k 5 16 0x2624bcd313259cab91914e4f47d85793f32c619232565445d935)
(br 103
(br 136
(br 81
(k 3 2 0x654756715d2b)
(br 31
(br 137
(k 5 14 0x2ca23c8c96d2e64bcb383da6a0dc8091d1264f4a593f)
(br 171
(k 5 11 0x31459a9e49c2b88510b56459a564bc47822c7f2ca65c958c48c315cfb16326ac28b5)
(k 5 9 0x2ce9aa4e4041dc20d2753c9787b09394e4785396614e7d94b)))
(br 149
(k 1 0 0x13d)
(br 140
(k 3 5 0x9991d2da574c2935)
(br 154
(k 3 2 0x938a724d2f)
(br 125
(k 4 7 0x2ae314a893f22645c53931)
(k 5 10 0x3293115d405271671dc8589894e5b453c29d2f22e9e899847a4e3148eaca18629d57)))))))
(k 5 12 0x4c49e95126a24e45c5aa12212ab82653d2e24c51d1272125188992b2f24f5210c34642b4a7a1615a80965))
(br 139
(k 5 12 0x29a658d309f10262880ac624c34cbb0a73ec4bd051920d34bc628931768e84f8cb14f404f30cb10129d0b)
(br 133
(k 1 0 0xc3)
(br 171
(k 1 0 0x111)
(br 86
(k 2 1 0x9f92f)
(br 101
(k 2 1 0xb134487)
(k 5 13 0x1dc4ac2ecd32564299325e53844471186898898f640453c8f12b2ce23d3d49c598479113ec30ca3))))))))

set_option maxHeartbeats 0 in
private theorem closed1_9 : ClosedState 0 238 (0x200000000000400000000000000610004040000040000000000000000001, 0x1020408002000c5049008002000000000000000000000) :=
(br 76
(k 3 2 0x97aa2a18f3)
(br 132
(k 4 9 0xad96326297a4255c7093f2ca574ac949)
(br 97
(k 4 7 0xe722e23c7d91314e56493a9a15c919492964fd31)
(br 139
(k 4 9 0x484979752b4c29812ba564ab919)
(br 121
(k 4 8 0xa793315e43c979792429895d)
(br 171
(k 4 11 0xa8a32458fb1523154d2ca56450d4924643c6d913)
(br 167
(k 3 6 0x2668c92f2b2604ae90f)
(br 174
(k 2 2 0x147464a3)
(k 5 18 0x14d4cc9f89b30e59c4391315e51c6b86b9f6568a19ce10e3090f246262978a493524659436c4fa62294a7)))))))))

set_option maxHeartbeats 0 in
private theorem closed1_10 : ClosedState 0 238 (0x200000000000400000000400000210004040000040000000000000000001, 0x1020408002004c5049008002000000000000000000000) :=
(br 121
(br 97
(k 1 0 0x107)
(br 174
(k 2 2 0x50491927)
(k 5 16 0x6150753c22d0b2f2a892f34a384a1911242116b68959511c248d81057966b18459112429890f)))
(br 131
(br 97
(k 2 1 0x438fb)
(br 161
(k 4 6 0x484c944c8896d1214bc9590f)
(br 174
(k 3 2 0x24e53c35c3b)
(k 5 12 0xfb545850fb49c8c8a8b0e4446156b16d6040ec90b36256336899275d4144a894753c3ec8c95218554579))))
(br 84
(k 4 5 0x81205212b43882543895aba8d3)
(br 194
(k 2 2 0x44c26951)
(br 136
(k 5 17 0xa27d8b314e2646da9e39c58d4313d4844cd3f12b0e2b6867a6228c4bca1a26306cd8d894343c4ad27)
(br 76
(k 4 9 0x568912825444682514a4bc62923)
(br 56
(k 2 1 0x578ad)
(br 144
(k 4 12 0x3026b89f15e29c9793119244c2a8b12b45c919)
(br 135
(k 2 1 0xad2b531)
(k 5 11 0x1514ad4d2b451ce111612a5395a2bc698499868c8a6b120a2938898fb2f2624d892b4bc57d23))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_11 : ClosedState 0 238 (0x200000000000400000004000000210004040000040000000000000000001, 0x102040c002004c5049008002000000000000000000000) :=
(br 98
(br 107
(k 2 1 0x54881)
(br 132
(k 2 2 0x18688883)
(br 131
(k 3 4 0x11133e5d4408e1)
(k 5 13 0x4ac45cf31761e687851a8e1868cac688aa25d4578a518651c409270f2384549ce1761667988b2ae264f7))))
(br 178
(k 5 16 0xc315aba8e92266c4ac9872c69889929619e48cb1a2228e49ca311155c87891)
(br 132
(k 0 0 0x0)
(br 194
(br 164
(k 0 0 0x0)
(br 74
(k 1 0 0xe1)
(br 166
(k 0 0 0x0)
(br 76
(k 0 0 0x0)
(br 210
(k 1 0 0x85)
(k 5 14 0xe9226908748911a2528e11333cc4850119e2c456a421c4249710422ec568b12b253c7d9171c240455))))))
(br 140
(k 4 7 0x748a2569010b141c58c9519e44575)
(br 66
(br 172
(k 4 8 0x40a2249c838e90d21c45c831)
(br 144
(k 2 1 0x528c3)
(br 147
(k 3 4 0xc30c2144a68cf)
(k 5 16 0x34a5eca79e64bc1fd1118651c124ad27e0fee489f94331234cb18f257cab949113545751952625190f))))
(br 76
(k 0 0 0x0)
(br 164
(k 2 1 0x5d511)
(br 210
(k 5 15 0x33c52aa235c7b90f22e062c6888a0e114689a12f27545c989)
(br 56
(k 2 1 0x29501)
(br 42
(k 2 2 0x2ec52901)
(br 86
(k 3 5 0xba8912f24c4c6815)
(br 24
(k 3 3 0xc320e80921)
(br 116
(k 2 1 0x48869)
(br 38
(k 2 2 0x3ccc4901)
(k 5 17 0x1011525e4688911111e4952a21641288888a0a41e4708a91463284a8921315358d1622e43cd89))))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_12 : ClosedState 0 238 (0x200000000000400000000000001210004040000040000000000000000001, 0x102044c002004c5049008002000000000000000000000) :=
(k 3 5 0x4455d2825b45692f)

set_option maxHeartbeats 0 in
private theorem closed1_13 : ClosedState 0 238 (0x200000000000400000400000000210004040000040000000000000000001, 0x102044c002014c5049008002000000000000000000000) :=
(br 144
(k 5 19 0x592bc3d9271332b4c91d2404a388b0e92cc2288c952069254548ca4bc388c314320458931)
(br 194
(k 1 0 0x15d)
(br 151
(k 4 9 0x15e6885b1229889f13239c8390f)
(br 131
(k 5 12 0x5255149c80a66266a188895a36c9f9171622a47b947)
(br 202
(k 5 12 0x1a933d3f544a49672b69597321643c6b8f7099a228b8d1)
(br 153
(k 5 14 0x9594f067aea989a527e889170db3dc3dd0113135c888ad1b63dc4aa624fca79571ce23c4c94144c4ad0f)
(br 159
(k 2 1 0x4ac7f)
(br 136
(k 4 11 0x17553c9394338a694c197915a2ec85901)
(br 135
(k 1 0 0xf3)
(k 5 12 0x24e2b48091715150ca59470d33a5750ad53cdaa6226422e1863f8d12a24ac5194b15e989e6282ab891))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_14 : ClosedState 0 238 (0x200000000000400000000000000210004040000040000000000000000001, 0x102444c002014c5049008002000000000000000000000) :=
(br 128
(k 2 1 0x8c879)
(br 144
(k 5 22 0xe9286939772b2384b595b1a61c46d8f30db44c838a70a71162cccf1413ec58b0a162c4852a4644497931)
(br 202
(k 0 0 0x0)
(br 151
(k 5 14 0xad1665ccb38c91623ec5da622a2628db2f244c73907)
(br 194
(k 3 4 0x1412665244c8c5)
(br 136
(br 140
(k 0 0 0x0)
(br 42
(k 1 0 0x151)
(br 168
(k 1 0 0x165)
(br 26
(k 1 0 0x149)
(br 188
(k 3 2 0x49c899274c543)
(k 5 20 0x3c9b14cc4c4851e4698e719e5647d8913926c4ab94b0bb53c898713020e2a0989594594e9))))))
(br 164
(k 2 1 0x91917)
(br 171
(k 2 1 0xa0923)
(br 160
(k 3 3 0xcf50c93923)
(k 5 16 0x12750c8b83094e7498a266568c345ca888ba322a2918a34c435d4b13344c7d8a8a0e26421547))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_15 : ClosedState 0 238 (0x200000000000400000000000000212004040000000000000000000000001, 0x1020408002000c5049008002040000000000000000000) :=
(br 131
(k 5 17 0x81544c528e1249e9650e2214474af08b2b42d4a30a898a4c88e8c22a4485810c52c4688f7)
(br 149
(br 104
(k 0 0 0x0)
(br 90
(k 2 1 0xcf444c5)
(br 144
(k 2 1 0xcf22d05)
(br 89
(k 3 3 0x22d4f55c5189f)
(br 77
(k 1 0 0x14f)
(k 5 18 0x1927395e21c4c94720a4bc938910b60b62345489933c4cc6b14f19e8586109934c33c88a8228c2bd23))))))
(br 90
(k 1 0 0x121)
(br 76
(k 4 6 0x739ae6789f1623dc47905)
(br 104
(k 3 4 0x931464448e8e7)
(br 130
(k 4 6 0x29e1dcad8f713326c598d7)
(br 116
(k 4 6 0x42a162ec2bcc52ca4442ed35)
(br 154
(k 3 3 0x14627c578b3)
(br 144
(k 4 7 0x15e35c598cf2162a44f8b1)
(br 139
(k 4 8 0x999362cc578a913e60464969)
(br 135
(k 1 0 0x131)
(br 133
(k 1 0 0x127)
(br 161
(k 3 2 0xae9ae26d1d)
(k 5 11 0x42a66629ae26c69893976266ad835d3339c2145451133c27c548a30d722c6511d4bc48cb3))))))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_16 : ClosedState 0 238 (0x200000000000400000000000000a10004040000000000000000000000001, 0x1020408002000c7049008002040000000000000000000) :=
(br 104
(k 2 1 0x8e919)
(br 144
(k 4 9 0x4f4a884299e5b42b5350cf2045484693e28658959)
(br 84
(k 0 0 0x0)
(br 139
(k 2 1 0xb293d)
(br 192
(k 4 7 0x18a44c91865362544ac919)
(br 132
(k 3 3 0x13d4445a871)
(br 90
(k 1 0 0x49)
(br 174
(k 4 8 0x9194725e0ca678c526a3dcb4861)
(br 172
(k 4 6 0x444fb5451d2ea5a4a4919)
(br 198
(k 2 2 0x314a3951)
(br 66
(k 3 5 0x14ea88c528e9e965)
(k 5 11 0x49c628992d223a1953d17523410ebaa6a26a2aaa2264084c50921848e9b12921a432b0a0d221d19))))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_17 : ClosedState 0 238 (0x200000000000400000000000000210104040000000000000000000000001, 0x1020408002008c7049008002040000000000000000000) :=
(k 5 14 0x1ee3ec49a6a2a2909312ea2bc29e30a7a31456d170913dce71232643dcb313d34c4d50b)

set_option maxHeartbeats 0 in
private theorem closed1_18 : ClosedState 0 238 (0x200000000000400000000000000218004040000000000000000000000001, 0x1020408002008c7149008002040000000000000000000) :=
(k 4 8 0x15a414a18989662864ca5e44cc0919)

set_option maxHeartbeats 0 in
private theorem closed1_19 : ClosedState 0 238 (0x200000000000400000000000010210004040000000000000000000000001, 0x1020408002008cf149008002040000000000000000000) :=
(br 71
(k 4 8 0x15e6b8e715a26434cb516218a8796d)
(br 154
(br 186
(k 2 1 0xa766c99)
(br 98
(k 2 2 0x1264c95f)
(br 205
(k 2 2 0xdb29c99)
(k 5 14 0x1143885696a116588a8a5e43c6985a9662a25784889329c50c8d09316a4c85794649c0e2a888d0a315585))))
(br 182
(k 1 0 0xc5)
(br 42
(k 4 12 0x4288b1a2574c09090a2204ba84d9922c44f8b5)
(br 142
(br 194
(k 0 0 0x0)
(br 144
(k 0 0 0x0)
(br 152
(k 1 0 0xcf)
(br 72
(k 1 0 0x165)
(br 90
(k 2 1 0x53db1)
(br 86
(k 1 0 0x19d)
(k 5 10 0x875d424ccf2149786786792628cc52be1513142648d14410a67a8619e57c4c9432e611436b2a0cf31509)))))))
(br 151
(k 4 8 0xa88af0cf5d4849211922b44889f)
(br 135
(k 1 0 0xb5)
(br 81
(k 1 0 0x109)
(br 76
(k 4 12 0xc893308a266918912f21b4b28b115a27c938b5)
(br 178
(k 5 19 0x93931574c68bb08a2d41c8c911726c388d315e2a2244848af1a66b90b1753145752325621c4f55f)
(k 5 13 0x1ce33cae88b14e4285109121c2b5270c545c26cc916227c134b5)))))))))))

set_option maxHeartbeats 0 in
private theorem closed1_20 : ClosedState 0 238 (0x200000000000400000000000000210004040000000000000000000000001, 0x1020408002108cf149008002040000000000000000000) :=
(br 139
(k 4 7 0x9eac69995e4fc849572b4698c5)
(br 135
(k 4 11 0x14927a464408913226346993f13f4c468981)
(br 105
(k 3 4 0x19e8e893216484a7)
(br 93
(br 79
(k 0 0 0x0)
(br 87
(k 1 0 0xcf)
(br 83
(k 4 7 0x10e49c518c925e60c8488d)
(k 5 19 0x1a4d71f648c909830ee4988708616ab195a184598a30ad26c6885aa123244588d))))
(br 89
(k 0 0 0x0)
(br 133
(k 3 4 0x829ae57c67923)
(br 98
(k 3 5 0x12f4accf302464418d7)
(br 107
(k 5 10 0x27a5acbb8484cf51c99867aa255433c850b1154af88f)
(br 130
(k 4 11 0x4d50939c5488f2424649392311627c6d8a3)
(br 88
(k 4 10 0x242106368810e6568a327d431161f65788f)
(br 147
(k 5 15 0xc19b62048488b0fe568c92464d44c8a31f639c9995f)
(br 175
(k 1 0 0x121)
(br 151
(k 5 11 0xfb11e48c9095a39c33d1d19227c91853aaa28c4c92611e484739552466d909)
(k 4 10 0x5d55144c5195a564a088f2324842a88b))))))))))))))

private theorem closed1 : ClosedState 0 238 (0x200000000000400000000000000210004040000000000000000000000001, 0x1020408002000c5049000000000000000000000000000) :=
(br 99
(br 132
closed1_0
(br 186
(br 128
closed1_1
closed1_2)
(br 144
closed1_3
closed1_4)))
(br 85
(br 131
closed1_5
(br 115
closed1_6
(br 123
closed1_7
closed1_8)))
(br 78
(br 130
closed1_9
(br 154
closed1_10
(br 158
closed1_11
(br 132
closed1_12
(br 166
closed1_13
closed1_14)))))
(br 121
closed1_15
(br 131
closed1_16
(br 116
closed1_17
(br 123
closed1_18
(br 136
closed1_19
closed1_20))))))))
set_option maxHeartbeats 0 in
private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000000001000210014000001800000000000000000001, 0x10e5449040040000000000000000000000) :=
(br 116
(k 5 15 0x9d15e2625d8f70c24f44f442b2a5b45157514527a968aaa6647c115350bd2b446895)
(br 66
(br 156
(k 0 0 0x0)
(br 78
(k 2 2 0x514838f3)
(k 5 11 0x9a6b97631d550f3514678cb1791552249391d2765785544d4c45e569067d5528a448454b451479)))
(br 130
(k 4 5 0x2e9766585c95a4e45889d)
(br 81
(k 2 2 0x4bc22895)
(br 154
(k 5 13 0x79a3e4bc6793d36c69879a0e2ea6389516615a1e49689532c2ec408871724f4aa9120ba58939)
(br 86
(k 2 1 0x2553d)
(br 92
(k 1 0 0xf3)
(br 36
(k 4 14 0x2c4398f70661ac438610d22049c85d0820d49889d)
(br 78
(k 1 0 0x145)
(br 150
(k 2 1 0x22465)
(k 5 15 0x6b86508b254cb15e6549997513e20c2080ba98a8a2bc7b93323e798a2a3a272838aab2209535c89)))))))))))

set_option maxHeartbeats 0 in
private theorem closed2_1 : ClosedState 0 238 (0x200000000000000000000001000210004800001800000000000000000001, 0x10e5459040040000000000000000000000) :=
(br 121
(br 103
(k 4 6 0x1471ce30e8086588e47c95933)
(br 105
(k 0 0 0x0)
(br 74
(k 1 0 0xc9)
(br 100
(k 4 7 0x810ba0dc208350aebf91f)
(k 5 13 0x3dc8f947147514968932462aa808b696228a8e85895e0ca2253511f27447cb3)))))
(br 116
(br 74
(k 0 0 0x0)
(br 139
(k 4 8 0x13e9696309a184449812da2bcbd)
(br 154
(k 3 2 0x5da3e6d889)
(br 79
(k 2 1 0x428ad)
(k 5 14 0x14f18463af25c41724390a32c8582297a47c53d7505123e17cc288119636c43b0e17a998638b949449463)))))
(br 162
(k 5 13 0x4591e21c1749f09f24a5e8659a62468791d25a216ca90126a1966789d)
(br 101
(k 5 10 0x9f22e4b4929351b626a5882b99210a4948109f47425ccf)
(br 142
(k 4 8 0x4f50f10a18e3f89f2023dc698af)
(br 182
(k 3 6 0x1b64ed3511e2f4918c5)
(br 150
(k 3 3 0xad262162928b9)
(br 146
(k 5 11 0x4ec9a972439b618a4f9711622bc5e84e9921928b8d3)
(k 5 12 0xbc95a9a99516215a6788f2e22f54f23e1fc6990f0bd4e4738cf1629e8aaa2e25433cc5)))))))))

set_option maxHeartbeats 0 in
private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000000001000210004000101800000000000000000001, 0x10e5459840040000000000000000000000) :=
(br 64
(br 68
(k 2 1 0xe465)
(br 86
(k 4 12 0x4993d17628cd298d1ee4941e88b20a27a6d955)
(k 5 12 0x414bb4946291d10a6d8798662349e86999e10a4383097e24a2fca3)))
(br 98
(k 2 1 0x7389f)
(br 50
(k 5 13 0x6da4a34c411ad41c918b31ce4c4448f32f227c1149d)
(br 130
(k 3 5 0x1790ae108a12145e861)
(br 79
(k 2 1 0x8525)
(br 73
(k 4 9 0xc72147b9231062f410a5eaaa34c44861)
(br 94
(k 3 3 0x114209234f485)
(br 145
(k 4 10 0x17e4bc3f883a6a6d8f726631c3a4568f31ec44917)
(br 109
(br 61
(k 4 8 0x3188723e49cc399525e15a67937)
(k 5 16 0x13b2149287f0c62fc9691f26a28c979332ec21d1d19e1ee11cf304111a56889))
(k 5 16 0x9a92506a4b49e8890f32147b8e914610a8e89a95a20c5d89a97e11a63955))))))))))

set_option maxHeartbeats 0 in
private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000000001000210004000009800000000000000000001, 0x10e5459840140000000000000000000000) :=
(br 142
(k 5 18 0x3151b1ce41c6d88911a1b4588630c21740da56a6a25440457042a2e6589893926641cf30cb41451d2b)
(br 152
(br 146
(k 5 18 0x8f8c711e4dc9d9551ee36c9986495a38c1e4bb0da5e42ec6118a2f441885)
(br 150
(k 3 3 0x5d1e6ba849)
(k 5 12 0x10a39c678cb16238c978659924145d8a99e62765545b4c546c2348094f27a314828951d223c9d)))
(br 88
(k 1 0 0xe3)
(br 158
(k 4 6 0xbd1b629e9293b17e26ab68cb)
(br 78
(k 4 8 0xa120a678c91e641c4512a23473885)
(br 128
(k 4 6 0xc71c69a8190c52f4be995)
(br 100
(k 4 7 0xa391f26a0f68393b0c546c568c7)
(br 98
(k 0 0 0x0)
(br 121
(k 3 3 0x24e24c8d955)
(k 5 24 0x11f20e4dc4292f2ea56c919472fa4b4b695536a4ac8b8953424d4498b691208267865a1e39c24c83))))))))))

set_option maxHeartbeats 0 in
private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000000001000210004000001800000000000000000001, 0x10e5459840148000000000000000000000) :=
(br 154
(k 4 11 0xbf1c62cc7387999e1748d8a31a63a492905)
(br 77
(br 115
(k 3 6 0x3a49b94520e46c7189d)
(br 142
(k 5 15 0x31c8093d1022c432d170b13dc45d0f0bd54c27c9317e2e26d88712b41427cd3143101514f3)
(br 95
(k 4 7 0xbd3cc6585720e21c518db)
(br 105
(k 3 2 0x6298e65887)
(br 135
(k 4 10 0xbd24e27cca865a0a28ec389d27a2c443893)
(br 121
(k 3 5 0x7b8db24e5144191b)
(br 88
(k 2 1 0x5e927)
(br 73
(k 1 0 0xc7)
(br 100
(k 4 7 0x4d4945d86118a254838cb)
(br 67
(k 1 0 0xbb)
(br 64
(k 3 4 0x91a2e25c41863)
(br 93
(k 2 1 0x48c9f)
(k 5 15 0x4597a1fc4b8830a628c8d9072463dc404748a313a46c178ad1ee3d85e99603d98e988cb36c8292b)))))))))))))
(br 130
(k 4 9 0x49c648b317e38c5691b16255449d45)
(br 100
(k 4 8 0x15928a2ccca96d10228c1a91d)
(k 5 18 0xbb214cf04e3cc4190f12648c399551ce4dc4e8811b60bb11e939a6254274514e92fc34cb3)))))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000000001000210004000001800000000000000000001, 0x10e5449040040000000000000000000000) :=
(br 112
closed2_0
(br 107
closed2_1
(br 92
closed2_2
(br 87
closed2_3
closed2_4))))
set_option maxHeartbeats 0 in
private theorem closed3_0 : ClosedState 0 238 (0x200000000000000000000004001a10004000001000000000000000000001, 0xc5049440040000000000000000000000) :=
(br 144
(br 170
(k 1 0 0x137)
(br 82
(k 3 3 0x26e5e49e89f)
(br 151
(k 4 7 0x29abe9ee266a595315a4dc95945)
(k 5 16 0x24e33cb994b14d2b45351f16b2f45589f1274cc629590a6abe52d2d04ea662b4c92362be95937))))
(br 82
(k 4 12 0x2244893756422d3d0721149c8c517251438861)
(br 72
(k 3 3 0x918ca11ada955)
(br 48
(br 166
(k 4 7 0x5d27a4cc38cc92ce3dc8f955)
(k 5 14 0x4f52f2c6474db14b33c33d5b0db35c5e8a59921025ecc4a4624654d3313b31271ac24b448d55))
(br 80
(br 68
(k 2 1 0x438bd)
(br 94
(k 4 14 0x176348cb19e1046b88310e6045183518e2e44686d)
(br 79
(k 2 2 0x31c628ab)
(k 5 10 0xcf274db3dc1746d98a0c533d5b11b47c56847cdb644266b091a19e11d60c3f89736c5694f4f432487))))
(br 100
(k 3 2 0x31a0e42acc5)
(br 94
(k 0 0 0x0)
(br 78
(k 3 3 0x48c408d218e2fd81)
(br 176
(br 70
(k 2 1 0xa284d)
(br 76
(k 5 14 0x13e35c9b92310e534da8670c5114578cb1c620c53865)
(br 28
(k 4 7 0xbf15621c2293d06d36cda8a3)
(br 85
(k 3 3 0x5d91e6041a4c5)
(br 153
(k 2 1 0x67881)
(k 5 12 0x21c0d4cf2ea328e32040a82044d1b4174890e31ae12895b6a48c62835862b3e25cc488336a48c9f))))))
(k 2 1 0x44835))))))))))

set_option maxHeartbeats 0 in
private theorem closed3_1 : ClosedState 0 238 (0x200000000000000000000000001a10004000005000000000000000000001, 0x40000c5049440040000000000000000000000) :=
(k 4 8 0x651c62e42688913a204508e1)

set_option maxHeartbeats 0 in
private theorem closed3_2 : ClosedState 0 238 (0x200000000000000000000000001a10004004001000000000000000000001, 0x40000c5049440044000000000000000000000) :=
(br 144
(k 5 12 0xd72c254c8e82ea8a36cca8b094533c1362e97a0c2528a29560ba9e835)
(br 192
(k 4 10 0x28463ac28e83523e0c4474992f25b44e851)
(br 176
(br 100
(k 2 2 0x3b4558e3)
(br 80
(k 5 13 0x28e8b99e2542bc8e8d62ac6d92b09d2ec25d271ae48cb98a2a3612327d55)
(br 170
(k 4 13 0x9f45d392365144c9ad32a28a8e8e32a626c398d7)
(br 107
(k 3 2 0x1451c448d17)
(br 57
(k 1 0 0x9f)
(br 77
(k 3 4 0xab1b654c95923)
(k 5 12 0xce4748d92b1da6746784d0692f423a4f91d5144e8d23b4475ad09f5f44746714546c7112e0db1c4b9)))))))
(k 5 17 0x8a6444f84d23a1849b89d1121b49199d2f23b43429c91b33a19ebc8ba32438955))))

set_option maxHeartbeats 0 in
private theorem closed3_3 : ClosedState 0 238 (0x200000000000000000000000001a10004000001400000000000000000001, 0x40000c5049444044000000000000000000000) :=
(br 76
(k 4 9 0xaa939312684768e13024745e83d)
(br 142
(k 2 2 0xe23dd21)
(br 118
(k 4 12 0x13931d7532a2f45d4612fa684d89892f251450581)
(br 78
(k 1 0 0x29)
(br 158
(k 4 10 0x172ba95526e31cd283d28a38448939)
(br 112
(k 1 0 0xc7)
(br 64
(k 2 1 0x51435)
(br 188
(k 3 2 0x7148448555)
(br 192
(k 4 10 0x90b1aaa8112f6694d69953125f4c8959)
(k 5 14 0x28a1c649d8d25ac69a128a34c4188b322baa82044be8b9061484d8989))))))))))

set_option maxHeartbeats 0 in
private theorem closed3_4 : ClosedState 0 238 (0x200000000000000000000000001a10004000001000000000000000000001, 0x40000c5049444044400000000000000000000) :=
(br 74
(br 112
(k 0 0 0x0)
(br 100
(k 4 7 0x156519ce29ced1426048e921)
(br 144
(k 2 2 0x15e388bf)
(br 80
(k 3 4 0x6988d0bb2ac76887)
(k 5 11 0xbf1235844dced10e39c498911611563888eac228ea28a330224cdb1ce28a8d9762825149d)))))
(br 162
(br 92
(k 3 3 0x41584ab10e388bd)
(br 94
(k 5 21 0x4db423b5390ab6340c82305a35c9082917e704d484190e0844c826445104538539c20ba44891)
(br 78
(k 5 18 0x39899114a38ab26648ca681508331c348d71da27c70ac228444871)
(br 26
(k 5 15 0xb097e31c2fd410f62643288a29c2ecd307a19e2425d9ae18e5086799618e70891)
(br 112
(k 4 10 0xcf1c6b08a104a27a4889f1124ac6b947)
(br 72
(k 0 0 0x0)
(br 160
(k 4 9 0x634ed28e33cd48cb38222469933)
(br 76
(k 2 2 0x4f465871)
(br 85
(k 3 3 0xca33c7188d)
(br 80
(k 3 4 0x3492b1ae5d887)
(br 156
(k 4 7 0x6536c678cb0da27c5f959)
(k 5 12 0x4ac6b8fb1c64846982e98e1ec658833620bf0694f45d11d26c174d70bf6c43094d1943b46d))))))))))))
(k 0 0 0x0)))

private theorem closed3 : ClosedState 0 238 (0x200000000000000000000000001a10004000001000000000000000000001, 0xc5049440040000000000000000000000) :=
(br 146
closed3_0
(br 86
closed3_1
(br 98
closed3_2
(br 82
closed3_3
closed3_4))))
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

theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
  intro c hr hb b0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, true), (141, false), (155, false), (169, false), (162, false), (176, false), (190, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, false), (144, true), (118, false), (125, false), (83, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))
  · exact use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, true), (108, false), (129, true), (102, false), (90, false), (84, true), (132, true), (106, false), (131, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb
      (fun q hm => (List.mem_append.mp hm).elim (b0 q) (hq q))

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4.result
