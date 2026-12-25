import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 4 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3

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
/-- Exchange the bit blocks of length `k` selected by the pattern `p` in each lane. -/
def swp (P k m : Nat) : Nat :=
  Nat.lor (Nat.shiftLeft (Nat.land m P) k) (Nat.land (Nat.shiftRight m k) P)
def SwpOk (p k : Nat) : Prop :=
  p < 2 ^ 256 ∧ k ≤ 128 ∧ ∀ y, y < 256 → p.testBit y = true →
    y ^^^ k = y + k ∧ (y + k) ^^^ k = y
instance (p k : Nat) : Decidable (SwpOk p k) := by unfold SwpOk; infer_instance
lemma swp_at {g p k m j x : Nat} (hp : SwpOk p k) (hj : j < 2 ^ g) (hx : x < 256)
    (h : AtBit j (swp (tiles g p) k m) x) : AtBit j m (x ^^^ k) := by
  obtain ⟨hlt, hk, hq⟩ := hp
  have hp560 : p < 2 ^ 560 := lt_trans hlt (Nat.pow_lt_pow_right (by decide) (by decide))
  have hsmall : ∀ y, Bit p y → y < 256 := fun y hy => by
    by_contra hge
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt
      (Nat.pow_le_pow_right (by decide) (by omega : 256 ≤ y)))
    rw [Bit, hz] at hy
    exact Bool.noConfusion hy
  rcases bit_or.mp h with h1 | h2
  · obtain ⟨hle, hb⟩ := bit_up.mp h1
    obtain ⟨hm, ht⟩ := bit_and.mp hb
    by_cases hkx : k ≤ x
    · rw [show 560 * j + x - k = 560 * j + (x - k) by omega] at hm ht
      have hpx := (tile_bit g hp560 hj (by omega)).mp ht
      have he := (hq (x - k) (by omega) hpx).2
      rw [Nat.sub_add_cancel hkx] at he
      rw [he]
      exact hm
    · cases j with
      | zero => omega
      | succ j' =>
        rw [show 560 * (j' + 1) + x - k = 560 * j' + (560 + x - k) by omega] at ht
        have hpx := (tile_bit g hp560 (by omega) (by omega)).mp ht
        have := hsmall _ hpx
        omega
  · obtain ⟨hm, ht⟩ := bit_and.mp h2
    have hpx := (tile_bit g hp560 hj (by omega)).mp ht
    rw [(hq x hx hpx).1]
    simpa [AtBit, Nat.add_assoc] using bit_down.mp hm
def pat128 : Nat := 0xffffffffffffffffffffffffffffffff
lemma pat128_ok : SwpOk pat128 128 := by decide +kernel
def pat64 : Nat := 0xffffffffffffffff0000000000000000ffffffffffffffff
lemma pat64_ok : SwpOk pat64 64 := by decide +kernel
def pat32 : Nat := 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff
lemma pat32_ok : SwpOk pat32 32 := by decide +kernel
def pat16 : Nat := 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
lemma pat16_ok : SwpOk pat16 16 := by decide +kernel
def pat8 : Nat := 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
lemma pat8_ok : SwpOk pat8 8 := by decide +kernel
def pat4 : Nat := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
lemma pat4_ok : SwpOk pat4 4 := by decide +kernel
def pat2 : Nat := 0x3333333333333333333333333333333333333333333333333333333333333333
lemma pat2_ok : SwpOk pat2 2 := by decide +kernel
def pat1 : Nat := 0x5555555555555555555555555555555555555555555555555555555555555555
lemma pat1_ok : SwpOk pat1 1 := by decide +kernel
/-- Reverse the low 256 bits of each lane. -/
def rev (g m : Nat) : Nat :=
  (swp (tiles g pat1) 1
    (swp (tiles g pat2) 2
    (swp (tiles g pat4) 4
    (swp (tiles g pat8) 8
    (swp (tiles g pat16) 16
    (swp (tiles g pat32) 32
    (swp (tiles g pat64) 64
    (swp (tiles g pat128) 128
    m))))))))
lemma xor_all : ∀ x, x < 256 → (((((((x ^^^ 1) ^^^ 2) ^^^ 4) ^^^ 8) ^^^ 16) ^^^ 32) ^^^ 64) ^^^ 128 = 255 - x := by
  decide +kernel
lemma xor256 {x k : Nat} (hx : x < 256) (hk : k < 256) : x ^^^ k < 256 :=
  Nat.xor_lt_two_pow (n := 8) hx hk
lemma rev_at {g m j x : Nat} (hj : j < 2 ^ g) (hx : x < 256) (h : AtBit j (rev g m) x) :
    AtBit j m (255 - x) := by
  unfold rev at h
  have h0 := swp_at pat1_ok hj hx h
  have b0 := xor256 hx (by decide : 1 < 256)
  have h1 := swp_at pat2_ok hj b0 h0
  have b1 := xor256 b0 (by decide : 2 < 256)
  have h2 := swp_at pat4_ok hj b1 h1
  have b2 := xor256 b1 (by decide : 4 < 256)
  have h3 := swp_at pat8_ok hj b2 h2
  have b3 := xor256 b2 (by decide : 8 < 256)
  have h4 := swp_at pat16_ok hj b3 h3
  have b4 := xor256 b3 (by decide : 16 < 256)
  have h5 := swp_at pat32_ok hj b4 h4
  have b5 := xor256 b4 (by decide : 32 < 256)
  have h6 := swp_at pat64_ok hj b5 h5
  have b6 := xor256 b5 (by decide : 64 < 256)
  have h7 := swp_at pat128_ok hj b6 h6
  have b7 := xor256 b6 (by decide : 128 < 256)
  rwa [xor_all x hx] at h7
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
      exact hc
def step (e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let F := tiles g (maskE e)
  let r0 := Nat.land (foldM g F s.1) M
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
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
  have hsym : Sym e N c := by
    by_contra h
    exact hn (Or.inr h)
  let M := tiles g (low N)
  let F := tiles g (maskE e)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let r0 := Nat.land (foldM g F s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left (foldM_fact hj hsym fr)
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (foldM g F (gatherAcc (fun d => force3 M d r0) 118 s.2)) M
  have fb' : Fact N c false j b := fact_and_left <| foldM_fact hj hsym <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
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
def reject3 (e N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance e g M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance e (Nat.add g 1) M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance e (Nat.add g 2) M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance e (Nat.add g 3) M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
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
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 e N g r0 r1 r2 r3 height code s = true) :
    ClosedState e N s := by
  intro c hn fr fb
  unfold reject3 at hchk
  dsimp only at hchk
  let z := collect (height + 1) code s
  have hle_b : Nat.ble z.size (Nat.shiftLeft 1 g) = true := by
    by_contra hne
    have hbf : Nat.ble z.size (Nat.shiftLeft 1 g) = false := Bool.eq_false_iff.mpr hne
    change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
    rw [hbf] at hchk
    exact Bool.noConfusion hchk
  change (match Nat.ble z.size (Nat.shiftLeft 1 g) with | false => false | true => _) = true at hchk
  rw [hle_b] at hchk
  dsimp only at hchk
  have hz_le : z.size ≤ 2 ^ g := by
    have h1 : z.size ≤ Nat.shiftLeft 1 g := Nat.ble_eq.mp hle_b
    simpa [Nat.shiftLeft_eq] using h1
  rcases collect_cover hN (height + 1) code s fr fb with ⟨hzpos, j0, hj0, hfr0, hfb0⟩
  have hj0' : j0 < z.size := hj0
  have hj0g : j0 < 2 ^ g := lt_of_lt_of_le hj0' hz_le
  let M0 := tiles g (low N)
  have hM0lt : M0 < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let init0 : Nat × Nat := (Nat.land z.red M0, Nat.land z.blue M0)
  have hs0_init : StateOk N g j0 c init0 :=
    ⟨fact_and_left hfr0, fact_and_left hfb0, masked_and_M hN, masked_and_M hN,
      land_lt_of_lt hM0lt, land_lt_of_lt hM0lt⟩
  let s0 := advance e g M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance e (g + 1) (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance e (g + 2) (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance e (g + 3) (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
  have hs3 : StateOk N (g + 3) j3 c s3 := advance_sound hN hj3g hn r3 _ hs3_init
  rcases hs3 with ⟨fr3', fb3', _, _, _, _⟩
  let clashes := Nat.land (Nat.land s3.1 s3.2) (tiles (g + 3) (low N))
  let active0 := Nat.land (tiles g 1) (low (560 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 560 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 560 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 560 (g + 2)))
  have ha0 : Bit active0 (560 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 560)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (560 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (560 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (560 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 9 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 9 clashes) (560 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 9 clashes (560 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 560 := lt_of_lt_of_le (by simpa using hx512 : x < 512) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_512 hN) hj3g hxpow).mp hxm)
  have hct : c x = true := fr3' x hxN hxr
  have hcf : c x = false := fb3' x hxN hxb
  rw [hct] at hcf
  exact Bool.noConfusion hcf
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
    (hk : reject3 e 238 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState e 238 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState e 238 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState e 238 s :=
  branch p h1 h2



set_option maxHeartbeats 0 in
theorem closedAll :
    ClosedState 0 238 (0x1048014100000000000000000000000000, 0x864b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x800010040014000000000000000000000000000, 0x50b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x1200040014000000000000000000000000000, 0x100150b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000040014400000000000000000000000000, 0x8102150b1028000000000000000000000000000) :=
  ⟨(br 145
(br 146
(k 8 23 0x5c4225370d317e26e8f90f2720d23a89b99ecd94b0d68a11d4448af25a6442255929636cb091e4fc57444a8a17611a23e5d8cd1465cd9b1b62dc28e5098e302b084999e1dc5a8af54429c348c729650c5f87311e0bf5849c9512b26146788f03d5759b14536c9fb7e09660c598f623c4397636cce82a98e33c28cb717e0bb5449113b3345a847ca3b42348544b788f2ce4fc9d9472349b8b716a114d0ae62a44e461cada6e514af05f55b31c3a9612aa4fd8d62428a11aa8976664c58a916a44c514a31513acbe8a2912112544650b50c23a82343a94228a598b51524b4c70a115e514549b60911846905d95119a468b317e47c348b726636c5792d2fec6aee47d4536a2dcbf93314651cc48af16a52c5092b2ba5649f9730ae98e3a8a911f15e448aba6e4b52f)
(k 9 35 0x448b7836c454ac51cc70d26342eaaa33a28c4a8ce95aa990a2dc5782a8bb15eca825153194518954ac2ec452ee31e97aa223e2a65bd552b62fa5993a2e22b6a9b0a2a6a6856cbb564534ce92f2b24481d68f845ae26144a93a5f45b8bf17f684ad88fb3ad28c498b12a6942ed715b41d6b78bb2b6bc8cd92b2a64bc5c4959532f243d6f0af5654317912b2ec4e8be9d64ed4b51411f1149d29a5a8a28578f61a41698d0ba54c5a97d5840ee33c9d17e1a463a26063a5644cc593a2a45a98109d564c695119e25a5f8968b20bb1524bca59514aceb0fa23cbc8276b0a56a198512b59c5554d27e6a8175552da0ca0ca4e8bb838aa6204b51922b57136a32ac89ad07a1a42d4b889d15e194d68b3152694da8ad5840f654c51aaa6a4c89b50d2244569a13022a88fa5e8085185b9a62fd071a516623ca188d25e55c6256d2f2534ac98523e9b8c48b32f25cc5f4ac912ae82ba63d370ba114575850ca5dc6d9ad2c256c515712ce44d790c295711a2dcad8a128abcaa650c2fc518c70ca152898db2762550725616755497883aa60bb5f52b2e26b4968b392b1664fd1f2262549d15b18509354cc399d2762bcae9a5624534ae8f62a63296105a6e4ac85489d1665348d04ab122dc551536b4978ad2fa808215532c25745f4a115a0b4228cf2aa10a254a6b6aa8829c930912bca186793a2a44045796e2b29695723e10644c9588f2865542bc9588325a15e67ab6514ae8b72ec254578913acd54e462418959d5b0952b26385316e4fcdc8db2ba312254758d3126a989bb8a35555392176c38b6afa6b4d98adac24bcb88ea137254c289b83495ebe93327e12655cbb86933a31aa1933302b689d1570935cc3987714e2cc478a8a8649c999791574dd550ae973545891371730ea57857aaaac856d570b357513095aba2753b097ae65554d16d4b521))
(br 157
(br 109
(k 6 29 0x489272d52b29a5f48093d29e56c4584fa860952dccd0ca4e45483a8e62342dccf085324498938ee2bc4d84aa8a16e20ca79762c22dca714f23c9989ea420bb13eb094f19e2246684515e2344792f2862a525)
(br 117
(k 7 24 0x3993e4e8e64092d28e5ad430ee0cc0ee4f8c614c4b88b063a564184944ac4fa3e5d8974bc29c17cc760c12ea195a0bb47cba92d32424227c4192d256a196b2fa51c928772bc484a2a665cc50d530d515e4aca305bd1f27225c3988526620c9694511a54c519210ee4f9a6063a3e4ad730a917615253ac61c45683b89727447caf0bb2569b88fb060973364ad1f26e51d210850ea64847a5a28c998959a654c93)
(br 153
(k 4 10 0x19d23e2849e8d32aa0bea994514e2bc594c9)
(br 100
(k 6 17 0x15f44c3297d14529c1bc8f0ea5349e9550c2a722e21c440aca0f614ea1a8a0af4ac6f0a1a8a4e4b19370c64f96713944d1f13d49c614832ec44c4188f4845144288f2dc24cad13722651575)
(br 105
(k 8 27 0x47cad23c81125564668b7a8655492939112514508408761632b2494aa9712ca5354914d1f2d64f823e4793e3789509f08d4949b0b588111e5d92e28c11ea49252ce5149c847b1615c2987311f43c51961095534b71062e24952d02dd6320c3985f0e22d49ba5617616a4fa420b29025d97d272494468cd44c0d24185f0da1cc3b88d1461844d98e048a924dc4b88b0ee50c97a3e12e9289baba16e3184bc3b9255243496a16eb392d056a8a95895ac24846394e1532422ba61d372ec638a317126e2e22555328e26c908a32d418e92a5626eb085da8a2a61a42e84aa7a4942b96118e55ca395f29e4843d96e24a4184ad254b493)
(br 102
(k 6 19 0x5a5431594dc9f0ae2b43d97d12f20c878732e611ea9892a260f623e959265d895152226256a98c72722244a8a92dc2b4af)
(br 69
(k 7 29 0x25c3795f21e5d86a9362844792723e4944a820cb531c18e4db7631ea282f8771ec0a95527a09429c550ea51c9596b077354355210d626cbb11314e26cb510655c8388f91e1265692712a4e844ca1863a3e1acb589b10623cbb12a3886a8c728c6785b)
(k 9 31 0x8f2143483d08524c2e90107713c2698318326c9e8328c21f4bb10618e03493e33c8527a16c13c9b0aa5d96a04296a18e4487320e26c7b24e23ca309f22616a4da5629a5c42429593d18e24c8f925073224bb07b23cb70c755c0f647cd511e27c5cc650aa0b23a94e29a0850aa479130ee1f441844c7b14e2024288f28cbb20429a29aa492136a09ec69a12ec878a31062ca6852b2022e69e91a11324a16c2ec7131e2269097111e4fc43c89aa619e484a495125e49caa91f60c4d8a92d453873112234970890ca3543490127a5794506b09092f4dc44d7112154c4845d14e25e379610a30fa5acaa96328626c5392f20454d4511e26e58447913044ab290a4a29a4848312114327ca395e4dca593e56c27c971532bc2e94f14e15c50c6f1362029788f8e660c518cf1065cca39255245644dd530a4a3ec794743c27ca184f9464bd270d999d4844086aa92584a289ba4a20c9317d28e2bc9b8898ae20d2b2ec910b395329244c959552fa5145f48518b2c69c8a9a5a13e3123d92f2922c624caa9491d45b93911f6352508f12b54ca2aca2ca2fa4283204a28a286928aa16e42842aca179762bca103b82054309732663d49052c91565530de5f51f08f4b4c18b8ae626c4dca310613e29229c6f2c60829689b08120c5793927a958a98049225ec4294335e25c9328e1a15c4be94718e4dc5c55b25689823d1f2d6b38a4896ab64aca99b526e4f45352f4845549e8b3a266781228f92b35e2998310629cad92f49cbb2744845752b2542dc1252429b92650c50d6714620c5851316b2aa6784787719e28c4191354c2050f0a72c254ca2a560f69692709b10224c5389708a23cb70811062b2a98b71434ac4e8cf4bcbb0a327cad))))))))
(k 9 35 0x47c23ea996320463863ab651cb585390e26c18e5b8a119220c5b947594c48892d25b45693d0ea5d8cd15213d31cb514557419a8f92a23e9ca5628a0ca2d4569a62cd250ee1765782145a8b32d22bd2b28c6784945da8a2bca79432b66d823ea58f62d25d8db14520c548a313623e838b30db43c52d5b3163246789c98e1dc5791e2a636c448c927228c878c72029688f96f1254ad210538db1062e68f85a9462cca39214ac638cf29a254c293a1472b24b44b55334cc4869a425cc578b1a3e1a6a586f29a33c64a6e05d84f98e2a45796b47d4927e20c9c92d0c7484c18929460454dc639211372422a42b87225a4dc6308759421c8d2cc4dd2b14b2424b49d057cad654ab8d30de2242b48d28e31c5096529a25457a8a2ca166a28832ea648a4aa636ceb11f12534c9c892a9262c4d95b27e28c878cf24236d3309592d15947cd49832a2534b9963106514bb14e2542ecb5272272878b719e4ccd50509b654d27))),
(br 139
(br 121
(br 93
(k 9 30 0x4393d5244091e4b4344a10d66743187708708d23c19cc91426d99314b67c26ca78908a7ab61a5630db0961cca132625acd9431bc998b1abe27a554a499f272674aca3e19d58c9e95b08f52c4d8a633a6986488130456c608cb0ba2846489314a66c3b8ac92936c36c8d2668781dc5d0774843448f0c921c4d4c10a740c29d590a5594368571fc3455311b33489810a408cd272344528c926c1bc770771ac34c4b28627287868a96069ab24d9030da1643590e11eaf83b83b90208c5388f0968f83b8ad94323cdb12d2aa52d1325c29c4786d93a4e4528b52523245084e96523c2999f0de29c29ca10ce0ee879b61fc8f89312e26c899531962366684e99213a6085396a3482b5650671a624c56b1225c8d8a1226688404692da224cd94938a564be87514a4096e0972d48d88d122296484564699215a4c991b0734ccad0662362482b9921266689a9720e6334a504796a689130b916a4d97e11a15c5287b23657ca988d8591925f91f2cc4a49e81485a9a22844e8b962421d432660a521c5a85a83fa7a6683f8663445c90230e43cb79336d4154154cd252224528b92fc4f4a48909495544d96526a23e9498204921c2d4438ae2cc508668ee2e4971632962fc448b913643c4e92d1963585bd210c14f43f90144c4f49093340c9f06093e13c3f89094e56429c5d11a24456c6093a5947a88515b2945a8a10999426686692d16647cad055324274378cd16640c6b12d18252cbf07746c40c668bf26ce7)
(k 9 32 0x12e2aa0bf4fc9c92e8090f28e5bc17e6886894e998809332524a8998ce266b1881053a666d82cca740c254ba9ce2d28d85391b206484408b335c2fc58ca72e414e2547d10f5f4b48be93350c4a44ba6a33a968498b94fc0e65382da1e2c829c594f459c5b85936c1f47f09f55456c52456c2d49b1cc96a6613c658db28e2e43d9a535c4f46b9332961964fca58e628e5a8b914b39c4b85b1b6818949d530e5d4aa95307a58c819661b68d98206b1ccc08852aa5a49c88711e61c5982b4cb25c5b9631652b2604aaab68f829217e3594f13e9f84f0f62dd0128e06b30e5fa660b34fc5f9364ac27a808b613eb792109530413699ac61654051b0a5a0246cb196f11e51c6096d2561cc6705985713644cb687b25ca78c116a6d93501cc4b8992b64d489a7e5bc6b47c16e998469134fccb14917e254ca95b2da26620871142614ba9351b651d0f0594bf2da6049ca6650ca994b2de56c9a88725253cb188114223c4d9ce2028199a12b10212d4b1b64b49086dabe675492da5849695927e6ccc393d1ae1a23f8569121246084f96e2928d8b2972242ca84f8da066aca3054927a654af93f1123b84990212129ca54cc9a85385f88d0b2294448a115a112908cd27c594ac8c11dc24c6d0b193e1ed350bf12643cdb4a416a9c8a5b1256555040c650692fca725235c2d48151c295530d12ee27d1f066a7213c818590c61b43b8812ce5d44b8bf0a74ac20653a962962b49588d12e998569422ca6d96313f2dc4ad35236809a624229c4f8cb2de47c279472661cc32c3c9a613e29cad09f14e1fc6b0b30fe8985691f21c2cc5286f22621c34c9b13e5c8a3a361134fc609011a66d81ecb313e4782b4cb26a64832cada7e2cc4f9630d352c44cc127213632c4fa421821a49992a166296959391fc34cb913346c54cc92dc29e9a8b514e54cac9391721b6968539a627c4e54312923caaa1e0c12064e4a789b29c5c8b339c9d))
(br 109
(br 151
(k 8 24 0x2f253c6b8c91ea2aa4ec58c64a5a25cbb12a256a4869a7a252a191314940c4ac818b32c62dca5a7228652c4b8f533253cd99a32e644c699030f2525350b3a7a2069c8952d258ca58b1a424685391b19a4c8ac8d312a6144491b3325a45545d8d71922bd7902ed6352d210d35245cc6152d4ec5945329e23659869a7a36634d390a79765ec4d84e55534d1309d15e35c6489530a5b49e8b3292948a59872c6a199e1a22dabc8a5844b0a2d47313a13a6884da42b18bf13b31c4ec970a617952d430990592bcb30d1286da8908c116a6985a4b516640aaa1762cc6999b2564841d54316a9a8f50b31a69e85db3216952d2945440c52d492ca56c5254309d1328a9591034e42726a4bb3446b84c99e0e65b89c99a4a42dca49392ca5ec6b87712256c878735cc5949c8cd2b45f89d8b19765989da7a1494f51b10344d01)
(br 70
(k 9 27 0xa18325632de5e49caaa2051526644c9d8f51395a4d68aaa962aa4ccb49892c6334638c15245547ab3a08961505059a922665d89994250c4ccd71a232c1a6a489995e5f85d98223640d5f1ea604898c722a555650f51a2324b39812e66249d91b22629230463ac652caf9695d42722ed4953c5241d5011ae2142682cd012f2688f520a19aba88918231caaab20bb15e23c205555243d4d118214e8a8c7274302275551555a46896319a2bec28c12266747a93b2b253c568baa9290864976564b58cb1661644887927e40c9d8cd266325210da204e49011556244a9693326b4b2ab608516527463905524acac216f5548d9212ea5ec304638bb13f34d4b13f1a22b5030a59615dc8a8d74cc312b796730e6b4b996148c1245092156c5bcbc961292352bdabe0bb4e51309d266284f51751a22b49589514e6a4ad98130a4545d5552429d856c2ecd15d4c288aaaa3d4585ad15a648668aaa0218e2ec53a7215a498895653d)
(br 61
(br 205
(k 9 29 0x2c667c13a2b44aa72aa8bf0bb5bc454c2a42654554b18b7a423345f8c12e65ad81090a72af95b1850a15545dd6f17e5ccb38aaad622aaf8bb96356d7921e46c22490aea296998aa93919e59caf91b4f452cf50970f23045f94344c1222b46688511e13a4a8a10d129c5d93d2e66153934235c5955b03a8d1554a18bf19a2842aa4495a2aa27ae08c717eb290f1ae46d795b44f458d3953c6152d1550ad14f3345f8d130e9c91b0b54b46b88926453c818c13125d4adb320973456105d90f2ea166a5880b02202a793d226bca6a2be58c6b8b09631ae5d97314b2cc9586bcbb2424b4658bf2be4ac6b96f56c2cd4f2464f44cc7314b43d2909d166334bcac660cc28950a65549e9392ee678c712e30e19eb182993a25444a662c6a18bba062fc9a95f11b13a2c6579991ae808a19ea30458c3186796650c9e90f18227a154448b728629c378bf0e62d47aa665d8818595335dcb39551ea206af9351ae62d9f0bca6652d290b353d49)
(k 9 29 0xb1ad64046095516d52d492d25f49689e9132029c8a490314b33c5a8d1182ac858c245594e5230aaad65bc908c2abe8a85d5032c652cb492156c52caf8f52d244c9694f2b2246ad8a11e44f4c29692da2c6a48b1a2a34c9192d4a40852865689d1331d53916a2844cd5f25a224608811ae27aad96112d53c95881a022d28d84a54f2b68780f296b0a224ea9792024e55509918258418885122274408594542b4508d319a19e598bb1827545a8a720a2fd4b08988f2c681837b0e2be9989ea5a53c61ccf20225a4ac878b1a2aad88934461458caf90f29ebc85ec5092930ebc96f674b088a8cf5a425cf515b55452d3d2269a816d33d9d1422444b85330e8d9292b22c68193d12b18758cc196728699848a9630e1229993d0a63163b9031ae9c82d4915845bc4e887a0657c9598b0b0a664ad876bc674c39af5d443c94b9209361cf51631634ccc111b53c33cc38c139240d695256514b5ac5d895296524a12b259d0f2c213c958890be15e4984997e272538594bf50c2555f25a4853314b23ca795b0a19752bcadac62b652cb190f286aa82724e99f17e50c539035549596321e5241212c65dab644b761022269e9ae27a8d8a58b48c70b223cbc8891222d25d8cb5544c8c397e35c244950af33460857d794d46245aac22969e84e93527a2d55b4542d45684088f1a41a4cd18e1a630e31cb555415e4b4692ec4cc57ab60cb11e29c4d8912de1f4691662bc6393a2f61ccad91314c0bc950af16a6b8b194346c4e4a591b2b68799e26a2ca9c8992aa0d26888918e29e50c6888f2742b4a191312e245030cd2840a5a6aa49392743d4ad0493442255b19a2ccbb1ae3765f91b40577))
(br 52
(br 187
(k 9 32 0x2862844c8730d658c819232e62249589122617c99823c933043e87712e34c2bc9b11517650c508d329644c3e8911826682650115e2eca71a232c2ecbf0404935243a85792a274ca9051854f4265352aa4b44f5212c2176448cc9a2176c48a4ad226c554cb1825685089b14329c21e4998e2fc8d8bb1ae5a8a789aaaa22a958d714e43c555032c652c5f846caf17e808224508ad17ebca860ee1824e8d717e29d211151394f48d9351a25d8d4b3217922456ac216521e57d1526a22a9c94f5a44e52d14b18e18e959031364144b88097e2d4608cb5248702de5daf2aa9612024f448d7b08958c879992662aa4c8b525aad818e478af2c65d93f04f404329990af2442bcc10fa43c4e4ad2661764f4998ee10a2f899a5613d2b457996089404d712127252c9997e18e306808c110a2fc999360ae2843c82993a176478bf1012b44f4c729c4d4f50ad95e17c428908d15544fd431794e48794b454c90bf16a1f46b8c92b653ca58490ae05c4d89995e22a4e4a58bf12626466a8615e638579760772b49d2362360932742751319a5d8d113226c5f91e1332bca70af2ea1e48d95b29e5cc898bf0af554cb33c2d4678679764844f58920227a668a4aaa2844d8890ad32c194c109d4b4ad87916945481)
(k 9 23 0x40575524da8851ea4148195f3024548992305e585454688c9292aa99514922ab6812a8aaaab48b796958453ca4a42123554b196f27e53ca58cf56c484b095b080a46ba8bd9ae5ac4054b16b5e45ad390c1554524b7abe0b7196578972065ccb58b5296555152262de52d3f4f44f52d1692c6272c296d1213d48a8d316352496a520d72ec3a8668b508f2eca78af0ea538639361324485399611e6081d5290d74cc204b51423d4524cb0a1164aa83388f18e2046594e2c64f4a191b1ea56c89a6a1122d5150b508f2b4d108f22611210c3e8c135c579764986984995e26c6b8810bb19a63a02049a929988f2524d48998114e3d43e89b0992d422901073344bf0a796312e4146ec8f24c4b503139252a189493f2aa31c4b9394544fc8a94f5fc24c4b8bf1763986894f32c2851b0c717646cf50bb115272948d720646ca48a15b40ea13a6589940c2f8491033345a8a11ea9e8638c0a2a2fcd30bb44c8709cb691535e4b4bd9952c22fcc08b6a9623647894abe4fc4fca593556c9e8b189d5cc58cf515544c56c9ea9e1a65396e0e616946c969390f21b47710f26ca78cb18e2d423cbf0a795a4b8674d329c1b45a93d30253c4e8cd2bc102aaa26091126579ae1ae3d424c7510a56c3d5291026043e8891642d4d133d65))
(k 9 28 0x182aa9351735241cccb05334ca19131492cc9d20619e048590b735c1183d17e1126386088719631c2c8b72262fc2ec0e49d1a6664ad2024b856899a2a33c818bf2024d840c8f25a5249593d20233c998d717e34c428b30c626caf021d032665d9670be33c578c713f34c048d70462fca709b0b238838a7213a204388bf16e19e2c9a215a4a4678a7334274aa8af0714e44d8a72b635c274c12d45545a8d318e664ac92d10f4a49c82317e1c42c83d0af12e6085a9ae334808f215a0a6678a5a2a4b433d0f2aa2c69f94f0814f426643d8f05361c358b504e4e8b195556c4552b0c70c729d59049103274959121555a4cc9392b21e8818d12b6808d7115304990970f22cc4d85691e17656c9d15b1812c252c2bd754cc2bccd0bb2cc244bf13335c56c478ad90a0f46b99e13a6085d84895e8a99211e2b4524850fa1e45f959272245011492d41490ea48921324149691a2124608590c91e4698a196a2e84d83a95e2cca492a0819921cc4783a9362fc4a8c10b6274af14252c318d322422a5b55510f56cb085dab246cb78cb26626a96840539192a486588f1122d46995914f46d3d24c2f65a51516752c9e89ea9e182b789c9152ec1129eab20af50c47a92166202a1ab61151122845697b26a46ca79492b24b45995e6590e0aaa7e43cb786091ea49b52b64b43c91511240880829cbb15e2b4668478e2184508b096a1e4c289a97e34d291a255434ea589fa8640c50d331265a54900e49361c36847a0608a6ba7208520a3d43287d24c3a87922a344539010bb28421c8999a2c85f86095e4482453d1825dcc096116a27453c492d24d48a92d1012251b0bb30e2445a8c392e27ead88991e344cf08923615a608a720610e40caf0c12fccb59457)))))
(br 115
(k 9 23 0x578a726cad856d5516a8a89106d324ac83d93e1dc304649ae4cc5bc4d94927e4cca1a960a198e4d92f10e56c649591221dca58a72ce8081b86bca78cf27ab592f2bc29d4b0c219e4e89698e2c64d8a7a460d75ad3f11e27219d4316d22a52c568911ae15e6488a98229c99a0627e32681ab65984549b09b31c5f8d724650caf93346c4a4ad8430cd1ae56c19d3d252999212f624229c99a462b25ad4b1212664e81dcaa94f2b652c284d758d2f03aa669689793323e2fcad92d246598bd882ac6256a583faa61494cd932fe242918a5a5e6089984e52f26656482966578a4899a7a21c565212d2584af890aaa53c4d8af2b64b4a58d725eb785f8ceac66382cd051424bc6697b1025843054b2d2614aa93518ea180fa3b99e2669e94b0d648caf89997e50c57a3613a449693045793909d2e41dc930b91fc5a89e94215e3585094a14e4f8908a73241dc5c89d3546383b99b2c66689e94f2a62bc32463a5e4b44bc8110e2b4669432b64d88a95b07b4f4639662de5251b40cbb09589314246c274a793d7242849b19d29c275432b24b429e4e94b304bb0cf2cc9f81e5394cc2cc585333244cc8dab617e4a82b239a6646c6488f1366b852d5322a2845ed1f0ce5cc678a71594cc50cb32de4fc6b93e0bf46c3b8b32664e44f93f2b4cb)
(br 107
(br 105
(k 8 20 0x1430c5a2ab389faa62b28091f28e4ec5bd3d13f5d452533056a762dc999532f62664d8cb3122d52114322a4e4204b70af32c205332420f224c7b08a8f29d83c9210ca2dc389390fa198ad27c4fc3d97e149284284a48914d43582052f2b4ac865132214284af10e2e4808da2521494e50109e94a27a438812ec6593f0cb2868f890a7625e286b193f2768a9661212044f89ca024fd1313d25e4fca3a36528ad2c651c5bd3b2f61fc5a8b908d2ec4997710e54c37649a860a122a24cbb2ca3d8a4a362360996053d4042ec3da268189e93f0b92d28a8a4ac258c4f55913d5942d47b12147c2d4bf0bf1ac28ea1a522d63f824d29196a98b0a3644c1365a9030bf5ec8d893404c7)
(k 9 32 0x909922250326614a2664fa7a5ac50c7b12609140cad1035644c8b91031269d92f16a5789ea364042368092914e2e4d519e2dc958bf04499650ca9899a7240c1d5152022d44985a90a1ec5f92a1363f8811152061961968a92b1365aca98acac61265692120a4bcaf1772065fd3f15b05695e54cc387923e29cad8ea4144087b50c40c5aa761494051b11b1845b8979492aa50c9d8d50c229c5289f2720e66589333cb31031aa3244392f16e2fc9585aa362e50f0ac89315e998625472ca1269988d1aa66cbd9530f6189484a195b2ee23c3e99b3029d96309e8af22427cc92be2ccb299916a2e51540c3025645956f32d1f08aa6695825443a068785bc7322a948998aaa2a3f89ea366089093b25a2146793f44c5bc8a87316625a192908b92f26644b56130e4e432d690cb64c62d4903c9965dd7313d594af8baab22cca1a06286b587f10f4acbd93f16146c26c2cd1b2be5649f99325e50c5f96b12680826c8da02b184994347c58c9c92b54c40465a2627a9498e05a8ba2dc5dc204c1484a384f14233c2a8af4cc9688f21e2de828a48b311e53cb192113d4d4b492d46c1894a49a979286b197b2424b4ba93d29243cb79592a69782429e902154b092d44c4bc8a9210b34f4ac9532264b487a7627a11a448af0a72e4ac87503f8924ec2c89305e26c3784f5212045794a13d204af9390fe5a84d53b0871d4ad08f2362057d0b51025084493d0de23c2848116356428e8d83090229d4909b27a9ca0a14e26c2148111e58418c5795a0fe5a95f0da3584093d44c0d69e9652c21824391303a41453c9b0812b4b315b43d030ad2365f8958a49592a65949693910a43c3a9292565284094227a47c9491508126c8d0e60aa498438932e42848f08d2c6538a791f25e5ac3f963236354a98bf256214478731262ea21cb51ec206b191525aaf81fc8d10e24c4d8bf2cc0861bca11262cca192d2261acac87b10e3546d31cbb))
(br 129
(br 105
(k 8 21 0x2be5d8774f4274b319629c4989c9871425ec564ac953605392c25253d0c4a7aba854d3d242bc8b3ad21212ed1b19a4bcaf29607d4849e8792c25943d8a3af252c564b4890af25255525e28e57c8989793a9c82785f1422bcaf87b24c204cd27c56453a7e0cb4f432c9d94e1554f4af12d64c9789ea36b78c994358c32d0f0599a21665089f1823a8590d62345d81e56927e4098516a2e5551434d415e9e8dca6a1fd471350a715e18cc19532ce5ccb7a5e8784fd636640f632c4da422649f92f18b2daa58b6a7a9ca2a09d2ec4ec50c872d49a8a115a276898c70af5ecb383387f27ea581ecb52f624c214bb0d22b48a99a46d01)
(br 101
(k 9 26 0x570870d256438a7a3441ec34475354344a727421c6b08d43c448598a48c65283d0a51640d24e889254af1020a71e46a8890d25f4878359212724f45987d1026cc8997f1369996f0b22849f0af3342841d411a9c92d296a397729c43829d3d27c2bc590af14e2242c86f21e3598e26a5948786d12a54c9988102993a4f8591123540d629caf2de0a45088f2941b86f0c225c6692213d13f29caf21ead84d869147594ad8c1a1e48ccd9132ee4cc3d8af2a6234c10b6949274ad85914a234b48cd1825dc21d132b427c29282a6653c5991310e6484845289f122a39432ee54c2bd931135b4b0864a6a2b628e3aa5a09ab26a3af212d5656514212151d1b08911e284468b294e304969551665653d1595f41eccd99a1362be0f6ac93e354969611534f42bd6f0af29ca195b4cc5248293943cbb13916d2ec54cb397b31227c4849d1424e4b793f5541e5610d15942aa5089515559c9faee52c2caaa989304324439472ca3553510f3344844849526a3546696523652d6909520a15e9e94b08d29c66857982638649392cd15)
(k 9 26 0x90a7a31613b27c8f13b29c919632ec274871475fcb4926354bb97327258cb28c6057d394f4bb5ec51c3f0a113d554b190f04e8651829e91e2bc9b090a7abc84d80e42789323cbb1af19419c3f14ee784e5bb1ec121224669761ec6485d4bb1acb79732c2176bd84848917f5d4cc847876284b08baaf65a49b0bb2f61bd394541ecb19532de4549d83f64c142ba9213325a4a49590b4aea54c9c99926a43c908b9115594af9492b25d8dea260ea9696f2c6978555152be5848985da722cab19732f61ec5552f50c27c899632be43c1d8aa96f15327c879612c65242863349f51c2744b26c44c6f16364c06f2ec89a8e2543c85d9723045789914a1fc8f13d2de54c8795f15e58c7b66c29c2f2979690c92e49e87926c5298725a29e9c96310f51cac913292a589e83a96514235426c6b51ca599b2c61646487b46c09b2bc60a2a4d49694b2be524ac89ea72324b191314b50c7309922a5a450cafa72142234c92c65ccac9661390a72c62389c8d623c4e57b27a4549b149284334b19611635642953926a4f4bb13d22a5985849d0c654ca38978a7a725847909614e4f8930aaa585089714a5cc4c879112274279770ca17cbd837a26c38668c4a5e5782ed4946d01)))
(br 99
(k 6 27 0x13a5084e966214398b919e2244ec5b13b19c4d90f10e2fc27c508d51121a4a48af16e808678f624c2fd531594a4182a1a2a25e5392313b25254c498b328e52c51d3d4ac4548f92932cd316546c5d895)
(k 9 36 0x7b16e0908d25d9330ad4e49f31e27a2665dabe27a57c5f056a7a264489631724e53f25e2c62c65d85d8608a11392b4668a626414ca50c60532249a8a50e64bc608691325b8790be4f84f96a2e41fc6b14b2cc2ec1ed391dc52d3b47c2ec4f92f21c166294bb1390ad4849f2c24acbf09c8fe5bcb59952ea4fca19592da57cc29610a59651fc2045aa6657c9fa7a1a44489a8b548427db325e68815d652966544e8d52aa5d44084ca6a584b186d1434fcaf9334045fcaa8a596f25e1a4bb17e674b39692c69689c9632de5ec358912662645ec9b27e52c1dc2aa4e9762fc7b34e17eb589c99a13e0d63d96a1552b41dcbb16a2fc2b06d1552052f07f0ee25cb713315527c9793b2c251d430c387a5fc9d8b917615a2d45c8f609c5b89d25e5999e1492eca193f26a264648b70b24b42e8b914b46c564af2aa58cad8aca761769785f0af1ac6741dcbb334274a712d2365f85f96a2d6b28a116a684448b70b71aca989d2022d243a925ec5b52b30265454d151aa22a404538cf2de4fcbab0a2a62025faaa26654c791331334ad632764d459c9f9612ee8d833ca395534a274c49772de59d492ea2c6a9850cbf4cc3c85682cab217e26d671960b23c866a563544ea722c69a866a764f81761ad49142669432aa1e45c8b3a2a40867c5dd352ea59d490ca6844489d2022841f4509432ce224851721e46a866a2a368a99334b41555a4b686d4549c94925a46d2f04da2a17e29cb09494ac9f826cbf4cc4e5431474d48d93b196133524aa9472864d48d93b2c25d8aa84d943404bc92f1124ec53ab24b4d134c1765ac165330cd09d69452a920d64092f26a2ce2dd2b040a5e5249f8533064d4659422a6a39a61f4a795b2969488f43c24c99814c9f2bc538d50d52dcb18bf16a4bc95)))))))
(br 104
(br 121
(k 9 30 0x42c998ab0a72762cc5c866a4e4cc6482b41b92127ccb47c49c5d04e9551662d4568991922e44987b2b68f90e29e404a48992de4cd0309f2148d8a7484871215549c9471a64d4b294d2660d31fc55a7a54c34c248592b2668284cd61d1f14952c29d312464b48d9032ec4d8214172698939669086727e21c21c9992109f2eccb13f1e51f1364b48d92e1961fc9394d2624d42ad391754fc15db31328988f9390d224c3f92a17617cdb053d0342c2ed0128c2d45398912e49c5942549f0ad16a349570731dc3193b14e59c59a3e224624bb84b29259c9d85314e19699853a8e14947cc195528e67c9a96727a13c96aca0571e4891b621cd304294e2b4448611423343304f9a614e0b66688947c6d85a89519a998b313622829d3327e5184f96525649c558668d2292264db17719a8d8891660ae3244c8ab28d0108f0b32026688f89b25a5a8309461a64488f92b4f4a5aa614e1995249095a1125583a96a16a2488112146c1a45a8ae25a28cad86f11e52cc78db28409e3b8db4d41fcc393e5d96e17232411e3252d1696845c8890ea5e4a18cd0754c4a58989a15244d97628e8d85d93910e8f8950db32c1369689527e2a6254ada3e4c4b716511f2ec4aa6a8789f89988fa7e499472964ac10a9fa1619a0fe2cd0b1b64acb393546c26c5b89f04fa3e4c43e8e61242c89911a3247512111e4485592b0974cc8d8a30b225664849932225010b52168782c94e0ea4041ccb719636c5589f0518f22ac2c88529c5c8891922a85b8809462cc5589f0a31cc5388f8a725c6488917221e46c4b8db112428ce16a12eaa8b3286564214992629688593123e29c3b8490f62dc4b85a90e2464282b93622421c518b712e4c4479321368d85f0a71cc52c9990b26247c25c730a62b69e972698248aa9311a4ac8ab0b227a5c88911b324724c39b629e2e5350ab30e52c9889b1924e490aa62a64e52d2ecbf)
(br 109
(k 9 28 0x6925c33cbb25e4f44c8a69924ac1cd6309d4045085a96e19c2dc5a89d2666983c99a16314610cb70af33c4bcb317e0f6498b510119ec48a105699e4e84e83991e2bc5094322a2cc9590117e5d84b89915a274518bb96659c5089516e9988d46c15e8091512f33d2302b8cd44c918a1146234d98af0d2455272aa29cad833cbb25e44ca195311a264b395b12a19c4989b25628c254cb15b16a19c519661672d48d97e262214448bb17e7244a95b256be85d8bf12a2cc5f0490c2224539a61761e4a11313350b112324ac9492ae52ccf27219c668d310e23c958af1132ec46d012aa4549186788f2ae4848a8af24650caa93913e9785797e234a995b14e5584544e92d15349c4bc9927e17c568652361f43999234c4a8cd0bb4f42ec8d2162041e4b522632c25e448b515a44c658731021f44693311e55842ca721c49a060bb23680897912164988990860ad404988790e21f48a8bd93a4fc4492756c99825caf25e5cccf2ce13615cc19732062b43e87b2a64a84491a11e2ec438970e628c3e9270c24cc4cc479594c42ed3511a668808cf1762f82b8bb23658c8184327211ead85919e4ccc90a491e4c496a160648ea2bc8f08e27c8d92712e17c4c88716e2249a9330f2334828952841e425c9d2d49d99e2748d86110216a4387d0cf25c454b70692b4274d30cf4044685793219e2c88f1552242bc4787d3245085a899192518808af2926685accf0b22645088911e3250b0b50c921423d492f233c8d8752662ae9385a8978ea4e53120a4d426a44933454bb1dc27c5b9551424b44ea561460ea2dc9693529e52c792063244485911e3345087d2e620428c3a90319a284ad216234cb0b51592ec4d83999e404478590992bc5543a92a224468c92fd0f)
(br 129
(br 153
(k 4 7 0x24e524ac93922a354a9947)
(br 99
(k 9 27 0x48c318ab03b5544bc872862860ec8f2ca4ac298b28be5d89184caee2844693634c29ccb11b11e2342995f0fe2bcb294313a1c49303911e4e553089286234d51790751769c97f09d2eab18cb0bb1fc2544ca3652c554a9a4217655850a5a0e25245c83d4ac2d4d58ab1422541e87111a1a42c9aa13a56496985292264b28b90bb3544a91224216a5d8a719a44c5085925a4ac934f413643a1e1922bc4bc2bc4e9753244caaa50c1dd5f07b156a983784d956a384c9534f46646252f2043126497f21e54ca194f2962e4a39812de4ac90a762eab083d82ad55176144a1a5e5849c9534c44e4c294328e1432acbb8af24651c084d30b32a6c3aaa256b08518af2a6274698551569890e1362cc224a711e34c4c4a3aea5949304ea72624248590d22d4b497505793ac39613544f49794746d150438f62ec25cb99692ea2eabc8c797745429c5d96918c4ad6725a978918d22920a329c9915eb289329a25e2cc4996757c26c8da8e1494bc8aa8613a5249592725a534b28c91321948a87f2be2cc4e46a96a55850cb512616a4796724e44d5309925e126538b2808aba5e5945653d1d48a85510e354524808968f25a8af9494ac57c850b22564484c92b2346684989b2541d45a94211527a49c1e4b51d4968cb12a28466b1e1a621c5247f2bea384dade29623c438932de51ca313122a4ac9d927196564448b32ca0ce328ac9aa2d4ab0a30c394221c4797916697843ab213a4685919a5d8c092b2fe276a388914e24c6645d09d1241e8791325c8214a492d1ec2d2448de23426c7f1261e4c904caaa6145c9751755244a8651aa2628a8c58ce14e6985249d14e254b50b914e255271554ac29ccb43d0b)
(k 7 31 0x21c43a5e59c508ad179334b19772a657c4bd3b0ea2643c94b22632c909391360a19763341d9772c62650f1364ac2593b1962b54734c3249394653451d230990a721c9585d95e48c37905296254908d519228d150634f42166596625c13a659152ac80893)))
(br 144
(k 3 5 0xbb5dc5587b35a6251f)
(br 156
(k 7 26 0x2b623c15c9b10f1ec9e9a629caf813a8795329669a5e202918809662ac44c979432d656ca492347c4992b2b25b49e96b13a2e44997934c4ad2f30a2cc9894323e5243695f1922ac918c72ec4a9270b399e454c195b08a8950f64e97b0fa354a5a6631c5d8bf19a28447d1329a19e9f856a563244695f2a648ccb)
(br 133
(k 9 26 0x7905393d2548a88792b334c72a617e43c4f8cd28c8d92d1152cc248599591642fcc90c727423461c8929a23c8f8958fe5d85bcc727a0fe5d8b3524292938c922a51c4791b2662fc669562b2568438bf226264388590be184a49312d49686730a11c2c93b2ce2ce4c94e2242aa8791b2d22648987d292224a30a309329c8f11f2924e8c387f25e56c1e4aa8ea598cb03492f524bb10f2262ec438a319a2645994221e2ce8a92d2ca4f44e91f12644c599722c22845995522a2d29793d2ae5252b0cd2b43345385d2ac52c9d9812de44c4389897914b5245f981126564b507a12d25ea59660a629c7302a9122d4125491325584e8b30b25c8978bf27a256599652c222419cab3121264e8b512b2e51531cd30a313f0c913e5cc1ed432ac258590ea5244388f0154954042585913a324a309f5ecc71492022aa4f8c9146534968d52cc2144a8992fc2aa4284e9665c817e518ab27ca482ad011243496a18e0f23248d92d0bf4fca327647c3b83f92f2e45a97b43c1152ac9d32c2e4648cb05928c8d95a13a124cc81f06210cac89f15a21c2752f2eccf)
(k 8 32 0x6791f1492364c8691aa27c3d8ee414a58a114b2368988a91e5b8568a329c4e88d09f22625a44cad11a54ccb0af29250c4f96714e52c3d83495a4a869889a3e5c832ca32962e4ad99216e236a49312b655496959226254b511313629cad91b146254648cb15e5f846ccf2ee2ca9994f2964ec4b5132b223ea995b2ec23e898a723654c43c5ba02454378bb31c2e4c39661351892f24eccca2a4c4ab9a61a6a490127a52c5991f07722653c6495b2024f459a369784bd5525a2cc4694d29225a234cc949404a393d17246d2b14720212d34cd49792ae324ada6a4fca594d2924c4958564a987b17545427d6334c50caf0b7a1e968a998e1691325250f4acab9012969788a9532562dc648ad1765193d16632c4a91f21c224969491494cc9d98349c2b49a88098e2d45c93f2ac49923)))))))
(br 153
(br 144
(k 9 29 0x34c5d59b5649683d4bb544649291eca38819ae2ac2728994b11351cb5867b36226182325751ea414db2524f8818d228e958bb8db1924ad3d04489d19aac92d27a2dcc192b1924a5ad09f52451ca70a513e2e45a95e1b62b281a4e1ea34ccb09319229e93aa619624c6991a1b634c55caf92d1725f4a3b368d8bc90348c272ac8d747c2745dc2fcf523e1535d4b71922b8ba94a2a62dc450d765424d030528449ea695590f213a5c83c99d1a63345d9572ce524d496a1795645457711f274b3aea34a2fc5aaa62a25b55f0bb1723342fc6b96a2b44e99d4a43d4bab6a4f854d792c6114668c909d295390ad2ea254668c936a274ca9812f23485c84f8592fc4e98318f2dc2f25b8bf54c47d671b54e42be52d7729c29c8f9ae2a2918c94f45e44a96723e2ac23e204bb27c5dc4a88114632ca709f25636cb38cb20628c6f0cb1fc2fc4f92e3d8bb8b912934c6d8c119a3249c84aac64689489d1922d52d0a732a2d46b8b73525fcaf9b52563d49ca4e7984e46b8b93423d4409b544c40d3d25a5442ed492524ac5392724646cd50d48955b419614a409123342bcbf09d15467c8516a35414ca8a0a2a248cab8d70f2274a58cb36e6957356449c9193f2d62a2ce95358c40c5657951c5d458d6d664182ba8cb2fa3344a8a316a354d28af0bf35cb98598bb15e33c6aa4e146a384aa3638a254f352448c35cc58cd40ccd905196a78081564c13422d45f84faa25dcf30cfab247c7f0a728c6b97328e2bc51d2324e1028d9b53d416a7985d9ea48c599471aa9485256d24e46d2b051d4935246d753245646a94f36a3d4565054e417e32d591922cd2d16f16d52c5794f2ae5446698116d2f2335530609762c8b30f335c2ed0305c9769184f9034e454d2b14946c274c94f4e71532be51c5592b1122da4f50324e4a515)
(br 129
(k 9 31 0x53866cd48cd14255d49262254a99590a1aca9c9b657c32d0b2024ac274f3028cbb5244a96a13e06d2fe204988f336c539512eca3864a5a29428e518cd1b624e569961312bca992a13a1e4968812d432c4e8b5176224a98c926c59515256878579493542ec10b49ca314e54c5d4519e65b4498565492a6534b29768786d8be1cc4d8b515e4ac9195125a4546a93d30449cb90a710219a4a95644c42c6496619642c5a8bb5945d9731364044489328656c9f9953025b44c5592ee57cdb0c11e4304988bb13640451a9a2e4524c91aa1aa595392a217214652a5a1e653496a561994e5151494f4272518bb1b6405130af22a2ec3069593125a324c1172369ae0d75244c4bb362604b68892564148a9511511e49e92d14913a4f4808a52a24b559095931524b90b925a2b2a6896aa22d44c44a9055259913d4e407528c578cd524c912b1664549c8649464b4cc8d70895649e90512ad68968bb0bb6b42cc9c95127a4fd49354e7)
(br 109
(br 164
(k 9 31 0x19d275271425e41429396a68449d4d43c4289320a5ac4156d2720fa959012a24a42845bcb98e653c33cd766ca196737e8d9af1a54fc35ca7aa25d4a582fd9b49c6bc28d2754c33a9497556446cd79672f65d46992769c46cb78cf1766ecbf9432f2b185f93f2de16346c6096f0c1564e4a1e5d4a5ad63322fc13a35ac2bb84ea7260c1424f90503e963674a796e26c5f84291b35c599274ad650890cf46c94939256404950cc84a93aba9a51bf304938248bb1ae7255909f4045ad3925254d311672d64c4f514e0b569443d4f14e5dc29c5fcc149cab8d2a9a1826b85daa216b43c6597f0c135c4c4bf202324a995114d46d751270b51a45d8a7a3635ca88d333c674539510a6176608569ae55ca5ada21e5d414cc1142544950d724e1ae5d8c92024acf542c24c608cd14e1ae564b50a749c4085a9652ec58c9506b5d45d5310a79268d866a02798b69750b79a546ca59c92ea182c3aca27c858baa9e54cbb9512b24e53d)
(k 9 26 0x564398c90f2534989750a716e25c378d32842487d0a895a608679321ea80824ca11a61742a8730fa9486795e15e244608ca1535f44d89d3522cc898ea13a5b844c7527e6784e9120c935c6790a0ea9385986baa249c448b6976304aca160c94b413a878f34a56115b2725cc9f961156bc8a8a0ab289fa620cf1ae2bc50aca42c5da7a0aca6232ab0855156595990ca224a8aea22619e5d8d73d46d1651311662bc6b8ab27a369392c28a8b509906094f4a44c4b519687842d291766b8a72261ae2ccb39312dc53461d611ea5d489a4e2ea7993d0695671962dc5da1e2529f93d15312643cb393d0f62ecf30d721433cf520a19e30513564584668b329a2ac19cbb20229c7991325a2c2404829132dc9e9274ac564328f5224810b32ce284559530a129c5ba462a23249590f2864b45f95f2625341ea6758108d5845b9a516a4c4534b2af24045d91566444a36157534b3898ac24549e9510bf1ae948b6ab219a80839ac629a9c86baa60e6958a315e0bf30ebc96f18258cc09512b234ab38a9a7e24459d6d16d29a26460a5622452cb5a2a15329e5bcb996733e6549f9632da584acaf216b2e62fc5aaf25dcb3961352265315d50f17529a09d5d4a688d1229f96d0cd4ac4c87aa724f4f30bf48c1ecbb96f2c2694ab9631775448a92317d59c34867abe8d82cc5b83ca9a4aca98f5274428af3022522c84149d15e9c8d717e0cf17e9c931302544b096a19e5b4990b7272404a109310f24e8598213226224c539672c61a4b0872564c09015d45b51566495))
(k 9 37 0x25c24ccd32c4c8c91722d4828bf2be66c58c6bad60ab35ca32ae0bf3ccd310a2bcc597b0f316a4f46090515e4d8a70cd33c1ae65a260cd32c9697b146738cc8ab0cd26c24cc113a43cc597b15e324538cf1cc43c5bcd31722ac398799ce2526784c5a52ea594cd1314b49e86788119689a1621643d1509e87f24e7399920a2dc42cbf14616a4fc2b45a9ae17e28ca49513341cca59724b4704b28cd332608608bf2ac29260a4e274649e616a53c5f85b87f25a664648b917e7994b0f31f4508771564145189d26c2ce5f89f2c609d525271922ce608519ae658414509ce5d8af0bf0f352417ca596e58c5793d272698324b29ae1ae9ca260f35251b03e8cb2924f94d15e12a508859ae2dc8294b43d2b0e715c51a924148a8d517217eaf8a113a1b4b184b12a1cc2fcaf1273244d8578859463782f90205fa4ece93917232442c82885a562548a89d136609870fe4f88582990b27c3f8d332c2562c64e48094d49c8a95b39c69885abe1fca98f612b17e2e49c8c913658c6990527cab0a497e19c9319a25c2624b4e729c0d52fc665750c2204bd873060aa64aa1645455d2b1494f454caf10b2ac5aca335c09f2fea493d22a1ae958b917f32c524a319a1ae25ca70d73244e8af92b15a1845f9ce859392c62bd670c927289813aa495b29a32c5697f2ce2fd271363344b8a71265b84b8732c62bc6ba7e192262898b2a925ccac8d720a2bcb193916349ccf05f8d319e254bd8518e61e4808c942c6a91530225cb387b16e57cb189315e5dc95a362a642c5d9390af15a4146d16e59c8d8d30e732d23019cbb03a9766096313a56c2ecada0a1e45249527e73860ace334699730fe25c5791b47cb3))))
(br 90
(br 195
(br 121
(k 8 21 0x518d30f65d44b94e13e808a397e46c8784fc9f12124d1f090a3e23e5f829c9f21e33449b3621e594b728e9a895aa60d327c9d06b9274ad0b12121e25c518ab0d33050308797e23ea49591ea2b4209832722dca591314e5d842d270fe2fc499010d710b2fd3f14624220295a9620229c9392d4e418293ac6a48bf2b654ca592b0421045185f8ae1ec8598b2c61e4cd10146c2e50313a23e46cbb2cc2a6878d312e46c4b52709394e5b8cd18214e4e9131ae264db)
(br 109
(k 8 25 0x5086b951124772b6299761ae319831492526996317e254498b786997624cce9672725d4aa8d71a41dc498f28793d1320e26a49c9512c24f4bc9491a628c9483bab62fc4f8b328652ccf06399e908b189904c96634ccf2ee5e4b7833d631a4898a30bb4ac2c62eccf18e2842b92613a3c85da1e50d1b0bc92a1f4585292ce21e698c4aaa49c6b8b327a484a19694544f46795b2524545797529a918a709d85f2ec6982853910250cb78a1ad21e4c724e22a8789eab217643cad92626489a0610a2522523892b1ae66449ca12ea674aa96905999e24c99050b0a1ad0f2045a4bf07aa52c486b80747129e4ad2912224c5190f33a5549518508a5547901a4a725435ccf03592a87897aaa252498751760b5790665a912b5a45190f2643c9c11050b)
(k 9 27 0x24428c9f2269f8c71721a45589f8a30d22e4450f651cb18931764e431c54c51b3e4e4ac867ace4fc4051316613b2642ba5e13121e63a3613e4ed1f09f96655840a461590b32645c89f31c9485701d53f20415c9f15a2eccf18b17d18e2e48143c02a4397e352d0a1618e4d4a58b9302172b38bb2a6ba9a607f18e18c439152cc4b91b0f6244349472c60d2899391264a89923625c2ecbf2761ec5589514e27cc72ea23c2ed3524e15ca78cf0529272fc4549f17653c559352364e4679664fc26a598d30f24a49c8572b227d1f08728c10eb38570fe1bcb18cf16e4fc5192b43cd708511e1fc2889da6a5784a4979312ea4ec5195934c8d93f1ae2554906a8698f66788f98e19e4e9531269084e49888f12f4d44c497a9287890a4644c524284bb0750d24b89793a3544f85c85c8750ca52c9093e4548f10b13e23c6a8a124c292378934e44ec1729eaea3d8438538f627caf0ba8d24a85788f1e425e8593263829d0b2464bcad87b0794f48a89907a1f44a8970792bc488ad2266088a81243c8871bc1f93b1722641e49e89648c4049304b0ea2ed0b31c4895b15a4fc4f96614e2724ad3d12218e80853a2a2648587d15a4fc478b92ac5192709f1652ec8a8950bb2cc4f43c8ea0794ec6f2721763484089513ea98990812b22550b35d03)))
(br 181
(br 109
(k 8 24 0x4993517e9489930619e1ae35d6333c624d30cf2fc5cd2f146a483a8f22de6856946c54c9b04e97659955272166938949552722ccaf92127a5a51517523628ca996327211c5089d0bf31c4d4aaa2a59c33cb324220493a9621e4e427cbb2d249d2b2863122de9c96312625c9d94329e31c9e9592a64ac908aaaae19e8da2605fa1e2cc55a5246c4c91324e79824c950d7204274cf26a4f490ab629c46cb489d21e4c42046b8d34a40282114d182184979151594f48d9691424a85344e9ad2547925a2623a84a9221ae43c988ccab24b4ad0812ec5a4bcaaa1296144e92725a29ab499d1695549ea5616650c878a31a655443c554bb4c453d2b25221e35d590d35dc2de949314fc5fcaa90f1314a54b5250b)
(k 9 35 0x46c6783ccbf2363042fd130d742c24c811562744d4cf2542746797643c42c5d8358bf17626c9690b25628c4e94b14e7986ba864ec9786ba2617e4fd0f0d735444ccf11f22625d2115e4f81f4409551ae51c42d3d12b454a19591674d44eccf2ea52c43d3112b2169784ea262269093e48c8d9a64fd0b2fe5543d9312025eca19391aa28cb194b1761e68d84ba2609535c508871aa3064087529650cad8bb236938ab2761ae9586b8bf4d44989d22a25625ca593f29c07f4fd1f14652c9397523642c3c99a48c29ea4a5e2361aea996327e29c8a89d2726983f93f2ae6048a96324e4d49c99e01c99a798b923633c53a4224e13a4085faa66649c95717613aa492f115296909351274ace710122a246569312bcb306990f236808a72be1bc46ccf0871322041dc204d71532cc188bf0a129c4e85f93e2362745549ea964acab89f524d30b326c6685392a136a18a69670de50ca38cd2b225ca98bf1662749894b44c166b399e85854d0b49c1572048d9a654d2310b29252c4e9152c64e49d9232368f8608404d34c4969732a666cb193925646c9392312a35c404b323e9f86b92f13a1a66796924e47d3505d50b2764acd72ec0ee2fd0b22a60c9e9852464d49d89b19a2ec5991f12a44c9312323e0b3204aa84093e2ce95a162965c85c9764e442c4fd315244ad1b1494d4e70691ae5589e9152765bc3c8a719e57cac94923e23e8d929484c7))
(br 167
(k 9 33 0x5997b23610b10e18e478129aa5dcbb2261ae2ec9189325e42c9b07e1ae27248cbb2ca21c8594e2544eca99730ca6ac9697b51c9590110e6390b22a4f8564bb15c27a538d72cc9f84a8b3304202bb88f16635c1f8c10bb27c8990b57c2e44f9462a658ccd09aa0229c8a82b21628c2b8f220246c858b325a3344e89326451c4c51509198e808a325e57a062169381721a85d93a5999e1ae54cbf16e0bf2ec9e8a30a354c6681a4bb1464b4c996327c2ecc725e2ea26d210b32bc4ac249392a61a44c92d1722bc4f4d71363543045c93a31c31c35d4912a8084082a963524bb0b317626c1a4d725a29c4e52b2965645ca428185c93d1365249f94b22a292808a32a22dc679294d4e714725a5448a92927e4aca590b17e2dc51a1e17e25642c9f18235c42d2712739c8d8304969ae8186b83052729c5191b0ea3349c8992a65987393a17e54c408b72ecf302fe4995714214231a5235c5197518317e674bb9795450f09333c978679660d2b48a4ab25549c8959513cc2ccb19531464e4948934f428434a2648c28c4c4638a34a4790bb29c35c9c85098e1aea48c10f28182cccf26415743c5092f04935c43c59a3628d4912b26426c9d2aa2a648c978a31262648988d8ee40849ca58a32ecab93f29c4a8790c2a1e6682ed7f2aa35ccf42cdb)
(br 188
(br 144
(k 8 22 0x2cc2ec5594b39c4a85d8d31a45685c93e5244f4db1231b69c8739354bc4e51506d99e9395b0790d3354638971d5151392446d8af93d35c17cb92922c6978ad1632721e46094b172a384ea260ee6686dab649caca0624651c698ad17e2dcaf8cf2b618e6d8a595b4bc9394e06b8f689835d1327a5594b0ae2bca48c72b62b51f0954a42ea58cbb27e27e4a4cd0db3040e4a311f1e41fcd71632b235c3c89b2b6624d32960bf1e51b0db1ae335270bb16635cb90d740cf3)
(k 9 26 0xfe4fc8a96327248c4b96650c668669e61668d87716e43c2025549fa1628c8a8b71e626c879a60fe1ae9f93e0d34fca703fa7e678858f32aaad8bb08506b99e4c8a313629c918f32a62ecdb1812a221e9c8678d34a4608b92b446c8992f11543c9388d97625e66a0618e56c8994b12227c2a2498454b32de6b91b0992ac5086399a25c27ca30c70c70c71e4b333d0b063a1639c6927243c49c9893d12925e49c51a16544ac863aa62dc56d391772b226489898aa64988788999e4e856a4614d43c34a360d2539b6093a529f8d728e29c1fc6b8b714e2fd1f2367983f90129a46c534cd1ae49c4e4a69614c417c9390f27449cf340c950f30939e635cb313651cbd8cf0ee4c48d85d424e665652eab3966354c29551425f44f41d0992541d4691725450b0a5ab25dd2f0f343c21e698cd0bf4fc42d4b10b26ca386994b47c5d89392f46c46d432a20d29e96311b262564aa9472c67393931c24e4c8a329a21e949551552529795914e2444e89793115e274cf28630a24e85a3615ab18baa7a252799511274e4db11b1672962445097d2aa3545d92f1751a46989b1855641a4a69534c50b15e27442c938932ae5bc5789d2c6564a727213213a9393140446d3d40d49044ccf27a2acc08932a64fc33d4b10f47cd312a49c33c6990f46c5ed150930d333cb914e1725d95b04e9764546b8a3122738598bb1ae18c4a87914651c8789b2962fcad82fcb346c808d33cc3344a89396635c4d8772f656c7394315e57c9e8cf18e9488982549946c978c1a920bf46d510d266c58d5314b2364c4af9431ae60493969454aa88d8cf13e4553d1e62525d95b14e6d850d63097ac6a386d92213ec588a972554568b1a1e56c43ca38c71b6988f311535c25e4c89515a584ad93f1ae28c798e71aa808b48911ae28c798cd1b634cbb097a021f44994d2c257c4b96927e1ae8da262c6c092740d35))
(br 144
(k 7 29 0x19e25a554d33121aeac89344c13aa8a464a42542e4f509f2fca589b14b1e42752b3cc49c8992f36c1c4c29350f28d9150daaaa565030dbaaa34c2f9232564091529651cd085c93ad48610d22dc669c9044cd71ce1848a8cd16e25ca38b323e46c579a16a5850ea2444a9d938236c819810f26253d)
(k 9 25 0x6da524fc8595f2ea6241ae9490f13248c36cf32062454d2aa2529e85a4b3ac24bc8090b2aa0b3a5ab488997e6386b9662b4b086119a4bc4a89f8cd22ab495b5449e843c571e61ecd0a521e64a442d690f2584db176c285346c53f2c24f4abb0a604aab8213f4a4544429722945d89d33240c3a8612024c5891142163c84a92726252c1e47992318e94a7e27e13cb91930cd4fcd313f2dc1ac3c9511266d8678e71e625ccc93a2624f503131172608751012440494f4389732d255c498cf2fa1aea6b0a5943a92713a4c49925aac8b48c29014a4ce9892625548189127a16913f4058533a55431c454668ad12e5986154466503262080aa2cc9292624f5a91c127a5558910f19e40cb91552741c4bb0ea22af61e627a8590131255440429c124288ad0c21c443d2913c5b8578d2255851472025549eabe36c4a45194727a36ca69551a660414a69ad22526a835a5a8589903caca4543498930236c388132a8b0a4fcab86925ab482e585534e0961664450ea2d24a4809260d24a4568b32ec1b69493a9582ac5c92b1764044acd744cad88992b0d2534b192d14e4f48a95b59c31c29d2b48c455272521ae256668b318279863a1e04b8932c2ad94b43c9f8798bb4ac262544cf27a6243ca2613a59863a461a6539b60db4a49184ea5639c558b30f347c33c6da261b65a4565011e49511f1e621e9f8a89b62ec8a8e71691a43cc950b94f51b09935a584aa94d27a14e25e80ab236c5d86922a1e639ce09727550320444c5d95f1562cc2cc939e65a444ccf1632d249c989752262024c86b8bb2e43cccc92963c578a59292dc8a8c7089b1e6785a45d8b944c9e89b24ebb8958ab51c9f11f12b2ece71692a297835c990a8b525c8f322a8d86059b24e4c4bb94319e46c9797522a52c4bd6933a55423649c5d96133d1327a56cdb01a561454978b4b0a674c093f0c7404a595517230ae486129a3324e93d40d35))))))
(br 83
(br 195
(br 121
(k 7 22 0x1a62b456427d55304ad9512ae3245ba4252c5aca32461ae9589597e17e8089592736c5dd472160b332c9495b2464ac3488d272284558b721655c6d90117e4a86d82ccdb4d44784f23e48cbb14f2ca60a164d4528a12a2274428ad2ce4844b8ab11e11e6990129636c5da060b797527ca892d252206519822944c8b914223440cd31922fd0f)
(br 129
(br 107
(k 7 19 0x15e454af4f52b0a34b453d310a35dcac8d32ce9d84098921c24d6512d1768583d90b272194ac88d12b29495037a165982b49a92634c9f0c714614ac489106913e4ac2287b304224d316621d2131c5727c3d9832ee4e4648ad11e25c519491762de23c873164fc5799624213e9a88d112564229491022542bd1536c27c4a9052425bca188f17228c36c578a356d27)
(k 9 29 0xee19a2d8634bcc196720a254c10baa16a788593121c3046b10b2e44bcad15e8786f25a4849194b0bb13a6d86d8ad17251c8589f32415a6d9232b24f4b994b256254408b918242c4f93b1ec1926d8bb28c2e49315613b28659cb798321e51c808954bc9186f17736c698cb15e0ac81226a9e9762644f48d19224c2ec4eca78ce23c49a2a1b6324af0c293d2ed6f0448ce2764988119228c968bb4ac48c08c6f0672ad4711528e8787500565d8469787b2424c469855a2a24c6582988929a22a4b44ec8aaa21186536c524c58cd4ac9f069089254a49850ea12a668a3405a916907b2765ccb694b13e17c62d0f6a46d99f42cb2891834c9942c50c27291a7a4b4a5955102484cf90b36c43c8a9471a69d8284224c92b267cdb19a5d84ec9f2de55b1e2922ac858b184ed852ecbc9654bcc7837aee48c4bc9910f24669819c3da924f89e94724642c5f1491ab5e54f11e13e62c3c887a162ac4b9262bc27c2bd2332ca50bc9922bc6992125a24c6149e96f29e534ac89312a1d490931554b2864a961924852312f0a5a5e60cdb4048785d8c4a76a386d8bb2a21ec53c5f28e65cb386b1a662c87ae617948ccb05da5e558408978594ec91a161492244b53d22a17c1b85333e32c989612e6202604a891518251c65a9e12f36c7913d4849f5d4c702ed3b12b176978af13907b3251513b24c4bdbf0975dcbc83daca25e8083792b42c19c80956638d30ae21c9f89f2cc2b269ab62b6182a68811324e4989590bc8de9a8b7a761924e52311e2ac9094917240527))
(k 8 26 0xd713e42c33c4d49f21655c8a8d727a4e4d324e2acad8db17ec598e2a29e8ab10e3346d95b2726997712a2dca79830c713b43ccb24e1b65996315e35d2b29619e11531ca69570635445989719e32c34c979b60975449493128c25caba5a16636d270db12aa58638d750d0b0864d4a4ace12b31c93a460870c290e31cba8b23249588a887204a58970c724634c6d92b296bb8568cb25636c4b92a1924ac8f93110e24c5c8ad02c9a65f836cd32467a89917c33d4f0d98a668c3392b14618cad98328653c4a8cb43c564b4929132404d198317252c2aa5999e3244b8bf49d0b26a5246b8af16e9f921)))
(br 181
(k 8 29 0x10f12b31ca38cf27a1769193f23e0c7204af898862d294fccf10f55c6b98513d4bc5d99e28c498ba9552cca38ad1922446094f13f25c2ee6397e05d166564c735c5da926045dd230ba9ae8f84fd0f32c4c49f955176604b486ba528a862d3f2d21845d9572da5dca5a5a059ca333c3a8c913e638ad1ae5cc5da4e1a61029e89d2c251c4c949302534a78a31934b49f8cd11532cc18c58d743c4fc9524e9586b52b27e73a1619633cb193d22a4fcc99572ea1a64a53b24e52cad8b34d455cb18812d24d4969592860bb2056f05657ca489f29651d2115617624224e4f9832b24c420982264242658ad59c55d490b32e45bce71462c66486092a4b439d232161969584a92b1462ac43885272564d709f2fca5842cbf34c2fd0f3cc52c638658cd286939392ae4d442cc913f56c1928592e35c908939352ec28d2f14b34c324bf1272acb185dade2bcdb)
(br 99
(k 9 31 0x43c952b24a4ab9510951771a53f3022eec298b0b3b2691a164d490827d470e62ec4287726a55c51cd998f4844987f3062bc8a99b15748c2426d88aa6227c9a857b062ac7b21e2965a4a4a165945cca59592a2136224224224cd8c29a8592b233a565856a4264ba95920a4c49c9651765b4a50db484262baa9226a246a896713a4e4cc8ab2ae1324a9752b22ec9096d63c45459d012bc5b49a8b693e51c55d0b1769ea5e8182ea5d8aa8c293625449a4626a9a93d5cc6b89325a4c4cb96f12f18958d8b1776cc6ac4157363c202176378f663cbf89891a58d83173594db06f51c224bc8db32c55ca896319651c32c631264549f09f06f48c578cb126e189192f3164e4a483d936264578932941b66b44697d2c2ba90532a5bcb292d12f4d4498a516632c9091552d0325257c9f8cf53c02153142cd31b648ca88ab25e4d4b79392ae485792fc1476149093d13e316979311212044854909f36c1ec3349f2621bc18cdb1665d8a393d4d411a6b93d21ed6a065cc6592919e9d828e818bb2ca58c808d525e0486594a2ccaf9294ac1965348794f2aa48c9c8af13a58d792522c65d91529633c9f8819b62049a9432564849da4e2ae0d31cd672de57ca592717658ca193515e4851f)
(br 188
(k 9 36 0xee05f9b632d212ca2544849499b49c27c73090a4eb39e61592c24c4aa9753cca694752c36c9092e24e6b8cd19e09514a2845c9551aa296329662142a9812a248c8a8cd42c57836d0b09f58c988851aa454b79a60bf34c4d9271b624ead9432e6166918b727258c216324b31961fc4796315a2e4698bf16e5188f93a2bc48d211ae9f836c5197523e2e449ccd98224e908d71a650c738bf27a51cad9513cd3506d8b99a6a49392de4d52f0cb05bc9495920a5cc5bb36659b334e63c9c91510a1cc668d31362ec6793e35cad94725e87893ab21fc4889b12e24c518851422b45295527e48d0b0b9a4e2eccb2964e49a96313a4842ec58cd714a5dcb292351c2eccd0d72bc3ccc915640413a5d8af292254bf89f0ca4fc478cb2026d8909a61b6a889aa7a0449b66ba2a07b1490ae6494f12e254c195e4f4a386313e2cc438a51723045594b216978455352b25245788a8892ec568b91e64e4a6855a8e0572ecc90af26c305310bb35c060a2a519431e6294598bb4d4acab62421822ca4614752c8a8b31ae2ac4d92a15a4bd010c12ae4fd0b39d03)
(k 9 32 0x9093f10a4e46689b25619c3f9472de25c9a821cbb15e2ca1d4c10a3284c2891ab64c5751325242ed8b08f1423e891a02166498518811724d852ab228e82891a1622a2ec969014ac6686091515a4ac9539d0310319a23c648d52de35c3f99b2ee5cc42c930ce4f821c859ae4845089126a1212624a4598e727e6ba9262c4989d13f48c6689736e2bccb048d032924ac5ca16938a49212ee624b4939132254ac92b252a5885abe1662545185a52127a604be955146534ac92d26a4c4949823544285997632d3b0306c58c59025d89539c40c9b2b666ca58670fe42c4b93b13e9780a135d0319a2bc4f92f09d4ec49d232ec4c94b27e17642c4852f324498cb13f2cc9592936c4849397e2dc40c2b2659152a24a464a163545d8b915e21c9f8cd20a2fc0c681a8e52cb18b743c0753050b1964ec9c9632b617649d0f2de51ca882cd2709f43d291ce2624a4d727a0e72aa584c199b16e43c4fa6a6149e8854b42c6939b626a5f873a46206959e624242ccf)))))
(br 167
(br 55
(br 129
(k 9 25 0x57824c6b93b2ccb78a345431d1b08f15ea38648fe15e44895a0212f324db22609d1b61dc598c10fe649361665286399a192568f3039d2722a5444b91b2561fcb31b643c428a11aa5545293d25e3350b0c9272244909131b63345293d2b2524af8f30baa1636c9a94d2b257c63923304cb135284db25a564529471664ac2952109d2622943d90125611ea38a3166638468d71921a49a9261494eca38c115c2cc31d774544d49687711a5948a89b25651d0f1131b6244608a534e1f43b89b1665dc9092b2be4f8256b289f51ccb0d70a531c4f8b33541746d93133228c598cd48c36c9e8a3246274668c913e8582b8cb15b36c4488724619c8d95e0a31dc599590a12743d8870b32342948917319a1ec9188910e4ec36d131664785095e09623cd517b17c318ad1821f44da5e1ae42d2708f196798188a10fa19c21cba9ae192968c11492b42cc5548713928c2f93a09d2349b09d09d2949c8711125543489b3540da2b95e136524cd39cbb)
(k 9 28 0x1663cc4e92342c28d2b2c64b4ab817e28c829632cce70bf16c3f92311256d270bd9272cc6588f19a2dcbb2764bc4b85d95742cb597316e61cc996f1e64149da922149c92d22a404659ae0cd3cd35048cb34acaf027e2eccd3ccba93e8782fc13c4e9764ac4b96643c65a3609d27e2643c91524622aaaa1616c488971264eccf0bb27a28c6791b31c4046689713a33d1317b0b30930bb28c5f85b966304ce8599aeb98cb08d0952cc595512624043488968d1b30612aad842a524d41665d8c18d74a52b16d0a34ac9f0cf49c2ed2f0c719e25a10a245852b25d85d96616e9f82ecc92fc13aa88a898e32c4d8b31322549fa5649d1308d97614614223cbb1352dcd793f1669485d935404ad92b1ae7988d8cf2522ed2304ba1e1751ea3a86331e614bb2aa33c43ca317b49c9f867b064ac4ad230bf44d0b36c30e5bc468a336c578cead65642dd3b1820fa294498b30ea2b489a464ac4a92f24e2569487f28e2465d5151ae56d21))
(k 9 32 0x27c858e725e48c89851a4e2142547f20246c448971750519125fcb19232263cc978bf2aa609b62442dccf02ca8789f1ce2148a9394a4b724651c9789723644c8090b19e4e82fc9f3541ce21e6589d28ca50cb1b65087399219e39c39ca30bf29248cf32724bc9a92b2761e65b866a362363ccdb0db44c2fc972cc5248a9530d24e49f94726a18242d2910a146448a520227c678c935c17539d2714a1fd211590a313a2244f8a528e7393925e3348087f0cb43d030126819652d658ca32a6096a395724e1249790f17e46c859ae39c3ccb710a2842b8b30fe2746491319e5c8818b91020bcb59570f619c508bf25e49c4e8cd0be1dca589f02944f13a27c198cd077284ab84f93681885966242564508cd2ae2f8bf05fa1656c6ba4e262a58859632b64accb39c2c681885a4e19a949510fe7984092123c4853b0b32522ea909512566dcaf87f11e91840cd746c2064391b0be49c4e8572963343b89f25e4b84ad030bf3cc6ba1e1e6898918f319a5b88591b26a678508b725248c798a484ea6a4b42248111a2443cd1b1654ac23cc90a3614aa85b90a878aa8d749c1dc85a5e0648ee4c44088d091284164851534ad0f27c1dc798b725e28c28cc117c2523a99a26a27513101216324948f33d42265549d216334cf09d19225cb307513e5f9b65d8739312aa4547519248c9c93d25a4bc28c9d20a5993b28e2169591326a46c4b90f059a166d82fcdb4043f87394a06da025795a15e5c88a84f4c10ea13e8094b0892e42e57314a27424cb32b28184790136c28cbf0b944cc70f30b34540a110d0136cb708da1615e31d0333409f324ac93914a54c9d93125e49c85a021b65b89112e39c7992b15a2cc40c4f96f2a643c7a9822e4d70970b728c668af26a1fc638a517226c6b8e733c99))
(br 188
(br 129
(k 8 29 0x6b1ce4e4509012e6294598570fe52c4b857b02564988ab11b1152bc24cb31821d45189f11b22410d7307923c4049d31c3255b15325e404ada1e15531c9191b4f42bcad0aa98e43c809a61262ccad8ad1a643cb908da7a8985589b2625eca586b11e2244b89121e2e4698c12b6a38f313135c3cd2706488f0fe554c727a27c449471e634c349530a5236604699152aa244798c924e558979721312cc5c9ae2aa878db15a858578e724e22a6393d28e3cc6991314a2b4cd)
(k 9 32 0xcf1e616685811e939664f44b89b1121dc0b31d4448b91568590516e26c5193e51cc10a59e64e84d88599e24ccd09f08596652d1f2aa1d46b85dd1f524428f334c26285a2a10135c738cf22a1a69aa5e0939465998111e1fcb791f17225c3b8a115a1ae699050a32dc4291513a33473a362bc3cc4bc8a8f328e2dca990124e47c9f43c4fc33d271e69185949c8da21621c9e88597e5f4328cd2862a2c29555248285287f1148a8678b34fc42c55a262740892e4194a542c9f89319e2745550f02fca52ee26ca1a926d4ca9551d4988a5a2a69824c509ae304951010c933d230c2aae1d4c393f2c643c4a955097594d28cd27252c5189b19948c8a90513a4bc93aa603d90b0fd232a62ac4fca9a6255448d4720a1268d86491f26227ca8953286274669472c64bc9c95520aa49ce0ab23657c9fa3e1a6678b32023348a869aa649d3531c4f4a895322640446c2964e871292978b7a1e19e498bf27e1a4a1889a0225ea9a6a4e414b33c63d4917e1ac80a3644c296bba7e55cac82ca9a54c4f5395945249790a2aeaa8b28bf49c3249a8b733655c9e98f17e4051b2ce192a693f29219a9386913e5d49c99e5645095518254d8524603b99a8d88d2a62848992a4142be648b709799eb1816664a366b4ab89516e52d7f27e2c69185baa64c428c9f11b4049c95524e8a8b188aa625544b9271465cc4993f56c31c4b85b12643c8d8d30e633c8095519a19a568a11462150b11b3ccdb))
(k 9 28 0xf31ae13e5f89715e19e8d8978f31012aa3250b26a4ac4acd72261ae8d8930e719e5f86b92e27e579661e64ad0f12b27219e4c49f03fa566b9471e62248a9011261664e84e95619e5786797269a1696aae5d497842af64c46baae324b489319e4b99319a5bcb1833d6752c42d230d74e49390522a0cf2e42c8a10d33050f115296534988cf2d28d84f498a169f83045fa164a869860a3652c46ccf126236989632a650c5b52b13a4149da920679664fc4ea1643c5091527227c91a3e09333caf10113a28e449390fe12a2bccf22a3024992f10b4ac4c51b11b52449c4396347ce712b1ce35c8a9561a61268992b1134049ea6a6386790f0d70d31152cccf2b24e428d5b28654caf10219e3250b0c928427a42c773341346488526a19c6b92b0c940444867a2a21c598a11464f49b05999e558554ac99e89811d1323624cb790b31c2bc44cad2fc2244991b1ae44c42ca5966334558af1353328a98221e614c08c92aa56442c6393a13a9ca4e3ccdb)))))))),
(br 116
(br 154
(k 9 26 0x8388387f2fe3246595728e4bc5a95347c2a48b97e0891822fc638c90bf32d1f1461d49889b39c31c4cd0734c12661883112324286b198e32c83a061862a6739ae2c66d830cd744c28e4dd0311f5fc818c327aa3865d1354c999412e652cb3881a6e2261ec3b92526259cbb9732ae478a3afe11247ca993713652cab93d4ec206b78772965cc9d8ab1032a455ca533e6d9ae11f40c5488924c544a3abe20647d2f15726e494668c910e24c6189b25e57835d6f2860368febb8b1b0aa383fae61ae998294d72bc97831854aa627a458c715325d1f13d2ee17c9d8a18de4d85794311f5bd3108f92223e44937544e706f26657c638930fe5e4575630d21cea089711e2829186ba262bccb081a3e55c9b9232be4bc498db34c36ca08d71522bc6586f2ce22c11673a7a47cad8458db4cc4c5250db266978d32fcbb09d8ee4b454ccb12655c36e5dd4108a614bc8571472665bc3c8750ae2459d14313d54d3b2264b4db1171ec6192f0db4c41ec334d347c504afa66329850892fc3c8999220d710e54a8625c9895124a1d422c548912f225ca888917e528458bf26c2045494645c6184cc529312a4af0ab31c2ec5783298e64832ca92543245d94323e2bccd39c0910ab2a4af0b92045a51f19236c6385746695e45aee8399e1572bc9b8b18b195712a50c4b9371d63245a95ea085058f1dc4f5a10af6e42a2989472ea5ac8999d27a4cd5304a95e54c988b60b531c64999102254b88d22ae4dca19132824c5ab1630bb5dc7505d96935c6491718f31c91889abe2a29b8eb0d733d3b169286286ba8bf26e96883af20af4c4bb97130a5e52f063976324998c117935c56d250c74bd1f05497e21c2bc4eca34dc458910bf33c2ed1f0c14942ec5aa6211ebb82a4bf2942fcc939cf7)
(br 146
(k 9 29 0x8115e1d4a994336c458c317253c50c204cb1525d8529222cccf0c911e5cc6d844a9e0b951d2b106634598cb31c29e1b633c468b50ea28c61a8ea097e0b18cf0a94dcbb2e626c59875196a0af206f32ca18cf5bc9f8548af45c4f4a594f2a6524be93f32a5ec61d712c61fcbc86d89e9522cc60a8215e8b88bade07536c6107f59cd715714135d1306d86d8b194a6783527a20c6b8b3182a086ba26685510af17669845c579ae4dc658812d657c4489356c758548bdaaea395b31aa092b0ea35c574810d71765a9731415ac2a431d4157c5e4d095f10a235490d722c26c9b9ce06ba82224ae9372be5d8e72e64aca50c093725664c49a8e39c3d95d29e2946797e1062bcb304988d1ce33c9b10222c598a545c5c44f53b2447142e8753425252d13d13b0ab184bba8e45c6b92d2e428263aa27b85dc9daba4b4618d32e62bc9e8b32a63ac6d92b2e235c5f8a92f2544caa662ea52433c5ccbb18624c698af2c64dcaf8eb2fa1d53b2f25451f0bb0999765a8c72ba47c5794f11a3345c8c115258d310be99e19e26cbf09122e6589ea3e1726185f9d622e648d30649432ec5585da3e0fe608b517e504e7075342989510abaa60cf2ed43146136669172665cc498b518220c5dc9d9ce3ac619161492fca78cb19e6d86486097634c504cf14f32c3dd332621969d96609b5f4598cb23e45ca389e97d2a4408e713d0bf2862cd4126634cae94a31a988a5972282a88c935d0b)
(br 90
(k 9 30 0x1227389b1062b4a78b911e2fc598bf24ca994b27e60cb79372ce3344789b28e53c83a2e20e698a798e0e724d230c74ec97863ab60c72ac22cc347c8981066391f4f42c8a912a4bc738af09d4ac5688b0ad2ac518b314a36c668c32ba818304a58b94f4348818f62969d87312e2ac7392f23e6b861afa0ee36c5456d0c659c6185fa8653c5252f14f2c65dcda95f34a574b993354c5048314726c2fc9794f4ac98820c9d1222a53d2b61528f89b8a89061ec9993d23e53c49a761ce4cc8f91623c23cb786b8fe53d1305f98e26e6d88b48c1ae968b995f18e25c4992326e3b88f2b659853c57ce711ea395d3422946d96f0a78c31164ecaea825fc6d87b35c31d2f2da48c9881bd3b1ce53c53c9715624c6684ed4f31cb5873afe106a98a7a469e91f40c5045f9a65d8b885c50712e53c9f9772ae2745189f9862e2699b606da9ea4a8e4c42fce71432ec2ac9b14923c51d2f0bb47c47d3b0c31668185b4a1a8215222cc288f34a0fd3b1411fc266a497e4bc5f51f0e723e2a53111f28e4ec8b8b31471666944586953d3d1532824ec184ab25e45c4a8529361cc69b1e13b6d48f8ab122544978a092a2765989db4252cc30b394a54c295171562fc8392f23e12c4a8f62824f41fd032624bc619b66ba1605f976858ab2761a442c5f8970c63785f0fe47c2a52f15e13b2949b95f0d25444596b1264b4b908b48c4f430a2e15224ce70ab2744a84ec8b92f20c9184d93d226a388b1b50f42c89d0ab05f1f45c88f0ba5444ec979362cc214a92ec214bcb4a26e28e5597d35c2748981f49b13a498ea63825cb3304f7)
(br 97
(k 7 23 0x17e2ac42cd318e2bc5983919e3344a86791f07217498b6a25ad281d4952eaca86684a1341fc3aaea55cd284299a35c4599e21c7384ab2a3ac63897256324214bf166308758971469e8859820eb12e34d071ce2bc608c725647c9310b2e41147388f2d61ae8f95f08533ca99230615043252f1b631c324ae92f2824f5950e73342b43515e304bb)
(br 82
(br 186
(k 9 28 0x45ccf06f17c1d5332261d5330711bc4a853c492256d0bb3dc568a78550e2a382ec9d52422459192a08a191242d6d0e244ca79490626544e8b91923e95b23e59c3257d30a6a4b89a1060d411924497730a6b4c497115f1a92ae5dd372e261cbe9531434eda113356c8983137253ca4aba0ea6ad7910b40c2083d09239c2c949504d8999312684be9a92ce56c8f899a7e5c444b1a03129213a8ba82684ad91f27e69444ad2048a2e55cb1b2a56cc49a127633654c9d9635cc312a7a6e5a41ae216598de51c6d9530cb40c1b6648549ae2b5170d31ae39c7502bd3b1bc8b8ad19236c892c6a081ae155172e2d09532fe16445cb89796e4189470549c5166248710d71a62c8c90622062aa820249ae5c5172823245db2a6245c8c4a9eae88b8c99571ce5a4ad9332ba1246f06e59c5c8815253d02997640c578ad1ae3124f4d096b4ec524e72ba2353105da6e5cc5cc0c5233262469d89753cae8e73425f41bd41112a882bc25c3b99e5c498aae59cad91311e24c6595f2d62668f89d84499e57c6596b2263ac23cdb2c6a793f20e26623e6595f2625ac8387939c2ec65a4627a1525a4b396329e5ccc195b0fe26c6d88f0ea1ecd721640c4ba2e2e233cb90578ab22e6b8a31d625cad0af0b33dc25cd720639cd49133248b)
(k 9 31 0x5e42e645da1574b186791f2de56c578bf276b59c528e53d3d10a57c3e8afa864ac9793f01153b20e56c8b0b688a8b88b94f5742753f2864bc959472be0e4c68c2af21f43aa921ee27ac4a6e22ed095d0f257ca988525e0e48993730a4fda53526d4b192b0ea0c44e9475a49180cf5751720e47c4ed433124ac9f8a4a9e7144ec22d8925658ce69795a42ed3724651d3d13d6d5b90a1aba5e57d036da11f44590723e5a41897927e6b49e8e7246a8806ba76a794b1b641c2351708d6c53d09e88a48cb1aee5f5852ae11a9f95f18951c4f4e72ba1f49595325e6d43aae205f9772bed0ae647cad92f20e4fca9854c9da7ac391329e4dc959234cc5753128253c838950fa1640c8bf19a1542481138255d413420e2bc8912d615f0db544a78832e26346687522e22c22c5f4af0d732c6685d9331eeb19570ea1ce81a8619689a822e4648912142fa4ccd59571ce40c4a88b0a25454122618820d6d26645c838c948c8f8a8a8e4ac2820c62260c69b8eb6a46681041c9076a5b52564490a2da33c8b08b5f4a787ba2e28254cd089122e624b88db16625438822204188b9574dc98115d61408d172b98911021c4d794b604d48738818b39964ac5d90715e39d812c606bae633ca58cd45d4f5c439c235176e417e91b1247c48ca7a8e1ce9b83882242ed772de2cc648920924e8818ea16645c716040a960464916b198b057b020de5d8c953c1c41c5172ba40c28862116c4a820e6574a58bb28255c8f8a09ceb686988b9ae47c35d0b2822ce578bf09d2ec66af20ea2463c885922a8a7a1512ec758f713642c599171a94ac679334bc246998d737253c47ca897115255cc3a7a5f45792b4c595))
(br 194
(k 7 21 0x8b3dc73947574b685d4ec2fa308892f259c8395b45c9592f2462d69682ea9e0b42244e88b21648cbe8968a1a46a897965445c91895aa210a8588d08592f214dc89da2eae8544a490a4fc4195b20e4ac919a11495acaeb125e445022da131a4bcda82d5744e89d91333c8f93f2465e4550459172149182d08a32850d235c4ba93d)
(br 92
(k 0 0 0x0)
(br 34
(k 3 3 0xab1aeb68a9)
(br 42
(k 6 20 0x28cbf117684ad27665435ccf12e126568ea1266496647c73828c7540c4f46798e19465aea5743e8ab0ba2bc608cd)
(br 210
(k 5 26 0x54c4b937206d09571a62ecdc91f2166b4ad27e254753121f4ca94f2ba524bc8a92e2ba85d)
(br 62
(k 6 26 0x11e648db1d634c6590722e04799236c49a9e1bc4b8811ce1fcbb2d622c519172baba95b27e47c978ab31c24ccd17e3044685d)
(br 218
(k 8 25 0x17647c739032d28b95b22650c8f8e74b57512231c13b4cc4cd3d226255752cc2758913b28c668c11d4be8a904384996632433cbb1ae51c9faea2248b9a931c8386497e3a8c115213767403a93a9b90715ece94317e19e568a95d41d50b3522c6b6afa4acada821525448519509b17d5cc5d8bf0892b416a820de6090719a59cad91f5e425a5c4bcaea2ac328b330e5a49e83484495e2ac3283a95a36c274c925656d4103921445cc119a1b86781ae3aaae57c9f9ad2ce27a8b95b2f20ea899072062a57523e4ac8b0d74c42a22246097915a4aaba1415f45d)
(br 46
(k 3 6 0x15632c8f8cf262be891)
(br 226
(k 9 30 0x3086784e87558c8193f15e56a825dc2c64ead648c15aa0a8e44c2b55f1414b4b89a135229251c738914f42ccbbab60c258cbb23e0bb069504b88db10204918e1ec348de36cd70f211e6491727440c8d1171924888919622e5f8166648772f21943488922641c758db28ea08bf17656c7b91f2b457a9e20e0a4185492a57510b21458c10b2ecb19a11962ac578ad04a1a47393a4fcd6842cbb17e20c2fd3d1ee104184490a227a2c88907535ceaa822a5751823356d26206550450ca795b33a5c44b53d0bb4c48f9791ce1b65f8c11d41854910a335330cf0d710e36c9194727e47c838e70bb28239ccf1961b65f9170f21ce488c71562bc14333c4ccbb11732453d0327e47c83833cbb31c752741d4504bb65440cc091a17d5049701c93a54aea304668a631a5d55d18112a2b65d8ab20622e6d90727e12a7382ec918db27e57c658e717e224518ab15e4c48395d152ba8cd11a67856a3e13b29245c9f90723e39c2cc9199e192759791d4604a326252c558a910a3046695d42c8b)
(k 9 34 0xaf1564c58f2d648c2ac910ca813335d3b2ec4cc4ed4f1925249b94733c9d11225427651c8f8974cca795a5e44cc36d4f206919070830de276599b7206224a398e1921269197e13a738ea10b16615f2de4ec8592d0c62cc7b93a3249988b1ce1fc699761443885683b8b307a1fcbb33c4b4bf023c6b97315a5d9332be5bc9f87f1263ac6993a20c5f8d21164488192a3a8af156a0845952ba807733c6994720e1926d8890972fc325030bf3dc58cb892239c2cceb12a3a8a918e32d7519a304274af45cae8b689d2144dc54433d132be2fc4888939a684c38b9ad66357519d7045048527e6a4959672b60d21922825d8ab15e32c5f8527345498d5246742b45db3a42cb7a82734e08bf31a22caf87927e204b395b1221472e659cad88ba765ac8393a2ac5f98d524449a1152ba8851476a4958c2147504648a19712c645c898ad2d64a92b2ce13a22e568a9176635497544dd6d0a09ae20c858915e45d495aba2ea988baa3ebe81b6498832ae34c7583f09331c2fc690da1dc739035d4ea8791225748f8ab1962bc5e4a917d304428cd0912748d)))))))))))))))
(br 100
(br 146
(k 9 23 0x5752b26e28ca49512eca19ce4494716e5244085b9ce30c568bf0b734460a3e16650c5fa2e2a41492fc50d3d2e65d8832561fc9f9b614145cb88ad1465449fa9e1528982fcdb29e4ec9e8a917745c8f89b16644c9f8af2b66387391f32c05caa29a94f2de2a458ca7a768f9752ba2dc8295322e504eb1ae13547c73a0e2765248b8b912e0ca204a194b2a42a48b17631c49854a5a3442445196613b23c898b31962fc468164b32bc23cc71472764d46593d0ae1ec839464cc1ec438ae94a23c558bf35c124166c48ca5c49a89b902549b626a8f832c519365d9024dc9f84f0b224c318cd2be4cc8388f17e2945791f0bb1461fc9b98e7399e2922a657cb986d8a3504a3823d4141c51d3353c55d770cf2fc3acc723e22e47c5f8cf4b4282b99852ea5c4b394308920ea48a0a9e574998a79472929e8568a52ba8bac617e2ee4d9ce1ce19e4d81bc9712639caf86314a2b4519963cc75859986136294c715627a27ac28ad47c68a7617e18e3f822cc11d4679ae13b2e6294c3b12234689d9352714195ad2ee724dc92d11f35ab88505756d4ae9952a50b)
(br 130
(k 8 22 0x528a91b622ca98b728647ca7a9ea79a236c5589312f524a188b3020bb25e8fa7623e2acaeaee1a251ca89352765745f8a8a86a98a498d29a349ee23e658558db35c5dc36d4f0d13dca98d7116678679472ee8b829a35d034acc302ad1f14662ca18cf26e4ec349ee4bd330d70d14ed0b09996725e9589b11e4ec9a95115350c5f90b2d632c619173ac5342c647d3354cc59433121b66188bb6a0a94cd7715351ca588fb0a246266a6a9e1ae9f8a4a6e22e42ca99b513a5d4b891f1865a59d13319e3dc535814d507)
(br 154
(k 9 26 0x3dc7242ce688569ee5d45fd5d544c396b0b1830aba1bd9d2be2e4ba8d151c5d5d910345cdc85dad29b8545372ba22eb49072e25056f089ac62ee5a48bb0a0d63dd072a6ad8c32660f71ce839572061ce759812762ed910a0aa2654b89692be644b583d8e74cc8b95325eb981ceceaa25c4c282e4ad17e618544c359c544ada662a214c598a565451d871333026154d1510e7194998bf14a3e8a89335fc3dc638a8ace30ca397f1962dc604a88b741c6785f8f73ccd11691915343cc31cab15e41c678cb344668c0a6640c890c88ad9b16149d0970f70973acd11333045683d972322b48d798e33481aa213ac38a69855c452b6a1ee9ba3e30a2d21ec302839864e84ea661a4274e716954ce6899b6a186ce8274899072eac888fafa164528ea45c32244aba1073dc9b854a8e5fcb1a82a186b98f157504838ab9430aba6e1a222c798eb246578a18d732d4106f41c33cbf9074cc11665a9620ea696760432ca3a260f74dd3b27e17b2de33d5d1825fc6b8ae95716e35cb997b1826b4598a9082b497115a5d4ada2e15713b166b4a8659a667b8452ce4fc5b93b29645cd735656c2826da6e1aec78b91361432462dc518cd2bd072261ee4ec9193f13a4dceb11713b36c5991326616e49ae6bb8b582bcf75dc6b8cb28e33c838f326e8f89d8d154c28c4e84d89d22c1b4bf0a645c2246b95e1e422c449826e427451972116104658b92941c52ec7590632c4789b22e55cb48d4a822822742049b0a4a939c1572046893f13f1a232c8f15e1a49d0d1244598478bb6a45f859169151644a994d19a8f81d5913822443c86d0d260861d1f2e4c34f42a609abb97125e39cb1aa2654ba96926e20e15122431d072eace93350423e41d5130c528b595161599)
(br 82
(br 153
(k 7 27 0xe729a47ca38d760439d7d20e5d5a518136c9b96329e14d4f5a936a57497845cb31aea089695d5c40b2ae94f29a24444b2a6c41844ed49302dc8d08a0a9241cca93a0ba8b36a53d25626cbe94320e47c3e8cd112a88765950b3aba544a6865225c913766433c598d736a6a43d92f17e39cb9)
(k 9 34 0x21659ca68db0cf635751665a4959872b622c8f851d2b16642d6b03ab022de4481113a47cd09c10825ac5c8a085935cd793f29a4dc578e719e1564595b524b88b91415a4b78bb2d659ca19a15d42ea5242ad6922da50d09161aeca9716e423e39ca18af22c918590f22e42e4c72e22281fc8f2d653ce294b1a55a41944509b68453dad24672435dd936a116dc9952e2548758db1e611f184f72cc42c24d3b2921492de5cca797f5d4b898d35a724e28c0b6a2926d48919aa089da3e0c22283354139d870ab9692763cc9195336a5dca196b2ce6e5753426b4ad8b90d77242bc5f84119e5d4cab4a5c5174f416b524189713426546694b4f4978853aa5355117505c4738c26d4678cb15e48c8b04145cd69a126e11639c5c5176553d1754bc165416a407ba9eba9a12e256cb489db52704b38b38b8b2a352a096945c56891016a82448ca9721153d0a0a7aa18c4949216724c18b933256cb89a169442d512565348f88585c97122e312ba83da9e9e92f26e1168989ea82b58c68fa96820ec093b5d454d172565457d0604d08b9654a48919125c4b48a4981504112cab6a03db1e5fcca97722c9194f6953d08b90b1124eca48a490b2ae32d7512b39ca0a7ad48ca8cf10b2a4be9b517222ed28f725640d070bb1f55d02a4459ce35c5253b2d26e4beaba56cc689d0d74f4839130f747c2ee9e836d2f12f3dd8910e2e21ec9308fae644d4d20ea785a4ae916ca8a78a19ee41d2308b2262ba7399e13d47c898d70fa544449e629212322cca8a792639d3d0fa41c9797d42c11ab89c92ae5d44889eb42112968d0a1641c2cd492fa6644dd691432fa5bc4187d19659c6b90320e7392f45d85))
(k 9 26 0x23e23e39c892269d9710894ac39cf327e0af47d8d079ad64ed2d0799493447393a14951c9d98625a29a4e88956c0c29ba460db15b3dcd12461eeae90725618673aa21b6654d69711864fca192b22641d4f05592d6acb4896aa25fc5c89b14623e1753712b57447cae91a9784589b92f344ca95d2b617e7b90713748c7399e25a57436c8399e39c6188d31a5c4a1a2e1522aca189b14661cb88b911a4fc919172ba53c2ad3b42c26615a9b8bb0b62cca195d5244499d13768448c449491374ec97aa215eca97115120eb482ecc719d344598cca2642c2255150450415e4e897186a49ce29e5252d0c0a2e4ec1fd512a61464ec344af3661ac5b82989115e4b4b308f17e2ccc305d922408d9912c485f9531732ae6358919e52485ab62d256d430a79171848593319e224599ae28e4ecc88c489148c286d98b31a21bc6b93b2ae5247395e42cb9aba36e54cae94f1ae274d798f0da22c839536046b8d138a53d490692b41b45d9122aeb4951173024b26b4b1a3022cdd10af13a2ecae8b315ada81865995e31c2cc9311e44c838459ce344ecb2250d410910af13a41ca1a4663c25a308b223450ce72d2505710b395745ca195d2a25c4c790b12654c6e5733025040b324cb394316eb994728261cd11ce16639c810b2189204896553d02749312e678c71132ec458d494630c4dcb340d75)))))
(br 92
(br 130
(k 9 27 0x13725e17614f6a52b4cc6b854d435a49d9030bb13b6a44dd7916726e4ad3312b5a44ea8e1374cc2a48b94f3dc758c30a3344da8b31176348189d5bc2ec99ab61572ec6b99e42c41c5d8b5a16286619330c339ca3a3e2a62e654c612962ce9594329e58c9d9a915e34244873986235250679a2634c29872e251c618d7302cc8ad13b2da42c51c26e6b99e548cf166354618d325e998eb16725635c6a88d3dc3dc73a762da33d4d044a76928a39852763ac4d16342da110b53c6143dc8919ec881f52f2b651ca788f16e2ccb399d30a33c9d93f5a42a639c8908922c5990318635ca792547c0ad4ed2526e17e41d0b1474ac618ae8fac081e93b2badc975066cbb17e47d371d639c859172a620c618c9a66106152569bf41c2c69ba8615ad68619072dc3dc8b10735c54c7595f30292af223e1ae40d4f20e4cc23e959860fa18497b3a143184ad2f2256c2863a6e26e8b93aa483e8a515e47c47c679632964fc8b22e30c838eb1a639c8189d15a58833c6194b2b4738449ae4ec588b312518e5d892a2e17339d3711f56c19e30c8b89b30a73ac618656d031473ad35)
(br 154
(k 9 30 0x61a3e2049886f0e62945786b14626c4495d0c319c2a4a3a66738d12b622c5988f8e70e71aa4bc5b88f9864cd470afa8eb7841aba1cceb0e75fc106758bf05592e34c7396f41cb112510720d171431a62f26192f33c33c638a39d654c3d97325a89833c6187d18e5dc7a99d2b65445a93751c978b31ce2c68fa0611e2062d5072e6152a19372ce4947a93127e4bc5785dd0345c9d88b0f52dc30ceb0af27a608758cf0e26888b8af4cc23e4597e19e17f33d031d61625fa2619e45c6884597eb195a0b311e6786f2ce5448989693b2ce51cb1a2e4bc738b70692ae20e21c3996f11e40d690cf25c9687708f204738bf0bf1f4c307396a5445797925a54c5984594a558559374941b55d0b31569988f92f0f6274ae912103274479332ba2fc578ab25e6983d9466b89b9732ce26c5997f27e3d46a89b9ce56c899992be4949892f17e0a92fc274b70b335c618931aa2ce2d4928c339c81a3e798618b487708347c47c2b26619544d2d35c9184babe276b988b98e24c7a95704b83b8f557d1f11e2244d8a30d327a5449d9ae5bc3d4caa5a1aeae86b9062868b8ab2e648c45c9e89e8f62d4588ab4dd030d722e578818b9a3e978a997e22e0fa2d45e4a90da4f48b92f1a6664bf09740c9d88b16612e8988118679850c9d27a35c9b84cd4314345c9692f11f57c47c9896f266a689e9ea23e928a1a6e3d94b2a624aa38498bf11235d5109d26c1ae4086d28654c998491122c48b94d66450c5456f0932fc2d4449ae0d74f4a91714cd5739cbb)
(br 184
(br 180
(k 9 33 0xf718e2346b991574738cf20e47c9f95111753c4795108f33c5594b2ecb192b0529aa6b8529e6166b593f23e41c1ea6a9c52c43549d88bace2b4958529ae47c7996b51c1eaa79472d6c382c45b8931666a8469760d7354f308241c958ad0daae8b39ce9e8679a54c44fd9513b262af88baa613b10353c8b34a65473aea2623e82067aa7a39c5f9070f347c5b8791022b439d2b34a674c28d70fa57ca999509d4b42565daba4c4679861312952f0cf25e1eaa193113a41c8f90a26245c5196b1666845886baa223cce9b50fa31cca8bf0419754f52d1ce41cd295713a47d0b06aaea47cd287d10a5754d0d0840c49a9e8584e8d307b33c4996f61c5f8af13b3dc58ca3ad62c673a7a57cd28739033d43d4af97534a20c5d8ce2b430cb59e62ea9f8a6a0e2be958a8b2a23e4b52f041c6b9ad32223c7aa9e2b4798c330639c6b54b37a5dd3d2ae58ce29a533a6551706aa7a56ca787d38a134a6995256ae8ba9b54c4b5)
(k 9 33 0x14713b2c425aa391f0d74fc53d3b2b6a88ae9e648d1711e22e67975266276a78bf1662c4b58b710324c918eb0599334b4499ee41c9f86a95e21632a4b4b547c5aca38c310645c919ce1861ce3dd170f74eca89ea1ee35c52ce729e47c35c61ce74ec51d2314734c29e818e72662c4759071ea3d94a1ae1025295a1ae3dc5f9e60ada8e96896a2e92a7a0de53cba9252e64b4b3a261ee2ecaf92d23e53cd2a562ba3d44b499a3e97828e5cd25256ae8f331659c51d2d27e2ba91985163052a5a30d470bb45ca894f0d75cc714a7b221ec45cad067a86266328639061763d8b318634c2c4ad48c958b98e71ee79a7a2e64ccce97529e4b46992b2065bcb39531513ccc89a52ae8f851c494b1266355432ce6a4b791f3164fc9199109a6949698557c48c9693319e6152f12518f1732d4ba92d1732c6b59b51e624c5688ba4a1ced693f4f4839472be48cd29c542c17635e4cc2a26b8f62c47a94a9e873b2229e2299d0419ea46853ca5186e289da260c2af95710a4eb7225e51cb798122658cad9c536a3d4a793f2be61c918f322e694c89756642a28993d2863528f8999ce5d4ae86b8a593f28e5acbaa3e55c838af26620e9195b2ba53c9792b2865a8c2a5aa68174c68a994a5bc40db515347c3cc858e72c5b90a54b42952327a5b4a692f096a161624b53b25e534549aa162ca86aaea52c4ea622a22be858b9883856a3e35d0b1ea61d3d09350c3cc40ce72ae53cd293351c3ccb98a1abeae8a3867a065cc28e5a9ce14aae93f1032b42eca7b4a1ee4fcf51e6918418f31623dc52ca197641cad86aa1651c4295f2c62ba99a2e23e1ae47d4f4bd79))
(br 208
(br 86
(k 8 22 0x51c216bc822d0b1494ec8d1ae2052525e2f28b8351512d44dc83ada2dc4f5230308b16b4f507aaba4f5691250af94742d4926e5d8eb1ee47cb689d1629d86e53b1854f4998d2af251cb5125276a8821469a164687b96e276b48699ea15d4dc9987ba7a235231371ea2fc6b90b16247cb495111a9788a16254c9792327a5e5311692564f5b5049525854948d30245cc897916248c3684d13a26eb6871152674da96916a0a81a4d106ba764bc8f97911a5a5ad332ba89d86ba2e3dc1148599e2342ecb11171ea978f30d728c5b85d97e3aca5)
(br 30
(k 9 22 0x1ee24c39d1f17e4bc6188f9622ce1ac698c31ce1ea58936186898a4a9a28e3d49d873a3e40c3044b88724a3445aa1634c6189e9330fa32698861a7634c599261ce31c758d31ac42c99a2e1ee294739621ea39c58cf74bc8311f098ada524f728e688f72ce24c919475343dd3d1374ec7a81c49b95f19e5a8f540c5dca199d32a634a595f1624bc33cd545c9989b8a3a763d419e4da462cc5f94d14345c3dcbba7aae87b94b2ea28c4d85fae65749ba4a0ab40cc314323e27a17547cd52d47a8a190623e608448fa11228c4997e26e5cca188317e26c51a4a30c28c5285fa164ec6799d0f74bc50d1712e20c29454a3e30cc704d96a819ce1aa3d45f9a618e49469a265d841d510d51661565ccbb22634c8182a28f87f2d50b24a0fe838bf03b956494cf05aa7a41c5f8b330c9709dae619e9e87f17e458988a3a7a4949b90e13310a7388712e42c8905f9ce4eca3081a7a4ecb790724a5cc398c11a631c6192f1668b89796e6b8494618f52625b4439ce24c4bcf723e22d2b13d1521dc518932563ac4d95d24a0c213d35cb512639c126559aa494f70d72245b83dc6934439cb10d734c6186a86a9ce22c688b32ec5b47a93d45c574358998bb1848f90b0a51671843dcb75b42d54d0d16342685da7a1b4294890e7494524428b5544354b12fcf3)
(br 198
(k 8 25 0x73a7a08d4ec529065b4a9845a9a23e428a59aa27a40c73a1666439ca3a6628e9793115d26695863a8647cad8bf15e2c46888b2ee5d4699072a644d5f22e42ca58b3262665250739ea6c4b591f32a35431ca990b494a68b30d514957d1716956c51c9db4a216c8863a5622e998ae9694bc9886a895a4a3444188b0d345d4b0cf44cbb08589d8c723ea19762dcad92f0bb2cc214eb2264ac8191720e34d730812ba4bca585d9861534f45b92f27651c578d52968b828ce7494d703554947c47d2f22e0f557c8ba661ea8984ed252ea9886b8d122e56ca6a7a1ce45d4b0f50ba534428af1670d62ccd52765d4ca92f5a4f3)
(k 9 25 0x2762d207b35d5d0d76545894a176bc95b13b5ac2d69e9e61ee50cb491320e2745894b32a56c8fabe1e65b84f53b23eb18abaea2c635ca189ea762d49289dabe859991754c4524ca8f523e52cb4a5e2761aea4a9a25e9585b83291f2926a93722e292c292512539c97933256674c085198b15e30c52abe2145a89e85a9134ec3553722e10a97845a562ee39c9da66ae94d14d6654715d16a39c354f33025349d9c93322ba428b59ea9185f8cf2fe3dc8f814a47a0e2aebf96f2be47c58d510c352c4f54915f4948310b1ce9d858d072ee2c49286991e33c9d9362cc29a9dae61a631c8f8f724aad84195f14a898898eb1ee31c5f86523e9b88f9332929788b8e751c68a6e12e818a8ae61233dc58ab620c6785891e27a69873a9a30c5990b17528e8f8b99831663dc618d329257cada4a1ce45c7a93d0d65fc6194d2b62bc4d8b319e47d3322616239c8b9670e731c2ad1308f40c608899a622e598c32169d89b8d515d1a25347b88113642c6190a979761ce534929510f66448996d0e742cb98a59510a3a7a2dc8fa6e3dc859912e6bb845c2e92514a42d3d10a3dc8f885ae624a33c7713d2253b073a6e59cad95723e4cc6a873a8ea4845c6d48b90b2d46b54d31e9e8892a2524caad210a979ae0e71ee978d11ea22c9e93324a47d2b03dd5d16e918d72d25ac35d3b11630c4dd3315e0d14bd1f1732462c46a95b16d57c979855345454b22e494574bc97f10a2d4578bf1a64ec2e8652b630cab8ada4a24a9594d51c5450b1b51ae30c9991730a65447cf50d74dc294bf13b494354958bf13ac8847a969e89b8d71ee35495a260a52ecce8b711e35c7b89e9aa534618afa1647d493cda9))))
(br 86
(k 0 0 0x0)
(br 146
(k 7 23 0x4dd512865e43d8c716254ce726661c418a7a165cc1cea89a930a968bb9130f654c7babe23e24c8394f22e614bc8f515e55cc39732be4dd6315127e57cc38af2f25cca99e621631c8b8f534c55cb18a596330ea388129e6c4d4bb211728e50c6b9832be44d797241776152d31e3d4a79632f2cc85da561e639d31)
(br 166
(k 8 21 0x9d8458c34ac6790727ec290b1623029e94323e13d61495a9e18b694a195f5a46046b9994cc688a88b4a7a6153d644caa3e4fc9794762caf94312f14b3cd2b12b23ecc8af16b31e9988593324683871452d2b5a4c28e72d648c48d07322b6873aba216a796b5a49594b36e41c7398732a48c9998515e6c5a52d45b42a2ca9a5295310d727e41c9e8af18139caf879a261a49782d58f27e2dc2167b8e71e635cc388d097154579c54f4c69075a496897b2266498aea13b35c98867a1635d3d2625a94327e4cc4c52d2ba61caf8eb051d33294ae98d39c1ce998a396a338c2a5616e39caf8c331a798a78c32ba184c28d14bc6147990aa488f89d9ee3221852f0f7614a190b1ce41c918a90cf13b1ce524b530228e34d4f14b30c499430bb2cc2d4a788d47c9985d5693453d0af2c40d12c5994c4d5)
(k 9 29 0xb1aa21ea28e1864fcc69ea4cc6b9772d654cc8aa25e4549ce106b68a792d26650c214e71ee35c2a93f4c422826c5f97635c9f9472e6614c68b111216a959a916e1ee51c7d0de3044eaa230c9887b16e2fc5885a99e34ca590b1d64ad4f0b53442d53312b0f720cf54bc33640d5130a4b4a59b91336a49f94f28e41cc0a461512fc738d713126e2fd1f0d13dcc290b226798bc8d13226642a88b1913ccb19231124681eaba8a38f32de58c4993f2968f8eb2a650c838409cea890b22617916253cbf9995d466d0b4c4c092b30a6a8c784acd52043e88d19e634528899372868183162cc83b52a89ea286a99732ae06d544529626041ee979475a46a4679132864cc589530aa1ea5a44594a5d4895745742baa38f51e6b490b2f23dd1705d9312f2544b694b54c5e5c91796a4eb9c51532a25ccc293f2da574d494b15716e34cf320e61c3cd375ac4dcbb98320e50c5b96d19c52c4dc3d89bb065d8550721ce7987994329ebb8b6aa61e669a460a52a252c7988154cd725629630691891aea47cab8ab9e65747392b51c54ca394b2c653c818bc98e3dc5ccd31a914aae852c999915e4a798d2c62c4c193723e6c4838738f336247c835b4a892b3d53d))))))))
(br 84
(br 188
(br 121
(k 8 24 0xa496eba93119a22cc285f5375744494b2a61ee9a89a9661ee8993f1490ca3544293313717e225a12e265458d7d1414d4ad93f51c1ce5da2e0f719498a4a28e604a48892ee48c58c58a2e36cab8d511639c978b719a57903017e99a2e4c4bb3d4524ad86896e4d4418cd0f744c9892524c4c4ab94b27e2dc978e71ea4e8989251ea45c458d52262d45b9ae0f7126988e71ae8584d468881aeaa981d19a614928a9a7e312a48a4ada55c6850b1471674d43e8d74bd1f)
(br 107
(k 9 32 0x9a82ea7a2745d9872b647c478505174dc55c5f08f2b49891308b64c44cbf0d512a25cbe96a2fa5985a88536c32cc98a4afa23c898bf0d52ec5a8db262348a0a162862bc5993326247c25d3726a5252513d14b2925dcc39692e658c52d712668b8331b6494ad82f82248b16645d752ee5b4d694932a2445f8a32ec33c7393a195355a90af16a6a4598bf1966da7a0be9b8c9a260de31e55c3099e9295b504c284dcb1a82494309b91ea1255047a96354d7d13d26e266166bea2e41c449131b6ae931117073ac654ccf1634dcb991326241c9f89d1254cc11223ccf5741225dace56d3507f19e1bcf70e71ea9789785d9ce8f8999732820c0a4a20e4585f504128111aa59cd68c3b4256d7514f5a4da98510a342ae9951255f44951f15d4c497a165280ba9285dd7f0696542957326e1bd3d27e56c24ab1afa19e5d42fcf718e8385d5075b40be6792517e89a823d49882a67b85d14639d472b64dc8990727e17e3542bc7733cb98c716624a658998e727535073a9219e9e8c70e72ecb98f52d417c4d553296524428f747c33c4c45f1ea59d2f05a941194a595b292674c297113d494429952ba282da8d51495f43dd3125e859561370d51665a4898ab16a174bba7a214ad9355047a93f0bf41cb389e86a8c126a17c4293a8b82f9b613a6d49b95710a7b8aba5e19e5bce7048a7a50497a160f72ae39d410a55b44593f2ce5749a8f52622ae85afa17755c899312ba4dcc091726a1492ecf527a928489831aa2749795747c870db22e282998a4b1263c9f820eb78e64fca398717ea9854cdb5dca78a78658d512a9b865a0e54c632621767a892aae2962ecbb95320e4fca7883a6655d731374bc1fc9f8af1ea41c9897325e1e45f89511e7389a9251964bc9993115e1dc7390609d45cb312516a8f89e8bf24a53c839731ea518ad96926e52c41c23c67a7aa095d44cb7)
(br 93
(k 9 24 0xc98a3afa22e28647c7a9132ee4d54713142c4d55f40c2bea3a4a21614a9299656c9e93547c9982fa262b52551d132164cc9193136c23c6b11f05f40cb3091a063b898afa24a8b95b1494dc1dc9b03ba8e45c999252c64c4a593732ccf11f26e97850d0b16d4bc9295d26a44d671252ae2ac439471622243b8f52e659c33d3d2b632c4189b0829a28f95e2162863394f28248c4951713620c45ccb2e656c55d310db3d448d6708e19e4391322c414428579494949a92f0db4c451c8b0ee3d4a788f36cb695718e304979410ee414428a50a19b6928bea6e32d172b629eb3863a3e44cbf1231ea20c318a32661ac929132dc1641646789994750c468872fc50c9b0aea661a833d3332c45c831161714cd311172a652c48d6326255ca38b52820bf1946a94116a2944e9161965b84599e9e89b84d8bf15619c4e8772be20cc594317717d471164bcb68872623e84cd6722e55ca388b2822c651c8b94130aa1a1625e2d49a827ab5916a388747ce714718b2fa2a6b889eaba26a929ea28651c489ce27aa08b30bba862ccb38f5262ab8a393d6a44f54925e2ea3d54f0918bf60457ca9aae4c4116a192517e14a8b94f3d497818cdb17d2fc97a9229e24a478af1161dc4d92624628cab13127a17c978af39d7f1232ba246af92f18210aad95729e5f498a6e15350457d5d26233c9b88544c24aa0ae613554c97a3e26e14718c9195f2a631c332ae4bc8991f11f2dc6d5431411412dd4f0f529e4dcdb1411dc39c4195727a5248f971156292858af16e53d671350af19e36cb985fabe524c189bad64d45ba826245cd7d14942c4f4f523e9282fd412be54c5b96d2d239c9194f25e4d51758c2bc738cf1432fe4d45588526267cc597e2463041e9662c6b9868a6e15eaf8b70bf49423d1329e29e2bd4115347c47d2f66cf7)
(br 163
(k 9 27 0x26c8384949987f24ccb16a21c4f4cd0651965f84f50b16e8f83488d0d62bc3021d9961b6328a99ee26c24cabaee47c4d49e8428cb5050325e67822c6d8739d65f85d1361b65190312635424cd10759ce17e2c50727a3548f84711f25c2fcad0d545c0ee5895e6588596a27a55ca49771ea2d48986313621c498d51b67b88194926e0ca9295d0d50b18d66586aa6a2d427a6a95b40c15660481a8228d4923e838cd0652ee2bc5694f27a3445a88536c4dc4dd5d11f50ce710713540d130ada6e52492afa6792231c4ccbe850c279623dca48bb99e624a790b57442c5897d15e2447a977312929951af5c48182f96723e9796927e44c107245431074dcb396918e16e59cf714333c2bd8323e40d350c0a9258cbbaae0b39228197715644c5b8bf2ba2ba6d8d10bf3dc5a94923e2968588baae15d0b4329ce4953d14b0b19160bf41d2511a5a4d48b4a6ec08abaee0bea7865850c45b0229e2faea6a4688b126a9e855caf98b4945a9771a253d951811c5116ba8a5a6a4e83b86b35432cb715f494cb26a58c518b71365acb48b536e344a58d513a4f46393729e196818639ee898ce99a04ab2ab189b96a494358d52d65257d5046719529661c5a95b31210b4f54f2e2414b48859965889518e2927b88516a14a1952514f3acad8ab832a4ace8928929628288bb163354113d246c285c4c0a7a5a482aba5f420ea49412d661caf97d2e2654c5a6629e8f92f0b393d29657c5fb0240c668c123e31c928db2b64bd3505f93d1aa3dc2fccd13ac08c718247ce71ee5f87715e3ac498b516e1d6688d513a3345885b996282494c70f745c45d031174d427a85a3e19316ea09ce1ce62caf8c722e48cb39255f43067b94b2fa42d5d10729253c9a9412469992f58c3dc31c8b9b6156c48d5292196998a99364bc50ce713d40c8f9ea16e1ee559031b617e5893314652c7591f44c83)
(k 9 28 0x658b3a462aca593110e50cb59352be11f4ccb486f1ea2169e8b5a6a26aa18a48aba7aa086593a7385ba9e282ad91316623e8188fa5e26a63885a2e1233d45785aa7a67cd79412e64bc4951f2b623e3d54f2ae282a49ee03492611e5b9351662acf722640c658a519a22c858bf36c48c3dc6526e524b99771ce50caf92513d2869a98936a4bc33d7522c598a322e2bc978ab1ce3ac22cbf33a08b32a67451a0e61caf92f22e25457ada56c9a8ada2617e9b8328a497e2bd250e74cc41cad96d32611c5593717e4d47390b32c5b4cd50455ca18cf2d645c6590311659caf94b2a649485afa17d50c9e94931253c97aba2825b4be95d30a4d411e75a2e26a6d84d4bf3dc3e865a162d42c6838d555c53c33cb6a0e81853ccf1ee8989a9ea2827392f5c458cbf95729653cb693d2a62c685a3e48845d250504612d4a996d2d245c988eb19622492afa3dc3dcf513a067a4a328f51122744523e4bc27a9b8f517e3dc8f89e91f1a4979534d42fc8f8f718232c40c8f93529e614cf35a196228be84a25e4a82281a85a9e8be90a30a4c45f54129e4bc918952344d49893a1b67aae215358ca19a90859351632dd075048192f23e2c67b836ca086902252c9b97158cbe935494b4a0a19645c2fcf719a26c5791f10714605f41ccb13626e5989ba864c48f92f08d06f494988db42c234f707308a4484948d4f441ccd33c42c4d48f926818498cb3ac24a6d93723e26c7a8af12f3dc7591e2063261ea3b9264e89a819ea089a4d4579492da4c47a8c15f49788d08a274875fcad)))))
(br 196
(br 88
(k 9 26 0x3c8d60d52559d0952fa5a9251411f41f50504d5347a91e5048994b06aaead497f2c63cc229670fa1c14dc9594f0e74f485aba28eec87a9a92d42d46a95f2c659c3e91332a3d5b512b4145052d0cf0a0a6e7b93f09f96a8990714b3d43d44aa7a03794a4888b1256d06d9072569e95d19a9283b95d19622c8593f2e6316838b30bf4acba96d5f414ada85d9aa2ccea8f50fa694ce87a8d557482859d3d282ba92d0cb4957109e9b553c6a9053822d453d670bf1349695d534590a596d29a2ca3e0bb33c928b68fa06f2445d8451ea4788305f885aba4bd473365fc818c10fa5a4b68ad9765347bace14753cb58f52c68f860a56282798658cf2823cc6094d0fa6d492a5a0ba3d42289a24a234a0b3a2564943ea0a4483cd4120a32cb390b09baae9d95329616a59c6590353c44d690694bc282829065348393f2562562bc1184f04a1144e87d2d240ca695751c5b49592a06a28e4a86796a9e89e85d99e41cd50791b62763e89d20645c469071967a85da3e6884ec8f97648ca593d0f733cca96b22640c53ceb26e4fc2d4e70bb29a97842cd10953dcf30c1a76928534f74ad31)
(br 68
(k 9 27 0x229ee0911d63cd471412762fcf70454b52518b5b4a69493421ce2a61a233ca78bf1829b9ee2929294d07d41c41a0a19d31611440a4a5250b048d4f6149d0db0bb2b64792b4f42c656caf9772d64fca993b25a5f4aea4a70479aea2b64943e88f21627a0ce928f71d640c4e8931562bc5b92b1b32b644cbb51c1412763e85da4ac588a20c7982eccf22c33c6f2940819b626d1716e3dcbb12d674ad8c110628e979071224ac62ce70bb32c799ea0d131c8b8af25453c2c67ba4a3443dd1716e44c9f92f10b0c72ed0310b41c2d29e9d620a9584e9171173dc859ce24a56c8994b29a53c6592d073a6ea393f25e41c9590b1d63e8f359c4f4a4853db51530db1560927397644c1bcf708161d3d34a14f14618cb191644c229a5574a533a1343687b9472145247d0e7614ad8f30f726e20496a5e0bb11632c3e95b0e62554130a3045b8f3274206a08e727e41cb7963352614b396934661c898f325e1f4a52b6ba97d34a3284a93d45c27645cbb12f3dcf502e6a794a59cc394b2d25dc2692d11e31c5f8c10e645d3d42cd714f2ea1ec7395336e6a4b697f25661440c8582bc8529e68a9a116c39c533a4141764593f26e4ac9789e9a211a4bc4197d13a828d71e6a4821d051ce44ca39691023ac6b8f32ea2947d1031e642d2d0d71a27a852d3d4951f)
(br 78
(k 8 18 0x378a79ee3048b19611a5982ccbb1854908b1041665da16276504d127e14940c599ae1765f49793f06b4b5230f506f3548293f2168b82ed1f16e5f4b48a091f5b40bb234f52569e8958f54b416e4a8f535c47ca520a14717d2ecf514729a4a84291619e529051051ea958228f512a6b89e9075054908435c504a69854ac479670fa10b25ea792d47cba8a6a0a29e7a8795c43448f9e629a29e42cad97657c9f92f2563ccce92d0d7176baa621eea7a564ecbf89d9761ee8b88292f33cca8b1a1629a256bea8e356415710a511f524738a49ea5c485a5a3062ec6b8f53221945284b48b17545c598f55249594d4f4798a69492fa4dc3553d0fa23c525052daa086bc9692b1063266aa9e5f47a8f34c40f7354bb20e4ac799410ca36c354f5345a9)
(br 158
(k 9 30 0x1ee9289290b2464dcbf89b1b62dc6399e2cc24433cb33821fca48c721632ca5033d4711a2ddaf254498f51aa24a11a3d49114a70433c27e5992239c60848a162c8411835246a8a59771ea4dc4192d2e666c9d8859491ea52c7baba1eec894d2da5a46b14d11e68b161ee216488812063346088b99631c5bace0bf42c7b8419ce8f93126e2fca989b9ea2ccc891312653cc590b29a5245c5690d7ae2969731af2e6a096d2ae7b8478a78f511e5cd7136c31c6bd4740c3dd3108b47c4dc40d1732c106b38cb23e738a08c592536cb38aba7640c6582c9ce2769891f0b314f3dc5f8e714b4c50b1251b61667a8cb0b3354b38659ce8bafe32a4ec64c5c4f724a4685d17133cc294d1232942bc7ba8214a59d0b0d113b4945f931296535130f540c658196468a519e459ce2262cc5f88f13740c2767ba160d28b84788a39cb50f70d147c5991715e2dc7386b3559b2ec36c226c38db16e0b4ad94d33cca836c910d20b20b22ec5183b8861662087f0b30fca50a536c2684a8d267814a2c88329e644650a999e3496e19e14a820db11e9d8790e61fcca88a0b329e1cc4d87f33cca8294cf5042d4db1ea1b4530e71761a436aba0a536c2950749408f1948329e4dc5a840cd51ce52cc197724a54c2985b8e66789b2e68b80fca522e069504d096d08a2dc5296a1664a8f51ce1b49887921c2d46a8bf0ca524244a50da3085a8a316659cad94f1aa54c43859877294d08a094951c7a9ee2a61ce1768194a2ac4a85d996282c19930e61766d8a998e3042946792d2e25dc7b94b2ce25c8b8ab2cc54c5297e0f708217c9894a2fd7342c2d4206678baaa655c22d4710b535491a91343686a8411940ee5a9ee03f96ab98cf1174dcb486d1bc1065aa622ce54d251ea4085cd4f2ae3d46a8b71ce8f9ae0b357428e7baa656cab9870f749451d6b141534575671a21664993f23e4c52b)
(k 7 17 0x18551c9baba4ac828913227b86514a29a56c5ac599ee61c499c55247152d05f9764585acbb2964b4be8e729235d3120e09ba765a92325e4b4a686aa6235c4d90520e22ccf05d5312d4e288b14a414c292d2d2574b5a16091105534d48eb2625a4a38f33445292d47c26eae94913b41517)))))
(br 180
(br 88
(k 8 23 0x1963e87a88191f29e3d4bb1054ac890f744c4f50b12b41c414eb0959122dc7b99d16642c609b626a13d294829123d4bf095009551c9b90723e44b029a94f2ea9e8b32da67811f295a12164bc8929a5041f444a0a29a4ab821ea7985d8f327a6a82ec8f0fa4d4b50379352d65d8cf27e47cad95307b3068584d47d0da53c678970f21e89d90b2b661c7bac625426a7b8cf14a978f34c439c5d8b716653c9791323ea18bf3065b45994d25e3048b94123e7b897ab64142fc8fa1620a83822c891ea9585a89d35436d0303e9ce47c818db20e658529173ac799062ea2d467420cd51121f4ca93113d4d43d09d94f1961144494b1b640cbb28e45c9f94129a41da90051ee798ce9a9262958958421e603e9ee5b8bf4d48f85d93a2bc50d1711a3429e8a399640c8392b3d41f41f44a94322e4c4f719eb687b95d414d1)
(br 78
(k 8 25 0x2bc45604a5224599c1292234a69ad4f4898f32562143ac9e9aa6546d4caada0d525e5b442b522eaa48890ca4159d5042827b90530a3049a90727632c899711ea3e86393d42c3cc598f716e8f85bd952166749e98509db226a885842a82a48a087ba568285d9eaa78354759532562b43dcf553d3108597623e56c3f89725e0de4d8db0bb33c599ee28e6586392f3ac33c63a0e0ca26ac295a4ac1bcf33444f4ce97313d524499530d72b451d0713d50c4f4d49ea29e3d49a8a995aad867ac619e68835ccf39c7589a8a3a7a292568b72e653cf706aa7a85814ae23cd17)
(br 158
(k 9 33 0x8358c2942251716a354559ae50c988b583f8bf45c6894d2ba5043d8d64fc23444941135052a6a292ae916116208524af45c6a4a48e728236c6a8558ee5a9ae0891024590b22ec58209412ee5985a895644b58a19a24c4cf107106498ba88b844a82345352b47a86d5413425c46d98526a28e498af1ea1b62dc2d4a08cf31c57a762826082d49b1ea2bc7589316e16ab19aa2261122fd432e62cc4991614742c6d8b709662c988af166688a19ce5ac2ce19e3da6a568a39411432e6b8a2e7b8d995b28e17e33c2d5355744c56b0f55b43dc6508d1ae9b859c8b5c455c39d431aa3445b8bf1431ec498b3a065ac9b86aa9256ca382091a1ce32cb397510611e3787f17e85a2e16a5ad4d0cb6d4738af2ba5ccd725a0a43699316e5c435857a864eca696d3726b435c691a26bce088d2ea354104b30d55254114129a175504a516e22eb388f30a3d4988658d72e22e2ba8c89ea0cf5057f2969d96b0b89ae44c689432ba08ed29851ea23d471b54dd4f2ec51c304f71d640c658a7865a8e0b52ed6b42c53442c42d3b1ce31e5d8b72da5a9ae0bb42cd10609ee2fc8390319656a3e18b5052b)
(k 8 21 0xa99ae2b42d6575472b625e9587a9a2276899752ec344d520a53439d35117644838b68b3a8e2a69d8d19352e62fd430f3524a692b20a1474dcba94326a534c88cf39c1ea9aa0e45cf71a525a674a392b15a1a2a48d714a30e7a96d47c56c5d4828a52b64ac89a824d47a8a792b27e1ae838810ae1ec4791629eb3882a3e12b1e651cad9165056b11f32a5d4c39052d656cbf9632823e8529834b46b8cb2ea654a591320e50c6793b22c9a96f11ad089b8f51a126a8f9051d61ea95907106688a386ba0e19eb78f51474d517143153276ae95b1e647c4696b2564dc4b52f13b53c4ad0513545c54d4915d26e4d4a189312a58c7988323e45ce719d19d6d44ad05504f722425e6148916a3546b98722e654ba9b52ba2eaa092d09a85931))))
(br 164
(br 78
(k 8 23 0x26651c59d072c64fc6b86b92f4ac6b4b1a826849684aa7a1d658c9693d29ec294f2ce2dc9e9bd33a23ebeb022cedc841b5a25a4ecb39ad1b62dd9108fafa4cc2dccf1854b45053d66c41cbe91f5fc2fa22cb38ce4bca994718208a5b8419aa6b86152d1415f48525613731c5f52b0c747c5f4469960cb22d850bb33d05084988998be9052624dcbb0e761c39c184bb1a241842d6353c30a6a8e74ac344a7a5e26617d4cc9daea56c9792b35c5f44dc9ea8e8b896895afaa0b522c61ad35c8f92f5d46b4bb34225e4292b2fab689e8e71aa2343448b8a3a66be8739ae4bc9595329e7a882a0a37aea204169ad0524c49d99e2665d88391616e6b8cdb4229ec28f51823443448507aa66b684525a4f4ad)
(k 9 30 0x2661f4468910cd06953339c9b96733a235813221cec297d0f73ac47d6d15d4ec56a0a13b4cc98b5a1a4a984ecf716620c5f92d2662b4b68db2067148396a2a639cc897d3cc4144ec8d256694838691d63ccd10cf0693dc8f93328e97839d3745c32245cb595725a614329056944c51f42c4bc58d0529e12b39da12fe2b4b399d2fa8288f9e653c6b8db26e3ad330a50cf4cc428952869d847a2e56c47c5d8cf18558c47d3b1a253c8b8850aea3839c67a0a1e6429ee4946745b4f7382644ad9bd2fa15ac08f317d51c9694d05a2546b8a55040f750cb996719640c99b024149795d34239c9b94f29a2fa5689520e4ac4156323425e8faa6065941276a397f20a15a7594f494968a3a9a25a295a11253cc41cd712d58c47c9542c890a988120e40c6d88d126a396d05fa668b87b8f61ae4ec176658c11ae739122662669db5a35a1152f0739762dcf3044a2e3ccaeab67a8d52ea163326344638e75348393f14f13766cbfa762ba2447a9572b68b89b9635ac40cad3724ac2d48b94d14d35d4705d9471ead096320e3dc9b96f2ea4fc6b04945d11a26e41c348d78cf24433c8b8f76b46508311451cb5b921076b4ad059166ea92b17508a6b8d5604e085992a6e43dc1768b8f70722dc228ca3ac6bcd51ce1b68384a9ae56c95b2201a8d22949d96b16651c638e726eb19331ee24c448a39ad22e39c9b8ad256328124cf5bcbd8956a42dec796b7141ee6a96f14a6a4c39ad256a6823d750b47144a8b357458d6d05f8d51aeba96aa088b9472da4eca78951ea494759b91eeb384ed6b39a6f4b396d27e644ba92d1aa714d696f2ae344a79252a652c52d0b47d3d))
(br 88
(k 9 29 0x14119ace95d24a9b85a851c913d5b507a53c8284885a1566a96d0921144d49d1571e416a48a7a19a2e839d5d4ac0fa488489ee5982b67a86b16633c659032fa3553706f2745a8aea5653c9293d15e5d84d4a08b691e674beb021144a82d32a414368249ea13419d2ec9d93514151c608cd4dc928fa3025b4bea564489e8f51ee40c9b8a50d514a3d57520a42ca585d96a4bcb694f2568f80fa5f852334528d52262cc9d81491e2bc9f844a4a47cf316717547c8308f8924d48992b05216a4ac4d11f1f4a08b332a57434a9a2c62ec4a8d517e2969e95b22653c4f4479472fa414ae87d1cea684154d47c1b639c5f96b2969aafe27ab3841cd51255f59d1474ac334f30b32fa17e19e9297329e11495b022ec798be8ba5b45b50517d2d420639c7b92b1e64ec8593338abe99507a44ca78452da414aeb3a0b420c599aa35e674838b71f4a6a820f75747992b3d42cece9131674f4b689e97e5746d4678f72cc41c35afa1ea6749e85a33a41c7d0af1413dc83a4a26a49452cd506927aa6a3e1414943e8952962fcba82d09156cae8f52ce5b479834a9a17612a488eb10647ca5a7a47ae22c80bf5057d34a6552516a1e43e8175415b42289d16d2544acd50b5166274b99331d644c3593b0fa9a89aaea19d575a115d29eb385758116a7a85da3e534d114b2161ee9d82285f9e62d54d0f74d426e15d1a54d29e7b89da164cc2fd1f19640c196ab9ce25ec18738a793b29a2943e9ee40c534f32162fa16aa691f6bc3dc9d5d4bb1332469e87b9714ac1aa4945d17e21c4e93725e5745293533d31)
(br 68
(k 9 28 0x14d0e735c5dc839572265cca78852564cd5d0bb3d43e95b13d59c4cc6897526a53d1f0af5f413d39d356d43444f53317753c8b93a29a4ac919072b645c999b52fae2822b3a29a1a5246999b526e4ac8b95d30a73ada09a9635dd3d25647cbe95f09a868a76cd93d1aeab84ecf54bc57413a6884515d4711f0f6a58ae89996b19e5f48f9072948512f2d625e68a9a2560f5294bf85d33a19496a8e45ca594d15d26e29a9990a2ba3dd3520e24c4cc8b99e2ba4785b53347ce768417e4cd8122e754da95d1e66545ac8519a31c608ad2fa6744aa1617658cb79732fe7149587d25a674ad94f2be51cda90b494276ce89ba6a56c5351f30a42c56a0a04a8f6a69232ea41c7a83da7a27a8b8302328f566c229071ae9a83454d4bc4bc9993d1aeae89e89ea6623eb3879a5652c9691739c5749ea4a42c2569995d2fe2b492a0ac8862d2515b0d791355c62d5b23cbf8adaee0cac58af6f45197f22e4dce297d20e6b8beade0e758c951635acaf819e478d72665acaba7a5cc4a8932be1ae7b97d5758138253c574b198124ace92b19d6542fa23c5f8b70de5dcc893b27e3dc62d57494af91333a5744e94f08a42847a0a0ada6e41cb1b3a51c7992b14a6448194f36a3e8928f31ce214b795f1ae968bea9a25612d22614a4b53320e6b98320652c9e95f654568898a7a7a56c56b5e3cc499815b541)
(br 78
(k 8 25 0x53c19d472163cc568bb1950d71965fc959160d4215332261844115b5048b937141032a826b8b587382945c9983286916e2549da82182378a0b026e5711574dc6845c4c0b0eba89ab2216b52c9bb0a2953d0d512b6148fafa19e9b8831e62b46dd33176be88520a082ba8b9ae218eb392f0d54acb790b08b47cc294f6740295d4caa2e0da4d5410fa4bc8f99129a604c295f29e2152d1713d44cc6b94f27e4dc17635d3332a6d42154f5c453d910d510a97856d335f4958ad1ea4d5310cea8218e32c8b93f18241c6798533a2b44114f47cad8c2a7a5d46158108523ec88f55b41312e659c99aea9a8a3a2647c4bc8520e45c2ed0b1375040c21bcbb1061e4318ba8f65fc369aa2ea5684aada4ac0fa5d9e63d4d1)
(br 158
(k 9 30 0x1032b45c49694130219e369ae0f2c58504d71aa39d332ce1ae488b18f64ac24a4796717135c738b52da5d8488999ae08a4aa160cf574b793f29a5ac4fd3329e11e39c6b96a0cf3550b0b894b5dd252041b41e440a6a5b49d84516a7a85d8918e70bb5745d4d71a439caba666449f8ad0652d6574c189a14f2ed2d256988899032665d4216c3a622e2969372da8f85a828e9185aa6eba8d22ae968ada2e53cd692501a45aac63dc8b9ce2ec2d42d4c190b38a349350da25452a964942d4409132462cc61cd51ee18345d5b26696ae225a51ca798329a134b8b2a12d26ab88950935d4739236442cc25a4189558c7b0451774d4ad05296723e96ada4ac06526a36a929ae52d711661b4168491aa294c895750439c1fc5792515a7b8cb13124c8594f14a2cd5d1040f7504a515a3345f86d8af2b6d68c5ad69297640c650da254b692334a47c1aea69cec08f516a59cba9312ba17e31ca68cd09a1745684530a1235dca794d296226306ada822828193f19433691a660bb126329ce25a8fae215705aa09a513b2feb895d2624fc838eb2ce19e73833cb893f27659c8b93334a644a695b1ea329ae2d639c5ab0a2ee4dd7523e335350a78b52460f6a089319419479175254b38872ba8599508317e25c578c115b31ca68eb1ce1ae7b89da46052ae291ace069504598e72dc2685d86f0d60de4385a86f2cc2694d14156c35cb714f1ec2d43d8d244ccf06796648c7b8692164ac7392615d39d310919ce7a818460453206a08b52da3d47396730a5d5370e747c065175414b5b502944890628c3c9ae4dc4a9230bb39c838c72162767584589533c4c4930d708745c8596626a2d51f3541030832bc1f92b1ee2fca52cec087708f39c26a52d8147c175d532a18e654608b71aa5d4b392b23e2b4c2a5a1347a93112459)
(k 7 22 0xad94b1470d13dcaf8cf0d122e36c3d93b03ea8e1aeab9ee52ca3b0a6043492f2b632c8b99e24c22aba19d3dc410f71eab687aa669b8a50c3a6e39cb88a3a2e968ae8bf4ac4ec3454747c4d4688b9a5a336998cf25e5b4958a553459c97a161a57f2d4498253225c4be9ee26a9d8d723e5ac4d4cf0aea6a5dd5b10b52c106499aa4ac5d4ce96b1944585a84da769985d54d29456c4dcf73d531)))))))))
(br 164
(br 52
(br 78
(k 9 24 0x399ce2764f4ad8db15a53cc496a15a9e92d33a39cdc89b3121f4a196a859a109b6b40fa5aa6e0c351d070a7a162dc852f228e29a8fa5e28e4f51711a0b759c5ba7663d4d1261862d54716958c5a54f0a39222b56b14d38a5d842cb51945f55310745c7152f2f220e2fa2b4b7b020b47596d2fe4ecc594f1764dd4113136c2dcad8f723e42c978af0ad5bc4984a92e5ac30c41d0316e19e6d86b097206698bea3ea385f50331222cb58e616e2d42dc9731c1cc9114113735cb98c0afa34cb589994f47c4b48b8c31a64ccb59692862b4db2ec750bb0db35c6188b20656c6251f0f723e5683dc6ba825f43e88fa765a86ba9a13762456a62d684785d9b646aea26611626c4298151c11f5f53b30a6b88394f6344f49889332c53c54c8f9332d630cb4a766057514713d614989c516ad084ed7558c6244c4a79366048f95f4b49786b8a3baa24428e9e9310c32dcc08bb5d483a9a0ab51c498d318629a5d8c11f4d5097b0a958468a786b8a7976245172d61ad3d2b634c45cf71562d45b53307ba2e27636c619572d63795b5f451d0713b16e5ac6385f15632c479ce28e4ed3f096a2e30cb693b57c2da99a5e7a84cc2b44d9331b6618d74ac75883aea23ca1979057a0e51c56a824fc978678b198e9b89b8a09760fa998f745c47c47c9b88f18e678c353c30c998f74ed05)
(br 86
(k 8 23 0x8d296468bf1eec08eb35a4c48394133254c41d7908d45c3dcf549420e9288125e45ca091240c10338a5a4968eb1223d5a1126224bc8c24297509d8912ea2146127a5a89513b182184978a989245c332ba8839a2154499c5182a0836cae941494850ccb4242c498590c0b42688891b427aba8d110a41cd28db19e8188b8c134a24c6519a2f21ee2a64bcdb23e41c7988fa06d096a254750858f74946d8892da5ac4ccf525627636c758f52a6a385d8db1ad3dcba90b1a24fc8393745c66c184cda765acab9070ca4dc95b0a22e818c592a20e45c8f9371ae4ac2683d9eae4835d3320e47c818d126e54c98af212230a498f52be51c618551360574ec7509a262bc89892a7249596a0cf4949da82be854ca093f18642c978bca3eb68b6a56134a38bea4a23e34497b0a24a36c30aea2da42d031024ed05)
(k 9 27 0xd122e5d94119e32c619a130a1843785d2064887d18e204d28b708d19e19e3d4bf035cbb2bcc10eb17439c810fa27645cdb14f2dd250c12764b4af92f03593b244ab09a11abe86d0c318231c304f719e35c751021f45b9aa0129ce58c579411b645c8385923422e469121f45b8913344f457a9a15e0af256604658c71861f5c93450506790521640cbc9851963ccd10fa0944588118e6947a8d51561223090a0beaf25792b19a1223453d0cd3cc344751023d45b8f70cf27a31c999c9256414be9aa0eb58d0b0b729a6b8244d5089534d286795d6145f50b1075047ab1a4a83dc1f4d71e66088919634cba8f51263ac7390718e0c1354b70c12fc828850c21d425e1acbf3cc3784d11240c6989320a19c3d8cb12a489310fa23c6185d16e16e638eb3441ee5d89310239c839311a631c5b8d733c2ec304f712a1cc8198520a30a428a189533caf26c0fe31c98a162dc3585b9ee21c5d835449a7a4c45b82518e4b8390d147c185c503e9b61dc638b21360440e5791aa4283b8c333c216b595f25e4ac7989b89b51c4c56335a4ece486192f26256cb19471374ec35ccf28641c8f8916844f44eda149419412e63af2a08ea126176a3903282614be87329a1843785d05d2444d07514f2864ec8f97d51c6785f9b61366b86f0ba0ea4982090a12e2148193b0be1bc8f90623e7983a8d5134958359225348b026c7d106495a12c63448392b10e114458bc9221a29e8979ea0c2988cf2ac081a3e3cc830de4b88f8fa1ea9793f0fe12e678850ab22c24c650931ac8108518e36c3b8f31ae21c3992b15647c36c9109a3348186199e578316534cf06ba9a7b89323e6e4bc8c4a829e9c533234abe8f5254b5)))
(br 36
(br 78
(br 96
(k 6 18 0x4cd3b0d735d632ed170a41690b25e176d0848a9a27aa08890f723425c550d516625c4895616e5042a9473420b4128352da1947d03e976228228ea276568db)
(k 9 29 0x14a3120b751c598528db18e32c504ab35d7513130c418451846a8105751122ac6a87d1868186aa5609616cad051d172945687568407531cd51862b4328a38c2224d103a8ad0aa32c46aea0f6558af1aa4b825e20d852945592b28230c568751a2a5845c9b90313d294128d55d44f48908336cad92b0a52da2a658cb395b25e4c41d54f23eba83a8e71f42069b99d16e4bcaf95b30a8b8c36245b5a1033d37282ba9a21936e46a834c61aea614d08892bc5286a9962ea7391f2be1cea58a21a12244517521657c978c317545c9987ba822825bb5a14f64cc193b2d69b89bac6644295692de2ac6a9672b6ba98517539cd091f0a552caf8baa864adc516b28e224ad9431b65b48b9411752fe5b4c29472a247caf9311a29b92b5f4bb09b26247cc687729e41c9585da7a17d35c4dc4c57d2d25acad9761f426cc35d430d2f12d1142ec5b9310fa4bda105b0a1a2e6a8c361429e208f72d630c8b88bac61846d891256598c295627e33c3b95a1aa2a90218653c688c494a2dc998b6a6e2068b90726229e95857a8242851d3b2a256cd687f30e2b4408a398622ea984ecd74cc31d6b1a62ac184b70d122e7b856a0e176244e7035cad9768b93f1a608f2354f1a2448688fa12b5f55f0b74bcf50c716e4c4a18d31661aa6b840ca521639cbb0459aa4885bdc135a354e2a8220641cc3051344614184689311ae36c52906428428b1a8295a9a07ba5653c6194712b41c479671aea687515a20eba895a5e266a191727e1962dc5d4cf2662eca190335a2ccc5a8230a7585b8ab1ae2bc5d8eb29e1412ed0307b2cd370998af8c21029bb0226c5788f2fe35ca188f9864fc44afa14f47c998c30ca34ca08b593329a34c894ec4aca088f98645c4acd320e22e40d3724505))
(br 96
(k 7 20 0x53c7a88f0bf2ac5f4892da4bcbb0bb6942285f4d5112c287a9861aa3e89e8753dc42da10e72163dc55846a6253ca892b2c6928928858f74ec7994f25e5684c44ed4722e3357d30e54c2ed7325a2dc9e96d25e998ae97d2da2b4858895041ee9ea9a24a6251f)
(br 106
(k 7 26 0x9b8cf23e2ac839032563cc438e71d634c4f4d71aea08651a64ec759071361fc8f90b156206a89964881e6688ab1ee39ca797647c1d4af11635c988d32fc41cc30ab1f442c590da31c5b8b310b04593331a2295d22e164bb0fa4082cd3d2341284d)
(br 122
(k 5 13 0x15314339c7991aa9a661ec73a2e56c7b84ec616b44dd3d15730cbb0ab3444092f)
(br 82
(k 9 26 0x25c458af17e1124bcc708940c4ccb3092a7622c4287f25e29aa390522e0a7a7631a8ba7a50c4ec8bb0a28e4ed050e747c32d250e61a539ccd1e6206698bf08b22e4ac929030fa6d91213740c3d92f14354c22e5050324a9e83e8d754435d330cd1cc35c9b92526650c9587b18c4946ba3e0d647c569560e65b845c8134c334f30e72fc05d235031965984dcbf11a2dc9892b1664bcdb184bb0b718e2fc66839cd712f1fc1fc7d15a20c668d31e610a6d8309662fc22c22d3329e8f835c8b23e579763a836c5315a25c448611021bc8f8cd0b632c32ce71d641c30a5da0612523e6b92d0ce4ac9f9851ce4147988f20e3ac8b2444949994f22e36c4587511215f31c8b87f25e53c4588302e9361bc3e856a3e2065748314f23e5f4829120fe63898a864bcd71e613132cd309136cbb20e2862246993129e1b632cbb0612b4188479ce4cc418911e6114bf09297e75845ca0a0636c478eb1e659a1611239c8b9126144f50b20a50c22507156459370bb4944b84d889184988b715a15a15a2bcd720e6d88f0839b66683997e21626245d031b659845cd70bb1bc2385b30e4dc32ce71b62065590712e23c41cb720419a5684f56330e1aea991253c9d93723e234978659ce26c5f88f0cb22e41c81902a382d90320e51c5f91f13142c4d9a60819768f88f31ccf)
(k 8 22 0x1072446d9311e635c4388f1ee1b42c86783451f20e489311ce35c7b9561566385597e1a23e8a384f4929225d8f72621ac959a51e635c418591d433c8105d9ee2062243d9331022fc6899a30c559361d63dc6b897025e578ea689b61643086d0fa1bc409662dc0bb35d3d1861fc308a889b89ebe86791f34c4dc852d2574a9879ad6714a0afa2acaf9173924f5ad1751862a8451224bc25a3090b11241c9b9176840c24292b26253c1a9332a64f5a50d345cab36ca78d72822822791f2ec2eccb0ab3ac23caf0552443cc234db2cc2acd107b89d9ae20c838b342c8119a0b353c45d7d54c1bc3ac7530c54d514941a6468698d119a2bc268631560843689133c9e8870234bf18436ccf0b22bc839170c654c33d410cf34443847c8d4f4a8a4a2dc978368cb15e21ca988a3286050b2da1ee9d84cc894bc494979ae266b189d92530c5a5412a623e4bc9993724aa88b58d6a9e4ed751a11865052b414ad))))))
(br 68
(br 130
(k 7 18 0xa0a9e66c3351f1a61ce3346d8ad4942dceb0eb22e494bf14d0af5050710b14741ca18bb2fa5748b9ae29e4cd2b10320e42c678b712a29e534ba97d51cbc9a21762757536c4590323e254a593b29a2d695899b422566689d9412562dcd114f5442f29b8e73125349d8f72165055d0a1af21b6a099d495631331ee2d6739c927e392a093b25e1413dc99afe54c6b8cdaa209794a9994f47c41c4cd37256504ad0d71462665693f42d6d)
(br 122
(k 6 22 0x9b87b2ec568d725615c4eac654c6b96b26e2044a85720e3dc688bea2e36c698ad29ea3827455a764fc928590ea254578ad25634c838e72342062bcbb0ad3dd5113d56c22e6093b4cc1ce5d9e618e2dd2f)
(br 146
(k 8 28 0xa190733c4899d3161ecb38c398e0db2ec5b90745c1762b54112e468568c7216698639824cc9f91f2562827b8528c7182758b19e62165053b1022162ec47ccf0ea196488d31172766d8af16e15a7b899a0e6343d8f3256d083053b17e1d431c2946386316e2ad4712ed089304a2bc2a86d0cb20e458a1a561467582ec9d94a4ac7b877504294558bf28226c7588342c489171e6738a0845ca5176234e72b63acb199a2fa47cad92b20e51c9e99d3325e45bc9e9912b639ce897d33aa08cd2a2a9863c8f53c39cc394f20e316678f327e2b6668639560bb156a093f5e42ed9d16e0a51965d8b715e3ccad89747c7bb1214623e578ab1d617e798db18e2dcd1)
(k 9 26 0x21613b2ceb992d4cc638eb15e26e97899b0e5e44aca393b27a2bc42aba1ce12a85afa0de51c8390311e6681f42dd3d53ccc97d62439c2ec839030ae23c658af1ae5e47594f51cae87b1b62144cca7a1645835c73a3e34c5d92f31242c9e9373cc55c51c2950b22e56c5f91624447c7b0a557c39d370a51f46089e91f16b10b1f4a562419e9693b11e26c5f96f1ee4fcb995b1ae3cd4d15d2345752f137075a3e5286ba7a14a4689da9a58c6084ea2e2b54f055a3e23cd10798e747c46afa276a1845879a9a25eae96328695b0a50419e0a5604e099d3221b46388b16e4e8f717e12226e4e83d0cc9766385b91614a4a86d1a23dd790f7155412b654455c51c9d0fa19e1a2a884e9512348ba6e1549f92d2b6c4865a160c23165286f11623c858d12fe4fc5bd3b17e1d462d512babe8529e61ae06f2749982fd412765d830aa620420587156174b595b27653cb492d33c2ec592fe4fc8b1572de61c9f947534a514134422c99ace02ab1a645410ba2045b96745c2948f0a6b1635cbc973352614c892d02d1022448b93f352c48970bb2750b0a53cd3d08b9375e45b88b31a302be8f71763cca893b06794a9e92f2b45f453ca52de40c2b94311a4bcc8875a5a4dc2b5870be94a2b4798e8aa6998751692fa2ad0b0ab1e62dcd12f28faea2d64cc4ec838f712e26c558bf1b62765d5330e72746254f51c14a5da5e26617e5d57d30a4dc7b9e60954bc799a212b4bc8514f2865f4294bf1568584a8b6afa8b80fa52a6e22c418470da53c4a8658b213a8385291e674688a996350c0be3097e3cd4104cd1f30e51c7b92f26e41da50da31c1f5170a527436d2b12b58c488751a2d08a697d30465))))
(br 166
(k 5 12 0x859752ba39c838b710614a958c32820f70d742d4f1864ac798798489ae41c73a8251c66a7a10226905)
(br 130
(k 7 18 0x2065293b0fe47c758f70bf2825d45bac69b858d371372cce48835fc47cd702fd37295430bc94a838c31171863acdb22e21c5b8c31ae8392f2822cc4dd03099a3e41c8109a568bc9410739764fc3f8eb16e53c838bc99e9b8f728c15a50c610ad2a26a4599853925d8c31224fc9d94f49428e5f85e58527654c4dd7d22e504ad1862cc41891254958d5)
(br 196
(k 9 34 0x30429e9b92512551c618608ee33c468bf0b52448383a9eaa88d50bf06795e0a542c6d96a3cc42c750c328c8b86d35c33cb70f75ac4682ea488d30da6789b891574608a0a1656cb5896acea38a08f31374ecb58f52cc23c3dcf324d3d17326e3dcb394b16e1b42955134a4947a96d11a214be875262182b1af21e65045752f1226052b09119e2042cd0b11a2683e879a16128929752fa1ae9e88515e3cc978c31ee1fc3a8619aa1351f04ba0624c4b92f23e528e71532164bca097e32cc697d10e30c478c10ee488210528cf06a4dc770fe3dc7391f1262cc2e9aa1143a87d18e1b60ee5ccc2a162ea9782cc9745c53c619173547984b9ee4ac1069e95f2564bc8b89339c6085cd3d2ea4b4a392b2ba24cbe95f25e1f43a8c322ec68739964089d8609ce3cca091711e3d46596e0ca294af08b90330a3046595b2ba47ca8a9e57c9796d34a4947a97d262bc81d4b528245c3b87d34a2bc6a90a1822cc4d0bf234368252ec1d42048198522e2bc3a976304cd0751b627a16a1685f863a5e56cc38cb1948194a30c33c19e5285f9e6498cb0c721c418678eb22c478972cc2ec3e86d8772d4b70b505aa16168830b3244c28bb2561b67b946103194ae8a32a22283ccb694a6686d1851ce6942949dad6216216a595f25a5d54f0b54bcc38af98626ee29172045acaf95334a45ca091f2565b57d05986397e5291a2f24b43292b21424c35ccf16e5048b87f1863dc5a92a16607b11e5d983256504b50a534c488cb0b32be8f8cf0b505a3ad7908a176294b70a533442d7d0cf235250a50b335c9586b835d0b10623cb9a4a14a7381f4a525ad28b72ec0eb53ca52fc8b8c363461)
(k 9 26 0xcf31a41c6b903294618b516f1ae4bc9f93728e55cd696b0329765d45f8ad6042eccf1842699d0a50d724a2440d6519330db2ec3a90316e0c240ccf1a635ca50c99b63cc6383097640c2e8af2d432c951d6ba824a3a8bb2965a8456740bb1852518ec6af21ae05abc9ee12260814a928db0ca254429a92063045688b33a234969221d4c0b320819071d6488f74f43a8b70da2344287d16a4acce8b33540c69225d4c89ae24c5b8b30da2144687d2866747b9aa2b415ac88c21355d0912761d4e890b3824fc9796b35a6746b4e099d4dc3e86d12a3dc64cd696a5756d045cbb1ee1ecb5b162d48f8cf18d1ae8583a8950928cf2ba8b95a19e35cf71431ae5a8c696b47c3cc5db922b52535a31c578b72be6948f9512d65cc5a85d9ea54c2ec6791f30e40c5a9ce5298526e9d899816a5f86b8ee2b50b1ee1747aa6224435d1727e41cc29375e442d41151041d0b184295311ced2898abe50c9b92b2824ed6d0bb0598ad10e20c5b9171b641d252a630c610d7134959030fe20ea086791f2558109528e4ecc086d10a234528913557d09d97651ccd)))))))
(br 68
(br 196
(br 107
(k 7 27 0x8a67831d0b25aa78a30af36c7392b0fa6148992f2ec2765d90b34a44c851a60c0a16a79960cb17656d4130a47c979371026794a19e2ac952fa0cf504348e710a3cca892f322674ad9a50fa6148f96e16e53c67b0e29e254bf0c2937214898d8a7aae84e8cf25e34cbe90b16e2fc8fa0a05d95353ca53d436cba9a530a3d42b6a0a0a3cc8595d5e44b45747d0bf414c10f516e33c5f88510b41517)
(br 121
(k 7 25 0x22c47cb125ca695109a3acd1136068a3e5893f11a4bcd2a7617e96869a062041032c49736c17e6894639c494cd0ca6143dc8f8bb21417e6895608f45c378471164ac8f95e13d2c48b9ea12536ca50d11a64e8654b69232de57cc394b2b626cbc91325e4dcbe87d3d4c1)
(k 9 30 0x56c9b8cd16e544c697d0cf4954125e0912be9294f2eabc967058a6e52cc79532ce3dca792f5745452d2d22a27a873a3e25aa689293720636c3e9172ae31c7ba761ee8984a83a9964799e162668650d112a5f8c760459c4a96e26e8f816af29e96914f534a897d01d5415d5d509a0cb18e2fca516e9683a90a04799e52cb114b31c408bc8852dc4ec489a247c66a4a1b63444a91f29a5587b89509b15624c518eb1b6694244688bf12648ca09572b6ae8cb07a40c669625a59d0af19625a52b0a0db2dc4991724639c558cb0cb2c4f51170b141cbc98b0851462dcbf13619aa78f52264bc3344596b47c638689ee19a239060578d66593a023cb11d631daf15d62c5b8694f42bc528b725eb3858a26162534a7a3e1f42686886584b95e3ad8b19a11e39d870bf1f42bd6718e2f25b873a3e9283352521624a838652d247c5f8929a2ce8678cd15ec285b88f95e428f50cf16e12a5f9573dc1ac8f93a33822c5e48323e7a8a329a504c151c20632cb118253c3e8a513a316a095b0d147c5750508f9ce36c698cb29a3444e9534f52b13728213a4691f1ce42c48818e7392316e2bc4d8bf1a6b584699e3dcad92f1b64dc358a395b504505792944dd050cb0f74dcad92f0e74ac8297933a23c5d54157411e7a9790fe674c296d25e1643e8bf2825745bd0545c294a0a2609b91f2e654ce70c75046594a44c2acdb11f4ec4799d0d256c294d311f2b6829174945e42bcbf2ce47c658d31561ea8990b18e11a4d847cf529a4e8b73441a245c6d8bf4dc1ce929961b61a23ea560ea40d3d0db44c25c9290547c25a8f8db17e3dcbc92f2941acab0db1513dc739ea0f74943dcf512542c5189309d9ea81857a0a1b63e8cd1964796227a574a792d2b644c698bf1ee1ea1ea81a2e42c9788129a3165e541304bb)))
(br 180
(br 104
(k 8 27 0x3cd1f286274951ea19e5787b21636c31cab0ab14333cbb147156468a3a0a12e2bc7514323e3d4658bb27a9580ce4b99d1d4a58f311a2ac4987b9ea0eb25c578830e61ac3cc9e9430ea20cd32fe5349507a95eb189a94611f12e1e94d2fa2bc4ec9a9751244988d1565d87aa5619d47c6746b414b106d976504818cb1a63ac5f87529a4148590711a1ee9588512e31c7d04b96222e819b641c2a8cf0ae1a43190b196a38bf0fa3ac698a309d1ec638b70da1945587a91a0ea2fcf31262148f)
(k 9 33 0x12d4d4bb156014d097d31a534959750cb36c7a90508513b1373dcba90529a5447d025681adaca95d2b63dc9a975504858a6a3e1b62acbb87525647c658cf16e39c41881216534d29a14f45042ed033325aca6981195204c290b3424d52d17f1ae53cf52944146387320641c7a91f2bc2dc2dca792b18e3796b0ea20c6055d17e4a8658a69852a2574a52341d43585b8fa2941f4f512b4145048303d254b10a3a823dc8292b27a2824a8a79ea6082bcd7135304f309789503aa060751261ac1285550c478da678529b61144282bccf41495a823dc8f9a11025680cf13a6b9131d624c9d86b9ee9a9852ea3cca6a7a54cad90b20a13535cf52560b1836c57a8659d8134269473a6a26a8990b4f4ba93b18d4b4958852fa31e5fcf529a41439d8551c3d4a08e76545049e889aee55c82af22baaf82c46090510aa08cf1ea0b7574af8c73dc85a0e2569f91f0bb13a12b47cc114656c8990b0c13ac3aca52061562ecf706b36c16242d1f20e6788f8b73cc1d65f95ab585891f13a66cca8bf2a632a8595d10a2828990718223e8285ba56282568cab0a3d54f22c1370bb50d351ae2fcb593f2963cd3d04d423c66d43604798eb2f29e9627146ba8e58cc898d25a5b4ce85895356ca7860db537a352ab8eb2be664b185693513a2062a8655d4b78bcab631a9689bb3a25ab6a8219e31cad9ee27a2c48d06ba9e28240cbb17e579794f42b87b604b99671ce3dc4f4f31d64bc55d772c62b4e69992ea9a96f12d56ca504dd795049d99d5f43cc4ed4b33a3acb695f28e58c4692d2ba56ca7b0a2140b119d5d5412ce574969851ee295476544eca19852b658c3e97d20e6544b54733a53cc10db19631c5b8f32964ec32d471ae2be7387f27e5bc4d413d474dc39d7d14741c9694f14356ca988d3d42c50513d42d17))
(br 160
(k 9 31 0x16d0b799e326146819574dc32cab96e16eb6973147302a18a1a161b61d5330d73dc1ae2fc7518e3448b0bb294818c704a17e308678c994a2a8eb33e5b4798d76f4e0a7a05bb0225c819930f32c5371a250c4592a036c9e9762bc2bc911d652b02329132a2ba815a44c738cb18e1845d8f72b6da8d2c682dca5a7a48c2995f1632de724479432ae04a4f42aaea56c89b021ae36c6535219655c818bb11e4fcb595f2da6d4329072b64595111a2b49d18212a0bf25d072060f4658c706d2ec488d10c21944e99567405cd8135c918191062288d12224c2c8a5254638bf1762c41e875040d474dc418c716f35c294bb03d50c4681a64a8bb604910b112a2ecd10578e71a21f43b8cb0d20a58105a4e81689d4f4605132a2ba82069b8ea52d9d182ea8cd09a0c119e819ab1a22dc638698d119e294bb0973ac5f8b199608bac6a3903604798818a3a868983cd6325e35c9f96b1d641ca9aea2a2b9865a663027b8b18952be1847b97322e4cc45953296738108b7b02644e69a94f535022e9a9ceb196b2a6316ad8a99d632c5456d0b1996898a506955d7d06919d53c675632a252c6689b9ce55c8186bab608b0be53ca88b75d452b2a2065cca89532b632c12a9b9ce9a8658cf17e56c698cd1d63444d0dfb1e52c73b1a8281ae31e819812e65acab9634dc758be9ee22c4194714f2863dc9b94741ca533a28e44c951e6226688be99a1d640cad10756c2950b21422e52c9f993182458459732ec32d0b1d634c2fc6f5372fe1eebb81cd57126176c087f19e52d633264fc55c60a0e147604cb14320c7585da266d85288519664cb98af12e20cc715115a57cad98d27e10b32c48a8e44c418d31d666830eafb02244334b11d65bc8b9ce0ee4dc9f8e73cd25)
(br 154
(k 8 27 0x4990320e60c8f91e34cba9992462baa1825aba47cc09032ea41ccc96216299973246246a188f8c230244dab1470f53dca366c5fd5b0731a267832c81962544d599d1473d444d6723e5cc918b9a6656c4e8cf15c20e58a963369f8588f722e32c8393f23e33cbf9474f46b81222b8bb286182589ea22eb98eb15d22e6b883a0633c1347b90347c33cb99430ae51c8f95f206c086d55d31e1628396f2d640c8f93f28656caf8d21763dd9d5dc3dc579333cc1473d4899ee1a28f834d1f3cc678b1a6623e92851c998d160489a0e28644cd706b9ea9f88391f20624a41d5b27a35ca19735dd531632a6334a894b28e2ec9289eaba0de304c711f28e3e89ea060b141c5451f1073d42eccb2e635c52cd7a7a1ae3d85d8669223d45790311e26c6b97322e574a585789eb185ad631d6604478d72062bc4d8a32463dc8b8a520e4fca3b32176799167381351f2e64fca58e71ea45d2f)
(k 9 27 0xa3aee9994329e0e751d251ea1332ee1ce245372b61154706157d19e1d5371ea9191329e0d21ee3d8a89ce25468a0aae88b8499170af5f4899b632c6391f15d39c3289d12a2947a91a20e4946894f2d647c50d1713720634c7594f2d62b483a0a20aca96214323e2b4ad94f41441d952d6b689199512251cd28c712a5cc7a9172b60838eb2e6a895b4147a9175dcc08adb4240c22c9295d39c8994f296a98a989ba8e6b8929731a22ba2bea3a865fcad94b29e40c4a8d723e85822e9b89b94a42c51d251ea44da11a26643289d051d3720e1b46b89126622d5d0ca3d48f9ce5ac4a94f20aba8bf94a40c5ad1f316a58d71d644cb69d50d75d451cbb9732da9b8a5ac613322e459ce2e6268c39ea34439c9d0ad2341751d42288d0ca52c488ad1a21689d30a9180682ed1724620c7a81d15e614ba8710aa1b5813523445444d0d21ae33891182ca84dc858e71a2d0858a4622e4e8a571445c20d472553d0caad6226a59372b661caf9232fa26e254d13cc2faa89230cd27a7990b22653c8b87aada714114694fc33a9b95f09a206ae8db2e659cad8abb4220a8b82355d6152f)))))
(br 60
(br 188
(br 121
(k 8 25 0x7f1ce4dc24cb715e9a9770af6dc54d5b34a2146b83451f24aa3816e68a3e4cc429772e6494d29473dcae89b9621269187aa0645c1a23d5511ae36c8b9332a6574b99774bc44d5713752c44c5bc12e89a6a1cc92a3e214cf94b26e9f90b0e72ae0d354c818c12ae8f8f7151574ba9231514dc2952f1251ee3049f89b29623e49a6a9885dd531572a6b784f0e662cb19031354dc58c5bd6951c262a99062a2345231131672fc3dc5b8e70b46b95311eae89f95342c20c3285b91e5fc6998f27e2fd4b1354cd3d)
(k 9 29 0xb78f70f74c4398851232cc4f50b24a2a6898739d640cad8db29e2de40d070e71a28295715f1b641c638f750ca5839c4d51f544a5a5e1ea8b83dc3dcdb5447390713552ca795724a42c57caea8615120e61c5dd430c344cae883a965cc6da6a21639d252ae53cb693d10748c1cc459eeb88b88c393d4cc9a822c733dc4d54b10b4fd5310729e654b69852a61f49293d25c30a354838eb2da58caf97d1ce55d7126a56c7b873a664dc7aa2e05a93357cc89232ba5d5514bc910f513d26683873a6e10748c7a8bf1d636c7b89725e33a9b93310b5d4c3a9e27a40c7b8e722c4cd7d22647c5749988999e3dc2bd772ea2c69e89b9ce17140d1f0e73d5350b8aba5f45a89aa3e3d44cd431235d42c42951325c312aea9ea885a9354944dc30c929ce1a21ad0718e2742fd0b0951d68f8698c719e47d030f544c1ce9e88b88396242d0310334c9287398e24a6d89293d55c40c53cdb1ce7a831d0344c8f1d41627a8b523e24a83873a6634c6d8578e73dc5bcd295b3ac36c47d0344c40caea1627a40ca893353c23e2267aa6a41c52d6322e4148594f5a42dd2f20c63c6197748c5d4b12966650311725c5b99d13d55cc385bae247c40ce72be14b4dd7d14f4144152f13d5a444cb3a7e16a428a7865694998a58db49425c25ccb16a3dc3451f1ce40d35058a2e20e678bf16a2546385fa162dc738f714360c50d570f719e89aba33a8e0f52c60cb2754f06394a2a659a16216438c31172dd3d11732ab68db1474cc2d51f10b5444dc8fa5e2d212a9b9732ce56c8996d22ebe89e9373dc23e97a0a14a2ee85a4a16a1532d50b1963d44e93324a2dcb88e74c43dc25d0b304d7))
(k 9 27 0x26a16a13a898b10bf32a758db10341c3ad6b0b167436d5d51c2ce16261a8e5b420d1f39c2060eb206c2a8e8fa5e19641c53d031b61350a47533c579b634c598cb0fa28c51c6707a3acc68c710a2344a89d13d33c839a206d8bf19ea199d0bf28633883ace2d673a8e2c6978b30e67b88194b64453c53c839065acae99d41407396230449b3a16636c838c74155d10a0ea4a82094a20ac1889ab62745b55104aada8f87bb0a3d41348fb224b49ea560f74acdf861b464ec20d8729e33c654d12ba9880e226e53cf52c434c40d4f4f44f4f713d41d471665b4c8a2e08f8b88836bd3d27e4bc3dd3b0c11f419d4351cc596d2622cd0b1750a30a340c40d3b29a262a58a392b65452d2f0e65a89d873a3e6549796e3d45450516f2a652c7aa2e12d27a678f530a31c3f9912166a82cccf57428c534b521423e5992e0b70e636cb516628cbf07113a2d42e8b723e57823cb518e2fcf7052c4296a9887b882354d097516d2faa887d1314b42dea7a9a414a3853d2d20644caeb0a45c29e4c4ae9c122e9d94d30a51c6aa7a22e7a94a15e28c3a84ba161c45b9826b81062bc9d182166274698af04192a3996a2951f29645c25c698a314d2d4344b71ce2bc45cdb2c43042947a96221447c9369415e30d1f22e8184bcb114a2bc6089d4c428e55c81a3e35c8bb0e12623e2dcb11ce4585a93d1ce45d0b0479624bc598d7082614c893157426a2262cc9b96a2c4d10bf3546b8c13dcf3))
(br 104
(k 9 26 0x2fa7baf24a9031b632c618eb09a4ac3f8bb10b15d254799632561fcb53dc5593f18632c758d326c17655a3e2bc42ca68f715ec68cf0b718e40c578c319612a678db1d62ed3d0af1ee3681d4b51563885bc9596e2165f91f25e45c3f97641c618db0bf34c818fa16e28e6992a19624ceb09531a20caf1313cc2d45d9031d634c0a94311636c8f8ea06b2bc2d51f2ac2dc4d99e588578f70f51842a85792a3ac6391e0af3dc1d4798db18e5fc298710c735447ccf2625a8c315613d3cc47c1ac478530952ac6a847aae34d4715423c51c9a8ea4c59b0bf0f43cc8311f5cc1a636d731733dc36c8f1aa51c679760d626c4a88b0ce1ec3983a9060f4838d525a5b83552f12a44c9694122e41c8285da8636869a7e24c2ec478de58823d170bb0f53d2be4fc8995332a5f41d5312c451c7a8d51548384aa824148f92d29a24c32b1a0f62542ba5d8eb1a6504988c31364fcc68ea3e92e0db18e42c838cf2d48f8c320a614a688f1d66345790a035a2e47c378eb15e41c970af30c658b51031962bc9b0ca2ac2c4950f31350ec658ab07545c4a89b25a5b8684752824c44a89b25a678bc8a0b6a4d4d089aa3e6341eecd88f19e41c8b8c31963ac4b8c22c41e9262f26d48504d6142c5052b418e558cf1762142ec7509a68420a568ab20e31c618bf25c8d)
(br 152
(k 8 20 0x15726a0bf55d1f2f236c2de52d354fcca95f0818f30f35ac73a3e4ed531ae36c958f32ee24c468952e25acaf95355d5d1354dc47cca8db4bc52c204bb2de5744e85d9a636c7d0a19b64bd4f0b516f714aba9e9d8bf14f2c44dd950d75e4ad85aabe39c2d52f0811f42544e97d63435d7f14f276b192b1e67b89d88f13622c4088518f2544686b8c3354ca8ad2fa6786d8932a657c8f83a9ae0751265a9062ac428cb31a23c2ecbe8db2d64e831cd52341565d4498db1965d89d2c42fa4192a3cd0b)
(br 56
(k 9 32 0xc30fa2fc358670ba39c4d92b03e3cc3788507f0fa26c3b90e0ea1d8d309b15c3986b8bf2b40fa6d9ee0752d4828c70726784b84d99e32c638c32bc214930ad27a34c7a84f0b53dc8f8cf20a1cc5785513425c6388b0fa24cab05d92e4089e8b52164a817642d470f64d94d0ba4d43e8390bb2ac408af19e634499aa23c5e48d05a87f1865f47a9052b436c5790318614c4587d09e2ec751360f726c558d72da0e43e8b52044789e94115a5348d30412a5a89e95a0cf2d48b09b1bc35c7f0ab1dc4984d98212a22ccb11e0e65785a90b36c1ccf706709e35cc704a98626c6a8eb11a24c1ae6195633c33cad0c334c2ad8111e15a6583e8859ae638b78cb1861f4478ce4b80ab255955049690a15635c35c4791632c6192f0cb42c798d318b27a57c379ce11e26e6b92b22642c569b630a2d4a98cb2d6204978d533c1bcaf0cf26e3dc698f310239c3e8cb0d335d1707d10aa69764e823ca695d26a19c7b89b1d60d44992b03995e45cbf1963549509540c3f8bb09d124418618c623e6988f9032d433c6b04a96a2ec7b8fa11e50c3e91f30424c3d13529a5049e86b11e50ca79132b642c52c830c1a8e4b9172ba11e818478e70d65785d93f17e6a8578bb32c47c1186b33c0be1bc5788f2ec6791f3dc2d4359e645824cbf2161fc618cb0ee2bc28e8b9071061ec2a8f319642c2e91e10b23c3525e1f415a5d8b50fa7b8cf36cb1)
(br 188
(k 8 24 0xf306b89ba2e1765a8af51c3d4899ee3327387b8af2a659cad95d11631c6ba0e5cd3520a5b4ab8b1a5e0c140c899811355bc4dd431933dc0bf3529a8bea060f4ab8ad4dcba96254cc795b2faa38a1ade66cbf8d711a31ca5a0e15a428a1a0a2eac69732daa08898b1a6e3dcc28d52b6414cf05da8e16a8388d182274a19a535a5bc8296b1ee354c28f553c33d3f0e70bb89e9a9170f64fc4d43d9c51eaa585dcc1a96d68714d515aae96d0c09aeab88d29e30666cb198d1632ee9aa8226a26a4e92a16341d6b4f40c727a3aa824144292f12a5750b0b50bb03d9764583d96228e4a84eb022a6254731812b454d6f26e0c31d4378ab11e1b43047d11632c22cb140c302a38b135a6953d18b4fd352da55c4290b29653d1f)
(k 9 34 0x53c1b655d95342605471822c44a94b276276899a52fa23e34a9d9172b65f56d0b542c4fd0715d4149a89a82d46193a8f92b18253c6790b12a5758506badaa083cc5da6a5dc8588ba7647c26a478d722658cba97723ea38b391f53451c2b55707547c9f96f18156c8992b61c19ed0935216354588c11561b44a88b91e6155d0ad1362556b14722e4ec479130d75354f0bf18f1762c47b91e3ad414f42ea504b59a522e574951ae6b46b58505a881ad652c6b91725e185852825745f8f74d424c2553d34ab68458d6057a825ab3a0422bc5689a0f43e8bb15a41c9592f27e52d711b61bc409a52da1743e9ad2fa574a694111f08315e36c9690315a24c8f8a68d75d53d08f8cece851c8f93ae28a68d70fa2b4be995694b503a9ae1f4ca86a0fa2283a80eaa084a8ba52c8186db5a47c22a7a714b50751ec5f8cb0925f4ce8ca0d6a5a5a8652da5d460c328ba5749797d6140c352d3d1066d43a95d34a24c8183508315a8f8bf0fa9ab520752ba9e95b2fa65451c2b52d5d4af94b13d53497857a6a42c1d49a9bf2061943694b2d68f92b15d27a6748fb82d082545a96b34a575a929a2dad090a27a4b4a994b0ba53cae9a529a6558d11a2822750509587d10b13a3a96a2b42794b2066944d41953d614368bb20a234c698220826cb11821ee568c70618522ec3596b2be6542b51f2861f49d13d044428ca8b12d44fd5311a15a47c2748f96a26c5596b0ad24c2d4f710a2c52d11e53cf5)))))))))))),
(br 92
(br 138
(k 9 28 0xac90714327a7b8839a64e43dd2b27e2567989a8a913e116798eb11e898538ce97e91850cf727e51cce8b313e5f49a9075443cc3f94f24e4e4539311362ccb58b105da8e7b95313e2fc5b84299e4d48283b8bf4bc24c3ba4625e35c79913082ad29885fa7a4e483a56ab8798bb45c49c9a92f2a22624cc9f9632d649ca8a56344215050f7116918b729e1a212b14e98943246c7891a7a56cac9352667588287f0b2838979660b33ccab93916e5f5170b1604678599a657835d691761aebe93e61c3dc8f44c565750d70f74ad571a65446150b0d74fc4c54f1b94cc2ed2f055b0a694be90b2b2828698f76045ac6892f2162deaeb1a25629eaca4612b13ebe9b531a604599513521313dc61933414eb0f749c3ac12b5f5b935257cf727e42ca898119e5d435d1338ac881e97d6741ae8993329e50c918d34d433c6ba7a45d3b0116af94b156a38cf4d4b39952c61ae29eaf94700f5a1604d498f1ae56cb394b2be53d690d720e655634f42bcb19e616933d3b1174e42c426ab499e1164eccc9ae54c9c9b935a5e4b395732a898a38d722e3cc8593b27233cb3afa13b53d5120a19e41d5916722e9184ec85999272af9730b620c558eb1a65ac918b11769588394719e28c358b31e62ec9ca5e818a9959286286be8bc82f8a1b265fc9f854a62235750ba93f2c6dfb5a26abe83d34265573081a5ea8853a5630e5f54704faea2ead88b5392344a889ab224ad3b0b734223c549c934a714a39812fa085b514f1354ecab92719e2dc979a132a4aca39336a420eac8bf16e4acd2947226a5917064c679ad53c5faf26a44295727e61c5b8d72262347b89a9e60c261d8129651c9da720a5a5eacb1a22e1915d479931342544c08711022c5353923029d92b2726a4a394b4f43ccc880d4a8e7597f1ae2a689851ca73cd7317e3221f4bf9a29a8544a394f4d58725e2e6989a107a6557522e6359d0c34151f)
(br 88
(k 8 30 0x4f5032561343086f1561ec8990b08b25c4183693e48c2e84d8fe24c4ac8b11e22e174f30838dac095508fa069c93108f414ae95e18445c45ce72cc25c4f87220e2725796e15e12b344a69551e4478d27584594a1562164b97e0d125c4f857916678458970de4b45f88f9e64ac1e45903b8b32ba33c898f717e8b88b0de2dc830772bc45c838a508b40c599360bf20e42caa8b71e61ac8b24cd3079226414a3034c598430be344678ba2bc2492b2ba4c4898ab0f727c4388f12612e27ca503d0ee19c5797d1a21246f1c41b44d2a204da26369160c48297629c2fc55c5592b0fe4ec2a8a516e29c4ac48cbf34c438538ab17e3b84ac8b3ac2ac6d13b27cf71662769385990b39c1dd1720611640c7389f41c24c699512063ac8388f16e1545387947c7d)
(br 158
(br 133
(br 218
(k 8 21 0x14f0a54d51c14e102548a30f2605470aab893335a6e44ec26c652ea6b42ab1e28e388d1186a397640c81043ae25189324e2d2c98ab13623e598d132a16739c6b83dd712044787916633c9f9521a963d5113b29a1fc478cf17e4fc939070de55c969163665a5ad0b897634c5f8b335a654558e25a82ed69372528dca460ba0d2344a93620e71ae348d30725447996a3723882be8f9476a49992b38a2a4b98a736252826ca916622c9189319447c3047ba2e4cc9188b8b539c2cc438f714ec38afa5624c604b393123e419b1205a1)
(br 82
(k 7 20 0x2cc6b9ce3cc9594711628e4985b2e61732865a493aea30ae2afe0fe2be6789b2568186f18123c5f82d5a947c316c295152429c54d332922fc4791f0de2d28b9816341526b8a722e5ac98981035a067994725669c968bb0b31c5952760e72e6b59230e761c2d4c59875a4999952a67254d)
(k 9 33 0x1764cd5f2048394717f604605b92c6182a78609664fca719e0ca8b8b88a9166478d117e1a129c499860924583084119e6e47b88b15435c7b8eb1a22fc618931e414e739461ce24c838bf48c4ccab0930d79a11945f87b10e23c4d8d310328db915648ca38d12aa0f22e88ba92a9810723e408973024c4bcad66cd71292d6814e6b92b2a45988b0a36e5950bb0e724c599773066b48b854ad60f6918a38870e724cd69d954c0e826c14c8b2a4c28ca2a6a894904588f29e49c838c31ce2666b92b3b2d387b926352e69911a764cd88b8baa12e5cd8509f8f7116d3897262a88c2b5a07b2ec154831e61261e87988a5a495853aaa2e2c29ad6e4684a99467245aca3a924096a0bb2d4678f732a41c5f92b1b926c558e21a72a4678bf1171162cc3795114e24c619761e445c538a90de51c9714926c40c5da5634c8d09706b83f9ce41c6793f1b13042eda123e5388191f2e6644c096905d554959852d4810b511664dad1a265439c5f94612646868956102a48caa46e893b0bf1024fc839330e22ac468d123e33c35cc31461ee758e716725651c7bad654c7981256b1860fc388a32a61d6a3976296544c89732d251dc90de48d4d0810ab93b2d2408e719e3dcbb0a724c9f92d0e2176146b589327e5a97930e4cc29e3428f9021663885d91e3424d9ad27e61c9693b45c25d950bb09b45d03081133544b3ac622e55caf913286534c9867ad649c7993f17e17c2497932aaa8d105f8f73cc790a705f23e1ce968608fe1ee478432625d8ab12e41c6793f0f2548af91f1a230c8189b04b4fd2b0931a12be538b529e45c4789d9752c649cabb1e654559ae11f2fed49c917e49c9f88d2ae124cd94d29e326af9872e62ce5ccaa8e768445d790a934457d3b51c6048194d48d8b)))
(br 64
(k 9 30 0x39d3b51cc79a936213b2b6574cf5fc959732aa06bb5e56d3b5bc998f33261fd7124669cab9a124e12d2767b96f2d669c9f87f24e2cc618cf2668986b835c6525634caf88724e8193f1d630c3f9472ae246ca8899e6c58a729206f25c7383d496ace23ca483cc999232e660b4222c9f94329c5b8a193f136678d086b44c22c25a758cf1e655ca49770de1dc7393b2ecc392316e59822cbb07b33c9f9ae1761763ace71a62dc968f5133524f70f71872fe604b49571aeb386b96e136a1846916aaa2e2e219e39c9195b40c7593f16e22e898f31573dca392b126a988193b1930abaa6b388994f2aa634bb9816a45b8a9a768b94913b5d4a8a3e23e13e8195312628e738f72565250704ec6b99e1ac3fa066845b8eb27e3cc4eca79ee49c8f90714e525ad0f316953c9189da3e61c9987f14e5254d06791723e6b8539d63d447d0705d554ab8608539d6738538d31361e4358a327e7986b86b8a1a665d86b99347c3051709341c698c38d38d72ea1042e96a34e3c820c8b18634d6303d85a91624c4f0ce23c598268f2104550279165d845aaa544cf40d35)
(k 9 26 0x35cbf13e33c29a22c55cbb3dc599354ec6189d8bb3cc4ed2d0933ac3cc0e22aca3aea554b51525e45ba3e2464fc8f8b719e698758a50cf39c3cc7583b9a67b8528d303aca91e622c8d14a0f429461276b884693e3043ccb518648ca70d31131a67b8e707391a3dca71470d33dccf0579d622c359e6ca87584f8831822bcaa94e9a8548458f26b82a48d10e25c4789f05d0a92344b8661845744925a2e23cc8b06f2d40f556cf725a528999ae06529446a760e29a83048d34cbb45c106698eb23e6e4a487593e11729ce71473dc6b89191f4ad0708b2aa51caf9530a909c3186908b2bc4b8d333c7586990730c7913628c308c29471d650cb486781e5472fe58d5f2d2554518d74d46993932a4992b0791267384d8e71ae5d8f310719e2ac958a348c22e22cbb1d6154ae9a10a91e42666b92e65445cf320e1ce5585d9a623c19461d172a25745e43c93934c999950aa678458931a60ca0b4a76ba95b15652c52d6307922d350d739c22d172460ca5d88b9a64e4cf0f36545d52d2d4a48a329422c2ecc38c32e6554af9232a68b9490eb6e445cb8b5a2469391f0c319545cf31171ce9d8618af5bc654d123503)))
(br 168
(k 8 27 0x4bc47c4f8c114626c7a88b40cad867aaa0f22bc9f47c5a8a31a656cb18b70d6998ab91f29c19eaaa924fc52c81a861863d4308d11d656ca189b116524bb16710691897a562fc1bc204a72aa28c5d86116a7382ec57a062d45192d27e29c959ae292292ae9ee25e39c8f93353430c739e61433d53b26217611f25653cbb266408469a229e39c6894611f29cf312b0e70bb3acc396f2ae4fd1f0bb3dd931560812ecc308711e698428499ee5f85d89b33c10e5992d15623c2cd3335c20447c598799eeb983b8922944687917d2b2209491710443dc5304a1024d98517e4b8aa8b7a3e23ebe93f30a2fca9a960aca62ba8d711e2acca88d2fa1f4689851b43dc35c3fabe23c24cbf19e55c3c93f22c4bca493f2664ac2eebe94d22d0711f40d0b)
(br 48
(k 9 23 0x1050e742c2a45f4af9532724fcae87ba264d57325ebc848d1321635d5710b6044cc85a761ce51d2d073b1a8185f8a945c2c6bc839cab9035e4b392b4cc85a0e1352764b51317934c42d3111655c5389733c34c598a71ce2a44e4f70d31ee838699467a88b8d329e58ce295335a22edc99533a16310e4fc5388f4d414a698c38be3dc9fa2e2c6ce8aa91338a6e4d694f2c6c68a393f6542141d1132dd7916741c5e50b10b4c440c838a71ee39c8588136a5f575276179554689031ee7250525a14742d4d47c26619e9aa2629c8290b103554ab91730e51d351ee28eba90b20a8f8c58f54bc216a3a622aa2fc5e5312266142ec1e9353d410a39cbb14e42c978d72aab4a8619d20a47c44d8550dc90cf20610333c5b8d714a8f9231ce0a551c5b8e73d447ca71133dc47d0b6a442c5cc68a3ea5844c9992719c7ba0e0c096351d071812c68f8aeaa62baa5883ace11e1ea4b88b554554eb1460775f49a9752ba2a53108b14624d1309aa264c48f83d5a933a6357d72444d6920c24e57c4ccab9eeaa90705f9eec292f1ce2067a8a3a3e2d2a58a1a629584bd2b13541c4bc83a3e39c42d330e750c98a9a15f3dc44c3c8d326a30c9392f19eab8a523e2d416a6b92f40c7988196629c73829c7bae62fc4598545c22cf54e5a1)
(br 38
(k 9 32 0xa49d527e414e09a97348b9692725aca1afa23438885019d492065ac61d390b227c679c13524157d29e1e4b49070e2689b10fa44c4ec498e719951c3e96f186524978f32b61494ac51d3b0a4a56b486bb32564c0a160f74ed1319e10a1f4548af34252468861a0e51cac9392268f885a66a68a492b22696995105139226c29b926647cbe93b2b2b885a4b995b24e4bc739c9332c89a305214e9c917266604e29b932a4b5b5081a924ac9391f29e5acc89b530a4e47392f2e241cf5040ab247ca394311a1f4799a120ece87386992d42c8191317e25e2fca7a2e2262fd5911752445c429ea2560f2a78d315e3ac42cf712b52453d430c121652481afa21679849a260ee53c4da2e20619e51d173d43304991a4b4414af29245c45c7b9ea13342c8b9593423e84299e4585987b92d2668589f12d22ca48859860f27988583e9ce81875a2e29e678799ea2f83e88b08f97642c7b91710b1ee30c8b8819eaca88b9031f43dd132343c84d8ca94e22c618d72141c892aa8b8ae69a8be0bc688bf14741cce8bbb2a61cb198d1355651f29656c918aaa262ae458f721608522c5483dc8b2463cc931462aa4d88991a216c6a661161e689a7e15547c4584fa0e635430d30792bc73ace0d726a41cdc8f733a6349fa266556915719e48c1e5071474e47385f61444c226aa8793ccc988199e0f2698999ce0f283867ace7a817d1f5240e8898bf9632e235c39d07103554898aaa460d744d0b16314e5c46b90b3cd3315723e52445cf510b41d3f1775a455c17e1e63b91345c558b51263451f09340c2ad232a65253907f17633c49a6abe8698998aa93e8fa0abc8296538d75f48286899e4bc5cce710b26c5989f0da1c45795729e1f531)
(k 8 19 0x1751ee1ee10c4297634c0ee8b95e30440c8396a28c0ee4f8932fa28d130b503396a5247b90727c41ce714f1dc5387ba2e2fa41c85294176819ea13e41531099a2642c4d40ce5da9e554be8d31a22dc578c10da8f83b99e14a388f52cc19e3481ea858eb41d7d214a79262ac4c49a9a20ab41cb50d70f42d45d93117c5f4a30832dc40c7992e17d103214931e635cc285da6a3d4898ca0ab0f6478b712e3686788f9d64f85b85257d26a5a9172d2292988451593dc44d5d294a9)))))))
(br 84
(br 169
(br 104
(k 8 26 0x2be6391f17340cd987f24eaf92f10b33c5f5232965d848c8f45c3dc8b01ec8f22e4143f98e4cc3b88b0c744c830a325420c4791f0f228c4a96219e4d86392e1ee23c7a88712a4cc4d8c72bc09d2bc4da2e22e33cb11162444b89327e6580ee6395b2ec5793312e2464892727e22c9795612647c6386b15626c89a560c61a48b8cf32c3d88b25e50caf11a24c9f91321621c7b89711e2d463a0e0b120c8a8c723e1767b8af94f22e1dc9f91f44c6796e0ab13a8384190a2346390522e4bc4d8bb0cb1dc9f08b2cc13e48d3d26a24ca3863a2612a7b859a562629789709f18e8382ed3d244eb15915f3dcf3)
(br 139
(k 9 34 0x6e4684684296341e8329221145a98d5d4b3981181274af95b2d25cca1a822fad68bea1611e7b91f2c63cd490c6a92ce85fcbaa923dc8596737a674899ad23e968beb4a1674f47abb22928282ee4091f33a7049391329ed78b30a497d6344a85f549275831692fa5b96b0811491147b20a48cd88b5122aa9952e227e3095d36a123020b82a3aea5fcd683d45ccc395f2965dcd0a7a4ed4916748cda99d2d6c686b9411848284f5915741ae1d65ad4912a9e9221eabe9690204112dc4f8915c5890aa9714f5391411ee50cb98f319642c8f99d35a4142462ec8990b2d617659a7a6745ad9113d6d49d835cbb2e63dc4f96e5f58914755414a9ea7228e1c8b2081bb29e8bb1d63cc6595533a5882c9394542ec1ea5d8b322a3dcad90b16233cb996330227aa7858a0e302a189e8ba1991f16b28e42c799772e26347b96318219e56cbb8b32c639c7b9432ae5cd2317347c28ebaa922828281bafa454b492f272b389c94f14f31c48ca790b33c7b8839d61967a8c12fa216bb8be16231c5996b17689823ceb1412ec2edaf22a55c7a8b32dc0cb33d030964e4418738cf2ec51cd71e63ac33cb30b344c2ecc10d729e44c7596e28e858bd8b9923244a583292e44c4e87f2aeb59050bb19ebe823cbb3dc53c918f32b650d1522d79)
(br 69
(k 8 26 0x1231644c44c45c4988478b22cc7593f2569e841ad66758913150d0b06449f99d624d726206ba7ac48ce962162989ee8982c95e19e82824651c85a7ac4a0e2ba4c45a93528e6e4588296842ae6e56b0522d24c49193f37249c81a9e4e9330b11021745782450726235c5920a68432ab227a1ae57ca79764cc5790305939c4c4290d733d39099a8e6949693916e2cca5896a162669585b9d620e938f718935a5a85da862ea9d9311ea29e41d051e6a4826673a622463dc75a562dc165131332ea504a192b2d2939074541262e64fc3196735c81a26206a185d9ce216598819962bc32d3311348c42c899362268a95b0a399e246999432f64fc5b8f753c42d4914727e7a8658770d6a5a8e1ec9989740d3d13342c4688509f13430843a2a24c4e8c10d72dc35cab06b22a35c8322612633cf741c51c9193f27227c5b8af2ae4d4a48cb226988134b116e758898f73cc20e658f741579)
(k 9 29 0x2fa9229217ce08839362cc82b1a4ad332e21ea589b527a4545c5312ce12b4cc765151ea564a49352269c99105920e105890bb08396e3cc859472be4fccb19e2cc1e4bb32653cb395b22a2cc7589e9ce3cc9d19e4bc24d1f1152c65b82ed41086b581064ea822447992f61c44d3f0b71ce2822696b26a47cf726230814d073d441c9b5e4156304799391ce3dc588af19e2b2524b305911441cb709d1ee3048332a4c5332ce1dcc88c8b122482dc9aa26b4816622a5baf226c428f54cc9894325644c248ceb12564b49915744ac5e4a493115506593e52cc597f086a095b23e59c9a92308339c564bc8cf2dc608f70cf42c75a0e13a9581ae29a629ca662f2c8afa23e1916249e8c25647a9694ec44c48864c9586b88f2069d8b762435d3112d26c838c0ac69e96926647cac842d7527623ea692b52441c2197d1931313dca197313656ca78418f28587ba3e3cc4d51305d9ee2f81ee34a261dc6b94b12e4bc7393329228cb75e427689a7e1ce3cc4acd72925986784184791f2ec176418ee10495855a0e7b9390ac99e31d031e626c23d3f1668a8818244f70ee26d1326625c9397527e39c5185d8831368590708f2ac358f32c4b5))))
(br 183
(br 104
(k 9 32 0x6f06f2ec998839961d6578838bb2ac818f510b1228f8f31331ea8b83696611531ca310733c4c48990b18e5048387f05a4e9151e61043989f12e26c3acb119e3783699613a1c84da4614e2c8574b11a44884b89f1941b44b96614e1764d8b10ca2cc368ba1622724b45993a9a8920ba2267b93f4f41e65884e9761625583790728e4e4cf09d2140de678eb21c3125f4a095925e4788512a21c798ba0f61064e92f0c23ac8a8970cf21c4f85d9e60cb2ea3684b8ee47c3589f0b25042e9621173aca712425c2496619e5a842c870f65044b92d13a0ba21c4925e12a274ab2b21e44689f31c3ac48d0725e21c488a323e1221228399e29c8989f1e62cc858919ee1665a8918a393a29c6791f21625cc701c0af48ca492d2264bc9990619c4884797628c4b8a716a2cc3dd0b0ab1766385d89e94719c7b9130f2194598a712a4e44b99e1ee7984893e1c80d224ad24e448cc711333c969590073cd3559c06f48cf71272be31d0b1472ac478af10333c9993f25e45c8f89714e0ab2bc588f741c0a32448a8f50ee4c4ab18e4ac33cbb14e13a58881a2625c4993932c2ec858832cc176578f713d4548f853d3142c538578b228e3c865a2e1761e86acaf1769c93f0f7244eb13522e4149f17c51c51ceb22e25c9f8b31624bc9391f19e29e2bc498af99e1267591f2962acb99050b319e8592f08311e3acb10f729cbb14d1ea4b42355926a5049e9430c74ac590af2c6658615231d63d46594922e9c8758c727c29cf34ec4ec9188508532cb7)
(br 83
(k 8 35 0x83a7a5248f94b0f758c6093f27221c979330cb4f48f92d1021cc8397311e25458a2e3044389727e102488f716e7381dd0751c41c9b0e727c53d0510550c3dd311074ac2ccb522a20e4987392328c2ec9d91f22a15c4994313e52ca38cb31c0b220d3d08f4ec428872922dc498f713d27c48c9da4e14f3dca088aa8e9588ba7e18e27c5da8605da7a455671664fca389f196524a19ce2722be5d93f28624c45c9f2b253495a3e1a920d070478cb2ec51895126414913ac20e919670d649c1e94b18e25c4e92d27e4bcad87b2764c44f8a333c1762666594f1ce8b8f70cb18c4d8cf13e24c518872864c4959ae15b1962cc5893523e4e4a08b545cc292b12b25e5653b12b50cf3)
(br 139
(k 9 33 0x759553524e453c8192d11a31ca58cb524998a79552fe4e45e40d675ace5545e571316165470e64cc6058f18f56c21c6795b27e52c999ae1ae8f86596628e29e5a4ad9b13524ecae9b5504ab9391b9604a5574a598b10e254a487f27e4ccab95f12e5cc4791f1ae5c46a58f2aa27c6248139c2ec715716b4206249a71a9326c688f8be33caa93f5ac2ce51d2316655c5e451d752e262c9398f2d62d6aa8c5abe2eaaba062aa998b3a96ca859c5d5935e5350274d74cc678659765ba7a13d3ac26d733dc4b49fa163cc162c495d2e25ac678b324652c5c56923e59c9f9a10b114f32c8f93b2ba6d5351356742764fd6929648cb99a126a968a395d1ee9c85c4bc8f74f4d093327e4e4675355551304894709b33c11a658de2e28a91f3162666b97d2bc9f94b11e5dc899630fe42c308589ce1d6608b510e25c234918cf2c6638b741c39c4ccf309ea2658c3f94926a52c9993b16327c798659ce0de5997627a8f832caf41c1225d9ae2dc40c5d93b11e6349f8951ce5cc4ecf72c635c3598e0914d413b1ee468b72ed3d2665f42ec9e88116e52c489072c63cd493423287988988999639c9a8b71e65d83cda92c4c8879a3e29e48cf760cf5)
(k 9 30 0x4cc2c820c99a0e4ac28d2323e23ccb1153cc4acbb05d8e7504859232d64d47a94d0f24bc8f90740c1471cebca7a4549793f2566389f92f2567b840ccb16e31c518b317653ccf10313f5e56913527a9c89d88316289841d2327220e25a5d97324e50c9c93109d9ee41c9c96944c9f898a6a9e92f0bb0fe24c839ce4ac39d3323e3cc4c49792d28685828ccf21644c1e48592622617cbb2fa0e727a4d49786698881873ace8f8aa855a0e2ce898678be2fa8183abc831c1acd72ac4f8559e620441c3ccab24c27635ac625651835d0b33c33d0309b1e435c739668a8678f30d20f27396220e39cb72d42aa8591f2063cc96a9210b20e40d3327e24447883b125a50508aa464bcd089ea560b28389ab222469885cd472264bc819572b65ac968591a150c9593f42c164b12923021ce31c75a4e56c9f92f0cb19e24cac8c72aa35c4e92b1d65a4a194941c18e839233dc79a8215e65a0e25c6389f22a1966b8e71073dc598a097605f4f4eb0eb56c32c9ea924e440d132623cc50c91a1622641d3f1411d62ed2f1eabc848d0705996a9588a9d63cc24d1313d5246088395e32c7aaba10b1e60ea3e1153ad051071ae3dc7a93116647c8296e1962ec9c97b13e58cad8e725619e39cb327e3d4ce94320a4c439c8388a98e7591312b0be85873a3e05da1639da920a7b88592b35c1ae535031ea4b4369591625aca490710339c9f92716633cad8f722647d931230a3a06326838f75e417d9109239c6b93123e9a89199b2f64fc9a94310339c8293110713135d0b1ea27c41d130e747c39cc70e728633cf712328295ace1d62ec9596ea789e8e725e1d6838b710748c82841a2a42c1ae29e859ce5ec9693f13e988f509f4ac2cd1316a25a26a6b93609e2bc85883a061e49c91328e2c64686b93e282958838e74fc39c8994626a8f99624e47cf34cc6f))))
(br 197
(br 69
(k 9 32 0x838829ce25c4f8af2d212c989623045192716a2cc5fc8b8cb12e28c598b527e27c738af20e6b90310306132c5887f12653c918b520a196898eb1a21ce9885589f8c283a66143226a38a1a06644a48b316a344af92b26279845caf90525624ca79432ecf704cd072b6588a30912bc9f9431ae4e4558b31764eca48f733c2944ed5705a93e4e440cbb13509d40cd718712ead8679c12b64ec538bb50d170bb5ec35c819952e2206ada66157302306a1a2ed09631712821020b2739493124e51759c4ccbf95729e50c9caee26a8197314650cc7a9e554ae9392ae1ecbd9772c6af8678418bb13628ce7272504b1ad61969f87389f3ac558275493126a4aa93914e2049a8a089d32a4e42ed35135684c78528b2176b58d4962818eb49c2c4578bb0cf164438ab0d250c9c8c2a92a6832c529ae2d43d96b1568984ecd70d64989da5626a35cf70cf16239c958a71ee44c758489968382c97914e2bc29c9310628c1ae898a33dc9c8589d64b4a48e751c2bc2d49d94310732c5999e12c3d93f1063ac7392b18224c32ca71ee44d2304999e27cd12629e82ecf7073b125a4bc93928e5dc918f71034ac5e56306949c6e4bcb829e8939354c451ca09172ce35cf32b21ae21c4789d9563cc9190344c3dc959a209132c7b8af3ac44c6786b9963ac9588141d15)
(br 157
(k 9 27 0xc718e9e91f256304204d716618273826afa56452a164bc5592309f33cb58af13d0b342c898910f729639c4f868a86704ce8b4b6a47cbb2fa27a3d5492464e5170d13cc4f4a7949286304ab8f525624c33d0b40c11345c9c92f24e5d92318229c9f99d1e6a0808335d3d2165ccacb521848991f3b2344be87a941524ce9312729989e94f1491492ece087391a1ed171a22164cc499ee1964f92327227a81861d0b64440d4104094e504b58af13e958859e611f1dc678d711e505130899ee48cab8b325631c7994b15e4e5312742ec274e722e574a09331a240d05131266083344f705da3ec289ca0a4aca089aa2e25627d3d1a91e67a85d89125644c7aa0658853c4f9331ae7b85989333c9592f24e1ae2d9230f747c3983b87b39c26c3dcbb2fa8b86b8cf13481833c41a7a1ae518e71b92ccae9392b2674791893224c48593328656ca58baa82674af9ad26a534ac92f4b42ecf327e214b50e724650c3cd0b3124acc69851ae1ce3dca7aba19e23c8f93f2e2899b920626253c679871967045189b1562ccae9230850ee8587ba2640d5915923e999172820f72ec9a8b319e61ca585d9ce48c574d48a3296204679c131aa39330bb40c574912821b924cd74f453c688c396a4cc8b9414e515)
(br 179
(k 9 30 0x1ae32c8388399e3522567391f272216b488507f40c4e53f10b28e5a52d0478b25896a3d409b4b46595d29e2750b0478859065a9ee4e4b48c11d62bc4f92f1e69887990b644828aa8d088129eb897526a60c529472466353d30221632cda8b132a55c35d8920a634592e626ace89694b47cbe896ad22aa8981fc613d4555916a451dc113d0c13d48a90710a2d55d1551ee53cec8f32269ca2e08f16420ab227a6349794f2063d445d892fa564988f320aa484cc1850539c9a8b588107b4cd1727e1964fc3b98712e534488af2964149a92b49c2667389711e52c9f8cb51c4c495a461ce5a89c94b29253c9a94731c1668b92721c978cf0524814f43397d27e2145792d26a28c978f72b26b89a94b2927983047b9ce25c338739173cc8285d95e1e62bccb18e33d1f1171e61e67593e0d21fc4393916a33c2c8658c24b44f883059244b114725a53c9a97123e48c5253d13d624588f72d27a94e0cf1ae22ea392f0e74cc7590522a215a91e62e6ce9911032669593f15e304134dc92f27e19c9688533a5547990529c32ca38970f621cb492b13e214739631d622a6389b22e2bc9f99118256507292a0852c899764d4a391714e28c1e85902e98e758f511725c48d2b1220bb29cf309d27c33d3f0cb41c25e4f499a3e4e47a94122645ca5858a4607e9586594e25e79863a8e4d44f86594741c31d3f19c4f48f95b0b21ec40c910913ac9889f25622e4d88f94e2cc40c57d172ec45498a0a5784bcbb4b410b20cbb1d648c6791f1332bc4b8f33dcd1)
(br 47
(k 9 25 0x22a2787b102454588e732c6084f9d624c4f4cf1ee1ae85822a92082525330c711e8f899a560c25d9590e72b25a4bc94909340cb515916a184c49792d231c9c8f713e44d310c71761d695895a4618c3049316a28c4acb319e35c28c488870cb19c498b116633c57cd742ca70cb0cb2445d85da262829c891a5e2169f8818cf4cc2ec9f1471133dd2b16619627c4887917631a4e9693acd11732561ce998d710b47c29ccf10b23e7b853a460b129c75a0e1665a9350b520e8189885d9ee4cc818959d62cc4c4cf27227c9a9a22aa674c0927322525410eb16623e65a2ebe84f8d71410cb45c5d8a7a1613e838999ae9e899a8e4bc45d7308b95920d1f096a065a883883a8e4e485a4612722e6b8b10cb33c2d51f24626685a261ae31c5d9173dc45c45cc727249c7b8911172bc2c9732924bc45ca395947c8384e93e7583ac6ba6620e184e718e2825a9232164bd2b1050cf42cab9350b53dcaf92f18e9883acaf16219c4b86306742c598859ae24c274e725a2560d2759822567b8b507b16627cbb0a78cb42ca329c22e2bcbf9034cc4788318e28e8f93929218e958b314128e5d9310c719e41c4892330e4ad0b12328e505151034b45249695f22645c8f89726633c839ee68b521ae28c2cccf13e25620cc70d717628e5549194d2be4bc678e720e309310831766886893e4e8998d110245c4f92313322e344831142cc4ccbb20e48ca70cf2d42ac4ace712626c519232161565aa7e0e747c9592322645c51cb54b414c4d87390b0e735c8b90729c4cd030b325c558833041ce9a895a0a41c39d0b24633c5251726625c42cd73dd93)
(br 190
(k 8 26 0x798454678a6344918f34cc3093513f1ce35c5645da3e85867aba2661dd031233d405247c41a925249f9ea5d41c9c13222142e89f19e58d8d2d2294919b526a6849c9152ba8b86b83b93e4d4b495b1554acae8558c2162758d4b228384cc539692b6838cf22a524a1a8212b11f3450b20635c799331ce23e7b9232d65745254115f17617627a2e2922168f9172065a84c51f16a4e4a095518451c4fd1f10b4c447d392824784785995b28613c8394e4c4c11331052ec2cd1720647c838a39ae20e6586895624e45c4aca73ccaf13113661435c93a0e3dccf0742ec49d0b22a4fc42c6110b27e5988596a216ad9571ae18e2922ccad9e63dca1a2e176818638b54aca08938d720642c759230cb3446a52b41c33)
(k 9 27 0x27a8b89ea9255435d952ba22a988f528241c3ad2b10b48c105130539d658d3306507b1022347b9761488b88592f29c8189b25a3d457853a5641c919ce05391a1dc20c812d65d87b246294968c213645ccf11f3cc15e9995610629cb120629c9993511a9e9731e6414839950d745491820a823d48984d0ab113274488ba91a148b112d2d230827c2915eaa84687a9622c8538e715e31d3132c2ac438bb1e629c5248599e0cf2ecf709a93a5789f09d0da3cc5385913e20cb108548cd113526648c6b90325e2d69591728211a292408a529a40ca08612464ad3d09d344185132cc21c3d8b31e60ba4b8ab13e114418650b32348a95d2820a636898962164c10e710345cad82d89ea5a2144d87714648c4b9271ce5a8931d641c41c8b92d42c274b1023c9d20e8b996216216839174fc1472d53d13d2748399e16235c678e70cb454858f313d3d4958f21ae44c518830c239c6552b2465aca78f31d67b83984e97633c3c8f725e22a5aa660a62665d8eb1e66084c4e70f323c658979ae53c42c7f07f3ac31d0710727c2ec75963286214738f345c2cc79891a7a31c959ea33ca709f1e62467b92b29e1ee9f879a5e1667a85ad1740c42ccf09141cd104188592308647c4f94e6384f9230d26884f8f70b310c758e714c55835cb333c35c558eb1ee4c42c8d10cf10c7991f0fe2446112b12f53c8b8f52262ea5351f0cb14e4f87f2ec184538f70c710645c8f8cf13e3cc45d492624e8858f316627c67891345870cb13e4bc5d91f2ba9983b8a70d72cc6890b4fc352524691171dc558b304f13e29840a2a20c14c6d0b20d23295d282234c106d22e41c738c127e0a4308a513e2442c8a72c439c6b93d20632c51c9f1563dd2d12593))))))
(br 211
(br 138
(k 9 26 0x24c4f92f20e2bc5b8859ce26645cab93f28649c988e729e42ccb27214e20452d172ec42c659462ac2ba27ebc89327250ca748c79883a060cb0733ac55cf71262e657c609e641ca72068f8a088b44c42c3ac7b92729e40c9190b11645cb48ca5045a45a89aaf20a72bd230a7af28b8bc9572d2216988a396a49c53d3b15c234758b8b722dc9d923504176348915753d047c69164a082c91a56c3721786927450457d2325e56cceaf214f42c9391f0de3ac4f9592ba98aea14f1946d06b24e4fca38458b21eec891f342282af8bc96a20498a261262ac858eb41c8f10b28e18e759390f72ec9190310312253cbc93f2c614e7b93111f2d44f80293a4e4aea7a286899a223e23e5d8268112725a53d2f213d14e1793a1ae0e99d1692045d4b49412c635cae8da0f22349f96328207e9e8810d722c4b8ca0d739d31089a726888b8b53ccb329e5994114658c9193f18249c9d9732b60a72ccb98672463045a88b24e42c42c8ba9e5d8b709da063acc705da3e23ea794139c4fc5cd1f3dc47c4988b0b70a4559790da23e379ae206428d4b3a0b535d3103491e104dc86b10b35c599a10af49c9895932c14e4ed1f3cc2ce22c9f991504af868ad628ea78685854e422d5913f29e1ad791020d757cbc8cf2d5131030f735c8295d16e39c6392725e4fc858eb41c7709192f11650d5d2be23e4fc91a7a28e8393913d4cd2b)
(br 158
(br 133
(k 9 28 0x2ead48c0ad61a1134bc8dbae666d670abaf25a88f826af2c984999320613ad0abe18f6855d04d0f730258ccd8c9ae64fd670bb3022fae21635c4ae9937540a70f22b89a20caf8b52ba5e5691a17242ec5a8658409472ec17c931a11969194e0d717c6542cace8b8d20b5574c29175245a45a8612aa4fc6a5753022926a4453924c46a5b516929ee68c08c16c451c999690b353dbf019ac64ac5253f182d18abb2a266c3853d6732a44ca190330e2ac498612660be4cca786623c91891a6234a9a12b51c5983397629e918eb1062927b82f926688f723c8986b12a45c688c1256102538a316222e5990727e14a6796b2465c42cc930bc97606733cd714641c3f89527e23c2048339c20ceb22c6a42694914a1ee55c818451165241ce53957654b48fe1ae6791f27e262a785d9491661847b93f18231d4d16923e53c9fa2e1221a4d1124604a6b5a0d76a4678c7176634658bba6644cc88bba2e2b6e48d4b0222eb496b147344d6a5a1265e458cb4993302b58bc96359c3dc2049997641c5e51724e176b48b49a22c6a4850d79052524d71874ac5251f68447dad6e453d3b0b512357c2ec49cd719e3ac8b12359c48d7918531ad084acb55743dcd11131a261c2f88fa561ae5386b91653c838819d6a3824c8fb1e344758ae94f162a392725a3dc73a7620e29657c57db935c9593f0b528e4799526247c4a8cb25a5284ec6a5472965748145d89)
(k 9 30 0x5cc53ce716e61c9f9572b65c44f94718335c2ed43045cd72ecb59311a25e4a793f1ea89845cbb1d62bc6b0a79133ac5b8b529a22e9da3e05d9ae245412ac5186b84e85797651c20d1f13e2f2a18c88412f26b8244d744d171566582dc689632be2949f87913e758488b24c45a96211f5acad98f32649c7a92d2ae52c738fe1ae49828e8994d35cb189718e55caf8a31262bc9f889a3e6781d6d0a2e35d3909f24c4ec692623d43b84f9ae5ad132ce50c2dca315f3444a81b98218f44c4f98e4fc3f89191733c44d270b73ac738af93b47c48cad9732bc56ca197916e4e49f91f2ae5cca73dc1969da9204f57c4f8cb2d653c7593f19e2e65acb8873a82176bb9230bb2b6758738821669c8c0a7619e898f745c6893117531a4e5494cc1aeafa5608308f2ce2cc9d9764acc71391412d25fc9695712223c409130d65da2e25c2f28b92b0fe4f845c378832be5d9160832465786b0ee4ec2c9132ae27caf88718228c958ab166588b5025c8ba9e52ccb8b52be4acb328623ce715b1ce49ca19132569981bc4ec832e65d9632ae57c28ce708b27cd70a1a8e08b1bcd71664982d45892d0f24e449ab65e459da304091ea18b388e2ea08f22d271ac35c771562ce6384915e4cc59cb193513e6444b95b2ae1cc5a5430bb35c998baa4e658479792868988b86b2921aea08359a25999e10e2e6b3a3e818658610de22c27cb107a44c738591822ac274b70ab35c45c911ee24e08b2c4738b59471bc49881156818f718e67822ccf1ee5a8a485890650c6794e09aaaabc9af286574ad9631795045589509f524bb99b0b21066091316a40c47d4b05953440c39ccb35d3309f1ce9584780524895e658810f63d43c89d18229c558c716e206c492b1ee39ca191348d07))
(br 88
(k 8 27 0x89853c7732e5045a93b1168188faaa20cb993108b27c4b8a716e23e2ece71133cc998eb05da267ba66938be674a58ab0ee4ec5a86f10e48ca09131e651c9695b1ee16a9f89f2064bc20682a3e95822c9592d764ad93312e2bc989691d63cce08f750c3cc50d032b24b41e5551ee4ac989131172dc4d4a73d40ee8990b13e216678f31d62bc4bd0311f26a8b84a9ea68845c3094b27e624ac93523e40c1647709f49c5552b2d26591300faea23c3091720a244958ac89325e51c5592712e23c20cc116e27d5526a5a4eb0cb42c156758d13dc1220de1cd3332c9794323e1e48989d11e122558f72166789584d1690b5164679595544f8a553507)
(br 78
(k 8 31 0x44c4ec5588313e234bb10a33c3c86930a5ac8f9910f6205131dc089430459e639c7b9ea13b40c4513341453d310b342c1845b86798e8388391f1ee4ec6590b262a48a09051a922c28e3dcbb266a4899a0e20a41c9f98725ac486b86b42c53d1f16b10b554839413927049c88318442d314ac55420e53c97b52a08b328647cc29311ea20860d7917553c4d55703a70416617cf527216635853c0a4f56a4770f550c4fca19057055519729ea0832d791ae838aa83cd553d435d0727255c110f529e96835cf529e41c818f75241ae5b8658f63cc7a90b2546a439cf522641c204d71e61eac48aaa72312228828b88f8b30638eb47c31c5b12e859232724bc2ec859ee1d61dd1705e2663dcf510527c6789989f2166b852cf53cc31d0729c2ec32d0b2aa4fc9193108fa069593312b3ac47cf312b49c4ac790da10e42ccf0b99764ac79a2614e4189706711f2ecf713e14140caf0af41cd1)
(br 48
(k 8 22 0xd49a25d9c911639cb8a9a5ac4b4a720a26a8b95d18923e4bd2b12b21629c9789118e83897ad23d44ac216639033448b8b194e0524592d1e62567b8aa92b23e5da8e19e64543143352dc8999132064149790718e2ba98831d553dc41cb70cb22655481ad21ea226a787aa861e68f95d0f75549883ca0e9a8488f34fc24c53c7719e16e8393516740c8297d1ce50d415e445c5e473845a0610431cf51131a2aaa6a504c488bafa4ac4b931113534ae8a70bb415390a694744c979b914133c9f895a6650c44cd12ba4e4505891555e445c819ea29e3f86450b19e50c7994e4cc968f308645cdc9ad2fa5ecbcb524e49d831d871e4b38819335d48293f3128f8678a724e42c818f518e47c9f89141d8d11711347ca194d30a4bc9194f07940c4cd0b1ce4fc2ac2447392683847d55286968858e70e719d312764acb5)
(k 9 26 0x2b26149c90710b12318544cd11854ac107614d122c48db512f11a565b132a4cd4d1d550447d9d08d32211a15e8384123e3d41cb52044b4aaa11a23e818a7a2e11a3dcf52b211a83a920cb1bc538a097614e8b8659a223e33c47cf714e04e85afa0de398c192b14e2d28589614853a3e7bab622caf96b35258d7d11e6d4dc94f32a5a4ac97128223e45d2d15511e89845b0a1ae838ba11f0ba6d4ce92b1ce818cf22629c918a4a1633a83b121820a3344c70c732c858b33123c8688a708f31c3c8524a71ce3cc9c88f15e6546555533a4683448d12623c678d7194554c11a932cb88d214e14e29299a565aca19951ea29247d172e2564b486b8d4a2e899020ee53ca38b3a6a18e1d66090b19e2ad071070ca20cb196a2aa63c81b2a26647ca79051032ecc984f89129d590838eb4ccb70770be53c42d9d10a2dc24c65a0e0f7216ba95727e4e44d4cf59d1314f063a165384526a9885d85d87b91e2543f8d71668b9071732aa5f51f13324c27ca716e7a88b90b22640c8387912e15e6584b9662ac4a88190b0b22ec4b98e20e4f84f94610b24440d0713e4fc7b93112a25ccf1132dcd1041a0e31c738f325e1ea8b88b863a0e35cf70bb40c4cc8999e0f717c97a3e27e4bd8503dd1325e4fcc38b520e4cc6791f33a23ed78c1aaa5f547166306b987b85d93e21c678d615e40c5997d5053514320e0d717d5526a21ca713320e8589cb120ee3453113579))))))
(br 190
(br 131
(k 8 24 0x2c641416e998a723e23ca18c116222a47d0316a29a6393e4d49184f8b726a48cf713f42d3320a52c8f91510e58c4d91718248c8588f14e5dc5a88a98e4d47b8ce1962824f93360409d27cab09199658a8e45c468e708b304af28657c47865a2a42c304a70b10cb2bcb70b116e7b8b50f731c4cd1f1554d4830cb246033a8224c5388b2f6a39430954ccaf13631c7b95b216266b199e196206a398f14730a645151334fcae94d25657c32ce728622a608b523e2b64cc9f96737250cbca6a266558f709742cd709f0cb33c4a84f96e10457cd714b42c40c65a9248d27)
(k 9 28 0x1462ed2313e32c9f84d57311e574ad8c713a29c75a4e26a7983dd2326c679490671163444e81bcbb3dc176739060fe7995b0e732c29ca4a4e1e69fa160a48614cc26d5d18e33c3ba1613339cba8f729233c4f94d2d49f842d7332c2ac3050b3cc9a9ae2161842bd332ae27649c61c688bb184b18a4a7e26657abe2dc4e5050d714e2669f8459314144ccaf0e75045b88598e2c66893a1ae2bc639ee2d427457c9995d0da858f316e40c0e724e988cb14e8295b2bca099d1a25884cd031a24f8615572860af4c45c55f2ae615470f352c9f9394552b22e1662fe30e658bb20a554a685a97942d85016253a1655ca59396a4829893725252b1ee216b989a90b3ac5e412b2ec5a94b42c3ad7315e3dc5894326a2628a97929cc49395ac17d031a91351e6b998909d524a197945c1ae8a92b1ee40c7994922e33d3312b19c32cbb10e1bca593f0a73ac67a162aa2c8911555e41bcf32664e44b89f15e4d41bc5cc999e67044689c99e17c658d09752b652c818c6a6633ce0b024fc9d90b45c2ecb1098af22444fa0a22e3ccf713928e40d1516e68a3e14940c5384ccad84d4cb2ae185031ae8b9762ac2cc5d98214e9f88b8a74ec3ccd116e24e35cc714939c1435e45baaa9189da5604eaaa40da947c47c931472064ac6bad226a5e4f706157447d591624c4f5))
(br 188
(k 9 24 0x4d513065a6a2ba9196916a29cabace2269f899b2a414d698919d5c42c6a7881883a6a29ec4ace2ce99801d4763c58d7118f55c59d9510327e6555f0cb41451d550eb2267b889865acead8ca8a7aeac6a821ee35c28e65ace5749f8a0aae55449a7226abb8b3889a6a4e4caa6228e798f71ae39c6398d30a5d4b894f26655c53ace18e9c89aa066b4c49952627a86b83ad332ce1968190b0cf3dc7a97741c5753114f2864c5150cb1332066791718220e758a098e19e8a867a460bb48c858d71d64cc6791726a7b89c8c73d51317c13533d031473ac538b31ce3cc5d855d133dc85883a4603b9ee304cd8b116a2554119e684d695b216ba85187b89618533065414c289aaba26a40c7b9232ae5d4999ea17645c758b329e3445a91512e4145393f2be33c738af4e46549aa624588983455f3222264ccb88eb5545cd931354fc5f2c63ccad9570a3a72c289ab5a674c698918f4145a9752164c51f10713f10722ea38e714e65853a4622e9c95719e1752bab99672b64d4578e714e45c8a9ee2aa5cd1f083a6648d051054c412a9a8ab2f629c9f8cb1462cc6b8e72ae4c48f9753d4b7)
(br 156
(k 7 20 0x1332825ec5395d1d65a47394f14150cb8889a5607b90689a764c42ecf31832663dd351031e68f86894327a5749f9ad28e104c693b113624b8a2e2565cc9d98728240ca198122e51cc2a0a14720a685d926a48c9991338245ca19410d16a498a2a266574f5)
(br 212
(br 152
(k 7 18 0x9e93b1ae12b266738b32ae378b89e644c4555d10528c7a92d1752e26449e84d0c22d4ca92d2ae574738f353445444cd14d45749ea460ca574659ce31e6b9132b631e9d8f306751c2aa3cd5f4ac608651a44ed1514a0292049d1ab276574c790a0d72ea9e9694b42765a8a793a2944292d47d0b)
(k 9 29 0x30a8214e44c8f90b32a0c29988fafe2aaba93a282c495d08293a48c8995d61444c8190b20ad08a38a3a3e53cc4a2e20e4ccb505aa060bdabeb385f14f1669384942c1bc859d629e8981a4b54ec326362ba8d26353317524e2dc5794f14a63ce29ad26a2ee59c5bae265451d8d2766451712b0abaeaaf8b330a2bea791f322635d514d095a9a34a461930c2ba87b256714c689d147654329ad4b458c658af2e24ec9aaba09aa0a7a2464d45a4b199312a244ab88faea25640d6732a16aa69234f412a244b4ace0a82e91729c09ab8a661ae4ec9a94d26656ca38af31aae806f44cd711e309472462bc81a8205d342ba8b49ae2452d195133134b1b425cc9aaae4142dcc9891246a08b4a9e13a2c57109f29e95845ca0aae4d4b490b40c45ca78b111e48c3595d12a50448933054578655574b40c2a09336342e2a793312d2d4a089112aa6842d5724e58c4893325a8f8c6b6223e5dcdc92729e41575554103246c49330d656c5a57128253457c6b8e725a48c3c8b515e5045589a9e81519426ab89952766243298d2d2254ae9411e648c858a78d744cb30da0f30ca1b47ba2e47c47ca709d4cc599ea148a3853a6a624ba91726615d1a459d694f40d2aea462ce5cd1f04127a599050aeb222454145411550591302624c290526a3128f8ae8ba94d5c4c4889a825882c5173d42ce254f71264cc31c108a316221c9a89f14a4182ed3b3ac5549693b15e4cc5399e25a1e4b70530bb29c5052b39c25445c8f1132d445d67256e983d48b92a598a38af8a562455d913021ce45d551552cc96a3e15d2b6c08aeaae51c2957509a22e7a94d043832926af8d20a34ecb71754b4d74f45911f0c4a3ea391709db22898535132465753509aa8e838c0a662aaa089d93318f276a0a2a1ee47c839893d4d1))
(k 9 27 0x691a11231a451d751060caeca1641c1a234a265c448d9114f6e53d127454b18f30ba83446922ab38b32e264424c9189a9e89ea2655c9f9634ec2461649fa163446551513b2e248cb18f313b1cea689d15765453ca693f2ae2751f1a40b50c2a689d34a34baa2160a8854c40b3a7adc97131a3cc9f9475d5411710d24ecdc89120e504c6a0a2767a99d17505889a2940a885534d089d22a4158515f1ea44cdc9771d62cc5b8a3a465044e8bd9915c45d51527e28e9d8f30b993b24655c9f9872829e9911ae2147991f56cd296332a414cea2e2463b2bb8eca9e47cd091316228e988f51e61b4b1853a9a2752d0ab848d1729e505471029e98d2fe3d47984d2e2274829072c657d81171034ae214e9db12858d227d870f2604dca7a6543dc858af0f249c429075748b82ed712625298525a15d25a6743688532a58cb391545da10615342862ba29d3d22a1e49fb2251d3510b32a4b49a885226ec829ea39752ba4b457a625344b5a10f221555089a625548ab820b119e4a820e58a8e33d552be4f41e64aa2e06920e20d470528582e8694ec24c7996a1241ac4d0f72dc28e588da1944291534424e988f520e44c4f498a9e0c2688a527419e06b44c9d1843444d07242c344851354544149a8da2d44f46914a1e42110332224caf868a0e674c28f522a05d256c497116635c32a7a2045355d2860ca52b1a13a16e36a82b4933)))))))))
(br 156
(br 137
(br 36
(k 7 23 0x1030f259b5220c7b8f31ae14455469116044614d11221a24f859a7a4e85b90a2fc574a094a1ee2c8a695d3161d4d08d70b24f448d172665041bc8f88313eaa8a68d25d84cc6888d17e27c4dafa664c48694c44f4eb0cf29e4cc598cb17e3cc818d31224f48b941131554b1)
(br 44
(k 8 21 0x5891f0ae4ec469a61b49384f4790a345c379666987710a17e5a85a92629e368cb33c0c2bc88727a1a48b89135c22cf31d60f526655c488d319e1dc8b91f2fcf70678f71dc498671ae31c4288d0932ccbb0d31620f53dc9d93d1a62cca30ee1a45d8519d62d4b707a93b3dc4f4504f533c268aaa3e1268a859976565c10832962546187527a3cc4d5170b116abe94103e8a307d244b10ea1942a8b50b11b428cf35e422ebc93d17e35c7b93b4cc7a8a084d2144f48d27c54c5e5230532822142ccbf5e41884aa4654c9d8c22824ccb1256be8c6b727642e258a6a0bf16640c5b89f2a66348f8c71e620d793d415d5e58b7042c54d0b522e9e94a16a12322c368f32b632c9eaba6dc619334c40fe5d88b10a234678c330e2dc8185b8cf17e3cc7594631cd1)
(br 52
(k 7 22 0x4e96e13a5cc4297613a8f9625fa2e704999151ea2344784109d3dc4d8c734c61809548d5d0da2144689113a4ccf72ac3dd310772d42fa7b93329e9d899869a2e6789d8cb12a4ac32d3d09d4c4ab89e9266b85d89d3cc24c589d60bb1864cc9d19e4f420c6b96a2c503)
(k 9 43 0x14745c8f8d114635cd88c717633c7b91537a694c698538a2dcd685d2fa1444eaf21d4214951596e45f5312d25549e81eebcaba454c695929a5a49597d2aa4f42e89d0ea075a109d0d4215a90ca1852ba55c5d94f27e694c69550f72745a8b323e1a61ee4291f0b745c5d84a9622d459afabc8a098e16a6893b35a5346d5351556e46102744ab0a53c3785510a574d0a9a564074b1282554529690c43dc13e4e90314633cb11260745353b1554c49e97d3521943a88513404e976588550d62fc4d19630c798d71d623c3089526224442842aba36814730a694612965cc9fa6a6b4d087ba4647c3a8b70a08c252830aaa4f479af22149d98d2b27a82a635cbf84899e3dc638b54d44a8a337a09abe87ab4a2dc3a8beb1a6b424458ababc93d2aa4ec188a0b72534614368753423d4aa97d56440d6910a088d093135a4d4be87b0ba1f4d89153321d42686d282554254852b22d4410f70679064f5031d64ccae84d4819170ae1b4758cb09aa06588a32463dc5f8750bf22c2d48509196a6389a09a48c655e4468a512213628c950bf19e3cc2c4eb0c434c528c70f32ccac9712ba2664285b9d61a65f89e89d9ee4545989da065186389a10324c4289b16e5745296a2089e93b13a3cc819336e42549195d24e13ea398911a54c488751264ec9e83a9ee3ccf51e40eadc86b84e9a629e1dc5f8ab16a678c209d5e4510cf344754410da1344cc52c6b99e1d422e3aa3e22c3684cd3522e4f44d9471162441d48a94635d0307a99e9188b9a23c84f91f3cc7584888f0d726253c679171e63ac2887b13e1e46892a134f709122e53cae9d51a227c5e4512624cc2084d2ec29))))
(br 36
(k 8 29 0xe749c7b94916e30a5f4818b118d4ccb795d0ba48c2c86122a828aa9d6206798a71054c4ac93517d51c5280bb95e3c8690c21dc6b8c7274555c10ea164688cf22a818eb2763dc738a726229a58a3e0cb1ce162274a3a4653c698c740c758a69a247c7b8a74f430e162b394b624a99551ae16b13651cb49812ee2cc9d6a55520633c61812d552745f45d0292dcd68b113b614d088347c2fa1491a48c0a5d913d246208aa9691a2e08be90a1f48a8c29811866846594f2ee3ad3517d302524b393b11626c4696950c2445914a0eaae9052828b86249113a4d4f5)
(br 129
(k 9 30 0xbb1ce1862867392b3164cc3cd570aa96916a349711d68b8b19790e455ca388214d274d88b30ea1fcd68a52ba2aa20923123166679b909d382c484a962604b4a4e14d49c2c8f312654ca39a29e92f0302b894b2d227462d7945cb198724e9e89ea9a24c688cf2aa4cc9795b2824ecac93553c6d44d4939812b62b259c9e9932e2c5b0a45caf8a69a266430a1f442b5223433cd10220a48b9810b24f4d0aaa30651c1b530a4e96b12a9a8afa8e194ab8be294d68b131a4f4b39891a2bc8bc88529a6645343125daf220c42841162348d11b529a55436985166564b98b20e82759927a51cc58ea29a29ebc9353826a46995930ed38c5a9626a5ac30a45c7730e34d4716357c6597b3064cc45d4324e2aa5ac326a398d2ae5add711a5fccf93316349c589435cc3454b05a8ee634a5967266a6852d171946a4c28d165c1dcafae21170ee3ac79af2c59810b55645552b5f51f0590a38528b24bc598c74d4aaaf2104244d127a13a0752449518622c2693d0822145288d2bc55426a47cb335a244b39471ae29e22caf5e453d590ea4ecc48938b34f4b48f21ae4ec4292711a4bc4888b19e53cb495d0b226c693d42bc9989b16613d0695f51f45ca98e71554bc5352b13341447d4327625e7a88b9a2a48c088f94761433c5f53c9e99312622eab8e70ea22ca588baa626c829235e447d892b62864f5c12762ceac9412d213d2b261cc08e71164149193b6144d969282d484d5795f4c688b93d29e5a4a09a22b2468564be8751a28f8824ad15)
(k 9 28 0x598eb1a913a244588d30b74ec274bb2ae0d2a49ee13a6b8bea2a344aa88511a7b94d342274684c71762cc659272d6266758d70f714e1dc638b329632c6b96b5e48a8254c49794154f18657468a6209f1ce33c4e9621cebc81dceb3443488d31a8f851d1f26a5a813a91b429e84f52323e2564f58509d4d4c69413cc5aca39231d66243cc604a79ce3022744fd4f32d790e716432c51c50d230de79971035d791ee31c692e2c086ba9e34c2cce702c4952ee2ec6388d1a4eb2bc2bc33ccb2fe2465dd791ce1c849c15eaa92a32da1312574410af93551caa8c716e25c4288d2d66b4e09a13122745cd7d1330b13cc58d7b29e30c658a3a9610a53c588bb0ca31c3b88d3ac4cc798d70fa20ca197b14f32c5f8679621d6a58bb09d1dc5f46d1a44ccb75e40c4e082ed7d274411354ed1f0618bf5f430a14e3489d19e31c99953254e2a7a2dc828b352430c2e2162939e69e94f1854ec3b879a4634cb51631763dcc092729e4ec578c70538bb27a52c3e8b147c9d89b10a2cc469d609127abc97d1962dc6393b164978cf28268a2e0bbace2145b9430be2c4a7af2704209490578b26d4a99232ae6a4b49494f45255d282528f5))))
(br 82
(br 36
(k 8 36 0x6b41c959851ea40b9a0842a808ac28e76853d00a0d72ec578a75045983311a0444285d46b1942743913b1f42e8bf52422c838d314e4ac758e71e62dc6391f1666b4c28b23dc1c55748f92f34a4cc598d307d534328850ba4b4558bf524ca97d3321650b04a2c46a43e9410ba234428bf0f23d4ae858b821942c41104a0fa1c9a156414d1f4838b734233c9a97d204e283d0421643792d10a6548b9410220944106f27a45c31cf5322204a08e22929882fc588f2214a09310fa898a7b6a0834f42c90320e6640888b14e5048f8f5035d413429ea921941c4ba9172823eb1a0e709e976458f314e1754f50b0ba2ce32a924c4ca87d10a44c128792d2c48978410ba96b1eac486f2a648d3d25a044cc853afa4cc9894d26a654a08b12b2a8861)
(br 44
(k 9 29 0xa487d0699628387114631c524b51470b547ca48c740c44cf70baa92704b99852863d4958f73525f4cc87d23e44d8d07b8f511620d1326641c968f20e21288110a184da845cf52fa2145a8e72ae40ca387b94926aa087aab62262b258a7e27a22ca38bb2b6044be94107221445d491133dccf10311744c2d54913d2c4524cb2b620639cab8bf16e3ac6b8f753d3325e16b6e53d3263c96f1d62b28989e92628ebe83ca96054089d53022143d47b8c70e4a089197652543079226564564b110a2ec25040c794d4162b9a2e52c7388ba5e8f8a70819621c4468932de0f44294b2260910f51e4b132c7b88f08b2dc116ac8ee35c4d4b517e31d070d70933cc9a8c216298af211f20e28c4584596653c6388997635d5919f4f4a39d510a604c88aca924b428e5884a664255310498f22146b8c70e2a685a9024ac4f46136a8589e8bb25616a858010b50641e65a8ca154498f714e27a8f9b132a174a088d0f50f55047992d27e39c9192b13d1ae858f732a47c910fa724128610f35e448c9393f2765c49594d1e498855d3d23e40c5d9272967543e92b262534a393b2823d51310a6d589)
(k 9 29 0x2fc2265f93e0f65788b0cb0cb2bc4da2e2b22fcf30f310334c6796619e47cad94f35258c4e92f29648c9db2216645c5f8971462bc14d7d1795a49d8679164188b8a19030b544c939634f44d53f0fa54c2d55906793ea79070b547c9989e8e644c4987d16a47cf30aea2e39cd4a6a1d6a7879ab248c2ba16e7ba6a55c918e71e6b19510ae93e8387b8c22e62a6798b48f31d68b89aac613673879a4631d0316f4fc33c41cb70cb2fc9708baba25c9f8c729e41cbe9231134cd0b5e5b906788b96220c27aae91709e25cbe8392965f8658ca14c5aaf2204459221b913d42c97af227a42c938b545ca69ae2fa958388308b72a228c3d8af256ae90a27a3cc65859a2616a679471ae2144987d1173d42d559122188ac8f516e22c99883aa245ca692b66427a8989ea465f4ad94b1ea47cb197113d51c3e95962416a3d4b89630c62049a8f32744186f04a5744100beb4a160be7b89305f2c427a5a8661629d8e2322cc8cf23e2dca89331166252d)))
(br 60
(br 188
(br 137
(k 8 16 0x1ea2e69993e54c598a31ae564858c732c8f88f8429962cc4f85fa2e52cb98f51ae9f88f8f722e48cf31230d74cd1508b9ea1ea7990b1152965bc2ea3e0b13d54707722c3d4691571e65cc2cd2324c45c59ae20eb2444f8f332c2aea996e9e86986b966818685552065756911f1ea23e2968189533c6885a98e09b40cc306791517c2c43341c798699ee1625f88a9161162c4b98eb1ee3cc9311f2dc34cae8b31462746391f22a33c2c445a0630c688f332d35)
(k 9 29 0x18b32c33d4f2bc4d8c329655c554b31355646b8c1146544638d317e4fc28ca193f3cc73839c2c4a78d30ea52c498c116a28d4713e0e732620ca89670ea6554f50d031433ccbb87997e55c27d3f14735c31ceb16e09f32c40cd315528e5dccf2ba296608ab98631c6b8d583f98b12317b51c58a9e61cb48a799e818e72ae206ae9770cb1353d4bb9e62066b8aa9232ba34cab8f31623995e07b1a654ca59772c432cf31aec98608d32fc2fe4e8d71a23cd150cf18207985d10655ccb2c4af1861224a8d722a31c5f9160953acb745c12a25cbf0e72cc1062ccbbad61a47399e45c638d70de0b11a54742d3d1032d656c6394f1a63cc73a5e0954f48b8b71ae2c44292f2b67b9051552b2454af2e64146794b1591593acb34bca98b531e2fc658819a624c7b8d70d13ccbe8b7059a0a73858d3316e8b845d534fc2fc4a89f8972cd0b19312e45c82a8e10b12eb58a98b9b16a38498e617140d5514f16aa58859ce1e68a88bade19669ca38de2dd3d0a78eb33a1846987b0d2818819512de4545985799e1664f8598ee4e80be8b93a24cc70c72fe54c7d0b3344738f7065aa2344b115116260858c5ccb140c8a8f71e6c98bf03585f40c2d95126639c3dcf32d42e61a24ea2a5f5670e72dd3547c48c698c129651c488972661471634f49a96a39c2bc73a6635d031232dc10a618b71ee4cc739d625e48c3ba0a0fa2066198d0c239cb192328e65853c2bc488578ea20ca5aaa35cbf863ac64ea2e22a15e678f51ce32c758971ee4584d97e01c49133c4f8cb27e1cc25e819692a24e9152bc27c3a91525ca587d10a19e638f717e2dcd10e742c27432c9f2342fc608b715e09b52cd31d60eb52c9f0be9ce1592b69991f28645c4984d9822e6c98679a613ebea6a48c48d6325e8183889f1a640c972c507))
(br 44
(k 7 25 0x89847cb3a0656c3ac932863cc7b8812ba22c6892321628ca397e13e679272163cc27ccb1ae30c33c6188b1ae598d10f73ac6386996e13b3dc6390324e32ca309f2042c4f544c4bc6790ac28588a392f1862fc6b8b71ee4ec698c71ce8f858aba26aa58f50b12066088124e2159d04f97344d5511a2264a90509188308a50c6888f17e11e609550fa19e40cd32c46b8c3102574128578ea3d46388d12a21507)
(br 104
(k 8 35 0x5989533c42c6393a4bc4552b1ea22a2550717e1267985187324e1a49d89d09b31c838971d63d4579ee13a13b3dc8196a3e85196e12e45c4d88391712e26c519d619e858931133dc27c7d1e62cc4ac898af2fc28cb72c433c44d0b2143dc3a8b319e468b5a0653cae8f52fa17c3b88712e27c6388b11e1ec5f89b1963ac9d95e2dc3e88511a2cc518b51ee42cc28ad88f9d61eca589b1964d49d91321617b10649c9da0644cb314627c7b93a33a3d4aa9033cc20ca38bf1ee19e838971662dc75849a3e3cc44c7593e58833a57a3e31ca587b11624c4d8b31462dc5f8cb1ee2069d92326a42c798b554559)
(br 143
(k 9 32 0x658de6a44f96a2145b8cb1d616a16a3896250c4685a922082608678b741d4f12a266e085a9070ee5782765a8c112a2aa1dcb115e45444cb753ca897d0b741d970c28818e721649c3bb521aea8a9e70431d071d63cd7304ba9e3288990709542c6397e0ca2aad4820a4f8e219e5988390624c2095353c2d4750b57042dc770cb6542d4f376c0e22fc8a90727c428c708220e5788d0b524c4cc9712a0d8588b512a0e229e9d8eb31a52c8293e5fc196a7a8e10453c9d8ea0d4a9e2bc609666bb7e2764bc9a97f0b3a1616a9a8d48ea5f482aaa3cdb104e8822d45bc770b50ee8a83e8b50ea4159903b8e25897d0a796aa9829669da92a62344a8c116aa78af0bc3286a44a8fa2d4bf0dc2c42d48f10a1043b8d493a1b4408c714f1f42c49712a2282bc274c72d44a8388378b5104799661665882554f13a1dc4504996a2c4276859663ac79ae616a328d4a0ed182bc32d0318e16aa588583aa9e25c658eb1a64ec5b96629ec293a0e23e8e0b42166588cc9335446651514c10b274b79272961ec4f96a19e32c638c110b2d44aa9e29e2d4af04f96a1ce0825a9511622161496616a63ae619e2bc41a0e07142c8a97e09f2d43e9071152fc2bcc712e25434cc11142065a89992a2fc11a1c4c2b3223c14966166588a6c38b784f94b12642c828e213333c32d0716224c5b8f75542cd7f0608de75881ac613b24c4b89d12a1dc659e6b587986ba067a82ea97935081a5e2dc8985992727e34d0b26aaa82cd272062bc5b82961441c978d325a3ac20d0b2264d44b0af20e4888293e3cc2ccf52741d5a1035c416a5150ee0e25f84a871304c3)
(k 9 28 0x6d55f2c6544ab94b093b6a45cb794b65cc2889a6a70420427d171e632c5f8af2c6c5835d0b53449da34549e8d7206684be8f720a5341629ea162c65f89d89f49cca9510b54b5670d71170aeb42a39270b54d53d56c3cc5fad608f4d57316624ece87d0342b594745d3d07b93e9a8a390b40c26a8ba5a415550b188b8a6a7639cb7a8e5ac6d55508162c5c5ad4f4ce92d32a4154f25e28e1eaa5858a0656c2c4a3a9e1f46b96309549ca89050c34bc44c36a2a3dc2c50b41c534aa93d32a4b45ad8f11530c53c2c55525a2749385190225e5b93b1150f7684d70b72cc574f5316da94b0a7a1627c608b71623dc7a95f2761ee9694b1474f56f15d1eabea560818d327c2e95b06188f0ee6789d25a4bc459065a827ccf2543e89e96628e4688a88a96a798679ae1664988aa5613a18e21d2b2265f442843a0e8585786993e3cc468eb0fa39c498973dc19c45c9d3d413e5a84909733c454af2fc4f4c10bf0cb11611c359061067384587a19c1827396633c2cc970b30fa4e88f0470972cc2cd0311e2babe8933cc57445c678eb0ee39c47a063cc978f712f674aa90504d19e3dd0708b3d4598698fa2568a93e588e207133c6b8c10ea09d99ea789a9ee6845cd2312358c3dd271ae1ee7983dd2d1ae49c5f896b4251c1c4cb0bf2c481aaa1ee162388f33d48a8489030b713e2d5472d6574d086ba4e3cc2753515d29e2d4f709d9ae40c758d324e32c5b88d1222fc608b13728ab0a8995120a1d630c4fc3399622c1d43893e2fc7b84b9ea13a4288d0bf2442443a8931ea30c209a65746382fc71304162659150731d6b588f1ae50c28e658c11ae31d031a612aae832c9d09d2549f9431160823a8930ee4545f88f30caf41d59)))))
(br 52
(br 138
(k 9 32 0x4ed2b1311ae32ca59575fc51cc788114e2bc388d70b142c75a8e32c9394b35a30c828d31ae5749788d13a31cab831eb8a169d8ca9a29898d206a7889a6a226bc8a98a992f0e716a959352766354712b52cda8a5af245c10b4c497b2a58cc6a9eb98958b112f0f721623c4289d2263cd474c44ecb8aae29e46855d9529ea9898af228e9a917206b389783dc5894b10ab897d1969897926a27632d270f72fa468989e645c81ab616a1ee25e7585a9269888131a44c07ba5659c898c31029da62be8af9e6162d0897af24d48b90350c2dc1ae59ca7853c9d6d45fd6f0a4c48c49a2a38932d60e2a189db162262c4b995729650c5784ea56256d69271e69889d91a038a8629e3cc5aacea396b06b62c274d71a92345ba2e0bb2744788d09d29c811175e41e68b8c32de57415cb50b120c45d5f15e5e468a6a9e83cc1dc3894f12611c319132744188996a624bca7a1b41c52b25e0a74f4c709d35c4f543038a563e85a90228e23ca188123468b0a1431c41dc5a8458e29e92f0d716e30c698f714e24d5d0775e4318bc8da0cb4d4c71a96741c48508f34442d6310223507)
(br 164
(br 78
(k 9 26 0xa993b4f4819750f5266be9ae3dc698be9d61a149d5505ba665dc9ea0e8b88b9a120e1d4379ce1764ec9ead611f4b49d9432664f56338a24c1752c65d85f5074cc9689db123ac59c478ba9ae62c5b8cb27629d3d45c5589f9a60d745d1f38a2064ece71eea3835c659074f49994313b1763acaf8b55f439cf70bea2e54c3ea3e1d449b724c44eca79534ac1f49593b2aa4c48f8f710230c53a9a05219e22e619032a623cd18770cf26cd709e9072ae1dc4cc8b35c7586199634c32c6390319d47057d3d34e52ca72065f49116b1364cc34d3f4ac4cc30caf8de55858c61a3e35c938e711f13c29c4d96a1754f51706f4cc7b9760fa1ae3dc999762ac4a89124c18157cb593b26259cbaa9a6ccc786a49db1263447ae62eadc99d38a52d4f42c11641c3186d19e39c7b91f286244758d320610434c770a75ac3e899ac68b8811264aca6b5a1a342c9998b11e4b47a85bd0729cba8bb14753c9d93110347c534b710745c53495b5a97831ca71ae39c578989ee244c290311f53c30c8198729e23e99845b1e3dd2b16b45c35c5793f25632d0711718e07329c4388b09635cc394f4ac811a917623c4cc7510232c458ab1221dc50c7d24d05)
(k 9 28 0x4cc4fcaaa3e53caf8609ea4c49785551f0999a630cb18931d63028f8ea2f27985d9ea14e2d4c10a74ac40c5ba4e6149892d6841a22d48389893f131304b187d12a554750b54bd7930a5d49692b42c9d88b8af20641c5d8254a725a5744592b20e40c6981d68b92239c7992f10a578ea31c128b70fa3058d10b14e40c4a91a20412b304d095e26c2288b0c11bc45dad14e0f4dc8d10af15f08f9825d56b2664ec67a2e254c78618bf5cc5590716b055d735d5892a68582ea9614e344932445b8358684399824b86306a1e625c65266148e2a760c30a4c706f1ee2a860b9a33c65860a0e2b64aca597331ab788d29c35d530c1342744739c51964acb73726b422902103624c397927e4cca588b94b42c9d96925657c24481b0a312d68c796b2f224c5f92b5bc40c6baa62165d50723e5aa7a09328e2f25d9030923a83925a1743798d27a6142345395e23c6344686b23e41c8188f0aa24c811792ac2d47d0753443689a0538912ea8593b1ce16ab484d26661c46a7a1852d4452ba55440c7d0910442ac250810e42d4d10f750c3dc9526216a8388516ea688581ca3e55505))
(br 104
(k 7 27 0xf327629c838cf09740c968af15607b8cf51c750cf40c3dcaf0aa41c53845c753ac0a9350de1ee3e8678ba0fa25cab05da265b8cb08592b20a1bc8187f1f4932c42bc4b9072064b442c9319633c6d1a120633c5789726242817630a8e4d4378930ba1f48f18ea38f52624ec9393d0c61ec8b8bf26a54c979132060ce558831e618e7b85599e0c2618b71362bc3692a18e18e558c310626c8d)
(br 152
(k 8 28 0xbb30ea38852a63acca92d2ae2bcae94f14e2ba7b9271472f22ece719e29e4f4ae85f0ba49c6988f2fa33c3796b2e62341a6638f70c32eca796b19e49c9d09b1b427a9697e13a4b44298b17e1b4ae9561864a979029c752d4e701586d22c12673abe27e968af94e3ac26ccf3165886989d19e53c5f8bb0672c4cb14716339c5a8a725a32c499068586196a6bae25cc4296f2966942d55525a14eae96b19e4fd0b12a136be85d93d4ac5c4da9ce6b4a999516b4d429d0505f49d32c73a4e27a5b90215e39d2f0478d742c29d270a73dc5f93525e2bcf3)
(k 9 28 0x206a393b23c5f96331e4b445d8b15e61c24ea3a061af51d4f14f5ac51d2b0cfb6a9d9ad10b0d753d4d1470a761c33cafa2e53c51caf17e2d45556b30c0b540d475bd3d14f2dc3cc5f9031ae9a8aa9474143689d94767462c2f8cf3d4be83acab1763044d845c8f1171bc9a98b2563ccb58c305b35c22cab27430c3791a1ae40835c9d2d51306194f55c42ccb15e39cb990512b52c35d351a61ce97833d3d40d07016265a8e045cbb44cf73d4738af27e1ea53a6a0b52ed030ea1ee2743ac4fca18a3b4e55c9d45c35d071132d4302b58ea1471d5034f44288d147654a792f13d1ce2d4bb95f35a54ccf0952262eca792f42c2267b8b510a1d47599d15e55c738cf20e40c85afa4157906b8ea2bc6784b88983b89b1ee8b92b0fa5d85708b41c358cb04f2bc9d09b2fc2e9050f71d620e8588f08b3cc69885a56256575050479168996206b22c5788f18c0ea1f49b05523c318c340c5e47386315e0fab58bf10e25c9e8470d632c4d88f07d30cab05f962176658cf0ea30c93026c751562bc8b0de428578ab08b26c318bf2340cc658832064bc839051ee0ea4d88507513a25813c7d1bc2d47b98210a438818ba1864785d86f2d646851c752fc274930f72bc4f4cf31c1ae5a86b25e1fc678450ba1942a98d07a134af88710a23410e25c3f8e72ec969821764184ea0e0e44988f2040972743795e0fa5597d26a11433c6b8c7186174228af22cae8bf25471)))))
(br 44
(br 218
(k 0 0 0x0)
(br 48
(k 0 0 0x0)
(br 70
(k 0 0 0x0)
(br 66
(k 6 22 0x2bd4904a2ec3a88b07993b20642c739490f32761ac85a3e2bd5925641cb50579a2518b704f2d43b8a71e622642c26a3e4cc819a933a5247a907564488eb20a32c5b955204a692d)
(br 204
(k 8 28 0x3a89116a2cc5d8a328229c2e90b09f1b451d31075454b11075546758d03a962614989a241440c34cb507b96247c98867a665d8d716630c5b8ce92d29a4fc989a231c5184f22a8988182a8ea7a8650f32aa674638752ae4bc0b72c49f47c488d72066340f4f514e206839051f40eb1a626a81a0e5cc59881a262fcb104a3d4988b718e28c9508f9332068a9025255917d085ae620e8a839c97a2a44ca395733a988ceb921d45bd8d073a161948295530a55c2c50750c1023a88a9622444aa3e22a5788f9ea23e454519411074bc7a95521681824cb10ba23e3e8a71461b43a8f510b4c44d0f55255911533a61448903256c498220e12a3aaf20758e715e23e1f5030e7504554d10e728cb133a525590a7a622dca695520e244812563d527)
(br 172
(k 9 29 0x29e06d42c4b49f96647c1f49f4c442cd12c43288f94d26a4fc9392a23e7a839cab95b2060f4489752c49793f1311ee6884d3025049a8589ea455790a790b2fa3dc578c311529c40c4d18e2dd1f14f12585048a3ec682ccd318e6345f4a714640c268f55541668589f0af40c2c4f518e0d14c4a319d0af3d49194d1ce555a7095162c6a865248281624a9a61267b8f30ea2dc758c30498eb266244f716653c2788b091344a593f24e276658c32060d12eccf05f9ee30cf327c53c998d32821d51505d962134478cb16630c344cf12a49c8a94635c63a26204157162498912ec3589d9a613e679ee28e818b724e1226b82c47d1346388a8ca2cc29e9d9028992d14e2bc1e65549694740c5d94b27631c8988113129c4ec29c6897927e799310fe22a5e49f9333dc5bc6f1312049694d28e4bc206899471ae3cc358be4f8b747c13125e5d89129e2bc91903454e705892610248834499962a986889a1025187142c27c2503ba625e4a792f28613e8f8589a25d4aa92d14e16224d0b15e25e2f24547988124e4bc3293e818ea524b5097a3e09aa3e21c9197d146698bc9ae3cc7592744c638e704c4e72c44c48f96613b4c46394610432a1628223e5895e1765f44098d0c58bf4c47529c2f2898b129249c8f8af3dc5e439d314142de4081cc4d0a7a265a92315e40ce69a90aa3b83b82a7041dc1dd3b61440d4308fa265f87b91f24423c310822661aea793f15e49c8191f11f614188a60beb7298840a3e40c578ca0ee204188e2262588b9842ccab7229c2044d4c481889af219524ca9a3e1165e4911f51530432c0932448f8732c4d30cb27c7a9490654eb0ee1b43e9827384d0a71d434d030a733c08b34c3f9623acb71ae1ea1d64f8e21d67b84a98616268812ab789e30406b2c5470ca1ec14732cb10f6998489a223c1d51f40c9384d18545412232c4d49511e62c32a065747b915186458999a65788598e20507)
(k 8 24 0x126c69892aa20e52c9893b1e60d451927176539ad21647cc125a12a4898529a04aa0620e6792750440ce714e34c23ceb13b47c7b88f9e62b64cca593b1662dc3a88196b2ee4eca588f96e34c34cf70bb9e633c69b1ec4a2e30a5dcafa161e65045d50b31e2dd4d29c579c13725d44f88b0e70b55ac4aa2e12c49881a76216a69911170932ba85ae622ea59870b5922a082497529a4ccc098731a6e44aa3ec5845cc11c5091534aea16d686082ccbb2764cc8f89314623e8190b5d4245ad13325647cc7a9aa9a7a0c12f2858f522e12a838490a72d45d86d19e47c2549130249d7d029c598291eac68958fa674aa97d15e2fabc829d795043698226905)))))))
(br 66
(k 6 24 0xf70ee33c818eb20e4b4658488de679531d63cc4d96918e27c5f92703787b9031d47582249c1bc9d0da21d470ee12cd10871f42ecb706f194208ab04a0e44684d)
(k 9 30 0x9d87540c7589e87b0ee2fc1e83512e10547c47d1721650c7a92b1d418b2867992b1d4a70fa27a4f97612740c8390b25620c65829da13ac3e8bf136618659070aa29c3e8eb2ac14f47c4b8a7204998f705f4b1a7653d1f14e22c619332ec2ec511362aa2a620c7747cbb08a4b49f8a7a6616661863116186638510a7902818ab42c4bc7bae6136a1853c910914cc5acb310b3dc63859b0e2dc54cc34ac2ec8297f50431c1d62cd1747c9882890323e858973442bc173624d70d6504958afb424cc1d4d10e75acbb0a99768f854c999172ec970512ac4ecb71a12cd3d06b89b0c31664ac6b8a22043e8ab40c7b95925e34c739ea0912ac9e94f2c629c4b92b1ae1224f830c91102d38488810ac13d7d09a1a22a8618ea0ea6788f96e83841427c6b8bb45c2cd0b08fa1639c9586329c4147d1334bc810f523e41c5bab250441cd152c12239cbb12b4ccd08f719e1868594f2ea1ea6887b9474f42049eb1e102186bea620d115f53d0b47c17553d0b25e4eca1987282ac8658a719e205071171865ba4e4e86a5052fa1ac20482a56102988f520e07d41c9583519e54c4d9311ea5b8679561022dd2d0ee36839c3b9030da5d90718e17c6584112b13e59883059814814a065d8cb09b30c13d07204109317342cc510f713e578ab23442c21620e40883a2e538c711a3424b89f1d4504ab12b26c42c8384a18d41cac9693164ece298529a4b45d82523ee488b9ea1b4554ae97d13b4ac7aaa229e156578f512e27c6392722e0ee8f90740c266818e720e53c3b89594e12b5349690314f56455461a0e8f8739754ec20673a822827b87b94709e2ed17099a2e3dc31d071ce7a89688b9ea39ca693b2dc9d0ba93a1752747d4c40afa2ec29690a4ae93303b86f25a1ae4097310b1acc38521eeaeb1208129c4f8ea2ba23e1483526646829d0b53451cae94d3925a4c888d1662dd414f4c1)))))))))⟩

theorem closed0 : ClosedState 0 238 (0x1048014100000000000000000000000000, 0x864b1028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x800010040014000000000000000000000000000, 0x50b1028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x1200040014000000000000000000000000000, 0x100150b1028000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x1000040014400000000000000000000000000, 0x8102150b1028000000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, false), (139, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3.result
