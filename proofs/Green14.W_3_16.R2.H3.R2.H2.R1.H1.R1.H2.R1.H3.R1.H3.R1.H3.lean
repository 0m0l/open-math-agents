import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 3 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3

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
    ClosedState 0 238 (0x41014000000000000000000000000000, 0x1010100000b0028000101010000000000000000000) ∧
    ClosedState 0 238 (0x100000880040014000000000000000000000000000, 0x10150151b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x10080040014000000000000000000000000000, 0x58150b1028000000000000000000000000000) :=
  ⟨(br 90
(br 146
(k 0 0 0x0)
(br 36
(br 196
(k 0 0 0x0)
(br 194
(k 8 30 0x851766b4dea7a2b49f8b733a2146f56547c8184d15e3d55914a1072069a85528414eaa91722646cd697d2ba1f5c115535ac69b508512f645511591234f4b109108587147cae935081454588db0a740c5791b4f48392b1ea7045287d0220aa134a110adc8ac8ac93524652cba91b4f44f5512064ac578f514a214589c1142645c91152b214e41c8995d2366548aa7a6d4c6840a461074d48790b05a114529151e65882696510a5f59113d545a909aa2a88829e4f46a82d244598c31ae63412915564408450ca1f48595114a2147a907236444cf3422262054d08aa6ab0861)
(br 234
(k 0 0 0x0)
(br 212
(k 7 22 0x29c5d91511e43c6694b27e644a793323e26e678ae90715a294489c12da53c95a82634408610bda164ac8382856925623cc08af18e48d5d15920e36c679234d42ce4095913636c8991b35a244568d71352842c52340c1aeae8af1ea454b34f427a42c6784d14249c8f9471a41a53515d48c8786b8eb14236c47d35454d0a6215905da3e41d030db2069595d32258499a6a43c8990b09a9072ba9e8612049894122aaa844d5d102a88850712c228511)
(k 9 32 0x5890704d4bb0f48390b284588050db1d5a115a2449589a8aeb82584568911424ac8391369491891b2a9e86353d50441d7d135061d2f20e44d5d684e29a52c65649f91f2fa594e0a2a0b147c6d95b1ae1943e89122ace8102285652c250495a7a085b51595b45a4f507990f1d636ca1917102575352c6276898ad0fa6359106d95d2a648c95a7a2c619aac94b3425041828a9771aa6f4ae8ab30e2dcb29412c231c838b108aab2584eb19e9e858a4643c2068fb3a9a8c893d2b6044568a50526d4b68f5256704509070cf584af1035d581045c3ad1f4d4ba99d32a26c3e9135a48a8610e24cc23e1429a9bd33a4accaad222ab097521e5d859cae93f1621f43a9c55a4caa165f436c47cb2a7a634a79952b2454608b12eac089111f6444f5d9282aa8063a16b5ad236c679610ca7643094f32a4ccc8913246504488b14f54d04f51f4d46d9432465b4ce937226a881165d8cf21e3a92315e3d42688d88b27e304878f54541952b23aa2a9a84542ed1328e48c85b721ae5389ea3e36c4f5691563d48104ed1321658db924e6f4268af23ec888a8c232a5d4b087d7245f5c117d32ada83a88990b1ea33c2785d204578db544568be94268452a6226a11f1c55533a33d1110a0ac90f1dd3519744cae8652863b2b689b2565045f8ad20e284e09b51ea5341d62848593e16b3acac99132a35c899510551135655d24663863aa613e4549192b20e9f820d5915a4d48d84f94222aa88f315e48c538bf19e2ae859b60bb20447ca719e23e2e92315a194388311ea2bcb312f19e36c7989b2da4ec89a06135565414f427a9aac2445ad)))))
(br 28
(k 9 34 0xacb7257489b22b295528e2bc678979ae1eaec9272f22ba9186bb2a2b2799072360a75650306551f1221228191b6e45683109a11f564ae91b595850836844ea7a38a8b84e91f30a49cca94227ab092b2fa1022848d96108aa684f875444ea8244818ad24619463841322103246ac8ea2753d2ae43c7a91b20e4ac5089eaca534889615c422a22ac893326e3d481133574ce97929a43c58aa209eab238a8214e2bc8892323e23c2228f91527c2fd1b37211545c558a328251c30c9f35c9999d2a213ec890f11f33c684ac8b119e27503058a3e33c8ba9e22a444ab8cd2764ac998cf246504dc97110243c584d0a065f4ce8d8b22a188fa0e0bb5844093b20e6388a9660b4a2a23e599e631c30d0714e2ac5883d99e0a7564589d62069189d0b9a2a6d84e8bf46c88a7a9a85646d8a353c41c831660b127c3895b2aa53ca184b19e49c518c30ea2bc8986918e0d26d91b20e5f8354454bf26631d1f1591ae2b24094f2162742fcdb222898cf23641c15ebc9b523627483a060911ec5187f11e46c2688713a204839d90a45309d1942ec63a560588a3455593d42fc4fa7a0bb274638bf27a2dc578ab12628ce8971362184528a71662099148417e40c2168a9415645995d1c435c5f854d1f56451a6a13eb08669593ac22a51d35236204a7921161504999232162428990f36c5046dbb21b65a48d9412c241c818b333c4545a52128e764b698509a43cc698e2d2b88908b0a6a724485b531a0d2a08b12062b45988205daa69ab22163584aea22222a688faa25e599)
(br 20
(br 188
(k 6 16 0x578ee6daae1f45695528635c7997112a0cf4845ba3e53487818a620530ee29d210cf2c49f96527a27a4a89e9315744f5712261942c54d40c4f4f5)
(br 212
(k 9 28 0xb297129e49cc28b8a7e216958952da6544f4c2ab245cbe96109d11b20e36c518b49e66553d11b16947c4a8912c4a78aca2e27a6788b855a3e2cc22d9d2ce41cd09812e2584a7aca0bb47d0f13d4cd3513d31a594798b12364d48388199e43c8b9335748189515a2853d0fa27c538c70bf45c14e9a8af4ac7a835d3541c51850a2623cc593126643c2c44d44d485a064ad3d2628fa8e26211733c8f1862dc898db18e2047a89515a2cd231a10c28888f9632b215942c838c29b64ecb0a7a4c4ea9711692ae64cb092b4fc888989072765c4958f326a444b0a96262ae89e95944c4d53313543d55123262a8845c858d222c9f8af13e16e3cc7523635436c8897e0ea26816f1ec6929c4a92b11e2cd031222b214740d1f27a2fc8d8950913d447d2b2c447d130db27449c8b8cf12261867a0e0751a42545388f40c9184f51f1362cc5f91313f4ac4790742cc70f32262364449b89da262ccb192b14e45c568a31362744797641c27a819552224d48399e17641c819171663551f266244d748422c7588f99e4ac8383492b18628c9b93326244c3cc898c3484308911424fc889ae30425c17c9b12a2bc3088f14243cde8c127e48cc71552561369e94b1554449193326a4fc4890f17e44c988579591364ad3b36c1c4b32a28a989)
(br 228
(k 8 27 0x13722a674a58a3a8643cca92119e4cca791f4d4484b288d96120e9a8b495e1692549089d15a2450329e31a9991132a9e9b52da3d4ac8fa408c12da5d495b022942689d0775843090f1222b4c69651ea444d0b0a13d2c2388af30a2447a8a7222184589c12ca4cd4d09ead2b893d162242b893704a3543a9ad34a5b4454f509a634baab2104da97d34227ab087a92130aa69c1222ec9890b492b16935ca394f24633ccea6a634c4834ada26ab090f342534ea8f54c412b205871155aca785d9b6354be87532a594c28f533a45cb09312846b551)
(k 9 39 0x4a9471849991f1b643c91840a2a989113aa6b4d082bd1511653c998cf36aaea2a9bb4230c5784d8ee33c2297d554408b315628c4786792a388acb0a3d4b68a70c22fa454d0a62176d88ad122909710655312aa3cc9d9230825f4b88b734270488a2aec81d4989b622a8885d2b23d4d696d30a169454952e2222ec8ad14a3042508d88d9034847aa62c4833c6b8db166144308ab14623cd0a622688990722e7141dda11d63cc7a83a9311e626c618b72fa3d59522a614d697127415526eac91f2462dcd697514a5f4959a1312ec9621024c4a1131584b284e96510256c998613122c54d0102958db285690409422b250cdb256938a32a62d20c718258c4e94d5a45a57b2ea6547aa5e6049595330a899330cf1ae4cc5ac999953acd0a3e12a5948588b27e1145f89b29a8d86d9c121627c5386aa2a54cf318148c2d25d8751222b495850ae235c799330271ae54d1f24681831c4f93b24e2e28595715a69436d151ae3ccd687aa26ac8b72361044bdc10db4acd0bb212a9093115d58488a7a0fa4c5510538ea3cc4590713e4fc7589504216945c83883a562cc4acc318eaa93306193b5a429d1f11e594508b49e627c88a7a22a27e4bc5fa364848888aa2e55428e454b2ad25391f09f276554889210e247cf32666b90f19e18e3046a8a311e1c4598a38b10c74f49191b21e5d8610bb4cc4f4cf13a81829ca12562fc63875a0e48c2851521e33c3ac798b722a1844e8a524646c878d51622cc5a4bf19e8f91115527eb09a161417535d1b2aa29c908b4a065f44f94710347c918cf21e6853133a54414f27e134598bf1ae3ccaaa3e4c44088a88b4f55915930c6549d13d5845086b845ab25851711f33a999a114f54488bb224535))))
(br 12
(br 204
(k 7 26 0x3048796340c4d97325646d3115e31d3147cc084c4af1a44c51b2e21051506dab2ab85646b92b23e46d31382644204713d428298b6a089ab240aca08aa62505212e23d44996504424c3489b94626961131274a68678bb14624c4d9c130a5848d8879931311a4b0a2a2624e9074d44c4ad067ab2144a6921206274b1161242888a51912441744c4956242ec8d90b22a5344548122250979)
(k 9 37 0x488898cd23e0cf4dc26ace24647d530d740c13e8198126635c6dae2226ae8692ea127564af2c241c8d858cbb23e40ca12564853d0950446553114a21612340c1c50f574568a510e26c5648f811282216989792c241c5793e7556327e6d4ba965296574a98ad28e4eca0811322584208d71b641c8dae2554e092b22e206262349332260e28f8f327e45c838578a20e29e91b32210440a42244508ea10b20633c8b8f50f36b4758899b643d5908197d1b6ac8c12dac083cc591d630c6d8f52ae4eceaaaa644206ac85d9d9484618db24643c8d9071ea645712ca0f55e55d12115e2ec6189111340cea95d19e3acb891b20ea0841256044e08a52c2284b101dc8f15a26c7a9851c44a96509a0755e4b10822945084a2fa1349e8c21424e80db4f4c11314846790f18e1b63cc9e86b9ea43d3f1d6ac8ac8ac8e245cc890f2bce0961236274b28909592622749f9c12e26e54104d2843cc27c770f324c878f55e437a5e5713a2634da99d30a242be94702227e2bc9d8c11c4c88aca625845089d185594a09d53825755545416e98890a2a2c4b289d142c484548f8bb4843297130a134be98d35a764308451ea2dcb289d0ba585110ac90b4f4ad93319e16927e28c8118246c57831142388450825e458895ae2594ae9112c2044128a50c2274a0989262a689e8ac91f1362ac6194f0f34fca58a324650c4e91b142704b099d2628a8c7049a2a244eb079a2a9991115940c17e8d9212662cc918c722e13e5645096117e31c46c5514a2748893324622a8bac6244a7976157262554c891733a8199e1b687816e8fab25880bf2ed6925e294db11e25445c9f16627a6392311f093564ce96140c5890f12233d370db1d63cc2a8612aa2746a86aa062c52b06398616e7590341d35))
(br 4
(k 9 37 0xb48b4aba2c4c89c92f2244818b389510356458c34ae235c89a3e2cc6b52b038a56a689faa61634bc5755929a4acba89d15e2b29fa6e23e4acd089535a57467889a068384ad5d4ec2c44ea821023cca693b52c42d3310b12a6543d8ab3423cc254db30a2bc27d1f10b2cc7052b14d22641cc093332a4ecd6a0612ac884aaf219ea0a4e1651b61fcd72165040887112a0624d8d508a2fd1b08593d3221fc9991f254a69c93aa684bca6266446c3cc6b8d517e2cc6396547c14e4086109a2dc558931362fc7989d2b25d823e8391b16e9e8250c228c5f8c32822cc4a89593a245a90a74cc594cf3321d658835d3d2564c48196517e24cdb4d42bc798b714e1345690b48c44d5108543c256b484ea3e254a099d0c22c440d0726633cc889145c1552853544420698b1213526a79b2251c879172d239aaeb0213445c931ea122b296d0826d4ce97d162274428ce991554089a106ba6a614aa942122bc85e49513a2d2ae955504204284d710714e48cc713628c35c9510a274588bf19e36c5993f18219430891282645711b533a615113821425f49392b23e2cc9f9472824d4e490f322214d09c12f29883d50b1422628991b20e4dc9992b39a6d48f99d22e614b2825eb496719c9f933282574958c12faaa8aa9e67045559115560491847d594d4565711622748897966416547c8126221551031c951a44e8c30690c7254889ae0d20b25c47992b15e1fc8793d254ae9b62fc60842a7e12abc8b115d2445084e8799421942e90727e53c678bf0c231c9889521e245350912cca8b521ae205894545341ae4e8c30a6174dab520442687b14624c4d89f04a14423e33c9d1c41dc61262684429890679310e247d691a913a4cca193f15e2ac44c711466b88f91325630cf309b624e0a2a244c886baf212259847c912fc478ad162908a5)
(br 204
(k 9 43 0x5d9311e64fc5794724612340c7f12f44c428931ea1a4b889d24210f17e5cc8d9332da2753142c575b52c228e42c8f9652bad088b87a93a42c9f9652ba2e2da82b26849f8b31ae9a8ab1aa8f90b40cc690f00ee8993a53c57845a0615422a422045096131a4d4668eb0ba0d59512a5b46904a134c09712fa684ae90f2caa39335544fc9a96514258448489a8e0d27590f12147c4fd0b2c44c44088530a134588f5544554b0a0e242c488b83d48bab25c457898a6e4acae9b61025c4eb14327e54c89a3e25e47d5123622e8796105f8c147c4d95d256044b09e611735ca112f26e83890a4630a46ca89c12c20692bcdb322594c093324643c0bfb0aaca3e584f320e2845199d4d451d8945416408789f4c55935a654d08b13d4c089d0ea594ad97124212a59458a3e858911154dc43d4706935c21e8aaa21b64c535087a6261885849a6291822c328d74d4aa93f082044859b5342634ae82c62bd1f16635cb99436353121e275033122428d9072c267846d6122a4bcae9654440e2908592222c4c09892ca5454d034857a2a988578f520655ca89332362b479a6e29e91898b8228e95834b3a26a4552136a13a15e8a93330240c2fdb509a5941d48a91715a2543498226295921034a425c4569232567a9510590ea674b10c4585071032ca288b293515a4c49baaa262c484dc4a91327e8a90b16640c8384e8e23cc5692b1312ec4558911b33c91838a424ccaa9510a220889922a0979)
(br 212
(br 196
(k 0 0 0x0)
(br 144
(k 8 24 0x22e3884b91513a6b89512629c690f32443087996264410245c818a51566b8d510447d790d71574549f8b129e3d4819312224dc938348d52628f86ba664f491a26044c6927a47c6a8823d44f9912626b9232662c4bc8bf2dc2fd0b038a06668818bf41c42c9e8a713d2ec958a51152064ac498b18c223c528a713d26252c9d9470fa4545288f42c408ea48c47d7931c4f49d91122e23c5f9331ea5e442c9e93b22a4449a9072665e51f1032168d89326e28c4c48389d122618499662069199e1a48a97314666ca3a6e53c8d8a0a7a26a8893116627c9992b01a5772eccd8851ea4cc88a2648c44d791b50b24f4518ad10226c269330c25e50308d8d245ca088524e4ac4f8ad14624c9f88d93a2bc598bf2665e4919860d24fc1a5131024442686117e33cd093d1665e50b0898b25882c513244db)
(k 9 31 0x22a36cd69852365e42bc8aa4630a564ae8cf09192756453d1b40c5f848cc2ab263851ccaa068f8a382553b46d710b8a0631ca89ad22a55cb58f55e440d074f42b25553b0f5162919074fc23e2844099d2fa275712262e279a560591030ea244568f3186938b32262b29f867aba082284bc95d2765957111f544998389332fc31d071334548d83aa569e87a8eb0d27048f9a12565e53104ac452e22fcac89395761c4a9952ba9e9312f24cca8aaa8588a818e8a8db14a29c7a95f35c7588d9151662b4528914dc91947574aa9d529e0b6b884f4692aa93849d3d41c0ea9e89d2e29589eaf2a081871a4b28f51825049faaab89813aa704c29ad3225848d9231222846153745c31c6d8c32c68886382ce63a2a49c4794f27e3344e9d628c5988b9762fc2ed1b14222a28e52d1714226c8d88f16653cc32461d68884e846d0725623c9fa2a4445994f26e2fc5d8a335c998455590a131c6b88b9e617e8892316646d1f14727a684409234c46789e8ac8975653d1625c4bb87b1563aca398110e2846b8c747c45da12c20d29889ea0e14e3cd2b1654448d86791f3545186113a818b486ba3626c59857a5613a988c7058a36938959d62367989f14729c88827cb718631c4d8c2a2e2c45984fa6e1844893f17e8a92311b27a8188b99e4cca79b65442c42c51f43d35)))
(br 144
(k 9 27 0xac8b147c4d8ad0c2044ad9223cc9d816513454a78ac99e6d42688ab721840895b36c959470db274838a6a7a13a8d9a101763a8d26d9272464ac428f527e2bc2b28992315e33d1513d46c36c9d12b41c998aca3e184710694c422698b120898a3a364444d8a72ec691316e49390708b91b12a3491133c79829d5525641c59a3e244ec9331130f51641c4f325627e9889d9221844c4799d93a2554b8861362208204591ea6d4ceb7241ce0a2a082c48209074f4d707504f44d88b93e3a8951a41763484a12ae496d2fa3d4c299d1c41a4daa6213d0823a89a2c448867bb22623098913a4cd0307720624c8f88fa7e2bc51c8fa6e4c43cc3b8c31ae978cf0cf23e4cc3393f22aa782e8ca2b44bcf55e40cf47c590220cf12a3489b17e36c5988f1c45a49e9a115a51d3109110a28c6194730244c569731b62fd7913d2623549311f44447d2b0cf2623cc8894e23e8380ea498d241c9e9a127644441c4d0a20fa2cc47902184bc98e62414d4f46a895256134254c71e630c4d8611a4588675315e45a51731246c4ea0685991)
(br 154
(k 9 33 0x15eb4863ac223ceb27e2fd1520613a888639616e4598b2b8225646cd712b2365945d8b320679897aaa674c88838454d72b641c668c71229e8b117e09d4aceb0f3644ce95529e2aa9b91149c49d332a2097a06244a98934f44e8b13422fc998b317607151c9799517627cac97d302274eb2761768a88194218e2ac5d8d517e274998b32764545a4d75c44f51b05d9d6c88b705d8a75645084d0ea1aa578d716e2fc308c3b422742fd1b3cc2ed510eb444cea3e0b3206eca460710f62ec598ecac64cd1f24e35cc993b33c5bd1b2a652caf9ae24c5889f1363ac5f93f14e1152ae8d95914e978c72b61d6888b308a93f14e3491118e56d4332203b9ae4553d25631c5f99116629c8895b49c46d032a21e69988aa46674aa94f19e6d8b48b788aa56284db0bf30c918b31373ac4dd5b372594998cf23e14726e349a1266798aca0619ea78a38d741c12b2ec0428a86b27e014db5a4599b916248ca791f20664451c8daca08f93a26c69069454f307d2226e49f88f16653c4ad1f3227584fd0333c04275a0e184d0b0a1622561dcbb0d713a8f85fb422cac88b4bb226cb094f17741ca086d99e4cd5506b8bf47c9995d24ecea2e10347c40d652a287834a6ba361b6ca8c711f40caa82ed9517e9597d08aa56a388d8b4a06554a3a4e644204cf19143c9195133a68531)
(k 9 41 0xa091f27e4ac8183d1764bc268751a42bc95855d6918544ca992b14e6448f8f54bc999512c24c49d8b324650449c36d670b2ad22d2b88f54fc59863aa64ec8d9232661b6958b8aa250498a161264fca89335e447d711825388112e21c53d4705931c0886388226c9b8ad13a0b238840b2255c5084bd632da4fc798af30a29dc111f4ac33d4b10b4cc4ac608af162244798a6af22b43a84513a645271ae30a8d850a0e142898b4a765849894140cea85640e9271ae36c188c314213f47d1320e206b890210b15a354a68b156448907206284b8b0a1b62851b11f216ca889a660a75352b0c71b69186baf2181205512c2505ad07a96617e6d8af09133c6b8cd0859d653ca092726248cbc8d731c59d0710b4ac114174692164cc9592340c1751b2553d21e444654529792be4fc9b90f1790d744c2b5231422bcda91b2b64ac6d8ea32aa89a109787115e5056912a22ca997915131c9888da061424ed0b11b24c67867a46246598bc94e2268383a8454ac35d334f488840a9aae82553108ac4917047cf314e4bc590f32fc9585fa2e11645c488bb26e2cccf13f43c4f507045aba4acc89312a25e4599ae1615a4284574594f4a086ba6235aa88899824fc2aa8599e25e35d0f0cf10abc98e113554c297d2664fcc89d93926542e9ad040ab2574919312365849f8af09a3d44e8912229e89eaf22625955104b8932622c9112ca1742886110a244bcb720faa09b61232aa35a97879a3e3ac678b22762bc498692aaa0834a62584565170c71b645cc8951174509a12562ba8892a75447c9d99d2ae4446786da5e48c638eb28e43c8b86100c45921eec91710430c5d9472b6644919ea0448d90725614f12a47c5789f2369e8d71e650961282b89c113162515)))))))))))
(br 68
(br 196
(br 144
(k 9 30 0x2ea5da76ad9152ae2fc638d32ce8b89521a46c89833cb140c2ec8194a14a8389f02ed4f43483a160b14bd2b10b1ea4dc8395a10319e7a8c71b74ec44c4ed1b4945f892a5e24a8390b06b4ac41c7d0a50d22542687532a6686691514a86841cf524abca8e22633c5391735d5d23e4fc4e89f8a51626345d8652222169188f8c2a1635c919131e641d4b2561ea9d8a794b0daad89bad25e442c95195454be8cd5b45b42ce0a533d4f33a22d0305d0ad6d4de94b35256d473d4758bf31a5f47985da4a1f41a65b92517e2b44f8c71963ac3ea0e14a4951b1474ac28e638d722e5b4bca26081b2a67947434274baa1657411ebe9952b68a8898c587d25629c5fa4a5f4968b3aea49c34d0716732c818ce92a1a652892895206b785f5475e4b6840cbb22645451d073d423c5d44786d2fe4944f84741c9d8d310311e6d892a1a678c0865a2a5d50b2c4302928434bc8f319649c97a4ac684d33a2b4ae96d21666a822da6154d)
(br 136
(k 8 27 0xb296d1031e642c17ea39232ea42c34ca118253a1a216b09ad4b47a8ad2b644c8f8b592a5a44fca74dca51b64ac9193b2ea234194c10cf35a4ea1a2aa4a814b9a2b46a9151ea14a584be98d33a554568810da6b46a91505d2aa608f5095115d509693f5940292327636c9583d0da4546a8c112a2b4435551846b59525ea885d8eb19e54c959130a742c35c8f831c81a6e5d4a71034bc4b4eb11f4fc114db12d1ea458cf54425aa7ac24558506b90b091a9e5395b0f552c2ed3b27e1ea2568591643425e5da3627e3d50f0c1454434cf5455d0a713716335286a3e134a592f29c5ed5521e674c697d22a54c75486ad6a88868da3d443d5d097a9e8988f9372fa4547a98d46c48d6124e5b4b2af210214a17ea8a1a36c6a8f51962742048793723e434c10da14e575151223e86092f069a2a2551523e1a4ca9650ba26cc288a91f3cc818eb29e6090d1475744289119e285552d25846a8ad1ea44d17)
(br 134
(k 9 27 0x12d0ea2e6ba99d34a634be98113a2d62c267a7621ead83d92d47c5f8c10b094e8599514709f96247c3d9812462a269a4a6544b56b11f4ac9d90b3ccb6895049d612c45f92523e5d4494cd0c2304538f30b1594468a538aa28838d328a13f2fc9b8d7206234ab9e653c48c952da28a668c113a5949390b5e42763ad2513b46c898afb0240cab8952aa5e485965182ae8959552e61a6919650a747c1f5810a74dc9399509f8d33cc9da4a2a2a2879af221454448ca727515050a8ab48858bb19e4ecbc951162294aea9a12a29e47c6685d0ea5ccb296b30a56caeaaa4552f0589b64ec42cd30d36043288518e5e46b8b098225497937034cb15846086511a71442a8a22a4e84ea3e06da764fcab89310a6156128a678cd45c22a9188a8a51152e6918cf0eb41c931ae246294bc94d1ae9788da5622a4e8588c113a634759b13aa544c092b24aaa8ab90a33a35cae8eb11b1d635c4e88512a335511513cc2c4aa8a555c1160ca174be8a32a66d9073047588515527492a2a5785b89324626c4796302bd152c4db1d63cc958ab2a241c6b8c71372ba234be89ba46584b699d29e4ac8d9070ca3ac859825344286993a13a678a54ec51ca8a5a0cd2ec8586d0aa0f4294752aa4ec2952f15625e588852262da969511513050309512b2a23cc269821b48189590748c969251151543294d19a214468a551541)
(k 9 34 0xc88918db0c73d5252a64ac4598108f32c11ec8a761621f46693b1266d8c713e54d252ae694ca8d55841f46593b42c4ec638cf45cb69c1091aa224c8a8f513e41c8594f22ebc99d11715a55c60892a764bcce8f532a35466aaa1a61f41d48b5a41142461152513e6747a93b544aa8ad2165a40912f2766b8a112513712b11f12f2bc6b9670eb29da92aa55cae8569eaa8897ad218e8584e8d31ae33c638c11ea8b88ac285889788a1f47a8d550442c42d514b434c608f52c2554358a325654c8592719635c9f93722645d0309193b25e4b4a09070ae9628b887a566644bc9593b25a181574979ad30a21c6699d2f256d172ec08a4698e2148fa4a22e328505512ba7a8a0a165b46089d0588935448f92d20e3d46784dd176044fd0b0a1574bc9c1276b28ce842d176b4d51370db0bf3cd2512543c3ad0715d0935851719927427d1f1415e46b8c745447c6558540c5042c5175a46d022a4a35c758cf21645c4891518e5a45946a8cd20629483abaa285f8cb13714162c5396d2a64bc9190b10759c22d131e6608be93a4ac13a83858a5628260895a26aa8639451eabc82fc470d6b48978958bf3cd1f11b25618e89835a1623e7589d5449529a13a14f4bc8398e12f4949f8d319a3046b89d08a33c498f536c8591b0a12aa4bc6a8d723e3cc29ccb4ac42c5394f4b44a8d68f540cb48a895519e40c508a515a7044a94f25a9d8b2a2e092b0aa8a8a53481))))
(br 150
(k 0 0 0x0)
(br 180
(br 139
(br 144
(k 8 31 0x588a387541c9b9035544d9a65b48a8b710b20c4d4bb35a46c23e589d62144e85543e89b2c4db27626a8897d0aa8af13629cbe97336cbb91f12a46ca989313e454839ea10713f42d552fc19e56c5b94f3d41066daaa19e4a9150b127cbe907216ae83ac47cb71352ed5529651c858db24e5f4f30a1aee444c596d2365bc9f8eb36a53c6d95b2ea3d4939ad2765685795528e54c428bf2ba13e29c7509d25427ccf0ba6b88d13b0f50c8a068fa6a5d4be81e87aaba5d439a8623e5f8c29e63ac4e8cd216214a5042d4723e4dd5513635c5695b2865d4555a11763d4468a535a5f49da2628609d33cbb2da46c4f96f33a214bc97d147654b9867a9e2f2ba87aa2a2545e46b96e3ac798a39a663414740ccf41c3ccbf0bb2b689850d471062fc5d54f2363cc8984d20e3ac4a8d310a5690b1953354107a88fa6e53cbc9132ea5b4c698510a528529d641c2bd5d0a733c29d0b106454c7)
(k 9 37 0x3aa6e8695728644ca5aca41ce28952da40c028d51ea4acba83d2aa28421651c95a1a33cbc90335a3d46aaba1414dc458f31aa588ca9ad5849f8b2a7649c2851f09d61440836c668f510a509031e635c698cf17e114a08d51022c4aa88d14a615450bb3040eb47c5d21643c798d717e12b174c133a27c938a719e59452b4221abe840c35d652ec50d0d13a20c5041956534260c43d7321a2744359533655cdb2563ac50c81aaa21a604c2a8a1e69381dd6110635ca5a761632ec17eb1a6e4ac2bd4524e5cc9d85095540c2844d0b19b616e5096528626c2688b23658ab60b134cba94517e4344e8d72068399117730a1269586b9421d683855c9d43435cf32865cc2bc4997e1421e834ca131d150a09432562746b93f2ee1ec5b9b652c4a89b0d7304879073d44ec1cc2c457858976274f519a16cdb14343418c7713b34c4ed6f17e1a68389310719a5550333c1a93ac638b72fe2fcc598128633c58d7355c58c6a55540c5559115741c6b95f1374541a95d48a8b732a3cce4983614838d717e2ca8696751c4bc58ab62c635c79a563229d89585f8eb1e61e98551460cf547d350b282fd5747c3d85fab64546a88fa5e12a3cd4304fa2a9b90f1ea2366790309d99b2ec8a9b69a85d91520654ca793f2f25944d54757489a220cd13a604a595720e44c499032ea354608b127649ca3a82c68ad))
(br 83
(br 144
(k 8 29 0x1351ea1949f88126e2148889515627c28e6787990b47ccb25e14740c5589f25642d070939e65b86592612a2dc8192b10a444578972ba1dc408ab21636ceb11f2162bcbb1031ea2049f9372ae5bc8a91112622c558af1d62ec4292b1e623832cbb07a1d4469031f4638888cf2ea5e4a792f2564fcb697d0ad9eaa088529a2ba5050b294147654b194334a4fc9394a41c8f8f315d33cba95512a5341ea1a18e2ec8f92f27a6b81f5072164348884d4b12165f488a3e1961e86110a2dc5197e2550718e42c0c8af12e5740688f2fa1352164a8610940e8830921f42694d0498cb09627a6da6a674be849a162fc418c71544d43911a1944288f94a0cf40d4116e32a28252a1a2824d4bb3341554bc49a0623e3cd112ea3d4ad)
(k 9 27 0xd34bc878838cd1763165dd031155acc71ae32c7586595520622242d5115521aa28858b59a6238af9b615d51ceb10f35d2b12f12f454568b716252c889e6206454a2af20f325ea890f20e42cb28b753c1475550d147444ba8cd1aa2c4c69792de594a8945534126528c12e63544e88525e2dcab8cb15a2c44bd0b1e6a088399e08a23c6b8cf2067a84acaaa162569a8bf12a25e57c6d88315a2ecc28f328e2bc9a8b711c678d729a5e4a79654f436c4e8ad15e35c8196519a514a08cf21a3ac5b9071624d53f0a122a0cb61d470cb33cbc867a5e27aa78d7086a062844e8b115a6d835d153cc31c5f91514a4443a9551622545554542c3cc9590b505270ad12a0d221cb193751c9f3221ec2fcab1ae43c294cf16e0bf27cf31472847a89d4d44685cd3559c275151350f632c40d6b24e59c95861d153ac3d50711557c5683ad3524e684b293727e5d4b3aaa2dcb12961a708a3d4b798b26e5dcab8d70f6544c395f0b1454254cf16e13e7988393a9a9674f409a9564341bac60642fa064dc43881ad62dcad94b22a4446b840c508ad10a2c56325679a5e1153cc9ea9e1e643c9f95520665486a8a1e635a818b3a224fd790b28cd07a1d4ca9ad25e2c4be96b5445949f9850ea9e99942d1f))
(br 138
(k 7 22 0x7d09744c32c8b0db49c858484cb26e254eb21e116b589e9e647caa8759e645996a088321e19c169430fa0e4579532aa4e8ae9aa2ba9588d04f9165088104d52f21e13721e588fa6d8cb1ea35c35c97a42204508d50b110f22d2b0f347cbb08b11127c1134bc9e8d527c878d72ec4a97d0bb16e2fd412caa784e837a822825543a8eb2ec4988d28a5748586117e86816ea7851916509112162fc5788d0c2504c7)
(br 69
(k 9 33 0x28e35c8592b29e284668ad13a6b4a6a7a0cb17e35ca789d2ea2b4c297d16ea3913484638eb13b41cca9452a220e86846c52858cbb96550ca298b2a627d0313a9a890ab62b42b48397f1a62dcc18a53d42ed132a20899ae434a794551d2b0b13ac6393f07aa0e858a7875a0e9da822428f88f9e62064fc4ad0b1aa59453d3b26a8888f92b43c13d3d4654c193f2a61d4ad95f216ba91f484869a52aa6b46a9853725f4d09652c243ca29112a2534aeaf21ea051d0333c5f8eb20e58847135334568568f32744853b0f5206858a09ae2853d2b643c8f985102554a694522219e86a4e2360d656ca38a12869a8819ae53c5d91114b4341aec18a516e20e9d8bb19a2fc8d90d0aaa6a7582069a8a5195472964451f0759822846794131c4342853d36c2068f91121a7988f8bb42c2068f8c721e3cc8890b4ac4f46b8c723647ca890d44c41c8890d34c5e54731a614ce84715624c4d97f16e2fc9f91f1d646c32ca1b0655433cd32c42dca513a27a5692b0d32569d8a0a264348885551f42c26a8f9e620647c9597620e42cc74856b)
(k 9 42 0x1110d7484668b12aa3046a85f85f8528c2a42a3865057aba3a8f51aa5d90724e2165881bd0d33cdc97d53c094678eb20e48443cb14d42425d94f56c51d6528a26a21aa382f235d474844850d40c9d8135484568a31aa5d94527e30458a06ad853c6a89b2d62bcaf8c725e81a5628e93851cb113e49c3e84a93a434608c741c28e908d528a214659572762b49f8b713a49c8391b3ac51cf304aca517e2144ab2a2ac6089d16249c838cb2ea4eca18f542c434ba8bc88521aa383d5474dc9d8baa3649c978d544c1820cf184758bf4dca595b13550c838a3a265d51b10b31c6a8cd13e2b47a8b127649d6550425e35cb38db10a50c9f8956145689d19e0a526a41c9f86d2568db521824e967296674e69bd2fa1d50d31a44c4f8c719a2b4bc9ad12a354ca9752da3d49d92f50410d2ed4f13e284838c71565e47d13743c5056b10d514a68b15445349386ba5e41cbd96713a2549082ec609ea5745b9131ae1ea4e8c70da2ba3092f19a2b41d493aca2ca8d8d506796259c2c4a197f1462ac5f8af18e3cc8f1ae07a609754d5414f440c2d62ed212f62dc8693f554a192b2be294a889f89faaa2a23ea2254cbe94518e4ed1f)))))
(br 136
(k 9 28 0x5284dca546c575232ea63487927185554508529ea30a554868b23549786793a47c5686d027ceb0c7246858609162666b851574328cf26e47c42c368db1425546b8090a244d8507546c7983046d2341b49106d2b405929d2f22632c8d88b19e8188a93a08faaa234919ad2b4454f48b86084bca722a18e858ad10b46c4cc8b06a93329c45a3e216678114b72753d09d45c868a525433c2c643c7a98e35c7594e3cc275130c99432469f8d72263cc36a3e25ebd84fd1f22c22c9b8f52d68d8ae8fa116a9848c9525e47c4fcf51aa2ed330ad0d6a5e5391b0fa22c6b93322643d0305294e5550d5441e65dc978d728649c899032a6aa8db15642c4fd7d2662ba5d8759131b640c8595d15648c5d9152665aca98f54f45748d2ea1744bca552ca18a504b1d48d8650fa53c48847ceb1e646c9b9172541d5a536a674c697d2ba49c9990d2265b48a9752fc40ccf14331c1e68a8a56b411f4f4b590325e20c4514a2aa678bb0ba1d46b8c717e6b4ba90b65521)
(br 166
(k 5 18 0x4dd0d2fc4594a11463927141214d898531a5d46a94521e141435232a2574508f5)
(br 144
(br 160
(k 9 27 0x60463455634cd13e8b92f51cb788da7a31c838589952fa2445399622e7582bc8db0228e8b95a27a4a8d713a2140ce20d250ea24ca792f24e32c4f8bb24635c4e99e3029996d2160bb45c9b9431ae53c9393d31e1162ec6994f1462ac938d7077275130af3ac34c75a0e13736ccf15719e2fd0b18e13a44c169432de2ecad93d1e642c638b1113254cb55417692b3a32a1ae428550a234cda9230724f42699d0cb5f446a2a08b95e4e8c7176196568b10ca6b4cea062363acb685d886b2a54c569271d648cb68d76049991321640ca50838839032ce3aca18f31b62fc468c71272b54713a2ec4a835c678bf51c2065d8eb45c798ad2ae13e83a6e0ca65850cb117e6541e8250ca23456a7a0551d41e8a542d81226455750a7ab607b2ecd72ce4948a90727a07a588a30da20e4f8ab0cb44c15a2ec8b1b66989502c547294229a935a67489853cbb56c9988385f4f412ca78ea15a1d467aaa81850c89a2e2ea8190731cf5)
(k 9 32 0x2b429c54c2c455d8319ad092745c3350329e3a85b88a15a7990320e2446d9430f633c539370726694f21416e33d172740a1a2e49cb587d196d09622e899827c4d94f17e5dd7f1bf55c51cb124e8b853b2613ab5b2a17620e588ab13e162568c712a0ea2289d32a2dd2f5544680752ba9b9bf2ae5ada145d750ca1764ccbb94a14720e4cd8148c54c5db3a19ed68be93323632c55497a0620e91891a2653c2c5950b147c45d3f15d5d4f50798ad55422c3b85d9b62ba49d4727e31d17058a6eca88d0aa88d68479aea342d68d094a4cd25069a2e8a810a6542b57d45c5d85d1172c42ecf52baaa86522a294d699d246b682c44589713e0aaca89b146aa8ab08a4bc244cf10a08fafa13e65aaa5f8214c0aaa33cbab0a2ecb68c711a1944a91535a67452a1632a0b58a71d4939372ae09446b42ba93329e4945f84a99a35c3289d38a57caa9150a3b42266839ea31c4cc9f1951031d46386538a2550b0f56b53d))
(br 129
(k 6 30 0xea90d35a194da84a94e184a599d09a2147a8d51164fd410ad4cc1eaa08da12ad0883a8a43c1235048d90b254868a549c4355523e056b2a35c951e64bca394521e2955130a66420e35d3d5745048daca3723e917)
(k 9 27 0x1232a644c8a8916151719a27d2519e24a658a391334c45c508bf2262945398e35c838f329e50c85889a7a1336549197d22e4a84aaaa09b8979b69298522a0f4c68c292aca9451952b46b95506d51c87825497b2a48cd690f4fc554f35442164a8588f54940a14952f10ad689ea0e0a1664b198511a8a97d063a7a43ca3a8a2c849424a4549345c33caf29e13355d2735a5456121628a6689d10b2a251d53052d174948513314b5f4939a12da2752326e47c97a1a2260c725e22a93a7a3d4529b626e8b82dc8b90b0b745419e8b93d2ec4f5536b4a388ab8222e254c71b4838b28a292a3d467a7e1534f51b05d92f08aa369b95324e4cca79b633c6b83691544c454f321624a6586ba0e1332163cca39822c4568a519a9f832d1325442c4a8eb22e4fcb29232c633c5d9472ae214528cd0da6388a8af2462dc5d8a71172746789114a2c4569eacc85f88d8850852dc35c932944683b93a2ac41c3a96231c608ab84513a2c555024d651623040ea49b020d75545f90a99834d5763463a260ea15445c8d86797e428b1182978d6b7a10aa8855449aae4fc6392f19e234528852165f4ce96d254294ab8775142c449891145304b697d10a91828e5d95155c9f85f91331c51d2f20e0db24ccf0cf2142dcf349451c92868cb99552a63ccbb10a6d89f1a613e48ceb2a231c8385d89193a35ccf0750db46ccd2bc15e2aa4cc931744589f13a07d11627cea89d3059524a266be8e4aca6741b6608f322642c838eb18e184650da08a1e65787b18e2ac2897d12634c8599d254594850ea23448a2a86a8213722e4344cd7d13e928d512a554a289ea162165149baae71424a43c859751aa50b5a24645d1533a6047a95f25e5955d))))))))
(br 20
(br 36
(k 9 37 0x1b65b8cd18e5385f0f32cc22ccf13526ca511e4f42c8f21746a8111761348a827c41d5524633a87a6a44c8a8db17e6553547ca397d31a42cd49730bf2a2b2887a0e3a8c688a0f42e8d490755426a25c75454a6a1a081a6a454754f40ea9a8668c329c578cb05a1145f9152aa4b4a697d154a289a9aa5b4c28f516620e32c899ad2ba5448788fa060914d4aaa1a09a51d3d1661032c657499a6a5546d883a1e51c8990b0a54ec578550ee4f8869e619aa686750d0baa2833d6109f1363d5354b479082588ad09109f08f91e2161d64ec4790347c6193319ece91509f4d415ea393322a42c6a91305b9a68faaa14e2ecf51d41e45d15633a4d879b9a12ec296d06a9031642fc7511e30c6d98d2ea3cc5d94721645c599432da4348a9552445545699a589310829085115d2421ec4789b1662ac3583521a3d49a8cf22a354528e205285ba6a1dc8894d03a5142c9851e48a8251ea4f40a94e114908d515a3287d056a425143896d30a4348895125a104679311ea2225285d0fa3548a9021b559)
(br 28
(k 9 36 0x12223c454529664f42286b0aa89f27a36c2c51722a9a8b31353cc26a4e9d61961f43a9111226749713525ab88af0b329a514758f3434614b8867a1a5b9b62c49691122a44cc69471d63cc5b9710a745c358589222cd3312322e454a694528e2bc889a613533ca558453452857a4230c5393d09d5c4d70cb0da4d43e8c3242173274619662095d0ce8f513547c6b8eb08a4e98d27a44c879150211b45b85299d4342695d4c41d63b84b9b635c5189f23e1c42688692d2448888f22a4f49086d2fc4b47a94d2a25143e91127a4542686b1621622c24fa6a1d4ae9aa31c1c4cd0638cf1452c50d19623c2e9550fa1348a8aa8b31964e8b2a9a03293e4ea7a0b2a1a52aba08a574cd079b3a9889885290e7a845d1516636819e27d7d2743287526231c5f8b72ea4949e95d21690827c7aab21ec5b858a4645c3ccb32da11eae8630ea1b4858a512e584a894518e5342cd152ca6a9115e413540c9e8eb07542cae91f21a538d307a1b4329150d623c1ea4e96631c6690224a608529423c941029cc30ee2bc5d829cc30ee278410a736c2aa9891553c4c4cf1551ea594a994d2dc2769aa2e11313e34d170fa156618e21174d4b12741c4899aa0ee4d4610c640c6383d2ba18636c45c0764e9869a89898e22ac283aa7a262a786d8de13a7a94d28a18e6a84d06a12b30c5b8af17436c7d1355740682bc870f421a4e83a50845c5391f29e6b4029c50425c49d10d4c43698206a8e24e83d06a23c3685c49d15632c8189f35a514358db18e509021352749584f9964ec578710c636c818c70db484c686109d304b283d2e2574a2a8205890f1548587f05a27a2697501a5141e9421f4b699d2fa104a09110c2634b29ad2421b43287521a2046099ab48ad01f45506a58824410f154908fa44c3549a91721eaa835764be8972c44d5c967434d8d2da5448693d28a444b282515a0aa2282ec9f3d43d4810da1743a86522a4c459)
(br 74
(br 139
(k 8 38 0x4e8ba822a4241c678db1364ec9d554b68bca1a6b45e57d3125b9612061a4791ea0542e95d22231c5f93515d354508a50c22c4a08a087587599521e52c6d95b0e66b53713627656ccf21a42c7989daae49c2dd131ea4ac6390322216e66b52282b08588d519a2fd3513519a8f8668e20979a65b942b4840935142598c115a02e86995e40c5987b1d636c9d90f35a17e8a8ad2c4be93501567433c2505796240c6d9351d625c408791d436cf5179335590cd4446b8c70c2304348d51422c8ca8a526a18545)
(br 69
(k 9 28 0x10740cb115a2dc2c4cb0d23043089a90d2742751b2a213a8a8588691e62b45f89b2a24acaf13f3d422aac8a12a21843c8a51562dc4acb11590f23341e5071562945999e1792d2678a12566baba2824c4488ad246544ac92b6241212c48a90d05934c3cd350820ea389612623355918e35c50866ad229421a48559312444988a30f2334638bf16620e5290b33c9588693aa78127484b15648a92b2460752c53528a544988c70c26243c8a114a3044ea3e22a0555a46992b3922cc1e8c1246434c49212f25895107f1e448c349791b643c598b122a294cf1472aa1443683d0e235c4898919a2943f97915a304a8a820821e4610ac91f2fc7992b1362844b87918e624608a542c10f26a5b8db2826585b9ae34c388a119e42c9593ab5832ccf21e3cc6b8970b12b4859032221627a8a32623341b65f9150fe3c8690b7294608ab142275330d312226a3cc693822b287858af219ac48528f222a4f4638a51594d4559313124ad1f032cb119e9193514a4ac6b89d15a2ac60a061620f2ac8c142c4d4f51352841e4608a51aa5a51129c2749d99b2747a9ad2b6574578ad1825b8ab14a1ac6a8aa8aaa6a256798c12c456416e348c74ec53853c693cd3d12722a998488fe5443aca893127a3345b8c71ea245230b15e42947909112328e28c558c721e838a50c2274a890d1594c42c4699234543557923667820e58b3a40c7a89a8f52624346b8d219e4e88aa361b6bc82c4cb1aa4cc698ad166304669e6a089a9154444ac518a51661e45f8f315a18e508cd2223050b08a8612563c921625a9)
(br 160
(k 7 33 0xb48698b10d33cc36ccf14e48c9996e1b43e8730f52fc46c7995e2362bd030d32c43a92b13e1149a90d0cf2ac274a70cf42c81ad20b233caf0af2fc9986f07a1b4cb0af5e41962fc6793d34c2a8f50cb2bc7f07993a13ae0b1215e6a82bc819271fc678a22cc518710a724e2cc6d8f327a40c8690b22a4889095a31c0616558d334528c1)
(br 138
(k 7 22 0x1d4698af1ae1ecd68d25385d0c22048893515613a2465391126a574a98b12dc13632c3126a21e6789704254c858a35641bc859661623e82da5e49d35a434598a32dc889c90ba4d4558b14cc5f87995319e36c7585f92e1846b87d15934c53c5d2562cc9a91110228c348b20aa6385b9822624bc2e9112a64eca28c70f256589)
(br 62
(k 6 27 0x678d22745995109d56425c4e9562c441c5f9223d4a88672c46d90f1ae49c2b8eb12e2048687519e28c63911262334958610d22c8c1)
(br 41
(k 9 32 0x16121e33c978452da244c28d52e25551f24649ca38730fe554245070ea2768998d04a2b47a90f0e24c4668812a204cc8fa6a8791320616e9093a31c5f8b313b2944d47984a28e7a890a16334790810542764d4b1605590d224229c3aad206d8451131d448ab251cc490b04a7541d4f51421a47913e2b4959711595b43084b86593a33d690baaf22c840d5922642cc48a12c25889a89aa0e342859792262624d46d8c10d23c834b12aa814654c6d8af43cc29790a227c56913162acaa2c383c9350228b8a6aac92b13e2ac29d692162b46093a1644d4858db2a64aca19c128e584509620f230842c8f90f38236d9534240ca99611311e45093b2e25f447c8388fb6a9a979312aa823e9aab25f45890723644caa9695456b0678bc91b2c48588599a2b5210d0ab25a460a62089a623c8b1544c4aba28e42c8f8838b217ea888fa5609097eac96909d33c1d43c99a262528a153c28e42c598c717e334529512b298b122629983c8c23050d179162a2810f14e44d5123e3cc795e4348638a514227c568591563050b3526849a84bad2888ac8678b719a5386d1461c4488678f216e4e82c4a728436cad18214e33c2dc9aad26a8348d516e48c888591842e81646d8f513a40d592562ac608a14cd3d)
(br 158
(k 9 27 0x14e6d9031aa3346389fa1640c57897866a3e8886999e46c91af228c4e8639aa2043d8c11e442d212a64ac2dc5fa6a1622e8610d25a42dc6081c55915654c91a0e12f29c6789d246444489790a71e460a0625e958ad1032f26b8919b60de5651307f46c36c6683498e2745692b1422acb48c142c3342742bd031e45589b0ac8f2444a722646c349691ae2b4308ac88895a35c6089d0ba1848d9b654c44521256ec827c7920e5c46990b1362446b87b24236c5f8ab0a75a4164a1079354958c115ae4b0e23e10320e48c79102538b71822b46d92b2264845649d0a726ab491b09d184a98e096213e09f1e4c71624ac29d691422742fcad182858445793023d40a85d35a5a45b8538d22d26a89d09f2bc558c115ae4ad610b24629cd503a91b2464ac90881142e299a14e5b8ab1592c41c5951594d4568c157442c8192318e28433caf156304568b12d24ac162818f325e16231c608cd2a2754989ad32a164508f542cac92329c5a51b0a7445a9)
(k 9 26 0x4e82664e9511352c475867a6236c33d0f226ac92b1e646c6f1421a4b498909a8a510e28c3d8ab15a18460a062c4b48939d64ac51c122ac92b11e2ac5fa6a31c5098941c246819071aa5a4528879621a46d99e0f27994e0ac94e9192b1b50972c43689118233c3f89d33a544334790e22aaec91b4d4a98acb124ec2062c53518e284b892b2a662448d7953c2c4638ad1562cc2c5072da54c8993b236724b48538d214ec4a428f8334528d5166274a72a6184e09552d24ac558c10245590b11bc988cd1021745908a754d0877276624b480ea53d551622fca71a44ea428581e489af242c958564959074bc5b97d2464d4998d72f2244a70f22b47aa4216289b5221ea896114221619e42c558b348cb492b24244c6a8c14c4c4aba16e2b2678588c39961625b8b329c2742746791f29c45053a4226267af20de51cbf0cb206ae812cb74cc6384d4792d266826a6694e2cc2c8b129e308bc93534a52851ca76241964e9423050d079045544ac92b0692c545006f246a8a3e43c6a8a8a0636c798f2bc869059aa236c2c2a898e4ac798410a220448871382284608ad0751aa694d895d3826d4348b20f2aa8ab42cd48112d24d41e49a8a11821fcc495168511))))))))
(br 212
(br 196
(k 7 30 0x23eb2a7e3d4638cb2066b4ce94f12d19e56c838f529e52cd695156440d2715119e5848aa6e4ac584a892d48c294aea7614a9884dd150b1494598c713e45c958a5ae2c285388b93a408f22b24b46d12524422a67447c9b8b12ba162a392b19648c489ea3c85d159194929714841e4614a793a204489c11594843097142c29e908c325a29c8b92b2aa4c4d502ea4a66911282304568a1)
(br 96
(k 6 30 0x9eaca3291f06a334388f516217436840aaa654692c248c8b95d09d1549997d08a1f41a5312a24945c4592224b48a8ad)
(br 72
(k 8 41 0x1aa19d47c9dae63e83548b56cca8c316649c8b8db2ba9a93f1351aaba82a85a3ac5743519a5b4be93d15e5891321a1b4c686522a5942ca6744f51f2ce8183aa2e26aaa82b96636c86833d170de6b4c28a71aa1946190d28e4e88f90d146969790b117e354cea2a33a4b4af0868ea928275550ca09aa0e1861349d1ae3cc9dab25f4869750ca13a4ecb31592fd9d24a5b45655d22a4f433d2d3aa90809a8189f0da1643e8771b66b4c28b321a1955924a668f204f4a721e45cca97d11e16c3b8b330cae90d1e43e98502a2ac5d8d5204594ad05753d2c45f8d3216594369253d414cbc8d51661c44094a60433a5b49d9272fa2bc8b93d226589650da6b48686522aa085994215a88869)
(br 102
(k 8 37 0x13d20e9a8771b64ac698f322642cbe9ad32a675690fa14cd316e4cc4b8bb11e44c558f311312b4d4878f31dc42ccb08f2bc45d650484755a55d2c25f404aaa0a74d4578b70a628c4b8410c20b4d097d2ba5949eb0a26c5981d06216415541c8b8bb21e9a85d35a0542a8af2ba67411f1f55508a90ab226aa88655354340ea47cb98d329661487ad25446155911f435750d305ad1f2ba56ca596322e34c6d90f1e69a87126642c3e831154d684b8ba6343685921a594a894212114e3a95a26652852a62444485410ca16292881)
(br 103
(k 8 27 0x5553727a1741f436c8f2749886da1a2226a84ea3e31c34c8591b41c274c30bb1b4185274b8aaa878aa84b93e28c5792327a4548680d0ba0623390f1660f441c9185784ea1e6d90b0da2164f83a9861a642cd518e2cc7904f8fa5dab210f2164e8858ee36c638c20f52bc6d8f254441d411965941e50d1761161e8611d43e85793a46c3290f262454889695e421e9a9472365288b83b91746c969591662942cd3b11735425d331591f49a9ae01e44fab228e4d4a71d48789d2c4aa8d718e2cc186ac88f90f1647d0d20ea47d690b11042623c8c20f24d4564b30c21bc5d8ca2b2368ab09a9aa52a0611e1e43b8b326a6149e9650c20f42e87518e14a4f9790b21f48786d08a574710274b71b64b4818269664449190b13e43c3e85d0b31b440d3d0ca0f45dab222e348ab18e40925)
(br 133
(k 7 26 0x3e8908f2619650b14547a8650b12cd59082184388692ba4ac2c41d44e8cb36c45ad21963d51f1aa0b24349889d1462cca109093a3ac2748189b23e3547a92b16629c96a2e284bb1710c31e50f0bb13a5583c818ab22b27a97e05fa423a951196444c28b32ca4b43283d2b42acb890d31c2fca50839172564343887d21e2ec509860f4598a50c23d4638651562b481)
(br 83
(k 9 28 0xa123e3c8d70ee31c750c23d48381e4b117e35c5d8b718e978588bf11e27c8693516635c638bb45c9592d26243c1661a4d713e9791726a2cc9590d30c564af12f1042a85b8c216e3b89a8db15e184958b332c558bb1162849d2823540d327c45c589b60ee658659163547521e19447c2dc8b13e4f427d0725e1966d8839560b747d0d0db2bc43c7a8a115e6193a1b6284698ab1172ec37a0613547cbf0559aa63ad20a385f9e61165b893996ac8a11d417e4d46b8bb18e3aa2a0f43090f1aa4ac969310d22c827a8a9211863d47525643c598c732a6149a8d548c45451c4f92b156454a88c741c988839592068685f9e62ae8792d04d48b2c51f0b117e4b517095a2e4cca89312824b49795d146114ac9ea0d26a8349352844d44549a8b2918fa09f1d4c28f535a1348fa221a60a65f86118e2b23d94a043ccb18628c96899a0613e5993a35d35043c9d09a30ca38ab25612c6ba6a1a8d51761f42c8f502291f274658ea0ee309232221941e85b94231c8107522e154ad)
(br 138
(k 8 22 0xa78458872842dcb1117274b70ba25c4d4c309b2c4758ee0b11d43acc70ca1164e88723c3883b8589163e8588af06b9070ba1bc888c715e45a426584e84e88b9163ac4b8af25e30cb707531c2e87d43423ca08b12ac32d590970c31bd6f1dcd71ea4ac2dccb2d64e8618b126e504ae94b1d64d8d32b217434c7d0d72ac2ac7118e6d85797e26a29e4acae91715e59488916186508ab17e31cd51462cc14f1d630c9d0db32c4d8632dc26c8b0cb28c32c6193d21a5784e8d72cc27a7990f12e5f8588fa2426a8f2478f525e284484d524a22c5185d0c21f4274c32461c4658ab17e31c5d9112825a579)
(k 9 32 0x26e4b8f516e32cbc8ab14648c958af14243c4d5510f24449892d0f54941554d486962b2845cc30b71034d44d4c30a30f24ac558974341d5250cb34c15e1543b8f256425cf525621e9a8ab2fc25ca12c463836c17e4f8a13ac578d321a589250a628c2c9590f425c6151c22e3a8e20a39072a29a92b1361e454451af22f20795448f0d65bcc093b1765041e8ab1428681e4770fa908b32c4438711743cc3c834d075645995121e49c8992b1421c4b291125a4c4d5137262368650db19612f554bb11712b28232c7a9764fc32d0724e43c4f90329e9a82dc87a6a3d46d14f4c4a890d1664b49d08392732c4d4908f525626c27c6d8af09f41c8193a48c3cd7908b354c30af1dc22cac9132fc41c710458f22c835cc32ec44c5a49792726a614838819620745789f0623542c98648ca10b15741a4aa9032461868393f1034d490a9e04f9969a91309d3d4ca8b4a061c4919551aa5e54109f494639114f44d47a9031aa1964f87d08793617e10f564cb27c10f1e4f525c5e43e93a0ea869621ea388554ac8d724a4348d88b2462fc792cc2dc8b97627a50869156998578d51161f45090325a4c4638d713134ca50b7087ab245cb29112a24b4d508b1361f4ae9510c22cc99a6a2667a8658ea0c314a2cc3a92f0e24e89b1fc5588f18e28432925204226588cb15e5448391125a1943895a1160752bccb22e1dc9583c9a62746b84e8fa09a93a1746b92b11621c918f25988b88226626634cb12562fc8b9aa10d1d4298f52ec2745b8c21963886903e94f22e4e8f50b12626989e97eb484845f9622bc5d8b309a4446b9652a21949695a0b70773543a87115a2ec9d1161849288f0fa408ab02aa6a2cc8890d0b254434d1725a354a107d31c2dc6b83f97e31c3a8a12951f)))))))))
(br 102
(k 8 37 0x14211723e508c72ba34c8b8eb1b63cc878aa4356908a44498941266545352ca5e45449e935256444988f2484115250c21b413422e47c585071592a230c99bb2705352f24342089b24a174a0962634518710c225c7d122204568165591942c49a94a2422c20bc8bb47c79ab226c618db15e32c95957342584b493d5543495d38227aba8bcaa22c243565135104b12222f2529412621b44082c5592447509e83a93527aaa96d33a6b4ae86d2caac96903b962574869695848898528a1141e4651792944f5c128210438931102494cf0135564792fa6849995102a4ac12861434929621d4b49d50b16b4a68c2a7a26a88886b8226a368410e22f250931282484408ad7245142c5250da2849d84115a204b494d28248498b121621e4c1)
(br 103
(k 9 35 0xb714e23c6584124e27c989b621c618a30d72cc3091b1162ac36c8b94a09d1e47d10d242e08bca3e09d45cd327a14a858598c30aa3d49a8a521e2ac6388b07a1d471043d790ea22c9e8f26a85110b16636c8117628225e868f523e2429893d29a1b64ec8f8cb42c55ad206193a2bc269615647a95d102488590691225c42c90d28e2cc2288f0aa1f45285d2d20f4244671760f5077435592d21a50f0bb47c29a3cb8246c9e8bc83108a4dca29c131258447c3c8f510e26c658912c2574c4937554348b32d22ba3e89d30a2d24f8a51152f28687aa1e858e0882588674244878970ba3c85314e27a0bb29e9a877122484ae8d55642a2bc91f3d41471e559122e48ea14ec489d2c46384e96626a3286d08f87aa5a504b096d2ba0c35846a93aac9111f427a6ab820ea2082bc7514430c611560ea52825c3a8f251c879551212bc638ab1765142895d4c43d45287d0220944386128222c638bb1561d47106b93a134810d25a503045c7522c0b23a8555410754cc9d93d2465146a9ad22cc2ab219c4350f04b27c48461059724485c10d222a3e9690820eac48bc9171864f4559411165a49d1022f2528aca6a27a21aac869a6a104288268bf13e48826c791b48d84f94a276c49412d25756106193a2ac7118e83925)
(br 228
(k 9 38 0x1312166148b94522a47c9988b11f34c2747113d5c42c89e91f22245430d51262514928f50b21b6508274b728a0b3274c31b430c8a91721a3cd0b5e421abc83a8da6388a90f0cb47d3509d2166a81ae61a624348f91133a5944593322e1348a8d516631c811e43492b15614e45c1162426593b4c4be9850538cb21e4bc9096e9a89889b1b429cf513b15e8b8085312aca696506d9962adc110d0ee5084c4a727c0cb4d4b71d61f48ba3e4e82e98e1c421e9a902142484d5036c9d242354c318e85ad219f0c25450d24a26c9a97e1711dc8b8a114e27c4d97128a2fc2106a3484e8820342742531a142b29511352622849082d3122689589a9b63284f48b1742886a8c21fc1044504e89aac243c8589ea2a21ee0890b3a13a43c8986d15e42c818c74c44f4450a15c45f88b9aa444690a2262308ea0650ea4847a83513135430971206634690ba0341b64e84a1148892d2a21547d09d2042043d21a4cc9297914a5d89095a1074d4a292514a2ac5f8bb15a164c49412422049108f93d17e29c86a6a3547a9613125449992522a2b42c98222a17627445c9b8f24348f8b49a62944884fa562d275a6a22a7983c90d5141d4aca82147595251354b449413314aa28f2544a193b13a4b50d0bca8a1d4a79d92ea5b4c294d0d2244591aa3d46143ca6a5a4a0915256b88ad09a8b24345796d25a3d444c868f51d4959250c22b44e9c14841250cb514790ea30c608bb13a8691515a2449594125a5a490b1213a45441059284b1)
(br 236
(br 96
(k 5 26 0x1352369a91751c9d92307147c3698d10242cd097d1354c45550d29e624a091125a494999452a245456859)
(br 72
(k 6 28 0xf24b4b69850fa0cb4855527a36c1a87528243c8bab2454928f52c436892a1a13ab09110a2162529890d2162e08454791c450881)
(br 106
(k 7 32 0x8a9093d28a4449681d26a1741e94117629c2c96910333a3cd2111f40c859512da58416eb8a7aac8cea8243c8a85987d6b41649e91f4d45289993a1165386925645ce0969161624b10ca1155e46d0555211e44b8c21442744126214a5e4a084510e0f4369150ea22c7110226a29ca1)
(br 95
(k 7 22 0x3c94d25a4944d88b2824849a84d27a4545d9690d28b93510e3c87d2d24f92b1e626c8782b29a93e5d8ab09a87922a16c5930a094b492e07f0f249c5987d15629c4d9b67a88ab121ea928bc94a07936c4584596924a21e45cdb1ea29475256578b895a588978a20d22089aa6215a3886d)
(br 99
(k 6 20 0x1354542887122e114438d247c229510de4b43d88b2163a86509f135294519150ca5383a8591f49283a89a14e3082c902484a093d)
(br 101
(k 8 24 0x54d3530d5906948c1e4770792465783a8821b627d892165044588a9422ac43c2c28aa6a4f4c32825b86d8972ac4acd31472bc8f94f0deb48558e217442c8795126628c90925077454ac88b23e3e85106d18414c5904b87b04527c3e8a311e494458871e438815256144309692cc274bb26a4542aab20f49692b1367049e827d595845649d0c21a4a0881ad22668684d88210f25a45420e3ca1a275590d270495887ad226a208ea1791e58914223643c838a3494b115a14f2d24ac6d9210fa22cc493a3d4a28650e22cc858bb2660f43092515a16481)
(k 9 31 0x4ea2e284d32dc288612a24cc4d92b27a1c45a49f0ba1ae3e90b0a13ac819211465e41dc5090f13622c790f51425983c9070bb5a441c3b8971364bc8590329c44d2507962495962169117274bb27a504998a310f27c4d85d94e21ebc9250a70bb22a3494124a4f41e8590a70d3284b12dc2852736c0aa5b95a1ae08a5d86bab22b48111b0a1136204d30fa1ae5387121e2665190b25625ca50b7282558988b117651445925242164388a12f216228422c791d4274b30b3194528ad2bc28423cb10a123e0751e48a93529c1a52f08f2bc9589b34c04e9421e4d34548109f1f40f22849d2f211f25a2849d5549a8810b26b85895a51434d251561ae59834d1f14625ca298526a42c5794a7983489091725641c869111e643c318770c25445994e174289250b22420aaab24781ea6a29d471475445650f13a24a50c939172d216944c3ea8e29cdb0754341e490b12136958b32c4a285789b22641c3089a9590f2588699425e42c4899573cc36d0f10d624434d70a11b4564b32228a8710564b15e438869115284958b309d27c16e4e8691b4a28588db0ee50c598d74d40f24b9164353308b962162838ab0e25a4a288a91125a4c4d694243c29d2b1592425142c93e8582c5153821c488941262274c292d28a4945a421e509b63ac918f32064949e9332a253d350754841d50d09d1844c58908f5e4bb0712b456435c79204c3)))))))
(br 72
(k 7 33 0xb0a0e6198528e42c8994522a4b4868591e427c6525e1628b8b09661866b91115e47c2c4d302a2941629a9150da5f84b5350b26a865a425741031d44848a8da16432d0d1e42ca3a9252fc4845f91f13e3d42b93f2c2594aa8750c229c4e94d28a45c8a86d03a504889aa13a52af22ac2c4ad0b12ec34881)
(br 86
(k 5 15 0x1a61dd211ea3a8971ea2ec518e20f448571166544368812ca51496865)
(br 96
(k 7 35 0xb11a632c9396246c5fac2a393135a2628f858a82256b898d1314342750b2224b499827d354f41f420aba594a883c89a1444c4610ba2041e5450b24942749a805342604889412c20843e8bf1662bc289510c20f42c8ca0422acae92d28a494889a1302504a886b17e2cc5183d0b25846d09793d2264349d2161942286d2ba494999410c26342c8e213ac4915)
(br 106
(k 8 24 0xc33cc958ab15e2fc5d82ccf322e4ac9a96217e4590f08b41c1a44f8b321e2d25090b32c1863c8cb1664d47987d3125745d9690b145c22d2b0b313e624a13ac45c558459765743c86312e2fc5195126647cac83d96627c2c9aebca9a5886d2ba266598412a2584a298911f4b4a0858a6a27ae08bca1615932c9a9410d21d4592d22ec558b49424450309f2f25292122eb483583a5949e8b709a114329513121048185d0da0f43a89f1462cc3c8a52041f4878988ea35c2695123e6244f86d0c22ecc7)
(br 64
(k 7 35 0x7521e114c338a53c3b88f31a3ac6991f16644c9a90d0f542c2695d116ac9250ba1f428c6d07a284558bb0aa92b38a30c758a324236c7a8753122cc9d454328196208a10ca9a8bb216174ae98d07a515c10b21424543c98e2d238861)
(br 62
(k 8 33 0x7113522a29c348b330c288610f61d432d6911525ab09412761a4e091f136494cb2561d43d85d1e623c1dcc309f5a42080f27aab2818eb1591865e4928f522e104db09b10728d892c43820a30eabc9963acb486913a589310b127c11e589b645c8f8b30e24586192e09d27c758db2ac27c27647c36921274798612f28b92515628c2e89893524a544538f32f2879761151b69a94d0ba1d45895125a154928310a7434c48b328426a51c559132060d4329766242894d08a1743a91f0ab32c478459361fc4f811e5da2e51c818451e6539332a228c5987aab24942c9ae0ea638598712940db1ea4592d24a174529620f24786d26226c638970e228cbf)
(br 69
(k 8 31 0x8ba6a4345393a142859110a13d44c5215a4818eb0bb1ae284309332a24541e84d36c22816e8b8f313e19c9598d29a59569216142104c48db10e5d84534c3ac3b3cc5092b21e44c3393a22a619110de36ca19451a47a82d32c44cc7053cd74f46588731a434268ba28c578b303ac87a6a4e95d25a4349091507a624309622fc289252f20f32c4c48d31462fc4d8c713e4ac6b86114e17e7a8f208b9ae5147a90b184a504d89e99645c898971313ac6996e19c19822a4d4968f31e45e55d2d2274cb16945c958658824841d6ac8cb08f43c6989d07926c7992b082434c317925ac49621171ae4445793d1a45383d0c232c20834c9d47c289792ec34c3c88f15e26c504eb26a1965d90f256104bf0a729429cc71d41862843f8b323e13a4f9151562bc638bf10e0342283d0c21b42e9792ec71)
(br 67
(k 8 23 0xf22cc818db082184658ab13635c1e49709f5a45186524230c36835c528f242c8f830c7929c1866d9960c31e46b84b21e1548f93509b1b452a0626a45c9f1211845583b86195e29e242a099622eb290b0559962bc9f23eb484f9624e83f98e1443883b89a93a4f42688698e5441dd1f2162d25889a93e0d41547109d6240485d0c62cc928a52840638ea27c8b90730a3d4a28b30ee2fc228651e4308710dabc9151648b8d71364bc8f8bf15625c318af13e4456919640c868c71660f49285d2f2294bb)
(k 9 33 0x1624d986194209311ae0ee5b8711032845f8bb0379620c4868d714e1149086517e2dc29c9d5a41424e9561625645907513643ca19130e21dc2b230c538612748587132c0f22c25898628c388b70da1ac3092e0f42c4579e613a50829c508630d23c87b15e1749e9ae4ac25c6b83f89b11b2826588b94214e858770e24ead22ac29c5907994e4dcd300ba3d9111a65149714e2bca10be2ac298b71621cc958a32f25d83d45386926a1dc208ac8b22ec751964b4958ab2fcdb04b8388ee5f8d713a5281e626a6193a42c3185d16229426cbf1a63c9632562ecb49660972945b8ab22a2ecb498e06916614a8b87b09d1bc2a87509d29c1b634c7f19630c519ae31c9285b8a72847917e2164d88b821ea391f274a71360ea858bf18eb485091728230c9995124a1143297914a5d85107912e1a4508a71662ec34ca52c49f0348b302a27c5093a4d4a292517e11717e30c9b91714e5793b1424b4909b641c759030aa3c8b326a18c4f96231c5d88b85882a9864348587f0f61343189f28436ca7242574a084e9354c4b294531ab480c35c4bb4d445545146624ac86b17e494598da030d2514634cb28d713e1ac858a71e48a8555e4590bcae21b43b8151761bcc69692623285d8c21442c44e826ab089b36c4fa2e22ea78d32f2174518510de14e34c791592fc29c699151b66384348189d2c5410c20ee1e42745d83c8da0f2228770c22fc288b12f26d820e90915262bc8b20551644b8a10da1846310b27a4f89a98e6185f91f1421949e8c74947504e97647c3190b18e18631c868ea454a095d0da494308a308a2fc598592b2388589562948f)))))))))))))))))
(br 52
(br 80
(k 9 30 0x22a08f8bb24c8787f1e68a83f86b9769e9271aa32c358ca95e4587508f90f20e4596227426234c6b93d2223cc819763545785892a1d486a9e11f4d49b83904a4bc8791121a634b294505553ccd018e55a0e40c5895f10e2a94d10344419d3d0e6554a690f31a5943a98e2c50b0d31fc4b87d0f621e20422d5d12a6a84a84a0d61e8338819a65d88393a2bc5744f51f1354bca290f222434b299a0c742cdb1ae0cd47c958b13ac15e8f94b24e4bc6d8d71aa2c4f329c2546989f23644c3693d12e2bc5d89e91126a51cdb1ae3542ecc72dc15e58cba967454204d70da2c408d29c9d8859768a9110ea0ea5887d34c2dc9d23640c799131b63342dc23c3d87d13a2544385d16e6d89b0c734c2dd1f12f45486858a1e1a631d071473cc274d503b97640c8399a9aa2e2aa3543690728a594668752063d45894d0d70d720629c6a90225cba8cd13a13a9f8aaa9a3cc5b9651c149c579314f442c879b60db3d4ba92722a41c958d515e1f4a6a362aa8b9110af1153cc8d9032222c46685bc889b67a898a1e0f52c453a0e2bab28438a716e1472ed5d12631ce689f12b4542e85399a27440cf34f5350a71731960d65789d45429d670ba24c2dd1313536ca68cd434c3)
(br 176
(k 9 29 0x10b4f49a82eca0a623547a886a7e2eadc89f90f624d097d2164ecd69110ab21aaa94d30a24e45c5b86985ba2a4a9552d630cada6a26242ccf0a70d31964a89899e578af1ea4dd352a652c4593b31a3cc4d4b713e53caa93111525656d0f1564fc2ac888af49c3cc4795f2223d4499532864ec9f93729e30c579961155051313130a6785da166d87989da0e44c2bd2b17633c9f94d2169e93a1274f49a94f1862ec8794d09a5143e8852226689e84e976134819132ba53443d3121a5148583d31a60850c30c81a4e838bb30a53cae85b8aa84ad472bea191531659c4f8959d64fc60d074d493a2e25652ca195b2068789e9e61434549d99e2ba4fcc29172aa6650b10328243d1310f5344f5452c4454cc9532fa6148684a8958fa30c8190d0a39630954acaf2765cc8186d9ea182ad90d45c41c41d151e636c869161ae22cb39432061b6274c32ba9e86d90721e2dc5787a9a89e90333c45d0b1035344288aa220af116214af8f52749b89319e53c2ea4ea1a1f48793b2162fc8195d4c4614ba8f52351b)
(br 56
(k 7 35 0x44c3794f3d49788d22611e4b8d345c7588b9e642c45d1f0c343ca693d08d91e6783ba565d845cbb26c45c6306d91e608cb0af0ee8693a11e42826c19e5d9160946093a4f4469aa40c0d644c6d8cb27445c5527a5141a86522a21c4188f0cf22a4d83d2042ed5d08a03a9aa504af2542064a8ab31c28215e6792a66834c7d0ca4dc9389b27a35c838cf0bb36c30c6b1075041ad1718e13a578658c70fa8695d10e2144a84527c354bf)
(br 64
(k 6 15 0xc11074d44a88fa62131254cf2ca5341053d2dc3e84f4450854c4c31821826a85b90f19e47c4f8db22e114bb27466915)
(br 212
(k 8 30 0x2bc45a7a3348b867a2a5394111f0494f4970da2aace8d7262208931d4479850ba1360754d49d9161b45d9a112e3e91124231c2a8f510a1948682fc5b8ae91b22642cb133a4c48688212e8a858a1e0cb454f300ce85a5649ca721a20c8798e35c4549099e444d092a2166a89f11714719649c6d86d99e43c36c8390d55434ceb2dc36cc31153cc30d2b0fa21a55824d4144c16e6991b2563ac898cb47c2ad0b0444db19e43c6baaa44c4d8cb30a594bb0cb0cb30c3e9370c317612a9594e5bc49d0b16b47c2548599e21aa784a94f4bc1761966d893454c690b19533c9d8f550449c29d0f1265bc43d1b0db30c4bceb23e57a620cf45c618cb2825885b8978f318624d1b1620ee578504f31865384a8989962c43788f1768990b0a747c35c61a0e2e2a785d91318619c8f93e3544c4cf4f49d0b2ae21b487927256674b69a12fa6648b85508a654869850fa444a08f52aa354c1)
(k 9 37 0x3d446827a46cbf15ea384b19e588f320644c98921104c690b09e962a086b0698cd2621f46788249840c798ce6b44687329c2a8a084a31c2c50f1ae4a81147a92f0ca3e90b0da5149e982435c1342594109151aa13d1ea43453845a3e33cb7216047c8b08497ad68787a80a1f44354f04a99654c9793d26a26a43cb72bc5052b12b21a6080da1f4878426d90b30e53c899992ec1161086793629c3688f08a618a788fa6a42cc4aaa13d3d42295507a87d35a56ca98c32ae5b49e8f321e6943292b2aa1158d4c46a96512b5c4a6841c35d0f24268ca08829a898955435c117118212723e9aaaa8b833c8f92b4c422eaa91f20e654868bb4d44c50b29a4448abb24e83d04a94e2824d451c30c7a92b08b2eca794145432d1f21610b36ccf4c4b285d85ba6a8b833d312aa5948f86125653c3ea1a29615b4d5313044d44d461a62504ce92f2bc9d0953344ac7a89b19643cb10f334a6349095d0898c32622092f079882538254a713a36c898c32ae6e45fa16082ae883a4e6845c42c57550413a63441485c129e3553d2223a829c2ec194c31d42eccb10d304558af0cb0744358d1215547a83e91321643c6792a4e88d17e5749f141113053a4222cb711a33c85903186988c719a1b45f97121a594c294522253485))))))
(br 180
(k 0 0 0x0)
(br 160
(k 9 33 0x7a8ea44c658db19e20e7a81d4af4344cd352164ec81aaa2343286d35a121435cd3924b44b551048aaa5457528a2425697d2da4f40fa4d41f4a3a061ea4ec2e98d29e5f4b2aaa20e7589ba163cc3d5131552cc2ec4193723426e9a8da26a4882bc9d96512629e46a2a44c25e3a8cb554ce9370754d48184507a26a48a1a5892d2da1943d4ad1354f5a902ea67a0e45c569371a63ac859271e644c498578f32261744990b07a2b55515532c489621ea2296d2ca194608aaa1a5148aaf207745422a868cf26642d651663d49e8d715a26a3e90731a5b55d10a0aa44c9688504d4ccd686d2da574a28f52ca4349a8cf22a4f471089833c9126a2dc60851ccb206698eb41c7996d2c4b292d27a1ea33d5d08549c5991518e1c4469aa1663053109998209f42c9194f26e6584fa0e4845b93521a2ea04592290ac65b47a94f12e48c9e93525e49cb10d345c31d3b16635a4d4869b619658c42c9127a36c9384c54724e514c125e4d48b82dcb127a9d845cc726a36cf50b13557f0a396245ccf04349aa46304b691713e50c498bf18e4550727a10751cd32625783549a99e10d51c9f94326e5449a8b324e53c9990b22625ccb12228cb693118e3044d4b68c74f5031a91824c49792719e2425789e94740cce860aea302488639aac6842c0cf2c52113e4dd071662dc128db0ea49c9a8a312e6592f18e2bc8b9312060c71664dc978a76648197922e6093d276aa88989aa2a45c8692119e6b840d270cb4549090d22645c4dc899172fc9d89996e26a1d48186527e498d53cc4288590710a35cca8f528a2446d93d2b495)
(br 36
(br 144
(k 8 38 0x1a536d8d0ce27c818cb1a52ec2dd352ae6b4a68550450a715551c4cc6751f45c51caa93318640d0b11f4d45ad151033d475654b683d30a22e2bc8a91f19e4cc6988b1962cc32aa394e4685785d11f29dcd07903433a3a9aa0a7554cd0839aa1748998125a30c8b82d19a0541e90d2da55460515244b108a83b91527c46962354b68f511e368650c688a334599852da128302aa8910da5895a12226822d0d0cf4548b98d20e2b4899332da1349a8f51aeae88510209f11e244679951663558d1c4335311643e83934210410b21ac69a11d4a5)
(br 60
(k 8 28 0x135056d954d48a93d35a4dc8992325a588588c318e228544754c45358510b2623288d09a14a2dc658bf22e0c4b29331861dcc28251660743290b09a1b48a8821c46a808a4b85343c451ea9a8bf11705fb2286a5a4f47511551c3d4819860f41664b8da053b2a2cd3515413e9a81a1344348d13527a13453845614b11221941352c49f3543893116429c8507a8a510a23c888ea32c858c322a234c28b31aa1344890d2041665290d1962fc6a84287222c8b9331861b4489151f41952aa6142a897322589654d441ca518220445ca784d4344698d29a30c429310fa444cd029c8ba2a27a33d3529a514388b21f445c8d0b10ea868469154c418ea896528a3cc5b8bf1622625794a2164d48a8820cd644a68914455d)
(k 9 36 0x14e0ee6d8c88ec88729c3788f09e4f8cf53c358879b614e204228cf1e658c7a8d708b20d330bb1d632c5ba620c0a069e869b2225c6d931335351d45f8c71660ea6a83d075174468598e21020684d06690222c3d4b1614328850cd046962ca92227e13d4cdad2b414e114c1107454aa8b72266a4c28711ea3545784dc9f13533c9d8d324642c898f31b62cca694525a174b117e1943341559524442847d852b4304ba92d2aa354ce84d0ca6347a8bf15e214654ad4c56b01ac8129c898b72da5345f85d286554a29111ea2ccc28110e2094268d515e20e5886510a2445698601dd811076447a88a12c6b92719e5d4ce847c7a9071d46b858b22ca8b309a9a8bf2da634329450b124432a8a88109ac287122221456a2e04b88b15aca91518650cb10ca5146a8f52da23c989850e2214638b311a3680ba3345542297e09e55c8f1962347513530c2bd4507b16e32c6685ba6a2166785baa20af2fc66a8e26a6189ab520f4a294e534b108d19631c5b9311ae23c5f8da0344884d0aa194408854344547d0798eb20e31d1519a3d45782c4af12e27c368c711a42c6b87d40c87866a2e322a294d11543425e45c3687115e4343eb2288848cc116e3d457a622b55d)))
(br 172
(br 44
(br 70
(k 8 28 0x28a21e4bd1507d08a3342a8f547c5996235c4f88f90244c428ad0ad19a33cb194f21e35c3e875332938b894721e35d330cd0c34548197510a27c3e92215a88883a2e0ad4f48a8e20af05d51736c28d03196a384191628e6986d1662b43d48991f1262b44b976113614912c44087113e31c6685889a194134854842c4a2a9a21644c598a729a5748693d22a988d50b140c6d94521a21c3887d26644c8587532c9889f1662b41162bc6d89324e23c8996243c9890d16620c4f8aa20e368a392e28c434839d61aa6b857a5e4446383c89e90721e194418a331c5999a15e2b5170cd20495)
(br 66
(k 6 22 0x5393e28c2e8d310206d97e45c9120e53d0b2223345b8c3664b89850930d730cb6891484539510539960ea618cd12145c48531204a295a13e30ccf12a3543c915)
(br 74
(br 102
(k 7 20 0x10a7aa8a3e2049990728a2295521e49c86b2a0b713e9e9274d58527d1f2a650c8692704a4ccae95521e4c467af226ad68cab1a022be92108f9472a648c99a626344c50d20e10290853a6a24e16e539114f440c1e51115e204cf1d41d4538fa31a2bd17)
(br 188
(k 8 26 0xc71824dc4895d2664bd3f22a28c65814ed6a7e9892342c5b8d712328e4bc518aaa1629e4f93344c57863a1e0bf454978f519e29cdb0655ad30a5d4aa95d42c6d89ea4e48c489452b410b08ac28c74f42baa79573548986528a4cc6b90f0fa8188598e20c6b95d2864bc518f526e2cc4cd1322a43c654f31b6608711221f436c87aaa1aa818cf24e888054a724e86847d4529e194888ad21633d170859624bca18d71aa45432d1329e16e889030bf33c0bf3cc372859a62667592713f33c33d2f1262bc819621e51f06587593747c9393312629e8192f0ea588a399e162569150f2298652621627a8568e231d21)
(br 62
(k 7 28 0x242545210aa0943a87f1266343c95126a43c6b88b0b33043888ab228f899aba0bf4846d8931663046b95d2a289847cd313533c2d9030e235caea0e17e33caea1a20445420e58825a2a4dca8883a1a2ccd30f2244a71153d4544c707525c454aa8b319e4dc9398d2064349082528c6e43050b09334c7a9030a336c6789f4c454511)
(br 96
(k 8 17 0x2fcdb0f31b60a6879071d634c9f0b12dc2b4d713528c32d031030ad42cb30bb95324c5890b20e49ca286da2a27642cc7107133454988b32065753522c8393b32c6b94725e4c48881bc45a2a51c9b9e61e68983798e13e41ceb13540c4f4db13d25e4547992726654c2cd310b140c83a16a786553d4fd1113d4c46b8f313d40cbe9451234d440d8d0bd8a327a2bcf31624448594717d4fd1512f246ae89191f27a9b863885a7a32cd4a0e538a98d728e8a9550622dc56a3e3d48999d11f6549b92735244517)
(k 9 30 0xdb11e0ae6599126622e1bc8885f27a5f95106f25c45c6b0bf28c568930e2204122658b30eb1a65f85f94641c6b88b95e4c4568454b1122434a2afaae85986792e0b14cc8b97e3d4388791021621a6998571ea25c6b8cf22e4f89322210e0cb2c47f0d624caf12728c988ad0970f22bc756c422615e1b63cdb145c20e44ca293d27669a6658886b1a0fe3a9510d515eae911262162568378f228c4996e36c6742c979172463aca393d2ba25c5f8730f63cc49962444598bf93f26e6349993d24645c598cf34c5b8a3aa228c569310ad1d43c94e31c1172660876c459951645350aa3cc6c5151176e41e61e8554846c49710f0c44851310f3d43554715a0314d49f9512aa4cc938f5226d4890aba5887922216340c4b97b2665149f95522a444899271d63cc5686796635c4d4bf1b631d3d26215e389164fca395d29e25c2d90324e2bc978db1e643c53d1310345cad883b221264d424d0b12e2cc938af1473acc8827d2140c878f310b32d1f1031969b8b98b8a6aa286daa258836c8b9627a8ad1021c4989111111511a68f8899ae23e6790711140c63857a6223e938678c748c58d354f5950b72b629e16716e2a87334c730aa1bc7589f06a12c4398d45d1f0d310c1fc2507f36c22d3b2061627a87b22223e2dcd50ae0b734c6b1461aa4083f8f235c0fe4cc3d87910210c8693124e25c888aa65822ae29952da5749f95128a36cb10db4f48684fa6a25c0a865a0635c6a87b1464444093129c29cc70af1d445)))))
(br 188
(k 8 39 0x578ea29e55c7aa0633429d372ca588ad24e1b638827d851b45c4a98d722640c6d8c310b49c7a96625e47c918b11ead68589530cf40c8888395a3d43892719a998714d50ea29c6b9072222b4c294519aae8c74f409a58a1a04d2c5170fa06990b20628c678a797629ed28a7937654ae8ea52c24653a0615433d0726e2fc9f89321647c30cf31033ac5d84faae32c40cad93f34c41c5f8cb0b57551c1e8438f51f4229851225f44dc40d2f14f4fcd50da58825d1f1c43cc7a89b8ad28c3e89732a1c5330479ea4fc9392f33a6149b90d14e2443d4791346696d10b034c7597e8f9622168883a9261621283c9862cc2c4bb18e1b6678cb0659a628c4984d1f42e90306d92f146589ea1621e83e85788595a25c638db26615a8b87d1d46590333467cd512219a3d43955432a421ea51432a9a24298915)
(br 212
(br 64
(k 5 18 0x9e91f24632a8892730a1f44f4819aa2ba5d8db1315d44f5550a72aa1b699a5a609172424349a891)
(br 102
(k 6 22 0x2422bcb898511f434be85d07a09432c798a30ba3e90f2ca245551031060ea8390f0da03147c9993e0f21f45313330c2bc970aa8f258c9f92257447c83a7a9a96213f554ad0c2a3e56d751211c4554c10754c488865)
(br 174
(k 6 28 0x85890a2a5949f8ad26a2426a87528e30c598bf1961344887d0aa1148b985226589352663549f8712ca3042c551322a7890ada2064d442d2f1ae31d3d12141c4fd31)
(br 202
(k 8 41 0x9f0d347c67b3a49c7986988b1ac4390b3223a82592630c1d5472265b424253a1a11e1a83e9ea1d649c798932b644c8590f28c3d40d08f25c23e8b83aa0630c899470bf3cc1d4550ee43c858f25f432c450578f54844980d08a2e84baa213f484b585513e25c518a729e1d69387aa6621a9aa2a02a2ec8390f1d620c8685b08a1ea5189306a2bc3d08b2062ccd5020e9a97d1e69090f3622a9222b4b1043c675074d45fd2129636c9f96226a8b88fa6e3cca396d1aa48c8985d2fa4346d0a3833d211964fd4f14f36c818b317345c4fcf535a4ccce83aa6e2b4b12ce354b69356e44bcc12ca4449892d10322a51c9190b08a444968911ea594c28b30ba35463a7a09f1d4678c70f2174909350fa35471)
(k 9 32 0x20e4d48188a83ca2643459a420f29e8c70ca35c888c126235424e40cb695b13b47c27683a463cc8588fa5e20647cf509da2a89887a6e2b40791d4454f4b1045304889315ac4f49f93529623e8690f2a20fa8a91113d30498822d0721643c818db18e5f41f53f135544c681fa1a22a4d4750794f48892d0ca3049894e12155456d350ad5444551318e194888c113515a9e9311aa61b0e06d2cca88bb2164bc5f8c322a4349390f1e636c7d05d4fc4b8ad1152aa2296216243487a6e0eab28b292144c4d53d2224b49886507516260a9e020e9a81ae696d2ca454aa8f509f24242c41d031e63e84fa264dc4d481a7a0818ea228b325c1d43e9b65883a87a96260a660fa3d4a387a8ba0fa2689aa6e5b41a633c758af12e0d456962aa9132fa05d8fa454369132c4750750fac6845535434b284b13549c3280f47d2448892d45c3047107a8679230cf2fe48d2141c2ceaaa6e23e81890890a3e5ec2e89127eba8aa9e664441d8d24e43cbe89b91f06d41d652265b453c22e3685d47c6196f2965f4c696d2e61f4aaa1a12e4ecd298d2da44c8680d0ba0949f87942c40c7a881aca5b4c6a7a12124644c8f94b21e5d4550da8a962444969311651c5b1)))))
(br 64
(k 8 37 0xf53d594ca95d2ea054aa9310a31d48b92d2420d4594f506e51f2e61ac6d8a32265947a84d0c710728c53aaa1951511f444ae93716e2b447c5991f0cad89c927648c9a90713528c5694534a714d68bd9ea31c5c45694e42c53cdb123135d909f915764268f526ae6823cbb21629c5681a2064cc6d87129e2b48ab1a594605850b35753d29a2faa8865447d1126e615d914e2b4b29552ba5356d11f6744bc9f90b1764ccc68d515d5146d95315a11f4fc7984d15a4eca2889aba48c48cdb2aa39a6557124e9e90314545c4f54d08fa0630c25ea893d2a649cce9033cc65897a4613e878b711f03940d0707d28d3564416614e9f9274f4479671962266d84509a1dc8187d2a245ca7881a6a4dc7a8ad4b42467a88587d1263d41dca99b65745383e89a175150f52b431c9f9aa27e40d3d0f555443c32a5d86b97329cde94d544919271d656cba93d09f674ae8b74d53130467891)
(br 102
(k 8 30 0x11f6547512e51c8594521a0940fa9a90d39ac097529a724a897d35a614b699d15a0a290f1e4489852aa588aa93317628c4d1666543a95d2c44589f37223e41c938f3116434879171b441c87aca11710743c75114a8a6a2b44ec7990b2a248c2694316640c2e84a23e3e94d64411f3acd68971b65c4918f328e5d4ae98515a5894521e534859820ea3884f48f90b19119642c9393e2cc9b9c93321b43c9852fa5d44f5512ba2b4b129a6743890d154c6842c0aa27c799850e2eca3e2b4818af554369c92da909111554c44c465)
(br 174
(k 5 14 0x45c9894522a4d4818791232c4908b32da31c8688389aa7a44c6a9110e23d4909311b42c47d)
(br 152
(k 2 2 0x623058d)
(br 56
(k 4 14 0x11644585332534c69210ba434679350f24546a87d)
(br 200
(k 9 24 0x26a8f90719621c5193d0ee0d34d425c6f07936c1e53d27c3e8ea03425c3c8932061342504d25a1d45d11526a24d450790ea4d4d52264558120e1dc9793f28a27c6d9ad2ca6749684d24423e9394d27e4bcdcb0a13d1d4ad2c48888a85f8ea22e8383c8ee5340db0ee534bf1e48394e0340a83a86f06445c2528a30d0d01f53514644c9e94515e41c4989118105b1146a879454ce9621dc5682cd351ac269650f424648881a3e4cc36d0f28645c89853c9f88fa6a2269e893166244b15542b48b8d522640c859b909a608e6b0a10329e4ec438752aa678c31b642c7d2fa09f0fa58a9a21ea889f89fa265c42693d454a291121a2a8651ad052c9f93d2c5950f69a9132163cc9187901a1f4329110878354d43e83e9821d48889fa2a1ae6d88ab3244d331350fa595851073540bb4d46557121e36cb113554427c7515a1223e91325a4454f11f081a3e9a89aa8631c6b88f1ad44c4d4c130a1943e91110d45483a2e16226a43c519651968a88aa1a27c328c10fa44c888d530c6d)
(k 9 25 0x22a8687d0858ea49c839034849194d2da4f4c288a92220e6a89095a5885990318e609450ca113166166aa8baa063d42263a9b643ca886d13b1664f49fa2a23e9683a867a8e8688a88a9461f53509098521a0f43e9462296215a4549791127a0fa9a86f06591f2fc3b90708e16c5783e8f24f422c7515a1bc608aa22a868434750b14542b4f51aaa393e08f2c45982c52126a43c8a86522c3e9852222448692e09f10b23e1b52115e2aa8a86a9552444556d15a4b44d48392d2069e8678754344848a98526a434678870aa2fc28c7d1663cc7907925cb114c1072169083aa0636c9b8f316f4b428c40d4711e1ec5b90f04a0f448a1a33a4b88aada2425696233a635511352061e53d0ca53a9e13e838aaa2636c4b827d551d4e686d35a4dc5692d22a26a60456a7a58883b1a0859152c55527e4f491135226444a686d22a4f4f50a784fa5a50cb38d714e6359d2aa818354b15b4a297d032cb125a3cc878db5548191139a2aa41d3535a5f4e494d31a121454c692d33ab683aaa25142c49f91f26a41c305034f5714cc1e63ac678609a643ca710e2ec1ac6093e09433c90a8e3a86d0ba11f4d41b4898792fc2990710717e9092e24c2aa839354541534545d8fac2833c7907a21c598b7126304c283e93e7a8368db2b41b4912c41629090d25ab694545c2420899b6908ea21e2667aa6a1b44856d16d54432c28c754341d48194e0a71f54d0b31b69e8aa9221ea56962354c3))))))))))))
(br 188
(br 134
(k 7 23 0x11635d4f2949f8552aa32c4994d0ca1344a88514d274a8931085a9e47d6b09d4444bccd2ca5148a8ba93f12f17d33d4726e35c2bcf3196134a683a92a2ea2951112725e62487855216aa831d1114f51c87aa259427c428423ccb08d724e25c3904a234b883d2aa1344a89121ea285899a28e2069790b4c448d1529c33423e5296222a579131d623e6b9270ea072428c70211626785289148c2948d0fa2546f49d2e644517)
(k 9 30 0x9f822c53b0a4cc61879aba0c125444cb348c44c8fae22169382cc9d454454d74f4878609b62941b44bc8f96d33a14e2bc9d19a0bf3050b0c12ba7a92a0cf574a54c40cd14a9892a12ace83909a594428d731c3cc9b87aaba30a9794b24e294b89750fa43c998db2a2a38268851b63342548a8623d463aaa2466154d031cc120610b5754f2ca3cc618a74f46683909a2443d45393a1f44284bd3f23e48c669a55c452847cd52fa44c6187d103274a394d2ba3cc668a512f23eba84eaa62ba7aaa213e54d1505ba266d9270c111f5c5554440a751cb38bf2662147597d04a47c6b9110a73ccb687596e528cb1661268991511a30c268938658f330a8f91518635c83814eaaa069788389f15e47c4d9151ae2dc6d91133c9d01dc3a94e53c8383a97e14e7985f8de444a5266554268cb186858ae8aea5e0bf2fa354aaa3e28cae84fd1f0c50b16e1ea6193717d10351c85a0e5889190309f8f328e588d526630c81a1628e7a83d4a544440d3122a45a4220e3d4938cf0b709996e6b8899372948388b2de17ead9031b63d42dd1511f1267586d9372964cc5f8d313e48c274b333c55c52c7593ea389794f06333cc29272ea4543689f16e1c43e90730c17e8fa1615e294454b32ba22c3e89523435c7986d0fa26881aea1d451d5d0cf41cf50672949b91f1662dc25cbf13e42c2fcf31223ac1d4d331a1eac28ba85f8b71663d45d45bac619c4f971294c6879b0a28e61b721a63e87a8d331a614a5b3a24e15e678f31261b45999d30a2344e89a1a6b696212e13e23e6b8ea2dc5992324e63a4230466a2e09f40c618a727e09521648ca19612b630c7993d2aa074c14549393718e01d24e5953d244668db10a29545))
(br 152
(k 9 31 0x31a0c410a0ea434bf1ae21a5b94e2a29994a32c6547a9665546853d11a1348a85b835cd30d73cd330d72666793519619651c8589f0af1b6294f30d32dc19e81a1e2066b89fa665393a21e4cc2fd0b13e35c9091309a4555d10b0bf23e49c5394a13e6590f09a334a388511a4547d0a71031b610f29ca390d5443d87114614e5f8d716e2cca511a5549e8859d644c2698e103294798951463ac6383aa1634c6593317e44c5991527a4580ea8592d1a648c0ea3a92112e299ad2ce5843e93d49c9a88f1661949984b27e8189f1ea26c27ca3890a161f4cf0da2424bcd70a392725e20c6b902214229151b65349d86515e2469a94343c27c6d96e14e4d449d153ac2cc51a264e95d30c0539e64f8c72044f4aa8c31ae818cca66634544eb2261354555d05b9021549b9470de29c931331b42a27a9152ba2cca399517e8587a8c69e64bc49c8fa1613e5397518e554575030b5a2a714b08932466547a8eb24e5d4aa95d4d440d9d1034f4950951f4c1)
(br 56
(k 7 27 0x46866a6611f2fc9e8335352cc36aca1340299a69086f1e64f4b326a1a61f94701a4b49d05f8de6585f8a511404a5298e13a33c7d0a322c32d074cc6b95b09e51c3293f28636c41c32d0313650c3b88b18e6789328a4b4918f322245c4851321613a5995d08a2fcc30484d31e643c3589128e194269551ea0349d10a166658a308a22cae8bf454254c1)
(k 9 32 0x11336c908eb27a28c21caf2a63529790d09d45c2465794712141c28ca521a0a613727442967266454339471063d4a1a2e6d99e12f29c35253888a5e5b85b99654cd321610e121274798752a2134b2844c9d36c8688327a5b90b11415e3a8de33d550c61946d84f0be1145786d2261fc498871d62544b8b71960a522a8b9330de10e229ae09529c8a90b15e45cf30aa59859aba1ae43c5991a10b2947d06ba7a594ae89b0ea484268a30d624c8591513a09d4853335414e679160cf31a51c8894a5544184d27a638868c89174d4909153b21912958d116134bf0a31110ea0ea7a93528e4a92d3041462cc4d48594b27e4ec3e8b31ae51d2111322242c9a9213cc35cdb14f0ea5b46b94d22636d0f10745c9d11326a41c9f8c722e2154330c45c2fc2c5452ea134aa8cd0ea274a68d721e4ed0d10b1b431cc330a41c51496a4650c7a885a22254362368b114e12a918a2ae255489a7a22e6153710b53c09d435271262143689112a50c888d539a3d43e93d4541734549d9534f4b19232b61f4a194f1b631c8b8839174348793733a3d45292d4d449c1969f87542c4890f1a64546b9431430a749d072962d640d3b15b21e5346a8a51ae52d9528e25a888f5043d3529c8591125a6349e8b313a20e4889522a68c29d9519551ca798948c43c85a6e0aaa7a30a4ea0652ca78f528e4448a88a93524e598c7286618858b1a762cea294b15550cad8d324620687896a6e2066b88d12d2444d481a0e51c49d1509d2b6514952228b99e0f51231233d4b194343d3531a3cca38d716328a4ec819235c459859883a469e94d087833a61a0e818bf24655c528c122a2ccb1a6a3cca394d10a514a191749c554db14f4b45c5111991aa2553709daaa45cca84aa225945551528e43d134cd61)))))
(br 136
(k 9 30 0x850d327c65a7a48cba8851ea51cb09373324e8aa98643c4f4d713d22e4a90b20636c86832d37142a68a509d25e25eaa91f1ae42cae99e0a74ccbf13d03a9425390f22e33c4688531c1162465390335a454be8db2548b94d1864ccb28f50fa434c10eb12f40c33d3721643c15e81a4631c8f8a50fa45c369aa04f85f94e33c5b8f315e4a95320630d3d2ca0b32551b11b58425426aba1f45088521a45c5299a06093e5381a68f9671711ae48caaa7a2aa7a94e6391306ba3e5991523611319a4f9031f419ea79b627e13e598da27a44c6b90f2aa3cd5d2a613d1663d48991b19e9f8cd0a751c21e9fa865746a8db206458304a706b94e52cce98d2fa5b460a3e5550d10f22a44c8d8b319a61842d1323e33c878f30c340c3d49b9b64353354461435d0d2c23348f8c10da2552708699e0cf254818eb1266a84a96e1f41c84d10a4544f456cdb2063cc5293a20627a4e90b24e2fccb08f9aa42cc7035cb322e6a8f321a5b49384d16e47c8a89f10a2bc8b1330cf13e45c9d29c45c4e91a30d21)
(br 121
(k 8 20 0x9eaba4cccc89d2ca0c1545150b347c36c9514e30a8ba8e4cc58ac2a293716655c4951f0a28a3166c493332a9189522a3048589d25e8685899921a2c893a06177554509234cd1f2945b8cb1aa334b9a8a44c9f8c31232cc27ca9a7a11f4f51b28619616e6b85389f43ca192f0b103ea8e6d89f14622e538cb0a7214bf1333342c4c30b12cc48c53a7a2a68aa4a14547c858c123630c8791726681ae227a5142fca510a17e538a292621a8595528644c93a9a2ae40c2064aa3e30c5d55d13d142294a70952664e8539b6153304a89ad27a164ae90b10b285154c4196189151221bc2c48b0bf29c3286a9661f414e5b89f0de1f46a8af22e2cc9d1272342dc850b713a61861a626742dc6a917226ae88990b23e494b990329521)
(br 133
(k 8 32 0x19531c479531969889712222c9f1462cc268850b21b44189e8b3284244c330a59419947c29ca514644c999271869895d2caa38508a75c4a689e853a8e5c54522e0212c647c585472062069889719a6a4a507a1644587531a32c2697114624459a1a1868a85448a92a58c4549394e4f46187d14728c27c832ca134a69821514f46d99918657497850ae245c2cd15146aa84687a94222a538cd2a645c6794d2ca5c4aa89143c31cd508f8a8a7a32c9b8931b630cae9332c248c8ba8a28a5281d0fa5d4508d521e3d4b10af8819aa41c939574f43e91513636c33c6aaaa0c47589f0b132c5188d0d52ccb685f94a4c46385290a30d21)
(k 9 33 0x11330c3ac6da2a0c343ca7087a6253c698eb2266392526620620698a3e5942668691f28a4946393d14e09f4fc6394221e678639aa13a8188f97e335710a70951b63f98215710f1471dc579455c49ba4a52c5394f1ea50c9e91f20e27a8186199e49c43d1b1033acb11890fa214574c32e231c5294323e35c05393a3aaaa295070eb45430cd524a4c52113d27e0af40c658588a512a354ad93324413a08f2bad09629e95727e9093124ab18c116e19e63840caf3ac898489b605188f27e24cae8cf32ca688514a49c5b8c1434758a11aa30c6385292a34c7a87aa4220e485131071d69e853a62061a7a434c295b26e4c52113d514614850af29432a909aa1964a80fe6d94a638988b12843d4c140d470759228a828e658db0fa4cc9f853a9a1550d22653ca189314547c8186510a2747a89510319e988c309d45436ca10a131c6aa1e918ad98b1d66343d89b22a36cae97712a5ac4e90d29653c9996d0cb89b4349794f18e30c5896b2ae4fca38db0eb22a92a8a1a6a191b10726691845491a8a284514a593f12244c598c120e4dc51d651ae9299d1574cc4357303a9627a89b93a0a536cc758414a868c32363d45146d91b2464fca1ae2679030f52864b9862662e95b31a7a98516e34c9b9b62946399d0eb35444cb1b72266be8ae92a1a157499a0626649889a3e23442815e5387f38a5fca789332a678579ae41c4a93716e44c59889a3e0622dcd32743d5ad3120d315e40c9d16236c758c318e2666796324623452ae21ae3ac6d8c312253cdc9ad312654468bf2e28a85795523e31d25089a6e62c4e92727e6557504e8d75549b8bf1d614a698be92231cceada908b08a116224a46d472662744dc998a718e54ca79431eaaa90343d17)))))))))))),
(br 154
(br 153
(k 8 21 0x32c7b9070f71d6699031ae12a738b7b3256439d2f0774b57741d7f2563cccd8d706b93a6192f17e3564b47b8d717e26839aca58c30ce705692d30c648a51662dc448bb1ae2fc610c3039ae2569073361ceb292d2b235c61cf315b2fc5952b0cd58dc105f5d71dc4e83ba0a22440dab1055fc604799ee20aac882ac615b2752d195451a5082a0e66ccc9af2f2564bfb024b4b1aaa068afea284e9ce6a4b192d2aa34ccf0798c314a33c59d452fc838b31d640c4e96f15517e738274449ce1fc5f8671162bc33c1dcbb40c69a0a20a7485dcb88d12752d2e4254bc8d70c35d4599631765945c8e717e09d2252d25616e7b9aa07392b2e5872fe64cba9570e75bd3d)
(br 150
(k 6 16 0x55c979932d6758a2ab233c6b8b58638eb4bd030ad2fc28aad8d50f74acb594729e7983a8ad93a61840c8732c2ae7b9a628a62c69ace0bb59c818d71a62b27992b58c4ace9)
(br 162
(k 9 21 0xd210e294e715225c5c90520e1763ccbf1051ee638b719e10e3345f986276d385d8bf35c3cc669852be30c6b8972ce978b1a061ae17756d030bbab6c198f1aa3cc7b96f0bb4dcb8865ab2196b38a1963116738be97733664cc18b92e2758a1a5e10556d4f5e435c1b4758b499a408cf1222c64ac58cf739c39cf30f725c3459f2062de8394f19f2fc5a43295930c3348396f30e59cb18d717e2ce5c8910eeaf834c4bc775a46b959172194184ac8396bcb383356327665d371632fc1a14ac75ad24ecb19593dc6bc5fd5b1824ac9795f61c334ac93b1e6704b8975256664912b41ee798c320e2fc3cca78b918e32c619834aca184fa0635d7d5940ee958414bb66c6489db7e1162a46098718e2549d8bf2566b863ac61595e4959d613e59cb19591ee334e592b102798ad9432ae58caf9aa12b5bcaf8cf18261c508d72fe55cb39752b2978b386b8bea56bb8a1a5e1ae9b8bf8d74ec4dd0316f0ad5dd630933026145b84aad23487b92f206408cd897a064bad25f4ab95937641c4b8bf1a23345b85699634c49a0a0bf176489aa1963dc818bb0ad3ac414910773cc9f0b790332233cbf9577142bd5917713e13ebc8cd58c27cf715934c4dd8713b2d259d810d21eb421e61769785fa565646b866ac617e1a232ceb2fe35c6389733e1343290eb29122862c6758b18ee1ee53cac9761ee6487bafe2e4679070bb2766b8be824ab2818125434bc3ac4bcd32c62dc58ce71ae30c5a5830b7ad2cd8cb4ac2ec2ed630c19ae6385d9ee1574ac7b94334c4b89587b9a63b8ab8beb2e604979592b68182a52b10356d4f4149d)
(k 8 27 0x16614e1a630d0716e2fc41cc719a2a45d84e9665ad2b3061d6a79591773165d43d8bf20a5a55b28669c6782ea2ecc18875dc9793a18eac8eb2d21125c883b4220aa78c597534e5653d40c5dcb78831776fc6fd7129e564af9830c75ac5f9a12b625634d2f3dc31c2e42e477664408a941451cc71d653cb285281fc7722ce91055d4538cf0748ee698ad84f98e4a82247b10535d3709f1a633c6194f335030c74ac5f8f758c73812e564890d34f4759372e4978e70ea594bc89519a5d4a78f73cc18e2256315b0c118611251cc7116b18cb27a8192f15753c56d0716f5dc40cb1a860c358ccf17e26e798f71ce4782fd7d2de35c658b718e34ce88cf37663c316ab94f19e5bcc093a5e43dcb3abe39cb293d26e6a93b))))
(br 150
(br 208
(br 116
(k 2 1 0x5bd85)
(br 106
(k 7 16 0x21c2e8eaad6176a29814f4912aa674d298d2c6dd857cb5a7a958afb520b5204548af1e62ecf70b51715aca59a21c51c51222d444abe9e8bb29414557d3d1bc14a5ac490ea30c5acc12fc1dc9ea8e17e304cb89116d16d176a2a7a6645549eb223452f0c79ae4dc5f8c719e32c598972c634cb7)
(k 9 38 0x14a183554c09332c62d6a595917e134285a516b64c5b8c14dc7b85f194a912ec98d331e56c288c99662ec4f42952b26656c439162be2ecab84490e4088590a0bb1aeb696f52c64c910d33dc3ccbf8b34bc2b4c118624c5a44cca914a214488c1324112529420c11146904502294a32422c811762d2609120541a8224450ba3281a027c33c5f114ad19224c8908215c508310d210a2e8c10ca1285a4bb0bfabe30c2a5574f4ad9632aa3dcac872133114b70af17e3cc738f70ca2a45985486542c34d2b0c9214324eb2644f47b9a219308a5fd5f5c42245786095a11213d22c5d2a42b48509224c34cb70a70542a42d1a20d42a8a113545059b0a35cc89690be3245d88b16e25652c9b8d708b58cb795b19b0b8a7aa58229ae5fc42cf32c656c68abe33c294092228d719e55c6893364c2ea5e08b52cab8c32665f87996ea282ec2ea7a33c618c110e34c568d10d452c104ad5543ac599ee0ba35c6187d1a60e45985b902344348aa08f2ec698652142a41245f94a2dc4583298228a7b85a308aab1a13d4dc5f85ad3752cc69591ee664b51cb13725c61969312564ccb5a0b75145f8cba6e3dc6992b03d194688ad09114a605851821cc3242fc858e72945b8d7032922c28528aa3dc325d51035ac60a7a15a614328c137a5546984a152344648a12aa2681e8ad67440ca596a17e2d4688ce8b794b17497b0a64d8d0896b40b32945d8af1e635c5b952324c28ad142094368f70d21f468885182555a50bf0bb39c6b8f320634a4b8d10a95546187996e214568a29820e6204d30f33dc3dcc296a30aa604f4b522c2d5551452842d4f713d4bc284390656945d018885ad29e8a917e528d396f2d2d48b731c17603e976cb88515e114248971222644591232cad8eb08190263839cbb52c26e54d2f15352c148611ee56aaa1a63dcb48e72b65dc618cb1e623cbf0ca0c71552044c8bf10aa99993161952b0c74f475)))
(br 196
(k 9 25 0x13a4dc2ea4e8292b4a58cf1ee4ac7542c3e955296176958a11756045d49118d382644c0b2e6f5530732fc0f755553142244c593722414f2c6c692b2fe6f47531c2645690a134548aa8aaaa65bc758ba2e42165f96b18f2a61754b0d33dc3dc6596e6a83dc5bade5542dc6510b62c2b58f28e3245d456a6e1822e8b9075214448a918416b1dd751a653c4dd631d233c638b910a2065bcd51e63dc4dc12f2757518467a961aa6352b17ee2814b1633a47505a5649794753c958cf27442851c9d1822297f17209a2e86a8ca2fc1af1d4ad2ce4acc0aaa6f5a5045ab232c8192b192184498a116e5d422cf72a6a2855ca58b75b440d6f1c113a2444c96f09231c244ab85dad66a8176a79aa4bc749821475b53f0932d6bb8ad1032a442c40c509aa3dc5b8cb1744dc274818d795a264bbaa626e9f8c226e18b5acd51665c45694b12675aea5641326a8610caa28245751d22b45d4612fe59c648b92be56454b4a6f40a58c2859924aca989596e3547145518f194ac90328e5ac3a88a16ed6a7a0e28b72141294727a6a4608912ea4e9550ba19585)
(br 116
(k 5 13 0x1471922a45c8a796e11e5683a8aa2fcb38450721349e885)
(br 214
(k 7 16 0x3259f0a52dcbb8f70f73249d0a51e63296b13d52cb5b02634c99635bc294c76140a927ad294a3045f8c356410ab88ba09718e1cca798127ac692b10a28429eba8971ee214b493a3a8549992244acc097213a9b84e93d2564fc2a5631865dcd5)
(k 9 29 0x152ac8eeac8eb2b63052f332644c1b4a1347b8b50c25a40d32fe35d592ce32c4bcd565c638cf1af1a6a99690c2ba82057151416e3549993a58d550cf52c0ab8756949d37a56c5aa9633aaa8d5102644b58b728e958528bb8ea5a4488250ca04ac08b4a5e2e5d117508f5647b92b2965a41ae3cc7b8c6ae22947509a13a30847b7aa987bba21eeea87b8635531ee62cbaab2d2854c6b4dc5c9452b42741645f614244a39a20d55d4d298510b514a395929e2b49bb921d61d440d2f049096618d710b32c698b8a664ac2ee759ee10b5c54b07b9a24acd503b8ebade4ac5494b18eb897f332c68b894b14a614608b59aa4ac97b921a24ad6905493a678b909d17f354129911823244886884e9ae3246094f5643554b19e1d4555690c12e45642d134296c292b1a214ad29551ee5b429545185c5043983326614b59372664bc9d14f294958d56e41960ee818c72d652c1d55316e3cc8716333c35256d7508a31aa989996e3cd2f06b16e2a42d01925e6885684912e53cd494b18e1765483a98222cc888228a7b8b92240cca9e554d48478ee1125c9c90757142a4a5564dc8d13aa184d28268d13558d0d751411e204608cac28614f74ac5d021623c18e5aaea3aaa62e452c4d3aa0ead29b938a04d51cd5181112529850b91858d2d65f8bf8a98b71963245f8eb1ce0f31ae3dd5328e63c5d18e14a4ac998eb21663ca398127e724d4afe4bc42ca39035a440c9593330a52c2ab8a296644750baaa642d6716718162cb799f25e754dc9c532214ab6ad6133296c89720a5b16b38b735e3cce896f256644605530b751452d6b27e6a8c8ab2b882ce1494a42caf8e5b0640cc88751723446096b302d28979454dd3d)))))
(br 163
(k 5 18 0x2a64babe70cc18a955cb598732640cc09672e2256d39652ea53c9d937)
(br 158
(br 162
(k 9 31 0x72583316c9a063044e9773220d712666d933568598f16e324c28f70d31823dcc887bafeab8858af085aa669ae22a6b798757cbc9753021ee9d89d9033562b4dc9790618c73ac594529a6304d38af6846acc90c761c57cbf9032ea67cd39261e6c78b70c925e39c5c4eb20e59c7995f5bc7b881a7e2e2a7ad22e233e5bcc3a7627441c758c3382d28b4b7216e63869b0a2d2b68f73026ecd39532ae958d088b16554c468bf8d340cc792b276c493316d2de5a431e20ed08ca3dc4a84519318963c0f5c4604c490736e54cd7022c453922b44a9bb1a6d08b6b5ecd8594698bf0ce6acd712e31c328cd15a6dc6092b1653dcb7045085b1235c433240cb2045f85b8bb3662e4668bf19231c6b2ce5e44b82a4d7122cf8cf0d742c75b265282eca531e604c298336616632642d8f30a60cd99532ce2a6c082196e345715d46141a652b421a6c783aca520e19c7b88a2cac48c499208a18e2748194a30430cc931e2fc3986720e6b8520409522e44ccc135c758302639ae4986b92233e528528e73244ec6bb0e19754d2b1713dc5d0c5a56aba9632671461caf86988112ac9b422beab8bcaea62452c7b8e72564ed8f060b4210b57c3492b2f2b88ba27e4cc698f72dc1d6afafe18263cf30bfabe379aa2be5fcabab20d2a6661d7f25e5a4649810c39d69d8af1a166c32d3f12f6e432669a16614615592ea2fe42d8905d0d331e564b29b742d5f1a7276a5a6e08f0d366c5b8a5196a59772de2bc9f860d5f2ca6ecd3a065646cd5314b39c7b835c569a630d0704e9a752cc90bb192978618e2b2630ea59892a6564b38e71ee9d8b88839962ed3310b55c4ec698c919e39c54c999bd2ecc393f1eebf81a6b290763c648c79ee34ad986b96e14b2d2c9b42326998a997755c5c5814ad05)
(br 165
(k 9 34 0x34a5d4ab881835daf5bcc2aea42cde9ad19359c4b8499d667c478c2ba230c5ac4f96eb88c917206bade4e8e70d770c6490b16e30c839931163dc699832f27450518516b5bd69082b12d29570871a3033d933463999f59c6a9ad1d2694abb6630c6b9912f265d531a52a631e6ab420911ae5bd712d21675c4b71926bcc298334ac58684d530ac6865d534ad81175342625c50649af34e33cc39531d62dc17493266c096715a40c699c536e67cb4a6e326b282a66b8cf1ce23c8590322c2a67b90b55c10b54da13025e4c28b712b2165e5572e260ce2882b1269882b0e2ae3383dc81aa667c838672ae60cc3b4e1ee1ae32d535ac2d45293a4fc12e4cc75ad634cd0a6e312b7820e69b421521a65c96e204c196b1894dc9f8c70a55bcc3aca14a614828f72ca4fcd5056aaeb48166a989913e2b4751526a46a9c51d6baada2ca2ec66d8b31e31c4a8b29aa604c6832c2dc9f30a605751d61ceb48c79221aa5c9670cb1d63a47b9d539266cd390b0c75a4b69ad0eb25ccf8b95ac21d075c45ac5bc529a68288295a57c31cc953c354312d9ade3dc3164f8bb17154cdd96e42c6cd370bb1c564da715331226ed995a2de312d9b5a312c786256516d695a106bb1254cb2a0a20a3dcc90d50ad32d0706a49d18e3dc2ecd75bcd199338633c2ec678970e6305375ad3b)
(k 9 33 0x2ca06b8cb4dc61cbb326b298f25e30cb88f70c78b962da92f24fcb39a52dab28b28b961cd08c939c2dab7ab234ac8a6617f20a5d5a52ee22cb8b0620a052a66bf9893265ad6525e644baa0623c564c719b55cc685ad0357c35c0d74dcba9574fd831766984fd6b3666dcd3875afe65cc18b7ada254c2830b5a6ac4092f326624af9710c492f2fe5c4bcade69cc2ab2644c69e618b5ad6915918b4fc3424158b2d2d288b34e26eb289faea8583cd5f1855dc979833a2334d38b52ca5c4e18e74ac5b434a42cd33aa2a45b8c90d3414578b59ee15ecfaae304b89652b239c9b97554c312408f72061bcb78b730e6b4cf96b177594c79713224147393f3542e2b48cd1766346a95f30654d4f01575ad032ecb88c316e63c648e720e6242feab8b316e63cc18b5b36958b3a1619b5ada11036bcbba0a35c758f316a2a65ac75a6e26eac854c55c858eb5ac6a9a96b4c68d71e62d4e8b2253c2e5692eac085ace72ea5946b99b32641c7b8d32fe54d3b)))
(br 78
(k 8 22 0x979ae6989715e56c648cb1ee3365bcbb1a6324184cb2ce0c27bb2e5a4549814ec2dc2dcd330c6388584ba7e6786b86595a4bce70d32a632d4f067a1627e6995f13f30c3d8af18e52c5d8cb40c15933cad112604698431ee2dd3314315330c09f10ccb4ccb18771224bd070432e216952ce72c64ccab8af0ee324839653122de4cc838de1ce8583b9ee14a5c4be85d8de2e4c48b89161dccc9a61ae618308b3176734738c715232c648f724c14a5d8d531224c649221ae5ba5617f2b4398b70bb35c9f89718e6ec2b2658d740d37)
(k 9 28 0xaf0af11656c3087f17939c4f811673af25d85d9222c666a6631c41c39c6f4ac15ebca6e1769d814e958c3196324a795f2a63090325e6b82561dd632ae32c6790312e4bcccb424dd0b06121607281b920aa19c2ed5918e35c5788b5d426449877169134d314b13b184f727e12604b87a2a4993365c4651ae15a34c810a92dc2dc0ca6990222c5788a3542dc4fc812a633ccd01a47724c12eb48cb08220c288bb0d21c8738cb0ee5484b89204a14842c9920435d5309333c152499423680d61c9a12644b84395a23c2ed0319622c4f8a119e5f4498b897f126bc8959520de6890a13267c9b8d70cd24c8d049ac6214c39330971166585493230c2fa56a062fa9f8b71ee30835c1c8ee6bce48cc9a22fd590811c11bc6793727e41cac87b9662bc6b867a1640c2bc598c334c30c5d91a19a184578224886998f2b233c33ccd0a71ee33cad90b2063b85397622c6648f09993249823c77184638a104f9a6344418bb142334114810c25c4ac88633224c24cd30c22bc8d0b310320e39c618cd2b46b86893e2fc265590492bc5092211a2842b42c88b0ca5c4348d7312284910d32645f8c30a12bc3085226aca1ae2de6b89f216d094b2b266c9b88312655cb38cb2be4bca986b9635944dd790cb40cbb0cb25c40ccf0af2c64ec958bf2a42bd3f04899e9986593315e838958d71692764cc0924c8af157296148b708a958d57244bc85aaa19ab198904327e1dcaf9592a64cd990d11aa48850d695e42ed0334c89)))))),
(br 131
(br 117
(br 116
(k 8 23 0x9a8af9495752b1654bcac94f12b4cc8a93f06849f5fc68d6f11e58c4b95b29eab8524b526a2543b8a132a4554724d5f5843f94727e564c29792da53cb193d3364cc3b8a719a9c85b8a5324142ae98f28e0a12dc58a562546093516552464a6e141594274b5162294c293512a304458c32bc5048a935256c889b8b184ad5d2c6698c117f2ba5bc9526aa3875147564b2852a822b24dc24d2b216a48608a496a1fc3a8db2ca31c6488f14950451d3514a8d8b298f1a652464a7e2562c65651530a5949aa72be820cb510a3345391512e4d499863a72294588b18b714e42cc32a613931c5ba9e182a38c194926e478958b711e6d84f8a51826484f8891625253f09c96e22c9f8a392630c1fc9715353cd30c90c72343d8d32a629424c9f0332d4588499860c320c8b15d2725b8c12bd73)
(k 9 22 0x19230c6085248f4bc99b3a4e4a389a8c31822d4b2b02060a5651c7d13e4a857b220fa2dcb29493223249a8a516a668334c94f4a29630b70c34ac1b65b98e4e44fc4796a32c3384495e27c5c84496316a2e49c8c34bc27c9ea1632466853d451ce504659812e624cab9472b6585150618af9a628ea78b191e6d89d13e2de9e89ea7e186578b929c1261bd2b27e22a6493925e256998a9a6e2566997318313e41853a9e614ce9492c232c5397d26e57c69869ad6c09332e64fd471471926db5e508ce84f93927a4dcb489ea8e58c27cb496526e4fc4ac7312e4e5850c319a11e9e9b65081659d19a4bc334a11f432c4508f4d426a6592f1262bcb19451b66449e952588c392f139674588c118656d590c909594e274ad8c930c5c8a08932dc29cc29912844e4669a6191284b09692b24fcb698526a2a42848f13e5884d52b39c2a44e4cd30a324ac99112a6584f8b2a569785ac9bb024e49f84a987256272b490b2b6ab86998713e42cad8cb2fe5acac935236b28959ce30423cc94f434c51c9595b2d65a53d25e3049a8932b21266495e57cc893526651ca2a562ca54d3d1475fc4dccb147584b181e853324ad8648d519a3f8645734fc30c8f12b4bc4f4a293f2b232c6a9ce2c62bcaf8b11964fc25d2f12b3349f1ad8b0b916e2bca08b1163584ad93714551c9a8668c11723549a8a78832c4a91692824dc504b493e3044790b4f427c24c5c96227a6189a9966cc698ac982162adb0619a28a9e8b9a7e56ca093726a638a38a914a2dc4d4b136c0e720d634bc6148a93d25e14a5889ba665149aa720e74bc528acb0a1366d8b71822b29a88599a14a1d53d32579))
(br 105
(br 107
(k 8 21 0x53c3f93f26d412dc468a50e913c9ea9209e6195925e196a285a94214263ade57c0c22b4b718632c26cc116a04f284858cb4055d02e4c7574bf051c3babe26cc79335745f8a9a7e50c4e9161722ba2e44e87b0c6279432bc54c2bc4992f29295849ae642c282b297d1d45155f097aba5a8a2a6a2c24f53f15f27ea18e61262ca5b96725e63c6382749516a504b292f2bc2bd590b732c24cc117e8a8a192b2ca1265089f9964bc54caf03b93a8a8498c61962ce95a6626a294ac8bf25e6384a8bf40539)
(br 128
(k 9 26 0x42ca114e3344cc2dca728612e2de5b88114e22c859330db24c4d8ad30c5f2823549b95326667ca796e1ec8d90b12622c4d8fe10a3785b85ba9216c4d8930b71b6204a495715a26c398cd10a1864598f284470b74fc0ba538930fe1bcb78d50a15e44d95931c25459c8111630c204930de26ca198714331cb504e46d95a2c54333c0372dc46cc316a1b4639422cebc8b113633c4987b2b2578254852fc2846399628a4d44a9491363544e84fca731c6788d0b724c2745098627a524b50a12c44fccb09b12a574a48de27a2c4ac8cd13a254659af0de14ea183f96ac084b82547f15f27465850ac65b8cf59c2244a939135162b993f28a50c254cf16752430d590951b4658cd1455944f4a096331caf056ab25f44e8b12864d42864ad356045253332a46c574d52822725756d17b0fe16e378cf1962bca0a8ace8428329121e44689b1aa2d466845ace1b4578c72fc6b058b32254188a78c206124c2b49562c3c84a93528429c5695311a21c3087f0de33c1dcb117ebb96d08b1021dcd289518e1148518560451ca196d27a1d4a48569021b4cd13a07325424cc715a26c618a791616e9f84394e0ea1e8bf07b2bc254711352c4b53a42c41cc8587b27259c30c3a92a174a10b12d43689709e942408508952721eca28972f263861167214ac8a294109e524b28852ae4fc3086f36c0f64a8b5102668508cd1492dc2dcc322c2725755f0ca184408c713d4fc4cce912e214c186f15e5646d926142194af93f0ba1fc499851aa2c4308812340ee589962923a4b39350ee5e4b69532b2594498db11b2c4cf05792a2c42bc6d2f24dc638db2fc59)
(br 149
(k 9 25 0x49b16c38b18b2916278b293651c36ca70cb07cbf0ce1964384f44d44a953604369670a7334604b113a64d43196575570c097ea482f8a71964083989b2c66385a4b390a978279671965b8b3ade0de3b829c87153604b516e2b4ab85ab1e294658bf11a0b2328348f25241accd1b1354b492a292978b9139326638232bc668b10e65a92a09612a359864bcaf34e13a36857216224528539022b45c85399626c2244087516225eb196e1494bc4bd773026389311616224c658ad2c625e16a6694e2dd5f14125e6d94216e57c4cc2855d165514a99472aec58334a167c45857936382638a499d2c69785086d92f2dcab86d98e26c3508516f2e65b8b90ee10e3895711616acf95f18242d6716f1b64986388e16242c3597e3f8126a0aba63c6693527a46c8a8aea72162a18b19492fc292bbaa651c4e4a994727a48d571630ae9262fc4194755ca48b7a364555f1570a13522a68aaba594c88a9a862cac282ca7213aa489ba7ac08ae9494bce9)
(k 9 22 0x61485165184b489527a6d45a595085292564bcaba2864f4a492616224ca19820b259c5f92f2d25649f89b0d658469d370418cd1724289b12f4543a9810832fc6388750c14a9baa613315ab28b514a354b3945286a4ac613608d664368c32864d4528931721ecad09b31caf0772d230459c9532c20c8597325e31c5b95330255c1dc6d8fe4dc2d64183d95e99824a7e334a114327a514d8a4613555c2fc26ca111b0923b89d1365095e204830af6ac1066151b524284a4916604af27e33c3b9ab2b230cb189b1ac5f58b1692ae312a4ad60de2865f8a727e1fcb59630d64f4ac98b57c9b84188b5cc2fc2745895e4fccb1570952845748a86910a24c368b52be7046b102116b9815e46c6b27e4a8c1136564a7857942204cb0310c2204354c15242c4a19331d29a8ea1791d2ab95d2d6564b387728a284b788d94953c9f9372e658c679b60a1574ab8ad34a14a2746a8812ae6599930a515230508418a10b21acaf10e8d95914e58c3348d9362822c461a863162843f92322c22d7308916224cac8c132c6d8cea385942c90a24c9e93729e13a5781ad5326c55c471812be594c796f27e2b4978af16e26ca116730a2fca793d0590de57ca79572549f8a9942658bd8e931c28a4f5531675a43796531e31cbeb361d213aac9450c62553509b16732cab88b15d584638d28ea2c25653548c2145845a874942514b393d0952f61269aaae1266756522c24c5093608d17208c5093657a861261420ba498bf16e2949527a114589892ca19e55cb2869164d58af8b71dcae92f36d39))))
(br 109
(br 99
(k 8 26 0xb29861fc30caeb065cc258cf33216a57483504af850b36514858c32de4fc9793715b272b2867a926ad630be2c63981d241ac65257f09b17e57c1fc4d8a70a150c528bf14342d631862869783fa8a6bd2b05b8b5142418752de17c55cc30e64dc4b91527e7a850cae9392364dc918a51d2b1a9e18246ccb0aea161425043dab62ae50cc32722c6274ab86726a1ec3ea5627a918418732465748502196e514c39811161c436aca32c49857d432b6216b19231265285b8a127e50c4989746c30c29c9193d142524a5334126be8cf2c6204df97925e114c98c990a2dc24ca50f55cc918a29961f45fc10d95102214a126a5482947314e22c4d97e1425948d8cf2da5645f85bb2a74a0210a1265493d10220c538a1085ada4f4a79572827a8550a72ba1cca789d1d424d152463049a8c33241424e4a29264549a8479ea1429785f1361d4b288b17e2d42d47b0b50a1274c30a932cd7)
(k 9 26 0xcd2b45b8549432fc6586598212650c454c335c9c86084999656c6685cd3f28264843a2a286a2843afe1432fcb993f51c4044055b14f42cae8953563045b98717e4bc648b530c12a9f8cd332306c3a720932b42c547106b592e09356c56cc35bc2dc428b18932fc678b519a14c9c8fe0a15ccf51ae294508cd19224c126ad99626c62d834fc418770b72ca2c4498b513a304418771fc4fd3508359c67856d3f4f426d2f05f8972bead85f2de20c978c930c9b9391cc30c29c2b4a39869f87f0a620c25c930e635c6587719e3392b246043a824547a9521415cc274a0ac62829196e17e21c7a8770ea228418ae42c225430ce24c10e549920852fc658b729422a348932ae2fc859650ee3f81a4d721624ca10bf1962e64189325c2924d49e97e50cb296f29e1dc6b8a112625c918f620232c498750ce0dcb28ad0ee284a194f19e25cb10ad0b655c23cb10974fc1f98606f35c1ae4a86ba162c4bf0c353c50ccf0ce0aea8e5f92e5a82d4bf0bf2de23cad15232c64858cad35c1a4b7304286b995f10e15a618b992e0de6593d2462846492b3351b))
(br 101
(k 9 26 0x2848b2ce0f95b092524a383b3160650872ba35a460ee2c49e906b787313627a2c4a107719e0ec3987b27a5a43a98b18654c8b13e10113e5095931caf1ab2f631caf8930e6524408cf11627c9d0a10d427c4705fa563e84ea160f231c9718212631c609534fc6b84f8458448378b22723c95230cbf0ee1ac6b8a495b564408b785497e4a8a104a93e5649d17918266845b4a6f45ccc1a7e27e27c648810aa5acc68670f255cb09492ca35cac9356440e64589b0f259c858491023664fccd06b30c35cc913f15425c4fc952744fc4fb7a1863386b98213e50afa16e56c4a94715a3044e89f14212c66a6e13a6ad2309f0b754c958692ca2725691514e324618c109f8c31ac9515b0f24e8514a9116118d504a8ca3548d1492b6354cf041973564d718f1ea275411671124044694215213a3b8c312a16e4f8358de2f26796217b54c9b8a731607c9a8d51362543797e57a66021c97334254bf224858cf0672c46185692626c15222c891472543a98b0a618c61854962454af14727a4e833d3d19a238c106719a3e8548bf14727a04ead222c3898f11a53c3b8c351d672bc3e8c120c4f42bc8aa8e294bb8b115228e669420a10a12a4890a12c4524a39411f459cc11670952bc9d1269584b85f94a354a783b94f1065b8c30c611a438cf0cf1452a44383535a2b4b10872044d87d1260fa4e811d674f42c49e84099a2a4a14040e6358af13d1e4c289d0af5dca786090e454c90669425e4c703794f0ee22c639065cc2bd5318639c6793f35d1b)
(br 133
(k 9 27 0x13e404f51330f531cd72ba10e5486790a25c31ccd13d304588ad27e324588a7182574a48c6334c08b1ade27ec385fa361fc3786389f96512e234bf23612e5c8c1162334530e61ea998be8c7162334cf0c725650d3726c12e1533344f90a1529e98e18e26c69141324439671d22c45684da66305570812d43189d0812a4b998e2344a8d50ea1ae3786391e2944b86387d32458ca726621c568b10f65089e84295f5643d51b0ad2849f8971622fc2344e95d2662fc608cd324c309f0cf17229c5f9ea0d2a491b192284354a918255c4b9061362b26b86698657c9b83393e4fc4b8ee15d1014dcaf8c98d71529e89e8c65cc454bb9631635749e97e0b52fcb1b0214e574a131c16a639860d64b87708b4cc748871624984585f93f3043d9451522745094329e55c4cccd17232424c9711e08b2fc9b0ce5bc20c334ad46c6a84599e17e24d2b0bf19f2b25b4409532ce13c6a8670e6324c18e917250c5096f4cc27cb535ce7)
(k 9 30 0x31caf12328223cbf94713a6a4528c71161923350117224ccf13d2849987d1412866b86086796517d39caf0c72d45294f17218e919d20d5106c08cf0e6b48404c725c48c4b97d12a5a4b70549922dc608b912e335670a921c15a2bccf12e304b1056d5748cbf96313e15b1ec40420caf22c2bc9f15a19ccf045a66c58b1abe2023244287919e57cb79150af3344e8b110e59d1b15b0be5bc22d330cf27cd584711e2e697891abe246c58405231ec8d8e615e48c2b55b2be358808b714e5ccb793925c10648c509ab2b646c1f88f31c3b88b08361c33d7f0ab8c12c63d5235bc53c9713e4bc9993606b14e6489f4fc20c4cc8b08319e8d874a2a30422c9315b31c56d5f35c18e2e52f1822d4be8809d21926688088e2c60d65791b14e3046689b10a5b82bc3a98e459470472fe1e4af96f0be49857a4621c35c31d152e622c398872464e9671624cd2b15928619e35c8b11e24caf94f08f20424d3f1672b6a98c91af33e1dc4094531650c9e94f2fe32435a4612a126998c91025fcafa5612e4d8162af89d27a59c9992317c4acb38a12b62c69195e1264085699a2568a93f13535c2bc35c8133c4b8609928d9ce618a189308e1f4478d70f626c932fa4d44ad4304b13c5b8cd10148c3996712a4cca38b119e30c2541bca92e63245c8a535c35cad08715e2c84d8a909524c3585911e2c42a4e715a2948346c3184d8a90a92c45682c4c34cc498da04997d46c4ac588a909e5a88d99a4dc9b1151863347397316233c56a864e587101152294918b126629c26ccf09524c790b515231c739432729f86b86b8951d22464788528e2dca18d530c568610d72a4448b914908526c5b8831ea678a718e4589993e0d22c4c10a525cbf))))))
(br 128
(br 115
(br 121
(k 8 29 0xa599222cb092b29e26c579522965387f0d612f2ccf70ea1ee42829d4b25e6b84ba7a5642bc3a91213f32c579890d64e832c9d15e14b324a905990e7a86590a26e3f95a1664f8578ad09595b2bcb30ee6185792a5942a4b10998af1126149a95b21632d6710e30c4f89312a17c3a87f0af2c49f9a90d65f89184b31e1bc2a86b0fe1f43088524e52c4485d0ee22c48c9d3540ea30c569661ec4a88b18b35c8584b9362563f86b2663dc5384a97e2465889315227cb504bace3d44289f18933e26ca906b2b453c6716a1626a81acb313e5f49d0b364c166649161366184294226653ccb12f13a4cc4f8bf4dcbb)
(br 133
(k 7 23 0x8b33c538d70ea3c8539664dca199e2e84f48b1ec4486493610a49845ab21ac4189d028a4e8f2599412fa574878892ca214cb142192568e910e19658827a548c922cbf09b35427a514678952ca5f4499661524792b07532cac88513e1525f8d515b14105d52d4930e57c9b92b17e1fcb531c2c42c429cd72d431c551422b42b57d0339ae4e833aca214658459aa08b58cbf0bf324bb)
(br 101
(k 7 19 0xa58812c20d69aa964cc9d09f52454c5d1d22fc57c5914b57435643c9d48c274c705882e97e458a11ae13ca912718e4cc27cb30b329c6a8a115b30c234bf10f2c47915359417e53cbb0b1312ad87a8f20eaa486b14521c4e95918e35c4b8e966412e2cc938c717626a49c6b1aa52430dbd1623a49d0de33d430a916d62c2da498b3274615530d54cc50d450a948d3f)
(k 9 24 0x1364088b1264d4578bf31c2bc549920bf2a4ad0579ea154c29592ca1d48d13e4597e6396f2a619c978812865649f87315e5a8958b515a9c8548af49c5888f15f25e4e82963589f14e2c5352a6624469aa08f0ce4d4579522043247530a2d42fc4e4b526e63864ade2ae9f85f895256bf84793a26a16a56c63aba5b45388d355230810ae1dc648a70821b46a8831362b45786a91a2c4cf0c92b64b8548a113a2c45985f85f9662144698f06f3544f9a30d517ec186aa6610aa98598a124d2b08b56467814c195571522bc4e8ab90a64d4526e149166958a912e7a95915721c57d3d07d4d4c904fa5660cac94f19c06f20c6a8af8d62bc9989b2962d52b2b22c44b8cf50c2f21ec22cad1422742b4b14d4b68ae8c9214162b695d35426a679412b228443afa0ae3546796a918638c299226c4b88915a1ec588614c9234a595927a594678d54bcbb05da86296979ae14327a3243b8ad1271d24f45895d0d6578d70fe2fca789b56c50c9302cc4596a4bd8717e254c296528a29c648b084314e4e94f2c6a584bc9714b0743986b2c6296998538fe22c87b1606396a29c254af50c45af60d729e324c294b4bc5887714e26c579761422862cc4d96a0a14f4b488d1625785a97e0b32bc18424916568254af0c753c53cbb0fe4e8c489369c5f41fd355fc0e65b49d1762bc298c70ce8792f0a28652da1d47126a2b45387913a64a562960ea5693d0408e255caf8cf126a18638a65741c4c91d225ec296511ea984a95d17e6ac49d7d29e6149595721e58ccc8a5a662fa9c85f56108f4f42ae57a8617656d4f13d2b2105a34d45743e89513a52cbc8f50daa081d49e95e2ec3689cb0a43d6d48cc3))))
(br 121
(br 87
(br 145
(k 7 21 0x5aaba325472c23345d8cb2de2cc564284d50952cc6048f14a4e4574cb0da3d53d14755c6046054716755cb095b2de3d4a7a5613d32cab8aea9e9393309e9662fc6588f4fc49cb0a862664e57d0b515d2ae6a8955042ce2cc6688515a2c55d26650ca096114a12a7a91a14a2667a9520ee3546d93f2862b69e89515a56535)
(k 9 24 0x12730c2ca418a2186c485d8de18625895b0e0591ec4a96b2c651c3b97e2c60ee3d91e29e21c53cc315925c4999f15c1dc7047b0dc12ccd81b8ee53c4ab2a03711e5f89d1420a94e44e9962545958928e1ea618de94f3248d03d48d12a564b30b33346dade15932c508b50872ec6193e11e2362cc9c90629cab93f0de10625e479c314e2543784f966a1a9e3d4c08cb33a704bc96b2ae51cb08479524fcbf51ca29872de60cb295914756c9f93914e1bcb58cb61431e5946585523c9f86f2b229cab9395745bc64859a8695850d572de2da9f8cb25e594c28a3aba1668d98b14e28e4bcbf2724b8c319636c4f8a91762cc64aba5f4b199b19b4e42c49715d594978b6a862ca36942b4815246afa27e51ccb12a3546492f35c59c2ce9584a99a2c4a10bf35c5a4a4b0e58435ab4a86698568668851262c422aca0ce6489d15715a21c978cd29e10a27cb3845256b28a116650ca90aa11a5f4a388515a274c49612d25b4f50f52ba4a8548b71ae2cc664a128e3244aa9215b57456d652da24ca496a1622bab69aaa086a89512f14723c6b5412ee594c184486a8d2c48adb7a2b6b589f1612ae9585acd5176324528f50d532ca107f12a6984aa86b48598b29851b4b59573162d24a8b4942c88504b71966445f865a7e2d26994308a6b8648b24d4a4a7a09b12a17e3885a92e22c3346491a1aa5283f95219a1b866926152539666243488909534c42836cc90f22c49c8b512a234938698b333449cc30b529c36ccb0790c32547b9aa1ea54942194658771949a95b32a6749796d142092958852ca19693865a860feae93f1412ce2851b0490ea29cb30b311b1265f94313e30c6989e94e166938939962b84a85297e24e588f73545909a9661664acc323634c648852da4e8254b715d2fc29ccb1922725bcb495d36c4fc4a92f27c32cd335d73))
(br 101
(k 7 22 0xcd27cc78db2962460fa3164093552c5485650467d730b628a418d727c6d98f2564e849c9f26a48cb99472ba6cc2996f1ae5259912728aa785d8de14352c9594931e48d3317e0f536cac8bf19a2d2a2a7e11a2dc514ad1622fc136b788e1424585f87a15a3786b0a14fc274d734c27436d3f26630c4fcbf1ae53d5b)
(br 122
(k 8 29 0x1924bc4bd4b2564dca78a72662d4a91624d4b293d2b227c5155b2ca5857d16a5dca399f29e5cc979592a64f49b9410a92ce254e09ad30a2cc9ead20a946d7b0a38b72a426c5a92eab85489712a58d4b05f4fcbf1452146849d029d6f35ca795715a2c45b89f25e2fc16e4e97d25c6493509d5041e45394f17e58d7330c1732fc9197d14a24c4d8b32a45885726e29ca588511b1ec9992f282324db05985a8a92fc3e88f16254c2cca7a968d92326a504a1937326284538538aa10e3386d9161524e85391b2dc59c3e8a1286274459352de998a598627cbb14f0d70deb386ba96594978b149c2ec5f89f10a09d4d49728e524d5)
(br 80
(k 8 23 0x2cacd97630c35cb50a496a668b29062744b86b94934c2ccb19432565a58706bac629e699334dc918a79372fe4aca192f0aa6244a9690b2a9ebea8210a58cd50a526e15d950d714b0cd5a4a0a9e2544e92332a9e9391391332c64fcaea92b68a496d67424c2e8c95dc36c528a799a2ba58889152354648b289b30c2945d8c32b4136a796e0e65245492f19a2946a86da963249a9234acad83352b2cc56c9705a8d315d3556914a4d46d9412926553d55c3343c86d0922c4c283d1062b49a8a710a354334c316e14e29e3f94313627c4b84da7e6989e83d35c2dc6989727e58c528c91b63dc0ba2144f8ae5945299a1066a8248dab489e9412da1b49d09714e21464952b98428951162cc648a507f4d434cb507bade136a799a3546185a86d96e30c2ed7f07335c25d3723c53c5a85b9a62a4618d727d81)
(k 9 32 0x10ccd5944587d12a328bb10e26ca927a574698c33926042e84f88a51c2a8751021529a98513314e4ac294db12e6844a85f95a26c2ec26e5dafa0d669854a82a486d96614a3e855cd330c2c629573166714da96912a1b4ca8979b61672925943f9cd0b236c4d86b5f5450fa2b6478a4a821529b82fd494cccd1dc2a4528a4a6649cc093f2465a49b93d2ba6142287526a5ccc90952742fca48b3296134589aa2d4514204b514a28a5494109f86f296548294f726e5d83a91a22c1a4a48610f216e2c88d3342a4b50db16e2d4d359429454836d4b0cd5a4bf1a648cb9b0206da8222c4f96b2b229c9596714a5149caca33491ada19a3e8478a488b2ec4089550c17ea296d3241dca49aa274256b38a58a096527e6245a9471792dcac8b2574bf1632b4355692da176a1853d6926c32aaea4616e3e8649791b6b9aae4282fcf714311627cbb16e25431655ca1873254c08971761944781a48d594595490b336c23cb295216e2a8b10a92925299a27425455c26d3f2c646c40897176274b31160425b8a72d413ea183346553c62c368791362344589516a2743794319a35835b3a1fcd324c0ee2fca912627e4e8d518634cd7)))))
(br 123
(br 109
(k 8 21 0x4bcb198352c9f99712e1ccbf91e0fe2bcb314b5cc504a59922ce9185d85387f59cb989512e51c9f96b296b085f49a96528a4bc52973306a598e18e2ccb70a789352c9188b12e6782857326c5e4b385096669859a661760ad704c08af514515991521521ec594bb3d43d4b307b25431cd30614d45a4b10bb10612e588af16624ccf09caca2ca5da821425249e9ad1022a4598953345f44f4b4aae282b688535a5649f9651734bc9994517d4d5950599ea5f4ca9453254314b1ec439422923d5412fe2ca8799b0af4bc48c5f0bb29e53853d6534c284569261a620c3e85f2865fcb10bb2cc1625b8fe1624a8b299513a224a088514a43c9a85f1622cc4a87f2a44d8529672861f44492f15a282174a112a51c53c5792f21eca8b296211214ae0a8a6686983e8b720c3f97f17653c52853cbb50c50c9310f2bc21420c7b0ba294a731d2b)
(br 105
(k 8 18 0x594668ee5e43a48b2861023686696733c29cb714327cad0a295a524c293509f2dc950359352dc27d432742143b8b214e638d99632e65982c9431811362fc3b92b332a496535459c959432c455c7483f8952144ac4d14f13e2d83f0952dc3d8254852fc61c3f88b0b229c4087b13e2c49316710a24c5887a126604268712e616cb2a862ce5996a25629c27c8315a3342ec571aa21c2ecb10f613e54ca49332dc614174951362869a8b725628a6696610213c429532963341f87b09f2cca18bb2d4a1)
(k 9 29 0x1632c4408f511a6849589d0a9284514a792b0ea204cd14a1265b8730a19525acd098514a3d45088b256568c392f3425a84986795ec581f54f1aa50c8312b60c20c24c8f2fc3b8b994348c2fd33049ae631c5795715354c4188b0e65f87b0ce504b18b9b7e63c298b70c73d42bd450875bc2749f0c74bd2b06b1265ad4306bcbf4ad4b0f515e678970a91362fc4794313a27a6689711a2e6678b11432fe438bf8cf11621c2bccd0be18e4795f256302334bf12e2c4931731ea4bcb746c3d43665f8cf24625cac9412be17ea59274f49c85ba9250ca2ace0cf46c588c90454ac418a716a2564589313e2744b88725e26c770a9852c870c62dd2f246236af98e4fc5792712e59c3b8b111a1ec4f9420f509205724cb513e2dcbf0af14ca283589f16e4b8254bf34a52cac95f27e514cd1022849794313a999660459eaa18a108f2bc1a4a72ba0d20d27a98759c53c27cbf95715ad790f17f54c43d2312625e5bc324a71432a6a783f14f62c83064a8657826c27d5329e48ca11dc0af20d8729653c878692cab38b486125e29c6389b0da5741ac3e93a2d4c594313e524d501cc7759c4589b13e54c4997e958c38bf1924d47a89d18e57c2bccf0a623cb30bf1431362b45f84e8ee1264095d514b08a7a824f41dc6aa9227a524c594311ec386783887b2fcb30b4835b02a295f11e0c45498716a2cca1023d4322c4acb3126286549232c24f4a795e29e27abb85dd4550c5f8c687a8de575ad0f5624514b12822862fca7aca354530b39522867a89d27a1542fd451422c4214cd0a9194918a49aa348d797f2f223d2f46cbb)))
(br 109
(br 122
(k 9 29 0x2cc2dd7313a42c9b83da9650427425c5294746c439960832fc3d94122c9583d8b748c499430b70fe4ac3888b1ae53cc303a9862545b94e0b691b35c9196e6041ed4b2861dc498c358c4fc8901a4bf2a4b789b2c619c2a8a09654fc618772b425c538a503d97e1fca389332a5849a952998a78b715a46ca109b2965a4549630bf22ca293f3324aca096d2ca6143b8a70bf14e6596215232c23c658e616261847ade0e648c958d611b2a4b31452ae50ccf94219625e598934fc32c5496e2862dcd70771962c45f9491529995e32c5291b09a2b4579520ca22c498ae25c2a86d35a21cca85d0e21d43e8a111227aa0897847952b685698661413d353242c6b78a1aae48ccf03588f2bc2bca50c233c499411022545b87d1421744e8978ea4284b8bda8613a2b4cf95b14333c22d4f166282b18b194e5ac22cbf52c33ea59433125eca914315a286bdb322869b82756729e57c9b8cf2c6664ad9932feb78b70852bc2bc5394f4ac53c19cc315e1cc91847a8628625ccf0670de21c528a12565989197e56c2bcb1ad6ab80f63b95e324514a90af2b45f93516225c61a6611e0cc648a514318662456861a92a78b112611e5b8af0d61ae3b96b1492fc2bea196606d53d850d74cc0772bd5f4ac52d2346cbb04182e94233c3f976302498508fa20452c970be256358959121e4b98ad93632c9b93f14b27e4dc958a129c2745392a1863983995e1350b26d423cc32ec3a8790bb224a489725e4fc67881136255430b696e29c3d8932145f8a79630e626c0cd7909a4fc50c670be20450c9b95b29e51c2287d27e4bcc99ae1b45082f88112609a4e87d0e60cc8f1650e65b8852a415cb785da1627a24d4b08b1ec2a56909710b286a59475f459426d4355c5b42996927a25452c73152cd822d4330a4bcb188a08a1ad35095061525412945ac5cd3f2ae4ac8d8a28a615e515431062861cd2f07530c9a87d324c7)
(br 162
(k 9 30 0x18e2dc46d4353c4d8b325618e18e508bb15a5744d92b14eca89728659caf94b0219762843985f09626c4b906428b30591526b859d951953321e4a51622ccbf0da30c0e4498ca1769a8a194b5ec4d4295940a7214a116e0962e8cd16626c2286512a2fc654ad34c2145f82189353c148b133c08b0be26c8516e2c65ecce99f2fc5696730254889186284698a78a1334be856a6a2c4c285511b2541545d1a423635d6528e43c6999d16614216e69a56256998c912a3b86c4a92ba254698450ba6553d13527452c2beb18c72b23d8a5a8627e598d308560c33d7d12f30653c570774d44ccb18cf19a2dc9f85f9a6348930b319e274d587725653c60d6327e0bb1dd5f14f34c6153d42c4aca788b28656c2a54b0770a49faca2564bcad943296605870950538d22b49d1424f4b283bb322fcc352430cad861a562842849b27e17e588b199327ea792f14f42c4aca799929c136ad8c31a646d4113f1a625cb30958b3184508a752caf8a595f50c1665f94333c57c5f99516e59c50a7aab8c78bd8855941eccf2be4bc4a8ad81aca950c0d650d651a60a52b09308550d8112b25ec28955a4a38274b48b492ac09590f22fc569861364ac5095f08f07c538bf0b24d4b1067ab619ea18be8954ac978b12beab84acad8b328621a9216228434d6512b4bc53834ca15a4478be85394261899abe12a6b83d9663b8c795b0c76742b63b84aad264c46cd34ac1dca78931a62b6188a7272ab8cf5042d2b28b316550ca4a7a57823c3597f0c724c2749709343c224ad0c922c43ccf2a415f31d9929c152359ab2fc5b81b86b2c452c8d92b12b2747311b06b31c24c8b3345a457c8592612ea08b116e2fd3f2de16e524a0a660bf4cc325692bc1ac578a115a2c4a593d06a1843b8592ba2045f8cd30c2041849d1621dc57c792cccb)
(br 154
(k 8 19 0x41893524775949c8b2aae35ca18a4afe5856316127aca857a865249e94b2ba3d97f12613a6b8a16042feb196e0b31ec638bf14e1425b89334c2a42bc4533c648679ab2864e4a593f12628635c499231926cd812666585782596530e4f43497f19e3244a947604a593f15c4e96e2544589313723ca189b1660925393f0d32fc548549962ae51ccf09eb0250c998cb14333c4f5232bc4dcc59912c66f4c293f2b650c9e979059aba5e4b198521e4cd73654b115d2de58cb593f2b64cca58658d324c1dcb28cb12aab827e4e4af27a4dca182d0ca23c4e897296df94a31c6494956414223c4da92302ae8af17e2fea7824d4f1845cd6117b59458cd595a06a5885858129e184bc973286ca850d7f15eac81554f14f5644cd472b635c2854915d3244cc971dc2bc9990f29665859581000942ae8ad4f4c3)
(br 178
(k 9 28 0x2f26787d1024aca18a758c2fcbb0cf31cb383f95b53c12c830870d4136879262e653c2d9962b650cc3b022c62c95e29c4b8cb09750c33c93106044b3229c592ec31c310fa2cea483b8cb0c72fc610c71491cc9f96e1362c65f8b49062c66b93d04388311445839ac64482146b23c32c4acbb11e3e8358c254823cc70a932c8129409b12c4198e15e31c890631063f86381212b07c2597617632c250bb0532143527a15e3b85d9ae24ca10af2cc03b8f2cc98112e11e5490b0ae20456ccb1430c2498499765283c96607b0c4248791024e4498a92843484d2ba1f4cd04094e698b497f19e2fcb18d308615e668610ee25c6d1862e61364ac9b8a708333c284ad94b292c58e958c298978a550c19a4288b14e1dc931660af116b192b2ce25c8d857a9e4bce19a30af5cc748b32fc50c418b32ba52ca499630c58cd31571434e4a4b3a1262365d8d30da574a594f14f56c6186a568658b485999e20c9e9520d43b98514207306a2c8a10f4389620ee58c5389309f94315e4dcb093931c9e94b2941dd4908a2ba5685b8ad34c08e568da1a6598ad93d2361dca48ad1732bcc313d18652c598612864e4368456044fc6989713d46c4f4cb29650c17e578da5886381096e2bc3e84091252c348452722c410c6d0b10c2654189496b41f44fc58ac6ae81dcb10fec099a3a85d8428ad2fc24c2c88f17646cb395e0e6c98a709311219a398bb1fc2922c6578e629c4ba5e1762bd4305d9526b8a78d7316524538813026582bca90b19524dc439811cc538b194a25cb7057897a86549490a72b4438679430525cd4f17e1cc658b714c2a4258b49265243b8cf1964185795b30c58cd31941c45985a53f2b45d8b4aae14a176409492e6a18a1b0233aae856a9615a9c89f939296114668f20da5884283d30e1e4a787f34d59)
(k 9 29 0x3d84527e52c658c32b26745f50b25e17453d3d0452c4175811920b4624a091b21e56cd293728ebe99d3127042ae9e93760425d3335a4fc428a785894111e35c748ad0cd63caf33a18953ca3aaeae82a5635e4604a113d61442c7906249b8b357581057ac6a099135a42ca192f2e64fd6925429eae93d1922c4ccab22ba1156d13f32d950184ad12658c8535a2564e8b318613a9e8b71421241697d52458463c55d492f62d2a78571965f4c18c18f64e449933246162b0854a8eb689f82bc1ed9b099996a0ada4dc1749310f4bca9382165950af1264a80b25256d19e6543896912ad2b0229e4dcc0831c5f8bb1422c43c95b2d2d28b0a66334a1ada754665b528218e4aa160b30bb4cca39232fa634b1939126cc83c92aac8a48b983b8c22e69f89327248ca3ada67442ccb0b1a92c083c96225585030a9214260491b0a6d452d5f28e654b089cab2272274ca831236334b10af21624ca90a95053d2940c3274af29209369424cbb0bb0c2ada978cf2bca50649522045b8af11650ccb10a50465)))))
(br 107
(br 133
(k 8 28 0x2796a16a2e859a5e5051b08921c9995904090e4e8638b62b2b1a9210e2085292627c1421dd492a41664389d34c1425aae613d2d45489d28a194b0877112234ac85494a3c8498d616a748598b5254284126b59a62344e8d50821944d8890c22a45d94e17d2d4d992f2b231c4e8d530c2eccf0a91aa2d4bf13d0e9524509922361ab49d3d1a6504a190f2663a4cb08b37a2ec5f8a91a41762a54b0be97e196a7835b021fcb197325e8d85dade13d2d42a54326ec38a192f6644bc2551b6145a56d0a1176998658bb17e154618a70521746a88912aa288d8b518624e4086d1524e893856d5f17e17eb9a965fc60d431274bc22d990b33022a4658bb11e27abf96318650d1b1435645953731cf5)
(k 9 27 0xe909d1523a5273024bc2e88712a2d45646586595d1aa2dcaf1423a42be6196a504cd85aa6e0f25f8a90acae65049ca5e9982a47913d4fc4fce926e2549798e2b62550f02ea665d843c9797610222cc327e27c3f9472ba25e116d58b30a74fca398e33c31cc91432544cc4ccf52d427e27e4f8a9b56658bb14250c2e89f99e4bc4389516a548bf52c22c1665f8599d21e4a58690952843546185d3d53327e2928785a98e2665d98f2ba5958705f92f2b22bc5f56b28a19230c5f9ea18649a661ec6385497652cc796558c14552553272194b987526a57413e65a962542d5330a71020ee5240eaa590f604b507b32c468878a730c9984a96e2eca109516a234af04f94e2dc749261364084b52c349952c61dca99490de2dc5d95928a114328af11224c358610da2356517e698a08d328a15d24e23ca28c94f4278870c7604a11732a4524bb0bb2ce56cb094f2ba8785a8a53a450434d7305496a2eca132a31c284e92c2b28548a50b331c7489799231e5d89e96e19b2ed670c943c2dcd32bc2d4529670af2cd7d0d514219eb28d219216e6a8a50af2ec6997e28e2ce5f5490ca5845f85b8ee324c30a52e634c4a8751490ba5a84d0a159410e4d8b62d66a8c328e3245f8cf52c2942a4a29432829e9651021f49985296615421e2bc448d65d83c93628452cd505d2dc204a593a30c4fccd90e14a3a8a593f15e21cc708134c15e529d265830654a7a284649af15e2deb98a49661162ecbf0a51741943d9021523c84194916631c2c8329022ecd797d32c2ed850bb06d50ca99af0e62042a4cb0bb1ec59a960bf514a4b3213622c26d4b09b5f4b392a2da166b78c92ce58c9994f28a97860d7d1925fc978bf1765a4c33d51b))
(br 154
(k 6 22 0xb116e9586b28e4fcb99332c65847712b12c4d9490b294eac8255671260f2ca97e4dc48c6119e17ec1865a9631c4787d)
(br 99
(k 7 30 0x2a6659662869f8a993e1fc13a658f627e4984f9436dc46c8712a52c1662b9161966996325e85869a6e1664788d8cb1a64d8594c289713e2244788b1aa6786aa7a34c42ca70cf4dc52d4314b10e7aa9253c27469a5607f4f4c18cd2b256ca18599ea4bcb094f1363a4b512b1965b82a62a4cb42c5a97e14223c6a94525e52cad8a917e4186990f1b433c9c9452d249c4795b1425789b93d17e5d85a94f30c28523)
(k 9 27 0x1532c667c578e95245895705fae69f8590e90d66592328e8d88314e2d49b8b0ace30a0ea508659aa5642bc668d614e4384390215e4a8959570c2524a98a992a46c3d89b126142254cd2d459ccf0810ee6444e88b2b25b8918ad17324ca79571572545789b13e5f85256516f272a98aeaae4fc6051b13751c3569585aa92654a39592c6be84fada13a658a70cb48c575333a453c999472b229e4cd372f25b4a28254a711246c4687b10e2fc67ace0b1514cb0a152427c2852b17e1651dca705797e4a99a0b53a4b38cb2c651cbc93f12b4dc9191b6144ac9988d14f2549c83b9964dc55d832da6a8b26982852b25e564669610b71ac4e85b0cf1ec4b8539761a6458a4936142498cb30c46cb28fa1962ec9b8a72a620c618b519a48d4b11e36612eb69412fa1525295d2ca33416649c2d97b1e425cab99b0de2bea196b0b69f8939bd2de2b4c316219a999415145f83497e53c3985919a5489b0fa3a4508c310218c514b30b321c25c8f1628d85285297e334618b110e1cc4287a05492ea28f50f66146189b1422941bcb310a1544e85f8c323c25c87162ad8b39332b2524a793f43c54c4e88f33e64cbd96f24e4ccac90f0772fc5389f2ec2b4214a11d220cc293d2921e43a4c30c31ac2ec870a7077334378791963a86593a15a4a80c5a7aa2abe504a59872e64dc3f88a28421c55366254b30a58492b42b83ba362ec2c8b32fc0ee27cb98931bc126a28aa4dc32c4a8ba2fc3a9626985386996625c34cbf1866a8236694a927e1521ad635245cd570a950c6a8830bf1a4538ad0bb2cc5145f9672b220c5999608b2fcf514925455c7a95b2964dcb98950a962cb118610a1a4ab89534c51426c5f87712a4299a6784a95d27a2b423d5b26e14a5f8770f507722c3d83f33246cb308b1342d83f8539492541e8b313a6984587931650c5988713a6a83b87494e2548d8ad2840bb3d4cf30c4d8a78a111b2fc932d50b))))))))
(br 122
(br 121
(br 93
(k 8 28 0xd52920ee0c25990e0a13246d26e10e12ea298723c11e648fe1920ee43ab211611e53cc932214ac186d0d22746a8b526ecc8bd92d2364dd850478b239c9e8972c40ba21c5a9372861b48f52c62421d1b07d51c658b71422b4a909716e4f8a78a730c54c598b793e30c27d3d0da1dc459431ac51c23caf11b514a903a55ca58a71266b4c28b50625057d26a11e3693d34228e2cc7526661c2960a92357d46c46d330fa1a43186d0e71dc1dc7514b58ca394152415ecf9472821ac3a89312e52d4308d96b26623ca5a92d49371594b45f49693e5f825d4b17e0fa16e514a59af1924787714a24c2947f0ae1ec2983e88f2fd4f08db1653c4486f16e2844e8b194129c2fd37116b380de4e87f29c5fab62caa184484795229c648539425788d9270fe4f49b99f1ac15e478a917e50c4b93d2c423c4b48712625c648b12ccdb)
(br 87
(k 8 27 0x6486d89514e1991524f54928227ab986d99248ccb14926c97912112508b91aa2d46181c4cb0cb30c5a8b92742cc6b9261262ccbf22a07912a449631b64bc29cb79921125087b0c946c4bcb787b13e2545714a234890922842b8c92361ec4f88725e548659662e46a8b518608d35c5987b0a749cb191b1422dc3792f16a2e49d0db24e3247f1732b24bd150951167385dcc91724f493035c59947282be967454658490ea5fa9e0b2236514d71862cc1bcdb30e20c5cd2f2821b6999234ac256618971261ec4f89b1b62a45c8a78972fc28aa794125a5a4399612664f4cb2c417c36ca3b02306234a38d510e4bc649523029989317e15732c4fcbf1862e499962302b182c48b0cb36d2702a4db2822fccb0ea0a248cac9621626183a99210a3685a9261964f8b945543)
(k 9 30 0x5cc53d4b27e504c39371371271b61e54f2ce13d49c4393e27e4786d8626584793f2c4978b38db069192a590b0d656c499570438fe25c6d89513a598a79ce126a19372561ec4549b13e2c449c296254a3a4ea795b2564dc52493a7e55c2c49f1571bccb2a45fca09452b2624a994913e5acd72f626cb70ba1e4979571ce56ca18b158c36c5889514252c97854a4e99838839c8b13e324a92141529f92728611649ccb1372563243d88f36c3245b92e12e978a51620a932ce713e39839a13a2e63f89b0d656ca392d2a634987106524d72dc4b84ac2f9571b6a596d26a5943d89527a5992f1ce2c51b11b020d0b2ae56ca389b2664dc528795f47f25a29e5887312d29e2dca70b150cbf05895227c539aa11b0e619c9f8a11ce2dc4489313a549721523524549b89e96250c5256716712a5f46d9491cc166308790fe4997e28425ca711b49c3388d91614e4083093a2e4b50b112e29e459632ca2ccac95714f6dccc92f13e4fcd081662c56f10a25d1b25e1ac4588f19658c4f93f14b1161791724d4dba965b8e728ea793a16a26a204972c61aca792f3422fca3a8622a25ca58bf0fe2c53317d2b2a484794e324c3)))
(br 123
(br 109
(k 8 34 0x11e51c5892b0c70de284409471162c4528ad2865d95729642c4096312a5fc318a523c254b51632dc58d7353c259270e62c69793f19d1fc03d53d4325c5ccaf13f2de57ccb8d6256b392326629e5985d8830b31621c4938a510224e4193a0664985db521765b8a1916052906a18ad25e6a4bf90b2d62dcb38932664b84784b1ac5cc7318e2bccf095a9e1ec9790b2f222c5896715a48c4993312e63452c56a862f861d2b10659c3f895a4622c4b95f25e254998ee0959764197315e59c2ed632462cc4a8b12665384085692e28a4986f0ee22c25ccf10e11e578858bf92f53c9196f29c4bcc70bb4ac2bca18b314ea099227e2bc4789715a2cc588a716a59c9b)
(br 133
(k 8 24 0x58c5f4bf27c184cc8731365693d0b3ac65fca912e0612b450ccf22c3a829cb302988d2cc5f9522142cc478a731c2ee2f8d613e66d8b05f07a1fc2a54f0972fca2926173286598e6126061524976a42cccf2c6648674a292f0fa504c722a5bc3794f266958959aa1621a4418588691aa548870b151433d9335258c2a65f93e1432fc9b049afe1cc2994b2be154c70bf27a25caf95714264c770a129ca91722d4a08b10fa27496847a9664c4b96f10657c4f96716b192cd8a51426a4b305a5432a659d7f143664c683d302614bd96f24e0c950caca96514969a96740da57c499b7152136bf83a89b28a59c50ac60b24188750c3bb0e0aa3545156f4acbb)
(k 9 29 0x4d4872bc5288129629628a408be0fc3f8c90648a528252c5d0c6b98508a90f62945896e2a6286648ce43a561fc5d07e1425788f17718c18d632cc4298e2c43989728e0fe6a96705728e50cbf1632563785982754f4ac31c5f95e25cb38f60b14ace746c5384182bc9696f14e58c4793f31c5f966192166b18b72824b49f8a75fc2cc6328e2c44b9260a90af4acb32de24c588a710a2e44e8b512e56815a2a4b32fcd487b2822c4428b716a51c6a9631854ac4ea4627c08b18e61cbd90658c53dc70af1ad432a65fcb787713e14526d670d530e54c4983e854992418a70b606b5a4be89b2ca7381f48363c39c41afe0a79ceb494913661cc70ab9063556f0c92ae9181fa829588d86b31225c5696614e50d4b08d8a120c648573422c4568970ee0a65988d95e5bc5156716162c1a54916a26c4f8a723c2b4c69a90ea57cb08772ce0f4b198928e2d20b122d8d0624f43689b0532cc9a8588422c61d8a199b192294d196b2be58ca787d1bc4d4c70ad6a418ea48771361a45a8a55f51b08d0348f648c4d88f50c9e94f31a564a913e5f97605a9665fc26ca2ac61c4bf10a27c5c8a11aa29ca392b13a48d33067cbb31a52440a866dcd493d192296b9899ac653c4f8c712e51ccf)))
(br 115
(k 9 29 0x29e4bd2b10e45446cc931c919591aa1632bca72662c431cbf09d12b31c930c92666785392e2fa5a82fcb319e56852ccf14327a46cc935c0fe2bc4284996a53c639b714f236a592f4acc995916348c17e22c9f84ea9e50d4b2b458d6f1330538e62b44787f12b22c9d1266b8a78b0a468a85385f9266489730c4cc9f26e0b34ccb396f26e53cad97d19e4b4ac93a1a4a989352c4d84f11e354378339924ac4291b12e27c4485d10e29e2a49b92b13e214af8cf06b25c9395a12b23624e5688f274b114b31c2a4bf32c55c14f33d2711655c9f96658c4389b14219e568b10fe24c8d8d51720ea292459592fc116ac85f0d61d45093d31c2924d8a913e49c3c9632661664987110a20c2a48b29e32c538ad2ce6480bc5499229c6589d25c16663a56858a484185098b2c496a9e29e9e93312d52c13559c459626788d9332863583252b26e52c4f5491fc2843248726e52c6a84f19e1ac6d0588feaf8508cf1ae3544288915a2c44e95e0de5bcac8cb19e6389a864a564cc189631264f8918ad26e1f4999430870fe8d8a119654854846d3359c5e52306a16a5986b0a491a26c538b126a48ccb096a462cc498359969e88d8a91f40f6569ae2c6a1896a6e0630ca1eca914e1c4af2fcbb)
(br 109
(br 93
(br 84
(k 7 20 0xde3387b053c7b31c968ad20cb384996632631c8f11b2fca197e1945088913a15c9e87f0ce0fc4788322c2fcc90cd97e35ca50c4a4623c439370a618c858c92662cc3e94e0fa5885f88f1ae4cca182d1924d452a8e2ca53c5947f236106958730a61066b89191e5b821c450598ca28a9588f02d29c7b16251caf)
(br 154
(k 8 23 0x2b21866b86186b95aa1896a922ae9e9a926e32a2852b02551c5948b12e2dc4384923ccf8adabe11e4f47b0c34ac148a792b26e3783d9120eaa38ab88f6a4224af15b2ae6745258728a52c9b89e9865642108933c9d01ba8628647823cac986a78cf17e4dc7d07b0af15c5f94f16e2b49b8972b2528478538d216420c9737e35c284a798635a11ea795a07315e4dc7b67c2bc8b0d75fc29e47ade0e25f85794a14223c7f0294d71ec478a72de2b44b93722420c5686f17e1c43f8b321d9b0cf16623c5784983b2fc2252b12b2465e4b095930649c9688b29625c358832dc24d372c423cc9)
(k 9 32 0x23625cc38af16629c2952b594b085d0fa6a42a95910a51c2d51514b4b4a28c902c54514ac09790aa0b50bca82b295f50c12644a8a29e2bcafa56141285230830fe2cc9588f1621d43e8622869bb322c624c6497d11e2b4b685528e214d48c229e6152d0249632ce1d457a866c418ab22c89d27a16514b2854306bc95a961fc5788b2ceb29832f6694c0a9e1128a9912f25846a55928e4b44b45d00d052a28e2965114648b28ac8cf0835945f8a115ea186b0ee1fc1d4b326632a4cca59af15f2966acb1b0656c358892de61cac98935c1dc52cd74dc4dc388614b44cda904e8a111b1bcabaca1ac598af4ac1c444a2a0a1256e986512e0922c86b0ee50cd89370ce184388a19121fc678bf1669e81aca107f25c61992d68a185e48366c50c8f16628a6b8a0b225fcac99d0a14acd4856d652fe644e29a92b2c28a18455b4284c915948c505331434dc225151414b5991b4256448a70d235c3a87d0428c258ca292d302624a0999066092184b50a22bc31c8916e048528620122ca3e8d70e61ac578832741843f9861862740c4cf1372dc5389715e6048f0613024984782d91e1bcbc9812da5140a84127a308308a230ca081a46129ebe9332744cc9306133c50c4792e09233c6508a17419e2dc43893186308393024b43a85d2141a44997e10e24cb515e2941d06115a23c6384f0fe0f42a8af019664035afa5288f50c998921a4294b516e16e4185698614a188b214a0fe5a8cf15a598498c394a1f4598c332549)))
(br 99
(k 8 22 0x49c50d2b2a4d481f4a951c2f88b0ea09794e214a088720ca11632dc39829ca114914e3e88f0ce24c2c94330c4ac30c9793724e33d432bc5f824d2b12e2fc8592f0e62844794a126282448a493625c3e883102112538a126a2fa26c9e94f2561843685f1421f4418a72a4619920cf25e1fc2e8a720c5b85f26e26c42c678ce2fcb54bcc329c438418de42c20c8f11617c16a6188f0f63f87511209e508a588314c23c6314132452893063126578578e60be50c4981259342c1a4338338ae6557d1792842852f2a420c298a914a4f42bd4349c42c294932fcd7)
(k 9 33 0xb332c9d01ccad30c4d82b62cd4b2745289b2be658a390b5cc8a8891266b82a48b29c14b24626c538672743792f2dd6305699617c3792f2be29446cb350c29cbf0b715729c23d430ba204388890ce2cc2745b95b0ea1ec4086f09e21ccc873166658931362842fcad186418634399665694526a6dcd4a4e48c9e9730ee23c9f89b14a14b2b69394e66c5894f2fe286a389333c32c448a71861dc588cf0ad22c50a6610e1ec4e8cf1e429c33c618a11065b88d97e50c8503b8b327a2944288f0f21ae538890e22845493a2c41e85917e0359165387312a42c598570ce2244d89d16233c3a8c3126284831fc2b66194f24e4fc568b714a1642f86b0ee13a53c678b7186658b30ad2fc970bf29e2cc19e53d630cf14e26d7310e2cc0fe4a8a92fc389ae19e9985f92e28433c498a0a8ea18a489313a5bc3d92f16604f2741e8a13021cc9791535cab93330c1cc274c317e2a44985fa8619e4b86b89b4b422c4994e5684a80c4a199e46c524c31166b8a49362c44985b94e51c5486792e3385f8a10c31361fcb490b0ba29cd70a799e4b8a94f4b51331ae2853706704e8a79868d8a91965048588912629caf9ae9584d89714214a4283f86f23c22c9308b0de2b4a710e6489b89997310a48ccb10e14a5387f12e26c4986b93a136368a092f2dc15a678b710e1d49506715a5a8c311e1ae5986b8ad12e49c2c88928435cbf0beb3225c4d93d0e2454478a48ea21cb486d14311e4983114e124224a28492fa24cad077614509351866483c8a12d26145684516a49c5f8d716e33c5284991214a648a08a51422c850a6aa385b83c99626629d2b10e324a38932a425c0cea38a90b2658bf24e28e508cf2c4af)))
(br 145
(k 0 0 0x0)
(br 107
(br 133
(k 8 22 0xc909b4f4a58549260ee978d50a4966678a10792b64ac979a129e4f4499861964385d0a913c29c6191633c812d64f44f92f0b359c2486f14e23c4f4a59161745289b10e46c548a12d41ec2951b13e49c08c479521d44997e0b32b42cca508f17e548a708b27452c4d88f14e1546186d13c25a5488b5644f4348590da24c4488d1745097627a2922faafa965b42d6a4ab617e4f8b1a5e14158c52d5f50c25e505272da454a1afe25ecc8b98a191552c9697f1a15a431ea191e286318beac630d1b0b1a864b49eab20a11bc1b4c28a92fc50c4f1862fe3f89f61c336a58bb19657d37033a9224e97ade4acc7)
(k 9 28 0x27e0ad4fcd785d1aa51cb58a714a3245b98f152a583fade2fc9792d0c3050c9d2d45395f0de3544d88d1cc5fc7f17e22419d151262a46482a4bf2ec52d2b4cc28a9589587f52c9f92d17e63810c10c4794926a618598ba0fc2783719ea592f27a54ccc845a7e2fc9696f53c116a18bb25e5bcad95f13e9385f86b0ce2844487111e2dca785f92a1ec9e95e16e0d552c3da5e0f63f8549424e88d0ae1743c8872cc2988f0c620c5793328613a07b0de4e9350ba4b44396629e4bc830c6638408a922418e4499205145b25ead85f11e71cb70ae16e5a87152c1f8b333613f2553525a1e49d13531c418c930c25aa798709e2dca38c3aa660c52c8f0b32bcb18c326611e1bc3f8ad95e10e2e9ad3220d65a8a120cbb0cda7e059a962558b0b730c449470de6bcb9a9e27ec19a10a78a197363d4b27e325490b7a963593315ebe85685494a2cc3c8af0b595a1748d15316658d8925e14a3d8d51922dc4a8c32fd1b14b10e2fd3705489f96e9e95f13e2b4438cf181152524968812fa5049595f18e4e8152e287b4f4a9a4e24c5391509ea362a4569764dc0832ec5b98319270c61a7a5f44f8cf14e454a28b9a7e49cb589328257c9b8c75bc31d5908a98e16c4d82b94e1ec398ad16e2be1e5271161534fc9506b30c4fc5d08b18e4381acc311b14956cb724e29c6389e14723c8d9760950792cc9d0d630ccf52c28a2ce22dab09d4fc9537a664968a18c68b3564648a72b630ca28f25fc57d270ba4ac8d8bb4cccb))
(k 7 23 0x1e42cd3d25e4cc6a8830c92fc294b11631765a84f92a1365381764589b50cb98a725c3242cd3d29e59c5f8b112aad8254b32b42cc5d8b12745f8a90d623d1b1622ccac8812824f42c49d06927c3c8bfa7e0f231c95167514ad8514a911b2fc3599265832c4ccbb27ebf89eb3652d3704f8ad1cc53c7f17e1024593d0ea24c8d8971622ec6498618e958a1)))))))
(br 116
(br 149
(br 192
(k 9 33 0x24c4290b1122c4608cd2a60c92d6578c71a69b97d5745f4668c10844e86515d2d48d97b2de55c614af97d31255c2d4588ae9631aec698519a275d518539c46c59059b0a3046489d67458416aae97e274c796f704a4a960f4312ae94f0ca27457485937295c50951d416a16465a9610b1ee3acb555cd896311a654274d592a2decc8a4a3667436b4a0d72c25f4ababa2c47b93313a5bc6694918552d470bfabad49910266caaa651cbeaba664af9a9322614b19a56d4254c694736aa18a58ca8a10af33e32c6694a2fcc595f2fa7355d2925bd410cb0cb5745c85c98515442d490f72fc2043d14933431264ca18b152cca9b52820e22955d2d53d27228610f2fac58be98f1064087396157cca8aea66162574db52cd68c2b3229650d3915d3329b89baa623613ebfa822a661416ac7a965053d0b7a9643ca08a185bac29991b3aa6b49c8eab2854c699672e65955d0ce2babd88b1ee46c312aeafa204b196f2ae274c2861a721a9366ae83d31a1532669b8cb23648caf96f2e6744c7a8e0b4654450ba2743a8a395d55c55cb18b334a6749b92a5945bd85091b0a9cac230aa18a798564515)
(br 187
(k 8 26 0x39d3921e32c4a93709d5fc55d4f11a6241cd3d2b65bcce855d152de43c99b2a14a42873b0a272a9ac2664c694b04f859996294439262bc3592f0a12c43f853d572666e4c49b13325fcb0866a7254c579ee18e9b86591b43c5842e62bca518231c5a9ee6a4c495f26e30c65a7a2e68589a8578b92944d4c122a53c5a9ae0612be2fc58966324428598d64dc3f88908532c52d1509b46c8589aa7a73aba29e4f44549caaec785743bb0a2545a98d14a42cb087b93516a0f46484d3040eeaeac664c668750f755c9989d524126be86d57d184bd99137a6742c6beb1a32ac78c12de32c999231924e49ea822be62c645992b625ea7815d852fa31cea93d272a59410a0a72664c194f3266746e53d5745ad33193193266b78b58f7574618d793d52c24d630bf295490b918e50c5687519a2fc1a8a11a6294d587707735c659491125fc5fcf71a52ba5853d4d565)
(k 9 29 0xc109f17c17cb72ae204454b31530be6485b8b2ade34c918ee2ba524a9849aae324a0b3e0fe192578d363c1661dcb72a69b84a89f15d3dccd1492ae20c8d93310a274b79610b33057f1472965fcab864abe6d8af9412fe12621c9a94b11ab294913e618509572829788a85f465591204cf92f2ce2fc7382fcc3aca16ecb8a112a59d8552c296b2a72296af8ca8da22a579ad33233e5bcbf9994d4216b09390fe24cad92f55c5f4b28ee2ca998c88b0a96a9839d0f2be4d4dc82bed497334ea5aca5acb797f25e6643b93936a2bcbd9335746247386daca4ccaf9ad3324d4da8af4dc16e594af99131263da904f92a5957d2723249184a90a734e08574b5272b08a537a2854108d0811dc34a3b98332221639c6b99163ca584598f64c274b709f16e7595b594184950bf19a5286b8e71ee55cb59374d44d5610baa4ac632c4e5572fe60ce49b10cb5bca59495844d4b53265ec454811391545289c95a71412a9c8cb2a657c9190f3566a58511546c362be9531572fa4088a9860c35250b1356a442d7b1ad25e6c4d497b2ae6551b272d2822a50c7935a52561362294428ad19ac89470852dec487549528651c528a5b2a6b42d5493526742cb1a236cc864d0f05290211a498c296f36cea99552cd685294b2b443d9916b54c5246d8b715a34c578878ee39cbe9a958c14c5b8cb1ce2c5b11631669782cd6f3065fc3f8af2c656d371372368a8be84ea96a18ccaae14b204cc8db1a52e43b9632922bd35057b0a5fc7386dafa0329a90b30d650b1aca1cece864d8512a4d45957f2165bcce9b32f618257ccb16530a42cd303fa965fcbe986d48215892bca989bb321ce61436d4b4bc57d47049b0a34c3f8f715f4d53917d2963dcc490b2de4e55714b0f712632c85861a6abe9372a651d6106309511a2142359924ccd8cb09334c52840a161ee24a92ae88d94b5054f)))
(br 155
(k 9 25 0x4f9432a66b4cc95d2da4f48a82c4cb42c428cd0b333c7387f15e4b4b1814a8784a9ae12a4e8cd1ce4b41dc57aca659630cf1822bc5c86517e5743b92d12e0e6738c916e29466966998b50d7aa65948a94129e4e4a492d27e5bc2549694917e2d63f8970f69989ca862a6b19470ee5ec16e5388581129994e0925089d5ac29c8590222ac98539963b85b94a1954cc8594925460a9254c5253f3426d4ca92d16e4549c97b05315c5796328e4f817ea99474546d0bf31d0f0b28294a157432c952662caa485096a6b94710a4b49ca9669827d4b0cf32d3514914e0b72747310f0c71849315e0d72bc8a94717e29c479a318e6782849325c51cd305398e0c258cb9a1e66c9f8d30b151c438af5ac66c69a7a1dc25cb31925fc9c8b09952ca2ca9f94b0974d4a4a861652b45995d14218115a584bfaca6fc4099b12a2cca516a12e5f8c90cb15e608b28c145411251caf2c64544a9a612e2242bc931425892d4cc2d4698cf16629c304d7192859b615a325230af0af057926698cd16e204a709c87534c639421422e463b4a23c36c4e88118e648578588af4e4cb25a5242942e4775940f2528650da6540da5088d45458881182274968b512a524b30954d4eb)
(br 161
(k 9 27 0x698ea3248114a2d44a8ad26a13a3244f95e13534d390c21a64485999e08b4cc34c4fa9631c5086395e56c9304595a13e6093f236182538b530c2ca6089516a8589fa7e40a9621c49947274c88a5abe27ed684a9423240aa51d392946189fa3622a998c2b3214a2c8a5867a729a9962e630ccd98716a2fa8d93349c2facaa820611d49a99928e254c0a926b92305f935296ab88112a29e35c609992beb283a86b8b2b98498bf1ae3246f1394fc978c98c08c2a4858cb513a8a8c293f49c24c5999e28e30c2c45aa721828a8c9139504a48a0a4e5786392712e30c418bf1623046485794a4d425449caf1ae5053932cdb08315a324858938b54e425ecaa821b6a482bd850af454408cd1862e46399e0594bc184458af18d664ad1023349c8cb5944f90a0b64cc1363056309b33cc089711551c26cc712616c55d4f0c117c20c6b1161729c84a96669827c851262c4528b30ad22c649233665f82ccad1422144a99b0bf58ca3a361a61a4a092f1355946093317e524bf8c90f65385f8931493244085f9062cc50a160cf0d64e44a96629ca389f14731caf3dc614618a717d6545f8b115e2842a8608ea15e4286ba6a1665a9270b325c254cd18e19b31cb2a720b3304cb0b32b22c2409492825b49e98d3026486694b29e32c4d8c927235c5792727ce7)
(br 164
(br 154
(k 6 14 0x308db0968c249c15a249b65385393332c53c649d624e3ad991631ae7386d99e2664b57f0c331eb1ab66dccf8971a659c6599b24e35d1b059afe7b83ad5726658d47)
(br 74
(k 7 21 0x2dcd7106ae8310ba5b45b432cc115e0bcc12a64ccb68af35c575636945f430a8e0c21e8be8b20664081458527c184738f712e16466cc30d22d45b96d2a66b4ad19e030afa715a527431a5a86bafa32c6788111a2758119a1d4528a1)
(br 194
(k 8 22 0x568d324c4e8b195a19e3048f3026d8670db20c1a65a94e18946d471773244f8ad84d9a6a98538aa13e2fca504e8a534c678930d319e24c8d9366b843d1b15a51ca98a7182154649ee15b36c5a98616a7380ee5697e11a27cd310221e3dc9719335c35ca10aa16a5286b8db3024e84e8c356c2fa4299218d0aa114692ba60a160af3245386493e00a6086494a13e63430aca7584b8b730249cbe95b29624cae92d1ce2842743096a15a2a8204a50c26b8c92cc1042c82908a1f4d685d0ca0642048d2ca14a50869182184cb)
(k 9 34 0x1d6bf81ec612a64bc4f8e715329e85a1e13a2289996320c58cb32b6564b0836cc317e3345b8f71841a85dc611676f49f96a5aca9804b32568eb10652c6595b2b210b4fcbf88337a59cc395b2a662c29d6f0935dc19a5f95b4ccaca1e1d62fc538668732cca9ac60ad90609221630a1e5a88119e23452cb18cf2745c95910c205610810d308558cad0621f44e85982c96a274758c31962c64f8ea10a5c8b1ab222aca06205a8b70b732c5f8c20c22089f07a3a85a8a231d650b516457832c9d18e1f436c438c32d44585a97752c4f8811a43688d09216a508b924e6b82c8184855f40d763423c3113e7247d0611641a4638cb214228cf102234061214408ee2cc6b95a10a5c9595942ca308525855d17f24e10b0b72a6a78eb0b595ab18c215a348af0ad23426c9d1720c23ac8313f27c24d4b2c2b28cb1941d419426c5989f5bc56c6b91b0e60a49d09f2e41f4c309d14c29c4f8d72046688d0292b443c970d713e07a4394b03e04843c7d0972743285311a2b4250a789335c46c9fac62c65ddbd2666644b83a83290232d0f0d463c9f858c8152c102a5ad60735bd990af13e6684e87536c455949386d8930eeae9821332fca795329656c5f4d71d6c0842d6514b030c752d4509530ba564608b70c118e564509021b446b4a33c499ae55caea7a15435c5987d1722bc2a8eb0a71245f8cd31a2742c8cf0698b335c5c87710a25c6690210243c5f8af16a3ac85b9216a0c8ad2942164289d32496947))))
(k 8 33 0xaf112698771b642c4998135cbf8eb0c93341726b8f719a40aba3042686103acaf10225c4994a48c0c9b51821841091a1922bc6392318634c6d8529ae624591621744e81e4d710b04f24e6b97f1b6192758648af30e25c499272741152329423461182c28ae8529ae1a82c58515f5746683d093165470eb0adaae2ba5792d2e61d62ca8e6947396516625a39c619530a542cd707a5a809435ccb0c08a38d71e44684a2055d2943486b8af0f47392d09a16a2e8656346142e4448b119e14a5789718231c7b8588c136c758cd2ae39d5d2b2194550451820e711496927142304d71020f4918c931aea86597311242cad96d2b24bc2cca51d457412d6a4a5979594ac8552bac28a52b459434c3f98705935c6d8c32ca2f2a5ae61532943f8d757c5944ea5a39c918754e42b427d5d096a3608a6d90b24e574d70ea30e9c98d24615464b5a1b446c32cd70a795a6d8f71a62f2918de9d614b575470c956535)))))
(br 149
(br 107
(br 115
(k 7 30 0x52cb09412a6324c385f926cf94935e56c598af3cc3d8c32be2bea189b05997eb18afa1619c27ccb14b63c2fc2bd1546c03e27c79a962362a4bf2864388d95f2da15257a7a04da861dc4687b2fc408cb3265d849857ac619c32ca1976a781944389b20421cb31492d4b989517e166354af1e61366184094e23664a5e12a26c18640a5e4e49983d91b22c448931aa2e4c986192f03d54c4987b2ec2eca909b2bc254548ad1926585d8ee42d0f)
(br 101
(k 8 24 0x3826b4ae8c3057614599912c246c608d30274a128a354af21e182b4b5651cc79733126a4ae98128254cb08d352c950c721c2a646a9201f2de31c3b8950e64390f14b1e421cb7a722962e9331332bd5f176142604458bb1822a46f0398d3254c78670c222c2549d1524e4af90f2ca2ed6d11b1392361bc9b86489f2ba4495e684a584e89322c5d84f89c96f302578c0a924d4a2859a96698d994315d5b55f4f443c43c7910f30c3b85b1e62cc378af1b746ca984e94b26a1dcc89950c2454a9893216698bb53c2dc2bab791b0894cca19152bc408c909b30c608b30a542c224a910e31c21e27545302152a781c8ee294438b327a4982d93329cdb)
(br 87
(k 8 26 0x28e1a6448598d31bc9c85989509e324254d32744bcb705718c1fc5494313a05d2cc218b50fe59c608de0b64487319226ca712f13631c7b1425995328e1fc538b93022945b8892c65949a95d15a27458c8d9525d89e8a516618c8a8a71aa1ec6489f1ac176379161a631c9312f1a61fc4985b095272574514ae9491ccb2a7a23628a53c9a9495bca0b3619b1a6c79731e42cd7d30e7984546087360533014a319764688b0f63cc9a86b04595a2a48909526c224c90b31820da698699e61162f926136254d516a5f82a47731e6445b8a10de26c698a713a60c2dc6a92a22c49a1e27a27a6389e85f24c4f4c9044ad231c3997e0e61ec4b2661268781d565236114258b51424bc1f08913a3b84e9412544cc7996314114c318952dcdb)
(k 9 28 0x5f8b70bb644458f31862342749b0bb2a44f85d9a6177216b995f4f446c1cd0f4bc2d42b4bb1a62dc2ed2f06121c408a79866d830b062366390b28634c21ed59762ee979530774f49d0772e42eca909b13543c2a85f2ba1bc998770d64589a8859362dcbf0d317e4f88d18509f4d4468bf0ba4a85689b1352dc5f8b92246905aaca10e9a8db0bb4f44a88d29c2fc8d89ba7a504a589f35467c1cc59a3656cc89772de27cb18d326630c6da8a13a1824a8b91522a6528b1a6a26e9e8528878ba302c99431ad312be87d0ea4d54b2821522a63a86994a2b4358a996e5ac5853d0bf075266a594518eca8aea6a1866544088d2c25b4c88a90d68a89e95f266454548ee18e176548ad0f226c538bf18607743c5f93318e608608be6daca15a14b6056f116296358db1811b68786390f6bc4f4878de63caf8328f30e61b42b4b722a324bf0a59334d4878a91b628e8a9412ca60ae64996711b17752c052248a9312a288daba27a2a48b26616613a29c4984f2dc43c274db29e5f43b90b14e4f436c3b9394bcc3043c3fa365b4db2ec1d4514792fa54c468b93165dd3313e2de35e978db28635ea599531c19c618d52ce1c42d47b15a4cc5d916b285a939116574188458f227c548c7054b22368af88d6a436d6d05230e3b9490db124655330db174b096758c29650c5b96b05babe97949594524f30978c61f8318a61672963cd6509ecd9331c91241244109b2b42e9a626a354950790f627a31cb3ade43caf8b591b1a62d6b28c914a22457d154bc2d22a49c93d2743c9b618e12a31c5a8b7282624b2897ada124a49a61a6798aeb322a42a51b0b536c3d5cc2ec2a93321e54c468b913e3246183f9a61b43388b0a74540e66991b25421e52c4d85d59c2548790b29c6d83b9765a84385ad6936c4f98e0de26a594a284b36c408278c32542f8a922a4e860c5a93914e27c798539a62ec61ade22d3d604a1))))
(br 89
(br 115
(k 8 30 0x9d06114522a57c5893e1353424f8e6608af9aa1822e92305246587d2ed7f14e2844d85d0ea2b4309330f26498b6254b38650cc1afa4d4d587b8a22e44f9992c630c6a8c922a644b388597648d4f0a59d6c78419a11025742b9490d61067593d36e4cc6f033a9e2d4a28d51671bca918107ba96254d595f53c9e90b2c62ec4998e56c30452d8f09531c15ac7a8a2d46a82854511a64a5e13a0a755d4b3060dc3390b18e1927b86f2ce1ac8b015d5d24c468c90bb182568438d630c2484a8f726c4e49f0f71823984f9aa1822923085f1165487b94b266182918932c4bf0c9097aba25ec48ad186b38ae9d60ad1bd3d12625eb986193a1ac4f49512f31c24c6084995a1264a8469521acbf0a7a8a1145398f0f63043a965055454154ad13a30a4a8bf1520ba4557308d4bc2fc9b16a7b8594c114963c3392f30a2ae9189796a4558d0f7126324234bf4ccaf)
(br 123
(k 9 22 0xa78548ab94f1fcb79632722c63cc9f5f4a9834c9f5cc2fa5a48d2fc26d2328219a1922b4254b51622dcbf1022745c8b78bf31e274c105b14c54855cb990b32a3ac5cd4927a5146754116335691afe52c7f04721c2c46085517214ca281442a99d19aa58fe54c2fd0b282a79262e6324a28db2829784f89a86b0eb27cb79450ad2ec1acb788e48c998a73343cc5cd2f2a4176978e60f31fc5d9b62de624a08a91760aa97a9e2744bc5248714926a2f85715a48c6d829d2f27c4bcbb34c1a69797f0fa254a7869a2a5b88a8a92462dc5d89f2e40cea78398fe1c44bc3f097afe29cb1ae610e8588d0a529e58ca09452fa5841f98126a2e92311524c2dd6f31ca131e2d8c728627414c15d236bc31ceb05d53c4f853a5e18e1267990619a2a4528f606491a2e87b1525d86495a28a594798532e4334db09f1921ec5494f26a5144383d89191a2a8831266082c98515a2a40b61fcc71d64cc4f8ad152528c11b612a8a8bb1062e58d16b1263249a9450710ba1ac3d94a5f85944d50431c919351262a45c8db28a1ec9b03c99a2e46094f2825245689d2d4af)
(k 9 26 0x14a10e1e4a72162b4609b62744d89511a27c5882e8ab94927a64c5dc439b729e5bc66a5e859872c626c274af09f454d30db15e998578b613a5b85d83f93a8d8324af0ee27c4d86d9426185d92f52c0f642c5a8cb36c0f2578c9334508c11022c45b8c32662e4a589f24c53c8b0609821cc952c661d4b282524978c912f1ac29c7f11632a4bc658c123622c2999a174182a586093e12a658ca99a4bc0785d2dc24c324a114e1fc9b9491bc152498afa9655c5d8a70c32749c8399a61066591b25e9e83f9b604f9965386d15222c3f8bb05724c9790e09d1265b86693e1151fc3894227aab85d9960fe2e84f8b721cc784385ba92978ee18226c5885b99a21c52c4588732c4186f1451821826593e19a0c253a921dc24c5885b99a3f8504b713e2de3b8cb1925153d0b536c274454b74bc5f0c90c90de9789d1b6176338b50a534c3549508330c4bc6d98222ac185156f1926595e758509152964f45d8a707f2be53c9313d2be6584f48a96f34d0b02847f2de29ca29571967596329246c2f99a50cc705285683296a4989b36c648b10e6304248cd1522dc6a88d13e22c6397e30e3044e84a8b98a288650d1527a48c4bc5b19a2b4324930b6aaed58abb0e14e7589d1865786105c8cb2466ac4bc9d12636c2a62d99a30caf4e40fe9b84e93e53cb70eb16e59c8b0b088b16e454a498261c548c39424bcd5a9622a0ae4992f13a8d84d8c30933122b4549832bc4f90b2fcf3)))
(br 161
(br 123
(k 8 26 0x1b634c8705a8b91b66986db36304859a11574cc648bb29c29cc730e06758c858a15cc918b286d926378a2a9213529ce70bb0bb39c799235fc08134c6d8279764f4b683f284568b294e6fc53d6719118e504e730e236a38cd873869b26be89f0bb62c5157b24605ec386989518eb684f8be51ca993d55cb986dafe33ea490617f2ec6b54c3d9411aa58ca78ad15355cb285b1622e44985f2e62d436ccd13627c4a836c6b31c2ec5a8a7246324e70cd3cc26cc12bc52cb9853cbbb22429533666846496d0a55045793d066a8a739494bc0d6d78ad10b5fca793533e51ca48b186d2ce51c608b115a14a54a3622a15aa28a53242fa4d88b28e5a439cc90e252c5697355c3245a8ad11a2946395e29239c51c588af0e622c569264a85485b15e67c53854936324ab8733cc26c2bc8b48c6ec33eb187124c3592314f4d4a494734cbf)
(k 9 27 0x14e67d9f1bcd78cf9af34d6931e3029e8698be09557d1b0a732c30d332bc4182cab4ac69785792351432a2eca70d4a4818e9794919655ca718431d7f36cbb828ab485a4a718eab8368811522546093530615d4b0579a62f8cb0498bb20d1b185246eb8639635fcdb53c14e2c6af8b28c334ca48c136cbf8671961cc2c655c859412fe6d8bb2be6385f017d811066db0e2c4bd830c638bb13d4b06597f5943da361b64d92f21c1632e60b2ab95e0c32bd650614cca58b298e15e658579821962ec57a36195594858c315e2c49e9266d8a595718658ca988d1725dc57a921cc6697e0bb21c5a89b0e661c378c305c93615259cbbb061365a997102274508c346c17e224a91261d44a85f16a65c9c84a9865782bcc317e3582ec6585d97e48ca930a2e4b10bb1025386695f18e8581925497e2e4618812169985d9692a62c4538af31a5cca495f2822d44a93d2ca979ce0812821763589b1065cce72662fc568d315e4bca38c327c4584f845a66524c799930e36c3784f8db2922044e4104bf18b27cb98831b6524a709329ecb85fb56126c38254bf51c3582fdbb28255d330db29e51c5b14f1724e9a627a1732fa5392314724d57282304524a3b0e1962fd77059c5955d4505f86599a4696d17227458a665782b4335332bc6188139c22d7f14b4bcf3))
(br 80
(br 197
(k 9 29 0x14730c6489f11210c878571022a45c87f0b11ee5d8932162dc2dc4a8b3a1e08727cf709f42c448b917622cd304f0fe2143d85725e17c3e871216274498c3096324db0d310e2ecd38810cd36c204b70c91f42bce70eb35443cc32160530ae69881192354258a91722bc5b8c327c9b15e7b9d62a45b8894f4c789c93a24c5753709f5dca295f29e1fcb185aa164cc6490f0db09a8570e221c4a9b66987b1523545c84dcdb10e6685b9260f734c9f09f30c24c3dc9f42c5307316e3e86482996e42c498b91523544d8c33cc30c8b0b71a603f1a65d90f36c1a6579e669c4f84f92622c13e698f325e126a78db15e48cf70334551a33246d85d8ea13e4285d94a504530d31e4548d522426c2ec531b6504548f342c3ac7b90f1f5d30c32164dc9793313e3cc918619d609f2ecc909f2e42ed3d0eb26c3c8a913a354e7036cb716a26cd31263cc334f71722a42dcd50999626186d8c3136648618db0a68585a89f192878579161b63e8af9cecb8ee162324978811523547586a93a2e4618b3a2a20c26e758db2ec2ec7d0db26c4985a80ee4484b34ca989b12a2a45c8d50ce20c64864a5e578578be0a917c7d0af0fc14c34cdb1fc30c9f0bb1868796e1d6458578db1721c4648325532ec2dcd31267b83b92f2fa1764087f2462544989f1aa73861a1616e27cf31ac30c758af16e4dc2bd230e616a2ece71721b6648670b535439c8b12616a2e4649e61921ac6689f0b64f417c4f9d622c79a9619230c5da661b63cd0b0c924624c6d90b19a0c91ccbb3dc10261a1e1623dc3354f091a9e7585c9aa13d1aa454a796328285abe2be2e8db0ab87e1862995e13e22c7b89527216c4e86190e8786d8258be16a214c88fe1b64a93d2662947b82496235420c9f0b59ee878b92dc1fc2e4850e62bc6189f09f42cf334ca7)
(br 179
(k 9 24 0xde90f2e5571620ee5794e2ec4d4c315a32c1b9a61bc1f87b09d46c5b8578da07f0e646c3796e03753cb28771865d86185387734c5a45ba6e10a378618be4f40f653873224af12306196e17cd321c0ee5da1e25e6484388921620c4e9966d82eca713712a5791511a2e46a9520b51526d9360ce42c8b04d90b34220c61899afa4d4659a61bca38c916e2a49f00e65392a20c30c772bc2949f04f9a64593704194ea585ccaf36c53c5789b1524dc618c92dc504858af4cc133604ab95e1acc7b0e2aead97f11514e978578a72162e45a92f1aa37822c3b95e5cca5a367981b65790f2ec46ca099226c334b52665943357309b42c3349f0ce13d36c4f89b2a65b8951e614f2dc26c9f21e16e799a61e607e5d97229e2dcd53dc1ee3b9330ea2d49b98915a30c2bc3349e94b2ec97a3625e1ac2e8f726e1e4439023cc22ca70918ee3d858c514f72ec9c8870f6594588791e62bcb90c32542b43d8a727410a5d9521764f8324bb42c19a8784593e6585389d16a42caf895354e7)
(br 215
(k 9 23 0x574a596b09f2aebf87ba922d27390b0e71d6ad8a49a615e644c297f31e48c378a99ce42c97a7a22ccb0d32ec8d98f19227439d3d13d30c34c872961769790b12a09f34cf709f09f1333cccb2bc26c5d87ba1e4bc6986f16a42c6198e10b32c7b8b51764bc4395209f5247b96526a5ac8d8af21e17c43c7b9a64dc3792319108d95e9e8f739c31c73a163cc6b0af17619a878e72be42c978eebb8db0a49ee1eeae9652b62ae9c9370c7136a586385d8a534c4a82d87124c618338d6186798698c720c1dc7b09339c2c4cb0eb2dc2ec618b73249f0cd292644a58db28256d5f13a1b61066389f0a932c6f07b1a636c36c30c3dccd214771451b45249d0c36945489e89e8eeb28a482b8ee3a869869a8a1d483064aba43c8d933272504a494526c30cd994728a525350429ee5a87b8832545146d9960f75145a97227251d150cd1ee176294db13e3220d66192a3064d46d9962e4b12bd810eb0b120c878459ce31e4e96130610ea58a598325e5b8739391a6614c995725ed58418c71d68d81a6b48b71831bc9a8a90d4d498505d98e334438d32342ec8d90b07c799ab3dc3dc4d923306614c081f0c716e6985b9962d2d58b0a6a46cdb0f73064dca59532463cc859ab1a621c5b95f16227cb90f305a9e67b84499a0f751469b220126d8c308799636c5526a5787b834c8d2142eca50d34bc3a87b9aa2d4164953921653dca92a64d46da920b134c758154933dc56cf31722a434c8b0fa25419cb50891924389b34e0832b63cca09b65b85b9aa4bc48c6d9860f336c6f21625e3dce71dd4f)
(br 206
(k 9 32 0x15e57c669ad2664546b57f21e60c2a65fcafabab98a3ad62e6ab8a5ab65bcc89a51472de6ec649ad32243c9b852a96b086b4afac2be89aa723065fc7b9232a667c605851652ba7587ba1634c30ce70c35a434c2a50f52c614658e72ca55c9993e2fe3ac7b8619b62d68d8d32162bccd04097f1eecab22a287b94b14b615a91694bc4bc6ac4d47728a2549b94b1355fc428c3aba614335472c21eea9b02049515c915d35433224aca28a54a921655fc979532d21372fe61c918bb37a3ad951aa4e4c799125e52d9f292584afa8219a0cb51cc397322aae81d44aaba605410d346cc78ca8a3aa6b78c1abe306ad99114131e9790f147063ae634c5752314e5f4f737642c7395f21e6b4c892f55c4dca0aca1865cc1dd652ba57d3915d0c351c2e6b4a826d8bf836d652ba3b8d59aa3264a9533426054904285d9692fe1dc7594a4bc6d8ad102ae89d0da2a4a48e71862aebe814acaa2ada1372664e4d295b366ae9652d6282be852d5d55c5056d18161452d350eb06d32246a8a282b094905f05f2bc618359761d69b9492bea984689ab2a16943d4b30a1629b9612922d63355332c2743cc4bcbb3dccc91b5fc3344a8810de2949a8d513a6b4548af25e3baee0812dc9a94929cd311a1bcbf9833562a45689f0c724c3d8d519254c4bc6d95e1a68788b0db2ec2ece7087b261bc738571aa2a4568af2fe60ca98c93dc8d90b0cd23614e5b9e60ce3cc36cd31d62bcc30eb0bb0409a6539b62a4858699e61e636d1b0d32bc46d7f24611ac188daa62f673839c428d364c5a52f3b611a4487b1aa46c32ac1afe21ea98699e642cf720c43cb48a92963cc639151265ec30d1b0ce27c5a48b0cd34c3cc8d2a616e758bb09508b11a2c8571b64d45d845a1e21cb119939c5250b32c4bcaf848caf1e624c2822a96f1866990f0d359429da70b71bcdb21627c34c54cc91e67b8619ce2a4224d38a914a2bc4a8568aa668d51dd4f)
(br 182
(k 9 23 0x3343c9571570f71dc3110f062a286489339c34cb7a8e106c08a29960cc9aa024354f728a248b952454ca08cd2cad683b8879ce504a3852ad2334ad8188fe1bc1d626cf722a57824b1e2c48b09c9ee5cd851872924bc6554130a56c879372725958332219a0e22d4614188f209f0c475302342a28cd2922b55d2ca1aac7a7a17634c9193730e5041e59518e624c08b5292614b281493a6d8d082d479b4a32c6d85d15a274739854f44591b2c659414e5f44296511222c490ba3244e8db0ea714b18deb02a489b9494cc27d470cd1b62e4c893d1d65a4be8c313a39cb2a8a28a25e9ba2a4083dd493026b49b81ea7a504f716e2ec738a70fe2b4798358a722a22c7b9a61ee3b88a99216e6189215a16e638c321c3dd8305aa924dca295d06a21e5ccc895330256c655372148a99a19a2045fd994cc5045746693d55cc2a7215e658448ad19a1a42e8752c41992154928a4e4db05aa7a334428a513d4dc5753928e36c43d4513928a2e8f22c85b85b88731c4bcd513a22c499330fe1024d86389b2bc4bc9f14943c36d450a716a738c7a2a13e798ad0f7324658514c7334a9)
(k 9 30 0x2bc27ca915728e1576545319a4dc5755316965c8a9a921e4cca59911025fc5497d6cc4f56f1b352455c2d64fa7a4e4be9331935245858f13d5bc0be7b8759923cc69a8e292574ab90f36c0ce75a96c38a98379535bc8a93728e52d5b0f305736c3d90b1ce27c36d0f09d5fc5fc4298509e5f499873296594c790f3dc31c7b9720e229429485324584a9a2a03134c4e869a6a2e4b113d2d25244099a0d69c85d8db2a47f17d0f25ac698f725e63c1254b18154c2faae9ce0d31255726a0b78db164ae9971495fc1eb024bc310568926547397b26a0c448d3d6841245ad8517f5f5990ad8c0aaecab223026643ad9125e4543caca0855248a95230a5ad3915d3564e47397d25e5944e98f2fe68c9a991152b48214a9505450d52ca454a29352fa13ec296137e39c13ea495323648c858e75fc67d8326e1cea58c38c71926d8a4b1e216ad9b30b0a963344dc7721627c5243d91b106738b10b71852fa594a298e63cf70b7a921d63dcb726e698b78863f84556118e65c654db15b64436ccfae62cac283b962282c182d99a2923ad3702f39caf165322454ab95b0d3514c293518660c7387396232ea586da6e0f75248594e878c2873aba50469452d732f65acae9b72a6282bf937272b2852b5255d2f58c2bc5bc294918c931e644af4f456d99102294b48bb37648c9c94b4f42bd97332624429ad2de68c8a95b2fad0861cb7aba56c4e94b4dc6857f14128a998ca97d1744f46197f4d414a5949aabad48c79452963dcd68c93425f45f45d0774d4515890c92a5490e70f7594ae9a926e077524d32725a50f0c895e4bc6993729643c40933342bd86596b27a324c198f0e758c0af174f74e4b99371734bc39c97a964d4be8c794b595850d0ade46c5bc9a84f9ee5245495e2aeb29152665f4c2832c9f2ca63cc296215313e7b8cb186bf8a493943c39d5b58577))))))
(br 179
(br 35
(k 8 22 0x5f8bb58cc9887a4654c7987990e2dc595330a91b60b2698469766b426c8112f574294710f30db4cca98438ad17e6982fca52a638869a6eb284d86d8f621c4087125416e698d52742944688b102236266ab9ee1ee7999a1b664854cbf14e26c7998526e27464a1642879834cbf2142588128e3245b93e0d093334c9f1332fc34cbba1e2dc8d85f9b657ccb10b10b32c1fcdb30c438c92be10e43c831233542e8b51572c4998568d61924d8cd2ec2ecab9962547992f1330a919211a918cd1aa2ba5a8919621ac18cad2ec4d49993d2962b51b25e2a64a89991b3ccbf099a1e2ec9f0cb0bea66a293727a54c3dcf342c3dc53cf312a2d4978cd20408b1ad3511a1766488125e2fc254a730ce7)
(k 9 31 0xe258c438cd2362fc3d8c9152878b724642c324f312336c978b6a6621e32abe836c6694e3dc1a6539391723dca51061c44f95316e1b69baca1062cac595f2c6ae86da8221e618d78d8aca6249b8b2aa6504c289542c851655cc9e81761cc7736c2249e95225e649531232342a4830772d45c8549aa254891926245c87528e4e49e95307a1a49785692a2c4c39410aa2d4668d52e6798c08cd1722d46d8bb15a14e2eca534c2ec9f0bb2464584196e1e636cc32bc3cc2bc399232c61fc48ccd2fcc28d50832e440817e1749ab3e62448cd52a40fc9f16211a148648aa2041eccd0bf11a56864a5e5d85f90b2d43246a9852ca27a5785f16a2044f53546c3cc5887994e2046a92a0a72ecc339c29443c229232e65047396f0bb2a58f1861762bcc916e15a3249f087916a588118f1532bc951733349b8698a710a3345d88b12a4380f8a7a1eaf88793342c39c548af46c21c114438cd0c21cc418c92964488112a42c48d0f36ccb14b14b2ca7b87f08543c6092f21657cb4853c852666d93728e5042c642ae609d55cc31694d452c878b798213a6d8bb32c17ea58a595f2ca4bcbb21632c6195b1616844d53309d14e2145f88d1721bc4d4b519a2c654a72272b69370b6a46a084cd4b28253c9f08154c0ee9a96d17229c4d4cb13e649ce3e822cb293a2a62ca6990e1ee4089f12a2a4354b710f33469c3b92328e4bc5b98613e9b8b68a08574d31472c467541272c095e0d359441a8a6d82ed2f09b46c5496b16e36cc916b1a646ca98f729627c9790f2cab986d8e72d2584ad9732a64f4b7a160d30ce2044a89d18651c648cd2145b85f0de22cb785f93e798c096158c6b))
(br 62
(br 206
(k 9 24 0x9a98560457cb48cb19aaea8e28ead832d474dc4dce73224bcb282ec5949a986304eb1aa324638bf1961763ac2549a95230a658d519a3042d2c0abe59497abaa588a96514a2fc658c713a4d53907594b19631d6f28e2fc4d5572b65ac5ad6111a354a9a9205b89f2fe75b16354978b121639c7b8c717e25465a820c32de31a6058352cbf8772f64bc9c9472d616164cb59834d446cd5b361d630cc295b13a584d194b23642d5f1654dc52c4d4f73cca08574c35a44e46cce72d6a98b796148c55ca58b49ce18e9b8c199664430d5f07ba6a878aea4642c52cf34554f09f14e2ae7b94917f1969a8638fe17c454cd25e2465f87b8bf594304669e60a73ac4f9862a648d0f13708b4cc79a164d48b2825849c9692926842ecbf0953dc3788113e214638ca93a26a5489ab1e3342fcc896929e1fcb099530621c798cd11a24c5488513e1bd6515d324e70c908b2fc2665f97642c8d90f25e274775dc1268d8548bf1621fcb99ee19c858cb08139c2fcf30cb3ac64c950b1354524798cb12627c40813cb70fe4bcdb2724e854d650529ee498499491a421515085354658e70659b69189b9411ccc70bb16e42c9c94918e1fc878e717e204549161166445248a85f0ee6d8bf30c10a7b88b32414e4dc649c1162ca99936a69444854d15594a48853356d)
(k 8 27 0x2a44a8be26c5d92f3ac57d1b0b71763f85394912657c5d8ee2965f84e8539763241d65398614e5f82dd1b2545245f13617e17c9336c5244e96f0ce3ac4a91b136296619731762053303c9d604293a3354b14e58cc30cd2ec3ad2f16219a2ec7717e4f8a485b89f24646ca599a2ec5f916079864906a78799471925f85f97617e4f8b18f34bd4b2da1364bc4995310222c7585b93eb98b98ee48cf705b8ab97e2c4db1762ca9984e9864e4918a4aa61764589f14e8781767ba9224cc396919a4cc799530f34dca08c342c5a8cd26e799872e654cb69692c61fc9991b0da57c5246084a9492d4c30872e44d49d13342c1dc4e88314e5d85c8c12a44d44194f0ba63cb695343c62429cf70825b4c88a90d60ee6690213543c22cbf07e3ac4e8a91024d81c84b1722c44e87994e42c9f1a14bc4bc144c1324e7))
(k 9 23 0x3b85f85494e4e45a89d26e282b69b6584c288111615d2dc4591b2665149309354c16e6693e09f24cf70c8a8a57cc29371528794754d3957cce99f1393262757314e0bb5747b17e1d68d9771ee246b5832a2fd6d5047b96b2fa4d4cfac61b697897a2a2a69986489b43c34c8d8eb25e2deb18c312f322574db5140be3dceb376674b58cd1762fc574d314e22a46c7b99536d472bc24c698831ee2fc2fc9f12a22c8d90f52c1dc5cc5485f99a2746a95319230c4590a27cf30bb0b795d13a10a258af12a30266a1e6987b13e176548418a29a66046492f2826d88789f05c9a63243d92f30654caf66c36c930f70a92fc2fcd31167982bc539a621e2bccd1632fc6a9530a9a1e6ecc193d51497879a9624c4f8c6053aba6d8930db43cc310f12f3dcb7a160b734c4dcf30f332443cc30d316c3dd0b1aa27c42c9315e2ed3307b1e62c2674b709f5fc6a83f89f4f42a4db07f46c5fcf713d2be27a6d95e18697852cb7514eb52411a5f8bb1364dc858eb0f721e53843c97a9650458923126604bf83fa8a4cc5c89f0b53549d23623657c3d92f2bce7)))))))
(br 158
(br 107
(br 141
(k 9 25 0x1cc5284d4af304568c182f2dc31c87065af25cc408e754c31c5488b2fc5c820ca526a6482bc8d1ce4b4478b914a284648bf0c207f2bc5091652cf309505798e2e4a51022dc2547734c1a427eb69831531cc548952dc8f05f2cc2dc4732c23c8304d8d220daf0c31ec32cd306961c30c30c871fc09e26a6d89a8752556904f124254791792a4a10b70a12cc79879a4e34c6f1732929783d8b916e54c3989399626c2785b8c93cc254d32bc08a2cc7b0b70ea368524c30e4194a90db1062783295325e1bc52877152438229ad3cc16e3b9a6968938b49811425492d08712a3cc61861196294d51922d5410ad19613f4d4c315e7393a32657460cad8d328615e1b54f186b4820caf1a4a582048323c59ca795b1fc2cca09420ba352b2a5e0c330651c5797f25e166c794220cd79b62d234c5997e11ec38c194119654c52cd30d55b457a920c2294448330d21b46388f06b10e4586996e14ad98a48ea10e6d86998530c2da549aa9684bc458b536652c3f8bf63c9a9ce5d815ea18de2a6648a51532fc5c81749522ca90566345c86315a1e42bc8d1360f24e852a961cc409660af22c4095308e52cbb0730a92cc978a995e51c5d96e1730f24e8951ec1e457b520be6185485295e0bb2a44ea9223cb5057ae654cd49ce6785956b28a23c5cd8f25e584a194f0ad16b4b45088f52c36dad14f2e6ae8a59521652d43a96d0ca4085092a1422fc604bb14f574a51812ba2b6b69451dc0ca5486d12a634c2869abab48458a999e36c3f85a90630cd688112a5b4ae9831a650d870b2a5a16a50a8229e0ba5d88f18231c699961425145f8d7a5a648408c90c950ca98f339d0b)
(br 121
(k 8 26 0x14f09312d524659391662945c96b2e624c4f88f14909e96a9e458a152c574af0e627e3421b4a48648813045791656d772b229e13e5392d28e6f4d588f6040f26ac60d3f0671aca393a1423f94914e2d635eb995e1af42c5387f16e59432caf25e13a6d8773042e644b220da32c648c12c2564a4a5a9389c84eae65756d16b17325a1369793f09d09e2d88913939caf04f3043086585387b0da2b4ae95e13c739af3062d43f8db49c5ad5316b2b6398508e752d6f0ca95d304de96f1924b54109d4dc13a30249a960b7274578c132c1ccae8ee32627424d810e627c8b08b04f91612d4b0de51c4b58f15e1aca725e18124c6585b28e50457a8609e142ae8773025144594326c14e5b88d1862fc32c9d0c22e42547725a9c84985fa9e4bc3b8cb42cd3)
(br 133
(k 8 22 0x7b1934dc5faba5a4d3181524339a719e23c31d2f2b650ca78a91ab0a5186a49530a7b0249850b0e16b53cd31a56346dc49ae60c15249505d14a6a86dd6b1521b52d52c1922be9689f52c64cd319e2fca78639264bd452fe142116564a49b31aa116c78a128a32452a5a25a6d8349760fc192b98b612a284968c930c5042cdc51421522d9af17660d8749c1b4a48a91021665096d2ee6044a89398624ca79532ba514770bb063da72fe598d511e1cd2725a514a994319224ce714f0a293a398c32ba2e6608b386e16cc195b0de13ca989f26e2eca18c993731ccb)
(k 9 23 0x2d207357cac8af4fc9a94530228ea099632a2a49317e61c30ce70cab02504b28aeae652466c52a5a2d44b54513f50c1cca715f286274968254b2b0a574cb1655145a8c994e9c93534c39c32c739874fccf03b88b14239ca0aa64e44095d0af4dc5f9690d326ec393515231cad9272ec4d43a83d1265149c935594358bf28e13e2de27c9360424c9a977052a48a48254a128e504b7b025943594e3020ca1d42e89a29450a5a1425d9a62a4cfb564b43d8a398e25a5386195313c1742ccc7304b78a297608920c1ecc309f24c59a9e18211e6384f15a2747308b04613c3295f4fc5254104798e29e458478c33043059f0d60ac1946093ec08bb89f030a9e4e49a873282604b714f4fc29c4f98e08126a4389310654c3d88d304254a295a10e5d9a61524fc3d89d33ccb02a4508a525a2dc8327e2cc4f85499e29e4fcc332c32c7317e1fc498b609518609f2a4c70a7304418ad0c12eca09964b43f8d216522cb088126a50c5a9ce0c118f0f653c508c712a27cb316550c9f8b2b3651c0f6458b319e50c9a8c930ccb0fe2d45d9af17e60d2752c0a731d3f25a1069398719e126648bf16e07f56ca09661161fc638bf30c0e61dcaeab61869f8cf2d45bc50c3fa4e5ac284b30ee25a4986726e5d8a48771965cc56c8912631cc10b29262ca2d4c109361c938658bb2cc24c60b6629e9f8b08b9939302b2a5a11653cc78bf19e5acd59b327e0fe96b3610206eb293f50c2ca604751922ec608a4a8a4b4255850c112a328a28a712a1cccb0d7a9e5a93517e61850ca496a1824a9615054b16f07315249839966286a284f17612a939392bcdb))))
(br 121
(br 89
(k 9 26 0x1922e45a8531625145b8f70714bc4a8f216c2747f09246c2c88b09d2e4568b72823dc19cdb09513a36c5b9430e73dc3f94124646c968ad0a72bc1e48b3042bc6594213e12a4e86a94e1723585d0b615e7b8db2d429c529920493043686d99630c479629386154512a1fca48592ba46c5c8c91ee1272364e8ad1aa524ae8591922e42b4f712657865afe56c14e9684a8c31d67387f23622c5b89b0a71dc2d81c8b924c579820f714e578b914b39c858db13624cad96a25a304738c94bc2b07b8930acbf0e71aa292164bf09230c648770e72e4568a516e1825882e4eb16a3546496f19636cde8830eb1bc3f8a511a23ca706d0d51dc618cb1022e49d0410b55252d184304658439ee2d65387b8c22ba4982e91a2c42c4b925a1823dc4a90227e5b89a8af2fc3dc6d0931626d8498b75042749f94915e2dc538772824b43f8bf162618588f71643542bcad92f16e1fc5097728a1bc4993a2c45c8bf1ee304791350da234c925c12a498af1820f232c578c13022c59519212a368b49651912bc36a8a2ba2c94916a0822bc6d9492721b42949312e2c4a10a526e15436865282284a49451dc594cd84318660d353340fe2fd1b04da8a7b88f13e32c11a6489f2ae5942c848c8d2843a9ad1aa4d4a995e1b64e8469850da5c89a89d13e29c5c98214527c684e716a63c6d88f20430aad8a795b2fe5dcc59271ee29c5a8cd306c7959216204a18e74bc1b464a820ad52c7b8a114a22c578b95240fea58eb2729b82045088f1626d9453aa22c4f8cb17e3544e8c14b4bb)
(br 161
(k 8 21 0x588224d516aab811a8a1a42c84e4af17e2e64aa7e3dc1b4bb08b24c2d4cd0c917230c5a93f2041a69f95b0b2ad2ab8f71764bca13365949f8cd36a644b59853a2324bc97b5a4d895b29e9a865893041a9e1b4c137a6ac6f48f27e36c304614d30b21b4bf0bb1572fcf752c3dc5cd3f19a6ac608bb0da53c67d4b2b615e5654526a27e40a4619a176ab8dfa962d24b8b488220cb992306d4fc5793939c12a5792f16a164618b993e1966d87b93f3565086d0450dab28658af55c2b2659ce93853c4794b254b085096a6f4e29693825b4b292f19227d41)
(br 71
(k 9 24 0x28ead8918b6a7eb989f1ce42c255530fe2465d8b993f28a938658db0da2045aa962ce4fc8b1ee15e5251b16914e978b391b5fc64ae656c278c316e2f2b692339e24ca589f0c32462dc6a8a11722c53f3b62f2c186a8c324624ca70195732d242cd994b0d2bc89f14e56ccb12339d4f0d58c0af6b399136e4e4a989f16a2b67396527e52476c8dae652cbf0ad857b564a94913e3243dcdb37a12a8d86daca1b5410814b42eccd2821ee5f8b91aa30cc18bb53c4f85051b25c5bc9b14229c59d0b16739c505530bb0578cd46c528b71366dc5a9492fc5bc9a96536c5388333615e7399356c5cc335231ce1cc4b8b7a5e27ca98bb3ac39c5ba4e0bba5ac49b12725a44b9532c259c29c930cd39c275bd12d326ad8668972de1951b356a58224a50af28a5888d1452749a83ac7756c53c9f1020b393aa395b21654ca78bf19a4a996c58658c92922046a93512a1e45c86aa7e1fc5f95d16a3353706d8cd2924d4528d516aad88b13e0bb48c498a516e2ba48ca59952de284cd16a204538294770a22dc3a96f324172918931922d5ad15927c116b29b62e69aa9e27e3028d8cd1ee36c3387312e354d592a1652ec73a6e13f2c23dc449391692ecaf2925044d87b96a2b67383aa5a12aa589f2fdaf)
(k 9 24 0xeb0f66ac9393f1ce46d731761cea58669b6292d197f2821aa09f1812fd4925e1bc3c88b1a4625691645f88b23626c3b92f2a656c4b94139c3dd2311b5cc2d2239a607748c17e3dae622c4f9452bc4eace17e1672fcaf09a9a64bc8d8eb282514568952d23b8a486a30455c9b2b62ce7389d20c36c4b8a294e5fc930d313a4e415c930bf4fd3725a14b2fc4590b24e36ccb15b1022c4618c914a9683252d3ac9a89562c5bd452ba2725156709f17ea58a499a49c2fc7397316e1bc5a8db2ce2746496f1062051b12d34c56c2fc9f24c4dd3f1160572745d8151ab3ac2088329234cad8bf25a36c5253f32c6b07b99a4dc4e88713e2bc204b51ce1025b8750f213e07f14d3715e1625383f8d616e2c57309b59c4d45511614f295b308b14e5a9a614a524b909f0fe4183a89b3243669a98615e30c698750fe2d44489d06922cd50b510653c8d85724e56c668d52542ba4d42bc9aa9e5049b8eb29634c3a97f2ded985787307a34c34c3994e1ac6690b1261bc950d527c334c293536cb280b65792a5944e9352962ed5b32ca1))))
(br 117
(br 89
(k 8 32 0xad82bcc116a5149a97719a20473ab62824e95f38629ec18326a7ab6968c48a7ad6d18f730e28a304c3847ab6a59764fc2945d8e742d9b0a53362bc96b2e30c2ec5a45092f25a49c6495d19a2dd5b0c932c3387911627c2ed0b1ee1b69f9871955e57f1a619b4b4d29812ba5bc60d8715d504a58d354c29410b21ca9aba39c2d52d1622846687913acd842cbb5fc339b32d24fc4a8d34dc0bb55d5f0d352cc28515692c2c092f1ce5fc6152d2ca1fc254d58bb0fe4b4195531ce9ba7212a53c57c254cb2fe4b4ae9534e41d45497625e858a7992c684a85b9a73a66dc40937294c499b2ca0410a157c6489f0da1265792d19a36c7ba720a129445b365956b07f654418afa1661c608ca8969aa1ee528609062c2b284a90b61c1387f5fc16e5bc6694a61ca09651826554b16a4d4adae634a5143a8b719625cc286515b4d51b)
(k 9 25 0x2a61234fc549391ce25c5145f1531867249f12346c12a3a9a6658b51723586493614e5d87f2aec581264f84fccb1a6538590f61bc8d8d612a338b919226c2f87f0466bcbfae64bc1a6ae853a7e61c28e54caf0164934e58b13a5a49689fa96246bf90b2b64bc62c9795f2b64d45a8b92d229ca58cd2ec26a3b99235a6e04992a30c918bb0fe538c925e39d4f0e72b652c4f96b2ae1fc979af13613ea790625e15e9b80af5747512a19c30d4919a1b58127e57caba8e0ce1769b89229e29c9bafe19a2964b9275cc53c36cbb0d33543692f12a4185789512d51c9f040a8e4dc7902a8618b725c0f54b0c349c66a8e2ec0a72bc951490af25453112bc99613e2eca91a10a734c0a8f712636c5d89f25e0b9a6eb594b57c3685395d152418b9afe30c0ee9baa60b71862a49194e2ec418b132d390cb26e649420b76346593516a584978731234dc4982bd2313f24c4596929e4b46d8c318119ca58f74e44fc6094f1654dd7f0d7afe14266cc356c26aad8c5afe2724b4c096552cbc98d0be22c830c1153106a785294e1cc9a93e14f2ed0b23609196227e4994b25a334b28f716a9cae61361766688b1b630c22ccb17f17c4d4b705bab6e08ad8cb1d4334585354dca08a13248f))
(br 123
(k 9 23 0xad2558548c5b96729452cdb25e46c609951761b646d450498bb6544385d14a594b526a50415f4e56719b2965d99f27e4bca70bb19e5149f97b16736c6a8c75fc61c1ce679851673045c8d31422be5d9452b46393f42c34c55ca28a12ee2aecd8b72964e449d732cc9a8af1264f815e528bb13548c29873a8a0a942cdb28259992050a7242d4b1ce24cbd92f2362bc9193f1062ec9b28e29250411b54d2d15e254cd8e713e2dd672d20c954cbf9652b229d730b9953282bf96b57c25a25ccd9652925989f4fc5cc5daae26c12a8da8e21655cd314533651ca489352c5cc699570d32aea997f1522ed392fc236968692be2842cd0b1ce5ec16c5a88da8a5649a95f1a63365a45494252c738692ec25c634bb24c4b4cd8b397946d530931951b62dcb31a6594509535cc1662a50b12f46c7383d0a654ca08c110b514c9036c9525e57cd32da5645495d4e464d4753c5cc6d85797642c0d26558119254d1b29657c36d3f0a99591b642c6989f296c2a8a1a636d571451b451c648a92fe40855c4fb022d2a5a6a0978c136c9a9764e4679c517e27c6995914a515650b9b0a28aa99610ea2d45b59528e504d685082e96a5493513914a6149aaca4984985a9025643a8c905da1627ce28932b2a28d52ca2369a93939d43)
(br 115
(k 9 22 0x16622a1632a6585a986c69352b45095b04d4cb1162e426a4597e2ce6785f8fe568304ad24e61afe31c2365689308b30c8589cb6e166cd949102255450ca92a46d4b0c316a29c458439522e4668af2b4236618b2694451420b42e816f2b5455fc8d26a9181662fea18ca2b25a95a30c9a8c715e52d650919966a81968d90b63cd98a1a6a26a9186593925cd28af17f29229c858b12d4a5830ca195a254a48cb106694e2b1a31c6a8ea28660c918a194556caf848d4553c2058b26e14f50d0b143594978358b312359c5a82c8b342c5ed35145236a18658c32857f1594e44d46194326e2cc204cf0a924d4b12f0712fca49a518653d8d0a91965fc52ca791654c979572be52432c5f89746c60d0b31626aa19aa5d81b93f0de18730a4dc9f859a4e5cc4dc7f286ac99b0ea5150b1574d41965da964e45793e14546c858c097928aa188db522ba286b0a464bc584ac8a732a5a4ab8aba8657cae9a12922de57d8508d54cc190b5fc30d392da5040d6235231862cea98236d3a8aa588d8be246d48a28de27c2cd0b25e11b59cea927302a181968d92321645b6e1969c82c95d2c21e49c89d3522484e91b15a3a8478ad0ea6688a634c9)
(br 161
(k 9 28 0x30258a4656ca295f66c618cb2825785d942176a5854860996418750a1204d689c96a28e9a9b64fc302644bc8892166545d9b66b457c50a6a196678d555c30c32c32d4542c5798d1724e4c91456ac2fc37a514bb2361342d97f2822d49f8c11966d92f594061a6aab8a0b2a20c6093f2966b4c284196a6d8a299e20432c508c319a234609ad0ea3029a8d519e5d9ab09c95f296504bf8c136c4188126a33d651a405d952a29390aa12ebf82c94a6345a86092a15e2ca5d95716a5f9b62041762d4db33c63d471b14d4725ab2b432461d391962542ca6d9161cc478bf0c2a8e57885976272ea8a393933455d351392ca698648c31a64d44a88f28e508408951524e44e5ad1862343a8cf634930508509862d45386f24e37a9f85da9e2fc51ccb1824bcdb19e28a5789c92733e46c9793f35652ca08d628e698b931c0ba2da5a4c0b0a564db28e52c24d570ea0a92546394b30a605950db3242daca9612ee564c08c719234ca39962feb28d51814d4938b95cc324a28a12962ec9f)
(br 109
(k 9 26 0x18d17e26c5393715b13f2cc1ad2726e659674d56d6546188b0b32fc4d8a714a5ac2c9592ca5146357955c594a289326e2a44592314e47834a9630a31a598a926a5854914934c2052d09d16a152ca95e196514529420452b45a8c106589b0cb1ad8b15e5881a4cb12e31cb591b2ae6bc9a8b524e20c670b512d2c4750b10b520ca112334c28446c574cb2b63164195725a5cc6994b654a4a821a61628d8c4a9637e9a95b2b21a6a2ace2e652c9196930a514408591352b44d4bf0ad15e4d4a70a719c1964794530459c5096a61a8e16a36a3484ab0a1623d85aab20b2312c282c952a58a78b50b129456ad614a2c4938c72fe2bd4505692a618588ea1864dc69aca4bd39012e4a8a96558d116292698aca5a284a2a1628a3062ce6183f83fa461063796b21631654853c6923d2d12d4bc30c97afe539790c2986595ab30e1024d4c10e60ee1acc594b34c67829ccdab6504b292f2ae6349c96b2bc5fc9a9654dc514ab94135e2a51b13526e18c588b514a5ac4b8af2b64982bcd312d1ac4b52315b55c2a4351821a6238a292326a55c3b8af23c11e3a9265f89a8ababe15723624afe0da575412464b45283895e2a4164d48af28425c5488711e48d8d26e4e42d850a962725fc932ccbb08308f2cc44825ccb60c438598448ba40814b6a2e6ca8418b3614654c335a1429a8a28b9a16a5822ca514b4d45991b35a4e49316d14e9183899337a1dc458931121842c92d504c9)
(k 7 24 0xbb2f259c1fc5d8ee6788b18221c5f83f89a254b330629c32cc904196693afe52c4b85d8830ad46c12e598a78c191e57cbd976254b992732c19a6593f27c20c678b60b35945a8d5306268418d22e64fcbf66c2ec4b92612d2fc46d7315753c4a82a4971061ccd288f1922eccb0ea25a164af94b35463c354cb1a449b1a13e32432cad30c5fc4b94212a3045284a9962ce53c8d9531494bca58cf17e31a2fca5a5a5d8359264dcd30c91452ecc7))))))))
(br 182
(br 109
(br 138
(k 6 17 0x19e4e44b8d32d2047a8e5795b2c46249337e6b435d651d61ec17e5d96119b12e26ccf2fe51cb48950af2c54315f0b151c4095b2f265c5d99a28e4e44a99b2ba1ed0f1654bc6490b)
(k 9 27 0x152675434e4798795943b92d2d21495946106124c2b421ca92168795d0ad254594585391e62fab18b18ee13a4a92d2ba5a46b8f6042664cd1652040a90bb0e456ccb286b28d318e144ae895214408b31265a4a10ba0a95745746921e4bc35ab48ba18f5a4b09596143c84aafa02a5049989d0f2ce8bc92f594a183cd3f2c651d9910b25e2852d654168409671732c64a8679332162ec5f88919a878b0995272334478b31ae5a4ae8f61962bc4e56714e604599432cac28a79490ba6552d1a56a45949c8eb18e694918f328e35c59842b0a2f88a0a488793a9994f0b7b329f836a5a2869c8438e25644e45f8851ae3c8b99997041dcc0912b281e42c87d112cc8a125e6045b902079b325699a14f5cd5d13f5a4750810af2ecc909517e142254d319e3345d92d2c42b458c67867a6615224c148bf184b997f0292b4bd89c8878f2605611591ab53c3a9674b42b41486907a5641884e8e21643c8851dc17f4fcad2723029999a00cb3256902b2850d392542749790b1764b569061324650cc9470be59d2d1a515eae8a7b0a24c6584514748c5bc698eb15c4b55907b43c51d3316b5243ac4e95932a254ad9692ba61c3c8d342c4b46550b0f3614b98af1ae9f89f8b3b0aa1861cb0943306a49a529e57c4fd5b1ae15e3c98119f4b435d39050a92878a495b59c50d2f0d72de5cc568cd33a4bc5d83ba9233cc29430c28ee9c8a1afeacaca2ca15eae83359536a2846989d2fab9949089605412942145249b0c728415a5097609b31c9d0bb29e3349f92e0c71eca190e2dc2c69787b33c4bc63cd58f64fdad0d319e29caf0b9a9e32a9695d15d524b3879a8e0d291b121431a46247b24c246b9857a7e19c7990b176274a4a8236a1d648d392fe274ae94921650c42d856044b44a89314253cb102bd335245f9612c65cc525851d65ecaf8bda8656c4cd8125e1d69686ba9e272a08598439ae50d3f594b5))
(br 151
(k 6 28 0xbf1a6878cd12a3548a95d15e594b597b18e33c5b94f1ae63c738b32be0529923552d2ba2a64b54f2d663cb29591a6758cfa160c22bd490eb61c31c759830d343d6f04da9e3cd391631e6a0943)
(k 9 27 0x1e6196998918a994312e858649e61e612a9fa662b635d65564bd89c8f343c2cc79b0e0f321e35c6389c9665e5591420b127ec18cf21e214a492a5ecd30d71662844799b2f61ec438e72463245d95e1662a4428af16a23c6385897651c4cd7917214a649d61aab18b287b2a6579852b65fc3e88f0af50c3b8930ad9ae5b8999922d65c85ca161ae42cb510f18e23c60c63aca968b10d71927389994730a4fcbc9d61333ac32ca50c9655230cb10253c3a95b27e4b4588970953aca997f2461ae8588599259ab23c83c88789c89534c919366144b8bb16230aa18a993329259434d0f162568a4895162504a1a161a62ca878ad1621362c5330a158c274e7133224f359c4fc59cd329e2bcd99832c65cc4d84d8bb35c3585dab631c26d430cb39c478738bf926598164d31ab22a3b8b318e2666b98728617943d3f0ad25c2ecc9336858a18770e659c4b459c478b943c73ab20d367d630d32c6a48b184aa66c186989f1b467c26d872ba60c9713934a5746ba7e1765985b8a709661c3d89b176176be85396543c4a952798b1863a7e2bd232fc6945253f1a62b43c9692720b5142879331a5302564448678bb112cc8920c4bf89f8ce11e2925a981112308790a10d29c8b10f31d654c2288113e43c5f88916233c63952b28a4aba1e608734c408b31d624d651ce1e45888791231c648ea0ca1024295d7145f43cd492540428da798e71d69f873a660eb39c638bb2ce19c69abaca8a38a11ce5acc393f26629e9c9232868a842cf310a34c524bb11e11e878b316559c1e64d8eb12e56c47895166508c716733ca513f13f294b288f0f21e642d0f2722a68a94f13957c4fd5b13f524cb0d32d656c2542846499314a3b893286998a918e23c599232bccd)))
(br 194
(br 117
(k 8 23 0x21c6487988a992408608da1426a8b71a62bc66cc72a60b7b16564b08c752d6315d5fcd31761fc6395d3926ec3687d192354428b533e2853915d1764e4771392961e6698c122a4a8578a589534c608bb1125fcaf962182093304b31420f3254509a61b4648a593931c63cbb0ee57c578799620c752c9c8b167d7906d0bb31c8a89d33635452cc92fe0c727261cc9a961a6c58af2be67c4a97f58c52c9a9621ddad04555316e304c91662d4b28d5162332284d78c71662ca8a84d9ce1ec2c48f1531ccbb12a0f625a599e616669a5e2f2a38538c71631dcd185f12f2dc3991516a26c42cb3162254d992327e5cc3cc184a734c23cc103b9763cd47163324db)
(br 109
(k 8 23 0xf616b2c2a5a9250c9a99d31e32c2b856d6315e32c52d731a65244e54316321e798a11493056509f996858c3834a7e42d7f0c388a56cc38d70caac8b5182b28811922544e4609962f69a89c95e51c96ad21692965756316324c43ccb2fe12a4b8612c41e69c9472ba5ec969950f3624858ee0f3166574409732b2a585bd0b5244a8ce9492b29a89aa8e57c918af15956ca1b0205092d31625c87a9621e4b4608972fe40877594af9494bc5d8f358cac9b32f6356c189b27e5fc658798bb1ad296ad87986160c24cd72fe878bf8a15cc33c568b197632c5b1ad16924caf17329697852d8325c52c509a60cb24d0b0d31763ccb31690d352cb1a722de4fd2353c5942bd4317652c3e88125e214b0895302304a390b0b495e588a3b3a3023b8c931e32d15)
(k 9 25 0x17e2bca49a619f54c3bb02316a78c714229c3e88f12660c594a394322a284a492d19315d34d3f25e5bc274968ad16e33c4f8b310ea78db99627cb093908d5644995317e196d08572ce3525258115951cd31a131633cde93f43d4b35c60cc0af648c06952c074c10f24fcaf8952466587f15e7382054b2de59ca38952ba664c387f27e25c5a8c70da57c579530cf50c97ab653c369a6684b39831492babb9612fe56caf8b5b2650c52d872a65ec2cea585998331cb9b361a6c58698bb196ac8a58853242a664a7e1764b8a4867aa61965f8659824bc2c4bb0b9ab2c998315d15929435cb513a2b44f8b125e284b39a687a160a118150cae8d52c21ac5d92334c5992f2ca1dc4292d12d524678b13365ec2b46b92f17676cb389516552c4b54930645464aa639cadac60f610e6581b49f0b7324214b397e2743256f0d530432c439022962e4a39431425fccf8bf2ce26c3ba6a5d825c9f0c12ccb512d13e20427cc11965bc6b8e61964a8608d70b727460c525591964b84d89353c58a7e0955f45b8c5aca4b44f86097e57412a5f96a1766aa1e0bf62c658c113a196348659ae2c429c9308725e294a11aa17e2243f89d126284608a48a62c45a953149604950931023685f8ae97254da105693e9a86b8b4902968292539391265f89d1622542b49f0cb11ca793f1424b47734cf3)))
(br 206
(br 167
(k 8 24 0x3ac43d0b15b1e45998310f594b99b618cd19b732627c35cc939e1927387f12e33c1ae878e742c7584eb36a589a8c1326604594b48cb52c2ed5d15d25443ca510a354f316f29619643ca122a2de177694255950cb5948aa9643cd70a13ac43cdb2f657c5cd4710b2ccd30ae90f56caf0d32d63cc658ac9d66ec34d9325e39c3548a8a9282274ccb02524c1aa60b79e635ccc89756456cdb1425fc4d56b15e57c3cd6136a3544bcb99d6126bd875aa617ec4879ad29683ccd28599a6ae879a6a3547396117e60cbe94148c2ba196ac89d1b65f44b54b69539)
(br 187
(k 9 29 0x4cda9336504b9aba658cf52c7595b2f25849192a43cde8af0a554c4cd4334a5fccc93916121e34c4096f13a52d5909d39ca481dca50455642bc6d21621e1e6584a516124cb799b2f656ca0854a96998a59875acbf95f15d16b3cc5853308552c499832865fd49042a96408654d316635c858e709b3ac3b85893a336408c72fe57c1ae9995e3a832cd7a724bccf9bb1d666cc19612de5a4bd95b12f5aca0943102266a58cab2852c40999282d489f2be31ebf8af3365ec594a48eb2a650cc599315e66cbf8652ceb59b314b68450ca59412d25fd7d1652de5ecc19691bc1a6b2a1e1e6919a51926086a479aba15ea08d48a59e6274608af28248c9515d66c25e7989d3125848514b39c52d4337a5e4b7852d5d695d50a9b3e584cd98319a4bc34d0f2be695b506b94a66c7594b2a63cc6990f0f348cc19aa03d292528c925e57cad95914e5bcbd94b272204738eb3121d4699b535a0eecca5a0d733650cac8cf0cf43d4b4d41966b93333643cb795f2d24e435d430951dcbf824d0f54d15)
(k 9 30 0x478a3ae63125a48a8952d61dcad93914b524aeade13657c3bb3e182bf8335654bc524db2962a436c69b0e42c59862d391dc638cf0c7176758c38d335c2c5a91a92041d6429791af6a46b967574bf85ccd32b629c4994b43c34c798d72fea483697f13625ccc8eb03aa92878f31622a4c15942a8a99ad1736949510f0cd10f27c588bf34c758ca92a08d27cc794952c4cd5b10f15413ea9840aca194bf8eb2be43cc132c0a9594608b152d35061d654cc2ca408a952cc98551920cb2caa5a6a2923b8296549733163ac388b9594d68c938a34ccc8812142ca5cd4b3321b5692fe51c0f335c678970da5ccd48715945887525e34ce2a720d74d49527419a9998b2d21e44e4eb2925fc4095d0bb4d4638550eb0ae9829992a73ab214a1d62660cd4ccaeb5e5a4b998b2de3ad650d325435eb2afa23cad92319251d5926a1b68a9432bc0f35ac9998b2b66fc569a929657c54d7319251ce293916f60cb397f2d232652ca38750da3ac698a9902304b4b2a39c52dad564bd9894b448c669352d64cc9695b25eda89a82ed3552c9997b19e32a739532b650c32d1518e3169190b0caa1e12aa38f31434d4a492d272698999412925bc52d6930e6649c9595f4254a59d626a26a2fccf90f52caf8a99431d68a8a590f5a49c8b3a5a4388a8cb2ba284ac935189196a593925a524db069a2a09f2549d25a2a48515b0b395f1aea08e72d28a8cfaa611e758caa86282c195926a4e4a492d2bc1d62cea3953574c182a46543a9824aa664e49a92d6d43ac2ba658cf1b61e69a9a62a44d49d37a6642c4b49534b454ca092d1926a4af2725285ad592a64e4ad8a9ae66a435e9687511a51d612f25a4608a126a26a4ab4a2865042a652d0f1d62a67997f0eb5048a9796547388a9824e4a499ac0827c69a9625a8795f15e5042ec684f335a9981ecb154ca1899a461ae67858a2a14a8585f9ce25a7592f14b594d5)))
(br 164
(k 9 23 0x3f97329e58ce29413062164cc675fc6a54b0861e660cc39676245dcd79ae50c53c798af39261cb7a5e17310c6f5af29e54c3ad6305aaba3b8126beaee99866a7e17edc9820f31dc2c6b599f43c1dc759b62ee998b199e60c1e6ac8d735e9f8d7a5e54ca1b320d352d6106b8609e642c75aba6b42e86b96e1829f8d79a172459d473064bcd563cc198912e334cd97318935e798b5b7a2bc3cd871ab3ac3055318f4cc5bd7f14b2b25bc5799f06135c35ec096f30664ca385253c34c99a1e5fcaf96506b8d31d6a797f21e4cd3f16b2fe4ccc996f30e57ca3af2be8bf979179624c18d758c21e859933023ac6bd4b0b5aca6653328ec58608a93543ccaca5e1e6342c497917e4bc564c48eb52cbf8b587594e5653f0b50a952d930cb33c64c9f8799d68583054f35443c3cd4b6bc62c36d731635fca59614cd5d6943ac29665cc79933060bf5650b336b5814b120b32956107d2842a4c110b36c3097f694564b7a5e216b39774b45ac53cc9a961dc58d613322bc27d2d1962d66797f0c9a966a8b19ce2cabb8bb85ca96758b296350d35)
(br 176
(k 9 33 0xaf1472ee8a9411ce4a93f0bf1b6a79b90af2943684aab23021ae6993915e2e4528b518261cb39771622fc43c14a498af35cbf8c0b06ac8509e62fa569895941a6a595f15e754da97b22a36cc0835d81192999872725bcb4ae608a8d224c951811e64f85786d2342554111539c36db958c2bcd50a9aca30ea590f15a2faa089516a51c16a36cd732631c678cb16664cc797310227cd719e5287724642c758f316539c1b69c90a1b66097f0ad5bc4a947564594bb8d52823ac58b6a10b266b28952e619e6d8eb2d26d4509891aa9f836d4b2de6d4c997b2d26049195f27232c57a9e142b1832cbf2961ceb18db1d68a8c92a419f4fc3526ba9656ccd85d96f43c6b4eb3aab294f22a1ce4a963075a96b98705590db08112a39d5917f2c6a79151e4254c12eed28b28e716a2fc588c915e58c608922fa35aa58a58bf15e58c8797f2a6998a5ade325812d214b30eb294132613f5658f14227e7389995e2b2759150bfab2b796928e2665f4b7b021ae43c73a9e15a608c08f317636c569b958c3063c841324a96542a652d650491522dc6a4a53421d42a4d50b32fc2fcd30b32c4bfb4a19e0eed29b61aa1d4d6b125a4294a10b2b5e42836ca96d42046d8b12d46d4a9ace968b39931263cc919bb2725ecd690b166176a095b27e52c09318e2146491521e2344f8e76545f59b2f6b194b2162826a9535cc48d8f1153027582bc7398f6545f9532f24554f0db29e266a593f3423aca09962fa52c528b9b2a54cb59476942bc59d335dd5d0ac9e62ca6d90f18351c9186daba2ca53d2d14759d35)
(k 9 27 0x272d2ae6169654af98f27250dab0952844cce70d517352c97977182316354af2ce172355631ab24c32d5912339d5d1532facc86d96719aa0834d8b2b254c638af2ce57cbb8b193f1633acac8865cc4bc798ee4cc6bd7f1534e4bd89c8759332b662ca7aba29eb59412ce272a1b320f215e1d4ad23c4b9591a62dc3e87936c4f86998e15e31ca59821b617f24c7535c334cf1622e435a2ed632ce63cbe95d35e10c3b856a165dc5b95918e2e4850750bb27252d632a60ea999770bb42c5c9420b350ce70638fe29e304bb3ac1d65b98f3546d032c8560cb392f1b661c36d4b1d6306668650792c631c598eb18257c4e8af1ae36ca715918b52c9790b05f6dcc38eb1b6108bb0af312ae899a8218953c6b887a5ed784cc774e41d64fcf30db0853cc4d8c719e29e36cbb0f339c4f8a11aab184994f35cb389716b0f350d5910c2964fd9530e15e3b8658ce35c334c12b44fc9c89f19642c9795d29659c87af654aca06097e5ac305432c6b285515d296cb82fcb5899a86b29a533eda8b495b2d6ca8a5b9a2545744ba9e15ea397360432ca786596b05d50caf9952b654d7318f6e42847595b326c081a6b98b99b62ed9519563ce08cb1d6255690bb29653c5795f15f59c5f97f25e7389c8b490b53c9f953302d28a78498cb35c35d0b14b67c34c5996e2ec32c971ce6240dab989714e2fc6685d9732a4cb9b614b4e4cb9d6b28b1857b1e39cd397f19629ec593317e0eebb9233022966d967575150594a397d2beb9a865dc3b98f1965bc8785ad4b2be2d2b1b021e6a78a18a19b6ac815cf364c2ece70db5fc296ac8bf2ce6b4589472c63545097b31e5dcaf96515eae82bd5948c6a45754f3ad35))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x41014000000000000000000000000000, 0x1010100000b0028000101010000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x100000880040014000000000000000000000000000, 0x10150151b1028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x10080040014000000000000000000000000000, 0x58150b1028000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, false), (164, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H3.result
