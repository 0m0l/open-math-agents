import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 3 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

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
    ClosedState 0 238 (0x5040094000000000000000000000000000, 0xb1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x11000040014000000000000000000000000000, 0x158b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000040014000000000000000000000000000, 0x20008102150b1028400000000000000000000000000) :=
  ⟨(br 117
(k 9 42 0x122aead69f8a58c20e4d8842ac2664909593025484d2e25fa9a684a288331a50c4485fa4a1d42ed51126918cb2924b432c9d2ca26e12a8094729e948296a388f27e1e44aa466a84b4c356c5584f96605f865534ac95113f2944688913a2ec4197548c4a5430ea14a9085d9aa28ea29652924b49289f2b6638484bb19657cb288f20227c5595b1669d8244a39492fc27cbb10225c484d511627e5484a8d54a4149294bb0f2224478994ec28e1543592d20c5d93a18e26447929296254549261aa2765496616652d171672842cc1dca11766181065984e9761525f97117f27c2ed1732a5558512a284b49968f82fca394a2643e8918ca4ec4f8a136a1d4908852aa274558b318628e6a851ca54b4b295b1234a5410c302549d2ca21c2785928a504c329c4987f2ea59c51d25132224a59372e227c528a91472525f9171aa8380a74fca095713aa6951126484a28bb0ea9188098e52ca993b1aa4b4b28254a9a8e4049d94b142595291664942ecc30a327cb713b1732a51b)
(br 141
(br 72
(k 7 31 0xcb08912751c499511dca18594a913cbf0ea1f42465298f32c59da30a920425e8f94328e504b088954c8b86a8c6292234d70cb25c0fa2fca9276544ab0a517e4589b0879ae4e8a3a4a1060ac15c909521c4c90748cb1946a88d0ea1544b951146ba82fc890d61c4438752a2274318c92bcbb0da26432ca10bb10261895)
(br 103
(k 8 21 0x1971ae3252f2a241c909270af4ec1466488119a524a88d54dc152649261dc2c86709b99209935c649461dcbf23e0a9294cb03099223c2c9370c62043b89718e9284fd470d72bc6393b1265589d83ba6e494c891724e2826b8308d6136468548a548456cc907d47c5245cd370a556c4ed1f4bc0c23b8939165f826c9b8d7524498528932fc28c4d9632a2614a088513a6546ba4210a749232241524d95e12f5946a8e912e28cae92124a544248555d45245f8890825d4578630fa15e45881334bb1650a53a49b9252ba1e4a88c92425846690711223cba86491a2642bc659463547501949b274558af0ee2fcc3)
(k 9 36 0x28e18e30c5f8d720c928970d633417e469491dca595312f2a420852a4214a469122923183b8e214a408a4ac22865b4bfaba11f224b710e1ae4582fd475144dc6b8852a618c9d9430a51dca312e137294a19652da54c318c31162dc3888127635c9b0a52caa088f9430a38ee6b9611364e847cc74942fc9184dca52246baa20c747c4489b14a4943f9420812243d9410bf1dc4282b0ae4dc4b88b2c226c47ca12ea6682946b89d0e2a395e5d85d8bf0fe45c919960c719a28ca988f18623ea18529252fc4e9412c2a392320e55c8b96527e4980cd2425287b296104499764bc2a48d10e2dc6ba3e41c9f95f11f0a551c348790da10a4583d99a35c5b97e25e20c5b8870de1c44088d276494a30cb25c478978a499a1e44788b15241c438a328451caf08924a544438a30ca25c5788f20e2fc4997131a2047f0a130c4a8991645cc619072ae5b44989b2c248cb384ec669761029194b1aa26436895152a197915e35c8b92f27e8783282a44e88b26e17e5954523e5d90751c3d95728226414326c3c8590e2284c589951c418af11e41ca50a90e4618cb11f24c295213242944d8a324a4bc3242251f1ae274b090751c498a8a4645ca08d515e3a828e29a8f866a761269b833a8652858d2f28e24cd187d24e584919412a6548548c630c28ea189329a2243f86b16e5043192e29a4dca116514a649172ec2dc3a93f24a504a89ae14250caf13228e47c5246190734a4093a123544cb0da2556f1452ca2244e8a90ee35cc79272925348f96f2822468b8ab0bb4dcaf88f09b8dda825d8a112a3763a88f14d28c878a9b2e14a504c908b9766183b99a13630c518d711ea4a5e2ee5bc9b94d23e5045595f11e524930c919a57859c9ba462bc6baa24fd5b)))
(br 145
(br 93
(k 9 28 0x1964bca5a8a25e928a88c247c5485497e17e8083b9612a23a8358a116726e32c6192717343c7706f50c24a489832aa19c458a518e32c3787f12f33c32c852da12f33d4108118614a679d212236e749524d82a49b10f09315221ccb0b34bc90b6e1d42a4850e925e485370c3196538ca09b294809292de10ed0851da12aa13cc92fc571a11021949499a14a28c1048d1161ac15c810ea15248871354152428a124a4494f0a91aa17e4285d0752943886b1360f64586aa1e284668b72bc14a50447d45196b18a294d5643a95516323e9d98d141604668a0945202ae9251455445782952f2fc909291850a5514515952aa2b6bf9252529685494f50c32ca394f1922fc574a8a4a2951f28e50c4994f16e2bc59052966d18caa4225e56d6722e28a4bc630bf2ce544908b731c584928ea1673a42fd435542fc89052a8a28a0e88d16e554a905d17e2a48509b1d25089099ab78578d4a5e19a5285f166136678978a912f4049497e0f45fd450a2ac617c4395119a4a4a1892a766a51f18758459d175ec4b4a193b159504bc8bca421ac5f8752a24a41e9aa25a1d44695328e53c8f9430a331c438a90cb294b392f1861526a9290a149466a1e25a2946792f2422b6a387549c830b9852d5b5845c5551375446791f1d41c5790925645f94d1aa2a41543a8d523e544612420c2a28a28a91942a4390d529a44854a0233575)
(k 9 28 0x47c56457897ab6649510c949c3a4adaaa12a6a84caba2f2484a916e52c47cbf0930c72a4978c919e1b4468812761ac57424c952bc284550ea18e9682793a29ad284a86b0da2343a88b2762758129649d0108315e5385f92213a31c5487324e1fc4488512a28452867093a8e26cbf16e52c3550f0952443d845a7e2f6a39672fc2fd3728656c29422d5d31c3a93b15d2cc2a45f8d51922143f9715543246a96e2e2ba8214a94b43250f08512f354ad8cf16631c9b9993225e5a510f6042ce5f94f16e4ec8795b2862cc5289d302a882fd6728253cad94352c5852740431c5b8bf1aa3241ec7907b16e428910cf29caf28c504538a916e49ca597514225487863a4a6688784a84c89d554578532a2195011431665098509d47c43d0709b2826684796f27e49c3b88516613a5399e2025f9862ba5bc39828cc9284938c70931471d4cd07f69430d1f0ca33c4485188935451ca593a19a42861b0a14e2fc338c9166b18a390f13a1fc5388b2961465b84a97e0f4578cd0ca3244095212a1262dc8b2b626c1e48527652c228550ca1d4b688110e6145089d18633c64a029485fa4e52c4fd8b2b241cae94a27e3f9372862f2275450969522025ba1e484a084288794aa8880887ab649ca194b23eca8879072864dca095727e1fc8094e0a343c4198e2823a8a28c71662a48f8bf5542cc4e922152ba851a4a2b62a4d50a91365088392a152654328751662fc43cc7095274839251929484a91f334cb))
(br 131
(k 6 24 0x61a1e5044d9171474a44f8d7143324c08932746792124a19e2760ea50c3c9a532a6144f8553252928c6a8a50a190f19254c4088b30c928a50fe224cd152276559370ab52c5f957)
(br 95
(k 5 16 0x282a18890fe264a38af1524a4cb1061ac4689919e244638af1125aca3a4e2cc978a3)
(br 101
(k 8 27 0x10a254b488718e2ec50c4393a1d46a8a113f28cb398e2ec51874aae50c5653f32a354a98b0a4e152ba9672d25b443a5a192ae85945989f17628c6682152722e5fc2e8a32a462d95342355292ea2944a96d1615754b0cf10128c9f96f28621d5504047497515552d3b10e2766692d49c33d3f12a29c4da9219e43cbc9552ae57cb694912a59cb989b13f50d4d10f202a289d90150428652d294dc49d250cf4844a55109d15643c274970fe24c428791aa17610a9090f1924b42cc792a42ed1710e30c2ac8087f10e24cc71213351f)
(k 9 35 0x9793a254668b714224c3f9611ae29c13a3283585994a3a444967122324668c314212717f33c3257d142c29472927151f14d3a45b8d50d50de90844a4a5242eae619e24e9794756c5952d2aa25e3a56705292116e25c8933483035a3e23829459835a5e32a6e2a62cc748b71220cf2cc6b0de1124f8a69d85984a4a894d2ca524aa86b4ec4496714261c224e947c6688717c2cd610a1864906554969952d2c294e35cbb2820bb0a525a284ae9432aa2258513e9d8a2a3e4a44989dae68b8a1827450cb3176618cf49c30cab10123cb389d94e4dc448931ae57825ab786733e61cbd95520228a3345d44f28e5c43598b24a524d497d2aa5451f13749c4f88f8c919e30ca984f1aa51c9296711f244539912ba4b4a092948433c448c728e15233d7324a284488a70a129a484c32aa4b4599d2584bb11e3b89092d53c17629e282ad9014ec6b8a74bc4f87f1162bc4a92926c51c5cd1f4fcab80979864d86b30a2e6614c713e5844495b1d25d86199aa189799e5443343c89510e8f87496e14e47854cbb22c2756329e186948931ae87816697a861b4a88d51322545288b15259c4995f27e27c4494f11e2dc5593728e09d97619c438a62444c89513e294498a70ca53c548d51668f8618d549c3f8328b30bb26c9b8a916e294a78892746ba961a72c250ccb97f13b494a298f29e29c3f8af56caf93f2ce52c25a09526cc343d4712604da1e9d8a716e2bcbf93f0ee59ca78b3404bc95124213e30d290a723c558d726e504a3))))))),
(br 133
(br 143
(br 106
(k 7 16 0x19918230c8d875ae634cbb14d35c2eca9987302c784f4b1b264985ad4d2867986185fa924f45aa5a2e657d2b12f163524969432f2675590599492c69e85a9ae1b424cc70b5564958ea29e9d8c28b51622e4b58bf8c74b551)
(br 90
(k 9 26 0xbc830eb4b6a0a917232b4a1e94a45cc88056853d29e4ac6458f38a2b4cc8e91694b44f4d998b38a29ac08d2ad2644df8a1af227ad0824da31e660c9d93f2f253cc31571a653c664d9a8663c9fa2eb68d198729a25ac79532be5a5510599e6b58b693b56417634a959812e6664c88ad342b6879ab26c4a596b12b6a4bcafa0d717424c9f24e16627a534d313d3cc58cb9a861dc52d7f07725a14a9e8bf35c8316b4ac4ac33c8324e34cdb9a93424fd7d18e1ae2fc9f93d0ee53c50c9fa5612ac586b8f327c35c79ab22bb2a15917e46d5f29a5ac35d7d0953cc5ad2b27653d490e729e34c4995b1ae352ac8bf89f2d249c18ec38ee2868b94f1a14f461d2b13d5e425d6b57c2a4939e6087186958438cf31627c4092711634c49cc322e6b8619693cc63d3d13b27ad0893a9e352bc8ae17634c8b82a4210549762c97906125aa58d30772b2d48af92d36634cb4a7a6b822c69a7a4f92b01f3cc33d2720c286969792b2296be95a12645c2fe8bafa22e2ed9313e2a4564b7af24ac58d6b15b27a798b5a9e2da4b55115924e29c6397d1e639d3b52585)
(k 9 23 0xeb12b29a9f89718e35cc68ac93a54c6094f17d13a1ae24c958c7342304c3197564c788b2a632e8b895ad61aea7ada2c635ca7a9616353ca6a5e0f333452d6b0c739c5cd2712e30ec7a7a18729cb694d61c4a90649ca98d0a2e18750d590b9ac634c8d969352bc820c895f415c8d8831f449c2551762ca88418d48825f82ae6994e958a5863a9a9788ba7e0cd286b693d2f21962b9a92964fc95a9e17664429d2d1124ac2a68ba7a3a4bc91b1175f5b70459762e646c639920e2a365d82998e5f4d7073116678658db98d14f52c9791b35c24d872fa4b4d30d72d653d2b0a73cc4fca492d2963664b4698a99e661c6ba7a292bea2ed294a2b45e41bc4bc7727e49c5ec3795132c57ccf0d752d4f0bb196b581065d89f25a49c499ae2ac589791f432cf31d629e14e2497e0c39261ecb58cb2922043b94e23c3898e27e2fa5a45886b2b65cc3993f17e2d8c707f176498cb0cb25c2ecf30bb192758a5ab229669a2e2762964f822cd753cd096d27e56c35d4916b4ac524f30fa544ac835d4b32624eb593f2de544a4a9a1621a14f4d71e64acc30a513d64d17022d3d2d63cc6595b2ee4ed492de49cb99512b2568b18c727629c30d270a725c34cf306d3169f858cc75e458d6b13f13a5889387f0b122d7f07997f714eb0ad1ae548c396f4ad7d2540bb115690cf5243aca494a11230c8bafa276a5850d591a152d953620c3275510b19275f4a5ad60cf2ec5accb2e639c758bf53458d790b19765cc3251b27e49c7394b53c2fc4fd7929e1564595217e3265d85d94b0be655172ce2b657d690bf6a42b4c30ad5452d21585)))
(br 116
(k 9 32 0x544a897e5f49f93b3062ac65afe634204a516656c4fcb9ac664453c8b89331a34c56ca513a2cd4b04093a32c348618fa1b4d70ad3043dc67842a2e56c658c31822cc538d7324738429272e610a5f91716a39c7b8d30851a4368428a517434c9d97d17e17c2948b1263dc368c935c2948d182d285988d15456c651330b535c2f93f1ce504bea9a1b749c9d92f27e55c9996b030afa598308fa56ca788533a2346498d1023a8574c9045a366b963052b0a9383c89a71427ccb19e4fc919411a51aea5815f36c4ba926dcd494d694498cd1a414a5ccc09b319224cd72961742a88d38a14a938a599e1943a8c32829d81d4bb276174558d739c55c2eeab94d19aa795d27eea85295a9e8ae957282684c082ed571575349f95b2ba5ab6a0ce24c7b8cb0c91ae8b8bf12733c918919ceca84e8c10ad2cc2c8691632d41dc2b4c30e7304658cf13a6b87525432c7b93b186714678659276143a84d2a62ae8b8bf27e52ca492307e56c524691ce5f44289559c8a85b4d736a2fa2b4cf38a2e653ccb9856546558117d5e43dcbf2be2de53caf84d0d2714da8c31d659c678db5342153f0c32d6a48b69494bc27eb695318253cb19790ba55cda8cd16d6551704f8de1ae4984aac61665d923102324e70f71763ac6191717e33c6593f1ce9ea8614f35c9d8999ee2667389f9572d65357d17d2a228cb58bf2fe56ca994d57412aae8bf6745dc9f9571ce53c99a9229e0772ed5d17e978a68db14634c6594f25e4fc9da822921732d5571ce3346193f4f52b)
(br 158
(br 106
(k 8 20 0x548cb1ee34c0d2548b114614c1bc8f0e750c9d8a50a924c23ccb2ec5749505f88f1a43f98e05550c61a561960cb63ca592312a2949d92d292b38931172f2c595b063976a188e256358ab9492763ac498cb18e49c53ce71864fcb308b92d294538b32ba304638598b19964a82f9261522493b16a294c18a725616c73887126548490520ca5c8c122c1bc9d02c9263a839c4186f25a23c8b19626cc584113a5347915f30cd70bf17625ca19671ee0ae4793b1ce24c15cb509317e598c31494fcf3)
(br 90
(k 9 25 0x2be1a4bb24e61c9f95b1dc0ee304a989507511640a92534529772d261cd70a585cad2574d74ec91834cbb24c63caf93f17e5252b1a91464acc58b32f20d763c752467382a4b31ce1b63599a24655c48d5d1621064ac5f8b30f227c5695d1231d471123624548931b6282316918c0849aae575731a92c6af8c082eb529d8b26058f17e2ecc197733635cd295f1521e4c494d0226849194a1732ec61d3b24e2a4569720712e6c0875644081174b9182126548b112a1e42e4213b27046d86d8e2b4b6a2f239c574d293e5ac59cbf27e504f31810931ae4b88b9812ec39d230f22a4d0a5a276276ad94f296126ae97908b2c629ebf853d4b25a5e42a4db35c14a6b9e62fd490f30c795d4ec24d931e611e8b8b22fc5252d5cc5cc45a9a0d7174c39692ba27cdb98b2862ccd092339c4ec174812464b4ae89f2d625a4fca559c39c9d93f4ac0eea495ac28bf83b92317324c571a12964f9631735ac24c9f9b60ae7984992719a418d08db3261b69391728652cd70e718912e2f65d97f342b68791522e4d49854b595)
(k 9 23 0x17e0a924cc112e49c6b8c719e15a4082e8ee19e348c39691025ac4514934261873a4627e65865846902174b5895a4629e458c359c39c2967992632c5ccabac6326a08bf96b48c55d2b0e713e20c63c971ae3056d654174a089718235c4f8ad152204d29696d427e658a092739c24d571275254d0931d53044e8c70ee2c4750c119e39c63ccb16668461a7614131e25ccf8cf36e0c4d098b0972e6bcaae14d2e6aba9e316bb8605795ac0ee5fd7317e33ca792757453c35d8152c2ba334c3ae6b693f0cb0bb49d2311717317659c919435b49f9632969689d90636caf97b0d731cb192b22c538a31e63ac53cd3053cd74ec5755f1662ac3f92322e4acf70932fc34ccf14f59c1068d95b352274af97b22e28c6399332c1168d8a917627cca8cb2c629caf92327650c6ba5a2d259cb18ad9671cc5498f256654a797911714e17c919969f89f94f22e66c799672d2534b5987356604918c3ae619631c204bb1462fc29d5d0c41ddaf30693b0a15d2cc2c98b14629cbc9492962fc45c574a59ae2fc45d790ba1aec093f0b346c5192648c1e6ab85fd1724662c668af94e46c9324e4ec5f81266b916334c588da762fc93a9eb98604932764fc6b0308fe56c45c2a49335c248830a73cc4f91e14e2e617c8da2e33446d3b19e49c9199622e2ec35c64d8b19ea48c711e27e7b93b0b355c45d953626252d694a5)))
(k 8 28 0x2de34ca499514d2da266a195d0d297d5b4ce9514ecc78a6a5e34aa4aae2be61cae8ca9872d25459f31e4547f13b504d717e2141b6a49574fc2865bc9d9ae4fcf314910a2de9da9e615575f4bb8851aaa49af116674cd897a7654c5cd51035a76b496732225e35c59b0e13b5cdb117d276d185f86aa76292b5a8617324d950c2ad69f8ae8a933a354428bf2a654427d494cc58c4ecd30bb20c5996b17e36d4f1671b62c4608c917e6345999d29a1ae49a822c6574bba467b8a18204a51922ac568c30f234c4f87f12a304639852d2504d716b4544286397e658304f70bf1765a85aa821169f8a7b4a12ace8b489d9ee2d51514118b2d47f00996a1543046b22a2046cd5d192998ae84f8bf1365a98e0f761499a9213353424d5d354e7))))
(br 139
(br 143
(k 9 27 0x9e85d8b52fcb193a2ec499ae17e4a8258931865397b0b31ac5785289ea6a4b9a631c4fccb152335430a18d72ce1431ee5d97d58c3b89519625a5f49ab2669896a7a25cb797319aca8cf10a27e5f43d9ce19335da509e85a54f3065ccc4947614ca8a197358cce92f2de6b95316f524ab9670d733aac869a5a2fa42a9613550d5b02dcd732c69935354b580c164d696142e662cc0a8ebe8beab219a749ad169674c898d09d13927e58ca55b427456ca55242c65296d2d213e4d54727e96811a229792bc5f45249d2b21d4bb19a2a45c90a2be51cad99725ada8578bb12a3045c8b194a2d69a9376545e410ab485f302304589d5614d499129e5245ca9629653c0c92ccbbad6529b526a9e85cc53d3d25ab595b14a6a9d611612a0ae598bf11e2345cb2a57cad8b12ae27c4b8af35e51cf5022da536a354c498d2f29c8cd8bb045ab2b686992e2ee7b9d50bb39c9b9911691735b46a97955d43143176a993f1691775656b0c9064ae6b58c10f62fc7b96f1352ec1eaa99353065dcb59675ec7393736635d3d1531aa4e4b78619572ce4dcb7ab25accb0c5a7a58cb4a8e2b24fc6a9d62da27eac89baa620cab858d692b2b98eb28ead8b698933a3046a96728661d49054ac62f22e5391d632c254d99b516a9f8caad61166b87f2de6944e4b99593222b5572ce1b550c5a53f56c0bb5e4b595b50d35056856b0a3acc31522945aa8e1472bc5ccc31594fcb78d70c322c9b9ea159695495f41969f9530c91822ed6b2fe1765ac589694f4342324569992d25ccbd9875b4da9a91d658d8d0f5604c492f13d51c51d9d18127a4dc5989f25e5dcb7b0a0ba2b43a8b595b30a529591822a54914727e9a8d54b4f3)
(br 122
(br 121
(k 8 30 0x27cb714e1144695212649cb50bf2b626c4f8892ec35c49d3f0ad912504968a711e2de6b95e1a4cb0b397623c3f8c58a508f2bcbf08f0f22945f92a23652c3c88117e296939ae2ce29c6b96a16a2bc40895126225494f45245f8852e6254578d715211e2bc6b9491812a4cb30a6a856d3d27e58c4597330e6749789d2e415e2de8d94b17e2344593f2ee5b4a4a7a13a5a88126658c8a97d2b22ec9798656cbb0e227c3e8831021e4348951ae61c479272961352a44091563c35d9f0bb5fc2fcc38c233e3586589d33261cb194b1025fc6d86595a1965d9120a91865796d13e5892f0891ae9f8568af1b60e6658be17e2e49309709f2ec2fc8a8bb2bc938d7112204751491672fc418d71261665c96a1761622ec35d7f0c31a49985887a65865a96162c784e9aa2d427c5797245a8611e2b64e8479b64fc978b916a18b4b4bf09559c25c790bf61c2ed630bf16a3f8398bf35d37)
(br 123
(k 7 25 0x29e16d2925d92d27a4cca997e15a3825d92f27a5985996e33a17e4d9aa15a5f57346c538b196d53c9386b0be5aca48af1365ccac8a516a4fcb198750c9793314e2ccdb0598932ee53c47a8664425c5988f0d6a08952d639c3b89b2924f4968bf2a667851d4329e4549a93d0ce33cac94114eb381721e9764f4568b30bb354b18a748c5ac9f)
(br 79
(k 6 32 0x2fa5fc32d3726a11e6b88714a2344295712e2eccb12a62c408ad11614c398832c61ce598b10d61ec22c932f622a4d98725ea18639861d45b96b)
(br 115
(k 7 18 0x2ccc31762928d841a6a17c2cc8f37ea19a914e07546c5897e26a2864dafe236458448ac91b26a5dace53c20ccd97d2e63552301a52354c2ed4f2d2524ab95f4f42c44686b93a24c9f88f14e30c408954fc5396f2ce33ca799b2ae5fc4388f162234b310a25c6399617648d37)
(k 9 27 0xad863a9ea387730c448cf14a32c32c978b12a458c588a50e26a4678932fc14cad95e0fa292a196a2864f4c498d33a32c618b71122c45487a2cc0fa5a87f1122c4478499521065b8b30ee32c578b20938972fc8328633c31c9d25e32c9f9335fc196a38b508333c5b87514e1fc978b319c19d3709d14316646ccd85aafebe8a4b1a53c2292d0ea29453d35149286578214b52fc224a92b41649e853848c8323c5b5630a632649a9e2c62d2cea6e1621fcc31631ac23c4f458a362bcb185f4bf56c162419230d62945489310e2bc0fa589412b25f9161c923c57986a184e8498a756c8d88716a624578a92ccbb0b31aa25e6195f17e2940ee998cb1665d82664e8e64bc6a8a714a2dc5fa7e1aa549690dba665bcc3aa627ea793d0cf1764fca397332c5384e96619e2f86d22c548658b723cb795f17e2d433cafa664bd4b0a92865fc378bf16a2864fcb325e54cc714b1023123d9732be4cca9a4e1aa2fe5d8fe13319ea195325e2d4c48b72bc16e4e8c70c72bc5a8bf15b2fe53c5696717e1bcbb9762925b5631534cc5e4354a38710d22b45a9990f6b4a862f26a40ca54976624b303da5ac28bb9895f4286a59634d42deb48bea9220cb38c709d53c3d92f17e61a361332ec52cc719e17c3a86d1022fc5ba6e13723ca189326a116a08712b24f43f8790fa20453c58d490e64f453d6d08b2d29f8538b71fc2965dabe0e65bc3f98727ead845ab2312938b192d0b1afaa19950fe6a5411434dc57c524c34cc9d0a1a7e4cc9b09d24e9785a84d89794e32d4b1161864791b0c64549b8a785f22a61c9397f2b64fc978810eaa189a9121cc498bf31c1841263089d14e3d8450570f64488116a4bc3c94a09d1123d8b727a24cc483d94a2d48d95e27a4d4be84516d294a936cd7)))))
(br 116
(k 8 24 0x3366599d35a5b49987535c91834d3d2467b8e718528651c6495733a664c8a6a58c428952fa0599ce5ac4286b9961866da862867b8afa6654c52da5187575390974b41ee56c5695d24c56cae94ea0831ac086daf29e9672ee5b465af20d43087314b5746387525a3045a8aeada4ccd713d39c4a8850f726a53ca587f33a39cb592d08d5746099213ebe8c996d58d950db0679aed2816a6da8e5dc254b30d766c32d7f2f65ac36d630ea3243b88565435d3525a26a739234dc6549a814a65aba196a084eaf2126bfa7a1372bc4509a9532c656d791943a92d10a2da4a9d60539b61a4c68a50833ac65869a8e1b6618a38c718658cd68ad1722fc5a94327d8505a8736144a8d305d14aa59332ce54cd70db14a254648d733c50c8d07716a738cd8eaa48a985aca99434dcb695e3126d89b996286b38a3a6a0d75746dab61a67b8659ce55d15)
(br 158
(br 106
(k 8 25 0x17312d6042756946c46cc72be29cae9ae5acab8e715b2a6418c318f53c20cb311a2fc4ba36306ab8b726e57c1a4f72f65acbb24e0ae9ce1ce608b319e1fcbb18e32cb995b18691839d234e446c5295331a49cb98752722f261834a924b42ed232d6196a39772aea586b8c327c0aa578578ee3dc2cc5884a94e608524a71625a8ab92d1965e47918126a4f85985399635c969492946341258114e196bc8d71061049d3cc54c4b4f315e52c5994319669832d7913e20c5ac459e650457d4704f8d64e4770af17229c60aba3dc2f2578a925a27c5c8f71825d8539791622ba5d8b228e54c8d96b1663cd4913939ceb)
(br 154
(k 7 15 0x3ac8d8931431d6b485d97339c4dcb996659c46ca79ee28ed48ad1431ce286c09ae0cb50d7f0e7186918ab88f28651c9f8a195e24c63ce73ccad83ad6b0cb46c36d571575cc6797f15a34c48cf70eb56c5cc9b91b0bb5ac7594718656cf30c335d5d)
(br 90
(k 8 32 0x2dc4f92d14e53cb398726e57c638c3a8652c3cd2315a51cdc9b12723042946192d1ce57cde9ad5a44e45d0bb33c3ccb69a62d251ca78b5b02152599b60710f35256d754176605a516739cd7183246246af98b2d6684a394b6a40bb1c4ad838a4636c36ca512a35d812d270454a820ea15b0fe7999b0af35d812da1e456b221b35b4ad8db35a114ec8adb82236a486d8bb27227c568d36bc608da88f0ba5983a92d15e2b4d71392546049196d1061ec4789f15a4e4a92d22743cb1212a3dc698bb1231e6204e707136c6b8a595b5245fc799472f67545c926ae87986ba7e524919432f667cc5879a9629631260caf8af1ce34c73d4b35cbd94353c3cd690bb35a938b58b59e630c4a8d76043cc9f0b151c53ca3a720af3cc6daba29256b0a1a154c3cd5730a4fca592714a2dca796b1433dc4f8969a625a6d8968db31e6b8798d71cec082aeb69e6604931a92d674c9f94f26e6dc919532bc0db6054151d95)
(k 9 26 0xb5823c50c5995e79b2a5fc63832d73182a3af2104448c71a61e6a096d274678739ee07508f3cd9524c04e9961d473af2204b695d654ad9ae18239da50758c319e3dc6392646846cf316639c0c4a38393045d0b99372a66949f9692b6798d76d427e684939775e4b696b16e3dc51d7f2463aca914128e1e6a599130e23c54aae0af3cc398c71022ee598a919e66824c668cb3cca38579ae0ea7393e112275490d708d3cc599432462dcdc84682a568588ad1262353907f0af153654dab3615c5b8a70bf0448b237e3889d36c36ccb12a2e4b10bb27c6f5412ce1e62ec4aa8631c504d28b993f26e57ca59692b606f2ec9f9692be56c56b3665854d952864fc9b95b27227caf0af3ccd711b1b62a67989511aa48326a0b2a234a492636656c306cd9e661c4a8c91ae1964f83d8b331c49c8d12646d850cd17e2bcb395b292274324a48a917e6b8c75dc5b4114a196d504b49852ee27cb58930772c44699e0cb36ca085f8db25a2dc658c728250c9b93f19e57c46d4f2bca9a462a614b2a6a795f2da6591b2f62345897719332a9696b2ae11b35caf0af48c2546b85893e286579472a61fcf30d715ec39a60c955c4195f2a62dca094713e17e798969a62826d8bb3dc32c48ca594125a25aadb526d432c2c47996656c8b08f0572cc7516e1966686583f94f2b6969b908f5244e4af362292aeb4a1261266597715e2ec9b8578ea15e32cbfb2a28e32c5d94b26e57d8513761d793aca5))))
(k 9 22 0x5b92d18e052a96699431aaa485489513e5ccb494f0f62d84f95e12f2bca596619d1a613ed4b2a2668a87b2de6b45698515352c15a4ab1218e6a8a5a6a6584d8af0cb50c9a96766c2ec32c57966196a1ab627e19550458a865644cc6b96a2c6ad94f19b4d44cc6996f34a53cca9596742c6adb0a196a58ce8b1b0ac48cea5a286286b1a5e31266ca0933524db0b327e574608b71776142ecb193915217219c5b8c75cc4545cafa3049795e1732ccc912f03595e26d792143022e6b195e478b68fa15e9a83e859135324c085b9a62ed8f16305d94ab6a5a0b72bc3e8c1051d79326998931bc2bc5889d1825997d0bb1824793f19b0b7504c90bb334cb1a51851791666a97614abe88f12a325493ac15e50449ada11557cb395b16abe8ad30a356759852bca78a716a2fcb18931395cc5cd5306d91e2ccc70f23055d0591964fcbb8bf2da58c4d96b17611ca18b315a69869451caf3acd68bf15a2d5590db4d432ccf48c30a34c9325a2d214334c93049a964b4b1a922925d96a2b6525330db16e758c59490c5a5a2b4be95d0b65d8d303daee4b49336a5280925d94b1ae4fc34ceb2a60d23a977524ca8b13545cd3513f1435b4a49411531a6ac85297617eae82fc574d46045a52d27e6a99679835ccb166354648ac95317e57c999762a69694f13630a4cc609792be4546a8952f6b185f94f19a2a4c288f12a26c53c9d48c32c4da7e29657cc70b32bc2bc454234b3324588af8d52e4354f3053ab29a823d351666086092a26a254cd3ac3ac998bb524e7)))))
(br 138
(br 172
(k 5 12 0x28e4ecb53dd4311a29cd295b2d239c35d7d05a9ee919a9)
(br 149
(k 9 26 0x14e9d9734bc3f87311606f16a6b87355c3e97b0b517d3d53f0a395e2a4c998d0fa5eca999539c5cdb114613f2feca96713e2fcaba9615718650d6d31a614b79532969c850d3f68c1ce4bcaf0fa22d5d2d49d8c1a9e5ecbb9531e61ac3e98b0c3acea58b6986157574bf94f51c7496f2be0f35b53f0c34e4a18a31a636d2319515e5b4544af8c72ee604ad85fa6e2a2b695361c658638e730658caf9230af96e19273966a78a79d20549ce2ec69b3a32c578c726e1161646395f29e3a4408712cc31ca397217ec583e92a06f3a4c58c33255d0b6a9e9c827663a9e5bcc797b2e621cbe8a71d2704c896d29658cd89a3272a19d65ac55cec8851462ae5c94f1521ae32abb835d8f2ae5dc35a7617e3545db1260c6156b09c9e62d57d5a42047397d16a48cca97322c1d621c7a8e753cab8db382a393f022c7a8e2224674bf25e325952766242c9c11d2a981929dad216ac18e711630eb39572a630ec48c3a461ce2d4ce93f11651c7aafa2763d56b18f1532d4b594f5b4326c795330662429d6b5cd510a705d98b1a6354388b91ae2cc2e4815a54f2e636c9193f1825f58d0b517f0548fa336c5b3a738d71d233e5fd5303e8db5b44188b15e35c5b4b31d23ccb59af2ee5f5570db5bc62cb5ae626e54d2f2c62daa882ad5713e34c518b329c3a454d3753c1a92d4e929e1623542b8c90da4bcd68af67459d6d0af29e27c979ae0fa6d853b162ae1a6a792313e5cc8b4ed5d3dc35caf8458f31d25acaf97d57533)
(k 9 28 0x7b82eca7a4632c638951a64fc6b9330d73cd41352634f51854e43dd6d25e0bb48c7aaa224e759352ba19d51c938bf27258c598c913b0a328e1f41a431d9d2ec23ceb2fa2babc859a822829ca462aca59ce2725a8ae93e4bc2eca917e29e638fa276648cf2fa2bc4eca70bf61c1f4b4ad614e53d6d0c714e55d790bb1922a4ab04da464bc649661235b473a720a70da5d93918e254a395f5041f4a093e13655ca89632da2829da8618e27c5397f0ea54ca08e72da5e4578bf1665a9ee1ce2545494709555c408ce93e33d330539762fcf518b12a18ea093524e4fc578739534e4598cf08d10a2243799227ccb13b14e3ac919411392ec368b316e32c9989ca5e2bcd3059a661466587b89309f34c2ed4f2da30a978b34eca19ae9b84ecbb09f16a2c634ca38a398e3049aa8613e378750b1a6eb698d127049966224678a928623c5cd411ea2bd372ec50d3913b324624a088f179286ab9352ba5442ecb50bb49c4bcb316e34c5894e7b8f31412fc1430beb3aa09954dcbc8771e67b81ee7a94150cc88bf0ee5a94b35c6588b1861ae4dd331233a4db0f52664dd5b)))
(br 122
(k 9 30 0x45852d2b23e25cb715628c578459064b45d9861dc9d1521f4524bf01ec5b9ae19c3e986214548b10b12fc2e92306724c518428710fa274998c32ec1866b87d204b508d2e46a8a1855a3e2bc19cb50ea1865d88f8fa1863788b17e2245198e06185b5492d49faae2249d8378b3156294578bf1522254335c2ae2bcc34f42d47b2d607f05aaa622c4b97614b2dc890a54ec999510cd976106a99866b92b17e5ad4f12657c30c2ec558b53065fcbc85aa96614be8af35c5f86b95229e568891261ae9589ea7ea38b109d04ea5a6188515231cbc88917e979b6045a664e845ac65fc638a515e2b42dc599732ce26c30c9512e2ac378c715e2a6568a92b63120fea9a9e1ac6a9ae15a5f8b797634ccb02dd6917e28c9502793a8f85db0a0b7a7e2dc9d2be2fcdb1022245a4b91aa34c528a92e65fcad95115a5ad350419766143b89736c1f49312a61c3f9630d71b62c4b396b1bc36caf25e0c75b43d9461265b85d97257c8f92b0db2cd4f14f2922d6a397e12620cb187d1ce50c568b4a8e48caf8b99b64bcc2af210653c2ce639ae0db35c615470db5fcaf88f1565d8a4b520d72ecbfa3e24627654ca3ad2b185f8d69ae568578db1ae9585d8a532aa896a0a3ade2aea496a47c525515f42fc2fd2d1ce99826cbb10635c959852666a85da6a7b834c9d93f10252c205511665a8174b71561ec3c9ad1265a45293b08a18c4599310234cad9814f45c85f97617e6d85aa923549a862cd72a256c578bf13b195544a392d1694f41ccb112d6fc2dd6b36227a5acb188527e2d5790b110a1dc3f8ad2a22cc9695e2d251d8747c2dcbb2926186552d1f439d331514bcf3)
(br 143
(k 9 27 0x598851d64ec2766391651c31caf0549ee378759562b411a529e60c09e6a99774d4588a384d56b16e459820ca9e6b99b529252caf99a04aaa6458a796e50c43855a8e3cc9797e28e50cb687b2ee2cc2c675a764ac56875a5e3cd870798f710a334b6866d3d5cc22d5f296b5af21766a85cca51924ecd719628e698cf1ce19cab10a5ac5b87329e25c4788b0b21d41aea9852a5e62c524e712b57cb588f2ec58d472ee18e39cd51621ee1ce4f42992b29e6398732a15cc597728e2c493182292668be95a16639cbf15e254a68b30712bc5d8a92d259cb19a325e17eb5ada2eebe8d509fa7a5f57930a56c17eb4a8e32aa886a9531ce9a8b6a9230e9d9e62c654cca9512765dcb498b2be6785d9a65a8418f30753acb68b72de55c6b822c4a9ce2d4c99a561c2c52d1693242e42bcb11dc32a2cc578a49e66d4d28b52552b08b33432cb49a50fa23c9696f2be3254b0958cd12e738b51662bc9314b25616a3b97626a25652c468bb6145a9a60b92eccf16f08b16d2d43b8d31ce5898515624c5988d2963346b8cf1922e4bf16f17626a4e8b12b413a7388d19a4b4478750f32fc5d8af12d2b4274cb29230a758cf214a782bceb354c3)
(br 154
(k 7 31 0x1790b3ad2619ce2bcc19730e755c638d31962cc55cdb1793dc59c568f32e6a98bf1ae4ec679ce2aeb9983326116bb89316718f55d8b17326c5a56f1472ce58d7f0e72ae5a9230b3a467b8d31e624659aba28e7587b85a8d72d2194e75342d25ccbf5ac55d3f4f4af95b2fa5443e933)
(br 149
(k 9 28 0x16e618e90c335c408b30ee28c5c8c919a31c17e738e9172324639431461f4890a09ce30cb18b71665bc931a63023024a9d60bf1264a9731723244d8b314627413a4a9ae1ae698739d69996b18153c5db2a2da12617e578811d62745985b4952e6638639720ee2bcbb192ca8ae8a096b28659cb78529e6ca9472d29e86454d2a250caeafa2ba25ea09ce7b824c3cca50b7266738811861ce4e8d09723245d8a184e9ce30cc714f3a5952141523ac748bb2fc6394b28234cb794f2be2cc6b996266a48a49331ae27e4bd732fa504654cb1412bc9e9b61520951fc5789d27e7396f057d5d39cbf1662ce58cb99ee07d126ae96f1664fcf317329459caf9475ac14b58d5d316674b58b315e5dd2f1a627e3dcd70ca1813dd4f08525e58cc08d71ee5f430caf0ca5ccdb6141ee6d81dc5b4f755cbf18e1eebb8b1a8651c6985bcdb15e614d70c717630c5485b8af08b152574d4ada1ac638870e25f8b918b26c1ada512f35c4cd4739c15e4cca98c32de4fc9787515a28c5289d16635d7717d544699d218f39c2ccf718735c3dd4328258ca3a921ee574af95753cb50a6862caf574b7aee4fc999512922ceb195713f35cb58c309d4bc658d30ae96b2bc59d6f12f28e6b857b164cc4ccbf3dc5dc579e61493dd4f0d72ccd5)
(k 9 28 0xb68b18d729e51ca487715a4fcb525e33cae857d7728e1b62958927e1b6979790a55745748d0bb30d850d70d736c6188d19e52c6484094a5f496b4a14a6585a9a6147654c288b34a57416a42976324e712d2ba30ca096d3ac254618a52f25f4a4ace15736c9d8cd11a2b45987512a176294b996d2d65bcab8de5dc589670a39ae1ae18ea18de0de5f8ab0bf48c3555310236c36cb31415ac2dd673dc26c36cd711e5acae8b31965fccf27e0a192a5f8cd13a1571aaa38d7276378a38d51461946787118262c4e9962ec649ce0d717652b4a07b36cb69732ae58c2e66b96d25a24d951d25dc4d8e70d736cae9732924ec559692ae24cbb89b2954115d6142826ba862fcb38274d71d623c32ccf34a6144997714a50ca792a5ac598ad1730a507f2bc49877106a78579660ab2ba5289d2925e4336b986aaeeab9692daa082ccd72543256b0254d515353d47176324bf06d94a569ee1ae9f9161aa39c5046a9ae59cc296b27e7982acd716234c638cf27e33433824c6a8c727ea18cd29234cd28ea2e459862c9d3cc648ad17636ca798619e2045b8ca9b6294a18398cf2543886b9722c44986b8a4a8e53c57893065294bf0a308139c588930d61c4a18af17e3a86b8bf0a524c6798e0691022a4d720c14739cd74fc51cd315a06b9ce174952765245d8831b6798a18f30cf0ea6b8c71a620c5d8ad29e4fc8f02049d0972ecd71a659c639661472a6294639ae34c5993f0b32bc4194f2766a86b86b9062fc568b328659cb59471415a45b44ec5768420cd514f5dc5cd630932765cd8b13b106166499b629e58d491670d55cd850b328e59cc7a462fe54c0b26d8f335c569471aa5252d07527659ce70389362ac6d8b92bcf72d53d0c59d6286748ad17659cab8b51ae4bd5b)))))))),
(br 99
(br 183
(br 133
(br 131
(k 7 20 0x22eab8aba866343b893a466654124e192919131265645f94d29628d550acaae1dccd98d17228cbf94d24ec58a19054bc3246bb4a282b882d4c59231365c54125eb1830cc92ae52c5286324a1d449a3e14357cc498136247c5a43b986654c39711a52e2aa9252a21635256b2462c61bc6194924e5c451a822924da5623e694c594d2825e45a9152569f8498a324a5c448d6324e44c8f93f22e534cb)
(br 137
(k 8 32 0x6892515717e7b92723e45c1566ba7633c651a2494c891f2fa2fcb596d2c6554ad95714713a939990f22e659c5f96b14647c9195502b1a2185312e444813a6b8569685a8ea2765b4929925e44ec5188aa8e1e4449712d659c919552aea88bc8a8b72494aea86ba8688c592d0ac5aa7e26c5cd2b2960a532c9d9551310fe224a195519c50d2d2b61969f89d99e276344b38a32864549299252c938a194755c8f84993f3ac196295a125a3249fa560ce1a14ed570be52c8b8872aa1fc55d2b24e62c2d53117e50cd71044ec1591526593b1929296951c6791f14724a8b9792b648c4952d12d146a594d0b94fc4954309896932c9d92b2b61d49f92713b3dc678c923e4b4d11432464b45988ba761fca591f55c571731a22e44d98617e12635d570d732c9692727e45cdb)
(br 143
(k 8 19 0x4942d435cb30c90d6a197e274ab86b8bf19315b2cd2529a55c9f8ee2fa564eb163286449830318932251725a50cc59314944a89d22e1ce4986b0b51dcc19575ac1dca598540c176d085593a634a89792ae324448a8a4a3ad730be9ae9584a88d17d2745c8c12b229ab588f1d6618554a4927494ac844a764c4a692b08a4fccb0478cb2764fc969591553ac449792a4618929512f22148293e1764e83392a13a3a83a96a1965986485599619c9692f2fcd1)
(br 146
(k 9 23 0x286a197ea396b2c659d7522e56c2fc7725e2145d52d0a39632a4cb1410cb0ac2cd594ec1dc4ecab95b0cf50d750fe4485458517e6b89b0d74ac3c94b0bf1ee56c3244d9ae25c2fceb0e72ac618bb93125e58cc595b27649ca30f7112958529963922ea8a952192678822e628e658c29ae126d18bf0d758c58c5d94628e9586b9862a2a586581aae6614ae92b1a24b54357c3dc758a1ae655cc48c92ee504ac8a3a964bc6787724e1669d9171430eead85c8c2a766b8c99732a2958a3827d7316654979159544282bca86334cb0eb30c5715706ba5e50c9d9ee0c2528308851542e48125613e28da11860aa5642eceb17219c7b905256b185d4396642d4750754b46081657728630498aa20b954496963151304184678ea11a6189218228c548b92b64bc9397319e126758a18a91843f85d54158c8b91211225e5c87f15630c598cb2c65d4a8875344342554a5aa2414b98d10ca5ac8b927276224678eb189634be851ab22b6a092b32549)
(k 9 27 0x13e1d426c1d4979270dc26dbf0de5a8b685b4e72d49f92f24e2bab9873b5e66427d1525a5f84bcafabad182064f96ac384b4bf51c51cb18db2925cc1364f87b61c650524bf2d56b1960cb2ce548a4872564274790a91643a92303922a60c3f87b15657c2f8735cc32d2d13f4ec5c94b1433ac32d0319e24697865a4e2aa24c918f72ccd10bb1b624ca387724e618818aea92ad83256d2d2524af9812fa4ec528c92aca098b24657c6d8795741dc9306f17c968a494151c454c113b55c1e44a8b483308e4d8590f72a49196a1823dc548a09921fc499660a38fa304b998d2da5f4af92f282a492d15121cbf09da829f8c59492762fc9f95749c2244c49da8e2749f99624632cb98a4ac659c5a89d2760392fc6b2b61cc1264f9361fc1bd030c92ac24cb30f755c2da4d9632ae5dc9d8bf4bc3dc499432464b4caa7e2c640d5f0cb49cd10f714609f24c6b1821dc3d87f2ae2cc9f9271034bcb895f2e40fa24c3f8bb16a819a72ae26c5c86489f24655c11cb493613a598950f22e52f0a0ad69394327e61a5613a25e5a8028c35ccc389317257c3dc6f32e49c328bf19613b50464c6142fcc95748aa861e4398b32ae1661cca09520fa9383886f13e214c30a9282608da89d16613a49cc32762946555116962451d872821645496a32a2ae4bcc32e52b103175196a3af26b917)))))
(br 129
(br 103
(k 8 22 0x13d13e564a695f2462aa6d9472924ec49c6b2fe2ac2629193516a2e48f53c2e51731666c448ab0d657cbb0559872ae63caf8e74f4cc8d128e29ebb94950cbb2aa2d2a189f22e5fc4f55b35a112738689661e40d2c49412d453c2499756453cb93364192f097897ac6a18b488f51cc495926a45c6184194e11e2865d95b2965446185da76286c3a9e2764f99b3d40bb2cc9d89194ea79492fe1ac5595f25e3b89d8ab146544a596b26250ca684c53b332a39270c34d4b1852cb52622a4a19271762ac518db27d130a18baa9e9d9a315628e539ab30e62c53d4b37e29e618599ea554cd891a5e56c89ace2ce4d4234b3156648a6841a862d4ab9270de45cb399b22624ea495b29e0ab55428c2946b0a936ca78752960ea4547b2ba52449caeace56cc91552d5411554f42ac0de4e91714a6497f2f22d45ca6a2823258913530d07)
(br 138
(br 78
(k 7 20 0x18948d4725e29e9d99731614151cbba8628259851d3d66cad8be95516a898918344a951c748b512653c61a561233a451989282344618af0e945c958ea18951c8993b2f23449a94f5fc4ad1f0b51865048b84d547276a78a0a8612b4bc8293547c51d1327c1d49595941c23c5993539c2e42e53507b13d27c5c912204b88cf89322e548a0aaa1d44c50515529e749ae1864d4a394f12b41430d131434ec47ce91ce28e9188fa2e32230cab917504c9)
(k 9 29 0x11222e39952126518311662ac5cc5cc9794719c2a5231ae2aca700dc0dc8319211a49952338549ae14e5c85c9861721e8b3156218d105399251c8991f1ea4d418979174224748ea09d95951cb39992f21d42a8ce3a4bf8c31660c44093513e35c950cd29c29d071964ac689130be276a784493e57c438538d647c6b8851ce45c34429c36ca1a5eaa89ea2e4ec565411471ce48d4f12f59ca907b09e17c6889b0fa4bc479660c912a3a43588510235c5991f29c8b8ea19a6186192f20e47caf88722e10a688618fa1062f8b32ce5c8cec389192f26a504558a90553247f0cd12f15520a468a3a4611f325710e64f44294e5e408d4ec9e93529c519720a719a469660fe2ae48ca72e235c3a9051f425e48c8d186378ab1431664f54105d0ea214d10ab0613a4955445a824c690852822ac4d91f1a225491868a7a39c4bd172241bc5386b25e14ead95f2b227aa084508506a6885f2ce05d2146691210e3b8d294f14e3f9521a238826c3d8db334428ea0953443d9070c621c3a8710de35c7394628220a50555123324ac866aa20c92822a86230e988668c92565fca192323e2aa838e753c4c4a090a29e45c53aba2aa1bc7123425647cc911e344c307508324c1d47f09b1446888f0ee564b509318b23443897a4635c45c9f2e4af06595e11241c4088f28e11a548de11a3a8468d61143b87d1232821bca32560ee4f45193613d10caa94b32a4bc7a9312864ac115471175043591327c20428c890d25e453cc911727ca08578d61d22244692aae866c3e90528239c9788d28cda8632f20a38b25cc8388d13e408955642489e95e1a44d9861125583e8931865c89e83507d2e4b50409861865dc9312f276c594115529e35c7b14745c30cb906516a4f85cd1725620461a7a1125582bd2b2da53d2329cc1))
(br 143
(k 7 18 0x4ac1724f8ab89f09d2ec648d730ca18a74d4448cd9a2234c48ac9a24e98d2f24d44a85d8ea26a13a6489530c62c3fa0e1764785d94a16a23c9f0731a213e274ac8a49a2102989351ea6190715e538398aa9d64481eaa58b5176b187d10e4acb5841ca71123344a8af0dc6481385d11e254468e63ac834bc5cd4f0cd1574f42d2aa9712b2a58b913d23430c5f14b62462461a9e56c4f59313d2b2a4856da92e24d4659590492e52d15b5f517)
(br 93
(k 9 28 0x24e7a91736c5197f25a27c4d98f1962b6cd8ab12748cc99352e63353d2ce26a6353125611e11e9e8f51d24ec9589313e66c5581face22ebf859abe26c4f4cb1272142787f25ab181bc752763384ea864bc1861933122fa824ed2b02e5748b9792ea28648cba89f1d210c1bc6729c4b4a1afe0be16cba91725a658b99361232e64ea5e25a17c7f12323c50c26c9f25e57c47ac607f4ac29d2f29226213d6ac75a82a18a199666d6704b4591d223c49a824ec918c3047a463d4e5861a763acbf8e1ad6246658c9a8625a30c7f5d41961065188d48cc997f2862b89194113c5d57703317514626daf27c3d4b994336d4f51c1ec3d49a95545ca7943035a7a2768b8a1a8e256a785f0fea087487b0c45c8af99b5dc45cab8ce13a23ccd8b50fe29c4d98612b30d7335c3a42cc2d4e90d21aca492728e2245c8a090645c6195f19a9e92f0fe738a19412e62869892316b28e1d452923195504d795f2ae4ecb997d4ac4ecf52b62766b8a39311ea968958c2a46564a493b53c4ad3d1410831bce754445c274bab362aab992b28626a9388bac62e6a88d70a35dc4f5af15d2ad13)
(k 9 32 0xa888d0a38ce0de2548329216b524bc8930c27a89594a0e241cb55040835059337e6b45c8674d441c5a86736c51c959861b61c46089f0921a47a9350b52bc4a8a516616661883a9234475167362286a091329e9d8df82f82193e1fc1791e5ac32c6b14f3a43a4750e92cc51d3b2b641d1709d94b2be64d172da644a88891715e4a486d83d96a30cab907256c48294378652a4aa88395e2cc5184796a30d4106f16aa683aa6a6b849cd7041a9e1464d8ab1231466d8eb0835ac59ca0861a46958a09ae33a4ac9385932c5aca7afea386d8498db35c7b047a4e2ac3d8b32fe32c6b89325a4aca494b5545cc418ab08348c9da6a25604da9e6b9352c69d9236b449c26295a8e1ae53cca97935a574b19832fa55465afe26a58c9689b0ce1ecae9692626dcd0883316564a6ae624e6d9af14752c9f051cc12fe9d96b2e2664be9552e64ac9194955c091aaa9592d2ea3d5a934612b4ec6d8ce6145259d1ae52c749352f26bd77093a5620cb99414142ac358630b62a44d89f106256a497f11e5e46d8e92b249cb1a5e2825ccc293b1854ac478b90a796950451d6b0f663c554529b6334b38a0aae2822744aba21ae5ca7a4bc4d531296a18c78a7b12ad8bf9c53ae524468933125c453c53c633663accb0b22bc0cc672b2b99a32ae26c3a88351c1ae32d4719a6d836d4770c03332cab8db106a3a4e106b58a3a7628e6acb5a9611e68ca595548c504b308325a55cbf88d2e648cc796b56c5256325e8b8a089d8cb2f2534be95d30a5fca09351ae282a1a8e56c30d5520a4bc4ed490c4a7635c979ad28256d2b5442d23a8a929252c468b92fe2469594d3128394e1411d453cb589b2e659c4198129a55c6b98f2ea45c938672fe5646d895a86aa9350ca086529920e92d4548670eb1bcc48b92922ac51d3b0fe0de4f84fa2e30ce7)))))
(br 131
(k 9 27 0x1631828b9931465445043d4a4906a193f1494bcb989a8578aa99e57c5551f0f23d4b99491722e2978db50c3245553d534ac84ea2e6183d4cf25e4949f83ca6a47cb9a7226a0254a74d4408b930c25ea5861a7e192d2861a6a4f5170c32bea686195622e4f58947c2bd413ac274186c3a72164c493f10a5cc6494d2c6898418a5a3e658312ad8b929c558ac86d8c916a19c51a824f42bc4e99f4e44094b0558af5548d139624cf0619792ea6755b58c59ccb25e5cd230504504db50c36d172e21fca69634f4b992f226494ac9ae0af29c7a94916e14e9788916b1b648c65973292634ce985141554979a1274689252fa55d2b0cb11733c2bd2341425e1d463d4131266cbfb162d64e55719e6fc9e9a516e5c4ac85ba2e2da0d7274ae861a2e2d44bd393d4b88ad94355c50cc119a2ae6487aad660455d350ee27e659b61b649c9fa0a20cc9172674928392ba544ac93516e5cc4bd1f3b25fc398648b724c829bf34a23eb88ada7232ceb0c5971554a897d2d65749e98119624caba5618689a2a14660cada82204be9050c61c9a52ce2929f87aac61d6ac8adabe24c5758b1774f43ad4d19e27eb586da9e2923d5430774d42ac141344af4ac1d87b26a0f629c3e95f63c5a89b2d636d2301dc4692b2ad232da494a493d2be2bea194f2b2ab8a1a3e09caae9194f44cf7)
(br 137
(k 9 27 0x22e1d60eb24c831964ac5f8ab13628c5a93e16a2e64f97613b2ed7708f14320c274a32566184191a13e564a69512aa344a79968f93f17e1bc3a87f0cb2ec51d7711f19c50cc30cb0fc274a32ae2b811e6ba2e49ca795719611a8f846ad627a4d4c30ac55c9c91f3120d745cbb046a3eb588205932d2305a55d2866198132a3d4659a32f21869295513b5646894f24e2349191f2d68a8cf03ea9e05f4ecd115625a929170bb09b17e5a8851122ba64cb195b2ae1af0eaba97653442824d173d45faee36e3d5350a9172c586485a9264180de49b1223c2c85f1ae2fc4387513a4a8eb09d96b0664d4b517e4fcab1a42a51f049a764d4528bb1d632e5186891716cbb83e95615620c4d96a50c1069d93d2ae5a4aa8aca5a50cbb88522e2242546b89315c958eb1bc0b69d93528624c4d88b906678aaad628e5f93e25655c55d3b14650c45caa8bb2565c448c8711733c558560fab583e93b24a2466257311753c1511f2765cc5595d14650c411230ab27a544aa8bb29eb996951c48d952fa22e2769197312a61c11ca9156308aea9a2fc24627ab9a763ac6f17312b4ec5195734445c9e83388b91e5453b13b4aca688ba9e13b55cd114f28c3453109dafaa195520c3445646893948c565253023d4b495523ed091a7b82aa8b95d10a17ca90a93046497d2a22ac6687509fa7648ca794d22e2fc9696a22e5287a8aea7648c48c61aae1bcad83d49d0974ec9ca2e1eab186b8c94b450d272ec45ca38449525e4ae96b19a1dc5a8a526a26c5589f33cdb)
(br 139
(k 9 27 0x13e0baa3e9d97913e1fccc9761866487a85391f1362bc3d4bb30ec7ae6498b515e4d45c8c925a9e8218bb172319770af2cc1767a93522a4e4ac8c916a2e44f51f05e26cc34ec9787335c2ea60cc9976b5816620c4f4c325e6b93906b9868fa76748a48890bb35d63052d4f3245da4608f53c39c4f996aa85393d24624ca396b0de57c579791d25cc9f92f0be27c3597f15b554f70bc9550fe64ca595b4f4cf029d4915e68ca0a8e2943996d0bb56c9182dc7a8b56244ec6ba820eacd8ad8d764c29c5a87b19630429c750be2dc8309b19329cb586b1aebb84ec3893a3049c8b716a334c30e62e60a94ec930f530c578ada4632a668b70d72d5151231ae1ac4185c52d0e22255b0fe5da7a13b53cf71230ce1ec9c85a9065549786b0e66784b55b29eb19b6029cc311a224833361724d8418e661c6797f12e2cd3b0c1196739a32e6928738cd9255ccaf8c7a7e49c9789ca76276b189d89dac61ee6492f14aa484e89d96329c9f11509f274cb05244356c4bcf72ec30c4f84f89aa72d78acae613ebf95504e186648a512658c1769d864b4a5ac439712aa57c30d5b0b31865cd3f0d10ca224cb15529257d3d10c0c12cc430832252f0929752cc6087314a24c4a8a726a27e53d391394ec2ccbb18d04d195630c922432423cb90f64bc831742aa9f9892965b43d8d19834f46152f3265cd9547c19652432d3b2829e8a796b494b1a8e04795e39c4a96b196a793909b196aa8bb48ceb)
(k 9 33 0x1761870308faae8549a25c52b15b5e41a261c4ea56b38539d625ec798115e2daa08b986ba5e0eead95127e5e4b5aaa1a24789596608d055aba2dc759471a297854a82959792ce5454918902b4ac4f9492fc0b9b42958c25e4269514942b29289d32a68cc18b330e5e45fa3e1b64ec75a9e7b895a96256658c3061a7673848ceb49c059a5e4ecc90c939cb88a1aaa7589b1461751925cca195f4f52304d9862465393125e55c7a94b51c47c919553045acab94b2760e748d470a79ce8f8a72b623ea19964e42dc2864f4b693a9d98b17d47c93a5624652c65a7e27613a939b668a72a18a72ce276a797d262574aa93d2b223e928b71ce1bc8289b1965049184accb12b50c608b724a2725395711e4bcb5a8e4fc5a891a4e2826d87314657830ca095f16a55c5556b27252d3d2fe27c5592f1ea4c4928ce35c1591126d92315e4e4aba5e1b6aa96717e24c688b31871231b6ae89d02ad3b20cb586d9265a8b99d668c5995517d50c9f8c3a721462cc28d3b344545954ac5a4b58538651a20c52316650c9fa7a2729a8988ab98b2aa5cd5d1a22bc4acb34142869d92b30655caa8872f21f48299b25e2dc2acb547c4154f09ea762fa57cab49448cc08932763d54112339cf74543449294b24e53c538bb1b66792d))))))
(br 197
(br 133
(br 100
(k 9 25 0xc34bc4282e4c335c4bcf72fe39c5f9270f70f7214a894724eae8498f728c29d3f0bf0f627c5252f34457c979272daa082fd15304151504959265c4b39270479ee9d88b99e4fc0ee24ca718209a448a18a628c6e4a522eaf8ae96324e3aca52ee33cad9b95d49596b34a344af93f5243dd230478c20a5184bf182544b392b39c1d424ca70e750451aaa17630429ca51723452d047976524b393b0ee1e4558b31822e4274d713e61a7a0a70f610a4996b11e3aca50ea256828be92d27a23cc310525a68a3e1594fc5f854a5a49cab82b93e09345c448a3141214a512d09755d550ac94a4f51f0d730e61a260850855046092b55c294bf047a8256cc094e12661855d411dc30a3355947c2aa47ca091755cb8a7a2829392325e28d0715f2e6694b396b2e2624c898d2ea4b455c8fa7a2a2958ab93b574828b19515542aaaba5e2ae3449593d31a544d59892e25ac839731ce4b54115919e5d4a88b325e5048993b1cecf84ec9323e5dc5587396641c978cf10723eb1897ae614e214db14612e96867a26c386d895ac64f5490a0ac6524898b32e639c60a4e05747c9e8a1a922864d83b96657456c9320e39c47d273ad25)
(br 107
(k 9 31 0x11711f51c26c810fe2864f8d31492ac28653b0e141184539174f48936268c9787712e4ac10d5d1412ac4b59519561ccc8711815e45050708544ca5042a9211e4997e0a50b48fa25a5383e5e4ae949224388a08ee12d5908914936c2fc9310223eac8539960852251308540c4b4970e234c5915d0b259857d172c659c979572a25c4be90527653457c3f9a528ec395513b5645f95d1e41643c95127a4b4a087115692845c7912e5249788f0932fc4e87710a0a42046908a5641264e9564a8494ab25e0ce278811261262cc4d89531e14a938fe27a8f855887126ae82d95f27c4bc9287f0ab44c968929ee1cc818932140faaf827a929265351f0fe4bc7b97522a254a718f2be59c9d92f2262f29291e0615d4b989520604f4956314e24a7b89d0cc20e24e50d251026595d14e1749717923e5f840c5b23e61c9792535e1274f55f14141c5fa2e548a38db12623c3c98f2b65d48a9432262545253d0795645987113641cc30929510f645cbf95522a1dc4490712b2865288b92b14c9309323e5cc938f72ec24c9d0bb23c27a498a195110a1f493abebc82b24991f4944789d29a438b98479254f49587730c4ac2952520e9789587127649ca197f10e17c4e9662fc5549586514e4943d93e5c84553d20a4ac9784487d2065c92719626c1d52509f1365485489e91227c978791864a840c1fd3d57cb307d25a5f88188136cc112f16927ca883ca3e5e4c483cab212e27d2511f0f2898959365fc0feb4a0e0751a445c8114d1e4204c108151d3d0a51494f49396922641c4d91e13d5245245923e5f8278bf12a17e8f8a713e25c2048f15f0f22cc8194329247d2d2a413a4b86190e1ee23c4e9761cc23ca90bb1ee428528f611e25cbf12b27c40cb32e4b5)
(br 93
(k 9 25 0x2240c2af8770a4a4a3e96717e0cca90ea2ad631511d640c8b8ab294495990a316340c9d8cd1142a46918622647c6d96a47d735cc8f9525fc47ccf33e6ac32ca193125e4ac3babe11c1f4ab11f2fc61836d6317e5a8a18bf23e2cc8b92539c105494beac65a44096729a5049d8753424555912f163524598592067581d4b511314e44b320a6504618b514e45c89815136624988db3343aca08b527a4ac9d95719e32cb89031560b5494e72d230c22481852a5e2ac7388508a30c8d544670cf17d0ea2346712624a6585490a2c6448afa8e3accc93b2a223e32c2350327666854a4e6885f89b14e0ce529590933447592719a14a40d511491a22486217e40c47c598a722650c4957312e2fca38429ce0fe27c4b88f10e44c9d8730fa5aaa245c9397228e1362cc49a5633c33ce7061a928f8b5853a56cc8659552868b85396a25647c7116b1732062aca1a922948a8b52766c4939951431c5310db2ae8988992f56417352481892688af90312623c4ad2f23e44c8b86bccb23ecd8a09ce23e559522064bc40d311d639c51d171474ac899724e8528a39672be758972ae23e738a316644c9593b09330c27cb514336c5ac57cb51a25dca0a0620644d170eb0ea45c6d89894a5f8528b514e4944d8bf16697a5a26223c5252f2560eebf84799e2ac15165547256294bf0a3a569d851d2b59c0b52e4ae97950ca68ab312524b385fa5619e9d8a51a29e823c97a864ec2da2e11716cbf96728655c558bf44cf7)
(br 79
(k 9 26 0x14324e44c27e89aae30c698c3ae62e49692f2062862868391324c41c9f93d2262fd1717310707cb389b0a32fc238e70a92ac698499b630c40c558b511f34cae8449ce10224d071571124b4db16d505694ac2345448297224aaa8750791464a83e8d21724e84eb0220a818b490a27e6d861855a063dc5f8d313f36c4d9892f220657c7906941cb519a0f74942ce4fd3d2d44e8acb1a414a95c41ee4fd6b24e5d4828c31555049d895a4a5644ad2f2f245c4793119659c8fa920a34b4499250292b25545aa8628624cd11af64c2d43dd2d2ba698658a19ce4c49782db0e59c9b12d2fc2566984788940c40ca30d150c4f4449ce2064d8549932fd950ae9252045f92b2ac2fca192b36c282658732ae838ae93124a5c49394327a4aca693b22e196528bf1265ac6da26bfa92d4aba334688b522e2564c52f2e25e44147514924cc78c2ab25f45253f0755d45f5410a71ce4b4818c3172524524754f432c5249ea3e4ad2514159c3043a8d10751649e82fc751a44f4b914959c4f4daa4a0ea6682a1a24f5130afb26334978afa566dca195d2ce44d510655432b2494852ba1cc518cb24e4fc126659412fc27e6585224a8985fae624a97a0e049a5683866a7e17e9392f0e640c968d336d6315508d16aac83cafe28c9e95d1364ac312ae8609464485284b91212a519550f40952147934411289a4e1a615d2fc55ab224829c42912c085a8d22562149d17f146234959811a21241a48513a146938aea9a156828538810fe52a9214e02b1b639c8919cc487f1562045a8c30926684b8c32e44944954109e5748b865a2624a2d865aae1469589289899657cdb16a29c36c5385b0fe4d829d5f16a26c7b92614125a9295514618c349051262d4971133ac274e72a547)
(br 149
(k 9 26 0x1dcbf9523f88d09b17c3586893a41c3a91f1a630c124a484686190a348a924e5383a8f60fe1a69f9662ac23e5487b92d10a2346922a544698548f25f84990706b39c2f8d30931cc818c31661ec5f972041d3f26c24cbf0e640c618db12c6982596617c2fc3c8752065285ca3e1524a8ab0f41cc5f88a94e26c558950e72a49292d20620a8f9820d127e30c4b24a5041e49f95f2765a82597e47c558e2025a7617caa9494fcb18cd2ba6042782597e5049287724e40c839462921dc348cd8b312c51821c2d8961f94720e0966d9231562fc8fa5e146214668929824481e436c891265548194e2ac0246904994e4a8ae905504618829821128a844a4a0692acc08710fa0e4448a31862cc918bf344224528db10230c5999a15d34a5256915d4f49292f27e3348a9510e65a8a387d1ee28e5387b9414fc2fcd124a27655d2f0d115f5050313f41c8f83dc7393b4f48f92f0e65a952339a91262146089290e1146d92d2a4618d10e216a4085253d624494a492f0a647c3e8b52942a49e8d10ba1c424d150942c6a694132a4144a9152da5c4dc8cd0e2344608c30e424c52b6a0931b61145a92d0e6624a91821c4408871341265a8d227a10ada8f22faa88a884992516ab5853a7a1265494718d27a51873a462be8a96d29217e103214a724a2d4438a95f429a9e951294b91632a24f4750518aaa06295510ea3348a895282cc86d8930a928c494c10a92342a4950a7664668d122459)
(k 8 24 0xaa91f3349e94e23c1ce4492f6241dc9310e4144084990a0d24a84948934444cb51862aca194a504518950be94aae92d2765447b92f0d23449f8c3262a48279133045249d0b50a32251504f0bf2147915524a27e8997f0852921acbf25e126a193b063246e18ab90e2864d93109885b32ca704b36e334a31232e64bc5fa2a13124a6593b28617cab049a8273839c9317e29c558432ce21c3184f3865ccaba3e548a893d1731591e49e8e72aea3851d5927640cb4a8605f94a275470d2898ac89d2f26881e4a716a8f81e459aaa4681e49d2546683c8a730413d10a23c51955286495471b6539132d2344894f46d9310d34fc688951362147b9731d639c5f83084913652846a861268289e9462fe9385a89d22e5e4a0943092aa86054724a2ba6095b23e41481ac626259a923a8bc89fad2838b9))))))
(br 138
(br 100
(k 9 31 0x10329d1725e51c9d840ca750c3d877057a2e4792b12b0ee7b83f8af25659ca7874a061b624d0722414329d3d29e4ac8b0db2fc45c9590a246688838a32464f440d2b2e420e81849a7e22c7b9670b928ca7845a56214810b989e9b67b8a8a065d84ec578bb24e1ec3b9b628c95a4a11740d1f10317228c3d8f723e494d70af206738a3826cb914124c9c93527a578bb12e7585fa260f71234ac9295924e14e818eb23489875a8214c689660c64ac8b9071ce5044688989714e26c8b11349445cdb30419408a4285d24e15eba8a0a7e22c5051305d23e9d9350eb1ec44c539ee0ba60912334ab02e8d126c4989191e2aa4ac9e9412349282eb2228c26c518eb2143dc6a441764574ac9251ce4f4a099d2da645c108d1ee51c738410a226c3286926a2ac519590445f47b93d2e25b4c4842ab220eae8ab95e28c938b21353dc8112e09336c918f722639ca08d10411a53f0650691749a95d2b228640cce90729d7508d102608818eb1ce044c888189b1663ad1712522e40ca589e8d22c8348a66695214322e838832964ac9a8b312b39c8288b27651c11a499470ae564af95b2862e523057a063f8609ae13641cdb0b911e7584697644c40c8998117651853956618ac897840d0745c43b521ec9383da8622c50cf71072acb38bb24622e75859d0353c7385447bb523ac73a563824ac5190608230c3d8f72da4ec738eb1568f828ca728223e3d82221430c9d91e14e1774bc8f96d2be818eb08339c47820a4614629c8b1351dc1ee9ea76092a0b2208232247a2612b30c5d8eb15e22e81882a3e4bc30d070c329c29ca30eb1ecb90caa862462aa81a2e47c758b8a9e4ac29d071ce44ce90db13b40c9586329e21c738eb13b06740c5d8aa9d23051714144c8903ad352fe4ac429472728f9551474f49f92722e504898cf11f12f40c30d3522e23c7b88509e44d073449d)
(br 107
(k 9 30 0x2e4a19552ce1fc5791f2564149c93a624698cb2b25047a8891b62549284e88135e40cba8833125044a8cb09d34ca70c62fc274af45c6242e4c30e232d470ba18632c5c8972ae0d28f92520a4ac9f8bf166254870bb4bc30d070bb14e144518b328e564408ea49c2e4f70db286558504c31b640c3a8811762cc30d3b09d22c2795d0b923c51c9524a47cc48bf44c50c36c818d22cc6594710709340c3ea8247c9592709344c27e4e9561035dc4fd3b26a2ac8f90210323e2acab90724caf0693dc1026da5e54852d1f2ce604a882cc8f95152cacb2a56c9d8430ee2ac518af11761c30c5387715e4bc5d9721864a84eaae1a67b85da4e0b32752b1ec2cc6584994622e818f510329c9288b95e282ab89aa3e49c28c36ca915e838f725e4ac25e5ca0a0a91a4154c30935049585f37a29eaf91f25e1ec7b9271b62bd3b30445c2043d9b621c36d071ee1a68f849d3b4bc2ad2b08740c21c8f88112e3a4819132823a841ce905d136348839ea11619c850e914426c8f2062066095909d2761844792b28e5c83395613a4a84e9762041d45930cb5)
(br 93
(k 8 24 0x2d4e72263ac046a765495550cb98bf1662e6758cf12f0e66d8b995628c1a466ca924c336548a71461c43e95b1124bc439a22768989d91f25644c539727b8cb12f2761243a8e72a20f442a06ac91f15659c57d4f2e64149888ba7251c47c829ee0a7aaa9894328e5052f12f3a4234cb11f39c55caaa560afa728f9551b614f40d31282204448e928e39c95b321ee8981567ba7628c6199919e44ced8cb5a43a45caa21cea588b89e89aa864ac988a3a968f94109323e47873873a3ea89131d27593a13a28c5c91322e36d271ab2a244ccd)
(br 149
(k 7 23 0xc31065cc5988b2861ec518a70a740caa943103544a78832be39d6b296978bf27e1861035ac9ca5e8f8aea4e1162e451a8e17e47c930a93ac47cd315744c5ad0713b2aa55c579b629e156a38b318657c8f92714f3ac4e5030b339d0505f9030fa2ac519d2344a18b91525cc9d9812da1775549fa72206af82bcf757523)
(k 9 30 0x3a45f4618449070813a52f40c234a9061a0e0bf55ca192f0c11751715e4c4db0db1dc29cab0ac8ea6784bcdb18652d3f19625e174eb04b2e44bc7593f1a67b83ac679069387487539c1d5130a78cf27e57cbb9b90921643489515629c5795d1a230ca08a94f4cc8b92fa4bcac91348c4bc54a0a023ca936c4b8c315652c2acd30c328d131362bc36c61a2e0ea5394f0ab11222c4989513621ca78af1466586da5e22e938658c339c26cb923e1a223e2bca193125e3dc898ce39c3a4ab24e2a4eb075a2e3047b93b0a948c5187aa5e33c2fce711f0a93accb11734c33c2fe6da8234d130a93442965496a0eb234ab88f14624cb90db1ce172759861866245f8cb23e29c57847c8d1867592f1ce74906a382bcab8f51d4499052b22a45ad310eb49c2d4e711244d690b515e22e6d91329e5645fa0e11336c8b11a2bc29c5199a3a88992a1b65492f0b53d445c4ea7615e9191f0a30a708f2a4db3dc44c619a20a33dc328b52961ec579172e42e6919661172d42d4538db15e2cc36d3b0d148c1a4f71d4234b934c22624c5187136ccb0851872a4919051466641cc498db0d225c4287d136166468274cf29c24c5792a48c10c598af30c518ea15e5ca060818e224c3d8cf14e2e4b50459b6428f712a1e87b832c592bc4bd1f2060b26894b1a60f4eb15619e50c4985d28e1a45187d07ba2e758ab0cb4942467b8f62866889796a504505130d330c1528b8c315628c978989ee2fcdb19a2fe1668b94f23e3ac8b20c27a2bd1719634c22ca5a0e1cc2c8a317e2cc41cb90d347c1ee4ea2619e5aca391f25e45c918cb09d3dcd110725e48c9d8cf0593dc950f713b48c44cdb36e53ca585b13b274b48af30e548ac92330266455c8f92f146564a78b9b3250c8293b36248c9d14b0ab47c89943276126988d99a248c82b0e17269a0620e276a599a0932e4eb19d39)))))
(br 129
(br 115
(k 6 20 0xbb27616633c5da2e5442756329a59c555230a1976298aa9862469587f4f445c5da921529a92b2469e96910a1fc1fc4794a2bc668c108f2d44acc919e19e619590bb525410b51369887d)
(br 143
(k 8 21 0x66bc96b0951acad8af19235cc31a620c27430c9f3ac3ac6b8c21724487595729c3ac5d85a9392fe50cad96b0ee1cc6988330eafb3632c254618af8f511250c7d2ac29c4a8558449764f99e0bc95652cb51a20a1abe4e85a9525cc224ab13e5d85594a1a2648b58d14ac1922ec9689f20eb19b30ab52c3a92b2d653895844956578538ab256294258750b533c730439a24b4eb09513e1760a64793a2967a84f99a3446085aa5626a649869785d8a7152254ba85394a1d48d12f12b29c2d6958c287d4bc2ed351ae1764798613e67895898a5e689274145d44f55f1855244f4b493953c186a79755cc828648af96b17d2d1050be64c6b05f2e24b54b2b627a2be5d897ac635c64852a724142ecb986b2d29a8b195f64c58d572b63a827c46abe52cc29752b65a4a49591a632d4306713558ccd020ed693e66cc498d4e46894915730cba95b5f517)
(k 9 29 0x2b653c58d3115657cb98a194f09192f2f23a86917253c54aaa20e4f8449564ec172a88978979062a4af9051564e97667814e1029785341c544af176678b922e30c4189b0fa2cc969492766485049a8831761ac599552d65dccf2be5fc8299315e5247a9572764c4a1a7213b44cab9ae1354bc535493a4504af94d276194be8931ea2952b05c4a5a9e27cc38a305218461ad257cd704f9aec699b2da14f25a4fafe5ac35cb32269d9632ce5548383a53b0a7a76a08ab14154466867b361ae4ecd0935172554bf94d2d62ac6150c9c8b5a563444e4618aaa9e5cc6592b48c2e2a781d57335cb697f2d6282a198715e176ad9572be14f35c6997f3ae52cab9874ec0926b93b1765d4c99572742eca79572fe6792313b0cb2b6ab95d19e2b6a59bf246cd82f2ba8749823a8951a250c5c8a92d6aa829c9f2e614f27c968975c4c38832ae14127c41aaa33c918ab98952c52d5f1571fc5f15d2e652cab94931257c2ea5da8248c8d15f16b53c73caf28648c46a7213e66a2e9e8898c90ab11a1ae5382751737e2ac9d8a327c5544f8ea0ab2d59b0b92765248b99e282958dea7216945c791233453d09daea4149196b2fa5749597f19258d8913b13d57c4ed230cb2ac6495e11acc81d4b392b27427d3b0a74d49185391e2bc469820678b193aa09ad37e272af99b19a9e8a0a46414beaf213e33c2c61d49f37e5f4504cf10a4e89e96b4eccc9050fe5d8afaee4bd27)))
(br 131
(k 8 30 0x22e1d427c9327258c1367a86d8af9133d49f24e6788b99227a2aa5dd432729e97f2a249450d3f15552c3e96b2b2ab8a324e538a0a9a24e3b85055b13e428544c322e579731710a51891ec618cf08b27d392b6324b594d2a25fd1f11f3125dca08549ea047c2950c558a32c64e9410e657435986534428772262bcd706723e9787a8a716d18697a5614b2e61529a96736e26a3998933626aad92713d4e4bf8acac613ea68b4a5e11a19cd31931394d54312f18655a3e554959413ac4ac978eb2728289a83d4c18d315628cad8734d43b8852c653495847ae66d8c9892a569787595e33c899ee19345c2acd7146534b19512e62828982964f8a709619d3d2b65cd3520a658678f722e4bcaf9430cb49cc99870c48c94f4b589e98664c7b95f604958a1ae652d23)
(br 130
(k 7 22 0xa48870f623c619632d632c9782ac30cbb2ae554ae9252822cd2b39c4949c95d28e4fc518b31a62e57751c8b14f39c2a55d13b2bc09c1f94e27c13a3ea5e14e51db504d4952b1595441ec9789348c2544acd309548c549a27b8958648a90a7274459ee2eca88bf18223c6593136cbc847cbb14ea588fab614f39d2719e11f31a6b95b15b3ac494648a93dc4edb519e1ee51cdb04da8230a939392924bca7af22764e8d117e48d17)
(br 139
(br 123
(k 8 23 0x30e2ec2b8d32be58c5391f1d62eead8b31ce2c656d235ccab9471a62bca487b1ce26caf8eb18953c495630932fc6255b0b8a7a5989e95548d811a644c4595b166204e793f2fe5dd7d2aa5a447d5f1815cc4e49b28e1396052350c15e6246255b14a312649bf16ac09550f55dcdb1394bc4ec8f95729e33e55ca7a865549f9630bb494c395f2e61366996b11f3ac1ea419b648c23e5789b0919924e8a50f52cc7485d8612d475096a4634c9d8db0e72ec8b66c24a7a92d1263065b53b11627c50c8f9a62924b434d6b3ac4ec5f0eb29e2d4e915b2cc47cbf08d0bf0eb20c9f1356b42fc5d9731a63ad7744c24ca192d48c7d0419b64e4b98918f50a72eca4a866242865d9254ec5552f1ce14a5f8e907b47c4d49f8cf2765ac9197325a898898bf27c4d49c93f28e5cc9693d0e644c919d60a52fc608b334c49)
(br 143
(k 8 27 0x17e62450c9d94e618a596a2245f8af14a32cdf834d3d15e6949f9752fa5ccb1b364b44ed3513b1a62d4bf8bf14a6fc6b4cb4e44ec5d4d362424ca195210630c9e99b312898a189fb12ad9ae14a468a4a5e1267396b05d47a9ae6196b08623c3391311332c9697631230d5706b1851632b2929750a74d44bd5b20c3989694726a2549c8ad95e11e4f93f27a618ac89294b4e45cd692925b4ba8acb2a176ad85c8c14b439ca594928e9e92630e52cb897f19630eb585314b51ccd95b25e528a59890f62bc274b934c26acd9ad3124f5133ac52ccf)
(k 9 29 0x6493b11e684cd8af51c6b9831822d416a7a86725a5d8538f528e3a83488d1524fc3f97725e1ec358af08329c3393a6d8d10a713e75850cdb0cf29e4fc51d4b0b661c57ab628e7593616a2c65497e1ea53cab93f11e24c58cc39550a09eaa194b14155c4fa8e2b6668951a22e4608a195e0665faf22863ad730a19ae3ac668b508f2961aead8cd1923ac4f8cf2ec6889530c3acb304f84f9ea21c468529b62fc5799b0c6a3883166274cb0a3ab6224b189d2861945a8bf09d8a956c65825ca397329d430cf1d622caf17e36a5a873186304db1667492302d4cf3d49c8d10972fc598c324661c9694b27e27c51d3b1963acb9a260d74945a94318936c29c9d1a22fc899a639c2943382bcd31062a4609ae1ae3d89693e0d752ca09430e655cb595b11a3346899628208f32c9f0e656caa9d6196624bca462965241656b2aa55ca18468929c81ecd72cc4ecb914b1392922245dca935cb58b89d634432cc109f2e41a48d246d68504a915e4fcbb851c23d3b326548b508d2aa5385495e6d8418549264b4eb0eb15544c9d9571264f86588d2cc36caaa460c220c4992d15e6981a64f9ae2e26d9894e41664981f9b64e4348f525c9d06b0c144cab94327614a29e50cd688328229419c74926539131826d8bf11327c599921551725749ca9e1d63a89b17526a2046089b35c6689d92a2925a8a194f2cc36d1315727c35cf515e6185d4ad91e10c5286b2264b413aa5993356334eb24e28644c8b0831522cc5c8a52ea30c9687f2266b88997e5d8918bb12623c3f82753b50c5f9ce123296539491ea2ec52c930db14e4187f12a61c698a1a722465989f0bb30c4ed1333d3d)))
(k 8 26 0x7a8930f50a897e458a52a23243d45aa4e3445fc9d14617c2a44e91ea3849a96a097611e13e6b9865ac35c23cbb2e69d89d94134c34d3f1510ea324a688513b2243b834834cb54ec9895526a214324ab0b52ec518a951c4eca0a7a2829387a93f24c6899e1a64fd2313f17696835c9d1a24fc929961722ecb593b24eb3837e036a08532ec6099623cad93f2467585a85aa7e5fc4795d19e27c0ae4f9ea494ab85a4cf1bf2d62249f09f15c9186795624a9fa767b81a69aa8e63c528a910e24c4ec6193e49c2ad6317632c27d4b0d762427cf706993e6889d96311ac195714727633c548a5534968c3ad603f5ac659433ad1f)))))))
(br 211
(br 133
(br 100
(k 9 24 0xee4ec5992715d02da7652849a2e2cc274c335c2cc6bb5e1b635cbf0f71b76545988a97e33c9f97130aa18a19812c656c5d9a52d659c59c5d8c32b6ba8a911711468a5a24e1d6499955542cc8b858d672fc2cc454c122ce70bf0b350c4f97e2a55d0f729c22c7f35e13ebf8538850e62cd2f27e17e4fc24c42abea08a086a13b2beae8b315f5aca386455f5049f89214e524a307d10a6d840cb930c39c40d870a32864bc5988d5046d85198622a548ba1773dc3d93b2be4bc82927344274454a70fa60a56060877256499ae1fc5f8958bf29645c17e47ab65fcb3ac62962a24f56322a4acab95f5cc2e47b25e28617ea39762ac4bccf16349c2ec6b9862ea758e70e72ae1d649966928524d705f3ac3b88f1561ae538c093f2765986ba0613a3042093d30c4ecd124e13b35ca8a0a24e92a3e23e4949396717e58c479571ee21455cdb25616b52d2d1572d6a88a312d48c3dc55d4716649c3122c8892fe49c8f5045d53f11727e678ba88f4ed131412ea614929551955dc6d80503e126c087727e13f0e4b1a9227ed28929634f4504a316d27e61cb1a5e23e758ba95d28229258c852d6938a0a2648d07)
(br 84
(k 9 27 0x8f58c2795f25e2825f91512329c2f83f95614e5188708a9969d94b13140c40d1f0499b6574a084ed3f2c61669792714139d5f0db0a74fc5702053b4bca085e41c4145289fad6505490bba5e58d2516a0b34bc4f0871962ac938b31fc2ac518b329213f48c5991a5f8818b31ce5c89fa862d63451f0624cb27aaf8f70e72e432d070a311424c928b536c2d5491652b04957120e3e88618c2b8850898d62d8371172743f99639ca58a19d613b2042592b1b63d86d8e60c614d0e44087b1f43995622e8184291320e5185c8630e644c7389d20610749517143112aa8a30a42e4930bf1265a82ea5594951c7587b10a57c4ac930e652c33c5b20e688ca94714b40c16ccb1b62fca727c13a57c6d9254ac524aaa8e5d4a591716b47c2752704ea92a1893ad22aa36d1316a1b64bca38a516a4ec479432965a48b91368424a2ac5aac62743f9554f451c51d251ce4bc8fa5a1172749292b4542c6338eb32659c818e725e47c2faf22be48c6792f16627c214bf1262ac4ace73dcbb02943ea823192b2624b4428318b1956928d08e62ae0c6929b647c28ea0a262fa10e529661b61fc4fa2e0bb45c40a062820fe2241dc6508f45c199312ba25407c8f97f26241c4495d22a2544e91732c6115625c4f9261034acba8631664c41989727a2742051513d08a5f4a68ca23e4a94e09790e214bb12f2ac6d8a70a525c36c9f2d4d7)
(br 92
(k 9 21 0x39839a5e1862a297a061667b86989d2063f87b8be49c12ce70e71a69f8518a51ee5f852c73039a3e7591508649c4b88b87b40c51833c2f1d64acc327c06b27c4782a34c6782b0cf15d132aa9295114958cb69272965a4a6840a7a1ee23c690e71fc3449d19e13e4bc8b8a891e52503103186344bc9171ce49451d2717e8f88f8bf22c52c605472866644f45729a4acdc895a924ed2d0bf19e23c428a51468997609ea3e5452b22a3ac9397722652c50c97ae62865256312e48d070a389f097b2a5296a14a2cc6984292e27481b4222425c4290329c50c9290201f90a5e42e94e5dc9311f2ea4953b0bf05d4f496a2e14d27664cbb8f72f21ec9314a55c9792512e2fc4fb6e2ea4bc8b8572866184b87713a13a9e8b1a2e2924491e09634c528850c3a3e4ac9303094a23c5a97d0e22763c91512b2152524e4bc5f4730928f724c4e85296a4bcb309316624e8f84f8a511223c8b1a65cc8190207124c2e89716a29c3b89f30d5f0c31634948b92f41cd7)
(br 164
(k 9 29 0x24a1ea7a6948f8bcafa4483116a528150890b424c5e4be93d116448ba1344f4494a523e5d4028212d64c4b6aa208f14645cb69756245d4b492b24a0f6329831ce0a735c8b224544291d42f22148908b16a5b5511444f58d05d166674b68852ba1d4be86a0896242d4b5aa2504bc8752545f48d0812a213d276a8881aea2ae51d41294494190d711241cd31ee4fc35ca892521423c290938bb5f45f4d70e417d5d46994a41c5186a24a57cb98bb17514e6bac62ba14e224d70ea214618a31561749517d24a23e448b1a829588182ed1f2565049287f5f45591a308c48b9827a82ba84fa0e50c9584a9790955f58509e9021a85f4b51272252511a30a8f9820d747c9e92b2744aca092529649cb19b92f24c45f9a531a1755504ead63045a97534a0b24fc9396328e28eb38d74f49d86b9866346355d5340612fe6995113a5dc4ad851a552c9394a58caa846982d089e9270ee1555f4c08855ac4ac5d8391474f54116b12a4485f469943342304a089330a4ea2e0b4ae9a52f224e5f85383e93a724d094312a13abe8408ca2d63d89ea0e27a5f8ba8932fa5545598512abc8838bf214b512b1ae184aa8971761343e8cb11e634448ba0ee14e3a89f06a1f45f8608ca2ac2e9a512a468d212b08927c9390318628c5583d0ba4a89d1662ec13e5a8c335a174be88511a2cc4e8ea494d10a6a7a5045f830a4a1026b87718241c32c53a5609d2da5a4b595129445dad0b2624a6812aba1022a8aeaeac288189d14a4f895aaa07d1d4608bf30a1946904f5752ec2fd6324a304698970a38d32ba5287729caa8528e64486d8529762fc85042a566185d843a8e68820eba865a4a274a50aa14a4289f1821a461813aaa344ab0214611ae529271564c4aa8c31a25744c525694491411632764c46906930c27d172ba4945ccaeaa20a72746192a14a8389793f2fc2ed7913134505)
(br 180
(k 9 26 0x26228e12a695312aeaf8c4ae62a2d0868a0a1ae3b896b0a5c4b183b9a15541a22ba2608b062528daae2614a69890931342d52d1463453d1270570d72d5031861d45f8a311a12727cd125a5540e26b88228e30c5193b13e4b46712744c35c975d42d45ac5a95d11a988c336c47d070268db32aa58d720e28c2cd270ee32c738618d12149693a14a27a554a72d625a3a8206538ae429150a544cae89ea8210a5acae94113aaf8aa9a222a4f5750cd1568384f84294e4a91208389a5a8f25343893e0c40a8544b52621c87d0ba2344e83d09f1d48284c47912d2d4811051044b5950a68f2415630329031e46b90519c2d4db12d12d2257514120a1f45589d30a2498216a14e2d49d84f9a28f85a88908f1dc6897616a6088f8ab14e59c9797e57c23e4e8c30c129c4a9791a20ea5a85a8ba0954ec659132f249a7a12e29c5ccb536c2da53ab62c61a22d54717621427cc111336c1e84f88f93aaa8af93d1d42745a97d32a4bd1550c4ec51c22c5719658d3d22611625c4497627a6d85aa7e6684f91304b8ea1846997e1860ce34cb519e5385f91a13e16a338c32745584e8720ee4089789697e6da620c0a7a4fa0e15629c51c4f4a72d44284791f25447c7107712a1c44e902224be855a0e1b69888f92625a254bf35c69)
(k 8 26 0xa0abe4f4bf9254944989f24e3e8cf27e25a978a313d61c40ccb1676bc3588191e5288a98256c505130a541c4f4ab96d47c27d17141674454d1092a3e41ccd11f15635c9515f1272a2a389e9461dc599732c649cbf9031ce47ca533a12727cc109f25c5186595644c8913d0a52ba5f8c3166988b994727a5a827cbf6344f45f95720a614659130ee2cc4b8a35c4224538c31961dc598ab12615d10a40d5f30254451d172949794135c30447cd714e28c6692f2462d5071130b550ca093d55413d51cbb9513425b48994a5d8ba8a1abe2ba4293f2ae49c2d53d2aa44ca082b33a334951312da574838cd1462cc558bb28244c9e9a2bc84984a96a0a3a6235c979415e49e8cf1b62046694e13d29c8d1854ac5349d186256554bb17919a274970d12ac69))))))
(br 138
(br 131
(k 7 20 0x2b23ac748db03a9d61350a43d45d1d6a58819b60e636d3f14b4f5391a11352825653950c19e60d4144cb58ab075414659030d630d1720a33c47ccb1462acb385596744c938db2be4fc40cb9a5e26a5ac8ba864f81cd17156494ad9410a09d63065792511e5546195b4bc938b6a864fc50d1311f4f440cdb20a64845d0314336c56c8b9bf302a09270db28697869a0a2bc45ccb2266b8ae9513025f45b8cb12f4e4a193d2d624d2b)
(br 109
(k 7 20 0x7a8a597f1ee5acab93f25e34c39a2e3b20f652d952b251ca717635c978d33368b88750c1ab2bcab94e9184f93f12355d1317d143574aa853a0a52c29d2318657d2b04ea5e48c770c11772bcaa8c4a8e57c2bd2f2621dc7a9052462ac4f92b2fc48c89a4e27657c9192f15649c4bcaf2262fceb055d176243d89f32c65c51c9da865e4b58af97d2da5ccac8f52964155b0fe48c6583d94b11a604a18cb18667c9a9772b28b8cf2264bd03)
(br 87
(k 7 22 0x25e3da86989474ecbf897ae266c648ada3e8185b0a33dc5f89d94322caa88f8772ac27419c4ea8e25e48ca38890ee2fc2a4b332419c649412862cd0304689514e548b94e42743b8890d62dc9186717ecd9d61722aa4e9a628640c618d327c1ac8b8c91464944592f1ee47cd712355c0d13ac9f20629c558b724656cab9964fc45d27)
(br 175
(k 8 29 0x13b4ac2e67384e9726189d9a24d45989509f39c17cab0b3272b58a909da724aca747c4ec853accf88fa0a3d45189a88fa764c45c45f31e28c47d732ba2767a95511f4143b8e717e7b84f53b48c64cb98bea865546252326a2fc5187711e3d5472ae1ee9f8cf095aba1eaa787a8a594347c50d3509d11250cba9923452f0a79434d57908fa5e4d4cf13b4f44e49ea460fe4bce740c20630ca7a76414aa9792622568f88b14e2ac979ae2b634ca38d713950d2517925e4e4648a72aa30c7392517e4fd4111f0954ec958c12b633c5194724635d27)
(br 186
(k 9 33 0x13d14f27a8194108f33c5ace714634d4f27a704ae95931232cbb9412ce1cc618a325e34c739574ec3ac8192f4c453cb317e17345c8f95b3d44f4346819671462ecaba7621c5592f35c2e5252aa4fc13a75a4e23e2aaad9ee15b2a4448a7a8e9189f84e9d64ecc9051d412ee4e8a093b3dc678548c25ac19c8b1892549f8751412d647c5f97926a5dcc106935c53cc30f717e33c9f8c33242a4649a211f4ec6b9232e5130e724a40c28c4f88d14e15920477304b486489f07735cb91132fc1765c9d61ce0e840c9f08d172538609561026b85c9a632c758ca11a7a84fc9dad614e44d690eb2063a54f0a735cc48a799227a44cc31132a24bcf5089ad2a080a5691231a649c9f8b311a39ce945c1c4b58872463243e8e722e30ca08750a22055927413a4f83d0b245ca09550ba19cc4875155324d111f24e53c978a7a2e0f747ceb14628e8987baba1d6aa8b49595049f89891f39c505232a41506089d2ee2dca88b3504bc8b48f730e60c5996d2aa688a72ba282a787f17f4fcab83dd132e21ecab95516e2cc538d347c35cc30d32aa35d5b20a1469788f8eb24a53c9f95745c19675a462ae35cc911333c4f48f8a31722aca89672ee15945d3514f44c51c3d9574ec2e6a797628e3f8b9a5e32467865a46818818cb23e494e715c35c2765054f22632c4f49aa3e3250317e28e9792727e28e2fc2ed1f3dc44ca79992b291855d2355427414e6253b26a8f9310cb2dc688a91664bc47d551472546489797e75860849a3e2a4928a31ea40c4a8bf39c41)
(k 9 27 0x12a758a90d330c438b71663dc414e716a8f8cf28644c5f8a1a464d42fc5d91719ebb88f830d1f45cbf9ae0a8a568193b23e30aac8a3aaa2567392712b4c48b85197e2566b9251ea9780caa5a2e0c3ad28f9252fa9d9772fe2967396712f34c35cbf17613b51c97a5625e39c3b94717e5fcb38a313b12f51d2b3dc3dc9d91755c47c5dceb49c1a68b8d11ea1dcab8f725e196598fe27632c9e8931ce918cf18715757451d3b2d24e4bc95926a48c738c11ea45c51c9a93b11a50c91a7a81847d3b1ae33c9aa261ce2568f8cb17627ca78b914e2cc5552b2ce3397110a3245d89715213b47ca08a5a2e4ac9793a256ae8499ce4e4eb0e73054f1265fc9a9412ee1bc3f86593e1dc5f8871564bc5d8a32ce4acd713b19635c95aa255c678618a796627c61c6b2ce5fccd95b3065dc47ccf0fe19e9191311f1dc7388f89f1769784bd6d4ac48c27d4f1a22accb13513e5049d9ae818759232763d45195d16939cbb95719e938a1827d1f4ec959472262fc679231ce7bb6e2b93f))))))
(br 129
(br 143
(k 8 22 0x14e344619952f228ea193532666cba8cd94f5cc29c5590619a5a830d73292544bb0a3b2a53cb9a56978932d61064ac4d45d8ea1763e82e4528ab1f5510a91724ac358a51242d4cd0ab3d423c891ae32c30c186a5a9e5e45d96b28e4f4658eb1ae5393e13e312564492ae50cb88bb3364bc25a4fa960f6ad8a59861874f45a4eb2b24d45a52d2fe3526b89aab626a648969763a8cd45c6d42d6ab95b4d4a69591bf29cc69511514c4c48c30753443b92b5f42722957312f5a45a53d11752c5d4f513d2d657c3a959334a88c2afa4685c86492b29c5788733656c324c30ab3445b49317615f525811516542ed790d15644c4cf147262b58a397d49c53d3514f45d05)
(br 103
(k 8 18 0x50cb684702ad475042d51314359c830ee15ea7983131286286334548892ee6d91713e53830aa194127d07135324324b30c314729e08351d435047390525e48c5997608f5048b95f0ee1ec9c9831b611ea794b2622cc83a9220e45c45c2d51308f2ec20d071133254113549c504a5a4620ea88a099a226b38bb95d30a5d4a68c927249d4909ca9e988a3a0aad8176a18b3152a0aea614a89672be30aa18a929aad9bb25a176918919632be9c848d6311751c9ca9622650c839562962868b9ce31252c919b629e5fca89232b64c4598b922e5c429dbf08f39c125474d53d)
(k 9 31 0x1524d4558505892923a4bc8db26a378ad84fada5cd170838de35cad8db2461822cc748b953c2111716753d710691d23a8a18e920eb5866d4720e48c5054f1476244a8db1661b62e4d72922043496a16a5c4e71490d72e4599860d208353ca19071964f8c48c22acb389daa22357f0a0a8e1d44a8b52fe30c598a3a466888ba7236ca195b16a6945c94930a29ee19a126a75ca5a764e4bc9732e25ac1b6a782bd5b2fe2348315b32650d732d615e9c8972ae8b8ab24609f41d6319a59c23c14a479b63ac30ca30ce26265861b3a196b387d0d61966b96b1a32b62d46b8c34ec4ed491311b6cf8b39955fc5585ac6253b4f4558c310a4f83a86b1564d52f1b514f4bd43060941186ba92f30a2d49a84193e27aa184f47529a6045589d12a4bc893a434c186215731ae5a49d9b6304a583f2ae5aca088bab61ac338c9996292be8ab2ce7aa8e29e5cc4f45295929a5f45c9ae20ca496320a4d458d2f2ee5fc4f49f18550cb8907544a709f2825ccb88a7af25443a89d9864e5130a08d114e4e9af1272aecf8af94f0a7246418a0a92a3898a0a2be8392f2729589a99227614306748c95a9e66d4712b11c51c6b12332c598b984395b5051314f5fc51c53d630ceab824d470fc1780d2a3ac62144b8a32ee2be4e8a704f1ec57c672fe13553cdb03593a619051726b83a54712713a618a190e0ba99b51cada8217261a2610e53d350a3abe6d90514716a9186dafe478a38a08baa46a796b2ee50c48d5b2c68b811ea38ce45c7f08f09596724645d4715612647a8208153c7b14154450d9b2fe2b6bb8478b90b92d4749869684e441a7a2e44499f31e27a2792b0d613b4f55f1861f4e704e9962143a47d17219623c8908f4b423cb517d0ea7a8a0aa230c17847a7629c282a3a564147393e0a696d282b399f2765dcbf9433062be359392e6959a51515249a8a79062cc829754bcbb)))
(br 131
(k 8 26 0x57ca08a714a2a45c84fafe5c42c9673121526b8af1925349c8c78b884e8ea45c57d3d26a29444c9f3d4286698a0a2636c4f94d22e60539192678a88d0a7aa48a4a563ac09f44c9d0c61cca487f2b624c41967256659731895548b97529a1accf97f2ce6249c9832965b4ad9d627216aaa8d713e2bc5c5434bc4bcab25630e618a596b4fc5545554b2fe63c5b8cf292544b398929a4acafa7a22e52ccb24e8f818695a3e49cba9692ba544a793f2ee5649a9412722bc519792c636c75a0a0c94f458d5b1a666c6582ca7223c5f9932be4ac9794b2e6918a08a0ae24144ad6b1392865244596b16e5348286956c34d3523e25e758ad9432bc256b58db2b24d45195f1aedf93d17744c2724bc9e97516a4d454ab65acaf9431a636c8992b48cf7)
(br 130
(k 7 29 0x30c22d6b2da9589f1064e4ae9ce344a093f24a56c6d9572c628cbc8d31ae48c5cc758979a651c518bf16658c649252825552f0ea192a49471576bcbf8a916e5ac4bc9d1491fc598930ab2fc634e713b47c9fa5654417ead99726a63cc098d2a25ac9f93b48cbc84c4a71ae6d9ee13b39c2ed2b49c678b994f15e39c398c32c62cc25ea79351862ec7393f47c47cf70bb34436ccf17e48d17)
(br 139
(k 9 27 0x4ec30d4f1491251eaad8c493a19c3d86da5a11e35d3b15b50453c23cd730c4b52f13e5d8b30bb32c53d231493a464c5d8af27e4bcd188f18644c5989d3ac14ea78bca8e44c5d9a1192a79551125c453c931552ec52875af26d9391131265e49f0aa97928ea79ea50c554a58759d22cca19492ae6586548f29e48c6257163c48ca09772e6574ab8752864ec3f94949c4ecab9392966bca198f61c23c60cd58c132cba94914f4ec44d7f25a18627ccfb0e2cc56cb98fe6b84eca713e35c458cd32e14ea19270e6578ab86da965f853d5b34648ca19571ea44c9c89f17e226658b34fd3d1711712ec498aaa8655c27d4b0fe2969f8bf39c1262862b6a7ac60dc28ea789613a938348862862f86b0e611e2351336c5785795748c5c89518614b48cb31a2678658529d62fc899a62962b21975b46249792d1662255918932ca392552c29461b3e27aaa8b898714b5559b2261a15a4929792e244cca97d64c34d7f35c53ce719e2929f86481cae630e9e8a5a722e6bf8a7af234aaa8a597f5c42764faea4fc51caf3ac2fe5c4eb28e4fcd093b28633c579495ac296c79490a59ceb5976046ab2759731a22dc3acc325a4d47a9130f62fc6794356c2755747c20c2bc9e8290833d45294725a10cdb0e63ac7484197347c47cbf93f28e20c93049a3e7388f89325a5dc759a60eb47cb315d1af56cb998f48c2d6a195b24a5fc8f97e0bb17e4189508d47c0cc9186b2cc50ccf1a611e7593f1571572ec9f2d623e5545ad4727e64cb189ea6a2ae4ec4a93f5057544cf7)
(k 8 25 0xa09d62d4ab89f51c50c55c8f93e534d79952f211a5f8919475acbf8ab855912564f52722a4c78b9aae1269595b1d6a392d1575dc0556b1572ce9da820baa8261c8f96b2fc3597f1061512fcab24a17c438b72762089d9414fcf724e246282a38d332c6182824e98621c2829d861a7a4f92b17e5dcd70baa8e167504bb2ee2b6a78ab27e49cd099e13a4ec679251ae6d80bb51cf52eea09231ae49c6593b1b6196a789ea7e47c6cc4f49524a5c4558c1286196b58d71ea4b4bb93b27e2d420cba91f3dc4ecd319e17649c528bf0fa5f4658d725a08a679b64f828e9293e35cc195b1473dc1d58768535)))))))
(br 158
(k 0 0 0x0)
(br 204
(br 138
(br 100
(k 8 28 0xa09392bc4f94126a50c2e450d352564e88116e758bf14e20e3a4ab0a39864ad2711f4fc4bca09173dc30ca308d15e598a78a726a1668b88b24a5d4a09270c33025049391750cbb19e11a11a26c978b74ace70531514acc11430554d44bd17055126ba8759ce1d69393f146448959ae0929350723dd432bc959b62ee256a192f19e36c9f9272ea4d4ac94122e918aa9072b22b29292f24e4fd0b03a48f8f75cccf9931024fd472ce4ac9394308a3449189191f30d131590b69752fa57ca3a86aa9811ce45c04547d593025d4555b122e56c68a9e6546552311729e09d1055920a51cb8a722a250cb4822ab230c614690ea9a85ca2619122656d072462d2a199d0ea33a604898e728e48c56d4f2746b8b350503)
(br 92
(k 8 25 0x41c23e95a5e33c0e4498cf24ea18759ee2d68b830d35694438758c31022d4468852ee6046792720a45cbb013cc30c34bc5b9d63dc3ac9324e4149f8a363c20e959ae26a2869785b5592a261cdc99347c4098335a97874a6a28d4f13941c4bc9b097ad24e4aa8af08759c679511269889a95f5f42b26191756c47d0512f2ee2d427c618a3a0a1c4be95b4c52b40c2da9585aa7245d2314f2a248c9f93115b4e4ac8b725659caaa262e6262342a89812ea2fe9299f17ea3898a2645caf90724e4fd0b1432724acf5)
(br 116
(k 7 25 0x8b91741c938cb1d624d5513f1ce9191308d30216a2aa8b88d4e4b88d21552d49397551cc49950b50b51c5311312aa2484fd552624bc24a9e14f2aa50d2f5a41d52514324644ca39311135a4caa6a17127c4fc690ee654899231643829c8a7a6a51c51103204448d4aa22622ee9a8a38cb2ce4bd1f12b41c7b895a4e48c51c5a89f2468996d30423448ca1947206c3891b2649c44d3f112544cd)
(br 68
(k 7 27 0x2749d27d4125e5a5551ce15675897a3e13e1e8aa8b22aa3388ba7e4d42748181ea6d8d314c3048750cd714363447cc48ea0db27c5595b08b20c6b91f3122fd1309f2268585a48ba3e39cc490b282a3853d0714e42ca08f52345fcaca4a2826682bc5393a5e42e87509d3d44688999a47c950a728e554d10ab48c2065549d2822267a9271ce22e758899a242c919252ec4bc939772be6252b)
(k 9 35 0x8b8d12822b29a868a8e13a3e95b24a094aa9c107a0653911316b04d4cf2828184d43944c838e2072ad92b2460e23b81c9ce9c8b6b562d6ca8af90221639d512d417d09d3446b8db20e22c928e20047381907a9c9466341ea27edc92a2da4fc7524a1ea408738b51dc255c1304214388c107d10a1148b95b116494aa8194e42045d31a0482264f9172b629c6189306a12c4a96a12a344538e7216678810b55e49192b20a654518556041d52707a92720a6353130a4e5890859232548b99524a6e47baea5a4246b68f51952faa082eaa0a9e1435a55b13947c4fcdb0aa214758a0a4e39c50456d394bc8b90521648cc6af2226678ea4bc33c855041d4951ee3ac7391f3726848b96d4e491927139414859715545a43789319e2545788207d1dc0eccf1645fcb4a560bca9e9a99531a5c4be9752da272aa8ada7e3d4859231394ada90275555a49a98d27e604504b485aaaa3899551c176a0875a8e6889790232a19d36a69482ad22d2be83eaea59cc68cf097aceca8829a213a2d46198f31a33d4309d49d47029d2f5a47ba9e25ebc93f4c428e16a85a62c48c11a42621ae44c6d92b26239c5da726ac2548399e226ca96a28c0394d4828acafa4c42b6cea8229eaa9c14e4959952744c456517216684a799520a4ad6d0aa1a2c485d90215e609272ea12aa88a213913953c8392b10329c4591716e30c4e4e7098ad25548293f2b28f8679663049d1022824e4959ea272c49c12a20e22c9253220e26889200d2ec32aa394330a4e4504a7aaa1f46934a14f5a4a09552f2b8923322204929510322542c91a2f229eb49352822d49293105956439c8591320e9f88116928644c67895a1615e6d8959d60d281b0e09f1a45509510b09caf24690312a50469072204670bb0d2248839a2544cd)))))
(br 133
(br 68
(k 8 26 0x6785c8a72d225eac895aa210a89b0a5d4bc87510a27cb91762044b851c9d2ac20858c9792768448c8529c2c6539271473454d1271bc4ac6b8cd254344345476d4345750d11d41757916354489aaa042a8e334be97511a1d51f18226d17034a564b442a7e2d66d8558a70d1254959750d11d54906594e256a186b1b62066b88f2ea5e4a494a0c944caf895a86624a696912a5e4605751824b4ce9495042ac0a758c4f89322645c75aaa2a8c105390a4aca50a56945d46509f19a25c95055a82294d741c0ba3284b90717658c6d89329210abe9750971722e9921563985db020ab325270c928c2e48d08391a668518ea14364cc087513e5e425e33c6d96b2c624c65a865d8898b20852fc8f12f334a50a514327c6d8ab1021344b89699223e3b86da8e23450ccd146176658648cd172498399a65389396309750c9592f30525)
(br 58
(k 8 21 0x5a92d1821246689d2c69885aa260b513a98aea28c528b998725e4acc091f2ae48caf96d25a28c52a861a51a4668a314a2753f195544305251035cc5f8ae36c498e72ae326898732462f29286d91f21464d5f1131515cc5fa5a1b657d2b060a62d2847d794fc2b22754725623c5f8a316639d271e42d634a821914acc695512d44c30c5393a214274899a224e9f850d5f10a2fc9293f1668f9920988d25dcc092714abe95117d494545ad20a14a648348c110245c8293a176294492b230249c5192d14a3acac8c150549)
(br 78
(k 8 22 0x186256988772ec388d225a45841c9f61cac9b109388530cd707145c1c4b5026232c538d20d44d838882ca93f08ab492e14e1043788b0712625d859a2e2488f98540c4154105193e68991040cc395f2d64ad3151ca08a19512d622c68a3e44c9f90739233981014e5d96a262828d712b5044145a956186c6883a2e348d114aa483b85d9a22aa176af92f4ac4785d936176598aa88228ea89171555241fc4fb0a186ad84fa7e0652ec47c8550c15d1320e0ca12625ea3a56414a487712f41cd707113e3449f8839ae51c4fd955d435c5d89724e1ae8b93f13e2ae839492625297215f11a1ec3b8a50ca45cac9750415ac9197225693852a5e10a838aaa8214ac88938854fc504baa92206256aa8bb28229c55975344c9)
(k 9 25 0x1ee5d88f14635c85554838b313e12f1e4b518d13122c8391741492841c8524a6486da7e269750b905daf24b4c495929a2692b52412d214b916a494aa9a233409a2d5793045245a4790e24fc5a94a2625d45b4d12541a541039008a4a0f7214a711f22c61972504288248ca0a3ae65b48f9852be23eb1b6e5a42e4c30b9324810a53ac085146db9722864b45d89b20e4c445902234698eb25c05390a5c9ee4148f86796a32c758ab0726886484a25e234c112d1e441ca092a4fc16aa496b2d25c4aa87ba3e5cc839ae4fc495491ce1745989b1465c8a691a10a2e49f2822b2688528429252e44944f2261dc8f8e720a194c904093e324c10971824a8126838aba5644c25c53a3e33c5182b9ce428528d72e2554cb1e41e427c2595f20e5ccb90b594a23436c791ce64841cb504d234c10598f28f8cb08535c494a19020f214a344392547304914714a2ae2b96b26257c4952f12b524b909290a39c898a723e57cc9025c852e4468a515f324829165042e42145922647c678eb0722acd12ed9312f16d29a9580ae5caaa305311854144ad5f1b62d651c478cf294a0a0616a254688324a69712824acc89692f2104289550448d33551))))
(br 123
(k 9 25 0xc925e292295250953442354117217220d791ce34250d1764cc688383449520c6046099247c325171811d46b9121d64ac8992329a4d46889a055855912ad88b9d628c20ead8d653c8913a2e4529771462ac6d88d51c44d8311768428289af2c093f1ce1469784e9072046051f2623025049f923414a88a084fa5e324414c09852865b4689510a32245c94f4ac9887510548c25e829d61d68b89f94744c7391f64c850792f25ac558db1466849a83907d0e222ca7833d552dca18899661e45384a9a20e2518829724e85c8320951e47307a0aa913504b594f27444cd129239c8f889a2e3ac3a90a0ee2e4414d322e25441ceb28653ca393123e4686d8b5a264bc739892627a9251252262269a94725e1268b883b0225e3b8592622bc1d41c9173028288b9ce528685130a0905274ab22e234a48b305c89a414558a53ac6d839325390d109d4ac5351f105324a894f1122e62e6a79472624e49595723e13ad08649a206b274831172e51312b292136758e729e4b52f11736c45c918eb2d65cca48cf1ea47caf87b11a39c9592f1b6a18968b91d24c4a69510692f2a092325639c9791f2d4bb)
(br 143
(k 9 29 0x1171791821764ea6a5243353f03949c4fc2ed5b4b49885ca7213a4a8eb29e2acac88b22e524b1a0e4fc969250893349c9271662ec65a8622e6782ed6927225cbf927156224d716d4ac13a4d4eb53425c8b8ab25669839cc093a828274558f529e564a6a863ac9a8bb5440bb3ac6b87592e2bc749392743b84699a34c5b8399822d44a92719e3a8172274eb2b632c5f8c145c4a8b71562d4a892f19e34d4701acb734c5c8b51ae2cc27cab1355ac6798944c1476fc154b51565cccd85c9ea35c9f0db94e614438b315e182274342538c90ee758b595e3a84e96a0531ac7a93e1d25584e89f1565f4758a7af22e5390648b9274bb0abab641c4f94735cc30a72243244f88316a30cbc8214a711a2541d4b529e1d229c6194919235e20d3928651c5652d2741924e47b3441863d8831fc0a7275a92ac668a784f98f30c5992d1a2a8ad615e2ac89029d6b20c618559a20851f4448d114e209490b92aaba8bc8b39735acb51496ec5cc68b365d82056b1491026183a99214e2cc6998d53c688b51510835a4b9a8e958344838b32746487708e6bc668c10af2e430c3d92e0f64486193e66c2ec831072aceb4bc2e42926193a544cb97303b9869a80ee27d554d5270a751d0509789783acb927cbf95709d2ecad99b4d4a48c114f235a910a2d43124e8e92da4bcb48979662ec27c8914f2d44694914f344750371862d57d1bd1d2336be94950c2b63ac5d9811929a9712dac98be8c6ad66242e5353422e63457916b33d391592925a4d098d3123444488520a658cd45d03)
(br 115
(k 6 24 0x1d253c2946726a4c49c9572ea20c2746f2c629ea883794f30c67976286bc85d9412cc8ba0623c5f8cb20a28e928f5)
(k 9 34 0x4945ccb493925ac4a2e544b3896a5e292bb865a6a25e29eaa9812725f49681f2ae30caf8391962aa95a860ce3ac554a4a064e44950508955c97a8209340cad97922e9182b65ccb38ab2aa9192b2d65fc256249a516a1b6ba8ab066544828cd1a29797d14f4d41657912b24c30d2d1233ac65814d752d259ca685f256334a895725a5f5431592a24b58940d310525173a455d2b27e2acc492f24a6b8a38b992b2ee57cb18aa9123241d4e93125dcac94d12b61551336644af97325a6945aa5e13a938918e92aaba8a88e94d451cd71514145445297d5045b4ba90525a32ca19631ae49c5554152412f4c482972524688892be50449d235e50324a25a8b8659163d40bfae65554126a49ca78eb0a0aea45c1b64b97353c58c4109a92e66c571563124187f17f5450306d89f1363445f94f256a091722c17eaba461d21a4428cd1a265a8e3d496a2622622e2822aa8998929a4e5572463a49884eae611ea487f36c53d2d1173ac6595f20a2929581244d49193a0de688749922e4214b553cb389394324624e95abe13a414959675fc23425a4ea9e33e48d5f13c1d4d08fe3350311354445d2f56cbb20e1ea09a939146ad9064bca48559922b63346493936c4e4d308345d0706493928232ed787725a28c69ab6928545234144bc618ce1d23a9311661590b9554f527232513097a0e4f82d4494a736d470f52ec41c34c688aa97530ab592d2be30d2f1072da5f4a09552ce525630a19ea41c9caf2414938a797948c1b69892760c8b8a38d78db27427c6b12a112518a394a89844cbb2cc14151c9c8b92e22cc9696d29a5fcb5a2641d9b14114129e554b3a26534618a0a8e57c838a7a7222641c41a4e6243d48d0c348c51c619391a23d4b39512ee2cc89a6225a41c9c94d2be53c50d272ce5443b8f64155b113107224389391663d4254d116a1a4ab40ccf))))))
(br 133
(br 131
(k 8 26 0xbf8a5a9228631e498b194b22ebc8c0b2215650cc92aa2eaa4aae14b24cbf15749d410ee24e6595f23e2a2534c48d314630d632f25b450d5514371c518d318668d590cd6e4554a6b562e219a5e55763c33e8f92e11f53469282097544a095964c2ae648ee2ce8a8319962b22aea085aa2e8985b48299f3465ad93392a484f861a3e5ac65a4e9f8aa84f95f27e10ab689fad6a48b687254429aa1ac644c55ca19875dc2aa9fa8227ebf8a497e2d26a5714ac192ac8b52d66e4bb9b530249c4fd85179524b999d24a5746bb4a0bf4ad23)
(br 137
(k 7 18 0x1925a42fc2fd591dc5f96b2aa5c868aae1514c43dd3b2ae505730cf1d64d84fd3b02b55cc915932c3c8c0912ba9c90b4aea22464b12214bc85f8a50bf2cc558bb0bf1642fcc11274fc36e494ab2aa448cd09f2562fe6b9721ee64850d551275e46a55d2d248ca68d4b122aa64b421563245d99e2b81bc4b8a50792d5570a532cdb)
(br 149
(k 8 21 0x554a18286a397e30ca88a3a621a230c39a7e49c27d3b282a482244e951276504ad983524d712759c3445241053b6845aa3e13f5dc938cb2a2dc81ee35cbf24e544b6a9261cab96718658c9db6e15d51c2d5312da23e5445d8e72ae3dc93a761af33ea389f24e2d595093a3e6189db6214950caa9711a69292316d5049f8ae33e5244ec9d11634cb688f90330cbb8a4a4e58c58d511272ba286b4a6229a4ec1ed3106094d2a2aba922aec48ae9552864c4a889d292659ae4288d172274b896d2d25445f893112604a496b2fe28c68992155334d291524e9f827e3bac627e598a4a862a4ab8cb20673abe0ce952448a195709893e1fcd71313dc30d2729c32daf0e21874fc9b13127ebf89f9272fc3dc57d551dcdb)
(k 9 23 0x2fd552fed090aa18d092628660854b1a2b6758a488d52c6ec828e71a216a2946d8a315639cf722c3c82f259d4355cdbb0e1126985654332c50c0caa195b564a4aea2f25ccdbac617f39d5d16314732d2716730e32cb59a31a630cba9632aa2ccb99712ba2b2524e70cb2921d4d757c08f55d41175282a48e72be33c770a191551cce8af9ae2ccbf9631760e2b8855d1550450ccf1b9312da8b8b1a19267da11a51825d4a18d09aea4a760baa8652440d5130e206b18cf96332d471492c650d3f14752c24c65a460cb149495474ec2929f99e24a50c0ea27cbf22a5a87719673891966276182a48baa06206b18cf56c22c5f8772c62cd270bf2e613b2065254714957d4316648ca58b1a4e2f23449d95d24a6584d99e0a497e2daa89270ea1a4b539cbb1471515ccaf830e9da8e5cd972ba11eb3881a9219c3d99f1490a8a0658ccf925292a3a862e6a5858d732be52ca6a4e16a49cbf09b32cd74c44ec5549daea4fcb68a3861d470d14ec928b4ad62b6c4aea14ea5a622ea565432f232427629cb48ee1665f97929645c565252aa2e6939570a3ab22a4a598724a5e4a8b0a2c64ec69903296494c0957344614aa992276448bc98150d5f03453b2a45d465551564564c32ae09ab594309d0c29393f392224b4a9a0bf0531dcb51125cc5fc93af234427cc31b745c1ed2504993a544449792e2aa86898321cab89d97950c64893a7e2b8a39591a652cc184fb0a3246b85fa4e1a69283991213f31aac95f2d65d543035d43495811971a245d3b5251f))))
(br 138
(br 139
(k 8 30 0x143029a8628e579970e620c6187f16e2144e8a6234348cd16a6fcd287f2e2538a0b0629657d6b0a09ea5a47486b85791ea18a0a7e4d55b36c28630ccf8d736c9f9732966953b09b2cc1369c973276818d10a09810e95dc5c85391a2554315764c7a89f1665f83d4d6a8630d6d0f51d22cccf1432066983d49ca863245f8b33dc73835c219262b6818a1b5e27c22c8193627ea584d85227e578a19ea2b6658abb2a34cb5834d4b3024fd2509caae56d3541c56caf8c316632c52c3f8b935c9a93917e27c678e72065b4bb13b1272cceb13f2ae51c9293b2d25d47a8a589cb5a276c48e72ea1867a95527e5e430c6990750d5914365457d3547c55523)
(br 145
(k 6 20 0x15e579432ae7b88f2b244ca09351474ec3dd8f2961ee6d87b889a769f89d91334c4ac8987f2b652c6d9761d2564b693f2f257caa8a72ae6786d8eb32c675031af27e73927)
(k 9 29 0x52c49c7aa860d72ceb4855c892d22dc5187513a648eb20611a9ca8e1ea67a262962aa15eab88f17e23453864b1a2545a86b5574e5431d6296df8b7089b7e40ca1ace286ad97141c1262fc518b719651c6794b44ce685197956c599672ea2bc7aa7e0648ab146b48852aa6245b8cf3223049c97944c598b99b64949f8eb15e7b8bf841a4e47c7594120625640d5f0e94c43dd512f24e49f9ce1572b68393f1963dc598bb1d25c47a93123e57c959522e4296898bc91328e575032ce20e5783b9a23dc336a393920655cad84fb028f8bba7e1d6938226ad95f2ae8f93f0ada7e839811794e42d2bb981192a18648922043a4a19794c41027489530444c3451f2ba52c819270ee5c98615b44c5ccab96950cb392728ea08a58b5a0e2ec669512ae3ac818a708947c988e915256c3d99624e73a6a5b4224c11922bc73a822ec4fcd716659c2bc92ab628e75883a8604493a39d412b62bc6d9ee29c40883a4e2265a850c591ce52d0319a1875049f9525b428638a724c4af91f172ac815e274eb1a68f88f9ea26c658d727e36c7b8a3ab614b494c38b52ee5b4b496b0d347c7b88944c5a49ca5650c3045aaa222627c30d3f1ee5acac8891593d4578cf26a39c5652555c44c47cc31752867597711327c959510f755c6d86d91f4fc36caf0c3256544a593f2ce5dc6d9572e650d5f19e08947c648b539c8b1132e250c36c8998316639c6988b2a25dcada563acb99315742ae8997327ea0868ceb49c2a45c8692da5a44e9352a236ea087baba32c6b90311330c47d4b0cb39c2be8f95d282224eb15f1d63dd2b11f49cbb0ba97647c5593930e254818cf15e34ca093f3453b0a38d14c4af9392ae22c4ac9c9ee41c9f8b5a4e1864e4e71515e42aaa393b57505)))
(br 123
(k 9 34 0xaba76bb9852da5e465c832aa58cb984289f2ec6b9631925549c8d21dc324ab0855656713b5acbf8baa6a1fc5f81767a827c44976ab98d2f20d2ad939504b59a10610bb34427cb51169da8e17527d1f44c3d847ca38a92b2304c3a7635c519432fe1fc5f87b16733c4ec679562264ed5707f19ead8b515c50cb309da3e9f8adabe28e17eab89aa760d25a8a70a0a76ad8aba8619e7493f0f657d2311f27e57ca193b3ac579490a095709d2ed132726844987b2d61412d689a6a3269f84995b2d64e5b71410bb2baa195728e1762244d8a0ab647850d715cc9fa7657c578478d352456c9f94713f2cc4fd133ac2b206647a262ae5f93f2be1ec57a468b83d44d95f0f529c564751d648d1715b4fc45c53a7630a9c8c913e35c3b9b6067a869d93f2ae48ca69411161bc5a87717e51c989671462ace705c8754147a95b28655ca48610d148c4686da7e15e4e89f91228ebf8929ce2d420d4113b47d2b07a8b992b2ec98855a464ec51c9d99e898a192b5749f98f1b657c3d8af09da268f8e7292a88b585c95e256558634bca469c8a094334c4f8b195b31e5b959091aae126b196b2561dcdb2fe272af8bca0a15e928aba7e064b02544b5aae9a85b9132ee2ac679a51722a4af9ea1774aceb0d72b64fcbc9a52ce564a18cf31e57d4913547d07)
(br 143
(k 9 26 0x1031ec4d4cf04ea7215b1769a8b9a723ac56ca49394ec7b45c1ecb713b51c2241a453875a068b89a97634c29ccb17356441cd71561474e4a4a9620e9284394329645867a9a26a5cc5da0a5cc839274d45596d2924c49295927e22c7a8d72962fca896a10345d892562e22ed3b0759352aa21c2995719e50c9da2e6893e1562063ac5acb52a20ae6888b1ae1069d98927c158558828987a9812da214a48bb272272a589cab253420e75a4e4c49284e94b24a20c8b93f41441d2b1352d6a183450344c0832e535292494959022269d8a18f514341c4c52b27644c3b9ae2062cc348d31024fca88b91064ec40cd728652c7a92b0a2524ac89aa2e5a88b9130b541ca58d11764ac8293b33413a5c9171663442e4959d61dc8993b102494c930c45c5d8690654e43f8530b34fc939312a220aaf89da8e276a68ab1494ac554989512b23aca18f527251c648bb1566189d96a4d4e709d04ec9d2f2ac8bc9392d651d632be276ad8b8aaa276a487591255c6049293b50c1fc758832b630c67a268b9272624ac2144a9812926945ac7540c4eda12a25348d)
(k 9 29 0x2b6899bf35e2ac3f9ae52c959491962dcb58d589d2c663c818c345c45d2315b414b38eb33e12740c33963262af89f13b15b32a1eac082255b49c32c9f0db52c4956b2c62e69d8929a61965fa2e59c282748751ae17cdb1966acb590345c4797f2b257c9d8d11563ad4314313e4ecd2aee1894ecb9861a4e988529432ee50523123193504a18d72a29589584193129281a0a28658c32cb885327c5d432ca713616328227cf514e624748bcae62aa6191e59c2755b09f196988a0aa281845c5a9392924945396733e338fe2fe2263348f22c28226ca48811162248f22e3d4559251032d45fca914a6b8c484ea2eaf86b8db15f274504eb4ac40d230528f53124e45c8a32f24c44988f44c24c5c9ae32cbf12325682976a390704ec504b52c649ca58cd1922765c8931462ec68a2628206936aa085d8b90d689889a765dd4317530c9c8771411465fd351134c5030a30a936c9b16748c40cbf94ea38226a092718662440ca719a418898ea3246148f0c917655457a4a2267493109a9a6b3889a461865046494924a2ec468ee15e1e45c8a92ea5fc3b8c929a4eca88a7246688479af2062ecb39890a73a4cb8d115634c61877246ab84ed1726a1ec928f52465445793117630c9b56c49d052be1572ba0c35555b16a2a54122e2aaa494b2fe57c8282254144c15540c7aab69a92524e4e5070a387aa266da7e08ba765545dd351361dca095129a59c8295f2463a49293127ead9666788195119e224e7))))))))))
(br 92
(br 183
(br 129
(br 107
(k 8 22 0x17752cad83d99e07d27c1524f94e13ecd8af19e9d83e8a341452c23ea596641c5497f15e8b84f85b296b983585a8a71ec5184506b51c4c50514b3cc4709313b29c67883a2e2bc6913b22e5d83e89309d3044d48716a26a4784793e26a5182d94b2f6524ab94f2e6a388f9e623e2ed051474ac0b64ea0e619811ed9b2d45d9a32ae0dca886b0fe24c53833a3da2e448610fa41c5654f11f4149994720c176a395113507b29c2e29e96a16a42a762923e89ea2e26644853a0a0f6839ce0bb53c498a78bb1fc4c49f19e19e50c8f131256618a89e62b24b51f14945d0b)
(k 9 32 0x28617649d1f10e42cad94725611f2ec598790608f52043f88d29c8584fa0a2c48a8a303f89e90e9a8932ce44c2ec8f1172cc4689b2464e829d2f4ac53c4cd131764ad470b12c627418255a8e4ad0711f20e4544e9170da428838bb0bb2b61ec7995935252c4d52f2568f93b21659cb530c41c7995b2a24f48588b97657c2751f0fe1948a90516a2acd10d12a44d49d8b52bc52847c5d94e3a48992d2ea20c4d90712728c2b4838e92769a9431661945284e90a2ac4acaf1126485994f53cc31e62ad932b203345dbf29629ea88a34d449d312924aca19671174ec6888b99222e4292316242c2ad470ab4bc47d1512f22e8388b92f25625e8398527a5d4344bb0832c460864a6a1625395e28e2ed0514a7583a4c913d20e9a90510a2d453c4e98621c7985391e13b4f49f0c3135324bb09aa7a30c428a516a184d089da669889e93b0bb4c4a489f14a50c26a53992a88415671fc27a53912192858a39627388994f0b10ce30c5b08f59c48c7f25e42c14e9da862aa5983d0b21ac0d62b444c5b2d49f02d93a44c8506b0e724caf12f41c102988899262e29e8539131132d4988538b550c97a6a15a838468891622e8c31ec09da7a4096720e5a89315a344c6915162234448b307a1b4a886710a5585a8aa9a229c3587305a93e3d9172162cca904fa8642c5542352353c228a7a2629e968a1a5e29e73823489a9e524aa92f1ce8b8b195f24e55c2f94327663468a7a10aa88899171ce17cb595725e524989861052ccaf2ec45c358b310734441c61324cf))
(br 104
(k 9 37 0x2cca791713e0ce4b92d2b625e4e9764ac5190505aa4a2fd7d32a21c7992b12e5e49e94d2ea48c8984f4bb29a4b49593b2d46913a17e5184fb0e29ead84299207713e2b4bb12e61ca78c941427a276899764685d86912e2748b9132c4414ad9872cc4ac4d9174bc10b494bb27253ca694716345c56d911135a467555125414938b30b361c44d231634bc9e99e06f19e0d6498a193e55d131464acaa8bf11e4bc599ea7b8234439ee2d44f89d13628c3d8931622cc9f95128e4cc9e8cf29c27c1ee4e4bb2e68b9050358a73dc2cdaf30e5449f9273061ed3b2562fc2753329642d1f095aee1125452f1621764d8bf30e28caf0bf13e2ae8593923e1ec9aa2a0f51e62ccf709f25c5787b26633ca596e1764bc989230e6414a194f24e2cc9591f14e2fc498b722a6185f833a3e558898979ee4cc61a0e12629a8f95109ca6aa79492da176aa842a1612f2ec57849a162aaa8a4a15ea1892a620a8a4a859355d42b245cbe95d494988ab1625453b2461694d4aaa7a4ac25e8f94f29645c499550ab5f49392b28e0c92bd2309593e548b988328c4e48513142c5b49a93d2fa9d8ca8a30f42c48f86d1651502753529a1a42e8ab10a8f8a320e899d61312fa4949e9d626c518ab17618628c8f8bb42c49c30d1f2fc2ec2fd0b51c2ec67a2630a2bd4d0bb2d47a87584f4af20e51d170d629c3aca911f2ac5a8a324e23e8987597e26c2bcbb29655c968f54d42ed052562dc7f)
(br 89
(k 9 27 0x24624a26a608a791a1f44f59509f2740c13ac2087912e1ac5555429e6089a1ee3ac6109d0d5170c15d4958958329e648c999950e21ee468610da1463d87b8fa44d150bb05d1bc1745d94e7a89583b84b8ba23495a4a1348a8a913a8588b88d27a1e4898eb11e1fcae94a2160f742c26d1724e22a578e73cc3f83893a5a81344685393a60899a2e5743e9152924950516223e09d3ac3ac970e61fd1729a05e828608ee1d69789b0e73d43ccb525648c45d0b11f44cc304ec4193327e324748a90f63b85d89d26673a160f745d3d1674d43dc4f9ea22e3dd050899ee8a8b893b24a5443f95b22a5799e0999764994a27c4995d24a4e49a93b2660ac1ac970fe4fc1ec6716e28c7708584f10e27c9a9151463da9e0ee2d89995e21624c4f93f0e625c578a326a4bc2bd3b39c24a5da0a0ee45cc30a1a164bcf718522e7985d93b19255ca18f312e28c9388993b22e39c4fca54d44ed4d1ee9e8438999262ac2d94b19219c5b93f1463cc5794f1ee186979054acd7)
(br 79
(k 9 25 0x4985d882a4a7b8bf0af35ca593506ba76798799860d72f27ba921e699835d3b4f43ccf529e4b42864ad331ee2765b8eb24a52c6484ac5f87720a24c3fa2a6194f0a72eca6a3e08f86618c498b72ae4fc478832ba53ca39311273dcc114635c589ce2762f64cc7a94b25e8f87729e1e69587f2d651cb50c30eb1062be61897a66106a58670f64145a8a547c30c9994e1865b95725a3d447c6189996b27255cbb296798538b50c6324369491061767a85da4a2c45786b1263a4a79ce1863249b0f315e6ba2e33cf722e57caa87b2e655c45cc12564d41172ecc147c3cd270de53c3e94b0fe4cc518499250455254ecf707d1ee5e49d09713a6189999e1fc8b9ae1354ec8ba5a1ae30c8b99206baa29a97e1252fc6089d2ba53c5194717645ceb44c1ae4e8c10d70fa7b8a30d739c39ca781ac6f2a244a4a0de1485186e24a3e897ad644ceb0a926c4984d1620bea4a47caa95f29aa18a3a4e2929592d25e294bb0e712f495331ae5f84b8bf2663049f92725e5ac2289b1d68a85f9552665b4b49572a25349f8c12567986499e2263043ccd745c0c104e4493b2fa17e378a912e1828f8f34943f87b99213417e92a0a2c48a8cf1ae5583dc93146204ab8519ce26c24d152761022a4ab13a1823987f19d25e5d85f99e5a86b8970ee1d653d1f0b522a45cf317e28c4d8cf30d0b)
(br 84
(k 9 24 0x224204f74149a90712e0a74149309a4f45b89b1463d43d4f31072ac2ed1311742c2927594326644c8592b27a25c838b749424d150aca4a25653891a4e5ac998184e71e68f8988a191524e7b91f42c9e885885a46838858f71124f4958b722a4954f11f29e4cc3d93544c0e424e4fcab25e24a8f8de4f44953529e48c23e3794a20e7384bd4927244c3c91529a4d4494a7a3e4fc918fa1761a43d8831ce3088f9234ac27a2485f12e214a486b2ce1845910729c5688396e7597e0f30bb39d0b2d413645c176a18630b292a161763d8ab2722469e89328e1268286722a22e8382ec3da7645cb1885aee16a554ad20e4d48a93944c5399e0ae24ec3a86bc9ee55c449330894b43c8c105d90a4ea1612b2ae85a3e0f72ac42d1323e305150aea2633844c8f45c28e5d8bca4a55d3510b1564ac5f8af26a8385794309d1cc99a5e14f26623d0b2ba4f42ad15102156838c110b1cc3387f22e25c5793520c4cc5a87f27a25c9d95725e2bc479071332ac9a9ce10e538b709724a25e5f88913a2dc5784494e4d48b8e73cc2568a91328cd7)
(k 9 33 0xe72665d87315a51cb995b22608fa2618c398672665d8e704f13a4183d90e1e46187f11e5ccc39ae2169f85d8e73042ec6494e0f6839570c349c304539d60e73ad230a70bb3ac56d2316235a3a4758c9162898b525e5cc2ed0b3dc304b708d05923e23c4b92314e758b119e35caf10b04fc7b9ae8993325e47c644989ae1cc9693f26650c8f9562b50b0731868385708592e3f856a2e4ac3dc9310b39cb50a527a7988d0ab12e5383eb1a1e67584d1121ee6487b96e1d64d8898499e60fa3ccf71d620e738f525a42ca302950b14324e4ac2e97d3422194d0a8a16619950ce5749984ed514d424ca335c4d8a89924bc918f301dc5691f2562945194f2b2929ae634a689b1e66549188d1ce5acae9ee1ce7581945a87398d49489a1624cab867266678a70216958970ca4c48f96b0f639cbab4248c679b51d630933414292b19b533253ca393519944d17045cf733c73a5a0971461f4f70ce544968829252261ee679351e63ac58c519ce25ea892d1844686d22445c1ae899230da29d3b11a4d4758f32c64b4a484d9ce9e9760a684d4141a89b27a5d8928aa1768989e9134d44d55110748c1ce4f489976aa8f50e72dc2dc75a562d420e759861ce2ec5b9512864ac359e60bb12e7b85d9ce3cd0b0654542b45a88a9461768b89da0a41c2b50b0c32dcd730481))))))
(br 197
(br 133
(br 129
(k 8 20 0x16745c55d3b10a5dc13b53cb502fa2e57d555c44ed5113d654968a191729e9986b91752430e53cbf8d12d6afa5626653cc9073a62828418d32ee26c95a461491a24cc429056848b9772762746492329e5d52713b26232a6b9235f433ca195f2a2294ab8c925a3ad2f0b5181554428a52c632457d512ee52430d7d14f1869592326629e45d2725e25e759313a45545d8e712628c53c9f1a63ac619772b626c79ab21a64145a49e8c91a65246b92b53c2da5ac97b2660cbb94f55cad8caab22d2d48a4a5a25a414ac8b550c524851435f414a5392f5451f)
(br 104
(k 8 22 0xcf2aa41497867a4a4aca388b92f2be2748992b28eab82fa679769d9232e64b44982ec4f8732d49290530e8f8c082e88d13a8f87b10e48c9f9a60e683834d07454152928bb2aa454919d625a524a305d1462ac7594717e9389686508a1545a87f1811762b4d320a0aa976a48551494142ecb51a4174eb00396a414bf12d09d34cb122a11a2a45a8a313e9d8235591366781e8bf1063ac348cf21428cc908748c8f0be1dc2fca327e21c184b12be2b40f49f0e629c3c87f13a0690fe308bb22a698ab8bf61c20caf952176758648f313e5982991328627d3b24cf7)
(br 89
(k 8 28 0x7b8a78548bb29eaf8534d74cc5a8a72b644c4d9171173ac494f30f74ac931461d69f8d324609335d3b19e13b13b34d571554cc82973157276af86ba5a29e989230d34ac2ecc90d34fc34ca313f3ac45cf30b530c770324f72a23054912553c5194d27e24a9d94322a4c4959234bc4eca687b11a28c4794f13a4fcbb9232d63ac8286bafa9384e89f1265ac5297f2ecb99b750cb392d1254ec29cd730e5ec35c67a6649c3043093330249cc39051aea78182928be0533049f2aa4b86091e48c64d3f1e60da2344187d1622744d94f1262943085d89e48d2b04697623c9f87914a6486493d28c32425cbb3ace7)
(br 84
(k 8 23 0x3dc3ac609ce33c898608e726c234850c147c2e84b23ccf2fc3dc8311f29c524730b60e63b821a264cc16a749ce2264e87f2ec23e5d87f09f3dc3c93f182454590e710a3052b057ccf5243acbf2b450c4546798710a2d4998ab3dc45d134ec50cad97324e25c2c94715a1ee33cbb23e4ac8990755c3ad230bf13e2aca306110a2d49289d4b42945a91322e47c9389d22a55c9293b3cc45c5592624a4b47986b30e2924ec23d253dc9985f91219e3a4358a524e20cac88711260c8a95725c494c10971e44e8bc87988114a9293e11ea785f91511e8b8408fe0f30ba298bb17d2b4608851561564791f24c13c398a19ee3cc9992707327c3f8cf29cd7)
(k 9 27 0x12e11a2b46188709744c8389311364c799a6126648a510a27a44c8f9152fc33ce70679a65a8529ae49c47c5f5490a528e57cca92d4f430cd713623ea7893a0a5d81fca788324e3dc328893ac8295510728c1fc6183e9ce60861b022943ccb522a03092e9281567b93d494b50e622425d1f29e45c9987f1866b87b95135c9387b0e650cb50da16a428a194a58c2585922e4fc3f84395a2344487919226ccf12b0bda3e35c95867a7624a49aa230447ca71575ac29c494c91ae1f4e70929ae97860a4e14e304f30a73ac30473832a7a8b897849a9e50c25cb39691e621c4987d2be29425ca745c23c7709344c95897ad614e649ee1ae2fa608cf20a9987b8e7186969762ae1865d853c3f86b1761ecb524c6086d1052243c84984995a2ac7308f54453c6793f21c29c9f8cf1122ac6511a20e2ad1509895127a53847a2a4fc9692e12b3dc9f9461ae1cca534c810ab1ae6049d93f0a708135cb50d7414418608c312c648a513f33c4cc7bb4a1332925f90524a4ecab8c309d9ee0c351cb514a414d70999ae838798eb45c55c304c347c55ce70e74fc30c7b99e4b82fcf71ce518558758bf3045387b9ae5ac52917117182494f30b533d270a191f4943b92b08b99e67ca692b2c649caba260a6a3892a0a136b98a326620a5f84e88129c3e92d1253ac19e4098624a798234c10e61fc7591f0fa30c9307d13a20aaa992053544544cf1ee29ca52ec9f)))))
(br 129
(br 139
(k 9 30 0x5a53d0bb5a4688931ae16269a7a2743d579192a1857a4e286cc8652c61434f4699351e65e47397355c4f52301ae45a869ea960cf1a62d25d8c32ceb899519235eaa858aae58ccc9052eea787989aa26ac85289d9eaa489e87398234c6849d1691ea4d99919227ac6959171246564af8c933a4ed8113d35cb189ea961eaa4b0613a33c33c5891648cb18c941c5544ecbb4b416acd8bb3a2714d686534a57c579572aa13eb58c34e434c5549f3a40e74d4528b88e735c6882a98633c57a7a2148297d2b21763ccf515b5240599a6a79571523ac5da7a30c93885276524be8892b241473907234bb94e4bc4ec6b9072ee29c5784f97711a20e214a487933c7a91613a588aa9762963589b0c309f4d4eb0af3cc59c42959286738838b34bc2bc978e73a482a6617750cac96d10248c9995715930c5995d27659c9e84697627aaa85d9ea1869795b0499ea798ac9d619e648838af10730cd745414e3584f53933c4f8619ae4d4798295730ad2c633669a862b2618c12ce1791869c971322634b4a9e106ad88115714333d330c352c968a18d315f52caba7a19d33cc922c19e41c478b125a3244b91657852c6792f15e3586b93ebd89e93913a5b4be94f5ac3cc61861ac64bcb89672fa2beac95b18d53c9989aa0a1866b92d2ec14f22d35041a9e2f99133664cb39872da5a4be92d26652cad8a53ac0cf414c6a664bc9693d5251f)
(k 9 28 0x1ae1760a3294d71a29e9332da2a28a89895f22666cb6ab24b416ac284cd3d2d669cbb99b2da60cab85d2926b57510a694e715f19e3d498afa29e5782bd3d1ce93833cd717619eaf85d99228c4d8c115a24cb595f33cbea3e44c83aa24e48b61ccf24e41ca5b7e16a5586795e19e998a31132ec4cc8f92d2be28c0e2679162ecb99272aabb899b3626c44c2d54f2cc29c5d99227a47cc10fa4f8116af9632668f9d623e6988f86988f15e2b48b1362cc2ae27c8b29e26c2e8ad11e5ccbb3364b43e8931463acb114f0be07127c27d071922be3acad0555f42b4839ea2d655cac97d4e427cc191e8f82beaca3e29cc88d72fa2ac3398533c53d310af8762cc5589b1d629cb99850ce28cae95b4f453d3b0c3ad696867a9619eaa8afa2661813a4f9ae15155c5288f16a4f4338a912620c359430a73ac648d324e4cd1f0aba3e52c4d88f1572aaaf8c91a63488f95e454ad9e608313e0b6538ab1121acb987f1262c4759631765553d13d4ccbb89b1921951462ac74a663ad0705da9e58caa9771365ccbca6213b2d65cd3d49c53c7d39d350a724e13d4e4999771d213d23c679861f507166162419551d63cc24c4d8c320e738c913d4ac8aa462c619ea794319208b53c618b31362ecb195733652d352ba5549c92311f49c6b8a1abe3ac73891a564ed05095853d352eca58b52862a4418eb14a13e648d10ab41ca490547c5182aceb2bc3ccb327649c2d430cbb0bb344c28ad1925545987a90611f344988ac8bea192709d1522aca7082a3e9985aa0e2ea9d99e098976619332f24144487d16a41c4c4cf39d2f))
(br 131
(k 9 27 0xcf24c1169991516a33c558a730c589271ee19e91861a5626c28e2acc196724a5b4939632f629c4292b162414a587b5cca30c34bc28c4fcab39c12e33cc306789711e1dc5596b256618bf27e51c8288d14a29c448b115252c8b0fe3dc93a3e1522c46889f19e57822c2acad4d451d170ad1a44f58d2a22ae1731864991f2b5330afa6a3d8569575ac55d7f0ad58c2ae0ee2ae67a664f47b98709d0a49f96911f57cd78295352ac8b147266b1822d4327e23c4395d27a30ca69472be4157b4e445c438ab02ad334d4828a50f653c9283f24c4787f1ee286bd9ae26c51c2722b51f4d4c0ab633617322cb10cda8e0f6689052a21a45594d47c6b8abaeea5913246040a8e9a88d1150594e45dcad02b2348b0ad2463d856a3e7a81ae3da2e2acaf14722a1fc9e8f523e5452b34c29e8a8a3a6656c5689f14b4f44f53f14722e30cad93327a1264f8a386492612e2c4c30a923c30ca709d3042b42b54734d1f22a1f57314623c565392ce6448994327a56c30c4f8af3228f8c130e324a58b29a88f89f1a213a6493953415a498ab2941925790a009c8b2c44ba3e13329c6193e2246487f2fc9585a430d1547c30d5f28e49451a5e0a7a2e4992f29651cb692b17e56cb394341419c1825393e3248b8b139ceb)
(br 137
(k 9 30 0x569865544389d96a1761432ec09355c810d64b48f30c47c8908f0c347c9d08f98657c498892ce3d88fb360d34ec3f17323e3f852861a76679ae27623cb31252a46884b8770d223e11f66c7b0931a4548568b330ca388f08b19e9d861b021a6b99ae55d1713545c9731e174b58b32a2614ae97d2e655caa92d10e294a68ab146454b1034d1f45c649471461164996b2ae33cbf08f8cf2ba1fc5989d0d221c5fa2e5548d13b12d13c274678ca2ac45ca383f47c748a58f6266ab92b27c47c52813e5593309745d1f11e28c598934d41068f8d32ba28c5992d1566149588f2c44b5551174fc8a8853ac1564e4be97311e59c9f96316a2745d88719e8fa4e13b30d2304ba76224439231462744595727e7a827d432aa4f4ad87f23e3249c9572664b4b593f2e613e67cdf9730d7176324b48610faaf85db1e11727c8309f31e57c8a92b66c14ca19a217628c8b12522e9f88b8d147c2d4274bb84793e45cbb2ae5ac6488b1ae34a761a20ee55d3b2aa4aca68a32c41ea6791f34c28c9588b1669188b8b33ac1161a49592615c248d328e176cd88b962544ad94d19e16c758a32fc08d13e5d88f45c57cb311f25aac93127e28c9588ba8e2c4a894d2d633c870649160cf15f23469a4a19e55d330bb1ae4f8478c21ae5a86791f61c33c4fad69d88f9622ccab3dc13945c7a97635cb58689692b6544b59572ba9d88fa6a4ac31eaba8e1ea47c8f2461ee4ac919561eec385d85da865ac438ab30e51cab88b24635d63117058aae2fc9730c2fc4fa9608f51ca309e93e26a8fa4e1263d4b308b89f47c8a8b128e26a5f8b33acf3)
(br 139
(br 121
(k 8 27 0x738598f72bc50c57aee59cbdabe1a455cbb1862467384f26a604478eb0f713a1ac688bb11e938939ae2ae23d4b4f450d7f13d18226cb195710a2946ba922aea388aa5e15e4f4919352aead858a6614329c6096710e644c393d12e162ac916204b49672ae30c9a9631524bc47ae62bca396b26604ebe8a39333ac57c3d9ae176738a1ab624a58c9e8e75251f1251571815748f9592729a8a192726652c7395713abc94902a9822bc5d8c325e5f4ac949554588459253dc5293e27a4d4ac85f17d50c2ed3324626aae8abab6162a38c0aaa0c14f4ac96310a2bc549ce28ea494b1365f852d470af4f4a191f1492961524d8b111224c579930931645f51f4cc66430c9d1ac2cc5f93311e1826184e9a26644d45895e5d84cd1f1622cc8b0bb08f2cd2714b494f5)
(k 9 33 0x8a83f52c2992f0ee4944798627c3f8b324e4b45782765d8a54f43b92d30e49c9f87f2aa738a18bb25a2c45795724c47d7904187f35c9694916255d7311f58cb58e909f17613d2762bcaa89f2ec6093f1d21d23d9ce2c44fc5d97d33c2cc8b13d25e33ca198617350c7495a3453305d9ce5f83f8bb51c0bb33c7393f25e53d432d24b4bf96714f47cc38e92be5ccb18bf3dc22d4351cad0ca1e4930c65fc2988316a05f24c9d10e29430c9e8f62fc1f8349ee33c2b49709328e21c4e8830d2468274d766c35c6d13b34459847d3b1dc6548296214e5f49687b0932b255c9f8890da23e58a8630cb187f29633c59a4a2bcd31671ce27617d1ce9da4a2a44f8b325e1a674a86324b18bf29630c9b08d2ee30c9794f23e4b4ab8e92aa5ec9f89330e57cb194b12f0d147d331362fd5b1552be2766995929e52cb195b28e9188a825a49ad649c5d896a966acad8aa92d604bfa7a25ace88a90a63c24e9ea920c325c58a8e15e59c9797f4cc0b8a7aa7926192a49ee26a494828a51122c44d89e9761165793e11e4cc7b9631622fe539ce34e5ac2187314e1769293f25e52c418c113528e4f49f88530c9984b9a65b429eb197b30e5b4be93317656ca394b1022a5151352667383b8499a652a3e7584b8e733656cb392f2ae5fc938b330e57cb98af17e4fcaa96305f8c31024bc9f97339c5ccb323e64c9d97f2b622c4d8ad4cc3dd2328e52cf5))
(k 9 32 0x1766b95624c578a9166055a566b99513b35c8113652c6552b11e574578a590e24cb59272fa7989786b9822bc7b0d74d426a4ec4ea5e5985d925234565054542ec9293e08f9ae79a663ac10225644847d592e2574aa94f1264ad2511e35c5182688d2ccc10c12743e86139c588978eb0938b139c259350309768f9152b624d051330ab1f44c4eb28656c8a97929e29caf8e927a3d4ac899a3e1b4f70e735c3ccb52fc4542fceb26649c7a8811664ec73875a62918998eb27617d1a42ad052667b9350d729e978578f71b44ec2b8c6057916798f611f2ec8d051cbb1ae6b4979e620a7b8ee22a9188f97e0eb4bc5287d2ee598574f727c73992047a7628cb195925e27c5392729e2fc3f9764cc9a94b27e18c3d85f92f2ac2fd231663ccd119b0f30811a13cca78b515a2944ccab4ec9a8a39d652d1f0fe2cc2fe8aa4621c11a2765392635cb582b9771ae2f8b30c622a51c5d92d0ce5589d9e61473cd5f15148c3fa5623e578246829ee3ccbf0f669826613a4b83f2b22ac519ae1dc5d85311e2c44d8f53cc7394f0fe3445f92313e4fcc30d30b35246b9692be544748aca5e3d49a93d0e725e3a49894f48cad8c323e52ccf))))))
(br 158
(k 0 0 0x0)
(br 204
(br 138
(k 9 30 0x45ceb2b24c49f9552862fc41cd71773dca888b9e615b35d1311348c48c9593313e3ccbb0959ee13151c929512aa56c5f92f3cc2ec75a2e14f3ac929171363dd0712f344678aa88393345cd311725634c45ceb2cc5dc97a4657851cb593e4e4a195b2e635cbcad6b497d34a29e5d9811475d4999432727593f16b44c608b50ab13330cd70595653512f2cc29e6a4a892f2b251c2c8391769a8b334c2d2a89a21a95a4f707b881235551430a713e3dc53c935ecb38ac94f3ac4bd2505b53932a7597d18241c679435acad8aca8e2b29f85cd792d633cc89472b69a8aaad28b8a38d74145549895f1865dc9993f2729589f82ed355ccaa8578c145c45d471552345884948b0b9a72555172b66983d92f11a2d4411472da654b49552a20ee979350a7204c903c94e6185793513550ca893f28e56cbf0b5986959e68f830c4fc61ab229cba9273cc6783cd434bc958aa9a624e89822cf74e45654f24a25e83867aa25a4f504ea621162a2618a7b522ac20e61869abe61cbba8e0b2be883ad2714578229920f2678a79512b25ac798cf2be4c4a193a23e2744d9812f241cb514715953d3301f57912619c3889f47c798ab33661433c79a862bebe8b128e9ca6a234b69551590cf1ae614c09592725544f8eb266a3a0a0c31a253d314ac50ca795909f20eb68f52563266fcb68d11692bd3115f4e45a4ac9b913e6849a83d1a930c79aa206191a5451f2ce256798229a6aa88fa0a14320c4f8770d126a4788d14f30c59cb30c341c14ca733d2f0748df8bb326bda86286af8615351595cc4d969322a78a1a66286ad89ab5e41456430d6d6545654704192f564a19852e666c688b9afa26c5f5af2b6414a3aaa2b230cf545c4aca3a46818af8655731334ac478819864147b8959a2266898bf0b5495472d648c67899ace4bc1763a4899ee3acb59232664bc5544515533d4f09345c14d0724e4fd0b)
(br 78
(br 129
(k 9 29 0x4187242c2c4bb0964c47b08a4145b0bb17c3d59b1ce48c1c48f0e741c45d1333c3587313526c958c10b524c5187d0e73cc29c8b83899e44c4790725614e3e9a61172bceb0f519e12e3d49894e44c51d2b0f526a83895a0a39cc317d11e1ac6092b14e3cc5182d8cf30e57c3c8f512e6189890b20c8382995e20e7382ec7112b30cb5079a164ac5a9ae21620c3d8a7a563ac478e715e33c15cbb17c20c51c7390719e19ca712628c35cf31d61f41ae41d3530c1343c9eaa893e21627c24e8594a3d49c92b1361ae5d8f31d639cb592325e0ca29ccf0a730433c8d0cf2c41369c94f1ae1ae9592330cb308306947c2286722627c9584911314c5190713649c2ecaf0b310628c4989f19b4d43d90535c4ac3e9920fa41ceb07d3cc2165a92334c4cc6740be9a88a33ac998d16b5249696d2fa2d51f10714c66d4713639c47ceb0d73a447c5aa160b34ccf545c41c8f8f31a639c978a79072b65247393135d510d317639c15a214dda3e0cea78f520e39ca39231666788394a3aca71dc1ea1684ac47cbb2144bc4cd233d4988892341943e90b28e524391622aa2156d0854b44b5ad2ea0e20b4ca96a0af16aaa92324e2728b98519533c89907162194d688a6884f8650fa1a4cd8b31e623461851ccf16221c47cc31a68b84c4cf2aa4cccd89f2e630d050798a54c44152742c4d8e9056c9745d130a74ac47c6792b2b683825834a1608f9869a8f605a4988910b2940ae8f89a9262be528cf5dc42c8b99226230d0511f20a95847d2b3cc07142d2b2621f48296d2924b49c95922e4d49f35c11e678c948c45c838d13ac8b)
(k 9 25 0xada0e5ed1f0f555c5388f93e2bc4cd271465ac598939e626c30ceb4d49584f8eb1ae1ae9593124e82827c57a0a26267845a8e29ca78b52264b47a9ee1e60f322cbb9ee544a38af48c48c2bd074bc33c968f51233dc7990a25e25e7a8eb1e6554d11131e65aca794915e4bc688459ae20a7b9760bb0e620c49a662ccbc96b136524518df98633c839ce2aa14624c359131ae54433c4996605527c69aaa99841d1f25a2ecc311f61c12f294bb08aa7899856a0a53c33ca51125ac5386525c0a51c41c49f01c0e95130224c3c82d08a2b43496a2143dc648850850afa626046194f25c4c54909f4acd712d3ac1a67ba7e0e955c9892d33c34c758baa7e30c8394f2568f84acd30b517353cd711e27c224a799e12b3dd2317326252489a663ccbb035c851bc648a535a5f4da97515741491a4e4586d067a3e19e5d8429ee08a3285aa2623e759850cf41c2d4d33450b0b321656c5394f1a633c748d70d32bc42d6d0cf39c32689a5a1553d4ada6a26a7584290b1a21f43688d1120e4ac9ad186a490512f1494cc42d3f31a4d44145a89f2da3453941c13e7a93327229c4e54f2924bc828d72ec5ecb38c91166d45b96b1d65a4829473b617f28ec09432b61767a9690c15acab97920e6dd352161554cc8510b1769783d5597246545dada1474d4978f326620ea1b261a62dac9a7e39a0774ccb590b5549692f5244d4af9672e241cb98d116623455c5cd555f4b589790a2b2c69491555b53947d17))
(br 88
(k 8 28 0x23e24624d0714a20e818cf22c97845a5614a759a61a6858f324e39c7b8af1461165d841cd30d40972fc53a6a2065d93e12e19e6983524626c5793114639c5d8da1034d423e41c51d0310633c998bb2b29a9a659cc68acada8b8ad47ca18a71364fc1c85b2c633c419131a62ec248790d255c44c932624b4739860cf03ca06698bb069a3e89a6a5d4206112568b718649c9184ba264c4a88a511e9a8819462a89f1ce42c7b8f311714a3dcbf2563b88182950323e698a32cc22c12b47c8b0899a66dd171549692719e39c7b89f1462bc5daaa21633cd1107069a7251c4192633c9790b24e39c758af0cf40c4e5170819a68f87b8a32066883e93e0ee24c518e715e4d4bb14d2065b449d55224124ad04589b1263389f19e39c298eb11e1ec4b8af0921546941425c818a315a2ec22e5d87a176799691075442ecce97916627cb895520e28d350c3154f5)
(br 68
(k 9 24 0x34c45c2a8e724a3ac6484947d1ea234c12043c8851cc18228c731b45794729e1e620a22e42895a4615e7983d11f34d770d70ee23ca787f136324518228f72fd0b0ad1564ccc119e45844d2328e494828af22e34c34d0b0b74bc468cf3444f899a2e50c5796d1d62b296b0235c8394d27e1ae34d051ea30211f3ac7a8cf5dcaba6a1333ac8d10739c44cc09333cc3dc34d1725a33cd125e14e3ac608bf1ae09f3ac7d0d734c3ac3ad0b14c13e558eb1bc798409550d342c3e88f0f31ad171170f334c4fc96a26414679a2db8798f717734c494850f33d4324a72aa35c35d051ce11615a758aa9a63046ba1622634ccf64c97041c8b25e4aceb286534ab85f8c912f2668592329a5587d13529c5b8859e62166b9171a22bc0852d68597e4aca190723e216799232262947a9ee15667a4e0678ab42c4953314a2163d9161169683dd0b53422d2308b4d422e3dd0b1ae8287994311f4cc918c62864cc9391f4ac53d2f0c93ac47ce712523423429a82831a160e44988f89a6092d1460d23e8478a31b4305350ab1824ac4993329a42d130c1216798829920f639ccf10b2265293e0f326639d173d41ee2e88590a124194870f31ec42ceb12527c3e8439171b44688299e12d42d131173d4d1135052a1617422a4a11e648649e626a6983ccc155444cd706514a9587b8cf1a623c6b9351d648c47c67a66829025d833c6994f2ee5d4a8a3e23e069a3eb6959524a795136a5d473a5e1a61a6958e71ae22c2991735a5dcac8aa2aa938a508fa5e49c9589f1763ccf512f256c2897a46085aaa66cbb99547cb394f08288510e58d1f4bc919330af39c3295122e295470f50552b27155525639c5686535a27c458a54b445c7aa0e15a8981a63d4494bc2a23d9ae20434c55b36116348528d727c27c791e628c29c8f9920f27583d92f034aaa22cc89592a28f9050ab19427cf53044cce74d503)
(br 168
(k 9 32 0x1561ed132d6234a189b14e33c7392f05285b35c678c323e1ae33c6189b17e1024ccf32aa6545687704a2ccb508128c69a163442b2524ad875a9e614b68b51ea55c9f943226839631ae1ac2868399e1ce42873a563dca68c28c31a633cda92d0ee114812e2564b5192133204698ba155214ad2f23441285a8f26b42148d0da0cf2145688b192304b58eb1a6234650b192b2d45f8eb1a65e4b594925a52823423571674aa9794940da0886b90acaa162162168f9250e74cc3dd2f0855cc5f5491ea4d4f364c17e39d0b14e33c6994f0851ce83883a6a3cd2308b03596a1ae42a163d49a8eb1342d43684d02792b11e1745189b15a1950b0cf48c4b46d32a1ae9a8eb1131dc268c12046880446788f23e21c3f8970da5640453115549415d2f0c61dc35c73a5a85822cd729c33cbf045a161745f92f134689231ea19c5790a23e26c898ad2463d4578a53cc5543cc9f2864ac528852ae48ca38fa040a5a2bca49550ba9282c8859022165288589212f102858632b66743310b256228409e60931754910b0e4578e72141949f0a535a5684f8fa3d48f9ee0bf19e1dcc290a534528e70da3043291a5d89582bcc91a22ec47cc311f3ac69847cb895e2eccf067a9eaf8678b9a56918a79ae5f489aaa1ce35c6782518234c25ceb0f25650b12b2926d49894f25e52850d7d1942d6aa9ea06191f19e0ba57b2a44c8505a1246547914f564698f535a1945687d4b430428e538f313e28c24cc914735c35c4f9763e8648f307d27c7904d2bc24ca50bb0a74cce707933c29cad4d503)
(k 9 26 0x4cc8384cc818f52eaa4842a9e1a4528d31dc9186b90b15628d431822d41dd131554942953f01eb2a29442cb527c34c3e8c3113494b68c117e9885549f206388498618d72d4938619d629e6983eab61a68b8819ce3d4578cf0e22ec60a6a2e61dc518ba9851f46753512555414cc31ea304b31492aa154d109f22e48c518af21633cc297d2da3d4689491b430d4d1ee2b53122e3444c5692be1ceac9b535256c534acb0a44c2342bc8515a1e49fa3e6744c4408c313e42c348d325e11446a0653c3e885a5a5240298aa81917163114678f710e4688195a0f44ac790d342c07ad888b49c3885d99b11f45c2bce70e928c22c5192d09e61c9f8e736e858959ee22e186819d642829c8514622c7d0859b7215135540be64442985116344b99030690f25cce69a95f48b88fa0e6750529e4b4a48ca1394142a8b501e8ee0fa26a5a87127c4d4ad0eb2bc3303e8660669c9665242ec6d14e8298d2e24fca799d36a26c5a9a532a554569a90da0669c84521420a199a22fa4681142ec49a0634c5385a99e1b427c558930ca26c578d29a8cd90a10a4685787ba3e82842881a6a9882ed3324e2aab48652064150b1855248b05ab0a2ee20ea78cf2d29a845d1f20a3dcbe96b24642ca48d708f8f2938a7872aa89a8852066349f8b529e55d3117c20a4cc759951d244cb49632b62349391723e28ec29575f49f94f07252497acebc845c4e446af2aa8e718d41c958d30214bb5552336a0f29a92d3d44d))))))
(br 133
(br 152
(k 8 21 0x15f50c17e5e5272be50d491494ac24d5114348c524d32d61253dc7496b1865e41766989b01c90a2944697e3a49596b52426624cd729d471252666785f8d12c45cc4d8d11a6a582b27b9331331fca896b14e6dd4745461cc895b24ca18b9997564a4abe286758cf1365a4958b318719e6887b8d11a633c8f19d30c61d7f4ec56cbc9752266c4758cf1332762fd7f2865ad3f0c11472ea544a493319761cbb94333e31eb393b2566b89b1a233d030ac8f61527992b2d623c2d49716224e6789594734425cbf0ad17e30c6887f0c340c958459ae5d86788b4fc564618564ad13a1e42e8e90765392b3360ee6784b97e1b4d309f0611a2929d68f81dcb996a634b58f71d628c5d80e4a52fc1bc9f8cf4142d4c10814942d49b0bf2c4e7)
(br 164
(k 8 22 0x9d8688c91ae40cbd9572d6828b6aaa49c3423427baaa35c35c429866349d85f94a39c4cd274ac1a68f8cf1ee35cac93322ee6865d3f5e42749993f14759c4593b2865a9554acb494b19e3ac0699f2da5e4698651974fce693b14a74895aa2304274b595717e294999515d434ccf8b51ee0c34ecb593a1a64ad3f0e95441ac891275e4ac8d16142046485fd332f2565051ae0c295895a8613ac28c12a20dfa66828eb2d252c2c8c931a304a8aee11e688b693f2d4604689515d430d2741c49c798678811a215a9d86d2567b87ba66276a58551460c9684eb1a134c4cca90c1024c8550cf71ce19e938c0a761ee958aa84f3061ec798c9156358798eb52c11cd31555ec3cca195b47c8904cd593dc958aca4e1eebd93b2962943906994b2665542a8eb2762a451b5656c2e88d1823dd8d13b5d525)
(k 9 36 0x50c9d85e4c7a861433dc589330ee34c558a19ce14e1924499e0cf5e4b30fe2bea587b8cf56c09727c45a8661cbd8cf15256c39d4b2fc39caf8ca286bf9b73466bcbd9772ce5d46997935256c9998103baae3cc6197518234d97454d70931ce83a4a2864544d0e748cc683b93a2ae15f4ecc095b0fe5cc9999d2f26b8b318239c52cbf09a6344ea4e286a8ab20758d318656d5941d3f1571e65fca18eb1821fc498b318652c4ed171332766b95b1435445650724620e3dd3f1255c450caf9071574cc2698d13a24d810a89ee2766bae61ae9386917e89816a58d3f1152c62d53341d6d0678a5a7625c3f98713b67c2fc8395749c5a8bca7e12727692aea27ec68810b513424ea393a32aa8ab217627e939432d657c49c2ecb1495b91956444fce947c276898d70b547c42868ada9584ec6b8810d22a44994b13e5b4ca96a29c5f92b12b39c55c5aa0e60429c68a3e28664c8f9a532a454b690745c47d272d65e56905aa3e52cb986ba56256a3927169302a18a19a224e50d131475ac09a9d8b3a7ec8889aea28661c9d927152634328a1ad6204618613a44acac90510a99a9a27639c9193317349d0314d2be18749cc095751c22eaba6639c919050939030d73cc588f7166d499336248c4fc55d331ee49c82a9a1ec5f8a311f5ac0c25f9ce17628cc94ac4fc64d2b4544ac9f8bf1ce74844d3327e39c8faa211f51c6188317664c6897322a48c99903126ac8ab83d9571a28fa9624e2fc4fd1f5e430e95865c4552b51cbb8bf35c6787b9ce45c4cd592c69285d868a3e61c7488922a28ca596b0f739cac9230f729635d731571ee9587492b4fc136ab89fac66cca6873ab23acb69174cc3a50350d55)))
(br 139
(br 138
(k 8 22 0x10e5f8d150ca38c927e2dc9d8cf2723ac69834d4316e4fc5f875966176604b994716634cf349455433d2516e3482a4bf1a63d84fcf51264ecad986093494d714327630c328771a2324a39732b63ac698d715f4e5031591a6b4867a6a1760d70bb40d395dc9295b11a2726186ba96286cd8bba7e1e6b589f9ee16352ceb159272a383dc7aab29d8689432b22fca595b1123d5691632d2344c093b4d51f0eb09cab23ad0314b24c4d8f515e55ca384992530c51c67b3656cb589994757450d350d74fd07)
(br 78
(k 8 23 0x26c56ccf2b28197311a51c40c999862dc4d9692668188d28e4e49d95f0de27cb494b2ec69869aae8989f8af27227cf31033ac4cc34d472d221c7588f16a4149aa0e2b607aa066793f2da21c478eb41d49079aaa5dcd696927e4ec9c883a9250c698d71d6538699d21760af565432722ae798a716e524748eb1a6414f7083a663ac618359767385dc1a2c095757d552e21351e62e2a195f5544d5673923a44cd6d5ec2f29ab2641c50d5b0bb5a444c5da8e0da9f8a1a960e75546dd7714a4147a89ca7e27ead861a8e186d6ab21771e639d5527e51c839695ac4d4618b8aaa758698999762668196d2963ad491632b252c7b9051d20c2a48eb4ed1f)
(k 9 24 0x5f97641c3d8932a46785da4613e12e0ee5499e8188186244c598d1085154758d318213e2ec698e71b44cc7105f9ea4e4758d31390aa194b89692928f8e915515e34c9c9333dc2ed3b20e19e2bc5f9130a92aa4d43697626a6b8c111f3ac4ccd30f50bb1eabb87593e7baf21822ec8f85d89b4d4e707b90ac28aa88f8795e475a0a2d44d08993e40c09abc9d655c538b705a93e5f84fba23366b8f31a6a3834c8d1764e49a85d0da28622c850d31e427e2688b1767592512e2d4409861a61764b8a923e29c4b9761ae5488711e10a688c90d72fc19e69a0e23edaaee1ae2ec2ec7b56c2a43d83d9a6798bb93f2b62145b9d612e2aa5e4d330c5e4634a4aee30c5e51320a6d47a8ad8834d41165dabad684fcbca3e186c389b39c1a43688515a2dc44c7a94a7b8bc88551c5a83c88b1ae19e6983dccf10722624a8faae4d447d6313535c2868f9495545248f11357424a5ed1f57c44d4b08999e47c3dd492daad85d9922722b45d9d60f61369c97f3cd7728e2661fc0ec9717622c154eb1366181ecf30770f2698459ee30ca397e176324478bf24a2c661c4b9e64ec619072063ac33c9b39da118451c9d8f51131e62dc3f8af27c9a9331d62663d86b46491a0fe4fa3e0568aa1948d14a6987599b41c47cd70d30f72ec3d8931162145792326a2a46b99e1ee34252d250eb1a69a9330eb41c4d55d27623e17692a92176554ae93527e41c579eabb83053b0bb3d47590739c89)))
(br 130
(k 8 22 0xe7112274a71266344d304d699b0e7274b593b4ac2ed1f16256c4fc8f88530c648939ae266678bf95f0a92568f8af1270c347c4599e57425661a661027584ad3339c4ccb11368185391f19e26c448b717e4fc93a2a1474c4958a934415a30d1f29a4e49d8b31a22729595d16e2fc9293327e698524a19310d27582dc8b2f229cae9251a26984996608b5dc204a72ba5e4498eb1774943b85f952564ab19e17629224a5793b3ac6b8d116633c9f0d30b14ac498b313e3ac679716b44cc2aa4f8b10c22152b23e2cc679ce7b8958bf28624cab87b1a64fc678939d69182c4b187b2d628e4fd3307b1a49195d34c578759523043ac9f19207b34c348b134427c22d770f667827ceb39c51c699ae15a08b35c699232664e8eb0ee39c2e8d130d07)
(br 129
(k 9 31 0x810f517941cae9ad166324a58a588f89f51c5d9ae9a86ba2623eb588fa5649c304eb0a723414a2d4648bca0e1844792751ce711f2c427c13ea38771661fc52cd713541c309ce2acbf835d473cc5dd1f1629989393320e2f28fab22562ecd113110713e544999630fe16324e4e4eb28e0b51548392612641cd747c44d852969a86b8ce52473835cf324eac92b30c41c41c548b32c655cd682aca71632ae27c54ad68f8aaa4e0f51ec93ab615a988aaa2608faaebb94b28e5a83d89f22649c419ae0a61ecab8aba0e49c3393130c51ce74d4c6883ab2344cf08f9a71464546b9752722ccae95118165c5dd7314741cd68b9aae52c33c8995b13941ca3a8619e30a6196228e5548f9273d53510712b30ce72da524ac8d157c2ed1313e58ca59392ba61420857106544c899e22cb694915e57c4d92b02d4d133cb38bb2ba27c4d92b29c59873aae3a457c6793134652457824c5698630ebb874aba39c9585a95ea39ae6c434a95a4e13133d330588419a227d471364cc598c11865b47992b3d53b15528e39c4d89c94b41c4d55125645523)
(br 131
(k 8 32 0x9998628e4e99e2962aed48f72f25a4469ea5691518147cc68ab91f4e49289aaa2286494c0b2a286368a395b20c26aad8ee272b687aab2286a683d95e698b393958c9f8a3867a6a3a49f87b9268985dc9ca3e49ceb2921d673830c9d27e49ca59571ce64839c8327e4542c8f72a4246a19392924cc9291527e47caf8eb4ac1bc162578a732657c4d8ab17e5ec7395130e52c9f9272ae3d53509999e618f727c33ca18931ce44c4cd4b10a2bca48a92b24acd7)
(k 9 32 0xc387a8bba563045491f12b27c599ee15d2be14e8f95927e9d94b1765e4d713b0f347d2512b24621c5b9870fe2ccd10d11e648cb10448b14eca3a661ae3d86b84096e618a199e2ae09d1464f84099b15d5dd252d68a8892a22745dd333dc5dcd314d1a92d4610bb1ec1a655c8133e4944e9331466185a84b93e2344d87324a4e4564d34fc4cc185252dc5885443dc9f15d5dc57d3335ccf86b9334fc35c5196e1266087b8c334c57c7b11a2c48b0d724a67cbf94b11a51c9f8c913a30cb58b13cc2ec998cf2cd3b0bb0d335a2ec678f30b75ac5c5254ec5985996216a16a274d730c35c9f47c09714333c4da762ccab92b10e27cf71464544ec5196e2ac3dcd31861fcd104f9ee3cc5189d1822ec5b88f91658ca593f0f719e68869a662ccbc92b2aa7a84ec4791666c5a85899e1ee9f86790a24c7987b18230d2344c15e07730c2bcd31a24e51f02156947c998d2126298b74ec3459530a5549f94d14a48c609d616a3d43dcbc868a263cca58e92622945aa462ae3487b0a947c4f845a9a30c1ee28d1334c3cd3311533c6b97e0c11d62762dd251ea28e8fa2a16e4ccaca4656c3226488faaa7b89d99e08b3d4bf2620959ee9d8bb0d25e4989ae4e43cd4d49c17b44c5d8b52ce13f4cc5d95d4ecd70f650c7492514e2c47585dcbf11335c57c7597129a60caa9bf4cc2ecc308a97e588448b34941128993b17621c5a89d15a30c589a21ae44c6886b95a6988a96b3a412ebb8c91862b46b8b313e29435c9d1525b8758d118653a3e11214334c99a762764f87b1622fc6899e09726627c5da3e102679ea0b58bf47c5895d44c5394b1e64ec47cc319e2bd270f348c675574d4a48e7))))))))))
(br 85
(br 183
(br 129
(k 9 40 0x770c30890f3262a48b120a2949a8b529c648799311494f458a663d41335552b2c6574b394d24657c9e86b1463345893111e0a73056932c25ea496656485a4e44c25e5384b4855249898b2da3d42e88f12a4549a9954bc1dc6d14930eaf8b487a1c4ba84f95e26a7985724e4f4c312d29259d3313529252d790c932c325590579a2448b48b4a5e564a88890a7186324f30f33454d14942c27c9786192b1a4858af2b2224244d141429cb547c23e4bc9d8bb2ee5784f9e626c898611662d4a9050c3499662c2f9692762a4418b1069334648bb18244d2736c0fe548c38a90a932c919334f4568c314e5b44f465a921dc2b52f0a92925dcab89121648cafb4628ec285a541224ac850d41049c8916a5f4d4949504cd97713e6254726a48c2bd2f2b27a825e7aa861ccc093d2da58cac89e931286b39575fc11248c5dace25e2254319b14958c492b227a548568ee5dd8b054ac627caa96606f224968b544c6499e0a6a5e524c312f4ccae95529642c9194127626c8988fa862cc2bccb28e36ce913d04d89d30c6693d0e936d4724e50c5a85a851c1ad3d275411152a4918619d207d32c891154bc8704d51521c9e92614e2a4b108106f2fa4e8631a22d43fa661862d69793d2ce3345a8e90ee1fc958b1126224548830ce8f850d4119a30c6084f53557cac91324e59c998b38c316297853a3e7589e8771465fc5294d1925549789d2ba524938cd0a193314649d410c94bcd11414ac524c31d225e5551f16a24caf15522a162a386092f146344a895a1d68f8af16a4781355046891514a44ca3324588a498629c274b519a11a2541ac911262149a86f1022245a95206b0ce244658a3046a0808aa3a822aa51c4197b4bccd835afe2ce998a1afa124d126a2d420d7114930caf0a92a24799e838618678cd1622d45484198283841a622869e8418e91362d46196605aa86538cf27c7983283b95914a539760c14f430507224e7)
(br 131
(k 9 36 0x6589984ba1641453a92454a893d16a2dc1963991248c478e91233dc104524b51d26789f8c112e3f85b9461122964f5492ae23c678619d228c5a8b739c24cbf8e73ac13a6594a1d25246799a0f6266858859962166b93f312196918659861865389392327e4ac5448f9d6978608a73dcc90b523e24c539330c317c5b92327a0cf23e51c9190b0c24542e85b11e61c5398632c2f8b71a432d750b53a41863489399e2dcad0cf3dc758bf06129429c9799a3525887b8eb1cea8847c9d564274528a70a732c588eb12e4480d26192232c478419623ac5f8e914a334af0b526629c739390663349185f1d22fcac8ce4a897893a1639c56c32c9394b1d624c3248f1d23050b07727e6b88596750c24e858f716e958a599ea08958749433ac8fad60a333c9e94b12b2bc608cd07d2fc7aa461ee8985f8234b107f42c3b91f13a20c6b8399ce4e4919962bc4fc609d61ae5b81f4b70c247c418d715e03a4988597e6483e8a3083304cd0cb22635c32c6f2f60ee5799e998828958d742c5ccf725e23e5b9351592166784d4672e64ac7ba264fc524114af192192609392262dc499d692844ccf1233dcb52a40ee99863d330af48c1dccb0f65244499b11d672f66795101ea469795f05799ead8b38de0d624c1acc350c4cd570af2861183b8fe1864b8b5a7e1f432c9f93352c52c12e65a6a8984553f21c8f8274cb42c32449c871465682c5412161f48a905152958bd93f16a4aca70af1270fa6496e2960ce9593f2ee21c4ad1324619a619432ae3d45791f2fc30c8f05793f2aa44820cc3274538a0a921868584e8892c42b4933acd10a1893a82282b9a2a604a69230cb1ae50d3d0519ea6789e893a5ea48ac98151c50c9391319eab8519732f2234528ad1ea5ac588b51262566093519e1ea919ee14151c5891522649c9a92f3acdb)
(br 133
(br 116
(k 7 26 0x13a5d9761f4d592513610c959522b4c395112a27cd7073a66658a38fe13a6489d8e733453433d414fc112739463042766698628e1125286f246494978d712630c5997e26230d1f04fa3e7586683097648c5196a07710a548612b62449f8a311a26c528eb05189351c9f97e152738aa93a17e679231662b42ecb5192254f7)
(k 9 30 0x11f01bc7995a4cc812ec758929a225c27cc114a0810bf39c2fc6f126608850fa184678d714a2544e8738cb47c2ec32c5d97e1dc47c9d344304a18cb1d61fc8f8770e628c4b8cf0ba48c498d12c48916a31a1024e89982d55d26649465b4253439cc117e5041bcd120aa484eb6a0811a22743450529aa48852241063796213a8a87b91f1ae32c669132ee24c469715e424c6b8ba16a2666797509892b5249d17e3ac448930cf3dc950494449026b8b112a33465827cf72fc3f8d11d611273a8e1311a22fcc28c15a49691f09513aca9b11695042748124a0f7494b4b420c2bc86896224a34440912c4867a463484cc9d2824945f8f718259849ccb17603fa8e658b54cca584acf70fe25c5892f24652c4d8cd16632d5713333c1bc9f9262aa4c495a5a17ead85a93350c2948289393310e25c4f8b30be1349692f276274a18b51f44acd719e305490bf09735cf3096a8e2c45992f0c497d35d4916a5cd7330e57c9585722656cc589b2762ccb887328625c6b99624c35d570bf3cc35c0ca938b122a5dc8995b2e257cbf16624cf70bf33449cc149424a9393f19a4eceb06b8c1494798cb29a2749f92b47c24e37865865a4e5f87710e0723cd4711f3ac33d230cb1744e89334412519ccb17633cab84492b4b41969292f2b66887b9e62f2a1826d250829ee5f8b335631a968b52865a4a685aaea19d491253042fd3f1552742fceb5040ce1f5330ba24c33cb51362744494139ca913f1271968f8f312751ca188f92f4acab84cc7335c0d6274a09ae4b8978409965c4ae8a510a5648992d112544ab89d99a2744cd3f33c4eca084495113a5f5493dcc9))
(k 9 31 0x619354cc3d54118b51c5780af49ca949439d2f1ae29cad832d554ac51c691552542d4a0ad20892553d0892044bcb323e0d260447d692b29a85f93326a51ca193d2569c9e60e22ce659250974c4c88a315e2253b0b70bf4ac6b9ee0cb5046b9352a252c9c893a665644793f17e33497860a764c4db1a20f50f525a9295225c4e8b505fa4a574bb058a722ecc312d4cc2fccd08f8d74d4a89470c34cc608a3162658a889688112e3052522449c59cc395b2a21ed3525652c5194734425a9a8bb36c2d26b8b12964cc8a89d30e5ac9f91f06d93e658b3272176618cd1a29da2623e4ec27e4e8932ee2fcab84ea3e2aaa38f30f64ac3fa662ae978b70db2bcae8bb12f29c4cd4111f2564b4578bb0824ec6d9ee2266899213a13a6d87f1820aea762b4bb1667b8cd11a24a6592f14e23e738c32822fce909a91312227459d4125e2ecf719a4b4a587f1961ee44d270f32bc36d331334fc5a8799a230d230928c3564c28b511215a9996d2d212e6d94d1315aca894305a9eeae8569860f757cb689d30e4b4a89431924cd3d1362cd3b147344345270a3a7652caa89516630c689ea24e91a262bcab8999ce4bc5399e05a4d10ee4ed150d129c568f324e8f8619ce2944982c64e55b2b249c3a53d1775542c68aa868f8931460ee9788f9ce24e30c739e69a8a897353449d410e751c5d83e9821a224d3f16e13f47cf713d48ceb2920a917e2aaa085fb0e17eb597915e2b228e5252b4944789da6214e739ee50c29c2a4bf4cc29d4b0bf3344a88a91f14e494cb0f71925989d8f73ac182ae8b348c5045d8e735c494cf02754114a2b4bc94b2ae17ca387f15e23cbb22a334609511962fc679432666d87598634505))))
(br 190
(br 131
(br 133
(k 8 23 0x8b19e57c3591f0f759ca197b2561d67385f8cf4cc0c10e4759120725489b02a1cc668690c1204304658de1493acc30953a4204b5141266678608b53dc9f11f14624c4e8a4996196608688d628e619590e92a43ac8f1ee2821d2959592be6984099e1ce3ac998cf20c670a730cd31d624c274810e228c608b52f22c4ac86988b2245283499a24e294bf0b50932fcf7141266678448951413a52305a8d26895a1521774cc1bd41274a58548a393a5a8a08e25e40a654ab223e4989397e19e2fc938ad2a257cac8493dc15f2d4d32822fce90f719e449ae26628e358c31d223ca594323e33c25cd72be266758aca4e042aaa4e9950aa5b4448eb15a30541067182928a489d294c9)
(br 130
(k 8 22 0x1774acd31ee0d6256a39492a21827b91f16734cbc84f8e72b65dd594cc33d430bba8e6d93f139092304568c930c2eea3955312958bf1a2544bc889524b68c929650c4ccc327e162568db5ac13359c472923dc4995b2965fcb998f14e08e9f9d60c35648f0679866b85dc75a8e15932c7b8eb4cc4791f29634c6193f4941969993f1ee5dc6d8eb49c2eea182fceb2ae34d332b635ca591f24e06b4cc9391f1ae574b48892f25446995b0c35accb09f36d3516b1392ee9995b2a22245688331230d23)
(br 145
(k 7 20 0x282564162548ac87a91234cbba82a38aca26266b68998998d6ad84cd4149c5e535035860916184892b46187b8cf2e6748b98854cc5058314a6342bca38d628ebcace55c498bf14e44caf8f714b2aa4787b9d29c851c568a933c74867126a18bc8b99d250cac8af19a5748197126aa88548d31623d4818c31965452b)
(br 154
(k 8 22 0x32c544999ea6044cd6712523c2c459d6934c2a51f18611f51c5688324e75832ca940c22ab393f0cb2251307aae20145397933a6445193322a33c44a8610635c13a5b8a09962fc1a4c106d9125886120639d790a9174668b50f5124dc8c355459cae89d1862d420c711162941c49514e0a9226194393440833443918427c12a389622d45384593a34c6912720639c1c4691b62dc254bf1a612a668d114a2584995f19e4949f92723e294d70d318649c6b869a662fc5b8db2b4e71b65a4a38b719e57c2e8a70c2494368eb19a574548a522a248f74e451c6794316a14a448c111f4547b93f22674840c3ad4323e35c3449f2661a49d146204aa847c818cb12629c5513e2bc02b52334504c11d213e26614632cd1274568a72243ac818f72665546686d352204a90a31021dc748d130c224a51c9494c9)
(k 9 31 0x1432ce1ac5a89994e08c4789ca4a2248f8659ae1775742bd4929a47ca88c0b3295899a7e29615750c33c2e2678d22a464834a265cc9ca061031ce32d8f25c23d5b25610334c95a9615734d7f0e72065184597e175162818f525657a8e2aec38738474fc50ceb14b35c9384f86105b93a4fc578bf126294274b535c3f8b10d33444e5030bf19e458618d71a622c329b516e2fcca8f519e248498658af24e27c329771162fc5a9ae5484994914a25419ca92ea0a932cbc87f0de194608a315e21412cb7272294344b51164e8ad8aaa8e5acbb8c3182152da86532a5c49c8a56342d41a45506b2a4b11031122c4f50d70ca1b4608ad13e22c688b11ea2488e272524a705190a224538818c23442e86d0ca64a6607a9462bcbf0b534c59ccf12b0c935c939b61b65ac999d67b851c6b1032a4c488991e52cc5969266348ce704738f71d62344292551cbc85d182224ae9552ae2dc336898bf1d64188f27e49d670492f2304e096b322272aa8891ea5754304498124e4fcb3aaa0e29c8c31622963ad2556459c5b88f1165cca189f13930c7b8d31b60db1a48996a2fcd70658921ee2bc759120a6519030db1842bcc10d12a4c90c918f3dc7583ac4d6fc6993318626cb5ab68a824cb686d9ea2bc738cb0c94ac24ceb2242144912a2f23d5690a710451c8a87aa26ac86491512b3d4569a2092818b5545410c08a312e29c6d8d32065ec75a8e52cb69132724fc4ad1523e57ce9)))))
(br 133
(br 116
(k 8 22 0x6994e33c4489d1464a8a4aaa2cc5294115228229cbf0bf19e2cc5d9952e630c9591619433d250aba8229c5f8679962f28f8c90ad30c5046535c51c6993f45422c698a5192334518c12a258c7593117eae83085d8bc92547c34c8f0e627cd72862cc2ecc324624c29ccd12e1fc9f8c11465a829d3140c2cc6b8cb2861dc5258517e1965189b0b54fc55c668c14ac4ad0339c27c27cd30c289f2929dabe2a457c930935fc454c10fe3ac598525472fc4ace709348c494cf12b4fcf7)
(k 9 26 0xbb0ad0d23784590a0e40945992e15a4c4eb06f2552b1962ec3095f1ee47cc28cf1663449d14613a40c8d0ad17e498998c311f6844192513639c1bcd70f65a82451f16a2e82751f06933c5184f8b527e3dc734cf4cc2d55d09d5449284946194d27e34c998921543289a09393a348cf2a2194ae9250e4811572ba41499941286495790408f7494c11050d7336614505432f223c4d8699ee0d74ad1319e12a5f89f9a20d11852d49513a3351f06116d1363aca393a5c4c6975534695a44cc39d252ba3ac5f8afaa25292309d5640a739cc11e63ac499550ee33c19e4596234c658518d619e22d13022cd32c51f09f21423e658bf2542ec8f9ae30a564ae842b065d4bc90509f4943ac5da3e33c29d230fe5682ba45abe5e43593f11e2fc9291f29447c5d89d19623e679a21594cc6091524a2945d9024486b8cf08224c4553b4955913648ca69691474c42ed731735241ae92aba0a314b176338eb06f22d25246534bf039d874c49d8b517626c146a394d2aa2d4a1ac655c50ccf2922253314316a1766b91f4ac2fc2fc8f9162cc1bccb1361232fc3686507227c6b892a2a338b996aba895828c478b320a4c41bc89133262bca924545297e48cab8930cf4ecf705fc7589b1261dc5a93b19a9986b4c4c288911e25c938f719e47d3f13f0d633c9d13124a1264586f30433e35c7b97e146678950f72cc738aba861669fa8207747c6592b24624c2b88728e40c2d4f30bf3acd12a424e5f86ba2634459caaa7e1ae428a4a5650c33c89aae2ec2fcf3092a4e5384b9263ac81809d30d551523446ba8e64449d2b0da194b896d1054ec1169d92720655c95a92152b49630cb1d64ed3f1055442929290a15252a3e2824fc44d572925746789397e2cc539873dcc9))
(br 129
(k 8 23 0x13319628615a9c9ea4ec6950c3444e4b14c4c48c32aaa398b33c43898851ca0a9258c589391d65652711e5382cc9593e1354e51315e26d77033ca0a865e4aaa8e2ccc18932b244d571314541ea19b30aa3a7228ea49052465545999e0899791eaa390533c758d310e29c1951550c2cd571e64ad67139292af86d8a199e54810aa099e648a4aa23a4524c284f8c312629c418b31922ec32449cc33ac548538b132c15a2a57735a2ee328c32a267829cc34cd352b215223cb18872965542b87b18655c488712a2324ac9433442d261854a8e9582753909d30c5a8cd049344344c4992192568a93cc2a4f547c16a20c5d9390fe958478c218f4aca70c2a566185793633ce7)
(br 137
(k 9 29 0x1471313dc4d5a110a6344d498a2a2aec092709f2628f8619965e44d4d117e15a7594d4ecc396b1d62fc929792c650caa8554b196716215a698eb47c8a94b4d4ae86993f1b64ccb985f8cf16335d1f0bf3cd470b39632ba5e54729a428a3a465041169d93310a244a08bf19e7b8184972ba58c3f86f24a2c4518999a62fc6d99619e2fc668bb19622c7585f9b64982f2275351961866ba3e57436ccf0bb214989231ee9387b85ba4e19a5f835d271c49d85fa6629a8faae09526a33c92a3e454418db16e68a720a19a632c608852ae49c95a8e52c5f88b11e3449a91f3d435c19e1ee6ba7649ca1851cd732c68865af22ae5f9231a4344678d71240a19ae568d14e51f0950d27584686893a35c5a8f73cc33cf50a4a881a65d93f33c2ec4e89f3dc798d72863ac2549307b96eab84e9962828a892a3e1ea47c65a662665047b88f1e636c498eb2c45cc22cbb1d65f8498f73041e64ed1f31259c3584e99e6891211f49447d152465544cc37872574208589a2634196698db29a5b46b9272aa5e49f81b67a93b2ce679271574fd4112748c28cbf14727e6891224e33c6b9860b735c224d319e4c4388bf196254598812943d4c10d719e20cb55645dc5dc27cd11661a25fa6a2145293b28205f9163ad6b08923c599ee2ae6d8cf19632217e36c892562b4208a51664948f9ae26a56455cb98bb17e3dc9da8217e3d8d11d61774d4528d10f633c659392b28f9254cc13e4e986648bb9872964947b9411355ac4288d16616a1ee4e88528624c8a85a9823345045b82b9252ec4f8c935c59a7615a6786b94127e1366798616a504a388110a5cca18c348c504cb1570cf2ecdb0b73ace9)
(k 9 31 0x195614d48d30eb4ecc889caf2276ba88fa965b432d5914b256988f5075ab29287393b4fcae9550f52621ce17e112649d62745b8148950de658d709d30c494d30e21ce7485496a26a4e4d147c2a55d51c5184ed1f26a55c6995b414143454b995716e35c598d31e64ac989790c930d1f16a524aeaa22964ac4e4d1296554ac97932a22c5dc649951222c53516a15e618449ce1d64692b47c4acd714623e82a2a2764acb703ad4747cbf13555c2c4d32ec454cf095a0a1dcad95d26223479895a8e544ab8a32fe57c618c90aa9e63acac9794fc29c73a762b251d391a613e256739ae17e4ec618d13225ccad9431a628c9596d2ba664bc9ea2965448a99e0cf47d494cc50c959b62b6a0847caf9891865fc2fd4b39cab94305f8eb1964ed0527e2d46b8c3564a08f515a4ac4d47a91f3cc3cc5f9920c119679814cf349439d332d25e4494bb1773247597f0b49cea18ab94e2b4504b49ea25622a759432d258c7a8cb2821bc648a72fc0a4c30cb22a67839d2b24a33c8f89f14a2b453979186324d751c2627392b2f29c832ca195f2764d51536c47d5b292938998b13125a49c94926228c27ea48c20c229c4493933c2ed511d6574ad8d31a236d4d099aee5ac4ad5b30255cbc9252b22ae6782669598104cd7726295a9224d052b634c9c9792b258cc4a8e28e7589596b2e64fc478eb16656453a4e57c7482dc4ccbf2626244f98f306958d31d64e46b95947c7a8b50930b534c4195d2922c4988eb14636c6089b1ea1925744fc4f94e3a4324d70aea2a92a561b6998cf4ec4948f91a1312664e4a89792b217e75a0a57c9d8a39d22767a8bca9223c4ad7f14d47c3053519e2d4e712b16a7985fa827b85f91524e1ee6d8d312b3d46594308f2567995f1861ee9f9511d233d23)))))
(br 129
(br 115
(k 7 18 0xc289f29c5aabe2c4608c30a727c3a45a95e16b3a52f14a95832af22562bc8a95213d50c8f08f15e4d82f90b16a5fc538b126623c4f89b14a5983499e1d227c95a0e0bb2a5590c115f4ac42d43292414428951052c41f4932b2256578a513618489)
(k 9 31 0x4e43488913d09ca7a182b497929c9d8b32ee02fad6a097718266c668f32765fd432be4bc2fe9e9555242b45d9551023cd0b49c4cc4d4912a44bd73059d3d0fe36ca48a53064bc9a8f349c5d8b52765dc6195e14e12c6d8f53064149d92f1572869a977296564af93e13133d510cf4544d861a561670d30bb30c9f11e3495904f8ad30c30d672864cc7589314a52d391593444d4699121865ad050f332c30d0b09ca9a2d6a489c8c14d4a8813e9a9e644868a1624c5284d4cd32c52442c892e21869c9a6292a58488d32168294e15e2eca90b5a92534c789312f5647a8890ad0ad4bd3314349c30d3d0b12662d4568c30b129d350f527ab888a9351ea3444993d1169c99e8f829c668bb15e1056144bcd10cb4d4cf0af26a7985394a0ee75897a168f867a4e5544d8b33245ac9e84e49393d27d1f2fe23eb188f15559c8a88725652cab93b44c29a2d24d55127a618a8a9215a4ac4a91527a61c49889106af95d2965544bd432162be29ca59432f26989b2262cc13e9a95f32ca092327636ce914d1121a4748a923e294a586796a30440833c19e99a5eaa8a523e6484f84723e334eb0a193333c930b515a5886195157c50cdb0618cf59c3e8a715549cab94b16266c6d95f32c0970a3286689d60ee6795932446848962122668b50c9304504c3099ace65a2a22a6988f8cf1a630213a8f8eb22ad48b124e52ca18a91b62245c4c10cf32c4cccd04bcab9415ccba95d14a36caf94b19ed49433242d65dc748cb4ccafb260c34ccaaa2619e44c3251f54423e6789b15e36cae92729644c99afe9a8348538c12242bc8f8eb1a6458b4a9a26a5a8669d230cc49394f4534a0874a7a9586486889d4e4a88a52eab38612f65cca58ad136224bba662c44993d15157c4f4871331fc5a88b14e186478a89b62f26989ea562663e8e948d07))
(br 131
(br 116
(k 7 22 0x23e9a8c32564cc428c917e39c4cc49981192678a30619a65785f95227c2bc8fada1414ad4b27e21651c959ee1ce978b58c30ee4ccae9551ee214c08c913a504a590b126758ab8b51824544f8731464fc979b62ae4cc6193f19e89923)
(br 100
(k 8 19 0x2a43594a494cb17e998822b4478494cb2042742905327c2a44e8fa60419e99a161499eaa941274cb17e3ac4ccf705f24a4984f49299d0a49f8d628224e65b2223da90a308f09f4cc6a5152a47b8ad25e196408bf1d622a6dae606b2744b95714a334958bf1b650c4794e25e504850d495214a9295e19642cb592b13529d1f0999231f43588f28647c4bcd719e3dc3dc9317e24a758ce94128c494af2241543292513323e494aa88f2869a92f2461968583994e28e28c5799e0eb2747d09312e1f50516723e23e22a579d62a267851a4a4fc1546929a15e8291213523e4e95a688578538d10e62bc4d93a3acc3)
(br 84
(k 8 27 0x738be21c4e8af13f49466a8e49c97857a4623ca188b18f2be39d3907ce71623449e9254fc439432464bc7a88f0cb2bc4588a9d61ce499222d432c8992527a50c4788b304162338589963044e9b60b524428e338c132c6d87a1473aca590525e19685a3e18715e50caba4e47c4987708f95e214c89792b655ca183d17e26c4497b1029994b1b61b64588f93a6784cc6717e36d2b022d232f65f92b15e1844990b25e4fc8f8579d64945a8db3dc4942bc32d2516a0b142c5a8bf12e8988b1d60d64e8f523ea3875a5e3dc32c4f4b10cb47c28d4707b33c2751308f3dc5aa6a4ac13a26ccb1d622c5a9021961f4b98731ee6d93e27e27aaf8bf23e21692889a8e4bc274db08928ca195d0a0a4e17e9999e2825783b96a1b645885a563dcd7)
(k 9 31 0x4f4759431a947c47ce70a715a6d90514b2266786da561ee978d10c32568a84f47131e24c979791a28585e4d324a3d44f8499b660422ca393339c4a8588d333c2fcd110a13a2f25181a29991524a42d791623047d1a647ccb0c12d2414428bc9ce7587389f19e32c9195e1961f45f9ae1b6528738608911f46d97919e1ac1f4cb14d47c92817491344146a38eb1b64f8608af23c0fa659aec49120a1a6a5e4c31471355e53310a3346d95d04d47d5e4a70c325619c5f8c228e4d44996a0cd255230589229286993d15e2745a94a26a2d4578f520a504918f70a413aa08b50b508f34c5f9b6684a68bf8a3a8652c8982599649c30838a2a0d74cc770f536c7ba6a08f4d4668851ee33c6d90515e35c3688d17432c5a9260b522c275351044d46da5e19e3dc5789348c2bc8f829d350ba618b127a3dc95845a463ac2c4bf19627a6692a3486594733a56c4d4a689a6e459cf5019a6a8a89aa3e30a634b695d12a669253442869a9692aa15e918a509d36c3e95d14e2fc0e25899a13a308978b4a6a8a8eb27a3dc2be9a94747c494e423e39c14c759822149f0fa35c5293e1f4af93f2fe234ad8a312236c4992329633c8a84896212a51c4b9151b69c86b9a65744cca509f30427d2510b47ccb067a6634c9f91328e4bc8288511a50c6b8eb14a36c8a8951ee3386095a0cf1b639c6b9123444291611247c8588508b304528db22a296304b12fc1a26989d2663dc134c10c12664f8488892343b86999e1623394e13a47c2088514e48c7593f28e4549287708b1622484e9a26184a8d133559))))
(br 133
(br 116
(k 7 22 0x7f0bb08f96a6993f1ce20d4715f23e498a19464cc4cd2f07d09334cf71d62b4548e70c69284f8724fc3e9330e74542e8eb25e50453969304f72924c46593d0c20be518eb25e266609511473345691f12629cbf0d71ce59835c5f93e28cc312518635c7b8a532435c4a8c933c1827b8cf1ce47c2e88f8569ae6182567b98258c6b9490d73245d5891d692850d5d1874943dc892945252f09514a5754d0a519e39d3320433d23)
(k 9 28 0x4fd8f1556842e82aa24d874f4c292b27e346c789b2d447cd113f6546857925e50424a3ac67902102184c32822fc4f41024f5335348298909d1334f43928257492979030c5a88a2664e92731a24c812b434c4a8c32345f8d204e5745188d12a24c4e9a220a17692b5a11a13a1948117e5e4a09ad30418633c689051a442839c911347598d2f228ca888d1963045d52427460ab20a72ec699332949186a4c123e1ee419271ce28cc125629c5349432cd325e3dc4289b0d31f49f0ba48c498408c13cc414429221a631247c81246554a089310a5689999e15a4cc95060c952b46115913e24c8287d2565742e8f735c35c204a70814cc4787f10a504a50ad1825f86991f17e28e13a6997648c499a2448828a52cc204564ab88f2864bd7313f61427699a7a1ce9586797947c1ae2e88111f5cc9392b27a9285747d2fc4948f93f16a4989f892ab21854105da3e3cc7588717e4ac938928ba688738898fa50c4e92d12e1ce998d720a2ec9781ce1c97e7b8c106b91e32d250328eb0cb49ca19132764b5331362aa9595f11e4bc9ea620ce23cb50c110549c75a3e09e93127e6597e50c9592f10e174498bb13a2d4799a2a38978cf023ccb10a339ae0fa4b8eb06592b19c8f88939c2fc99a7e17e39cf7057d4127e6593a0d732c9596611e58c4997328e3cc9592d1363dc4188527e1f4b50a097e6694a13d282659131ee21c5a94325e24c9589399e919520cb33cab95511230433d130fa27495893a3e24a5d8929e651c9f85d94e1a22764fc8987749cad89b2e62044492b28651c5d92f1e6102224d71268a832d3f15735ca38a70cd5cc958bb1e64b48fb2a1ae618a392729247cbf11f3ac454f7061a566b467941226102929152142fc928cf1ae3ad050d70b349c518bb2ba1ae3e93f2a23ac35c938bf2a26588523e224538f7294c9))
(br 137
(k 9 32 0x61c2be5649c93d1669d9691632e651c3d54b2be1d2a6825ccb0ee448a396329661c4085d1a43fa3e2724ec588b330228e44a826989f97e21c04693e658b5106224568c91022446694d0be6788b1252ecad8970ee13a42a4e16949cf301165d8a92b6a09ad34263c6492d12732cb594d0be294669512b224c8f97e30ca593327634d570549762cc6582e93d22a2f885196af95b2662b43184f03e976478d312d2fc2944592a27e598a389516667a8231240857d5723e3d82155512a0aa9293e0ee1a69d92d1025a84ec679126345a9a124e63c8f8a0a7a51d4d05288a9272a4c393f1664946586599e27464a8227c5a9b60e92729d8a099261855d152aa282454ae96731e4fd4719e4942a4b515f1ec4f892a3e30ca6ab206593e2986d8c22663e899a3e23e4595d17e2cc27c8f96a19222c478b312a2d45f8771d21a4c309d1ec504bb065a4a93861a5a9a84e89f1864b45f91f3ccd70698c351c4397705f17e22d2748c05897727ccd9510953349283ba664fd1f0f359c5a4974d44795d28224ceb06b85a9a633c8fa762be17157cac860b0e9d95725a9289d89696aa686791f16abc82a4b55ac758b315d23e5f8116ae97e2041f4b31822344993b27e33d230a918279860860a769984cc4cca39d63cd6b324f7)
(k 9 34 0x2ec9994911f30c2ec9597e5fc18244aa21126795539c1592ed335e41168fa8e1124b85d9ae4e4648d116612e6588f2b628cab84a8ae9ce35c499251965ac6493d1164d44d49788d16a2c4668ab9861d6224e71432c62ec978f318224cab97e1e66b8b9a662664e49e96711650d4b09718651cb5a7633c52ccb47c25cb31511333cc9c93b4ac4cca592b1ae30c688c92ba4e4ad9552ae50d0513d505151432e661c9593914630c6495725e35c9f04941dcd11823344a8bf33e8f89b2aa574ab93320a8a9411ce4ac5a82ecf31d62743598632c3cc459ae5ec4f8cf276578a18554e714741420c9f1a2959671662664149d97f2be534cb0e74d42568a90222a6786094e19e22a5d9432ce5e47a8ad14e494d70a929428e5498130a5d56b26a4ecbf8816a4cc9733125e49e9431a2494a595f2ae59d1f12523e758658d72ae47cc92b64e4a4a4e16b26657ca0a5623e9d89f1463ac6b8999965e4ac94925e2b49c8c94fc5ac6081ccae84f91f5acbb2ae9d9a308f64cad8648c128c5ad6326a25e7993f30e0bb224aa93127a23c749692922a4e712a256598162a39731e6959692724b49f8e91ea5448f93d16657cac9352b65f9790959922c49895113a2b4534c12f256c9295926a4ec97a662d44eccf1491ce4bceb3dc256828b514e4bc749432823446185f9ea0f72bceb1964b52300fea39255ccad96928621c2725a9ae26c6588f2d6554a5905276186758d127e8a85d93e266579491d22cc23e9da5622a919410b333cd31572e62724c49395b26a344519414bca59430929271a68a93b13a2d4af13b4fc4ec930af1a6a48eb0eb48c968f50af32c5f89799e3a4db)))))))
(br 78
(br 190
(br 131
(br 145
(k 8 21 0x16a1b632c7390314e9c8a90cf0cf11c359431ce5792b322224671a62dc32c2bd390e6544499a65b88b1023dc6885b8f65dc3450b0692c4a18b52b411eab9d210e3dc658e716e6085881c99e50c898a706896240c7910336ca88f721622433ce70db3047490612616240c5a99e42c7b8811822eaac88516e5cc33c5b9b60d27a87493939c7513315540c408b78db2662045784a9a20e4b58ea0f2ad84a9391b622c8315554440c3495a286c8825a164acc3)
(br 133
(k 8 28 0x159554c896b2a208e30cd11d634cb48894fc608b528652c08e8ba9222e3599d3025cc6783997312e14e3f8499a215a518c11161961ac239862d4564d30d33dc30ceb05499e4fc6095750d330a492730c3b87f182294d899d3022c47b8cf2e62d48f13f2927489f89399634c5a88319e50d1f0cf196286609ce2922fea38a399656c33d432ee16a6194d11e47caf8d335c27e292afaaa47c458aa9a650c4ccd714949c27eaa9ee2924cd770b514930d4d0a71ae73a5608529ca58d30ea12a1bc8b8c31a4c88eb1a622cac8a48c2344388890c912e3aca90eb12e438a49d21923aaaa56861b2a126254c10c119419224ca19592aa344759528a8304c928c4acaa8aa9967386b94a0e232cb10cf186304b183922652c939151a26543b8932d541)
(br 139
(k 9 23 0x33c11cc30e61fc2aa8195e2dc6b8e72be1b632cc09a62b657d4b0a914b32d670731263045b97312e4e461ade2b69f8a1ada1ce15240cdb064a7e658409ae1524f845ace4d46986593919e578aa8d31ae19cc48e912e59cad8c31825a832d4b2dd150ad9632b25542a4b488929c6257908ea38e72da758ad8618af16a2b4609852fe5e5031a63acb68a5aee57cb593f5243244d456996564528af135326ad8759755cc4e445ac619230d430eb19e6986993f2dc34c5b8c32d457cb58eb5251f1352b68984f84f840ccf13ea096303544c2d4579a6aa811d4118233ccd8892dcd6820c6999e11c648a712e2a49f8c150c40c6996f2fe2a4bc8c15dc32ce704089225440c7928651c648d30cb11c4d98628234c4194b0cb14c5049b0da1e46186193e39cd70da1dcbb99b35c738d320644c4186f0b71fc4f8738e25e45390506925435c8922c30c28239c3530252cb789f0c31e5553ac2f6aa9631ce196648d31162b4a584f96e186758b51555ac3249ca6a8f93e3243a8811361bc818570c65accd91316b29c1d4d12ee1ec184c30af34c1a63ad4119530cb70579927386191a2b61e4b51ad33)
(br 130
(k 7 19 0x116184a88eb11c5ac73a3e564af89989f52c56475af2658524bca662663d9a60d639c6094e2ce2568f86b1bc3ac54a8623c29cdb1ae26628e659920851154e44cc6913e1365ad2b3224a95115924e758478922921a48b191324286ab9b6654c3)
(br 154
(k 8 19 0x3d4cb182548831ae26644881a3e30aa18152b39962d4519031b634c619436043ac47c998c332c5a8c149c28e39c7baaa296a18bba664fcaf96708f8f256c568d754447d6962c4f94733e57cb391f0d750cb78a5aee49c2ee61a06196549ea31651c3b99515a5a4698c111249c51ccb10675af21a640c5e4eb17750c2498166450c13e5b8a39551a6588a51032d47918216e4483c8c314a504248c120c51cad1ae89a264ccbd98b14e534a18db2be31e36cafaaa2aabb8e72062aa615571154fc7b8999791555ed1f11320657d274e459c99833d271475dc62ceb1ee4e55511e2b61916a4a3a66a593f0af32230c148892d2a18a8981099b52372c895b18134555061b2a51c5699d6646e5431334e4b4a3e2e63522249ca6657c689672863047b8a511e898bb9510556449c94b27e194898a56144cc5550311f6a4b38cb39cc9)
(k 9 35 0xc93ac30c4fceb0cb27c57a663a4478999ae58c29d4319e22a518608cf186818608cf2d44cd391031b62dcbc8eb2b615e604758d319e22d0315225ca71961942143aab259cb483a5032543acf7030ccf604c9ab615e06a53a563025d58b2720eab1a8e0db3dd3f0db1963045b8c32e693856ccf1828994b06786795e818891523dc688eb1a625419eaa89514e5e4458c132c324678a909334c739791d65b84f95b1a222c2546d1821ac5b97914635cc306788189f32456427cc930c27d470a930430d791395fc5653f5558b09b0aa99e2aa738291390ee4a9af32c75854a5650c33d130a956c62c59da9272a39776d5330648cb524524b71ee62cda8712262927494a08b3a42a830af21944a9c914a624b4959296a882aa9996e0ea608549ee15e528658b733c32cd10a736c6183dc548a75544cce715526c5b8cb0cb33ca58aa9b6648749915d5950a392a0e74e46daaa2aa7b95b2a2564ba96237e28e49ca18a510627ccf06199e4ccd886da8624cad13f26629899ab215a38893849304184679ee34433c6195e1b63dcb10af14ec59ea3225e4738870c936c565670c128c36c6111e1bc2a50307b1ce1c4499572bc7b823ca93ac2dcd316749c19635cb744c1526093950c3d4b10cb0932bc698f511e5bc9f81ab22554bc9a20c21068188b2862aa6d89313314b36cc90cb29c32d270af28c52cb71a61392c51314b624cf068979064b1699927162aa858a26624a1864ad21466b95930d150254cf0cf35c4f96f0cf36c338711821a633cf71ce28e5246786715a36cc31a43dce91a25aa8227e52d1f))))))
(br 137
(br 123
(k 7 22 0x1732dc9309322e5d8b11a62ae35cb507f3449a8cf0bb16d5dca688bb3626a6090b0d10bb455411392c44e5312661766b8454d316e2ec51d171a2644a09332d53b1332824e4b313922e1766884291220c4788708d3cc74845cbb15f4ec528ad26620cc90689923a4930bb3acb583f83c9a65989d9ae8f8a098234430541136448932565ac3189516e1466984491611634449102294569331622d425c8b8f22ccf5)
(br 107
(k 8 22 0x13332c5194d2de59c2246a5032b44a8c10db224bca826154705da8eab8a51272cc22c4e4939572b29998f11e1bc5d8cf2dc3251f2be08aa669c96919d324748ac9124acc2a76182798938f6192154458e92621943f8d312a614608b31332ec8fa1609ca763c8a69331a44ccad13b50447dc110b1334e42903c99e81991135206bc8ca9413a440c9da565a81a442912216c289305da3e9a89aa762dac08aca062662d5730ad08b27c47cb732423e6984f96e23e5d85dd5533c2d29aa8e1e427c2d4bba3ec28c94e442c658b1a3e74a2e10b22a9595123e282ac93332232432452d552ae2aa998bb28242c2ec9ca625444cd910c95645195a2aa254cf0795e4c3)
(k 9 32 0x2b830c569a65d499879ab224c3381e4599a230c9c93b2d61124589ca662b223cbb0795c45e46927c34ce920616e40cc947c262458b536c9186d9332e62ec7488f0db66d410458aca665b8d118223ceb0974e46195f1066547a9751125549a84ba668f8670d31bc6086913623e3b852c9998b1263251f4fc2dc7f0bb21c1a46491e23e2dc468871a249c8188f1663d860ade1768583c8859475549c8d326a16e6199615525ca39d627e3a44ccb750410a8189526a304a59692f21767588b14a1e42ecb71d2196598830de2d4294224b716a23e5683896615a3045b9d2166819a61034cc8598623e4e4f31033d42cc5d8ad1926893e0f65048185ba6642c5993b1d23055b07f0ad92e478b30f23248598f1351774cc65abe16a2945b90b27649c9ca7e282749b68b85b8bb2862b46d85a8c323c14351d411a436c8514306936cc90c315a2dca594732c4cc9306f08945c2dcc926aaa8aa869a8e9884cca39ea28cb395f2624fc6894b12a2d4618935e43d4b309992a32c324ad2aa5e414cd11269c82b44483d96e23cd330e2c4564988ad3220a44b9792d4658932d6272618c91a28f850ccb9966142d4b49ea30d270771a2272192a395b0b51e5170b330c568554ba93b0ca56d17262534691550648d150c1965dace56c4e579296a38caada64447a8226aaf84d5552b2938ac9ea818254cb3a4cf)))
(br 143
(br 139
(k 9 33 0x19e9fa1652d5b075a766199f1a6618eb0a92ccc18f717734c10d4b5a42ecbaace2d44ec52cd72163ad8b2063360bf8c356d775d4a5a66555491332cecc852d4914b5a56d0e25cc4cd791052aaab9951e62e64fd710615495dc9d97150c224aa8d72e65b4b88711866e49db0258c39d5f15f2ee7a81a624d3b2aa2d45b8cf28635c81a92a382166988f0d656cd18eb192e6883196192c18931ce2a439d430ad2cc2dd730b31dc455ad19d6c45ccc30a91926886196a1127a865867a162766988d0cb1a6758a4a960c90f225cca91516a69d4b30c2cce714b3d53f2061d65547b8f30cb2866b84f90333c33ce70454af225950392ae3cc488d11260f2259861a22b4828c329264a66ac89d89d96e2d4e90cb1492ec1a2579b71060af40c4fabe4fccdaaa2064a85d8a39e6328b70f315a458c0842ae2da88187916630c5d96a0b722c5dcbb1862b23cccb35c2d43248b5cc6bcde8c32ee998aa8cb12a31632cf32662d4b998116eb58565031595545a9c51d232ca486bada6054b09536a6253b0aa976738aa93b2667b82b240ccf2862da52cac95534d850773cc99849ae619e688c916d2b239c749333025e4aa9961a261a2a19635c7b8e709d94b34d7317633c458491922a4a54e42e61a9554c9332c09692fe6149f8c9af256c326af87598605b30cf316f4fc2bc411520825a4548da1864189f9ce2aa5ac448a91d63d85d94330299ac608aac6b49333026a4ce8aba7ec5866d5517b13366c9f94709f22c22cc358c7b84fad639c65a7214358ccc93f2ae5a475aee09f186b49a92fe5acbb96733a39d3b1475d535)
(k 9 28 0x2e69a9854d55f1ea0bb29d512e213ebc87b96a1d695875a6249cb38a88eb1622d4499791a2ad8ad96e1e64e53f2ae52c11279a6613366cc48f7564678a893f27218529ccbab23d44fd2b2f22d4564eb39caa8658658a72e62bc8915a1126992b414176b59590de5249f865a663dc3b97313334d4d0b51594cc5698913b2cc3494b19e2ec4ec9f90539ca69ae1633cc648648a73acab95520a1e6ac8599ea1ea3489da721c45694d29261811a53832c418a75ace71d63d43d4578eb0f32869598626a19c3895514e68814e7993916e619a611632a68962382344988e925634cb545430ccf2f2a385381165499e1a429cc94d44d5333121470cf1ae9995a564ca8771852ec7586f1a61a65a93e1d6b984fa5623424e2b4c89313826543ca6a33cc492b292564469860a612b30c791963242488b0bb1865bca717319427219495a4e5c4b69510c923430ca389612aafb0a196548538ee32a30d330b513530d97061a8e3249c9432661955909aaaa569e60a398633cbf87111e2b4a195709235cb897b4d45a88b0d22ecc495925652cf50ba986324d11d28182be6594e4fc3794b19e3ac2866791627e698a59ae19e1d2698931e62be6586b9169895903244114333ca89311d6539971a63a4388b11852d25a81a44595a44b0e2561a65a8891921b475a762b21929395129a4c42866b8eb1a61ae6595713ea48a491a0a75ad7315965429c958b31e4388458b512ab481e45323c4b8b599e6189f89faea4ec569850ca2ec2a92b08719e548564c31624a88912b3245bcb53450b))
(br 122
(br 152
(k 5 13 0x1e527186a399e50cb59791e649c2a5490aaa8eb79711671a50316e3dc49d35)
(br 149
(k 3 3 0x1495224ea4889)
(k 9 33 0x2cebc8b12962dc548e71a230c99850c891526587b9660b75047b8aaab25c4b695f35c1eea194735232c6194b1ae4fc99ab64ecb498903ca7e33c938891ce684b89811522ecbb89f9ae3364ccc595b1a229cb79a12e26045d9e65ac4fc35ccf52c565990932aa15b35c378832da25cc5a665fcc49571332ecaf899a4e0d6b582b4db32657cb58b707227c3d8c31965986b93f52c15935d332e673a920aaa6612a619ae0d42554710e0c99969993b2c6358d11662fe51c679712ae5ecb18833125a4c589d8aa8bb55cd899d3125a4a3ab61aea59b6112918a39e61762b26b9a933a2d4618cf1a22cd155042824cc5052327ead93b3dc56c5486daee1967387bb7233c344b30b31e461a6a09199633d5515552c738b7a763dc9a91e0baa925e5331e65acab835d331e65ace72c61ae9a867a964544ccf71591e691ace28e25c689772ec3585d91e4cc4989b22a5e4234cb36c2248b0bb48c2b4951021965483914904889b12620c4695f2f2a49b61024b83912a23cb30cf1ae3c8cd83d8bb33c9f88d1a4564b513f30432c9f06791627c9f8d110e2662ec599812be51d5b22a55c4b8af30c186ac835976177564b495211e9a8a0a8e79833cb315b2be2cc11d3b11e5d9710db1a44f89516a304f70a48d74cc1bca911223c9d89b1761a4b49cea1a2e5445dc51c2a533554cc8c33122c467941051c690fe8b8c32d62961862ed170cb14735c45d6711e348b333c0cb10e5edaf1a23044f89313636cb6a825fca59772865ad6f0b58a0ace4895e1a206b89224c1c8950a75dd4108d49c418b314667867afe30422ebbade15545d6b56c12e20cbb1863042f86f1272ceb796d2d60e4698598a652c4fa7622e5bd5908ba66196a388b0cb27c6887f2a430d5f524286aca2a1aea8923099959554b18d48a1af2a39511624ecc48a91e419e2a430d4715a2040895733634c6b8c117617634991332544248410e2505554d503)))
(br 149
(k 9 32 0x8a82ed4d1a65bcaf94729c454c314b03094e30d553cc20a7bab65441827b8f31a62920528a9ce5b4a8939362073a4e82abe99832d471a63a4b6951302534578e76544fca38a313b49cd889315e294ad8db1ee5243dd4d2666b89c96a5041ce35cc90ea2825d9990411a5a9022214105912621c41ae39d475243c8d3554529c90a91cec289996a19634cb78d741435d3b18562435cab97f56c14aa4aa22c415535cc945418629c529574cc4f8999ae5fc698c92924ed3905793b22a5d8a096a74a0622a5445d8f72b65bcaf93128241523103081a8e66cb9889276938e928620aa48f71951922ae82915286544325994cc1572a4748c353455d55292b585ad2730e4cc818d31d221c278c26c41ee4f8499ae525411872d64cca4a7e082952608e90c2182a48549922922664f8d709e5d865a8273828637a8e56cb19710bb3dcaf9572762824393f2465ad6f0e92be15f35cbb10626c598a314930427d7f0db49c27c291e62666186b8691861c869a7e16624ce713329c5a4792d50b0bb32a4c45a94719253445569282524d1)
(k 9 43 0x9390330a13e448951a64fd552be4ec7586514a5a450434c33d270d31667584a99652c4ed0303b99e428328c929517524294a19412069c809b45c6da8e5a475a82ca8659160b71ee8b9271b622c518930f652c5996a27e918819ce53450d510a4a826d4a59951b657c919272aa4fc0b524e6095727e50c7b8db1362a54945c524e714a0e7524cf16b14a6588505d5411434fc40ca736a6149d8652b47b8eb1ce32cca8a53250b0a38a3aaaa09230a189f16935c299630850ca294cf29632d4114e1ee4795f14114150d470e72ae9d8a1b0a14935cb542c49d7912356c9c9761551965e4938298d72cc5a8c113933c7ba2e22445d232a23ac85a2a081a8e9387705d98b18634d3351ccf96d2c61e45897711e2cc51da315f534b78e92ceb98998a3a4e568b9aa224ead881a961ae329b10cb61c35c618d316657cb48932d429256a86152b5a1620635d351731ae28e9a94d16a5789399e15a266266b98c395a6b93536a2b6b5a7614749c2722bca71265448a8d30c209f29cbb1662c46194b13314e67a061ae458938c357c9da0a14e0aca064e467a8e4d4a594d49caf9430a73cc4993b1a691830443a16216618af26a5e48288d1625ac9193617524e554ad0ca454698c126a5cc6ba7e1ae5b84d50316e50ca694922a758415490b51b62dc82a76654bc8f30c11665bc5b93f1e6538851764d4919271492bcf708a854a6651c429ee52c658a493b4fc5788aa064e440c6593b2be5cc7584948c7993534531))))))
(br 139
(br 122
(k 9 29 0x35e1d5af2eca59271ee24ca4ad21e61683a861a6a3cd5706554719e4eca4ad25c49691f29ec1891157292cc93322a5d4b68af85395b16e1c4839711e648c8a8ada263a935155655a11711e62dc489b131a2d4b69752aa1c53d053a7a468d208d36c02d5a4a787113d5c4bcb5a1f4d89990935d42ec752ce348baa8e08d125550c32dcca92326aa0817630c23c144d736c3e8b51a44f4c10cf0b4598819960fa234815247992323e655890f71b6688678999822ed590410af32c4f4b68c15243e91f13b11a68865aaa196bc825aa3b2a2045689b1663dd670be19536cb704f12a1ac438812aa6b83e8871476bc5b8931622049d84130655d352a42046d8cb0a71030be49c8f2ce3dc8f89312a39c598af1e656c4f825c5785f4d48195b22a5d4b698d135554469960b31d4d75e49d8678339b614e7995b13e09f59ccb0cb64c23d3b3441d42d23a87d05a244419ad27656cc48689e647c9eb521e6479991245a4688db1962044688219e036d331d44a89f25a538f330c8509f20e47ccc8b490639c658619e635c4893d1c432c4f89d9663dc2f8d710a548b51e427c5786b86b2ec3f95b1ee0f2679b525e15e4b8adae62042e2659621954f4f31492148f86b91e1624bcb716a1c4a50b70570bb1552dcb390734e6c4b5af26842b59933a6141e6a0ad22bc9da6a5242ec5b91f22626cb98f30c6528a91021062dc6793e17673867a5e2d20724f8f31ae20cd485f2961964084fa7610e4d9490a09765b9821e613667b1219e23c124db2344ec2f8cf34489)
(br 131
(k 9 23 0x206618af1a242c899391b639c6d87b2724fc30c9729c75a2a15e8286510a14e5653514a0d130cb10c33523a4578852b42069e92f1ce4fc9c91326614e6194915a2bc9b0d49522bcd709198608a30c408731a22b4eb0e72d4254c108335ca588fa161ae899032464cc2947b11a5787306b1dc4cc9722611ca590b13347c294e71152164d8d732d671030fe36c5a94b3261352461bc2d86a35caf0249622d48f14e678930af1b613d2bceb0721e4238e70fa1b64787b0cf1475243485399226cb49132162066d986031344b10cf0a49b6344c30d119eb197f1ce1dc56af218638825cdb4e42965398207b40c578c110220cd70c929435c6791f12a39c8a9953a430c1e4d10ee5a8ea26615e6586186795a1866488f0ea35c2bc8312615e4d92f40c14e819135ac33c7f27e10632c438c114e1bc5cc9998657c89841a965fceb07f1863ad0b09315e29c6192e2f824ccb074a82998b19361ec5889513330c52d390c33048f8d719e19e6d86793348cb7)
(br 143
(k 8 26 0x2ec5a5352aa3cc529761769a8ea1391258703a9a2578648661663cc5f034475555d50aa9765d4a493d59c3cd2d1351d6344a70aa9d6324a486494e9989a8b34ec1353acab8a5266598c95cc8285da9609f3ad0b0eb0afac64ccbb27e4ec8289d8eb25c214a507524c4bd4b2e61824790b0932cc2a4b10d67381625792f3ac829572962cd031392d4324266649a255c49864a06204345593260ad9d69aa9e27aa4881a264e427a759ce1d6324a49132729d879a16618324f30bb304b70408932165d93b0c152c2b89d90609243873a6627c5a8c30be2dc4cc978a50b621c4a8b716627ca70892065e4899392665c59306b0f62ecc990b1cc2dcad8fe3cc5fc99a7e276578338ad9e64bc9d9926b82fe55d5915a455a910353c56d3531227eb589aa720be59c5ad4b2da5253d1692e2c99051351353129e93957c5d46253d2724d4ad9132169d8605332b24ec1cd4b2dccb)
(br 130
(k 0 0 0x0)
(br 137
(k 8 25 0xa39922a4a795b2eeaa832d552ee59c42af248c2ea9fa5a2941ae48cbfab257cbb9d53565e4b99335b42e6ac99b2466e444a762dad69752ae5acbb9933365fcada664b49186529e4ec428a51335e57116b2fe64d6915928e4cc564ab8bb554b50cf32a15aa38b535a294e904cc3a99e53cbcaaa216ab9ad14a1025a94711a5a49f923276a5851c9f8c96545296d2ea6b44fd713264ed8516b2765c4554cf4e42946486915a3045d8c3054b2a4a835cc92065cc389812d23a8491a94ec689ad1124e45aa7a2f2564549692722d24486db26276b98d113b25c40ceb1e629e4ecbc9932b255457cd732c5cc52ceb59c2ecf70acb2a2c49f9b53725acc98d11ee4ecba98130a5c44ed694b535)
(k 9 30 0x24e51cb58a3aea42ca7867b5a3a9b919616d6ecc28cb276624d69750ca53dc510b3dc2dc6d96a2345286d95514a2cca58eb09532c608f70b72aa1031d4c91b62145294b7145d4b525a56d4106da464b49395729252c4b848c2dd332d22a49c9491265fc5fd3b3161acdb1765e4524eb26c3ac6d8479764184d8f359c4f8919ee17673816e759352f248c67a9e2aa15e648b51066d93930c2966788318227c528b50d63a4798e740c4d423c5e4b709b25c74a9e2467b86195520c52c9f09b59c9984d8db40c30ce71813cc9cae627648c9990308e2d4bc86707959c9c89f0c333c748c10c33ac0f26196e2467b896895206798b58f31493ac9d8a51362d440ccf1d2738448d1102234a49032b62aa1ceb39792d23a8aa8351ce304a92722945a97653839ceb16e36c969891225a49a836ce91ce2d42489f20667879169344618759e62aa5d82ec751a22d5491334e4b318b0b718b64c604938be2eaa7a6a2945e48d0dcaea53cad8bab1a6c5410db4ec30c6088d2ea634dc94132456cc9b5a5b5551e6454a595705f40ce084917159c6d8e714a7242096d2826c43898108f11a52cab94f1ce45452857a0661cd88c122453c9a95516e36c448d112a60c73952ca83594b27e56cc99692d64ecaf98d2da614ba8bf9472be52cb496b3264ed710818f3114c08e7276204498aaad24a8ad979295a90831222a45d8491e6598c0a7214aa484ece735a56ccd94119529427d030c2748ca87986b20661cb99230eb206b393f4544ece71ad1d6a595f29e524454a7af215b3a49c9492cd8932c0f6818bb16e2d2338cb1863243987f15b49cbc8658c90fe2d45b8c32d261c57a8e10349d5f0afa4e7982bd5b2fe294c18931ce53cb89774fc32cafa66276206a0899b8aa4830d7110350555044afe1ecbb8c31273cc225034d46545dd1552c4cd3935d3d))))))
(br 129
(br 115
(k 8 26 0x81524c2864aaa0931bca911e0de5989513317655451c858410ca4bd433048a86b8150ea1043186512a2a4c111a4d4a70772945ac9a8d72cc3f83795e1762cccf1412e657c408baa8ea481bc678812ae52ca49ae228791629e8998cf14a18c5489305e2543e8b30f257c1f92f11e09e648c20d7166748810f25a89194930c27642c758730f228c4a8b122a4d46f2461fc5792f0813249b2b211e2bc14e61a2a2464183ca7a2d66094b12a15e6b8771672a45287596215e2a4cf0752d507)
(br 107
(k 8 24 0xbb14749cc88cb2564f49694b0bb19e52d3b26a0bb4ec859431434ac518c11b641c14a9e95b2162a45548520e28ce908732c4a8548c122a3d47d0e294a59935107565410a095e32c4d4b997644c8f93120abc851ccf0fe2046094f1552ea5d87f22a749591474c50b10b114114a30bb36c8f90702b8fa65854a6a12633c8a89509e49c8f86b08a1cc3f90726a32c690db2bc79a661352b449c5f0ad1544887314f1f4518af19e4f85549388329a654c292b1bc4391514f2bc5487d09b41c1f4cb06f33c27d1323e28cc909f03910228d4714a1661ecbb99e2bc2bc9a8751064ecb99b61b66489993527a534ac9e60832e66d97647ca70c11221841c4a505f1a427ca0a761d2bc8cf1025643d49e8f23cc9a96a1c520aa48f5061504b894d13328c29d9523e4d432559093ab247c7913b3124c59112b44c645071b34f428c711051e652cce9591761b45995122647c989355e4c3)
(br 103
(k 8 24 0x5647a90529261cb59631124d4a8996539591352cccc8549962aa3a89f0a916c2a54b12220c2a50b18730aa48ac8a3a467a830d3d0db504ad9051063d44f87b176246a39492eebc82ec8f2254f16b0de52c8593b0a0af263c9d96721641a86276332a3a2615a5547a8892765248599b2824f4a194b55c5255f14133659ca6823c8948c8593b28628623c5aa924c48295f1492cc4f4a3885aaa27ca917918689820d4f2b658c9a94913e504af8911122625dab29389a9922162ce548a1a921a4648894bc16a978891622b4a08a909a92f112654ac94d15eaa99206ac99472461520f2619961522bc490cb186196aa87714120cc48b115223c528b525eb3854440aaa2d4cd9892c61d46184916d07)
(k 9 30 0x4d47930caf92b0c3524a38599e62d611cb38832b61554f5230c21f4af8c309f5645552b292658239922c44ac9ea861962f2a09490af16748ca18b52929e8752b64ecf5216256324192579412ec3b88a9663049990b13e9791315f0bb2e661c478b33cc10a3c959192618d496a1dc25e52ca712f3acd10a715930ccb12b14d3cd670569868284acc342d1f16b2b2504a38ad1064ac5ad491362ec24e48c792a2504cb12652c858998af23e44848ca71362ccbb89310e5488f93524644cc9276a784f84f52332ccd9772b64ecaf90b23e2d4979d207f1311d23254f0d620c48d5b25e0cb29c9f0cb50c29d3b0a7414cd90b2be9397311e26ca891336c48c9586bd232929998656c238eb26a20c8a95104d986544a48ad0ee21d7911219606351c16d2f1414544194e1fc3b83b9d664aaa18648ca6ace0f226a648472ce3e9431d229428e658932b654830d230cb2b49aa7a064a6a6193d0ee1fc528a91068f84d4791a21965496210ea584a96a0379925387710652c758e914947c588a916a608978c9106af86191f1622d441836a8e52c8f0c9091a8e618a515256c3789a9620a923cc124e09229d3d0fe29e2c4cb36d07))))
(br 133
(k 9 25 0x19e19e688eb0750cf30cb309f5245a83f95a246244691493044c52f04f8b51a4bb0829764bca08831823aca91693cc44ca79b617619e4f8cb1663ac568c11523cc9711f22419ea788f9a2504999920db2ec4d8931462aa3094d14a2a46591512a2cc32a67a5e304758b53a42aa93a5651c2046520a1d43d94b0de26c60882a923a43b89999e5998f28e0ca648618979272765ccaca6611f1d5312a212e96893b0a52cad0659665289d9491d247c408a52b223e3c8772d444c5695b186524c28891365449793125647cd88e61d255ca69692b66d48299522a1d26592d2da12ea194b5041d49586508a1261266d83aa9232c1bc8529a7483a83090a624492b22aa448439520811bc6d8450fa2d2549412b22e6a492d2561524494a32a292a7b0a14a2a4438c347c4c5052ecd706f2823244a95b14636c35e48cbb4ac568b10bb1b62ccc1079a76c386dad62aa8985d96a4b42265a898a92166a099e1312cc214db17644cd13dc192a089509b33c6088936a4148a98532a61c564a38a32464cd4f0a3a9e4cd6b25a0b30a9166204429767488fad21d2cc874992a18b10e92d4e704d86799636cad30a344758379461f426cc10930d71b6478872d225cc30aa952ca8689592da544618608c35051529a1521966d8aa9a258835cac8cf256534a929435c6d9512d507)
(br 131
(k 9 28 0x2962669789329a16e1cc1926592e244bfa6a4143ad270ce1cea185ba460e667829cc90f61d4b389319e3f8e90ad14e30c378710523ac1c851cc31e43e83d9d251865a5616e7b86586195a4ac829ae0ea5283acb70712c4578a483999e0972bc8f9492c6214eb13932c1d52b051a721a4d710626611c414eb2b4c313564429c759120c88b759ccb0fa5444488f0b739c7ba4614674874923304951150c94cc196a0a7a3d48f86591f39c3388f1822c4418c19ae28e4d893a463dc9794310e2bc29ccf13511e33c931331bca90d70a306b9464a9868985049a8af30c5b89309539ca58f71d21dc9196aad8670e61bc468932d65443a8c92f61ec59c5555b0c6534468930be998270fe4fc3e856a261411fd4b11e126a18d6a5647c282a38a0ab6254589d611f30ca388327219ea48a90ee29ca58f52e6978978cf25664c539673dc5a9a21d21d412e49aae0a71a4f514733c55d4d10a15224d050a714a28c5685198633ca68b132c35c28cf52dc1ea9e8f719e1863a9515242dca894b0f755c3f87b94691895867a921bc3e8972d663cb98d1192304c586796222a6186d4bcdb)
(k 9 39 0x2aa9594f27e48c648930c114e6046493f27648cf70af30ca88162324af0d22144d9733dc9c9592f252cab8c12767b88f2e24149a9592f24c4a58971621f43255716e1fc6086913b2d4429b62d679859a820a74acc312b24ca793319616630caa8811555a4648a9262344428599ee0a74f43b89d9ee6d8555692769595949c1ee6d8579869f85a8751822044988d07930c30cb729e7a89f92726630cd19952f205b8b52aa6d8c312a1d52727e1dc59939504ac85e4f32862bc64a5e2ae6e454a6a4149894f35d1508a8d136c5d95b29e678378b53a496817b2d658cb9a4e4fca5879a461dc4d8eb167282a39510b3ac6324d494b2d24e46b93b1d2276a3a9e9e95913d3dc1663ac578cf13e49c234cb2e657c5a8d71e630cb49394f4d095920aaaa2a2ce978bb39c5042ecd72f25446594d2ea30c679331cea484ec9aa9e2243b8ad2560cb52c13939d3b20a9984f4e72a235d352b62b6ab87989dab22dca59054fc12e9aa864ac0f26189e92f13e739d608519627c791621a45b8710ee3a4448a920a35caf12f2762c4a78eb2d22bcb59053dd150539e64ac618eb0a72bc7489f0ee3dca48ad14a1f4c915f16632c619332564e4aa9a2266a68362a693b1266095729656ca89310c21f4a48b499635c648ad2565da3e12b11f3cc679591ea26cc313b3dc30c9c97618660859a9e224748a90890fa30cc90c329eb58276678f32e65ac5a94713e24c4d4b33dcd1034a7e55c9d92b14626c7a8b11a253ccb0798bb19661d1f13535ca395b29e33c7aa4e08f3d46585d8d74ecb98f32ae6d86d97728656c13e30cd71463a437a7e2766796b0d71963484fcd719c52d570ab9b6344958b32ce28c6589f2ec27c7f16253c35d270f6235330cf046ace55ca393f1e649cd148c0cb3cd1f3ad13))))))
(br 133
(br 116
(k 8 26 0x5d8519221846185d9b6146469030bb1634945e44501d8bf276378a53dc6eccf0d72b61e4519231b640c9d8c22628a84fa7e5495f28e52c9d92313b61497976154648bf23e4fc8389f13b0fe24c8194625c548ba8ca2947b95a0a330c950770a9126294ad97e254738f7206598658619d68b85753b0452ba9890715a5b49f8a4a9e48c45492aa21464a85198607551d270d70a324c738a78ad1367254927e56cb692320e36caea8229eb494d30435c61843a0653c8986ba2e47c4b9070a339c1866b8ba1869185994a4fcb5)
(br 131
(k 6 15 0x1ee0612fceb22648c9383248528c5a8b10a312f3ac349861863acab9261868f8d628c2fcf70db1fc2fc8923e2543a9150bf294608b116a9f818c3ba824bc3c86922e2c4cf0678955046b897182494588b52ae45ce7)
(k 9 27 0x39c32c790c24fc9787f10a3ac52808ce71962b29393f25a26c6d8eb2fc1e45a9a230c29413e5a8f26782d4bf17f2ea60a9217e4b822aac96a19e618db19626c468eb12e57555058ab205539c5f982524aa89714a2143903055914a5554f12416a678a3182568568568c153c5a8c30725d839c7b96a57c6d85aa8e29e1c8eb12e09f2fca789b3045d8a55a419c9687b9b632c1bc4f8610ee26c19658a8e4b4499ce1ce5a85d84096a294cf0b520a2fcad2a417e548cb1d6204678650aa2343a8850bf254344ad1151366083e92e19e618d20ee20a5684b85a95aa7839136186249690f216a4a85a95232c2ec6197e294d705d9022a42a5431122c4528c914f34453c9f1172cc1dc932e612f52c9697e0ce58c5989f17e658bb85d92e24c9d8cb3cc4b4790cb2ce29e5f93b28c25c4f8892e62b45f92f2fe608a78bf19e1fc6b95739c18c4f8d715a2ec688810e64bc9d8b52ae60c27cc30b145c598599e61820ea598d739c39c2a4d70d70d2658b32b667a4e15a39c528b31022a4b18850f25c44993b0e71768b8973ac10624ea78588d129e2b54322e5d86094619e598f3059982758a49ce0c150c679121ae3c8564126608e72e2a393e292688a3a5a1dc24cd714a286ad94f1665f9ee9282b49fa2e58cc797d2ee294939571961fc448770cb32430c4986725a1dc568c909f32cbb1173cc30c6484bceb28630ca79272be92854996196608932fc12e5f9032d424c3acbf196738414bb10510a254398932a4618549622b4818b53451f03e8d724c6793f0cf1ae6595724e14f2fd1f1994b42765d8cb25a276678a316653c2fd1f1d60bf51d274944fc4f8a313624c9389397e47c3498619e5654b2fa30c3b9992d25d4af9763cc608db13b24c6591f2e655ca795d13e16655cf70bb51cbc86597319e938eb45d13)))
(br 138
(br 84
(k 9 22 0x1fce719e1d6659130cb27c798b50cf3445b8224eb2fc344c93ac7392f29e26c3ad232262d4818d119e3f8939ae2182fcf31ce1ae658979d63448194611a45c5b92e20617e758cf16e838658d12826da2e2dc4192f2261e6ae93920e36c6b89299213e3246b94753c5a8ba8db34441c8999e1ce1465f879a4e17e838b512733c28cd707f1a264ac609f33d030eb17e1065b8419a226c5a8810cb324679030b117e36ca38cf16a4fc2793e16e45c819aec38f20cb3cc32d1714b39c8f83d4db41c4f4838db2f23a4898d12625548f8831ae3cc73a0628641c9796724a35c5f91f24644d570598cf32c3d4f31123445f90749c67046a7a14f39d3123e3243f891a4e4fc4b94316e2fc6d851a0e1b689865a4a608505170d153c9895728622e9d92f09e95b5cc4393112e6d864a7e1266b8658db304344b71171a21623cc8f9430b445d4124a11a112658db1ae3288a27a1ea3accb1e6918689472fc1253cccb23e56c5b8bf166345270b99d6345070f30c140ce72bc48c5f85fa2635c45ccf0f32dc1a4918af2623d4db091a761dc8f8f515e2fcd103e92739c978919a224c2f92516e1629d8db3acf7)
(br 100
(k 8 26 0x23e53c65a2e0ea56cb32864947481648d0ca3f9072bc3dc610af26c678369261bc11a5994614f2cc1253d29c3ac7986d95e29c498e73340c31dcaf21447c0eb2cc7395e19c5193f1361e46586b30c2cc6f08a214bf0a31ee3ac9f07596635c0ee519071267389f14e55c244f710a40845cdb10227c890938a311224ce708148ca18db20e3dc4ed1330400a4c31dc8395f10650cca96927a5792324e7593f29655c5389303695e674328791264bc429b627c658cf12328cd10cb12e3ccb7)
(k 9 29 0x187103276b195115e4fc4f52713f5ec40c5b23e50c40d1320e2767b84987915ead89e9e61021e4b7081923226749360498f64bcf313e41c618e90d626cbf0970a72d4919250ca29c6b10e14e2d87b0819ae49c8b91f32c5905a91f40c7393e26c39cb311a19635c7388d2bc5b86597e226224f7044a0e45cdb19d0a41969d92f10348c9391f36a44c3d4899ee1ce4b861a0e0cb27c8991209730cdb09511a3e84d5231ce51c839252aa4ec27d31674790409ae2247b8db0ee4f44689b09f2fc5b89214e2bc69126124af8b514e29eb387d2e69d87f2aa2dc4b93f09541c928cb0a316a898bf0e747c30c6da5e1ce41d270419ce918898bf3dce9304758164af12626c419132061e43e8a39462240a341c591ea5a49887d226224db1312cc4f82cc819862549a9d10ea5f44492212a40c8f8e21b62483acaf11236cbf0af3dc1ce3dc838989b62243889113eac845d7f254349820f736c8186922e1dc4f89533c2724a8931864c4838cf1ce28c0e74c55940c4d96a58813e29d1f3025a4939412462729d9d651c678589b655c4e4f50a332c5e5030aa962348b70eb09a9d617ebe8934e4348b728e162818539960f74c47a9b65785b8c32d2428658bf12e17e4895510a4488196a68829c8d16220627c2c53111249c7992327e11252cab94f27e8fab21b628c8989f0ee2dc6892f2ae33c838e70551224f4918db20e2dceb4e430c8113f1860d253c2728f93127a33c7388310249c81986b18af1a25049506593b14653ca1844a0641c9895e27c30849102b48928798e74e453d032d224c4d96a1791649f9412764c4a193d2aa2face96924644d5101ad032622c83ba3e2349e8690c31d436c8324e50c5f923226608658a710345c8f8b70eb41c4ecaf17e44c6793f3a4cd)))
(br 129
(br 103
(k 8 23 0x3b8d11ea41c34413e7a8610ea25e3d86b94741d8929a654489752c64d53d2d41dc851e40c24f4b5162544950791ea6d85899623429c8915a2b25f46d8cb1a2a484c4ad27a44c4f8569122c4bb09f0c33d4ac89210a2c40ea56a5a27c9192f20a348448b50b120eac9632945642c644ca786b0c233893224564c30620ce5d8b326210c30c989052b65054916a6688b83785896a32c9195f1ce5252d12d50445c4146f2924c44c4bb1ae3392f09da7a39c8992f50c16a5694e1962625d8853441b6b1a0e16a3446d8f212215aa092f20a29c688792cca9)
(k 9 30 0x18215e658a527650c668668e70891ea5d4418af12225422579152608bc9869e883ab219a598528a919630428eb48cb030d4f27a56d7941d350691824a8a0ab241430c29ea38f332c519433d4304a3a5e2c62f2a38ad0cd3cc598e727620ea195b2b2939626695b2765a4d69a12b2534be94b2aa4b44f9511ce35c838a398627a6090516650c97a9216614753c2a434a7a0ca6b8cb13d30c4ecad1353d46d94e276ad859a5e9881953d12656c3b8ad1ea1fc4d8f31865a81172c4cb0a593d276538358ea6189b51c2c4830b124c2c4eb16620e2c4ad1e62d4d11471523346da260d706ba9e10ea4955127234828b526a2c46195f45d4729a14f3d53b06194e24614e6d9631263ccf52e20892b4409ae6141d55529a1ae29d350d72d53d08ba8e2cc618b520a534a092d27653cb993e29ea88898a3aaa525590f31b6a184d54729e29e9d8a90b548d3125e5d833451c8b94b30ca733657c498a51ce26c6d95113d2ea5446b94f1824c46d8b50b52825da7622e22e9a98733620c4a97129a57c3f9512626587381d62b4a08691526094eba89514732cc586d2be36cd09792a2224328771369192f061902839133a449c16261abe4f4ab86f0b620ca589e96613545c9f14a2a4a1861855cbb4d4a593124e50c55ca8a7a14e3285d9ea63c3e9821120af45d3d2a249c3f8ac94e4c4a199609e9869a92f53455449cc353c15a9a98b2ae53c9894327a4bca58619765a8186aca5e1767992727a5f4d103795f106758a741c4c4ad92f4151f))
(br 130
(k 7 29 0x47c4997313e29cae9410f7634659764bca39312a29d8b129e18c5f88f9ce28c2ecc327e2cc49c2ec50d272b624cc094914a7b8b13ac2cc8f8a31a24c54b0f741c50ccf0af27652ca78c319645c75a46292504758c117e2b67b8af24627c619571964ecdb)
(br 131
(k 7 32 0x3d45a9170ee3345487b2ae6782fc7b9ea3044295b27a27a4bd4919a2b652ccf0cd19eab87722e44c04e4bc9c95127a56c348c12c4648bf1863344287f48cdb24e12e3dcb70cf1823d45b8931866b8a195e18633ce723e1a29a8cd182324bd93f29e4945556347c3f8689ee26c5188f94e162b98a529660447ce71515043248512f52447c931414f439c6196e1dc29c8113510a6d84bcc306158c6d8b727e52c4da2e44ceb)
(br 139
(br 123
(k 8 30 0x2cc8988995725e15e919831774947a9492c65d8969232725049f95712e58cc392f2926784b5132b626a799362463cc7b12a09aa2651c4689f0f65045386f24a56cab8972ec9793f29247cc12262a49a8679ea62ca0854ad219e9297615a4193914a5244986793e2b66884996e29c59d630a7976648af1d24bc5a51f30e5cc4aa7639c0ea59cbe93d47c5f53f29e24c2f97b2820bb47d3b13b5cc27c5cc4d15e25c9e8a549456c9b0b33a44d42ecc144c2c4b196e0b358ce72467585d5232764e43497328e24cc18ad9e63123d8679625fc56d4925e58cdb)
(k 9 31 0x1520de6095516e29c5a87329e5247a8c925e2944a89f1362966195f2e62bc324bb0551a4979391363a8cd15225a304918b713619d350895cc3c9630969629f8a51632144b42c4a93d43d54b0a924c5d47a85693d4b43d8b196e4bc619390f226c528c92e66b86b8b3272224ad8c31922c45285519a24c3c96319e5387a93b182a48ad8a395b2e65249d89b5d45d442b1235cb199d2724bcaf36c2764994910e2dc5a92f13630c3c8732b23245289f2f22bd2505a4b12b21e464889182524418d71266d8bb226254679960a91ea32caf8c12ed270a705892a5797f0e626c2bcbb29658c1392f17727a58c9a9590f2254b493f56c2b65789729252c9794736c52c9e8fe28e4983d4a597649c9c8a927e58cb314725a898d73cc33ca58658a715e4e53b1e658ce70810791122dc5542bcb726a1d4b114a173614cd13b304548c91851854d4bb1692053d0af0a913e538b10bfa7aaa8851ce268ad8a526c36c494b18af2ec52a9213e899d62b61662b4eb12552c428d713d24c3ac890491ccb186da4639c4a89f92333c898b53a40cb524589832e65ec899e634416c65a7e2c69c82c49f8cb3ccc31ea1dc44d3d18253c9d94b0589853442ecad342634a486509f2242ecdc8ee1824087999219a308428ea13e52c44dc514e4eca4a7a2d2102468a79061e43a93d15b3243b98615219260853ac61dc2c48939c30c6585495e2242bcbb0c31dc324e717313f554c11354f44d09d9751e6c28b8a7a2048994b25c14e4f4c31520ee57963226749d655d1f))
(k 7 20 0x19e9d87d13e499ae9d9230309234eccf12a65448d870b512627cbf0a95e44942fd572cc35cf31927b89aa4e09f35ccb1d619519649cac8c930e534f347c15a9d8b10f626c7a8b324655c8f9861350c95a4b98eb3dc438b324e47c4f8cb18648d4f03c99e574db)))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x5040094000000000000000000000000000, 0xb1028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x11000040014000000000000000000000000000, 0x158b1028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x1000040014000000000000000000000000000, 0x20008102150b1028400000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, true), (115, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, true), (148, true), (131, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, false), (169, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2.result
