import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 2 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2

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
    ClosedState 0 238 (0x10880040014000000000000000000000000000, 0x450151b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x80040014000000000000000000000000000, 0x110158150b1028000000000000000000000000000) :=
  ⟨(br 162
(br 145
(k 9 27 0x2dd3d4acb18c7182214ac97f0d34e4204638539964d4cd10e27a53cc88a10772c4cc8ac9821e42eccd19673822d3d2565f46794f14767cad97f2c619aab8308b7a7a33cac97f644bc92a11631cb30853345c8b115a5ed2b2be304bc9590d34e43b93d1392dc418cf1922cc5d97e166c1845a7e15a56458d392f60da5d95352c58cbb8af0b19922f2ab8c2abe56461466cad5f45b8d518233258cb693d334bb0a11162fc669390764a98b041272176368a1b16286ac85dabe698bf9572f25644994b16d4ac55caf8ee6dc20469ac636e684af8af31c58c955ecf717f0c754ca792b2b658c32cbf19a57c589572962bc359472a4182a39591ce4fc3b8b6a9e28eb1858972172408659922c629c549591625d8a59852be5b49e8c92722562ecd51ee564c71631b54ac7baae1a630a5789d1162e4254b11851dc275a327e13acc93530ceb0ac8bc9592fd7d0f72b26148b1852dac19470bb116b18c888b53c5655b0b95bc0ba5896e2ae58d9317f2724fc182a7ade9e8468e715211a5786927a2dc58935334f3)
(br 165
(k 9 24 0x58ceb19f35d792f64e42be6b94767414a6b97e54c5e53d2b659c58ca9a561d62c6ea9ce1a62b4608b31c14e4f712b3d442ccf06b8a52ae64c2cc69ad259c619530d32dc625b31892a6d08b2ac61d6a386b830b425a4a38eb5f5c129e1427a8a1ab2324810c118e2dc324ac9761622dc538ba0bb16e59cac8b14e4b314325c624639ee0b150ccf021354529470a11622ccbe87b8c12549795914a35e4f4c93ac0aa448f51820aa5085d90a4082ecc108139ccb0cb0bb18651c588cb17e2948b19e3dc608972b423456852b2ac586ba72214bd8619d6b489cade15c35c6d34233c4f5530ad56458d5f1aa59c859a63061ce2166b8f727233635ccb2f64585f0649ce6046997b3423dd2b2de27239d6719351c0cceb1631a622c6b8f72de59c4911420c34c112699ee31c1e5950c210685ac66042ed5b0d3302ac869af61761662b9ce07b34d6713925c22ccb04699558ceb0bdb3658cc094736228e9eabe2cb0a1765642dc5d8d630e4086b8cb182564c912e0869c8ad19b5ec25cf504597d35cc39572ca5ec419674ac54d471472f2564ad85917632424d2b3ac18f66c4998b0b34ac4189722cbdb2214f0e70ba5d8a12f259d911062dc598eb18e2b4a3ac65480a464d2b12a335af0ba22c568bf19e24c5b9532b231264c34c4eabe61c14ab79872b222daf0c130eb29ae392b383ad892f250d6315918958cb39c918627c5689d39c23c5d8cb16e19c978c30d750cc395706b08135d2b10b1fc668294d734c2e4b1864a7a758a792e2182045bdcf4ac248b2afa2b4af9812b25e44b9673dd49)
(br 175
(k 8 25 0x29c2cd2f1acb358cac9d62fc1750716e0ba2fc9e9ae1855b4a795e25e7b82ec2ec431d659c66a162bc3ac9f1ee4d4290b19aea98cd82e89314e5d8cd2de41c174c2a1627c759a60c71d68592e29e59cac93d2a634cc30d70f72ecb7b921ee568858d71622bc5b8930f61ee5d9536bc1aeb18cd1631632b2859a62bc770614a14bcc98b72ae6dd7b0bd9a65f4ac89318650ca999610b1aecd96756c35c3ac609832b2334cb8c71ea2b45b8d72a61d645ac6bf85a45c88d0ee5ecd32ce4f454a7230e58d47)
(br 180
(br 154
(k 6 17 0x369e62bc5645faf62b2b18b132659c50cbfa562ce5656f0af33c64cc703d4bb58cac93f3dc2f258d4330a6990713f51c2c6959d607bafe50cacac631cb28d32ee5bd39)
(br 84
(k 7 19 0xbd8f317e334508b70f21fc5996f0c3ade6b863879ade858978b397e3046b9832b224c5b8a119ab1879a7e1ce3249593d0bb32c5f8d722c39c7992e08317e624978589ea0bb51c452b26444b867256798509661ac6395e2161766456327251c6399e0d742d070b10813066695927a284eb)
(br 34
(k 8 21 0x51c5f31e069a8e7984ac5da8e33caf1853dc2950b59c295911670bb1ce9585fa164f42ed472b62ce658eb32464c56827c8d15a64859b1e0c92348f1c451dc113a17427aa38f7225852ca1663ac9f89d38233c6998f112528a3b8a6844918518f28e1625dace3dc3dda1322176648a38c29925f93d22c15ac799a2ce1621622ec58d2f63d8518e14a5f8c79ee1e67a93d0da15acc856b4215a4e43319a30ac88328c719622c9e8cd08b274c91045ec738c32164fc8396334a4e4a387990b332b38ceab621675850cf31ea2cca38eb2162f8a1a7a0e7186459673222ec85b7e335591722b230a9e8971d631c5c9911ee0f73261767395a60483ace0b39125d9931861ee6088515a1e45c99233481)
(k 9 26 0x35c2559d41cbc8b328e4f4b399913d2ec7a8ad1991c12b4f30f327a50ccc99606b98e322758c115a2549e902654588af4ac31cbf0958618ac9d6b195b2ce4a895aa62b40213ac950af58c5b9e642c5bcc90eb2ec2843ac9504a3d45697d20e2149c9ce2fd851072ca3cc5f8c9a5e2e4738f5322284358b72ec39c35cbb2162cc730f2176588c992a1ce3ccc495928e9c8bc99ab18568e703d31c8115b12b54d6f1b40eb3cc211662163cc5399254c254ad18560ca193925c2e458c6394e2b4294bb09520c5f85d8bf1b45b85d8379d6578c79835e4675650cd2a6679990b3b264ac6799729e58ca199d18e4bcc88cd0bb2fc1a8a565442c75a0ebd8c58798c334edb8c715e0cd50ccb36251cd2842db7624838d715927a7587055b5bd3f0812c62fc2843897f31e6492f1e61cc5899b31229460a5660c9c86092a25c2ecc761422c52ab25943cc66c812f2cc8599633acf71770215f45c8b185219e528850956c4615792a62ec2727046092a25c54d6f095334214bb2b45bc6d08d30a5b4c89390b4254608b914a2e8ceaca2f22f22c4ac94711a76cad6642fac296f1422e4da83514a694c08cd3227159534c4e41745b8508f25645f82909595e528beb2a16e308cf94710433ea79532b22956f30214ae283c87a4a8490beb0a3484a83d2c41ccc1061324cc8284c3166304810c72e431))))
(k 9 27 0xc318e1660934ac758811e650c418b31865d8c712f1542cd3558c6b96f1654fc0cd2ecf31833ac3dab217c31e5d8b329225cc19590cd56c85ace1a60c358cb68caaae5945c8612922a46797615e8398318e324bf95b1ce06f17e16caf0d616f324cfa8653c578552b651c408f558c4f84e8b914e618ada925d83592a12a0f2669a6322c987384e98623466a7e16315a2fcbb3dc1fc669630cd34cb78af1eec19e61762042ec9f12a2745485d9161765c93f1a62dc638cf28ebd82ce568abb3e61430d5904695ea79e6186a39390c235c638cf1591e66eccf96739ccb19b20e3cc20cc297928e60cb680848d53d632723127b9973ac272568a397e62458cc30c219a498c904a8bf19a5794967c59983152192758cd98e15e21c9d1ce286334658af1a6524bb0f32ae58c154b30b324c18cbb0f31ec2cc409ce0bf58c6b0cd0ad3cc69aca2ae102b19d6052185893dc0f62dc83ac66ba560c72a4b38cb19e6745296d1d634c2fd851861a6a486390217e4a84a949274508ab99219217e7996d067214408bb32e668678bb17e64c648bc8a5152704ce99a56832c6999a2545c8f530a1865f8b3aca19aad983292958ac95b2de6ba16be953)))))
(br 159
(br 154
(k 7 19 0x16916632cf30c35f49b9730739a55655b15929e5acab96315ec58c719e036b6e799471d22c45397719e31c598af1ac3ccd318b48c48c599ee4e57337634cd88e719669c919c132a61c9b96918b55c6dd3d2b62b6a39d61924e507)
(k 9 25 0x53d932d662451d8b2f665c66c69a0e2b26b97f6945657724650cb98c2ac60b5152859432967a8ac8ab963694b5b7a21650db114b2b21ae21458d4312e5fcbc92a5dc254f71b76642556f0b31d6548a399a29e40ad22f22b23165ac658e750c246749d62d6a3b0a09518e33c618eb1cec296b52c14b13a564951ee39c2c8a594a33d8519255dc50cb2d6cc8bb9529c84e4bf1d242c5c8812ee2863a4850f555cad88596a306548cd352645b518b55c7b8e95cc4b8d717e16b6154313961c294cb18739c9b99121617b21634c3b8eb6142556b2de2a5591a556ca982b2ab8bf0eb4e46b97f694cc8810da30650ca79530f315e69cc58d716e3acad953564c896f614508694a515e41c3699a2a65ecf75a42c42c4eb1ee39c1d69c96362d230ad9530af48c309692fe27283840ae6d286d1d42d65fd5919e48c6b85f8a950cc98f73d56d1ad2b50b3d46392320e2de1e46d09d16a408eb564da8b6b2216a7b9891695e4658a51d716d1ae50c6096b5649509517d564369892fe324de99a2b250ca9b0a64c18b50cd39473226a475b0aa5848c66ada754a59c1635950b92926a86986d1ee524758cd182137564b997d1ea61c3cd5b33652c34ca59ae658d30da50c799532e62927b95b18e24c4b8eb53daf0612da2187b8eb1dc5243ac775dc42c3bac630e19a369371a63dc6b8aca96204614a514b2dccd8eb196ca8614294e4bd86083f99a24c32cbf18629c358b118e162758e915334c35d3719e578858c30cb2b4b98859a61cea19391ae83aca2fe6146389315a34c5642a50b19aa198918553cc997b26e2daa994718b19691834d8b5ccb785498b5ac53cb5a962161a636aca35a53c53cd52ae5a42d69cb0a3165a8c92ca758b59962e45b92318530d3915a1cc63897192272368bf1730d6698cd16d54cc38cf0d335c9b8a92bc1ce8596b2a68387990b0b28b535d4b5253d))
(br 156
(br 154
(k 7 21 0xaf96307bab29196f1793a4c28e71623f9c90c241cd99c1246758759962c6a385c8d51ce61cb792328e79862cb997b50ca79476743dcaf9072fa53d670d32c61ce3ac4f9e632cb59772fe59d6915f5941d61d69199b28e5ecbeb3a58cda96955c2d267cbb96f2e659d8533a55d2b)
(br 178
(k 7 21 0x528d70da564678cb52c564b1a861ae33c668b92c630c451ce5ac432ee0cb08a4ad8528667cb697715ed785daf62861595a5853cc4dc7706f55c14b2c61b55925e1a5850d31dceb0c2ac68385babe2e61ee52cbb8af4ac2e5590beaae7994319e2566b86b9965480964bc8d564af87d2f23cc6a8b7046afaab8b515733d99)
(k 9 29 0x14b53ca39571792fc27d5917763da51d25ecb39432561a4c48e7186734369a935a19232c5d86b12a79989286548d526e31caf8a19ae2b4678e720e30c35460da534c30c5cda551c2cc6d0b517d3cc4b9773666247b8bb19612ac78a9192d6865ab21761aa798b11a61ac618cb0d357c568798bb51c2c55919e39d230cb1aa2c41ee6a8af14220e459526b43a4668b1176354b53ad6d05ad575e45dd5f29e075aaeb68b6b021d6a79520a108215e549aa12ad283105892a2ec5688d2963dc450eaea83081525092ae2b1214b0a59a63dc6b92b255a518614aa79672be50c1c5ad5a412a4587514a4bc61875b7e6a5590da9e8b684aae60f717925475afa2ed6317b4f45f56f0a7afa9592f0a18cb09d5ac3dd7d53c5898325e17d53d2b5a42f22c4f327a51c658c92d633c4b8bb25eb3850c958d32e6b1b0e1067384a9434dc08f58d6d27a2ec738c72562ccbb96f1963acb5a4629e1d62d232cb98c316a41afa61c6784a9ae4bcb58a3b022fad085a90a39d4b05ad731631a679a9e39cc39370eb52c32c5aace2ce624850a3ad258cb5a8629e95832d672969188a1d652cb383dd733cc60cb38f758c958e716d48cd51630bb9162ec4f8f31ee39c6382d54730d4317318e758c919625eb58659631d62ec598c716330c648e71ee91853c798ad26e2dc978eb12a2d4beada42873a96ac824c3b95935ca38c912e48c324eb162186678e71593dc3dc5097612a2846a4d53cc6d6142845a92b39a57cab84bcd68a7a563ac7996a5e448cc78bf2ce2dca79473540594acb58eb1e65aafa1aa1aaa39572fa5643109b9d63a82ec619aa176a38651165f43a9592863ac6d5b41b48d17967599)))
(br 171
(k 9 34 0x19550c50c658b698b3462fca78d319658cb5ab235ac18f71d61ea51d2b0ac89319a2d45297d28eb6b2a204c89675a419528eb48316ac8f750cf52f6b68b6b4a5ac564eb15953cad9795cc5a4d2a962b2978d50bc8216d6ad2cea862f233abe95269450c346219521dd9110b57c7598712b2fa306548f519e159675432f2a589796e102838ac97d66458d6b16b54d651ad1ee4bc2d4f32a642c54c34ce941c3ac6992f1e63dc771075e454d591ad58c42c759ab18241cb18f753cc48d53221ee448ad52425635a85b822dc649c52b26243684a92b3d4af8cb12b5aca982dd2b594ca8d53aa20e51c569652a42b2409a12fe324418af15a2ccaf9533aa6247a8599526546a9672f67b83dc12a4b9811eeca8a53cc3985a8a510b2b42945aa5617ea38408f6698959aa2a430c859ea31c67ae61ee1eab289552c1aa22cb489536a2ec509527546186a8c13cc5e54b16d2e62a44a94b1474acb503f1a9205651651aad68548da17935a5ec3990b14a31ca597f5cc294d51a14acdb8bb2ca6f464b2a75854c69885a5622ca3abe2bc3acac97961ccf8c31ee354c48c129e5dc1eed298d2f259cc498360479a929e830c2eb16b59593223245ac7f4f4ca9675a4df8ad3cccc8e91433d4bd85654361caf96333a51cd4875a9233c8395b05a5772be32d43352694b58eb28e0eb342302255912fe1a6b9ad26cc7a8669e65ec5cd470f557cd49954f47496733a958bb83d8c893e30cad8cb36a958ad2fe5ec107524bfa56a18759d2654b18f52e659d7d0759472feb48bb2c63dcb11aa27a3221871430d31e6cd9a762cc1a7ac086098618e32c5fa0e2867aad2564bf8ad35259cbd9632fa56c57d9d5942fa759653323047b8cb35641c679952b2a7a6a0c31473ac4687b2863d5591353dc564f32d656ca592b36a35523)
(k 9 34 0x5a442859614256224658d72165e4d396b12b05d58ce0a86b489719a2d25a92a16910a165852ecea8b4b7a644549a90c314312b28662c759a63dd4f18f2b4c38c48a90a95a43ad5f1022be54c679956c46181b469b626f4bc99f186714be95b2be4dc678a92dd6305b9690cf1158507bad240815ceb70457cd70a428685ad6061ac65ac4319625cbe8ad16e126959c9524bdaca0e92041aeb18ca9a63dc6097d152a19a139a1eebc8529aa4dcd4973312254ce949604594698cb12a5e4c295f2b618f34c35d6b2d22d65497d1ee1a6c29230ba33cd597b2e6a78c8840a5e684148c9a922cabc8d510b5ac6198512a2dc918d358c3a4bcb2a2ca9b84a97b3623a45a9632ca5acb9985605a5149036ad2c29921ae33c5f88f1d26c4d399f2865297d1932862fcd4a9225c6198919659c5699d1c57240a53dc858c3126335693066a4d88cf1a958cb79891a90b9152528cd2ce5bc7b9895242a42b48d3045257d35aa787b9632dc286c28c29af16e6a4d7312c0885ad61a9604b5af6b28950ba654bcb1a32a28639e5a4c89a934a2d2e298105236edd9b116e5ad63143724d797b5942fa604d310a25cd08eb2d69b8c912f2a45946f56352410b3622dc658cf674c38eb14335c16e5da5eb287b95a2d425eb2ad2324af8b2ac6174bd8d68ea286b5867549694ca9796346545692aac81835958535e2a4408c90c2ac66dcb4ab2a18639b30810da2fa638a912a54cd71063252b185256d5831d653dc9b9233d434ac08e93aa33cb58a93525e47aa8e1ad34217b64d8f2e659cd9b02302ca9231232d2b78d093e2b4648c9a8e25651d5302ed8162d431653ac5a454abe2cea48106858a48cb304634649d6c08a9b562b43a54708230e678648da57c918f75ac13a304b28b70fe20cb996f0bb17e2dc4989f2de6cc859a60b534cc71b330cd724617624ce719e3ac2b4b29ee1963dcc953d3d))))),
(br 138
(br 128
(br 154
(br 188
(k 8 24 0x30c6397724636d5b09b14518552d3719e8187494228a56c770b095b16e54867922354509ae26e1f49fb2e2b6688584e71aa2bc6997e2b60d74dcb799f1aa264508d152ccb97f674206a596163c40cb09330ee6547989d2d617eadae61b652c2eeb0a7e34cba9962b6515271632c2af852d5b0bf39c6997326eb3840c478d32466789d04eae6618b0854a8a638bb1733242bc34cb319231c5d90f31e6882589b28430c81afe28a36ccb50c28a698a594540c618cb32a4fd071450c728a59c991e63545b93324e5bc5f9616040f250c9d2ba59c0c961c9d28640cc085932226545296595590ac881952638ea99e3547b8d12c63cc3ccac92f26e3dcc904a8f62445789b28a354c30371a65f84fcc72b22fc6a92f1ee3455b03098e106548f70a939c34d230c332c79a962465b83cc6595240cac8a10c93dc6a8d32ed4f)
(br 172
(k 8 25 0x1815149784d1ce204b78b717e59457ab613a5988b13e29c275671ee27a6989737250ca78cf04e98622c134b30b32444f8a199e224274b10cf59c5b8619231ce08a4b9912e622c69996b085aaca2fc790b23720a730c838191b6144578b71661e63e8910ce4e8711621645f95d2542864e8a29664c8b094527636c678b7296244498b317e594ae8c3072254d71d212e39c791032746d8f32c650cc30e21862c94b2ba0cb28617c168512ce4ea8a22453c9910212e43cb720e12232cd712330e6785a97e3dc2c24497647836c1ac9e88f2bcc8ade204748b31ee52c5f94f11650c5d9921b609d50c919921236049393f25e57c40a7a15eb085bd9956c5dccb10339c1a6818f7126584538bf1ae0047396a332b289506252cc7)
(k 9 32 0x1cea789f12a30a3326499d29670453d3d2ceb785a8d31ee15728e3cda929e1e65f8919d239c206a78e932ca90b195234c8199e0b11b63ccb189513734469b5230c6958439c610958958b091ed4a9e50c50c819d252c3093d6c41aeb0827464b3e152658971a648c6197353ca589914f3a4e093d0e6ec83dc12e4795d20e6f4cf98b0e61aca92e6b09851327042ee74a6e6acca99d192e48658b2ac22c24e93d0e64aca19376e421e3a54328e264a58a5aded08a79232863a4a5b2213a4f45bc7b8e93253b04e8b7324b28d117633cc88951222d41926b99919e5493720415b4f44f4e92a46a59513f55c0d5431436642a4990d70af152748bf12a2feb093f11617e658f7256332698bf93250d4f0db24667832c819522747b8b30e23444912b2b653c6131c53c618bf33a6a8584678dacc8b72fa1641b5b925e4ec4583390252ca92ce34457c6907a192509850e21af3162c4a925e50c408c31aa3444e99d2963dc6996714261479081b324c8490c2154e089112aa283a4b312332cb18d70e94cc4a8f31869384e86185dca789f28e27a61aea5149d13d2dc598710f727a31cdc88b13227ca28491a91b4a132431cbf2ca3541b4b10190e240c5985d2d41062fc479323dc5a8d11aa4f4dc8bb0c21a4590491f4488952c2c08658a195729658c9d96f3b22c44a8e9674b29cd1a22842c654822b3a3445d85512e4788119d2caa28ca9d76d41b67bb5614240cc70a7b0251585054a7e1ae40c798d353c5849d19d302a394b276d4873b8207334c639320196044c9851e634c9d96f1029e86b9431d2514c08c0a7a2844c92f6e429e40ca593b286478b2a8a34c514c73826ac3253d142c88514f71d23cc6b88118e938bb8c235489)))
(br 158
(br 172
(k 8 26 0x8193b08b176b798f12e2555b11224c7b8f32ae15e81ad234c49d4315f19655cd398d2ba34ca18734cc6e449d6972412eb78afa0661c2753312632cd69432bac584e9ea0afa8a3c8f5266c88266a2b0e6f4c898b1a63dc7994360430aa29220b3206c28c08ba714b787531634c514998751162ecc08d35c4668b5312aa87985c4e74cc7b95d19a34d5309984ea5e2047b8b519e334aeade34d7315b31a2beb9ac2206638ae8c724e18e4782c4288991b4638cd16e29c2bc310b20ca4a8f70732fe3c9c12ba0da24ade2de408a7a7e15332c5bd4f64c1864e8cd16a2ec798bf24454d4316f584574a79431862c29387926659c4888d72523)
(br 68
(k 8 25 0x549a91ea575372362ba648d52a63344e9571a266cb984188f2060b119a81a6e31c2bc738cb1a64ad8b15d5acbb95f1e6b483586a9531a639d3730a20454aea13a5d9b62066395316e2c40da5d9ce16e308cb1e62442bc368d148c690bb1e623d2715d05d2c42c46d12a27c591576e41a448cae8c70eac08a91373d45a4a595f2ae4fd8b1963cc93aaa1526b4ae8692da49c919d235a614818f30f52a4ca85d0ea2fc6495d12a2446a9ae2361a2ad93b26e57d2f13711e32c2c43548f48c2ecab88e31c4089b952206aa8919d21524e84a8a949c6bac2c480f2748d31760040c83d09260448ac22044e9ad19a614688f528a57c6abaa0e95dcaa8932062dc102c6ad235449d853021d44886d28a1645dd892a650c2c8610f24ec7b8d720624c4d91a34c6387516e60448aba312688cd132268a1)
(br 106
(k 7 27 0xc293ab48bb1a46b8bf0ba13a5b88d3822d45985901e54f5a4a59472da6042c853ca38f711a29e4ead256c5a52b16939ca994b0b29d9335c4285910b5286938d24dc9789d2e26f4da98d2ea5b42363dc4d8f2514698c717629c5c49d0c4ea893b5a2be5749988f2a650c6b9375dcec85a4c7aba4cc819376a455db90a12bac88c4b02615a11220b55a4d1015e34aba40da111ab0839c818c3164b986513a91995)
(br 184
(k 9 37 0x5889d16a91b0212b1ae2bc8188f2bac48a12de39caf97527e554638312169c96b41b62f67ab1646846aaa28440c5d0c691e52d3b48c54dd912353ca90bb86d8e728e5488d1ae5547a9812eac493b0f253db905b93f2f6724b38a11b5574baa4653c6b95f6542065496d27646ca78310f2979451869794b28e554308f71a633c668452ba2544f84e94e6344bdc516e3445f8978b72c45a835d3b16a34c5d14f6047a82cea7a76d687994f21c19a978b50e44bcb3046aba36c739670ba3dc819b50ca21c4e94729657cad95512f29e57dad2ea634a90a7a066381bca92ce614c68578d231cd692f2be276ada562b6d3ad22361a24c8b385992b2646b9530e21e49d3a20e4236b492b246334639532042c9611d452d330db0db25e638f5176284132ad95f25e4fce702a4f53729192f54c2a647a962de5cccf29e41c6b8a989d1ce7984fd6f32c1ee578d72969d85a52f3226046b9bd2a64fcca895b72a286055520e59cae95b2966a4b9a6614b4ec5745799627452caea562dc4d8a10b33cc6055b0f330c2a4579ae2e656d330f753c62491aa61e654d2f0679522bcca89917e334a795330283a36648918e70ce25c4593f1b64cc57832ce71815549d1335cc1ce56d6f0db4cc9f95d0c4a595f2c213a30c7915b0b158452cbd99331aa998132a5756d0cb18e54d030baa464cc648b72de408b7a5e25e4cd3b0c70a16049f90315e59c7b9072c24ec6b95d2be478a5873ade3dcbd95d53c4aca590319619663ad231208d1b45489717e6545aaba1eead9b91812e61a4cf9952ee275872da186a793f2c254c32c838f718e25c3f93f17ea586794f0fe31cb593f2a63dc438bf12e5859b0b348c52c6052340c5dc9d98713a54c4ba662d254d2f46ce9)
(br 202
(k 7 27 0x1e4b30d4bf13611a5d86d8e7114245030673d40622367a91a658b708d31211a748b7274639521ea40c738cb1622dc4b8d318e2744904d1440a89b9031ce27406a5d91a0f415248da90c4ea89102a3485505dc938bb174a90f20545b8f50aa274698c32043889bb02256c28a10ea334574228c736a2bc1e85d19a5bcc90bb18e2c4488b56b41525b43089116a20469b12724a187934434545)
(br 180
(k 9 34 0x931b46b9434ec938e71664aca9372604388ae96a1342a88119a25463c9d13769c2a5b509d62c46d5710355462d5f13b51c508408688692d68d8390d13246384e8da334192409421024a8ea17723c9b88118e27481ac21a2574aa9b92be1ee93a8a152334648b51626045095f2ba302d69d20b11d474945054514479031a6704a58bf0a9254d685ba7609511b2a53b24e39ccf12b2c24dd5f0f551c324d69862e849c33c7b8379b639c16a7657c2e96d0935dca90e71ee34c6119a2d44a8b1093865a7659b720cac089d88190746c5b883186296658f31674ac4ed2712b57cb0840d3b24e4ad5b08d90323c7997314e5846395f256ab82ead634841c8f0af4ac8185758119e9b8d318ea389d9610bb40c7b8d31e6aa840ca913727651d1b1552bc40c2930a1d411b52c8d24e1d4af8f312a4e85989315e30c7990338a054638755745a8d335c13a08a409032a4c282cc9db724dca595b1b4b69810b3574104c915b6b43a8b516274b1223627618eab96711b1358915749caf9772864dca2840c2ea763ccad88d30a30a9baaa53d2f)
(k 8 47 0x65aee689cd08a054d88f52ba16a22c538932ce25c6bb1227c0e8af0d23a9610da3a46985102c932589bd31a6d42a8d10ca174388912de3344ab026944e8a10e484ec578930f755c368b51ce194991ae2a6d6b1230e574e92c2c08b9a6652caf88118b2865492f5b40b562468b0248dd10952da1880d25495326e5b4af8d31c92a655c2a52730214458b126c44aac20c49d94f1427046498d35adc86489519a34461074b42164a993f12a57449c699b513a6e4ab9324cc9796f34aaa846c5d61409908191b344db1ce9b8f32a650d811d248c169b9142204c28a926657c97aea026b125d481952c882ec579812a641c6b8f71363cd7725e1471e6b08b349c69555276144124798b2176408c30bb7045889bb5a6c4698249321524a8ae8c26146691a11e5dca988b12e27c618b11ea4dc578d31222744a95d1e4a29c5)))))))
(br 170
(br 155
(k 8 22 0x18e35d030af28652cb19610c92d23a8b19526d81d57724c2064d94215340ce70b19ceb58548a11222dc4e8af2ec5a4f50d11922a4c28d34ec63c2a4db3022dc1e4d30922ec4496f2d62041b68194b0d134c5a8a15a440ca1a8e2f2b085490316e51ca78d33a41e4408d116a41c6b8e7206694548b4b4259ca58994ed65081b022d46999916e2ec59881aa62a460d791032b6c796b0cfac6b28b096552c23c40cdb48c6644e9ea12a5e4e705fb02998aea76be8614d310f25eadac62b6cb9bb2ba6d8d713b1691a68793615e5f869aa621eba8b1a4613b36c4c88725e1fc5a8973d448cc70bb39c48d611234fc4ecc78bf2ee2c67a89da1e5d47389930e4fd4b18f5e458d07068b022ecbf9631655a4a58a59662d25a8739752a45a4839532fec585d5075e42ec58d7f4ec30ab485d8b358d2f40d89)
(br 147
(k 7 21 0x1527393f25e204cc89528e13a998cd1a259c2bd4316e28a5382a6999ce4fcbf04eb3639c514b09862ec5f899a5e2c2c496535c39c65ade0d730c738bb31c39c6593b48c4ec1129d9593325e44ea86624bf97327e51ca796f2c252cf70cb16116e2ec5156723cb994f30a176618b50cb27452c549ae3124a8a797320432c4486597d12a2c8c9102ac8a98cb334f3)
(k 9 28 0x2862ca1b6a1af20a7aea684c39572de5fcc71662eaa188d2ce4fc324678c717630ca593f515030a7a062caa18f727e74853c6394331a818a7aea55c7b93f2de2ddb90c358c296b8ab60b541c6854354c2d48396315e1a24e8d71692ce54c9f9732aeb88d08ea594448991223a53b1710a7976a996f1ae56c514db2ca7985d8c32a64fca78578b350cad8b71ae2fc53cf70d70c341cad8b5b322fca19732ca6d85a8a7a0615e668b731c6144c8af13f2d4b792219a514f3564107514b0b322a67485bab22d46985c4296bcafab69d9372234b385c4db167104a59071cea29632ea28a588b197d5849d88917560426458430ccb12f4eca198f12f5cce0853a0e11a7a8f239c114b112260444ab21591ae5b8d12545645b89d9b6224a19073422d44a85b9ae6e45c5c53a49d09d5644c8850ba754ae9022245b8ac96a334748cb1a66442c8a1162184688a9302248bf05d1ab0ba39c5fa8a674ab9731ea1675f4a993a06d93ab68c916a2bc750d12fab18b885d2fe4fd6f05baf2c88a9b0215e0ba54ac23322fa738c312a55cb98b8b023d4588992349d88909d13f174b193b3a44ec2ceb8a8a332be9631ea2d4810b512f20eb88bb09218d20e228b52861024db322242d4578cb1767a8839221864a8bf0c35cc54c5cd71585591cd3316109fa9ea98a19ea2e227ebcaee2a64c830d7952ce28d9961684c88b0902132a388930216e6496309b196b78a990315e6fc4a8a9a862eeb78e72faac8ad93f2c666c3996713f2cca98bf4cc2867b8e720636c2eccf096638aca769185fc699033362b26d93b4fc409692ce27ead9071ae31ce28b4aca0851752a681a5e5ec9d9632ce5644896152c54d473025f589)))
(br 172
(k 7 16 0x50c839022c44492f2f2e092709d1ea2c483b3228641cbc885276244b893364425ec88da19a1794cc599431e4b88b115b49c1c85d1324a8e71862dc5f8d317649c7a9814ccb289112ab0839d5b13233483b0a5741992ee3d45f8b7225912e2614c9)
(br 100
(k 8 23 0x206bc89ba8652cab95315749c57d9127e4ec32d3311a16959c7b99156ca78ca8d11e6234449b94ac0f739d952be40ce89b911255c32caf8a146c9f94b1324ecc8b0a06599d6548d9272f2b494b05a0949f9912764cd5d1790deb6826ecc991137614224af14226e42b2a11a7b8dca4e1944c8578da32a6889b93a4ed8109b85ac5fa663dca5ab6bc8ada4e54c1b52b1120da13abc8aa2042fc7a927286ae8cc97753c9b8da51ccd9950c230c3c8b713629c1ce9595e25c4e8811a25e58513328622440ada19d1b58106895257d910bb9b646c9b94b15d6453b5f427c152598428cd1b61f8b38a107939d2f0f731c4e86d9321b60aa598a61325b8c30db1766582386b16679a561422cc359b51964ccaf8cf2064ed1b0c323c715791ae4fd71)
(br 180
(k 9 24 0x59c9d88d8d38425844e9bf0b31bca58358b359ccd84ed3750c4582c53723cdb037a76678b39ce31e2de9594f1ce1dc4d881a0e33c5fa5e2864ad270d399619a1bd2b3cc46c439471262545f87a8871266544086116622ccd9b61742350318e2365b8e713e3cc50ccb35c2ee0aebe9b6284654cd13e1a6a98d5069976a586db7211b0db19a9b9532a46a94f20e2856513719a8185b9e625665822ccd2969388d85084ea7663d2b1ea7b85789f1aa35c5b8a7866ac63cc57aca3dc4aa5e16e27c699811aa49cbe8cb19a24cbf0451964ac9d82a81224c7a99d08d0baa18471a20f4668a18da254509624482569789d2fee0897a9e102b18a791e1674ac508cb27619447881206765932d62ccd3ae226e4bc668669852c219a83854842a6e154409a20f64a88b13b274584d736c334af1a22dc598d74dcb096d29e54c459a61aa4bcbf0579b633cf512f5c446cf712f30c738f314332c102698469861626a8f712a16e6883f90f1ee3cc358f51124e8508659625484ecdb08732cc79470a91944099a15e738658db136254579651265f88d8d31e659a562ce2ce79859a5e2fca585799a1e67ba4e3c8a18af23641c18e818678118538ae56c6f2a4c28679aa1b62dc5791b41c73a6e0f349cf70af0c318f2a5031e64ec738954bc46c64c698f359c65ae214232a0ba4088515419626c369a111a1d93a0ba4a8b38b38aa2ce6d8a59861ce579831ee5b57d18b3342bc978b11aa32c8905dace6884a8c704734c6f163142548ae88d36a302caa861622a5654ac69)
(k 9 32 0xc84ac195c4594493062560bdacea1858c4590f18e2dc411966b85d2e24ac73ac226e5883bb3a0c7857aca9b8e7584ceb4e26e1b66b83797e362ce8931e64cc508cb2a65b4d3a36704a909b9652da3d4e68a199e27c799032a639c3448715f2c4a933a284699853822561d8f21545849b96529e704c296d1429f808d594db17e58c69a6e54c999122c24ad9116717e938449ee3341e6c390726636c81a5e0bf3229584e96656c9b9431423027b86899519e234479531ee40c7924e35c2a8cd5f433d372bc7b8452a66542e8e71ae21c6a8bf11627c799271a62342865799a32c428a11861864bc4f95317e114b085d10a6e4469954ccae86896e15e26630d031ea39c509b929e4fc979612542ec31d0316513652c4a98318e2cc58cbf0852dc585bf0cd24c2e8cb96b206be9b641c9984cc5d88f20e6d86787710e6b8469963cc35c595372fd770cb27c2fce70f316535d2705f842a9826ca19b652c6b86b06f21c4f8b74bc39c5948d9612ae574dd99130e6d92f4fca90998be952354478a7166b389d12a4fc52d0f29eb889782a4689b62346a9331ce9b8f71e616b594d309ba8622ca991b33c6188395b21e5b85b90f2b69f92712f53cb8932bc93b)))))))
(br 176
(br 154
(br 131
(k 8 26 0x17d6a47388f2be0f43a89594351cd31520fe638cf1ce2866d8a1a0627c302b3afe23d69026d2b284c18bf2be36c5499d16950d3716716751ceb143664ad856c4fa7a4cc34d433a456c5ec3aa06a793f14f14f3a5710b4a86286bb86998f28e1c4478c719e498a39d627a18ea19422be51d7f1475c430ce715253c659032b64fd8b0b4a866744789f0959a6b399951429e5fce90479d275875b72224c09450e22749109fae255c998549d6604b28b92e650d5915f16b27c39d3323634cb99435e430c57c5ca862e6a38a3a063044899919b5e4225331451b6548b4ab618634cae90316a57cd28873a44f55915915939d3f06bce92b2818e719e66cb396f20a17d40cd353cd7)
(br 149
(k 8 30 0x1a90b597717759d810f2b48c12665bc2bc13e5098b0af35d8115d1e46d891182a386b8a166428eb99520ae9ae2cd6917e2cec799921e6596302fcd76a4cc8c31ee5ecb78cb53c5bca7ab614f6a59d0b959453c4085d97731e694afad25949993739c48c6189e9e61ce3ccd51821ee6389e9962d26a4eb33a152a385c8fa43c674b39b6ab882860435b026d8d71162a45c95e30cdf9b91aa32ab986193e2cc302daac60ea8786886d9622d43c8b30f459c6b90f37235459abe30679ad20eacc99d0b963c6bcbb93d32c2e54f2ca2454309e90e63c5994f2ca1667b831ce71ee58d1b1632c43b8594c7236758c79651ae21c408a12e41fc6d95b2c69b836d8b51c30c2cce715736c7b8eb49ce90a18a11aa08950c30ca398328463ccb084dc81088118e2744a9b539c084d7044b025c87395212a59ad25c4b299d2ae24545)
(k 9 30 0xb93362246596528e6b8dbad233c3cc326819871d22e4b7ab22ceab94714263c17359d47604604ad89f18151d9b15919659cbc95f2b6bf88d8b92fc564574b91523a48296923656cba9ae2baa391b16624c658db0daa8e32c6911e59c619835a4ac98f37e33caf86799b2b257cd70f22a474a8609995e5fcad99135c6398f1765ecba96f35248cb48999ce3dcaf8bfaae0d75cc9f1692b275aee09f35c39cf315957c3cd4718e2fc39ccf0b136c7b873a4619675a4e9e86d8bf0af33c35cb958c2e420632ca196b2f6ac99b1521592a4e71aa27cbb9571a52ae56c818bc9e6b9a7a51cb190f4fc35c58d0353ca28b19451455dc2ea58850d6916940cdc8d52ca1dc213323043a91224436d231ce3ac3ad4f1452ce50c5f8c7182cd85e48299922458ab617ed485b8a14fc36c4f8b712e34c206a2a1e206a78eb16a3c87390f33c2caa1810a065fc5dd3f24628a59ca190f2062046a89f1624885fa9e3aca90ad9ae40c5999f0f23acaf89f27e9e83025acb116736c4f8eb5a4cc881a9e5954714f105236594d70eb2caa390f28627c1d6d498e2365f8a7a4615e679720b358c6797f09f4fc6594f3721b6df84f9620f6c799d28e286b28a79ce48c244eb3a537)))
(br 158
(br 145
(k 9 25 0x1663447919e206618e717e6c4638d09823545b8bb11b60412a578b711a1220791625791e22c6988d12a3cc2386a96e31c4091211232ab88751624e8206ae83a2045b8bf30449cb30953d45ab1214e56c2c4b9ae21245f8e730250c1670c4793024a8799ea13a368bb5641b6c788f174a99592fe1dc508f51265d8a385d31c5b82e97e15e21c5a881126284911032e654cc495916e1686d8b7126244cb0cb2865dc398870f61acbc8b997e17e418489660fe274c11d514363c818b12fe54c3b8cb2ec498a123440c6245f8b5162489530f72eccf0c7176758608468c12ec3289516a14c11c5d23617c5088f0ce7386e5031ce6a9520c318e33c59a0634c798bf2862c47b80855d4141ac6a5031126e4bf9432e634410881354654409553021aa82942147654799ea5c85094335215e15eaeb1257c738bf05cb02684b898f2862fd93057972a2850af652d2b0eb0db5c45f8c31822045b8b916a34c508a38c72a624475a0628e7b85bb0230295820d5539ce9)
(br 147
(k 9 26 0x18f2bc8d84fd8b42ca58cf3522c44f9525dc6d0599522dcbb05b9667b85492a3127594316f28a998f35ace0842ccb2ae28499943344618598c7ae64cc618f31a2af8554a5ad671c625b90ee55c152c4abe224db0db15d3cc4f8eb0c491e4fc678bf16e6a4ae9bf32c6a857986196749430e9285470b5b1215f4ad572ee142539431ea4084487bad257c22473d692365793316650c508e97442442e63a52b18935c6893318620c5d13e2ec6a8a59550dad48f308115257cb59891e6a3865825cd1284344ae97f17e33c6b9a916a3c89505d15f5aca9053902bb8a38a115e3cd5512b2be5dc5f8cb2ba3cc619ce1527489d5a411b1422ead62eebf8b72be3ccaeaf20c75a4f507a98f0de50cb388109255c738658b11e6b5ad236c5a55f1d23ab4211a28451c468bf18e55ca18cf2b64cc8d95e3d45b86d1a25c839d7716e51c55caf1b61b66585c8a1122598950c0aba60c5b9576245a4c32be82828a5495b61c6f4c68954cca38c327e2bca18f715f36c758579e61523cd570a712ac08b98da2e559)
(br 153
(k 9 35 0x29c6090b1d632c6989713e23436ab22dc33c619a12ae3d4498b516e4e8f213ad495d17e2c46d8a10931160652045d564a299340c6356d2ba4dc8d89d0bb13c5086b1625dcd48739595c45f8acaae0c1564b8ae61ae39cf51591ea55cb692b3426d86a4b885c4b391a398b8902274350c127c3d44911628427ccb31a4ac02b2a2a62ecb50db16b6a436c5d957564328cf859a7e3991b1032044516e548dc8c6ab21871592049fae62daa584990317457ce7175194bc8b52a62fc8dae22e635c52c8d57439cac9031142345657126eaa8b59a116632d2b16e2eeab8b595317e2bc228b10911b45ab0274855cb98a291a2c48d840d455645b9526044e8812541ae7482b24e98b3365545096d29654c738bf6f4c69910b114227c5b8bf12e2ec578e72f2d89750d720e754bf8cb31a5d4aa8b712e5bc4f8af17e1e4c15c42e6ac92a2b2ab8ac9ea2b2c0874892724296b8b5246c54d5d15d4dc751bd2aa63435c6d95912e3cc4f89d1262dc489811a63043a881654509122060d740d951ea3ccab8a11a62c461854926304c08b702a0b4b90b682347913727c5d8b10d6548815acc08bf2ae2dcd50b71aa224d1)
(k 9 30 0x1741822e46a99f1ea2d589574ea85cada60cbc8514859ae206a39521752a55f0a954c2fe6b8bb352bb82e82e9224085a5a12f2312bb88185889f2f65bcc1977604a99731d25e42686d37a448bb9ea57c750e715219c931962dcb389b1a631cd4a8e60c1146046d2ce2dcc193e122759450b9152c486b8658db6a4f50d757c31e40c36cf51a66042a87108aa3b8231e36d771452ba2eeba9812ec206228c117e2bc7398f1b62dc698931422e42a9a92242243d07a8932445c90205d8b10dac09123a881af2ca863da116e5745c9b91d66047a9032f657cd48750d35dca9aaa2ba11a5c96b0a11b4758ae91260c1cd772be2545ad794142da30e0f2579536254717966c5987aaaa41434cb918127cd102106d574196634aa95d09a548af8db32651cb3aae152a2b122eed4846b020af1262baabaee51ca283ab021aeafad201ad891746395230cea9811262d4698c113a4a8c59450aa96e64cb38cb1a62746a8b35a459c34a862e43725c967654d1050caf17727c5b94530615ea3ad212422cb90b9b72ca9812a657ca1024c6ab12204254b13aa3045d13a28a24cdf881234509a93022ba3a8a2b2a738ae88d0d108b0f24a8bf1b9234afad22844889d1826a4739d538282860d8f37257cb9ae219615d1a2c495e1ae5c8f32a657cc78caa862042e6c4952152738caaae1ce238a122426c5dc23450b021b64884698e368f718208a5a8b58ca92660c41849aa642c598b728e548608b718d2e45dca920446c4094b39c2dd5f16f1ceb89d295959))))
(br 170
(br 155
(k 8 21 0x5ac5fc3a85fd032c65ad695dc5155f28e2c61d5530a90c1204a29852ba7385a5776741d4b19ea2e43447397f58c838bb9b6818cb0db57442d471635ac2babbb1e4fcaf8469630db63cdf8e7514234a38e72be574a29d6172a5858889153304a38490af1a45a95f6742c66d90b296204ae9813d58929e1129189721665ca39333125e4c18eb2a4c78b1aea2ce5c873a9617e52cb18e72f2a7844b0219660c60cbd8eb1b68194b33a15340d6309517212a5ab0274839d6317253cc09eabe858840c453a434abb9525e4a5989594246bb8206c4a8a3448918e1242ee818b717e33cb913f3a461c812ea28e28ea997912a5dc6d90b246345810eb1813a4a59851a2224baafa1ae36c91ac620631ca28bb1d6204e718108a52d650b324640c208818ae32e9f975175204af85caca246689b553d05)
(br 71
(k 6 22 0x2d414348d7d2a4f50ea2f2689652d25f46d96730253cc29433d4ac8a19a266481a8e28640830c7b9671627a8451ae594859722e6c4893a8a152b889520a3ac44907)
(br 149
(k 9 24 0x15e14b49c755a4bb8196d09523624695d1a2674aba8a6042546b8c317e2ec4695318e82889044ad6579575145ac5bb6a1d4c69812e659ca9831cb388b2bc55cbf37642cc787951c41c8115757c246a2889306634b395f2e654c5a98143d891672965ad6514716a42cda97b1535742a58d30234c598d12c6be851cc88db17e31ca59d128a60d6930257cbea861525a42deb297b31e5f4ae9672d643c5f8e7166938770e648cb89632eed48a597d0e72f6604db95f112cca9e14349ca294b4cc53c2cea790512752ccfa8e5ec53d692ba0feab8a5a6658cbb869c3457d266a3899aca645811b53062c642cb58d731e82a8a1050a92bcd71e62ca5f4f71055a4a5a865c8a38cd98e5ac42d53185594b88a395321657c2a56553c55cb990239c0ba93a6628e0b92bca789116a2c55d21e5bcc7850b32614af8a9aca2cc91b021d654c7315358c60c939232be52c9997b2d65a4828afae6302b296350c42cc19655dce9)
(k 9 29 0x2b21025a44cce92ca3045d8a10b540c1d240c3599e5c8b29ee2ca69a861dc2be3050b2a4938954cc698c308d704438bb30aaca860813d44f96952c5b97735c2ee565432962dc3b8e726691827e7499b50c6896531c17d3d5231434cc3b8931a235c738b712a5f879b1213e1ea469991b62dc3a8eb08a604a59ea5942e87518621c488a116e2c43d5a12d2224aca4e1a2c295d12a17d3d523312658234bf1ae32cb485c93a664ac8c75fc2fa604c1a66564ae99b1ce5dcb1985332624b4ace24e21e57c858f333a40d4316e172bf82864d9ea9f89997f1025cc7baca266a5839ca9206604c297510252cb4ace62553027533234ea8b718e284c099937a674609432d26841023cb0a2e4ae8d1514205710e9302152274b88d31022dcc0ab22b2d48ac8c32a6be83a49d224085204859d2b2830ce95e40f26794552c32c5497e8382b23cc859651ae3dd3f1271eea19ea31cb89a92d251483a9e0e906b999274cb206a184ead25745c965312704639711a251505))))
(k 9 33 0x30e284a9122bc94720e1521ae2c4b1b0695ad2594b5ace6ec4ac5957952c2bdc108434cd10b394b5a5070e73dc3dc6054731e40c8398b574c889b8452ba20658cbb8932d654907322dc8429b6765951022542ca084a90b5a5658c32d0336ca91722968386db221526a9ae0211726b98b15e39cab9911aac28c110212b2bc5b92a34451c4dcd72fc39cb11653dc40d5f10323c3269b966c48478a11950852316309514255cc789d1b630d2b1a22444795f179312919650d72ce594478a12f2838b31028289195b236594a78b913e51c799911ee9f81086d4c1ad663cdf957246204ecb2a36cad93f3a259406d8f26056510f5ac91a6e1b61293f1ee254b19052ba3cd7950c0bf0ae56cb1a6e1745095250c739b32be48ca38493022c41e42fd95244958952ba998b49471862a4798cb322764e49571b61aec494b14b122b29330e72ccb3a4e0095940d52bc792ba55c93af22c40a95dcb586917655c99af2284618b118261440927174248f720ad082a53714f1724fcc89872be66cbf94726e62483aca48c5e5a1102574f533203ac793542e85f827cd7414588eb2965c8598b2902c4a6e16652c7b85d2ca59ca1a9e49c302214ab8a16546582d1ce1721ce58957354328508ba2ae5a440b1235e5bca790f2fe0a5654ac1a29ba6617e41491868a963dc2e9275e42249112b0b13724492a17f594f50f40cb0bf43cab97f06f48c205671891ac50a5633cbc94f27e40caf9523d57105494b41c50d6530a49d59))))
(br 172
(br 131
(k 9 29 0x5b99235c71469c2454513a27c418e6192858cfa0631e4fc2b9af2de1d4668b72545e5872ca34c2dc8155428a34ea990b20634c40aaa28ac3ace2d6a596d17e19e274c7981276254b88a9902ba87390564cab842d5550c664649725cc35c53c618931966384ecc74f44f49f173664418a793d2e65fd6f17f59473967162206a28ca9451d67049e965162614b99673525fc910af2064ed434d45a4324c713b0ba54c40c6384098681952759731ce33c388891022dc5f88f0a730c4332430c9f16f13b1750b05491a1d62e85210a698428f517e5cc6d8d32ca40c5789d1d459c5b93b1ce3ac69b5e17e13a8192216e33c5389d1b653c858eeaa885857ade6b8665034d42fe819721a640cb29791ea52c1622a53b1a61a6b38e70c340c27ccd13b2dd550f528659d5f5152f060461b4e5945158b32a5b49d17e194c995717250d4708d0d713a5d4af18620450ca71920ee5b8bf0796a4ca95317936e5c96d32655d7d)
(br 122
(k 9 31 0x6bc55440ca58be152878c31ce1b67b89d32659430cd7514b78b7ae62dc42ca188156c514b59a32f62ccc99a92e628642d4b17e2dc2dcdb31c39c6796b2f652c5b96f1ee56d530a196f2e66d8b79e61e6618b899e0c13cd0315739c30c9f0c127e6b856d6f6a45ba7a11a28a4e9530469530b22655516a2a64e99108d4f46b06d93a4b8552e630c16654dc110a234448a91532d48113d2a6328aab521e617e6782cecc96a408bb13a26c549722865cca59531b457cb9b5a2864a95d4cc38236dbf5544489b0a662c811551b62d4a914e1dcca85d1452fce686b95535e1dcb68e72e6bc85992a6b42555d2ce5bcd495305d9b62645faea644abafa0ce50d47133099943514ba82e98e17656d53554316979752c6b9854afa2fa54ccb1735bcb4a762fe28a2ba7b8cf50c574f335a6244fd470aa99e2ed53147102ad9913522e252cba8bb0feb68bba0619650d3b13f39c32ca18f31ce4ec64cbb0f70bb50d5307527451d0310356d3d15b14754d331752c6664a9ae615e54caa8e715540cb184aa8e55ca585cd55326998ad9935148793b5bc2ec4cd6f1ee43c2aab7ab658cbe9572866656748c16f3cd232a612f40ca18bf19e25c57830d0343d5517631c4fc5d95b39c40d0b1ae3dd4f)
(br 145
(k 9 26 0x1b60eb136b78f32ba49c54ce717f28e49d671271cc5ad7307f2fe1bd5b18164c2e4bf0c099256c698db2be4fc818bb28e2fcc70af18e33c5f93f15b1acb384aa4e574cb1af04eafeb78f330e0ae0a75fd8119e69c7997762c5bcb31ee10332d3f0f339c32d272f61e65f8d6ab6478c08490e74d4e085754f0f72cc5f8cb54c604478b331c604b90541eec593f1b6a18c98a1947604df8758f75fc30d0316b4ecada8a204638e95acd48c31b63dc5395d11e29eaa8b928e1b66ac2cd031ce554af8819722ee64d4f62c5c57317e2d6798af8af56c11eb88712d62c4ad9475140bc92254d712be555032ee192738649d634c5bcf31762b67b8b38e60e75bc810a716f33d3b05da061763ccb32e449c7493b1ee3ad735fc54c5d9271b64fd430c45fc0d31b5ad18e204c6ade514aab121331522cc5d96b2b66594f2ce50c13a648990b26188106587b2ceb795b40c2063cd6f5cc1e6579720cb5bca28aaa0650c5cb7e31253c7997724c2ce8197333c28a659673ac64c40c5d95d1822065497f19e6589b16e50c598bf54c31232cc9ade5fc5c8b733e206514a199e3aca7a761765dc54cb316e3ac798bf0f624c56ca996f1024d451493604bf9ee0bf18e5482a465ade5acc916a2fe5acbb0a2976324b99852ba2e6b3aa62f254c32ca71e44d4b39e67389a9e957)
(k 9 26 0x9331d352662d432cc335c36caf0a798e5f4b196d4ec58863a5e10e87899a1618b554b189d32a244a38cb0c735c2353327e36cbea061a6a9873856d3b5bc5a50315b2ec53cb90f750c5c5331352d2d28479220e720a5acbb93f0c750c99a6a6b885b1a067aceb5a8a3cc0c340c5e4f34ccc497f13339cc6abe1721e653cbc9672be5ac9d84ed6f35ca197719362c5bceb2669a9711eeb9816b62d71172c389b35e34c79aa60cb54cb79912be2fc9f8a182f673b8ab8a8a704c0aaa10319331663a865bc7989d99a2de3b9a916e1335bc7998b2be4fcd70bb2dea986b9ce2e639cbf08197254c75a9e30e20d3b13e324d48d717eb48d30d72bc608249ce33461d532ba16939c5795d0af13a554bd8772764ccbfae613b5cd870f31b64ed035bc1761768189faaa3b879b2a316d797220639d5f0c43042bc7ba9e21636d732beab8d28578b39a63dc172698eb31630c4b8f72356906b86273873af22862bd87312644ca8858f31923ac5b8bb2e235d5f17e55d4505fcbb4ec1bd6719e35ca9836d6f3ccd785c5735ec5a4eb17e4fc5acb9aae2765cc9a95d1d63cca9a662aeaf8638b8aaa2aa5cd6f186166af93f08351462d4f2a6818a99550c3132998b7a06192538a78b33cc205450f32fc13a999ae7389a979470eb0609ae29c274aa84e99251ceb3562656f1162ec9f8f72be16f4ecdb26642c1964e9553cc30c998f329e2e64ccab93f29e25c79996152478bb2bc2bc759722fc5cc9795719ea184a8196468bf102aa8758c30c430ce732660d853220a1979554649476f4a91693cc5a55d0c113339c578bf1725e46595d1222766245c8c3182204c996734a2448d28e3cc17f5a4618f3684a395b0c461c95714059614738eb1ee2e9cd0c95745fc46b0e2758113365439d5f14328e312aa9670e75fd051472d63cdb910555d4549d3d))))
(br 158
(k 9 25 0x324619030ea97aae83a765cc598f72161a63b89a9732b65ac9794b3ac738cb2062764acaf88f25e6b897826a6a3a8498bfa761869787f1963ac5c89d11a50b160434bc9f1055b431d4f16b342c086d8cb21618e758c31ce4147ba4e26a35c939816b412f4edb531e52c5f8cb1ce56c5ad812be53c8189f5c424c81a8e09a8de4bc6789f1a630a5c55d4ecaa897aee57c7385dcaf55c56caa95760459cb995b1667b82698128e34c1355d2be316bbb12312b68ad8cb1d631c61a4e15e61c7b8aaa4e5dc8f29e52c35d035bc57432c2d4d34ec4ecdb0d342cbf8ae9d60af1a6c4aaa39c555032be1036255b0c71ae36c7590b51c51d6d01688d574575031422743a9c10d32058129e9b82c55b2d667c18e469072861625f8b508d4144ecc320642c9ba8e2d667dad18f28e4ec8195b2e250d3515d26ac58a3a96186b68bf8af5dc35ab883acb54d4478811d42bc6599e4bc13b3acb31861666d89b0af32c2bd0721615e5f8639ce15ebb9921a61928292f53c274409712ee5749a8468212860144d4252a4438d30f613a5c85497e30c5a85a8a940c206579ce29625ea78c9286574a390b112174a135d1b)
(k 9 24 0x5dc6758114753c7386d8579831ae30c5f8db2bac0996296ab96b2c61661eea990f20e18eab9474ec2a42a69db3e1bc408a9a1e1fcb18bf1575bdb51532ba35cb2a86286cc8c597f234cb9a13522dc4b8a116aae96313a5944ad830d712b24c35cb319e39c85865a061dc24d071d654863c69b1239cbf90359c40c7510353c4ac408c71ae3346987911253c3a89d254625754dc34e698f714b3ac594a9ac61d634c2cd370b1614d78cf12b27c6b89b14e23cd38418730832bc1d5032962a6b1a0e9d8b58a995d6849ba860cf1eea98ee15250c859071654ac3b8eb2ba5c59914310354cd3854a6e35cd9859992a78a98a98a74ed050eb286574cc95307716ea785b8774dcb90eb2565cd6f4bc14731ca1a562865c98929653cb788f49c1ae4ed430a193b4ad572fa236c28a1afe236b382fc6d51b50d630b30cf2e48113b0c750d5b12b3ac39d2716520e46c594a19a71ae654cb90714e56c5f9733322c5850f758cb3a8e06990609358cd712e334bf8cb50c759271cebc827d3b23c35c4ed4720634caf88f366654bb979296b7859849ae639c65836d6350c35d032fe206a38a59922eec386b97f4ec4ecb72be276ad8a39d62ee352b995f25e39db54dd35)))))
(br 154
(br 128
(br 164
(br 48
(k 9 26 0xce1ecbb86d8d714a2a9070672a47b853d7d21e21e69859c6da1e60436c4ecd753c5bcf50d717c83825c8f30e58cb98b32be2fe6b86ba1e819860bb36da7061ade35c62d0f2660db23c30d0f7045d46b2fe3029e9275dc978be82ec8f36cb994325641c5a8be96e0ae688b7afe34dbd0b7aee2cc999471261dc5b9ee4e84ecb525e59c598952745487f12e294b5ade22cd38bb0bb4cc705432563cc7b8cf39c3dc2ec67166296b39075945f89984986db921dc5992b20e4e8599ce12e79857c9d49c18635d752ca2ccaf84112a186b1a061fc13a738db0c31ec4b8f32ca4586489d3dc2cc910a91666785497e29653cab9711ab1eabe8be95a2fc1a436d5b10350c738d70e74bc5dd0f0ad14a5f94f5d453db9157175206ad94f30e6e58507393ad28ceac620635d5f04a5d83985497622c5d5141e65954b0db40c5fc8195f12a3a563023c9d2865d8570e61fc7992f35c40cd3069a065a8aaa0e2dc1762a8d32fc5dc818bb28664d0f0d333c3cc818cf39d3714327a0a40a456c29d2f1864e86486235e5a8618aa052c384e86715c418149a6818698c359432429c539b61bc6985709e148870d62968794512a56c9d1523484d8819ea598930598527386d90f25e4f4678b730e22c598bf1ee39cbb09d1a62ec3d4748950d2618b32ca26449a5658c2eeb988333639c5a8339662ec4084c98625c294551162e8a190f1862cc47855d034bc748bf10f1662ed2b12f3dc9e88794539c5cccf0cf34c430bb2e633caa90f25e2fca5a4e186186b192751cc7)
(br 84
(k 9 26 0x4a89398e2fa49c31c5fafe8784e8f752c36cad0ee18e9e84b99e43d7f5dc2456536c9794b24e4ac3f895b0e2fc418b30eea2887a8e1ee43c8106d8cf31d5511e21e28a5d9752063a49e8bf0cf52c4087713e9b86d84ea9683827c7714b4bc27d7f1ee554479e606da969e87709649c679630db2dc32d330679b6568bb9ee0d6958659e61b617f36d9f19e256408679963cc114ad2ec11e6597e4482ccc90c740c538b50ad2fc49c5f9764ec2544499e1d26589990311e08463a7a1125144a86511e2045a8ee73a0657a7a584bf96715a13e99865a4e4ec52d0f17939c24d370db58c0e92045289331c9993b2cc4bc24cdb3243a47717f196838b510f2dc55c9e89f0ee49c879a220e5f840caf1431963399e29679836c9d22d73081a8a20661c9d85d91656856ade14233caf073206cf8579271aca383ba660cb3a481079a8ab1832ce95ccaa8bf93327641c5850310e2943b92712a2be9e93a2fa27a55c36c6740ca18a10a158c5b98e0b309d12cdb25e2dc689070673cc15ccf17e3a49ea6e14f36c36d5528639cb3a1e19e2569393d0ee7b8de0db52ca18b9a1e66ccc92f2b61969389793a0ee4f45152f4cc176b284795e275030c72963a45a8b717e26c678b3266b182d54b25e58c998861d24bc6489510e2fc32c9d39c1d28193e0cb26636d6128a2548b06b17e2bc4f840ae67987496551cd7)
(br 72
(k 9 33 0x508aab78569ee22c4f8cb15e1ae438879b63492b1a641c2eccb14217630ca706a1243a8838bb2561ec3b8e71a64f8f706dade186bfaf21b630c0d16f2bc9d1260c3176b7b9a16f5e49505f4568390d41e86d1360d63a9650b23dcaa98512e1947488f0a48101ec9d5bc6594b12e0e44485d12a3a47d17f11249c50c691ee1615f42feb39275bc3dd0f2aa50cbc8479ea5d9a215e34c39883a0622c3b8971024c8248b091e6784e8af2942ec3a833c698927b9330d61b412435c978659ce24cb18db1acb085d9ee4e85d1422944a87b9d2164b30498aa1962fa6daea5fc2b4d31ae19653893a9609d10713a4c8d730d591ea2947b89584e91e3cc6584e92f28625e5289b256358baa960f67b82887b97519650caf94b1a4528492b40d65d43b95b1964ac4d8d71ee13e508523d434a349755e427ca56ac2ea348391125644e9a25d8328a50af264cf04baf230c5d0349b614e818e71e63dc4d8d714a224950799592062bc4b8798127344c89220625c5514213a6d81a89a0921c86d14a1022c85d12a59a8a1b61320650e63b95a4aca585d24e12e678955141c8479125546b8b30b228a25ca51d24f4bf0d719e664ba9432563cc698878aca4e1a69e8698c352c688cf08f2962e8920d62c89d89912e4cc3f8591ce3ccf710320e3dc7994b19e4ad2f10725458ce917e5a8538d30579a658c4a92f0e66d86da7a2c63263d8951d24bca5a0613a4f879834ac65f85f96a17e838e709e9a62865d9ae0db34ccf05d8bf34c81a1e9b830c6b96a17e6984da062ea9e8698cf1ea1a4278e724e5e4978951a22fd4b08732c154ba8319420d4478af032144958e70e61b4658618d23445289527449c579ee1ee4ec5fd4317e4ac35d3327a4dc1a27b8c31ae16caa9431a65e47aa960693443913b33c4bc7b92717e20c3b9ce40cbb1331e64ac6785f9966643687d13640ca38d32e65544a8a1224d5)
(br 192
(br 36
(k 8 23 0x1271aa39c6b8d32c61f436cb70b531c958f307d30c18653a9613a7b84e96633c1e8730971662bc3447324e18636d0320e3cc0962bc9d1aa49c5998e1667b8368c333c2968183d10e5a89d89f2dc990f70f72be52c7b11e04540ca192b21c2240ee3487d1ac328aa0f61f80d02593e1487b8872dc0d64cc4792b2862dc6936c67cd116a1121f4148da1ae618cf2ec19436ccb16a51c5386d9861326789e9272fe3cc9594721c2bcf506a1321a46b8658ee2241a8ea1763685d90319630c29d4b35429c6d8b513e52c1dc8919e3e84e8c32be58c4396e27823c6a9321b4a28bb12e1f47b8871643443488917421c16a2dc871ee31c7d0da07d3549909b0c721cc30c336ca1)
(k 9 25 0xa502257511e284550ce5d8509ee0ea6984495e30c0ea34af23541422a92a24e2cc528972d64aca588328a31c10cbf0ba36c5b8f72640552244c92a324d109e99629423cdb20e176738649ae34c224d512a2fa638990d72dc1762bc8f1a64ac4d8951066186d9a20d440c6d97715e508b327425418e664750692541ec991791ee6a84c8b71f42bc2a9125082bca11b4264bf0508b731c578450fa11631c993242643d831c55224658c334423c3695910e2fc9e9610fa144328d51a2164bb0479322dc36c4484d06a55caf0a205121c9f10349c7b823c4f8a230c6b84f8525d87b8db0da598108752844a8c397d1ae1f49b9552be24e2ed3b11e50c57cb194f15f30cbb8d519249d030f727c1af4f48f1a627c35d271ee3554b0c316e4a84790329e27c7b8b7266bf8d24e84a8368af1b63449933c0113702c86530c4dc1941934c194c706b35430cbf14b3dc064be89d256354b30591aa114f30650a18ca8189a03219c5d2641d4550fa144b08bb1a25a8798b70bb1b611ea295736c6a8b735a1969998305b9b6b38b78b70ee4a927014ae661d3d0c32e627d4b1a46893a1743685917e0ce5283d0649b652c4593d1a62ec6a85d0fa254a113d2d431))
(br 24
(k 7 21 0x186508bca5e22c698bb12f1945a86d8fa1aa2e81f4a13dc208618ba976092818a519634c8109b94518631c818d314a40ab203dcb50fe2489311e294bc83d2842dc650818921332563cd2f5bc2ed6307a29481081514090ac88a2b23b8321261942e86d159204390bb16a36c590d725693840cbc98e23c9b9d21452b4bf0a51a62d4cf)
(k 9 31 0xf4274274b08a52aa6482a97e1962743cc3ccf7206294c924eac8cf2ca15e1e88a112699790cb284748bc92731c5144ac6d93a0f41dd371aa09d1dc618d56ac56cbf18e12ea38ad90333c3dc61a4e1749917f0b7163584e09332ca49c4519e30c594ad0b71dcbe9552f2284bb0990bf1eeab869a1e0ba1c8698d59d2818bb09ba5e34c748bf0ba24c418b233cb502cc5b8f715a208552045d8690ee7342061dc5696729e23c812665a8148da0942045d0b236c49c30c771271ea36d4b0d333c36c639ee4c8678ad224748bb94b09d206938730db2961bc8f14b34479937081a4e6a943266032c9d0ee53c5b8d30d4815142e830c9d06749ca285910e3a42e84a10349c8902907727452cd12662069385d1433dc748aa2960ea5699e2061dc938e92665aaea2ae2eea5a7a2ea4dcbe93b2ee5acb98d50b20b3274d70812d42645d0b33dc2de52d5b28e67cc390f26e3582bd453065ccbb8f757c74b0a1b63dc3dccf1772764dcd6a7a27a5149391210274ac213a32c61a06176ad89b11e1cc3f8b72663cca198b116ba84eac24dc2ecdb07393a4b8591320cb1766f54534a1643a8c32ea5783a99e1b67b8c19a619634ca188931c19e34d6f1ee3cc9d879ac24ccb527a27656cb39431a54cc6957313252da15641273544e8c73dc17693a061ae0b55657329e57c9b95530a3cc958acb0e5943ccf715e978b787736c15b564b197526611615cdb18e49c9d0db3dc594d52243cc6d92f0ee5f47b9371a656825c508d726641c3296a2c84499e1b62fe1e63b986103274d708749c4dccf0c35f47b85a98e1ee5086197335458d4716317499049c7d284e966449))))))
(br 188
(br 99
(k 9 36 0x52843a063389d18656cc38b30ba21c40d1327e34cae8f717e22c5d8b72ca3087b95e093106308aa0c228826489b02148309ea0ca7385b88f13a5144c942000976648af1362fc6d07b94a1c82cc53a062fc268619261547a9651ce345593320b317e2bc1662bd8125ed59271b615e4e8818c24c84c8721ac5d8321421d4418bf0a123c5386508f1841ce2bc819924e85d0f634c6887d0c414b354508db0aa2958107225c7a8e713a0c49519614550c7b96f04b942898a189e48c32c4ba1e28a0a72bc5d4b319615e4db2a1664c9132b20cb29c36c355fc51ca795b21e3083097f3550304fcdb13e22caa89b44c3d94516529cb08e71ea136354b3246184ac8af5741ab36c2a93f10e24c2e9472ca354739131854b0b3196336618b71a252c89a4e15e264cf07d10624c739271ea22c898b311e2dcc90992fc2fa3dcac9611ce61c4ba8a1f4458b727e56c5f8b313f44c1b622ca71032cc65a962de52d2310349ca51e412c4bd270938938f25089f0538f224ecc8b36ac530a741c4d9610ca2963e84d96112a41d7f0595132c63dc69b56654b792312a6c46592715e5b8bf1ab724678328c274813683a2652c52cf7107296919451132b69389199e0d6878c997f1132ba255550450dc8396f1734bc29d451456543d85799e2ba9187aa96196879b62865cc0cd9328a2b63a44f987306be849d6512a56d4715528e50d0f036ccf5cd4b40ca9)
(br 106
(k 7 20 0x254cf095206618871ce35c5b8cb12329e6593712a2844d86940cc096316e4ccb117e21e3cc7396330235c5383d9862dc9d0c352c818af12e16e438950fe13667867a961665cc991863c8458196042c44a87d196604a58819662c85b89518652c6914e04f8cf40c9989510e29c4b94b2c4619222fcd30d316e30c610e71a67b8bb)
(br 71
(k 8 23 0x19e2ec688bf16e24c9195b3dc838cb1e635c748e71611131969f99d20e4bc44d27127604678899ae56ca186daca24ea28b7a1e1ae33c5f8ad52c28479a6e21e739522be43ca297d2aa52c978f30cf2ec738e926e7046b95d076154ac8c340c40c1cc8189648cb08e91920ca5d96f1ae2a436c2590320e4dc6b9654fc2ec48aba1b42b25555d28e2069f8f726e3cc41c7b97b5145150f1d23b830c1e4b140c978bea8a554688bf2ce9395e584a28a59ea132c79b1332184c30c3604d38690aa41c5b8a127e1326b86895212e30c1d96728651412e3c8d2162a397d0aa1526b94b32c3d4f70569521b67a97610f5649b9a736a1bc569ce14b3cc899811b610f2bc5b89f1ce2eccb13214e508613249d)
(k 9 25 0x308a192f0cf52ca90cf2bc36cf71a60cf2a56114b41c40cbe8cb10e2fc3249786796f2bcdb0bf1842fa549e619e7b8a7a9617d36c2e8bf1434bca58f70aa704245592ec32ca590317658440d0f34c6506b95e1cc8193f2b20ca878be9592ec53cd3103186a392f0db41cbd8ee143196548591924bcc89591e62948395b65422650c3f98f2463cc5bc579a664d3f143604738598db0db2a4798912ca2c473a0610350cc99132463cc7395517e2dc7b1811e6326818d32aa5d8b28c91652aa398a1ae65bc5dc509231a662c6495f4fc35d8f0bb39c356648bb40d5d0cf0bb36d0f04997639c12d0317e19e6985db822c54b4dc4ccb08f330e2cc5850349c9190316636c8784b9031b61cd330b358c12d270cb3cca585b94b5147b92f15b39c1b6b196f25e704838a785b8ca9397f286382a294b136618f22b6514a58b7a4e4c8b98f525e3dc7385527e1bc3b9a714a3082ee3c92328653c5bd7336c30c9503c986819270c344c2de8993e16f7054b35a39c7bafa0b30ee4c84c96e2bcd709b0612dd3706985983b9965781a98612e5f49b896166498f252c32d270b31842bd8115a688bb1550af66c8986d8a1a8a2b4a393f32ca5868a5e254344184a72cc27e659621ea27e6d91316e7b8659ce548126578ca87722652c7b97f1e620c6b08e1963e8f22ec25e35e738ce0ee298350899963dc9f2a41965496e2b452c36d0304d6049393215e2a4a1079144194538e70d730c19cbb2aa2dc6107909f32c798ad17630c738f71ae044509816642de658db1e63dc978979ce1e62bc36cad25e3dc5b8a1514313249d))))
(br 172
(br 60
(k 9 31 0x7981e6a193a5dd9d14361ce08c999e26cbf8579ce19e7b8bf0d134c39d8515f41c30d2703dd931cc36c9709d41c27cf3091162738950db33c2bcbf0739025a812ea19552b644c9193b0974f44f89ea0e58ca7889a4e4e88b12724439cb519e618af9730f627c4a8f32aa43c4588907d2444082bcb327e43c3e94f2aa22c589960fa2ccb99ce59427cb515533c16a67a8681832d031120fc4a86b21e4fcb287713e41c5b88b1572fe58caa93f2ca1dcdb0db21e4f44f96516e41cd10aa11349cb50b52fc40ccf0e73dc30c39c9732440c7b902478618d68bfb06399770b559451460c9f2ca4b88199e16e1ccb113d4ccd3585271ea4bcbb89b1621dcbf93d0fe2048793f22614f14f2bc27cb327e4e93b1e6818818538af30c3985512a44c599b91325949109d2fe8384f49d1ea53c4792727643cba93f2ca4b85882bcc34f4a7975332644af90f13e4fce71ee12336cad9132664f4838f319649cd110321e5285790f2062dc6d84b9611eaaf9075142b6818e713b53c9f90f22629c5b8f72d425c23c7b8af29e20c8796a6788183592f2bc4d90716e4f440c4d9e633c7b84e9ce44c23cb309d294c91572762bc5b9670b3a9e53857a0e08140cb388716e25ccb34d6f1451a61a22fc4b52c30c23caf196254ce8bf20e5cc6994357406b2bccf2e643c2746989f14a4b8c917e17ec989da0e2d48985a89f0f62949788f2b6818819e60a195e6d8bf3d433ce70259a6a5a6e27e44c4f5232de1669384dd8b29e166ab8b9a4e67453c9ba1e37e21e2ccc296516a584b5ac6aaa0620655c919a635640ca29371a636c838cb17e5bc53a960a716a5ac4d8735fc27c8b50c43c29c3588f0f68190726e1032d4c98f51868989b11225c2bcd10e72945b861a4615e324db33cc7)
(br 72
(k 8 22 0x2be3762945889b296a184b8af0bf1948904d61456ce720e56ca59132ce4ec838f31ae1ae6791e39c6584791243c2d4f70b128a26c898ad16a5d46b8a52ed6f05d1621343e8d72e63dc568950572956110721e734c296134c19e11e578f729e2ecb993d2c232d6f0b1224698569020d4490819132d46b8a512636ca58bf19634ce90899a616a2bcd720e48c15c61c8795e6d8d49e613b2ece725e1431d25a94b2c636cbb9610664bc73a0615e21e07a6787320e5acd31760e65f94b0db23c739629b836c599552962547bb026644d9950ee186a29370a513e5d85a9ae0b52de52c9917624c569a614ab0827caf15a658b11ce0c49d)
(br 192
(k 9 27 0x13e658f31ee2d4598db1a64e94b09d1965895d09910f5bca593d4dc43ca59272ae32c5d95d2c2b286b85716a3881ccb11322dcb28715142ca4c98e0c72ece709913a4a8b28cb1ce2fc4dcb112a2cc2fc8f0ba13a388b512e2ca5dc4f85531ca50550992742e86516a594d10a21451cc1489b88f2e6594a512a0ea2b8650712d4688b218e2fe4e99913632c5d8b3a8a584c305d8db28a294b38ce0d613e578932ba6584491e1762c8bf0bb2dc23c658ea2cc6189d89b28a2cc5b8a5264c909d03d945296bb8c193d2d69b93b2de22c0b43b8b12746488a2dc5f8a51263d45789509f1942e82bc6d33219463832df93213ab08a2aca39c2a8148738bb0d31b6cf93a0ba4a8b709d25c5f84e8a50ea6489909b8e7294a28d10f433e2fc9f1b439d5d1370698aaa28f717622c3e83987a4f4b106387a5156522414a265452aa4f46988f0da3445901ec9d8db1162fc4a8591ea1dc450ba4c8653220f41dd451622ecb085530c13d2aa4e93702131c49849a9622c99176154268d10fa39cb08512d4010c31435143994f27a13a30c8996e33c2c9612ca15e2dc6785ba1e57479a6e0b793a618cf23c34cf70af16e49cc71ce26652cb786d9ae1743a87d2ca1cc598c32ba514cb033e7393a11332c5388713643ca588f26e4f912174b295d1865d86d82de8197641c6b8db16f26436c7526e2066386d95e1865b93a13e598a78e73dcc909f09b9625144f46d2bc328b30fa3886b84d84d986b78f714e1366988b2ae2de4e8a598e1f4739612d44909e8b728a44ca18930e211e9b992344aa8b12ba13723cb506da6e3e88b1a61624a82498e58431)
(k 9 31 0x4b8478c72bc5b82b94a43c4f82ae5289331cae89f15ab587385992e3cc6189f15418e649360e09b64c95506b1b64483524e35c5993a2865541eeb095524e648e917e9982d8f71364dc6796210213e2dcb28b11d235ca28e70de4485932c2c455ca19b613a31ccb06a1b66782f936654749a604e8cb2ca8795b51419887a9e286595571862cc698390b32c41dca195a55432ca184e91e2cc275550f50e4568c3154bb04b9572046386393211e5889fab64cc4e9612d44f4b088b13616f274a2893ac21c59d0f63d41ea5d8811ee0bb16ece95e1741287527a5746784d22425c7303b9611272247a8678aace84d0b15744091e09d224d3081992638a28770c913a52c69a6e5d45d4c719d49c9e9320450ee7a87d1ae3cc2b91310622c99176649611ee34c678ce98e0ab9864c96e0cb1ee44cc927c31c7b0e212f35c698cb13e49c328ce98e6548904097630c2e8cf02a7381f44093a2ae32cb708f13a578732ba26c2c89a103274ab84d0ba1645d9610e232c739661ea1a63d473a6e23c6582e976584b1664077674b08979ea29c4087f0f51b6459922242bccf0af4dc23c979762b6186578e724e2867991317653cb9873a6ecc8579a64ecad09f063a0619e5793222ca58bb0fa4ec1dc4dd3b2ae31d9d1ce584b5087a6e204bd91320639c6185549b8eeb78cb10331cb083515549d6503b96a11e588d3196204649d22482949316a26e3245291e30c4dcad0ce95aa28a19160fa6986198e0ca514b99570aa50c5696f0a26541d59d2aa1049d06b8cb11e31c7b99230c6754509d1fce688b2ca1f4ae8391a62d48107d58431))))
(br 184
(br 116
(k 8 21 0x57861a06479332962de5a8b09ee34c29c4f4438898cb17ca913f1d432cb732a15439c951160e640c5dcd8a96064048b722625653c4b2ba2bc25c95152508959432462eea596f0d34fcb531c29e55c9f14f1ec2e6a7986704d5873296be82bc8f1ee34d3b063986204ab9432261cc548638f67049f92f17e3dc7393b0a791e3bac639ca925c3d89f17e2dc6d8f715e16632c6190e20c53ca595d17e2bc5b859a261c4932a43987b1ee2bc229132de4fc1ce659022fc418621b528563113186362498e72546498e294588ad0d424c738cb27630c44cf715e34ccf)
(br 100
(k 8 21 0x39cf71e635c2ed0321e1fc2b48710366c4d855c228870e2074878732ba40c3693e458898fa0fa4b8750aa13d39c4cc8797666489852caa8a115e65a060672ecf704fa2621ca58f335c44d2f1321ae27ab795711659ca1981142554dc93b2fa6d84f8cb2dc9d0a915e9190f2aa58c5d94b2ae2be378cf5dc979071e60de43ce71632863cc899ae1ce44d7d23c25ed58998b7b567393f19350c1b6a199e19eb08e494f5dc30ae4b2a32a1b6b09af28ebfa8a0311550555152f1321e429c5f0cb43ce087f13e29e6b887ae65844bcb727a4e81159528a2c29e90717e5786b91e6185d850d772b644cdb0e222c5f8bb95e1145986d8338d2306978bba26818b715715552c9f0b31b695815d072aa23ccca4620e14e818af12f1c44f49909d2aa41c612262cc5b9861b60b315d032fa17c9583115e062508bb1261424f88b11e5281c55b32e48c52d6f39cc7)
(k 9 23 0xd30b5354190f727e4783292609f9575fc7b88312e2fcad8db064c70cf22c7a853c95b025780cb5605b91e20c5999d1a60e6958326a49d0818aa8ee50cb1a9e274e69a90cf62c598b1b561cc2859d10310331d1309d24c58c1dc5bb56578b78b999ebb81dd652bea28f213e4ecdb06a27c5d865a0641c7986d9ae13e5f87b89632a3d96507b204204cf06bb5e9e84e8d791e6746b9ceb08ada96d395f14b4fc60d4f2c6296d58b719e5fc62d7336a34e95869d2b39c53d6118b1669189ea0655c53d0f19b29ebe98e157584a394b15733c9eace1b633e36d731763d88f2ea1bd9528e4fc4aca7aca0f212c9f06db2a6b8caa8a14f12ca296313f44c5a9331e6316b799d4bc3dce716f2c42ee55c572aa5145556f08998e4f851ccb2c44584bcc712c798259ce5f439cf75fc5fc598d715e5544c83d8ba5f840cb11662dcbe8b51ce4bc514be92b2e6674aa8792fc770db11e17c878b0a8a5bcbe8819ce0d69199ecc952041d8b4f4a390f2b655cc729e336b38adb464ec61)))
(br 176
(br 116
(k 7 22 0x4fd13286549372464ac568bf12625c32c23caf36c838579772ba25d0316a13b39c3596a29cb392b28644c6590712e33c551ae084b99860b540c9e8408b116a1e4a389b93b30662ccd8ae30d5d2ae32cd313b20664854a662264ac9985b9a62d4f7040c6716f39c4989e95e226678a7a4e19639d3f07d2dc44cf72a4618898af1b639c5fca38a713e5acae8db0f681873ade22439ccf0b54f413e61a4e16ab293f08912627ccb1e43486d903324c7)
(k 9 22 0x919661bc4e95f11235c2c4738f717e36cd78c71af0dcb29134fc48caba0e306a7844c8189d4fc9f33a226226c58db2c63cd4706ba7e53cc19af21e41d3718b2ae2046b95d29e4fd3b12727a274b28a7aae2ba59ace1663167b87a89fa761eca39a33066d90f1e60d635c658db27e8183795727e40c798e758c302918bb1e627e195031235748905fabe40c32d2718e674b1a264783b863a8662caa9070db3cc40caa96f32c0bb0d4db0c719e4cca28ae5fc4389f9ee35c4acbfa1e0f65f8b999627e3baee2064586d97321e24c529431022d4958f310e3dc89aca2e62066b95715e58c4e93325648c878f749c9f94728666d1316a2bc818bb2ae4ac32c5ad0315e53c5a92b2aeaf8a1b0e21c5f9451134dc8793e0cf1e44982491214a658398da1964e85b8db10333c7d2c431c2e65899e4ac9985699635ce76641965490f20e1667b89394e4ac32c9b09b2fc0ad48cb997d06b6a49b9b6554af0672466383389d14a32cbb0a918e2bc4387724e554ad8b314532d0304cd3d32a5742a4ad0fa1527a9b620431c891631ee1546599d2aa5d9130c740c44c4fc9996f28a1dc5d9b61a87ba4e3485986ba2640c6392b20e13a35c818cf25629c52850ca912e358b315a2ec5f94521e6593e14a1763399915a29c4789e8bb1431664fcf711e49c6b9e608b4f421cbb32c14c6388f15a5f90339c1b6b988b24e31c5b94513e23c6b8b30fa1c44086d8790fe22c4b8c70ee49c9e90e2ec2045509395a898bf30cc9))
(k 9 24 0x5799e25c458a514e12e598b70d35142d4870d530c3286797e19e47844c8b35c53d2b0589a62bc958d72742fcf324e113574bd8af2865bc8795728a33c9398e16228a2589b89d1dc1156514a0c32746394314a3d8bf13733cdb14f16616633c57a867b841d4f0db16259467a8636a4e9132de0cf5143cc9192b20e5155d2de2fd370f322660cbaa8e0db50d7304789d1f4094bf92713a6387b8b22445f85d13739c43c9b962aa857419d4b4dc35c63a9e3568788b1ee2ba958a3afe1dc4e84eaae4cc31ca7a4e14b4dcd392b1a232c9997324e1ccab97f4eda92a431c5786529e40ca396502498ea58599ee59c4592713a4cd3d09d04a286ba9730a58d251597195664392a2b2217515d6f1912ea99854845a2614e638bb1662bc7b8a5937256a293e14357453d6f24e58c99b5a14a14a2bc5994713a639830ca55c939333b211e31d6f4f436c23c5dc892bc458295453dc4e96f22658c450f713aaa86b8f722641c4cd0335adc8a792b05f50c9e8b7053cdb274cb0db41c4f4f304ea9e674458b32866b8538bb1452bc3e8a159c52c63a2613a35c8f17e618cf9751ee30c999632e623c57c6b33229655d551976a42a55d1552fc55c7b9332569e8a295725640cc739cc9))))))
(br 164
(br 123
(br 122
(k 8 22 0x1fc4090f0b296618e112609768d85d95e1769d89f15f1366a8548b32becb94b21e5d8971ce254498d611224c9d95a2642ec4acb313e2fe6a8932dc256c99612f22646a88112e4bc7703da3647852c8789b15a95895ac6264a70bb59c2ccbc9922866794f15f35e1762dc9394f2766797f2c6166398ab93b67cb78aa88a51c1bd1b08d8f66382656312650c6911b2de978a2961236264c936c2aa5794b10250c9790f13e2fe554a399e3553301dd6521e2ec688951928d96111e554bb89f0ad166bf8c729e354bf)
(k 9 29 0xd30af24e53cb38a112e4b4998a79272c6554509e61575bca58970fe57cb39d66a81a362d6515e3ac5f8911e656c6b30225460889514594204bb50c6485f9430bb24c9985a545266584b793d0c259cd319233d770a15e40de554bf90f4ac508568b71aa1fc608b2aaa3aca58970f6699792ce21e9985d99250c6793a2be53c8792d24e25ca58af2fa26c57c9987f15e67caa89d3549d96328a3345f85da8633ce70bb1ce478b592b28a1d64e94f17e6b43cc8f0bf50cb3061c9d15a62cd7a5633c4b82b4358d319a3052b2b2b295513312e1f4c58f356c15f1ec64aee598b0ace23ca197936c17619a3b8a19822d4548af04498252cd51920d64e84196e1aa5144e8cd1921a82ec3a8ee4d8a589619a459270b29022964e899192598328813cc0b355c9dad24cca5a7a958cf10527a5f97913b266b38a591e4f865c102438c907b1ad770353064f85d94b28a2fcd514f2cc258598d34f52b28e2ae5bc29caf2be23ca79d628a52cbf94f11e2fca19475942aacf8d310623cad94328e6d97931c2ca4cc18eb29052961fc4e8890bb39c26cbf0db50d631e604259879a7a958959d65e42fd670bf23c678a193d2662fca398316e33cb788f2f259c59b0257c9da360d2a2ade28aa1ad2674554d7b3239c664aaad655c5dcb59832dec8873b0a28ab884495e2861842856523639c630a28d61f4aa9571a6258b78ee2ee9ea561450215952b31664cc18831a361c50cf30ee5d43e92d2aabf95f12b53c479272b225c46c9392d2be554a1ab65e499a5e2ee2561ce3ac8108158ca793b1926389725a2c625675a3613446d7908d9d658c8f28e28623c204c728e4f84eccf2be59c31cb097f12627c56ccf62c4b99f16e29c5f84b91e5dca786f2b234d650e74cce9))
(br 103
(k 9 27 0xe75944e97f3062bcc08cd0e7254828c946c35ccb2ee31c4b835c299830e6236a2aca1aea595512e31c498c925a6d9471371ae5dc639030b99b62fc8d8c394b5dd331a949cab84886b8af2d24a86b97625c16640c9d96135c6b26e55c5f881afe6a86d94b3242bc5d8831962cc5d5330a7324b089db5e1ae939571575fce71030d7355474f455c515372661f4b195528e2e46a9a61a65bc5dcc599914e6056314b5e42761cc46cd329625d656b4594cb14b12e2fda31766ccb39473268782457123640caaa5e10f15e5fcaa947594739053563342bcd71aa254978579a660cc099330ea1827a9994712655cb18af28636ca92961ae2043e8579ce2fca389524e4bd1b0bf8cb28e8da6e3242bc4792e1ae5c8b199a1d45c4d318e7484f49528a6acb594b14b266458971032d44d8c71032ec669550cb43ccc89b9a64b4b18b2a860d69786997e1ae7493e1aa25e6b85aa362bc969452c629e6388db32326a182ec48a7a66863892274688611a643cc3036caf15531cb396356c55d4326e1b631c2cd2f52c9e850caf1922049b9ae0922294709795e52c4593d12e3245c947102255330c74ec4bc359aa25e2549f10315e6182cd3339c4bd0f09d27a0ad274db32c5f85683d9770b293a569b656452ce70d71ce9989b97e3446485f97227c50d0328e30c879767a8152818b917ea593b29e22ccc97528a15740cad14b324bf8aa94b56c36cd709ba9656d431362aa618819961d25e440cd74f440caf0255a513a6b8590fa2e4bc943103554cc848a0a32430d2f17e3a4668c09a699840c9b9691b6c0a8e2fe266c093b2ca186748d0a86302206adaf22ca9b86bc6696120a4dd8151c26cc946d07)
(br 93
(br 158
(k 9 25 0x15756cb792f1ce3069d98f1e6604c999f1a62fcbb96b09f2fe39d2b5a449d670bf2de9983446b9725850529e1660fe6b8b919723c5bd8f2561aa694d09a959c67cbf0f364d4b0b0ab659c738d51e634c7597130a53c979932d652d5f167186414c39712be4bca397f30640c39d335e4ba93e56c3f8b796616755c1fd4b39c2c2739691425787598e2eac797f28e53c9d89794f2e251cbf87f0d66d83ac52d575bcd398725e22c5795931e5fc8f0b92fc166a593315e51cc797f17e24ccb0a786aade284648ad0c12e45fa964bcf30de88952c9594729e4bcb0abe0f352cd31692b653d0313b18353c5999f17e2bc6996928e2e4959052be5fc979032c26b82bcd715f16535d030b3256738bf0b736ca38a79e62b69793349d8b17716b53c53ceb19239c5bc9f0f529e5f92b33e9b86b9370b4afe35ca596f2766a95b0c18a132e6a4b39472b64acc79ae52c69aca2de2fe9d9332ae6cc5f98136c594818f349c1ae9b96726655c95b3e30e17e3d94b2562bce713b16739d0504e9ae6186d8bf4bd1b)
(k 9 30 0x31c6187b053cb7b5a554a382556c6193a1864791b36c65851493aca66c46cdb17231c6597e17e55cb193b20617e129aa27c2fd0f07f026d1b2aa7989318e49cbf39c39c46cdb1ae5543a88918627c4e856ade4b45c88da1e32d3315b1723444785f9aa30c5d0b910eac8ad96529e2aeb795f10626c659551ae5ac8789d11ea5835c5bc35c7d14231d4b0739128282ded09ae5fc490b332c53ceb0d72bd5b13e2b6554cd15b27430c2ccbb97f56ca783fa962fcdb21e6b4cf90f2366d9912c655ca398325a30c4089f2aa35467ce7096b3a55c6aa9617e5c856dc117e828b786d8ee75828a5f9cec788299621ebf873955335330db13a5dc4ccbf10e6b44094b13e3346a9a634a5a52f4ac56c344458ad9b631c224d519634c244e719a5f8b491e40c2667a94b2ae8787993e14736c698e72ee5646b94529627c8790519aaf86b42e8d52fcc890519a43c6195920639c4f88f2eabf87a8f36ac97a863360af1a63d51b21e0cd2c6de97930e63d752565fc5c94f5945956725a3acc18799aa41537))
(br 153
(k 9 26 0x1652fe328c117f5dc52cf50569ea135c10f520450c5f8d710230a8a2ea9e852cd713d3ac818f321e186828c92c61e67a9726b459436d2b09541c62cf325a14287a3618233454883ade17e8d89e95e38217e618c20c2879ce0b6689b6304658b90af30cbf9771fc594af106354738b912730cd70c918435d4b31e16630c30cdb4bc458618cb1ce49c254f51725fcb392f2ea8786b4b193d28a4eccf9b6254b395925e52cb706196632c970958cb35c4b8a921e3049f11b1aa324bb94b1ac608cb4f46d8b8ace5e4b19472aa1f4c792f3ac4bc878979cea1813e65a561bc308599b64bcad9431ce5d50509f17f35c5798f25e43ca189734c12e12a4fa7a36c27ccc9452fa4b46099b2ccaa94728643c1ae9e95e2e42cd2f20a325030d728e4ac6491b2c26bcb98a910539cb788293d1ce1d65b8ee1ce2a45b95513c4bc611052e446c9eafe16ea584f9032b263c9e85f18239ca596f32c41430c9525e5dc459a68393a0af0af12e34d6f2e4d68db25a15e8d8cb1ce1725f9d20950d3415071ce35cb29672c6564308be86136cc590f25e12b5bc256b2a960c14acbf97956cb19592cea28274db0db35c5fa4e09d27c3799121e5d42e9c9127594ac96725e58c8112b24eb085986d897afe1dcc312627c4089514a15a4484bcdb1ce3cc6b952316274c10db152b08359920d65f9ea2ce5cc659071673ac1ecdb173184738739525e4608196de8c927439c6f2566dc7597118234cb3ac216f5ccb895e63c978bf4f45fcb19611ce5dc9785f8c2a18608d309e17ce909d09f52cb198f0c34bc3a49e92d2fa22cb290313a27cc120a1ae8786b95e1e6688819921524acbf05faca4b49d8b314258c13cbfaee2bc878b99072fa52c9690f184979a65c85c8c30af3cc5fccb0af35c30d431d62969584a92f49c66cb09b94f42fd2d354a7)
(br 162
(k 0 0 0x0)
(br 83
(k 9 28 0x10315e4e88f0ba254a19071022e409d36c6ba563cc8188f28641c9db4220e828cd2ea2566a96718b07549ce90b8abe6042bec588f1ae63d692de3062b4b48eb1a63ccb98d52e241caf96717eb586bcb7b8256c818b09e635e758d79ea35e2c8d7ab22dea79670b314b2e46aca128e2c26d8598b2147275850d3196638a397323c22cbfa06c58304699ab38a798eb11e56c549aa2b251ce955c29e59c97304eb191354b59a55bc354d717e2b54b15e12e64853c5acb3ae2b798f3726a45793a1ae56c7598e67cbf9612d251c9782446496731e27d4b18335c738af1d65fcb0aeeba82bcf32ee4bcd78830a39ae8194f0bf9865bcbb99b56c2cceb2be1ae3552b04e92b5a47988b36c5f94b17329628e6a879b361e6ba95b2765dc6d90317e4bd8b49d3d0baa961934f4d309f1ec8389ea0639c4f4eb25e50c57a6e306274b38b39eab1853c3cd6f1162bcb896728e24ec595f2b29e8a386a8e753cac9695d45bcf517526ecc9550e95f449d7f12767449d5b34e4bca19075e43a49b9432aa57cc797f2d62e4ad98b19641c6a96717e4ac1aa274c98891aea58d320e4bcb58bfa7619f22da717318b29e6a4458cd1a6244cf96b52c97a0627652cc709daea9b8c58ee12764d2b0f32b640c5fd6951d3d12b27660cac8c117e56c798db5843d57d075a6e4acc58bf6656517520a22ccd89f27609f31c618cb40d0f)
(k 8 32 0x3ac658db3262bc3246b9cb2ee65cc197352d750eb614d69592ca6e4d29072be414b4979326b78cb8a52b662c57ad61ae36c63b4e5fc39d61065cc58d3b52302cd9ae55d4b2b22bcaf8aba0a5850315b4bca38508ab9a61b6598e71ea4ec6ba562f213e30c4ec6592213cd72ce2bea7865aae1aec186bad22dc9788719228e75875a561ae276818c11964bc759661864ac754b320653cdb0d752d2709f09f5bcd388f2069b8b48276b28db35c4989720e56c68ade32c6386bb1e51c648639ce0762766b92b24e0d232c2f8b315435d9f0d7254c312b2ca169594829ae56c738839863244dc47a8e5783597913b6049b94b2ae4acd50939662e27a8d34bd1b)))))))
(br 176
(br 123
(br 137
(k 7 19 0x34c4e8ac93f0e91a667a762cc13b5553309357d651e63ac63c349760d357491817d694ec6498731c5f89d9651922767491e2bab18588d549d3f2fd5b336354639831a63ac5d96b2ce4ac2b667a763325bc4f9971a649d691550d52a55f0a913f5554f13f0b493aaa95b29e1d4488b33242cc23ccf16a324e94b424e2fc6389b0b14b4a90b798712e2fcbfaba57cb18a3a4e4f56909f152598176939524884f99256426c638b34fc9986489d33cf5)
(k 9 25 0xaa96915d654a393b15d1ce17739cafa662aa46c8297b55c9f8f328e28eb4846ce7266bf82d6aaace594a3a4e34c5a43a4c913e31c738d51e651c9f9422ca49811e649932ae34c7494e67c679472365a459d334ec48cb3af2055cdb5a5772ba2ae66d3b32a2aadb9471a6594748af93f5c47988daf2a1a7a514968d481bda92bc354772fe23687943166d78db1a609355d6f16f3cc1423488960cad8798fe58c3cc1765093ebf83cc892aa6b4aba5a27a1a6bb8f225a58c759aa2c62de699832b62de6da7614246ccd97f14e3cc5bcd363c2d60a15ad455bc578a909f2dc8d99328658d0f0c7a7a73839d3d1a6304b35a422455cc797728a58cc195b5a45552d2ca34cbf0af1ce0fa4f94708317e2b6598a731c3ad450b32dc5dc9d09e96639cad1811824ecdb05fa7a799922de2cc17cc71ce2c4c78af0af46cbf8b78c715e5fd7711b2fc939d295869859439d434cc578a1b025bcc78555334ec3cc8f18e5fc9f95717e9e94525a2c55919b1ce3cca39651aa3a447841afe09d4acb319b36c574d32764fcbc95919ea788d8aea46352aa99928a4fc498a38bf11b2a4878e09ce594568c113e3546485489b1ce5946a94513e2cc4797627a55ca28d51629186d99ea18d395527ebf891ab217e1b62fc3044e8c726cb293d27ea18c913e34818551c64a1e5954327a9d89197f19231cb48831265149f891ab6538bf93d2b613a678a197e5146aa662aa166ad93b53cf5))
(br 103
(br 116
(k 7 24 0x7f0d320e39819d1b0f64b43b92313344ca91920b315c3d87328620cb192d22624cd707531c34c9f2e25fcdb8bf16e554a79472a4ab8790ea20c3d8c91621624891314764ccb034c578814f4aaaee50c4f94f07f44c6390728eae86992d15e4b826c6ba362cc6497f11e48cb194f26e41c639ce1ce27c58a4e15a34cc3)
(br 100
(k 7 20 0x1b62864cd3d143414b191b1124ed7729e2fc50c9f9272b663c9d8bf1ea6b86b8b995b27abba2611b6a5774f4b79673265ac4992328631cb193b4dc32c8191b15e8389ba1e15714e32d3d20e1f43588d8ad0aa5f90339c31c10336caf166122b79130db2ed771774cc1b44510223c39cad13310624cb195529e4ec9194322643c819072741e56b1d45b947)
(br 92
(k 7 18 0x10350c30c46d3b50ca395b24c4e86535d030af206c189d93615e538379731ce29c8d8ad13699853a7e14e91a7a2469b856c7928e4dc4d8a953c4f4bf0d534c0d34b4528ee49c638a91aa1344789318627c0928294f28e5a44b424b8627ab99551262aabe93b09d34d0305326d131330e62fa51d0315e4ec9186ba3634d070a72864cc5f97120635d0f)
(k 9 25 0x2762ca2b287a6e2caa195b29e0f634c6589312a12a488c31aa27d1313329e7393d1551332aa3995b28e46d070c716a12a399451ce29431d0f2fe56d5d0aaa264f52705889996a51d1317f226658c5ab616acc8aaa0e12ea784f57150c2742757f1227a889ac628687a0622615e23cc32e63d4b328a5a4be8c714a4e89b11659c8d87a9ce4dc5f8b71711035542dd4741c22641cba91b28a2cc9baca58c5f9ad12a166489b60f555481846d4741c1228d88f12e2757110327c3d4a189f236355630970d30ea8185f16e4dcaea260f558ce72c413a7a9431472aa1f44797517e2dd0722615e4b89f34432c6d87d1861864e85896e49c5f8d343d7913b26646cbf83da26594528999452ae4b4b108a07f44c9f15b1372c56313b35427a4e8b140c554698af28a46c818d52ae2eeadb320aea266aa8e14744cc193327a2d2aaa8602b9b6b28d543c31c5d9ce53c554ae8b717e29448827c9d35d0705509f17313e1149d10729581103354498e709f18e2bc878bf1e42bcd113d1ae44c5b8e71624a8ad0a710f32c57857a6e2fc498e724440c8d94711320c274db2b628a83ad209f4f4a19630ba1bc3a8b121e1ae43ca188f24631c4f9134dc2c507103354498dabc9122462c456d1b0db5944b8c716f13f46d7f13b50c4f89d94343c4ed550589b6a38aa8554ad2742aac38af2ec61d711692ba5cca1aea2ee39d3f08f0c0ae6818af2ea4887398126e56c9390346c0daae95524e2d2ad93f177206408b71795946bd591734dc40c6584f1762cce712627c5f9ae17340ca1a8e9e8ab93306f2bc2d858a364dc918e71261624f89189f13a24cac8db26c4ccbf16e31d0707b1034ecb188128e276658d70b311e31c61d0317c35c568c5aca50cb1892047a06124db1662fc2f8cb26e5886bace1ae5b84b4bb2062dc278b5122268818bb1dc4dc9193318e1fc4dcb335440ca395d0e659cb193727c1ec9b0d724c19d0744ca9))))
(br 153
(br 78
(k 9 26 0x2aa658c115a3445d8d71953cd590b793f15e60c5a8c35546ba0e0791ce7a8d72e43cd5b0b94ac554ac825952224db1991675557f0b91ce1b6bb9921b6554ac95b2ce325270d492a28e58aea0bdaf2aa9072e24acbb85cab66b44fc2ea358e72566b8d51a22e435cc92a42beab9797542aa325a52b655c9127627e62c254c38a155c9d9716e45dc9d95b24e3d4324e712a40c6b8bb6f46085ad7932ad8810306927dbd1accf8d3182aa889152254bcb021ce192aa8bc9ea64cafa8617716230d5f28648cb983f8af5e49f9b61ce61c919551625c430c65a062e29d8618f33d44ec619ae5dc694d8b5a16b2ce68d8737239cd69bd36e4fca195b2ee6a4c998359464c4b9ad09249c818c1152b9835c1ce6b9075bcd696516650cc9b7a5dc35cb28c317255cb594315539cc997761c55523162c0ab29eb32304548fa8193b2b6284a18730a922c488b510609f40c618d12b63046a96626c2cc4b8f61623045a8a941c9584f92b2dc304619720b930c4f0b72063f8b78cb16e49cad84595f0ce1fcad98740c114b3049a7e2d45b27613e41859b361666a8648b930c2a4c389e6b8af9551472864b97617f24c2a503166378348bb1a232c25ccc8cb5dc588911030fe50c5d92b30c3d9b6050af24b8b908927c6b92d34d13)
(k 9 27 0x1662e4102599d62ba698c10c13d457a7a1d62dc3d8af16a30c4d0c31ea8385ca5627a5f87a92a18b4ac83a8a16cb188905f93e2845b8cb15e2444a85c9ea295791791121525c85ca563d42a4953546d857cd533205d16a9eaaa13e5c865afe51ca19630e73d451cbfa061666d86d8f52b4878b790f0579d6548db20e9583ac73a56a282e4eb1a6304488a924eac9621822fc6d8a515e5e45c99209f32c574659a658c5f8f51b630c96a260618609d253a7a2f28392b192192328af2263a89e8b11422b43e85287b1ce51c39cb11e6256759521d42443906a4b94f4490d31d61726ab320d55549e8aa9435e48d9472764486189e94a2c5591031ae3550f13d1666d82dec097f21e4ec969031962dc549472aa30c6b3242e446c599523241ace72042c61023f92d2766b8af93e2be7586b8e61aecf8c308934c25c698379ae5c86997e36d1305952b43c648ca9ce5e4ba95924657d452ec2ee368651ea294bf9072aa29c798d73253d17e6642262bc304e930c7503527c226618962c63d8578e939c22639c9184fb5216eaf9554f435cf52c643cd6835da909a6e57f332548408f506b8e9204b9a7ab285dcb19d258827e64889204e49a12ca13d3ac818d70f22ec37966254588db21e2fc3888d9ea3b8bfa8a1712b62eccf95f28e5f4a296346c28e8d8ee35c41d7f21e55489af20eb2e64087d2ca50c27a549ae34c6d8f32c60b357ce905f1d227cb78bb39c2be27c9f89e8f2408f3192102448ae0c14f50715e2fc87865479a7a36c5f8a50fa344578bb3d4bc8b15640652a53d0f22dc4b87d11327a7587b02aa7a618899a20a94f4e90d12c47986b97e12e1e4d309e94320e25c798f523639ca28bb5e4618bf1a66043eaca2e25e4448f530417659859a8644cb52e493))
(br 158
(br 93
(k 8 25 0x2064ecca88187540c9d8b7326608f318e61d8f13b6e45bd8318f5d448cbb95b5fc3cc9d89f1d650cc0873b1e648818579ae304798e717e5c89d8a18a3986818c717e3cc739750e732448b3e33e39cb7a561725d4c38af0ada0651c5791e2fc40cdb18f50c604f30cda064acca97b0eb2e45f8f3286aaaae0eb5a450cf557c24c618b30e750c6584793e3cc8193a2ae5d46b98309dad2bf8c3b1e1db2e4ab9bd2fe5e5032bed48a1ab227655c57c9d8a120a21c589571862cc658a740c1823546585c98629d0313b3ac8f0d72bc2b28996b10e7989d865a0691827ccb324274594af192226bb8c336c5f84f8f317e73a4e26e1aa818d709f5e4b28ab8aea062745797269823d692b625c489572864ac35caf1962565486ba6e15e49c619622fc4ac5487b2ae414698bf1d12ee4494336c30cc91672fe50d230c33ccb2855cbf39d1b)
(br 83
(k 9 24 0x6d9930db50d5718235c7a8b7a466e412ed799b13e22c1aeb49a957439a760af4ec2bd6f39c2bcf30f32765dcb9055d2b276b49a61821774acc58f32f656d570d62ae4796518b57ceb15b2baca9790890c72e625cbf92317e286725075ec738f31d66e4196a18b38cb2bc4f9bb2f641418673a762fe63839c9d18e9584e8af36c224eb55c31c224d35e43ac3f8398eb4acbdade075aae32c9d95e4dc4f8a198248c6b96f2a455d7560416623c6b8f332222cc1286172dc9cf13b31eba8d32f218f51c3053b26e13eab97f13a6f4ba9651692a43f96f6046a4bc8f5655030eb06d8baade18281aba192574baad215e63cbf8d720669a7657c575430eb654919d22e6ac8658c90d635c9d192204478971862846a8b5095069354af3cc30cc7055cb7ae665a0673c5e46497b31657c549675d42b46bab61ae1ae61a76206918aa89d10e5e42be2be348891724eb7a246ba95b0fe196479033ac20c5890315f48c619b62fd270548eb5ccac9b91aa2467387595a34cc79652ae1d65cd5b15541c10232a64aee2c45c8bf1aa31c618d32baa189f0eb51c0812a54335c65430d271b61969195720e56c48ceb0c3564699432ca2b27393740d3f)
(k 9 26 0x1473ac818cb46c6d8e70e6244569570975fcb88b315d5542446095210634c739aa28e26e4ac5715a1e493913091354bf057a3615e958cb1ce1d4aa8ad2fe55c46d3f3a43066a99757c34c8197115a5c8819131d62fc5a8951822a4348e70921cc7489327c44c34d370d31522bcab8ad18681891a0e206738699722aa59c9d90713b4dceb061b5e4dc698a3a7e1ecab8911d22cc73a36276b888d957362574b29952be27c6a8b92e295ade16e2bc6a8e756c23c605551554dcabab216a2fc11b51c9397e1066a8eb2060d52a481927155224af12757c51d3f5a4154a38aaa6e4f8898b4a8e2448f0d55c420e3ac818c31b6a387391e15e23caaa6e1d640cb58e70d24f8730eb152b8847a4ebc8aa93b0af3ac40d3717e50c6d8d33a43ac294d32e4122aa89f564430958e92b249cdb08f48c9b8c32b62b44f9130c339c46d030ad2e4206899aa15e27e5bd5d20639ceb1fc182ac840ccb09f28e50c564f330c639132ee3c8d89122265646594307324c59450912698488eb5d41d6b78e75a42dec799213e5486d8ad94734a5fc4f8b72ce18636d3b1734ac6049d97f16e32c8f326b4836d3b256d48b912b2867385c8db2cc4acb398320e56ceb09f34cac84b95b1ea2e432ca13cc3369d8eb06d95e958839a62e436cb30b339ca18285693cc3cd591cc50c2857320e51cada06ab8cb8eb0959d6b78599b660cbc848a46196818c5847ae6a3823c6490324660c608b5172de8689422ccf31572b6ba89586092260cad89598e898598cb15540c5a4f31034eca3856d13304284658894144ece713b3d4594db35c1a532caf14a5fc6b8ad12e39c458c716e36c32cc91825645c9bd1525a53f49c2cc2a4d717355c5896537215e3d8d31221572bd2b1071aea185982558350d9b1b912b19b2eed29b11ae5ac9fad240cb2ade19766d791bd5c42ccad9e60349861fc9fad26543c9030d34dcb288915262d4746c9d)))
(br 163
(k 9 31 0x2563ac5e4db1051b6839630cda0641ce913f06d94533e4ea0e27e7488397243cb38b2a562fcc30cd8db40c5acd32d258c75a6e097254548419122fcd51031869384e91b15e12e274c314e20e6a8e911e18732c4b8f513e44ca197f06591e53ca19632d64ecc1082a3660c749132c653c619a60d35e4ab88f12e60cd513a81844cd32de5b89b90713e62cb593b2ba61caa92b2ce44cb99431074fca90839a65f832a89ae64ecb194329e2bc5753715a4ac6989f9d25148d846d3f57c4dc8d91216346c9d95b2ea16360c8f08f44ca283d0892b441ce90714ac18146caf2ba274b1a6eb48818b19a630c236448e957c7a91325655458d731dcdb07493740c2b51316e2fc688f525627cb90f51d24ac618d117246c578bf49c3a425641caf1d2b486897232c41d0327e2ba40c9f13f44c59c32cd523653c538e926e36ca914f13a4888989716e939d61a626e3766d96b40cb391b1a22d45b8b917e49c61a1e58840c6a8d21a64f8eb1a6448819b62fcafaf2196798659ae62c3cd6b21e15f2251b0819122fd5b069a363ac5399931e56cc18d713e24ccd95e16b5a5550b167422434d134ec1d63b8adafea79570db2aa59d2b06a9129382c5833d423c8d9452d6b28758b49b64ac79875a261965f82c4cb1d64f86a9ae548206554b116959d371d10baabacda2655c0d26d9ea226b28899e635c4909f0af9a633eab8912c436d751376e48286b94f44c95844d69664b2a86206414758a721e4ac6b8f309f21cb28bf2ae3067a97213a2265c89f15e1d42e423d132c4ba986256196898f5324bb)
(k 7 20 0x32a53c564bc86da9eaca8a8198731e2fcae91b6549d9694dc36d7f14f1772d27049d91b4dcbf9651d6c19271430e74dcbc833116284758d72e43166daae17e48c9b9950ee1b6d68d5186306b495f0eb2e4658e74ac224d493b0bf674479752b250c5cb220c90c940d452765a4ac8c32ae828938eb09740cb48d72ba11ea18a797e3cd13))))))
(br 106
(k 0 0 0x0)
(br 172
(br 123
(k 7 19 0x58a9656ca193b2662ee34c799332b663c9da7a34e50cbf8568d1126588771a62fc5b86393e18e9da260bb9767a825adfa265acd68f32c631cabade43c7b12d09f25a639d22fe50ca78b7aaaa188f0fe3045694f2b65e4ab8bf24e4b54b3323cc87aca18e50d2f0c729e2469e9ce089614bc8b4ac643d45)
(br 103
(k 9 32 0x16312f0934b4c715e6d967116334c999929e50c918a59ce4ec32d3f0c730c17614c3b92336cb11551132ec6b8911ce81863a4e07aa86738b719a3246d9770e76dcc8a8a04e9ea4b4c727650c579571692762c631d1327e4b462d550c753c53a062b45f8cb12259c4ecd71ce43c6bcb48af332a28e9069a2632c2b93f19d1451762c466a86614aa9871871761e87f1ae52d0f25e56c52c24c2dcaf276615631435cc34c9727e276bf8698aaa7e2b8579ae0ea6389da1e6d85d9ce9baca09f51454822663aca40d4b2e235d07103246081a76c385d85da866392329e4bd8b2aa56c40c739234fcde8aa8e74dc40cab9a649d3d10f196414969232063246d8bf19a34cd19912b66dc598a90a1b22b887399d2aa34c6592f2ae1ae34d0715b2265cc9e8ca2ced890f2ea1724f4a59551af43d4362c27a44cd71ea1e44f4c90ea2c4b294321e248b89221ae5c4aa89519a43cb187513a3d481113079226aa95719641c6d87566458ccc93d3a533058a9631c64927674b5861ca2ac61dc39a5e32c4bcd72e25fca78ceaee55c4984e93728a9185f19a64cdb16739c61863a0e04bc7341c738db0561fca583d12249c4b8bb16a2a45b96b19aaa9454cc26e2bcdb3a459c2c52334c0410e22245a8a90793245890524edf8bb274ab97109d4fc2cc8109d58cc88aa90719a6387a9725150305d8638d35fd9d18656cb49032e29d82746388926e04c93a2ec4484eb4e3a463aaa3a8491bb4edbf2d60d34b57f0b8a761656754f64c2a49d99209392f554bf8d16fca5ac60aab3a58cdb2fe3d4c9ace20631c69a0e13f1062cdbf1724dc5d93b2966b8b19272665749f8b913764d7944c13f40cad93b302bf93309fb265dcc09072665ac97ae213a6986498e16b2f662ccbb4a654b898f32239c818cd11e5fcc096918e2fe8994f5545cc73a4e2fe9b8b9aae9e80fa9d86993ece9671a25e4978f518640c6389b972514c895743d6f)
(br 162
(k 6 22 0x2e4bb93a5ec5dabe4cc87972172de8afaba172c097515f7642edcd50c4ccb10ee0eeb797120e0bf2ec2ecb16541792ca9b97727e30c58ab641ca708289341d9109718635d850f35a4bf927)
(k 9 30 0x7a8cb1ce64c9782c5373046156912f55445a962ca3d5133321dc9d97f14b0891bf5bcd48ea1b6b38c71371625b88b1911ce9d815e4eaaa53cf508997261a5a3322446647729e9388192f17ea18568c91432ecad881a2669455ceb06dae220e9f8b4b5256c3251315714e758d30e92e6274b8a06638910639030b94eca790727e5dc97aba18e4e9ae0a75cca784ea8648cf3027ca731c31d2f5541ae4e9552f24fcc995d3026bc7495749c0eb2ed5d34a5881cebfa9e57c9786997f5cc8985da7656c5fc6bb0e09b5fd3f1232068385393f5ac48c2046baba605b707594e5ac2ed0355c48c739672e644cd29772d61b697aaa2aa4fc64ceb2e62766b95720e44c7398e12f3d434ccb20a2263ccdc8d330c32d2317117635cd28c993e818de9551ae5a57312f1ec6957714f2062ecd198b59436d6730239c5953b032cf31b6594738a91765988f276ab93a2fe39cb998f2760b927c4e97140c554f5302276ab962b78b585d8c396f5ad6537e276839931923ac176bfaee3522cebf9ce1ec978b389f892588bf923555374f427a32c758d30f556c6b8c91af5ac32cb3a26aa85953d344bc89796e16e9f85e53d64c4f53b10f52c5c5752ae1d634c539a332e08b16eccab64f44bcd38e72ee29cd721e2f6b39791994fc4f59313d4eca59570c319229cc88d31aea184f4d7143554898c93a46945d8bf35cca8c12865753d16264c918ad1a212f4f4c313655cce85b8bf44c44cd30b5aaa64cce957296758bc8d73242a43c955332674978c316b34c749576a444c96ac612f554649ea43c4bc9e9433cd8b2e43ac608c91125944f422462d651a25acbcaaa5d44f93a126575a90c92aa5386b9951ea60cc897b3525d4bb97313e64c459572e250d9941d33))))
(k 9 28 0x2cad491b0d314e2969b8589373ac3468da8e32452c9b9ae9e85c9370af40c498b719a1727589ba8e3164f89b99235d0708d9d652c5f8bb9ce2766d8a92b64b52b0e7172324408d749c2ee15e9d8c927e51d3d13d3ac3ac9d8c90fa2549f25e4b432651d3d2765fcaf92f2ae4fcad92d0fab289ba866388db3220ebe9950b11862e46b9672fa46c4fac612e4dd1305c4eb28e35c73832d0349c6da7a27a4489e942654b3861a261d6dc88997759424e58ab616251c930db2065c46b94b30e4fc89a7612f35cbb893aaa4fc839a11553acc725a1ce51d1b0d34acc8ade61c978d32e65e4aaa0e51c6689714729cb38bf13b4dc9f849a961867396f0c756cca86693758c34c8d87f116334639661b6968a399628e52c5c90744c2cc2ee2b92f1725495525a56cb194718644cd70cd23631d2733c3ac3acbfa3618eb194706334cad8812ce16a8993f09785952b5dcaf88328e1bc9f895a262bcbc98e3243d8b12849388991b19e4fcb38b14ec3b82a49798e9685f8c763c33c20cb339c56cbf8e723cf7))))))
(br 150
(br 164
(br 208
(br 122
(k 9 24 0x13736cd699f0bb5647383048942c4dcaa8c208f36c9d15b24e564a98bb18651c818892fe4dccf0bf1915fd3309999e42c818aa8be64c5ba5e2a640d3d0c1ab61f4b796135a54c3a84e9b62dcc991b3dc0ba6d8c11322a4a98d54ac4dc35456c619b65d89d23614e9e92b13e2de2a6aca060fa7386587d0a92fd0b15b4bc1842fd552162bc4490327a2753312f10b11e51cf335a2742fd1b1ce4accf93343c0ea6d8e70f30691d4bb2161451ce2bd5b43c54c8b15b40c2d2818db31c36c8790324e51d7310b10b08b40d3d0c91d4b78db32c2c651cbb2dc4cc4ccbb16e30d2b1ac2b65d89589b42c54c8f12b36cf762c3dc398a91a240c798c31aa1223cc4fa7a31c4f4cb2366d8750a939c618f319627a5389e982236499030f74cc264af18e648548548c25d8a989f1aa56c5f8c314a304658f312e5b8308b4a7a6782082ec751842509719229cb78ad176664b094518e0ccc68958af1761443e88a0485d8bf28a29c7b95904a264b08c71aa1485385389315e2e8c70af35429c750bf33c354bb1342166d8b718e39c678679ee32c5d8d5274b30b489116a578ad31a216309610d205a4f4c10264c14f456a8a19236cb790f2d64bc5286946c2fcd50b663cc30c322c4187721e49c40cb30da144578911712d4658c113d14e43c8706b0242d4a52742d48598e13a13a9e8c12ec04542cdb12f294b68910b088a09e168914f42ec4897e27a6a823c610d22744987d1222695218221c6486113d2dc5d8ad0872a442d990f34bc2dcd5224d7)
(br 116
(k 8 28 0x4595a3090a284498c118e63421e4e8b71160b4498c10520d4508f70d31ee1a643c97a66309031b627c4ad690b751c3486d9924e8a109d19e488699862fc6445f9823a84e8551342e635c6093a24c6196a1b64783a83a9ee63aaa0ad0cf1d4b48c32fe32c15d730ba49c458eb0cf56c1d4c705695b1d49b09d6144ccbf55456c40d6f23c7b94e58432804e9ae266738eb1d4af85d11e0d3274f71845f8af04e892cc84e8d32441740918eaa8a1152305a50616b429d3d)
(br 149
(k 9 22 0xad0db2744f8c7116244448a117e2362c26d9832de012224bb053a7aa58310bb2fc85953176af94b0738772047f13e2bc35d0f0ad0b332c5d92206a2e8188ea1ce27c7d07d0c2124bf059a7a36c3d8b715e2eca1694a50b5b161122e9ee08942c99baa05b9321665f8a91962ec44885b3a1b68794a1761222a43497162c408cb186134688c11743a8f71941d66395b2de52cab83909a2b46d82093a0d4ce85d8f7020a8e63953099174c88612662dea586097e3a8c4a6e26e624b588b32254c638a142d5516f09d21658c32cbb2cc56cd716d4cc5c55515b52c5b8bb1acc898333a63c2bcb32ae58c3090f2de16636d0b0db56c5bd4b0b30c235c36cbb14e5f844849284a50890c3216584a5a7a18e4cc4f47323630cd707330419424c991025bcb30615541d69e9422e86489d0c20baaa8d31bf0ba599eea282246b06b2742ed3d06a2aab785b8af284b186353d17e938c10bb196554a906197642cd712713a56cb19452aa6941489f1764ccb796633e2fc4096f52cd5)
(br 58
(k 7 21 0x994f41c8af13d2dc6182053d32c508c910a13d29c6d8c351c348c169436c27d3d1829988915515536c608b52d25fc658610ba224439260b54cc938652c223ca38c72fc0bf60d5509f52c448a50db174439c909f5649796135a4f4bb0bf28e0a70a45a8714d7264c08bb0d29e9a50875bcd50b0b4a51cc695f2ee5a4b8ab615b354f7)
(br 158
(k 9 26 0x2a464afe2fed79c171419319235afec58bf8b327c2b42b4b31244513305d25e604609d636cb70d3afe2ec3498117f2246084a13a0a813a5fd8b2b230454b8a168324ad88a46c978bf2a62069b85f85d2cce091e0d44882661762eb16304489966fcd792f5c40c4996564ad8af14e31c5f8d171489102604b8891154304f315f2fe02299629c6b132459371e60bf5fc490228db62c7996e192e6879b5e18e081176244309964bc4db1626467cbf0f34dcdf8648859031b65485389234c4f9660f62a45d8f32dda5034c493cc2f8b59595fca38b6b1a16eb885bab61692b64cc489912b25c485a8a45b8a528714a5ae2155d53520cb17e34c4882748f17c638209661962cc5f8cf18e20c4f8f30b70a4490bf0c4a51a20b59962fc5983129454cafa6e236d488a305850678cb2a44c89983a0cc5f8d30da122248c10ac8a5152a29692c2054ad0a915b14a308c12dc1844d05b4538db166104a91864c87b1262445d8c1174638550d219609d54d1b21608a698579325a44992708b40c5b43998f15e2fc608c910b31e45899a6e2dc49b6e24edf8f3224d48714d28d332254c4575409d176308912945698938a15e2e9a918231d8535c1372947994e24c189711862ec648408991a630c648ad5a434852922122368d11ee274549ad2841244e8690d312262431ca70d72061947b90b18e5486b9821aed48448d72dc224a109d13e20435c8194b31c328911e61225f8c11242a41944f88a2fc689661021e632932e282a56139a5dc5f937132152b59477544dcad9532e261cb48eb6b435d813545843cc6b90b0cf0b31ae859271424c86917629c2cc9d0249162845b9276b4d482ec5d1ae638b59534dd851522b4b5)
(k 8 18 0xcf14514e61c6786b9a652cb19832fc2aa2aa2297e9987715a304b497f1a254d0b0fa296c28a121c52dad0c088790a5a460865714244c297f1125a4678a92940ee5a48d96b266266c7963114bfa8a2849d15915542c5d9331425a86786b8c9a665f8b70d751c2c6d49b604514a5f8db28e2f86d8cf43c2aaa39532965ac14a5fb263125b90e308a288511251c438b50a290a2963083530630a6d833c615bc32854a660a9515a51745089a0cf17ea59aa2361520a53cccd8b48d743c50a8a6a4bf9851425d8c713e35c6d8cf2d6274698ad0612cd551852d45a5ad0d71e66aa1654d2f))))))
(br 196
(br 158
(br 116
(k 6 28 0x14713e1a45097731a2d46d93a164638eb2360c240aea13a648e28c130253ce0b362ea328609226e45d4f737a33cbf92b35a6142e8a9)
(br 106
(k 8 22 0xb534c5d8cb08b2746189f2062ce4084e9ea29e6345d4b3aee764e088f35229e635470a7a8e4e9270e294e2edad30430c5a85a8af1864e90b1ac2646189d28e67864c678ba2cc5084f14e0b58ba6b8d65dc5ad2b18d42c1422eb1e548a785a97e3cc509872567b89588f16608ab68c317e7445c8c10810bb2441ac45275450891363ac4f8c30ea2049f8c71423dc658d317e5b86349b8b5b26ba98d31e068b71d6e698b1c116b51cb53a2096d68cb2fe49c5aca3a9e0f55acc6b96584a281d4448bb3d44e88a5dd81)
(br 58
(k 8 33 0x493d4648891660650824e8f31a631c5f8b31924c824b8a10b2367a89d0af714438db1766086950b1023ac698f70322ec1488938a154538b22b4508610a129e29c9b8f32e62fc4c8af0a41283587a2dc028d71661772a635d8128408992122288650821a9604890aa1ee2fc448cf3a234836c292d64dc6789f10224c7980525b8bb2a613c7b93a74440b02224658bf0742c80e82046989113a0c8b3802c096a1023cc658b70d2224c68922b422c5f8db14b2a64fcaba163ac938cb176608bb82648db5e66d8124e5b4ab8a396a3ac9f9711962ecc70bb0f320651c2ecd74dc54c25d3710e17e249271962448f1ee3228d8a38bb25e4e83b89b9672965dc4995708242c738f36a408899092744418f717e2d4d283515a348a58bb1223dc85848a3626c5688588f2746b9922de216b58f74fc615d422445)
(k 9 29 0xdb2565fc40cd71452fe678f72e6549372c254c349670cb16e2da6b85494e3cc2a4c918633c2d4f71027a881860a562a453cbb0b51a42a4d7099714b09a509311e3d54502a4bb0d742c538d4a6e5a9c52c2695670958c13d4a29671ae5c832cc13242646d1ae33c3f95714e60ce28db0d74ac3486ba0651cb995228a5c4658c310651c652ce13236c819ea16a7b8eb11408ab69bd2ea2fc638f71d60945c883182172206609ea182b987a926448ba2fe324858cf25635c5a93a06093a09d186325ad2642fca91960da798cf08d9327b85381a182a296d3d4de82dca91ae1643588a09916e2a4498b3305750b418e5d4758c931a1b41924acf5304305450b935c5d8ba27c4e8ad0540bb08f1ae2fc8b16e55c4e8e286b30c23ca918b1ae265030bb54c4501959311639c498f71d630c4e82289213a3dcb7714608b92cc324618c1172264250538bb37a648c11720a835514d498d35a59c20575184124a106589d05a3086531a284ba8ba96a2a8174b5176224648c11a92742246538a2b450b0a08d92b11b2eca988f03d99e6b8f71d6092818b886914e3d4810408b26a46184d0d212446cd7614b50d7184168ba714ac8c90aa284b086d34a1323d54515a27491))))
(k 9 26 0x15a0991d4265533d442c9594735435464b020327155907514e31c5c8b50ac8b504a3aa167149798204d354a91221223dc5a8891521ea354d719e2e5ad02b4c125e36ccc8648993dc6386a9522443ddad0f32245c8a5863a161326d99e7a87b8f52d56f2ea18436c33c4490e35c4c8b78ee43cbf9530571ac36cc91935cc54c4f2c23a864b0a1421d5ad42c36c8d95319342c5646d97f2e6d282d19e615470bb34a2eaa38871122e42b8150122a4ce98519415c216228615545490a0aaa1628e3a8091526d82d4ac1ac42cdb51435a554450db1923a8911527b853ca38d33065bc618cb16635c48a562d652d0b27e33cd509787515221c3e8d542c5b92b08136c1d48d8db1727b8a38f71262e4ac8db2ec3dc604db33c5a9853d49d0a591b0fa30c5f88d9ee2d4c593720613a5392b2c221463840ca70598c27b93f55475061614608a908d8d719636c9d14e40c959856b41d44d3a463c6d95919e3245647ba8e5d45d))
(br 172
(k 9 37 0x4cc148b715e31c7b87b1864bcc095510a2d43a427d5516aa38bb2163a8d108a1922d4b98bb2160941c8d16b4d28a91ad2b60fa2245d99915e4cc4c93710b4bc7512f33c5f8db0a98ea7b8608ba0ea324c716a7a80923a8891a22a438a3288a08a428811221020ba5a8c70fa115556349b89a31a5c8548f71723042d01b43ea5e084b89ea1b6548c13022667b85108a168638cb152144698d6d68c31922b44887a8aa21c244e9306674b698d1022eca38150a5a6e6a4ad927132aa85d90a19418e0ee6d95310e2142784796a8580a6bb9b66783e97621663d470c3099aa64c8b710e31c6582dc409556054b0c31665fca989f28e21d031767a82dc5a8b32045124e12754ca58a9ab619e6590312f0ccaaaa98854cce913713332c438c914b42c5784f24e56ca38f71862ec910e925e216438bb24e608ea4e83445dcad3067345c9bd2fe56c7b8cf664b097513aa284ccf528a266b782dd3727c4dc450f60cf4dcdb14b17e1ed5b04393a73840c1d4db1ae7a8f31a63aca28911769786382f90f1372ec658831a65b4264a72ce1025a8189721ea598c92745681aca922405f2a49d2a62d4c08c91762b431a24b9213a59859916ba887a8a1322d491089174634bf42ca505fca904535cc08b96441495f2d65849b9670c09e61ae1666598d17224c264c70d733c4e8149761ae6485d89d10236c8596b2e65485d8cb1b63acad8c6a16604635030db1a651481a5e5acb9ace16f64cb99872b635cc09bf51ca5694068551a23045a85d9811032e2b39372e65fc30c35a8e12f40c42d7323c18e514819525981d49d28a6b89793728a5acb097f17224864d832da35c42daf2ae2167baa63022d4f310b2062dc638c3102324a38c0b4a634658bb01a609ea3a53d)
(br 158
(br 162
(k 6 13 0x256244548810aa5797f0cf2cc6b89d29464429ca523c4adc1153604294c09420c1244b78d31ce27c759af59c3826e4a90cf6f41498532c4ccba9693545bdc5)
(br 122
(k 8 23 0x14b2a64bd671535ccbf96b27e2a6c995332e5fcd71b631ea588d8ca2a6dd8c9b8228e478a9b0669c306858bb19636c8189f0adb5e5cd4759c59ca714b28e274c69d13926a4c78d53b260cc399735eb6846d5b15b2a6de8a9aea166638658bf52c54c9f2deb5856d1b35a5ad6909d15333e5a4a596695b0264431c5d54b2de4bc6a832d5359d7716d23659cad94b5841932d51b20652c29d612a62bc0cca38689b67b8d69261ee54cb715322c6383684c8c3174b904c9526a829cb50993dc658c91524884c94a28e2064887b2c231c648b713e1224b95317230cbb04094a196294d71820db295812da132c68871ee2440a8408818d26a8959724e829c958cb116714b69bd2a62cc188811845786a8d711b3246093f2a652c8193231c274bb0b70524f85f85b8c21c81894a1762c8451d58b)
(k 9 27 0x16917f1844896f0b6976a982a94232c244cf11b36c5f85d89d1325b875a5e5dc12b2e4604c70b30b360553181172758d70b9284b50c35bc54d770c09031b63cc5f8d70520e4528912d4551741d45fd53161324c796b28e2ee6383ab3e352b7830996026d5b16ad4ade54cc88d30b227c549ae0996a4309691ae67c819472d659ce09530b413abb96131e67ca396b16654ce0991196194168aa2eedc9851531d6584b48c72941651b0739ce66cd38cb15b35d4b31e67c6998313e5aca3ade42c759d93262b6194679831962cc5f8591a666c52a3619334eb3aa61aebb8a3b0ac0aea2ea09798d1d5755dc5483a98ee28604bb8a9274382c0961372116bb8f738a438ba8b7a8e3444c96938a5082b654d471812dc548593762ee658c097eba8b90a95b41d6a3baac58b498142c1d652b220c0b1660c699c51322745f8cb372baad6133604b69732b662cc89a963c2d63ac508a713aba85494a4ac5c96d16e132e28d12ccd502cd531a25dc18b0a704658d70722b4b38738d71ee644ad8b72d642ca92c216eea8c906513a32c858f7184758751142d61aebf9af604324c71825a4af93f1aa4bc244a99d60a99ae2d6b494b1424cc9794a304548b546cb38752c2755ad)))
(k 8 23 0x1ee324264b71265d43dc6893a0d7634a707b93a6388586b8c96348710b30c3dc6116b2944fc59c8740c52c8599616e354529e61673dc29cd715340cb18f351c2e81643dcb961452c4893a4cc608a91692965b4548a10579427b9aa2662fca514b06a9eec68c914a174cd8c31e632c3e9473d41665f98b1ea42c7b887ade308c08a55141ee598d330251c6b8c321632c5b9335552b0c306f35c648b714a9789783549d42c2e8bf19651ccf0c0aaa0b4b198b152724309850d70c24e87d0c32644d8cb16e22c5f84e92e19e57891322324751472942a48107531cf50f55842688d8ba514db)))))
(br 176
(br 137
(br 178
(k 9 26 0x1b45dc2963cb160da47899b1a2b42256703cb32aa8569aeac9852e218932c63d031035645644f9ae21633c3d897294688a112619e35cb516217e5dc639ee07f3dd5504d12621caa83c96a5b8a994f27e344b58cb1262746795f2164dc851332eecc8a99e606f33c6583196e2aa1dc4f87f1367b85d90e2042cd031261ae5a8b10cb3cc3dc598f3294731770c71ee5a8d099e2aadc85aad6214684cb0bb2dccc8d1354a90c715b27e4ec6f035ca91ee3287507a2d4429b127e664998490621e4b730a1b42a4810d124c6849eaee348818ad03cab24cc344f362c6999b25635c4dc9fb32554348a130a2ccb887e0da2043dc0d26ba665b96b322352664830d48daac82dc852a46440e4812d44cd770a99ee2d69d8b12ee4f58b17119e2c49989b2d62b4478ac9021245086b952554290bfa66296c58bf2be1bc4984fb364acb885996e6883e88b05216eb8840942362498b52942fc102d49762dc758d33326a9720cf4fca795f1064dcac88a284c59c116a3cc959551262c485957032c6535c1a459aaa1b495847aae162295592e29e89386b316284d10cf0cf1947d056a7e4dc9d90a5486793b33657cb892b2ae53c790f31dcdb034c9d196284812062143dcb918635cd68678db18e0fa7b9520fa4984e96a2c4e9)
(br 184
(k 8 27 0x508d33545d87d12e5649189302a2b4529725b41c86a8a56944884f4c78f5392694589aa176528ad2a42b29e9d5332d085487d1ee0db1ee548499720fa7a8998e22ec4093d1225285294b27e6a8550d24e831c5c8bb1ee30c9d2166e4508910d2054c490a1521aa858564a913a7b85d99e3425653315a1526099906b9522c4c48ad4fc09a294a92144503cc3e9522ec488d70aa2b46193a09468aea19ec289e8855540c42aa5aca93421525b8c11423122e47913f664d512e564564a5072214c29750bb3d45d0409662c47501ee409223a8c716e27c508ad33215a3049d07569425c5d3622e4204550f23445483c90a6141531f45d8910ba3d4a9294c9)
(k 9 29 0x1ea1146084487916e27c9e8a99990291e5a115a1a427633da13a4324baba21027a8bf182382188ea2e4d282ea9d8526242853d166664748bf0e23045c9cd08a1f444b5a19442844b720f61d4b50792945880f62c46d8ba3cc284f702227a35c391554ccb5177294295a501b44506b2ccaaa7a1ee56c7d1724ccf507baaa2e42d459b6a1146088319227c7a90216a33c6588119242cd28f31ee2683991206b3d4a98528fa324d28a13324dca58e936a5549d15a216224852a4102ab86585d9021a12a44d99e1b41bcb16245dc685372be2fca594f6a42a4b913d2965285b55f35a34cb70a92d654c0bb22c799521521fd6733a1d423cb10a92844ec54b82c48bf0f34fcf70c19524acab95356c35c818cf4cc20459cc58a11962ccad9a92a44ea462aa54d9935454c354a985516a5d456a7a4dc2a54b1c1224cc9a214a0fa6499d1822b41c87b85dd0b1ee3e95213a6b87b9d209433c9d0db35c188752949982d186304568e91942a8294a926633c5d8c915a2e4f518d2142a6e089f1d25dc568c316e305550a9034d884e8c32d43044d0999c116a3ac6d87b1822a48135a30cad8aaa165b4451ad1020c9555c1182734d88ad1ae9e82453d0bb8ea4f4608a910a27a5a9026b4528f51742e4d10d68fa1533d5671892cc2a87115a244448e90ea23cb104e8db17342ca516224c5d9031ee2e6798648b125c688ab96d3324287a986134749892aa2b43ab4a1572746787909a204c196d3321143a8651d235c488ad1122c4428daac82e8c91d22e45bcd08a522585)))
(br 122
(k 9 28 0x27e59c1d55904ecd72d624c9b88f13e4fc38967182052acb5a9e8ad1220baaa9d531a2c41b45286bcd736ccd85b9ae39c4e84594a5d8914f413e2294e27a5888515a35218e2dd5307a2447d07d0344982dc452063cc598a10fa2444988f18e2142dc3e98d0f2214408f311e31ca52d442c150bb14e2043129e8a71022289993a214cc9aa2b67b82ed3d13419626aaa5484dc3cb420710f31e42d49f68436a7a204428aa93a16a284390421aad484f5a1134248913440f22eb0a00bb0a46d8da24c488b514ad685d93a2042944089d354aa8d14f44f44d10b0e45899910a1f4a95c41ae1d4c18d52c62ec528ad1222fccf1ee23636c93952a785485f9ee22cb48711863cc6b85d0ea2aa6087901a1543e84d19e0294dc68922214569b113d17656c5999928a674c296d1ae22c4d95514e1542685d15a33c3e8851142b58d0639525283aa9e648368c302a204269551ce16d4f4739851746a858827d3d59c1c84d2de362ad9c9182b88b88d1274da8589551aaa788d933634b9)
(br 149
(k 9 41 0x758db03f96654db531620ca58c13825bc5796a51424879142c49331620622aa7a05553d2a4b51022686d04f4a9554999a528a7b8d10f76646a432a166b45d30a0ca27a2296731a2b45087d2244e8634a930a102aa8548813dca79530451b4af89d5a4216224579ad07235c509372662e81528a428e095529e7545f94b16231a5ac52d4534ab88911711ae5cc5ad0b13d4dca794b0b73067b8a5a463cc99952172688115896b4d50db27a2c4a50450a54cc2e2294454f4294daa16134c9064a766642053d16a52c9983129e0dad68ea10a1eeb49991625c49994b0b10b488a3053d1262842a8851ee5c42d2548d31223dca52964cc68a8a6a41b4688db2967043e8b31ae5c4ce83934a3040d222952134c914b27a224409a92ae54cb493a2d24f45f869162754665711d4d68a2822caf0ea57c4f557372215550aaabed49631b554c8789ea6e2fcd29ad10b1b43dd6f0a952c4f5710a9664999aa1125fcd29271760c4c6b0ad08498750da614d69d20d52a4ce98d1ee52cd285299214ab890f0a922452c850c9152508548fa1d4355ad1a133252d850a5296d48b91d253c5aab610e2dc1ceb5a663cc1761fc8d8eb6a4799533722bc599332d6052a29ee26e2a6999621523329993b2be8582962cca93dc9bb120bf0a535caf8b104539ca91860e41ae2cc5c9832e632ca910663c6389b18634c758f32dc2245a8cb1ce3ac810c124c2ddb11b916ad68d14f40c98294f4d710643c7387d1372ee998229ee3443dcf3126548abb722c4d898535a665a10c089d2a4a994b0853ac619ad16261435d3b0d353ce914b08d8859022b4b98911a92fca90831b4a28114b99832a4af8afa96152aab121c43a9b14f4d69851a2176cc90f29e3dc3c87736d65)
(br 116
(k 7 27 0x1b640c2a95b1d653c6b8e718663413d39c6d8c31823ab423dc429b93122d443c2aa99b3252c7b82933cdb1021eca988329640c40c9f07a0de488ca29c4cd5516a21c498f70328d74f4a5a3619633c7d2a423654a9e635651620d74f45d1a133236985)
(br 158
(br 180
(k 7 25 0x56d75127554b38b71b54ec5c8938d09022dc8d9522e45885518b2ce348659421c4609762b6798819ae2e8ab8d51949f81aa9daaae08ad19206497f2aa228931065489f1e62742a8ad2ce6c468a8a0a2966548f3294302aa8c116a4fcad8ea3121526ab5a0bb5146d)
(br 104
(k 6 32 0x48ab240cb513e52c4b8f21c49b981137172448690922b25483d0811e630c451927544e8ad554ad9cd3b25b4e49ad02a45caaa5a95b3b2724cd8f30d222456971594da9a52ea2b2a28a1)
(br 216
(k 6 22 0x48cac96d35a40d710c1244228aa8f22e8bb1ae69cc799731630545079724939b5155172d298d1b62fec897530231a555a10b8aca0d30c4d5122172c38f3103554658a2ada6849b9a51b6644bab7210235c89)
(br 92
(k 7 21 0x59440aca29442c9b11e2dc918931425483293a31ada88315a054128b32aab895b26e754268c30e26b46081d13e09ab288315a0b31ae548ca2ca4e8152d42a827c5d90235c9b8b724617614a679331ee48c5b9526a82056505a054478a1166368c9)
(br 90
(k 8 28 0xb89812ca2fdbd0d76e45684894a2dc244aab4236c15abf8ca5c4a91372feb68f339a1aec684098d1ae24854872274388b88ea13b0bf2e6a597f11b35c2dd530f2166738228db48c5cc0de679ae20c3d8db12631d032a44e8751e6c4820646cd71572365d8792a42289d0ea2bec68390921c4cd8f31aad68aa9820a5b365c42e8a52a5c93aa5d40f70db40ccf17e48c26caba3619e4986b9ce27c19448c6915746c2061b65994b594c690227c7b8459ce17e1664094a5d85dcd716e48c6384985d8d74dc284b336c2fcf708115a7389b93eba82dcbb10e3dcd52a460859423d0316d4cc8d8c194a1746252331a24c7b8b2aea5c4a9705a9)
(br 6
(k 7 29 0x6b8af5647b96b122379a1316354b887b9030f23048119b1ae6daca754918ca15a36cb331a342ba9cd12621ca9162284aa8b8859cd096d2e2564a92365d8a287a694248790e225c418911a15d42a4a118624c798b102a0945d00d65c4c788b12e3ac69889204378c49b630c438d49ee12465594498f30d22c4509751b42a8c9)
(k 9 42 0x89053a060de6b9a92662a632cb705d48c5088716b6941766a85da0635c5892334a6b41693a0d740d450b29766d8b297f20636c918c70f6634b8ab20a2569521240a82501023caaaac8a11aa0e4750d70d7694c185d8e71ee42c3885d9023ac8db521766a8d2a8a48c698f315a284a50aa035c859030d72b26d95222c2242a481624248ac9e630d651942e8151420af564751b42046909114a2fc128c128a6482b252ae213b1664088716e20cc18bb24636c3d851206a283587a1025ccc997b29648c8d8db206b6b42644b398110b1945658d0d727c7b84d35200fcd70f2d2ab25dc1088113b324b893a548710d22240d2ab2649522dc61aaa34a554b115a0a50c70678ca35b522dc6d829414a20d332fe26c4fb9642c5f90319e21c638d654c195730db2b48d9ae06d8ca5c45b8d76a48f0e711240cb388f12e32c588db13a2b5452a440c678923ccaaaca14a2a8594811d46f4d50d515a10355426e35d035148d88313e15540c9d00d681afe1fc07a5b9ae1ec4ed7117133c652aab282750b2aa2245ad0310e568a2a4606f35cb3883352564ab8b131a554409b63dca90859526485507920635c348b11d5890b8955684c885daca1c43a98d0aa2c46abaa10306514e32c6a8bf2a66b88f19211240cbb0c925c0b71ac6499f6a4918d20651aeb2a36548711591742a875312d680a95fc2a4d712e22c6a48918621c2b44e8f71664f8310a9124108ca5c4e48f31672e206513e42c278679b621ca935c0d72063293f10e54afe206248c31d63dc79b12b28711623122246188b12e1c46b8f3174ea8690b3324274348811d42a8da22836c0d71ad5b1422b49fa6663cec8bb96757c2b5832ae5cc9195254c57c649816e448d550d71b4a28550d71d575)))))))
(k 9 26 0x10f3cc354bf17239c6b91b1d64ec1f4b11421922a4db2961591b6b28ad9656646a89d94b30616643cb19b627c6a8225632ec2d49316554ca9036c93236b289f1aa224a99021761528d9ce21e6999e1890892d22fc450b9594cf61451487815a549762b25c8a1192ad9a22ce2c4649552c62040b2b9658c569752a4ddaa61526782eaaa28a40cd12e62d63cc811b70cb43d5b1533ad5917b6a436e43c738d32c633c569971d6ac8bf2aa204b997b1429f86b9530b73cca28eb52c0d72a4b187d1594fc2055533c52dad06d1d4af8c936c152d08b15fc6a8548ac8f23446486b97e174b94cc2945d479564a289117e2b45384d153174da95510f176554b10b12965549d8bf2b2c48852a4cc8d0b62055224588da17510e52ca51762fc589b12d229cea9b51aa2e4cc9896b42c58515913a2c4d1181054a1e27ebf8bb024b52799551822b40f2598ad345592be2840b317e32b42c49850871ae555990a59526a8b595f2e56519b14543caa8693ae174508c92d22c4db031c79ab2304698a115a2ec27487204ea9d117e5a4595ad36a1a46a8b1155332c48ea0d71120bf684a91a952c40c8731e57d6516219ea28a99a1354554b99030ea6d8ac9920c11e644965614555691150b))))))
(br 200
(br 106
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(br 149
(k 0 0 0x0)
(br 137
(k 8 27 0x27a54aca2942a4b51553044f4678bf8bf11649ca5a166dcb19710b55541b440b2a2067a8aa98230c32ceb1e6a98594568b53164794b10308f1761d45b31e3446999ed385486791e11e798c115a206b88db16e30c758549763446994f2c433c33cc98bf16e9f9571a6cc9330831ae0599ae5d8d117e548c112e19e664d31031ae388ad90e1ae33ca9a160b54cc4ccbb29e4f442cd139a6dc369711822645545d134344eb13d3d4554b12e55902fe8593e22c4bcbf95734e53cc58db1d632ca58b72ec2d4752c605f276549ae1ea608b2b320eb27d3f564c70c705495a09f3d45d99524ebf8b29222feb79c117f6642042145a98e2c4cc85718b27a0b4448b12e4698ccb3aaa87a8cf10a204688d318e59d71564316c6a661a2799ee08196b3823dd3b594939b731a6953d32a59cb18bfa9e2aace97315552c62cf5266ac8acb266a4b697530a66581)
(k 9 30 0x2245c8855542489915a304638d72e20a28816845aaaa549ad14a14ac68b88ea5cc3686386b18649c68819462c892a4cb8711623042b463891344cb0aa952408aa8f316432ab8b8255c1c1205550f50b5554a91531b42d4264c73442a5450f32dec9ab618e2d54f0cb15310e42cbf14ed68b8ae617f5c4294ad98d15b5c42b4d113e398e08a2b262a65493b31255c5c49931e1ce9789f20440cad8f71b634d6f0652e2d6854a9e0bb2a44c8791826382455513e1b4e08819e653c4905bd7f54d732cc30c8582dc5d8caae23ad7f3820f754d2f1e630cd682b57f1e636ab6152c4957039c892a45999613b2d4588a92ae64c56856a8a28a5f85f3445c456cf35cc2a4819731863ac7982ec812e630c4f8ad3445a49197734e30c798eb1b61d55553c8f01a264cb317e5d8b28a506d6b48f5fc6547a8c31a63ace989f34ad487a89f5c41545a889152264175715542ae59ae65c86089909983f1949d9696dcc797b2de0e65389dab6a281955323c28a358d6aa66a4ca9ea35e5c95502caa62e4b510b31c14e818bf16e24c6d9331ea31d732a43a84cd9f2b64ec3a90b2aa3d4368bb5c416527e0b589189654114cf95b514a90ea152aa8f335ae08063266b289b264a9382554448b91a62943a95a172619ae9e83445d28a53cab97314f3dd9913b29e6b43697128a2667bace3a559)))))
(br 172
(br 137
(br 155
(k 8 25 0x1edad16e36c5f96d13258c4f4a534a244aa86510a2d4122648b713e304448a517e2d46a4990e23a82dd3d1763cc5f87d16a59cb1955594748aa8f532e5dcb98c927a64c5fa66176554428cf059a7a5a8652c62fc5c8a51322c8b998934a6b8ad05d44093a9f8b72ca3cc5d9732ce09d42cb59332ce13a7a8d7206aa8b7a9e1551d4a9b3acc85bcc70c70d66b8ad2ce2dcc9885a960cb42d3f12e36e594aaa6613a1ae5d89eb2659d0310b2aa7a87a8853242aa99ac61ea64cf32a42aa3ac528b23d46d9c11e652c3cca920614a9e9632c442c52d6516e2ecb193317f4f4d1)
(br 99
(k 8 17 0x6d89f87f2e215cbf94f3dc3dd3b2c611653cbb16b56c6b89d8cf30d4f2b62cc448eb1a254cc58bf1ea276b79a920635d2f0b91522da52c9d93e2cc2de9d97635d0b09b0bb09b2949d16a16a3a5551710e442d8b0a60bb274aa9633d417254b1a2fc2a4ad98353c6881149d0ea269996740832d4811663042049d1722646246495562cc68a504b96a27435e5d8ca2cc2e8a5157324a901aca9594ca96d0ea5545a9ae1822a43249d13225e23ca50f50d3554b31aeb885d93b3453d)
(k 9 23 0x27a5942a8a529632ace9c118609d08a3a82d27665c5c8a52ce19e0fa649751822cc6b8bb3122b4a90aa9522b46190a065afe9e8f729659d6513d12626ca793b33a25c6d8b12d56f13319e748548658b91e627c3dc9d18611e6d85299eb787b3d43d4b9a7a649523042a4b91ae1d43d8d31221524280c4f530cd2ade2de5a8b9aca16a74b5a0b21d45c8cf0fa216172abb2a1756f3422dec189e8ca1ecf504cafe328f75bcb99a51e6684069b132ab283d4274a94f4ce88a27a2745510a3a4588da15a0572ecd72e64cc33c970bb324798f70853a56d1551521551764e8890cb2946096729e176548569d21d22a8b91651942aaca8a52da2e24790a19e104b393b29e36c698b92d4274548891ee2e4f55bc5b90217630cd29650679ea674568bf18634cd289e85d654b905f2762dc268891ea1644085d19416a3cc2a8f51ee4e8fa33a4297534418632c6b82e5a90ea679330be3ac6986582099e3cc478d11722b6748aa9751a65fcd716f2c456cf727456d4f0eb2dc3dc8b4fc5d9572e659cceb3212e2a47b98129e2066b89eaaa704df8b330e704d78b11a230c658d74f4bf1d237e2c6c499e5bc2de9eaae2de595750b305f9ee344a589b2dc938e918632c818d703333c635bf0cf5bc25d574fc2e67b96331655c618eb1e635c459af17ece84f5bf0973ac9fa5e59c2945a9ad2e26ec389571ad3d49e97f18209f33cc90b935c4589b0bb2cc40c5d8b72ae3a45a8d130c33ccb4ec19edf88b1d637e5d8c11e627a658d733a1762cc659571ae22d3b42d53)))
(br 116
(k 7 28 0x17529c811822444c8b315e2e45f8b11d62ea9995515a1945a851d5b0ad0bb97e6d8cb15565c2fcb516639c1b4d74cc51d030b6a8e5fd731550ad594b98bf112d4b32189594568b90ca2d53d056c75b32332b787b16a18951cdb2769b927296a78f70ad0b340c996a44d8ad11654c10881274a59632da43c6095517e1f432ca706a4d74f4ab8892fe1f4b695529e67aca19eba85d31a48c24cb51623dca9)
(br 122
(br 158
(k 8 24 0x5c42a62e8db0ea4dc4e8a955453dad08139c2ed892be5fc4b8db2aa1372bd532d64bd032662fc6485ed2339c4f84cd3742cabace14f54cf7045aaa5c4f31531031a242c54aaa2a6d698e1ce2a64cc732763125d8c30e725c4bcb9a0632c274db04e92e40cf310b2b6639660d6a16bf854a0667c619730b951c999230bb36c27cb31571d4352368b9324604f30e21b6e08a98b71162bc6096f2763065d92318640c304f30a932d71029cc939c5b8db20613a79852b4a4082c8b95540b46485993232c2a99518636c4f8b11e6204204b50a9274d162c1031942645d13a69468967715450a913302c8ca0b29989d065224a91860e679b5e09f2a5030652665cc619530e4aa879b2a0b2a28264655c44cc152b89a5195c11030b72ec368cf21630d6d09913a30c1885d0ea294a70991ecd7)
(k 9 27 0x42ca925e3dc2aa3dc2d2c4388d08e628e3dc6526633c2da3dc6b9332b62b4a9342a98638f7204d48250224c72a61255513434444b821625c814e548c75549d0aa9621692ecb939222c269a912e304598d71742747b8da0422e42745c8c12c5711710b23a85d8f71b63cc68b5a04fa6636c409031ee224d08bb1ae13354c6b8ad34256ca912e27e5c854875274b98b7a9e27e63aaa13ad4b320cb2242e8b905d0f22c88113aa284cc5db9216e4cc9d0ca60cb69c116215e528a70438791b64e82e49993a2765d8596a42164eb9208f1645b8db32a12436c5713a5884493329c6545c97f192b68ad06d8ca1b44c82a548588608da2e8658bb17e294189c11b62c4cf14b13631cbf8b72163cc6d8449622fc4786d8b26245c8a751c2ec164658b2a98b713225c4d8db0ee304b10896b43d8250589521c8d4b4231c42c651c9514194cc8c11b44cc5d9a129c4504fc6d8cb164609622dcd48cf28e58c5c93b29631c8189d55417e7990310b31c0fa5897621e678db35a2d26549d3441742c41b4689330be1246785d19216415392685951a916e24ca38cf1e63442e9125144d09d18e13a31c5c8db42c67902067b3242c609121765889d1d537))
(br 158
(br 104
(k 8 29 0x4784887909791e408870be5dc7994e2a65dc931362e82caca1c45944d1622a4b51322b436851cab89f3926c4c996d12e084568bb2d25c4c685508a6047996a4e85c84a08a09b85f1eeca9810ba20627e3cd3729cb49a12d4268c31960e44d86d13a408ad1922a43507b8db2d4b702215e168174b913ae29a50b901eceb00527c188b10a21b46393a34c59cf717e32a448bb0b21d6648659522b455cdb0538f27981e84f992554d2859276c089d8ad154450db3021e45c9551520d4b75143cdad)
(br 92
(k 8 26 0xe288334a24c5d8c305a124539ae175ad2da624c68c928e2b4ca87b82e8b735c14a6b97648ca905d23c2a48102a13a174248548d7594b51bd0a95942a4175952463243889d1320b4408eb1a6528c084a1ad35c6d09a133594af14505414aca8591522b46b96a0d70ba5489b28a2b4409472463ac618d3192095a559c51435ca50a516e514abb2a49c9b86b9520b22049909f6941e4c92cc152204618eb24e2ec4face1c41746b8eb17c2488b15aaa85542f99316e22c0e82928e6a4c69ad13e2d429d95081145362538b10c4328ad0a52fc4e83c8dab882d29e4dc55)
(br 68
(k 8 28 0xd493a2ec19440c352328e71226b9963dc0ca6ba1628e5d9232a426497165204648ad0a99ae05d35d0326648c698f71d632479a8a182128638ea1ae324528750478ca24c588588ea34c528f35941288e14a5144c87915e2c45f8912ee1760d72bc588ad09d31c2c50b17e22c9183299e1f85d8c75dc3986bb1a3dca90492ca3a81084a358bb18e1ec9195239c7b8cf16e6c4d485b88719e1b44992362429491162304758d31e6324568649020944c83ccc11d416e654a91623244c86d362b698d16418e4095240c5d94f15e5bc698a732c2e8cf17e35c174790b2324589650cb30448860b620eac09a92fe6344c82555420455)
(k 9 28 0x2e22948194a154410e6174329650a554c31dad0a264c6a4b524e2ecc08ad1820ca2942ca54cbf8d62a66b9672aa209522c448859955264554274798b5326b89a52765947b8d31b66b404ea5eaa8f2294bb9652a65b45958931a28ed29ad1045d8ad1623040cb2946b0115651045b9ae352ca88706b2642685101046b294810d70528991944093a598ad0411744886b96523c6544796a2e2a98d4aaa5483c95313223c5549134a27c599ad27655c274a93256f0bb099ae26b87b0a910256cb49665542a9571e61b6568aab6215a248d31822c5450a2ae2624d28649ae6b4798b12aa1543a8c10920886bd5317f034dbd2947590b2ca51d451921b61ceb8b2a14ad28cab1a28a6958b1a532ad4ace31c594bf99528a3cd5b0ea07394a305c106d8c131239c3a8cf704a716a31cb297f132324810bbae22a4c4863ad65fc17454a8a2dec5aaa05bd2f554c498b28e55cc98f324e69c58b8218e2cc859522a642cbf5cc36cb38b332a5554f0549b6266858a996a3cc595030a930469854b2a2ec16a548528bb51419439ade48826485952638818a521634c999956a43a9ae0d71244c8653522feb29890aa1d5ad16417f2a45d8c7a8e3ac698c70f2304998f33620639ae548751023dc759473623cda9594ca8b1192368aa83dc5d8591a62e83995a6a4b79812da634ca8c118e275710ca069ace3246589b2b6a28c711e6a4b698d13a2643a84934a528ca96a25eb284c8c91b4a783cc6d6b4710608d996a5b4c094717e2c86513a5a42d4758cf26639c793265145283125a92f2a642ccf95f2e627464b2a6942dca52aa594f33b235cbf8ad162264082598af2a618e51cd28c10a535d031c1092aa840cb52d69f85bc8187b30662cbb95b2162dc592d2035d0332e63cd1adeb2b525acc993f19416e6b9554cc55464c5928e5fcc1a8a54825cc114a34c5789b17e2445689d1621e44c97f1c537))))
(br 214
(k 6 17 0xa7827c590de294188799525888584485a1c469b42ba84517254daf3324eca785299e2c45c8710aa29c6993a1525cc2c9990aa2fe4b99f3820b4388ca0f64282eca92d4c49c5)
(br 170
(k 8 24 0x276624624b51675ac1872ed6b302adaca0ea3324282a4850ea5d88a0a905736d650754cc658d3072224cf0758dd844a1e36c4c8b31261769d9526a436c5f81119e264449a2b286245d96a1681d44296919e5dc9d89b172b292e8582b471382182448791362e465c5690a0b9214a929e344810855142241f4d11662bc568aa0229363cca91923cc318c120631c3b86988565c450aa33c129121526d821c897641125485219ea78ca9721d45a8710751362d4104cf29e2245cb5208f21c6d82044518e858b50f233c9986d87912f2d4c09a9594cf83ca8e5d4d127421e819631223cc698429320943a8b3266152678c116a2e8a38164f31ce34c59ceb0721249f873ade1531650b1320791dc689121a251d7f10b5a43443a99ecc94b0bf19e24c6d9520ad664b48cf152a285a8cf0aa1d49d0d32e4b1)
(k 9 27 0x5982b464adad49d917e2bc388bb0698eb15a2ed6d2c41e8911ae304588bb19e29c2c5c115a2e44d8b313a11e59c799471660baba9a217e6bada264268102e08578e22b449841122cc89910e26c4e8ea5a8e09a915a166688bb0ad3246b8b16842c4678bf35231c5d83e99235c608791224482ca689a327e1344c8752d4ba94b05c93f0d15cd6d112164738bf3322c5c104a35dc51c128e675a5062c479121e44c8db18eb68cf12259cd28b31622746d0810316cca8e54c7057f2b64ccb594b594baada16a2e8ca1b116a58cd49a1081324568395d44e809062114b3865172714368aa0c72248199d16d2ec2a8b312e2d4488db0f22e42b62a6398b3a8e714ca86591e2e4b2b322c83c93a0b119d51c590fa26c4e8db1922cc6b93f4cc09d12f66575674479c508a59c265a52662feb28d76a4a502042fd33654678a99332ce27899972306a393b0b16640facc8b22d4a515a29e328a71530cf05d9126b82099631c5c93a2762d6879a92de0bb35d895946a4c92fe19e54c61c819672d24ccce8caa38798ba14740c1ccf313a33c73962162162a393b342674d489b1665aada17332c818db1e63262dad485f2c6999651a2ba82f99519636c598b917f60cd28878f60f69d99915a29d0b2a40b72242a41c854ade4fcd2847b626243a89fb32b2ada1341ac28e0cf2b499aca54ada1c46487527469452b8a16a0b2388a91a22e4812142a407a5885913a35c648ad0189625fd992943682c4bb13a1771dc6b9d906a26d330b10d751ca702b4528c92063ac638d71031259915230489169654eca1617f2c47111545)))))))
(k 7 27 0x4ec51d3d594ca843c651922845387931c9d2261fc58aca1623888914e1f4678810aa49c608c906da8eca9031144f4408ba5d433c856145d4194bfb525b4dc85d0aa654a999d10a555370e72ca5bc568452ae4f42e92b33255432b421ee18e2b6b7953274588c121e324cab5a0db1ae24c4489e99e0599ae678f746cb190f5948995333a5b42e9951135547385996a10a538b293d40c589520abb4253c818ea32aa396f0ba114958a90ca6246d)))))
(br 147
(br 190
(k 0 0 0x0)
(br 169
(k 0 0 0x0)
(br 188
(br 128
(k 0 0 0x0)
(br 173
(k 0 0 0x0)
(br 158
(br 164
(k 7 21 0x2e617528e859651b6c59675cca394f322234658c330a254678a79735945a4f746c2e68185cd1b14e244b3aca4e88598310b685450b9a36c387595f1e614a859ce2e6998af8d727e32cc59af17217679aca6ecd687994a5a4ba93366c1963ac9986b9453cd656dc0a4c7192174c695752c66cb3885afe635770c756446c32caca8e2ec9995f1b65dcb49451732956f)
(br 194
(k 6 25 0x4bd556fcbb8c31623dce495d31a6045d8e70f720645a866a4abab259c8d96f2be19b19a748a716255c61995342514a191351c515890a1ad64bd8b155594798a1)
(br 176
(br 104
(k 8 20 0x186569332ea594a2ace1d429caf90540c29c51d0b1d65647b9055cc2fdaf0a394ea191308d9772ca3a97f326ab83c8bf9222beab96637e33c18e3a9af2ee27c5f9131ee3ad936dc42c51d0360c196618b11b62b43490b11228a5c848d672ec9f91b1ee798225d55543d4bf87a9e651c75831c6914b5145a50330e414cb1031b6aa881a262f8c71744a8ad13e2cc29c7990b1d44684ab12514648bf9ea1e6b28618c9414d78a1b0628a50d670b144c594a92841cc5d4f30a73dcb7)
(k 9 28 0x1925fd0b19e142369051ee5dc8f1e636c1c9621aeba8bbaaa192a288d94a20a46811a8d95e27cc3858b122949f8f711456aba352ca8a386909f5dc6092a30e554ab8e72e65a4684c4aee1ae5797315a12aaa8f71ceae8ae6c4c09bd31a28eba8bb8736542ae36b5a448a59ad28a29c5d82d192b5882abe14e2eaae9ad2ee14e919b12be4fc5b8bb1956046b4c131c23d6506392aac8122414739b111a47848aeaae8c72be5acdc8f50f56543d4aeb025140c85dc1d7046049508f595d51a107b95e30c828d719e57c792ca5642946098e1625d8ad0c428e1a479891254a29b93423d4ba8c33aa6245d844992594594ac9473821a418982328ae8af19e564ca865122704538a394a3dcaa8c73a420a5790326648c5fc508b728e369b13aa6046095f2d6594ac9721ae50c2bc1ac6b4cb1a41a55706f39c2bc658a213e8185ddad724554150793d41a4710cf2c45a41a855062414a111228ec09d525435a3c9650de36c508ad1624881ce658c311636c568b7162054955645fcbb15732420a594c18f56b47b8e71e651caa8b116629ce09821ea5c8e914a4e8538aa9935cc274c18cf44c15e32c8f2443d4d4992116568bb06397e13342ccb09d36c22d03326bf8196919695fd451651573d4a2ace37e116aa8e7206a180d219c956544487a90b35a22cba9592342445d04a04a9160ba3f83d654a5172c682eca511b26644c8d0a732c2bc9f0951ea818b994317632ce70cb3a4d7052c46d6b31636db70d76a4bf852abe296c0aca48cb4836d652b2a28a39921ce2e9773127344fcbf94714a0b33062966daca324a19130f548c4a84faea174d08df94a07432433302db8d4b460d7246a2973565bd14b28ab38286b29332de5fcd72d248cac9736b43d83d48d28e174eab1a328b28d72842e6a59132d24cc9187a9ee55432c9f1623ac2e84e8c725432ca50d71dc35caf2dca9))
(k 8 20 0x11b1b4549473262dd051051ce5c813a8d903414b798e13a3a83ad1b294509a503d5d4af8578ab8aa9720d72065ca0a39d6f32a2aa5fc9186892337ea18cd16e59d4536c6b9456e4cb2aaa298d40c268bbb0255c31d65065a466882f9ce0da608448aa1c44893a2ee31c4e8aeaca3a85fcc0ade595ad0a91811aea297303c93a50c5faae0a29863c95f0222fcc08cd02a6582c48b39c2468197330e6ec6d93f1ce334cf04f862638aa9121ae8592a1520e75fca39812ae694b3a8a6a428e919c12e669499ade24679891b1a28ab295f0c76b4655640cf5acbb86d4158b))))
(k 0 0 0x0))))
(br 130
(br 103
(k 7 23 0xc3820ca72bc2aa8185cac22fc2e4e70b22dcbb0bb36c3549109f15e9f8a29612b45bc9992312242ce90a1a067454716f66c39ca38e946c514858c70af584c92e4578e919263ca382bd6b32c8d8aca1615e738579b615e2c2819160e92bc91081192c08c315d2ec5656525e0b7abab4b0a6b840c4185797215e6597716244c858e717e30c2bc368911a227c6497615e74ac231c548d22861b6b09ee9e885)
(br 153
(k 4 8 0xc093a514a19572ea674b9999)
(br 163
(k 6 27 0x10314e9e89e85748992b1722fdc112a344ba9855847594f42c35d0315e2b2b08b72962fcb996b25662c50a7a46c554cb21e27a758b0a16b28f730648cb18b2a861d636c858b766c584584eb1ee588919131126a999)
(br 167
(k 5 17 0x81859afeb78c910335c89ab242cda8d528a46c50a7a21640cb12863dc5ad2b)
(br 172
(k 7 23 0x1232864ec11e659d62e64f87597244c28ab2a0617e274e097327e2bcb39131aec4a765dace57cb589d9ae4fc8995b1922caaa8aab822b6bbade155112b2ac218e36cd11431b67b8ae8bb30c09d1965495d2cc3054308135cb08b79121fc7b8bf18673817668ac22fc3695d1528581e4658a515ae095d152604514991c12c2858892553d0bb13e55c9f8d7614a5999)
(k 9 37 0x4e8bb1ee22464873a86342392ae8578a1a766b5b91860c142c4e93f3a42ee408af162188638971aa3242941120e9031d631c604811aa16234834982134304310c123561574584ad0bb3724e8304a715a27458b8ab486d90b1a92560569b632465ad240c1a48d1222c4449a16b4324449a16d4216bbb2a11b1ae30c4490b17e4fc47b5a684d48c73a5610b0a16408b497f5146d2ae5fc538b11ce2945a55b15e6d4c597334259c5b98d1aad684d3aa2844094557c2c86b8658c30de23c3f8bf1823dc58889079295ad16e27c950c30af1ee6d90b18e688192c089d5dc6898d12a1ec468d516240d230b10659671aa234588ad2066889586b5a432dc106d2cc344793521421cc4888d09f142448c7574324368b71ee39c8f0a713e2dc638d50d627439cb115ac682ce3486b5a4950791920913242b45789f192b484fa1615a228d26b8605ad1662fc508b12466a4c68a738274ac21658910b09d31c9903254513a2545a4649132163aca590373c40c79143204ab8224408911d4468ad13a254bf8bf2de0c46259530463cb788f35ec3853a7e372ea864abe3a5610b22655502945dc7596b14a468870f21c435c89192b08f72beae8449573443acb10d142c4e8592e41964e8bf1ce2c48594315a2568d95213e3726d8d70cb39c6195d16257c36d0316f22427d0b61435c2c4e71d697a7a5d43442053d5940528d490217448c8d1426253d5846087d2e4b28cd10a704cc8750c22443681ee27632caba165a4608859869e89f1d2634605ad2266656125e184c930a2544ac4f481a76634c29752aa32c7b9772ce48c0d72853d56c89889a7e312b992f091594b182d29e8c91d2b092325e594cca86448591322a591))))))
(br 128
(br 172
(k 8 23 0xaa93a16a1ee578c317632ce4863b0260cab8c958431d650b3294114652d21b416723c7916160495181122a4881aba1221e4275c13563dcae98520457c9f9af2ca0c95a5bd2be619af1762dc6496532e4ecad8cf18e35c6895e2fc2bc65b0e2767b957065b0a1fc678bf1625744a8491765546bd810b22b46495739c725490b31ae3cc859572aa174b28f72454517f15b2ce5ec31ce9196166b28bb28a14e5ad5540c3ccafa7e206555130af3dc13a81a7629231cae9952ca5fca795539c57c27573149604a29690bb5746495535d6f)
(br 196
(k 9 28 0x11b1864ac899b50af3066392311b19655432d4734e25cd299b30e55d030af2467983a8d53dc35456c65a464ac549ce2362a4d68d15cc2a45dcaa9a24e84593f0cb0d72ec668ad13e29c0ba5398e81a062bc4694b27659c568b11ce2fc678bb1964ac4e853ae64186596e17342cc902d4cf192274a91ce35c5b8d52cc3345b86593a324c38af2562d4739862062d4598a91968982a4b33dc0693544a93a594ae86a9623dc598d115a2d4668c93cd691752aa234ca86d2ba748112798a108940c5685792a13e6789713f33463865a561768987a95d2ce4ac6791327e548c91ee152594ab9663a420c6389516e3d4a38c31e62bc4e96ab483cd691763246194f196174e72465d56f0b2a3652cbb9810b999e9d94725628e29e6392f40c5ccf70d72dc5cc979e618e52ce708598eaf8204c31475cc51d811662dc739aaa48468961bc5b85d2462162ecab965654438e72a42dd670f52047b832c8d2d24e8f315a1d4aa8c304e8b12aeaa8469522546187baca689a50b1152ae83d46d1022dc2e96617e594569bd39a6b4c68952ba2dc44a9228e59461c23cd708f39c5b8409ee5496a3021eaa496918e2bc1e8b316a6a84e85d8f72a4c91493a561)
(br 202
(k 7 25 0xa3aaa19627432c5a9ce3cc5b87a9762465f9a50956448d8579030eab98c3091b525cd5d1a25556102a5231a2b09731163345081530a1d4aa99116e294c70229d213a284568b719a57c551a23cc5d895322449451812ae5ccdeac22c2528c72b62c29591b24644c48cbb1ee2c2c69752a4d68d12ba1d4749921d248c549877246a965)
(br 178
(k 9 33 0x16b0b9b0a29646c63947694d4863abe34ad08d09032ba6b4c196f2a5493621e4aa82dc5d8b311a1666795213c19e8d9621d4508a395a1765a84090e16a2ed0b1453449585b97e2362b4c322615e46cf310331e51ca593b2562fc5b9871e65bc8999a0819526944b8af302a29ce0b32863c96f25646c678cd023caf1e42d42f91b3026f45284399a5485291230d031761ce2948b18f44c1a53f16e6384091327646cf75a416a1862cc538bb1ee409490a55ac468890692c5691a21ae5b8af9870b51e65784d35a25c52853a923dc5d9b90ca22448985684225810b26a82fc6b88d8d52de57c4392230c5b92b1ee3cc20d47524aa932063a563291e32c9d9431ee548892e6528f31862c4568a130a18e5bd8f0431e65b8a1aba31e1d51b1a11165a8224c7a361e664d452aa3b84198b0eeb585ac61d8f2e650c7b95228431c7535a2c431c9588b1e63dc4394318625c5f8ad1628d9851b423c3dd4534461d13061c328f222c658a72045b8f71762c4578d1355691221644c9b96440a96854b17531661d5f081694c09b1081644d685494a2dcb597328655561)
(k 9 34 0x2d20b50ea2855d06b90b1ce6356918d31c5a5ad3b235ad4864aba548a395f302635b93d42d48d8a137a714328cd16e29464b4a2647480bb85d16a8d94a39c2063c98eb495d2a4248710d214a4882eb523340a4c90a964450899074a36c09d50daba8174c75542d459cf5276694aa8450eae085a82cd0328e5dd1b16e3cc368c30aa19433ccb0a92243aad229caeaea0a931c9daaa244348e93563dc668f51922648105491316e3dc418f31662c5690e2244c092f08a6a4649a5186754369551321d4286b09a530252c4cb5a4e81a45895e5dc8d8b71023dc9782d4a15d4528a393a2d6d687babe6a815e678bf22642c668b51e66f4ba85b85d2a42fcf75a44886ab02264950c70cb18633c5f8f7103196578578d22ec668659523266387996e1122a4c95a44c9a214a073952228a73821ce4e94719a2842a5031ae1945b850cc18b317e23c3295215450871294274c313b186354e390316e604ba85b8d24a835c5f8a7256284a5224294c91431663242cc452562dc5f8c392a20c1a4c30da2e8659a21a25744a98f3dc3dc4e8b719a324529e6b48e2bb22654530a2be4ec205a525e714a281e68db8a0ead286a8f33d47b8c1abe28ec384096ab489d94518ec081257327669d850619ad2bab09451736149d9812444ec7986aae661c5753319e31c30d0b5dc1968d96152d49)))))
(br 164
(br 196
(k 9 26 0x1aed295d1e62b2a2b4a6dccf99360c748cf94542c36c9da961b6d393f19e1667b879a360c15fd6112b6f4c6856d7f61c316bf94533e216c798d37a2cac39ce079b1640d6517f60c9793b1d251cac95761429657d2b2b223c2cd7f085abe798e931abb865cd78db27e40cd71e668c35d4f25e5dcc6865aae25e649475d40f6306958594c319660ca71ceaf895b222ec449b308f1766ec4f8a7166818f719e65c56d3b1e646cbf94f5bc3268d98d3862e4ae9a52ae40cc197f0a5abec39592deb388d8bb97552cb79032ae564a79476042ea5993f19e1aea58f511239c0c2604b38c1166b7a063cc2ca6093f2964ac2d4eb19239c7988958455cba96142c4bca797f1e62c25c8af2de565a715b30255c29ccb2ce2ccd08bf0d72dcbf92b3544ed870a70d7584749672be4bcbbb1a21659c2dd6546c196255030538d64ecc331e2dc56ceb06ba762086bace276c5861a9e52c30c6ba562ca8d8af98f1028582a45645b9022bc6b186264678b288d0ea3044131e2e4b310b12a9784a9ce28e2d4e91924e8598479e62bc7393b19e2fc1eab0a1631a6051b0b33a44acd53dd73)
(k 9 28 0x18555c619611e651cbf8d7041b0632c5fc51d83336ad8c19e63dc598a3b0e35eab94b0599eabb8bf85fd3b5dc5f8d52063cd455a42fc46c9d9ae979590c9a8a40d6936668c6a94528e61c28ab48af30ec195930a28abb8cd8bb35e618c39453ac514f32ba2ee56d4b0c1ad26146b8858d73cd2b0b325e7bb42af94f064d1b3b2604dd9a711b5fc798d52662362fcd3aae34ead8ada8e1ab5755f2b2d08c79592be2dca38659aa284e88c32ee2eeaeac2b98304ae8eb16a35c7992b10356c3dd3b26652d6130e71456c33ca5a764ad1b1612d246cd53020f35cd591a12bec2879b4ed6830c8193b266605a52e65fd6f025e2fe9da8a40ca597316a28a40cd530e336d782ecd71e607b60d3b17e8dad2244dd8a2aae10b14a3ad692361e6b99872962165dd3b15f515611a5565a11a128ac096f59cba8b98618b98c33aca10c332c6792f19a1d67b84ac858c317636ca14cc818514cb11b284f30c32de46d4f14f14f3aca59c130e2063cccb2b21e642cbfae61e67b91e11e3dcbf1a90f366c28ac9abe2be9795b30e2fc40d7f59c3ac6d98b0eb2fe63d2b17e256859670d2ac25155f0bf52c5fcba97609f29463a0623613e4fc46caf2945c8b70db3dcf30f72c2ac8cf2cc27621cb313e4cca582ecf362c2cc5db06704cd8bf18f18b17ebf8c34ace70af89da8a31cb792b14b46c59d8336c42cc18af2562ecbf09f4cc798e710b166b98958db0d542c65854a0615a2fc910b530c46cf309d1a12a4979872b236c5fa6616a3a8c291202d9223d4b533c2741d4a72bc30c1844331c306af97613a11ae29ce16e6846d8319661dca38c30a29865cc5993a14e6592b1e6b48d66baca1692745f8af19a2a42bed28c32d24acb504098531a234979ae194758b093e3423a8ad1614aca38c35ccbb8c72de5d4e9))
(br 176
(br 104
(k 9 30 0x5d8af30e3dc1e83dc5da8e6a863a5627c255ad192348478da46c3dc3cc6d9622cc538491432d44f8c712a204755a461c7b9ad2e44e9650020644685dc75244685d91756540952bc5a9d913a28448b42594310f730e48ca59696041920b529c6790b32aba8b4a3661c5f8f7684468b911b1eed686a8b916a958658c32bc489651e40b60752c4872761c4354b913e142858b58d5634ec840ca7724268508da274cab420b937a655a11144694512a2ea649ad302244b29120eb5a45a8ad11a5942d4b928a254678d099536c355031225486dcaf15b196de92b0b72cc1124ea1615e4884e99219e5c8bf0cf206554578f2166898bf8a3b0e19251d2b3ac324f315504090b244b30b31e652d2b0a959448d3b0b32fc14e6d89e142899ee16929640cb988f2aa2e46493a2fc5b94755c36c858b518e33c7b8eb2965945a57331a3ccdf8bf0a72dc89a7e1b628e6585d9663cc2bd2b2ce8db1232617306d945554aface44c29dbf2b6de94335e60c32c9127436c59ccb17231c4f95e2be9f86d96e10b342594adb7a514ab89128e9d89d8a73dd59)
(br 84
(br 178
(k 7 23 0xb556cc4ab65bc99865b526b98f0adb6e6a489a7e59c645430b355c5fdd51a9244194738f52ce50cbb08d3625ec6c58755436c5a9876040f56f4c186b8c19b644cadb02d497352c352a59737244fcab98f51c35c5cd5b2ce4cc32d4b14b604a19554ac60435d5929416ed48911bd6846e4deaaa296c08d8b1e27e528c4a8e6a86b8e71894ac57d7f5144ec32c5f91b2266d86795f2dcdc95728e6445fc81a7e39d75)
(br 202
(k 8 23 0x27e6a8a740cd797522660c57c4089756c2058f15a46c57d7f0f5574739570bfae636cd798b36e59c5fd5f2962fea2881b5228a59cae8b314239c5a95a33eaa86daaec48b798f1c75aca29814ac55c61d891a92d650d552e6bb8c48c1afe4ac6b9932e64ccaf8d491b55ca1b7215744c3550318d60c30e2284591a35412d3f256316db8d7a36c494351c5286d8479ea2ae858a52261ea23cbb1572ee42cb999e09a758f714514a4ac5d9a9286738a132461c4e818853a7e6e46bc5fb0e228770912943257317355c174c11ee2e62aac48f710339c5d95e08f61cb505f923114d78a29ce55cb9891135590204d713e2d4a515e2fc294913522dc7b9470cb36c918ad182284aa8c71d640ce9)
(k 9 32 0x284578cb2e640c228e71a935c8589528e4ac13e22c5787594e148b50af50c204b313313e2ccb98ada066b8d4881969392de8af1ea3dc450af2d64cc28edeabe958102ababe25cc99731ee4ccc38d72465aca1b7216a734913542d20ca2d2a385248c5a45d1226a85a2162aa5ccd56c42446b92b57431e114029cd0522e94718340d450d71b9554c90d51571b62dcd895d17613e5dc6d162144489ea0451ee2c4f52be274a59733623487a92ad682d41ae5d8c11961ae678ae2562ec658822e8871032bc6490b13a574342859bd10e63ce48912462d432c8185a8d2c68b33020824acbf8af27eae9aa12a2347bb1640ca12ec5895d0a4408c916e2066093b29646c2747317e23c8990b1663dc5a9ea196368c39550f6244c192b05b2d45980d296634e695d36c15b1aa1490b1ce3dca58bf22623c599ea1ae5ab5a20c1ee27d5d15d1ea4689d0ba2b4de8650b42461921ed1b13e204c39ea44c448eb19e42c7b93f0c71745692b13a206246c38f70ca6a87a9572d44503724fdbd1145fdc9234d09c136a39c4a8f51421ea574d71aa2feaaa8ac4815e40d8935c2d47b2ee21c5f85d9ce16a4ecf705db428586a93e1aa7a8b70da35a418599d62745685d9891ce3ac5985a9ae274568ca06b92b2358905a555174d50caa29720ca7481434ec658bf2163246b9b92ce40d4512a6a5bd08d6342c4b52e655c37a4a94530ec09ad5641720f74ec32d5f2ee1aea3ad214328e2e650cd502942cbbad2575750cb28ea287b05793316e32cc997b2ce274a397f2ae644a598f5152b122106acb421962cc4e8cf35a4acc69d2604a5)))
(br 116
(k 6 17 0xa1122304ae9022bc5f8b52fe5dca52065d4a3847aaa31c2cc9d1777545dcba8eaca84fc8d16ac482feca98d36a6dc608b7172b98c7312d685dd953129186d0e75643295f)
(br 178
(k 6 26 0x1e4c127e5387b30655c488db1d652ca28a11aa19461ca50aa8f656c7596a13a348ac95a296564bb1ee1ae7392b0de8f7564ab8db1626047a8da5d4ea95f)
(br 234
(k 6 21 0x1021024893f28e225a928a3545a9ea7ab2a2fc4edc925627c5c8b128a1145a8d4b5a234c1aba764af9811810322449d8d516a57caab720c44a9b1)
(br 54
(k 6 16 0x578db3247b90b1e612a60b5a36c7b88b3722445c9ea508ad05c9ea4e8811622eeba82c5952249585a4c91723dc7a9a15141e559)
(br 34
(k 8 24 0x8f15e56cb38aa92a234d684e96615c3dc8108116e7058b0b38d6554db0790f73544089d2e4194c92be2ba2743c9125658914a0811544689d14aa29b10620d71e4529ad0951aa23c3789f1021e4694198d50b11e54707917459cb90389725286a88112a958528f56b46f57f09f57d6907b8f2ac85282bc75a562ec7a95f20651d692b26f4bf89d514704574b514a514bf95f09f564c49ad0ca2e4491551553548907b8bb5744484d2aa1d44e992d085cc618e72b622c5b8bf2162347b8529922245744d31235455cb51623c84ea061027a869654049654d68f72761722aa4495e35c5998b1955158902e4af73da914a02494aca992040912125955645a5a50953d581)
(k 9 33 0x910aa9421aa0b727c8115eae8bf1623a82528a2342e86535a2b42bc2d8872542d24099527416923c304aa9aa5144f9a55742e88d15a194554951956b41d44f8c719e254f507512a128608d524406d9e615e6188d316149455a46093a3482243aaaa24806f29d551d42bcf71ce33c3dc538833d458aba274de9b90d56b5690815142040d39a2342e92332a3c81e4678f72045689d0ca2bcb9624ba9b114a0ea2942842bc7b8a50551026a8b11d631cd291b0a51727aaba19e4e8655a41123d49f15e35c0a89713a2e4c10ba0f5574090b96b4bf8bf05744e80d362382c3ad26b47b8eb1e42a87b9822c49185d02a4a8910750e09aa187074798f718f12a6a9a528a1bc6d91b5743281486a95e35c5b8650aa27cd693a2e6bb80915d20416e3ab62b49230921aa4884eb721ea204b905a43c8b72361bc6d88113e0eaba6e40f51d432ad2e080d04a0f4249bd34a244a29750122742d0578b11d620c95825092b49cd2fe1fc5f8bb1221e45c8c11746932ad086b90b04b8c129c0f4a116e2fc578409126b4684a51d435c9f0710f252c91a8a312684b48b721633c3513a32aba84cca50241827a8c314242c068ba2b4468653240293d4ab8b35a55f0a504eaaa2546093f3526246043a95709aca90232a17545145734d695f172ac81664e84ead23c9b11222b4588f705c8b1574bb89d1ee3cc6195f246196ac8911b6578b4892122ec8b4b7212a758bb30230463c5d8192de4fc6788d0ea2544e84932a31c2e4291220e4af8ad2040b10de20cbf95f35a3dc758bf13e4a823c950951e49195f3626a9d937265448b4234862029c9d86389aae8eb3065dc739b95a429c5d1e46d923067902da8a5aea604d68f512a0542d62e8d523610e254684b95744e82eb4a12ad68d6a761029186aaea3d46901e5691e6ae94a57c1d559075654b5))))))))
(k 9 28 0x18518e1b4e297534227caf35cc095735e4e8eb29e36c32cc109d6ac5f86ba261fc819910a393a9195d27e302748aa8af33c2b4648db28e15e798f70cb2766b81c46396a3456904cd736542bcd103a8f24a9a92742bac69471a25c8668d730232ad49ce09dad215e658f335c5cdaf0d736c1dc489af3ac9984ccd744c29475aceb28659bb1ce6a409a79b22af86b9231066a4649471b630c658650ea4ec639d22e656c9995f15e3dc9194f22669c6b8ad8d15ac7383d9526bc74aaab7809abfb0e19636c758d7554c18de94e2ce36ead9436bc35d471bf1b6578c193b0456e4a192e3025f86786dafe918578b32b67b859caf246798312aa9671e635c8598532d5f17f1ae1aec49c114e16729c0f6d5b1224555047a46c086bb224fca18aa95b25c20c9fad281865c5f1af2b69d82a465162bf86b8eb1961ecbf89d2164a8aa99217622d5d143334799ce2fe2fe36c7b8eb3221ae3445f9971ee2bdaf38242ca39031433cd6912259d652aea2ab230ae885ac3a8b72563ac979a13266944f8ad2fe3246d9832ee705891525bc5295f0ca30a5ab162ba294574816d4152714d292b1026a4d6b425dc6188d0da1d4648ad30a8d8d5))))))))
(br 158
(br 128
(br 153
(k 9 33 0x469452c254c489553b22542441612749bad654cbb83549916a46ca993b3d430e6a82fd4b15e6947394aa2a92292124b085797f1763345089f2e6174188f55d4529922ba919556846044f8ad8c0aba40c4aa6e63cc187a9aa55ca593b0c2d48d6b620e9524649816e4605912de4fcaf8648d11e404551422d5f2da48db915a5746048d827ce71165754531e60c91b4214ac88cd16e2842cccb2062ec5f9b916e6b4c09832ceb093716119431659ca55d42959115a46ca58a1137575a91814ec35c73aa61ae39cb51812543d5551a126e4ecae96f0529ae15e738db0ca4ec9f8f720613561073554e91811675ccab9610ba5744a94b31a2d466c858e70a52bc5f95d31ad2a925492f0d50bf152a289525e56cbf8e971438aa484e88b08d524498c795e4ec234c399139cae8a12b628ab09920d22a8d4b6a28aca92309d302748584b393a03993b19a284c9296d098127e154569b1102a2827577302ad8ad961654585910e927e9194a13a5a8af8524651a62dc5999132a115450a49522ec7b8af8549924e94a16b524b554c655730ad8b51a6b99492ea54d1b0274a2b02a492a3422de748612b61d2a9895226aa839d753557113709b9072bc4dcbf1bd5bd812ae4bca18748b55840aec38d3246a99912be0d31e657cae9ad1ee54c2c96a1746582d38a154469220b53440eab09076055505d0896042dd61254132d2889122324de8cd15a6a4c68e9286644b68810c9514af9c52e2328b88d11ee7245f9a51a625c658b11ea6b4268af1551555c41cc739030951d4ab8d36546956d06d06588d1eed28b3344f50b354c07311468adec681157137a5ccd28c912a3449727461c11481a8a668a289516aae8b098f2aa344818f54dc790b9864a6e2fc668c3a8ac09951025b4c693f1ee644b88b88f21451452048990b2b62d4b78d734a5cc791b60547a937176af8578b519a2ec489a548c205c929559)
(br 145
(br 172
(k 6 16 0x19a614818ea16a9baba3a4a18188f554c39c951531942a63c93a2863d4a51a55542d418b7a0f202d2c5031ce50db9040c793d56115d31c3d581)
(br 200
(k 5 16 0xc4aea14f2a4a51712a69f99520662462cd7a36312ae95211a489ea16425555189224195430a9284c08d5)
(br 184
(k 8 22 0xaf16644c5a85d08f0327ab025b4af93f38a614aa85dd751ea2c4469b51ce51c9fa9e32c738f72b664cc38b32f60babab1257c32c624c69eaa59432aa5486b4f5058b023aaba19639c7913b18e08d3d4549070c21ea528cf46c6047a9ee14a738e8b2a11b3d4815d4308f31ce4ecb995f2566e4549b52da1949f93a23631c11b2a46d1862044c9eaae85dd1b13ac28ba9b91e4aa9922ee2ba7a98d2be35ae49b50aa37a3287514a0c4574b53721ced88ae93f5d444c2a56d18631c6990316a4ec3aa961893d45d8af1a657cc387932ab39432aab089f8548b317e32457c5bd813dc31c611964ac3dca79ce154b9881a7e14269b121e55305d1ce24c36c8185a99a528752f658432d95040c791d411e8d95f0f25dc5f8cf1b63dc328e70c4b0881a7e066a36c087929431c595d45d45b8b5206284a907143152c408a90f2aa832d1b4ece9)
(k 9 31 0x15d0952ce162ba8a11a636c6384d3a22ec54912114aa9951372342ecd50d52555d0a95bc26cd1175274d284696608d0a11d48d895574368d52e6344da9a513a5bd7b6241b411b1d55d18e6d58934a744ca9b91a25bcc289d0bb15ed69922d46a407bb5a7a95229c3a8d312a2ba6389d0c90ca30ca996f1662a45d8f513aba85d8593542248d8a919a34c639a22d4d2b126154b14a0a92ba29c588b51222044a85495d12a2044520661ca39ea1a246836c2e8f5192548114a93dc819732a6764698556543a8c0912294685752be095654bb9ad166685b91aa0db2a4dc84ab123523c8d32069f83dc9d95b0ea2244a92b1225b4898c331634c638d56254b0689121e4ba96f1b92a4a5aaa392a1ac211b029c8f19e2fcd50b508911b01c752bc5d4818a11221684d11a5fd5d0610b2b680591d44888912aae9552ea579ea344328a593a6d4d2b1202c424aba3a88b2f61144789529654c63b121944e9a51b423668ade16a2e8aebaa6e446c5f8b72762745782d08a5b47a95d3525498514a4c8c099529e1542c98914a614e9))))
(br 151
(k 9 29 0xc58a11923a4e19a53223163c8a90d51ab27d692de11e7b82e8a48eac48598acade684508d53d4624a7aaa0c1a263556917e3cc7b8e714a5ec5a55b063a92b99912beba853c6d8b32562b64ac7915e3dc79ad25bcb3aca1762ca344c71d23dc3449d16ada85cd6f30aca840d7354c57c12457873af64ec6385db0e3dc61d650793d55913b18461ca92ea6c41a45096f2da2a4c195f29e166b28b7a561ce798c721614e08129458832952ba8bab2214ed28ba92a2eac28b8ab22b2595bd1672cac196d0d5102594d140d692ae1373465fc639852da57ca99075bc60caf857a6e8195715f3dc61d751aea4a8a2b61aa8591313a5ec539071522fc6b8a498e3dc26ce70e719e81881b162dc2cd6b0adabe316515691595bc5654914318e858b294928a798a1a066d8324f354d3f0baa9e40c36c5f8549ae4ac678b31e60373122d4c2b1e60d6d1731cc2a4678e930621cb58af18e81ad22e2bb853c6baea7a8b3881868a9eb499f19a64cbd8f32ee9b89b85d4f31b64ac418d5594e498d2b65a4d9a9231233c6493b26c819835ccb599f2ee5c56f0b49931aa40cb58adae23d4648c733eb99774fc33c5944ecb2966b48c31ee53c66836d3727e5b46796b40d4507994f2766249596f5a4818f52ea2de9b9772f64fd9b04ecc79a128a2ec61a921b69b93f3625ed653521665b5892e260c8597761c59c32454b124acb789530a1672dac494f1aa634c198731e2ec6188f524a289dacaab8354639421b68193f1865bc595571892ccd48b8aee2062cd3b16561c4c8c91ea514dcb222de40d530e96551b)
(br 149
(k 9 26 0x64ad65845a93b28659c74827cf52ca32cc498561c6a9472b6639ab0c298e0f26a9a61bd690d51865fc9d96719616ab09ce13ea98294c7054850aba6389d2ce714f513b58413e3a96a09f286ae9aa2a62c2325736543545a58932a6985a4b0b0eb2aae21610213ebf8d534c6d8c91e639d3715707387b2d4a38a50b51acc715d3545a4b08d5192578358579669b8aeace5f85fb1e1aa2d4b29730db16d0ab9aa698db0d51ee7a9492762269b8c92c2b497357454d6715720e748b9b2ab786a8218124c734c31caf62c2aec58d56d461c7aae254c9b8d293a59c2e2ae9162ae66874b2a116b08508cb44d5f08b07393e7b9532be106c99131861ce6589d0b72bc3f8639b62ae284d31691aa13e7b8cb2a6b7869a6e5d839c27cc3a6e1ee57aba57c6485a49b95f28e638731023cc6595b2ce7a8a5034ca11763dd5d0c3abe27c5d89115e1843998f14ac59432b669cd5074abab087b9472ca2d2b89815bc4eaf62921650a9685492de3066d8f761c61d672866c4e499110b2de41c79836cb314269879a86186224b086b28616650cdb0c739caf0af0d32ccbf18f2c26acc393b21639d670aea861ce7995b2ce5842ce36d432c2578a19667bad226ecaa8a18628a798a29a631c7486589f16a8386397e0e934d470e70b331cc9033b0e274bb05f9e6d786995f17e41d131570b339cf715f1426d86a93763c624638bb07f36c348509ee5843a4cb5bd4b1071532ba34cb496518b514bf0f71bcb39430f72847a8cb05cc932fd3705a97e2ca669e60b48de254a29b92ce30daf10641ccf8d30952fcd68d2ac20896fd6516b2e6595490d31b663cb999f4dc5dcc0899644af1810f3594b695b1572b6bb9732a6b78bb97b28e2ae6047a9432ca5bd7328aca8bd8548c90a92cc5758b1a61e41eaa3ace3a4a19775a5710498b32ce2ca7497e32c7a97752d1b)
(br 155
(br 172
(k 8 20 0x248b11d4cd16e264568f317e64cc28e71ae31c648a490311e2fc7389b12e2bc124c72d47a85850b0d3276818cf1ea3245b8e71032bcad81e5031a6638859e6a288382c4db0e742d83083a063cd5b2c22ba3cd6b15b2dc40cc5a2614924593051565244579131ea39cb0b2a1e6a98c18cf16e1cea99030b30ee69885a262bc794fc30e44c5150b2a6698669452a656ca78a51ae5bc4ea0639c5f8b51451a661cc70c7324de8e960437a818b72d221640c5ab2613b5ad8710316a294599e656c898c719254cbb)
(br 196
(k 9 26 0x16636c524274f52ecb9827d0b1af44cc705daea738c089d51ca983faca2a69d84094715a2d42a9b333e5247393b0b535ca9a0617e44cd999f20e4ec40cdb61c17e13aa7ad6354599672de2ee409032a636c24c50a8e1128985958112e9d9a618e13e3549d16534c748c91a55556106893b1547398733c2ea2ea354798bba1653cd30d7122818308923d5490671a4e483098e6c41aa6385a8591662c46d86a96e2fcd30d35842d4490a71a40b4cd10b09352c9d903524554bb60408e2845b86b17e254b09a6b48b09d232461ca95745246b8698b70ad244a114f3a4ad86ba065542de5cd7762ccf99514f44c5a55f1135842cce72a69f85b835466aba2cc748991ce34c838a398e1767a8d115257d032d6324276498b72ce5bcbb8c964cd19832e6578b48b116917535c1d4a105792ac2a9e2cab38b31030b753cd532a284a141c6d8932de3cc31d03103174b98ad9673445ad835d4469690334d31d56535a1032e6ba9520ea6d46ab2a1b61aa69a762d664b0201d4af5d5811aabb85786bacab086893b2ba2646a8a928e5acb98b71263248385497e0bb40caf0db14740cc73d413a3a8a93a424c408599ae2ec4b8b70d733c5f84998e1ae7a8a49e6654265772d51b)
(br 159
(k 7 19 0x5a5bb15e6d98733e69c61d0716e38aad8a4a362925ed4514b5846a4b49d2655650798a296628a35daf32a44cb0aca2d25085cd6557cc58e913a529b30f323653c538b49a629ea58e70b342c6a5c11613a4c98b49493d4c5ad635e64953)
(k 9 29 0x8dace6e452c8d8d342c4f94b28ea497314740c6885496a1d41268d9ea39c142a49aa13b2ee3251b6b4c38a495eb4881b6a28a2ce326bb9b10d35ac5d93b0892b4d288d96ab48508b130e2d4f502d2a44c8d7992ae8ae9a91675a5750f52d640c5a4af2e62e6bb8d3a76ad82a4a513b524e905d4bf96b514344d316e3cc5a8f55a44c9a91923a4b991357c52d530bba8a52cb58e92be764dcaaa2762367a8e913b294699751ce554a9869a96236524aa9751a2574bd8739263d464a8a1ea5d43aa061a640cd513b44d610292a599eb59c53765eccf9072ea6c4bf90337254cb395b2be555850236638d1176818e72a446d6f3722fc5a8b714b2cc899531e651440c5b85490346c2a4690a91142068db0e06760c3d8da13b40caf02d4a919caa95f15e1b4b30af344898f35a446c2856935e59c599131e6164af9531d2d68528cd6145fc31c548e946cbaaba09313b3a51b2ee54c79913372344a29875840b1142b4aba354249851221646896116a698818a5850a8a4ecd31875fcd3861cd35d4514819ea28a579531c5276342c389131e1b635c499035147998318338a1d4678d51a63a4598cd15a28448aea276838818cd6151b10b1ae1528d8a391b40c46ce92a6a7a920d3514a79533065dc34c548bf52c31d0330a30a5788d8bf11b60cc29132a63cc5b8d11a651581048a92838a290316a2845bafe2066a45b9852263ccaa9531aa34c689b928ad885a8d31b65143a90311e2c46a8f31426c4749132a6ae9322962ea1aa508cd0d72a4688b715f2cc2dd1311b4ec12663b0e39c2e68d95eb48c28a935a3445a4e96e434c62cc716935caa9671d239d031323caca06d952126d4a36284a985a9a6514738f32260b5604899451768195f14772595))))
(k 9 30 0x3422de7244a8f769436c578d797735c63cb32e650c30c37afe35e6999f1ee1492a4da8478b359430cd71120d7595a91aa254cf0cb2e6b7ad254c0f262c448691ee55c3899f34650c7aad2a785a949342c2835d652645a58d023d0b0d750c819735a45a8f72a42a4f51a630cc69d52a615ea48d105d55c2d55d061a063dc699a912e1a4488ea595a12deb08d29031a630ca39530b995e584bd9570e634c569031862c4328b51ee335652ba74819ea28d70eab496b1ea54cab8e930a1a4c91612a66e4a48c197f0cb30c33d432ce0ca5bd4f0af2863d87a8691aa33c2d45698329220c9715e818b296616219e594790cb19e54a0e2ca2d4e90a1a9e7b81e50321669ad2b88b881156528a5c451ca1b0e54ca91a6244668a10ea2245955d0b22d2648990755242a8d112a0a55a4a28cd1222244c9a161431e274698b314ab48891326ab020b89ea1521dc5c54f594c28689aa255690a950c5a4c90b20b75948928a192b085490b604a9899372c8854cb294f5bcb88d51ee0c2c69c936261cc0817153c4e9832fe26cb097655cf51a22546a8589a63dc6786a95e176648d78d72ce2bc41d030ba5482e96a09555c3d8d32cc74ad20951652a4b0ad241c35ccb2e2324618d30d62cc6f55305aad2c38910b22659162408f35cc32ca1accf96f19a2b4588a90cb32ec190b0c61ccb98cf1261864d833c58a9e274748a10d620cb389713681826c3d8cb35c5d89308f36c859a333e324ab96712e598659a616235c448ad1363d4b38a11b63246a88313a25c65a0e3dd4b))))))
(br 164
(br 151
(br 72
(k 8 24 0x42c818f32de36cbc9a92b64acaf13a25cd336cd198304b976799070509a625c6492b1933cd0b0af11b34c5fd5d40c2168d8d733ca9a6e0c5aca53cbb9832a62fc64a6e64cc4b5a17654c6850361cc682ec4ecd34dc478c331a56ca990b56454d9111b05999e5757f1863cc958b294e5dc5fc47ab261cc6885b120c24e8b7b162dea9ae60c94dca995b37a634ba9073ac20646c85ae60f35cc758a72b6d08d555c2ca4ac318ab9e6b99ee1a535c858c91ee564bb97520659cbc98b15d635330b299f19266c539332eeb995b20e69ca2a7e064ccf5cc7b9ab6f4539a713362c6a8eb13340cdb8bb1455bc33d87133634baae20bb1664fcd707715e678a997e1ee998579a641c2ec9b97140c574eb09d30d05)
(br 33
(k 9 29 0xb5895ae659cc595b2de68cc98b9aca5d4574f31672be13a0b546d8314e26e57ade2bcc39075bcd589726e5d48d84acb35ac42c60d1b59d4511b3cc3ccf704ba36b982e62eda146c759bd30e5d47b95f5b56916913a2ce5747b95f2ea312a29420b25745b15d3acd30c73d4a982b66bad25c54f0f331aac8316b48f5059892b5b4260cac953312ab89b8c29455a45151b08133cba9891925c4a98313345bc3ccb30b736c4d8599d631cbc90711211c5cd0b0639662f2a28d53dc112759570f542c8f1d214e0ea5d9ae1aa6986b8798d72cc8584e97617673a3660846c5d4f35a462cc118355ca996b29e564b885c54f2a655c9f11b29ec688dae641d031452d266cb8a7e1ae564a990513a9984d82fc9b11b33cd714225426c8711a13a4188912e55c26ce715e0b333c7f12b3dc838e490b09d20c5a8cd16e3dceb0a11ec4ac7b94e1d60ba21c469661ac478a713735c5f8b395b29e4dd1b1372dc5759319e42c574f72ec20c5d93e04b966578a11ae31c348f536c28a5d93720e8195208f30c599732a64cc1664d88314e2fc619330c118e57d0b35c2cc324c339c60cb99122e62dc478e92b67b8738b520e2dc7b9d61d26987b8f528a334f311b2163dd4f20614a0928186f0a71661f85d1a23045b8609362062689d0a71ee4ac5b8bf1b6548a295d16c1dd791031ee63c8f09d2be6b8a28418b24ec30cd739c34c4147714f40cab88f16e448b895f20a28a7392b324152358750d72d4692ec61)
(br 59
(k 9 31 0x1ae1ce5d8e92563ac448b9a1629c2cc5d9ee16b3365d97314e8188db1a1ea3acf317330eac89baea15e9f9711e66847396d14e0fe5f95b25635c594b7aba166828b29d60eb2e43488917ec38b706d8aa61cc30eb324bb11b3dcb981ecdb1d62247988d9ee40c9b8508c9186958b29d20ad36c7995b17e30c6a94e5788197534a4dcb28d52de3a45392b18f1eeb68eb2ee5a8578b54fd691370b30b29023a83a93f40c2a86531a5d449081ad257c7b91b256a2867986256798313345d4cd9050bb28a36c75ad23a433d3f1aa166958a293f35c2ec4f1924e87985f96719a40caf8b71b656d6929e564c48c955ca981b8eb0db30c4a8b513222429ce727e1b64e86195b54c1d4e90e75cc8385a4bb35c46c819e60b50ea29cb31d27b9821760c15947b95b2ee62c758bb06259cbc97513abf8b9b1a324b89531e69987585f9ce5cc13cd720e29c4cd0b13364c3ac1eccf1823342d4ad1923d43542b4b519439c8592b26439cbf16e25616a749ae5983acbb26e19e2ecad40ca91671d642c4ec30c66a8a274c6a0656c56d3f2562fc6b89f9e61e668cc993f3dc62d7310354c2d256cbb1d63a44a8991524ac4acb311233412e5d8cd2569b9531872fc4dc7f0a79667b86dae61ae304758971ce4e85ccd72dd1b1892b62dc758bf1d22ecb392b29e5a5570e71ae2e67b8bf2163cc5da661d62de6b8f741461)
(br 46
(k 8 21 0x1821e63dd451aa30c688bf16a2d2db87b98e2de1ee5bd2b55c1573cc6d92e3ac688a516a6dc5f8a298e4ad0b1072b69f846d7330e9984d89709e20ccf0af12b29c4acc11e654c1cd1b11b42cd710b28a54c838e70f62847589516a354608958493dc1d22bccf35c33c630d722428a4144da561ae9987b29ca9060ab28185988d95e684b35a4ac94f2b6166ab8c398611b142225690ea34455053d6946cb50bf0e746d530b329e514f714534a79859a0609764c53d032a63cd3715325640cc395b0ea2d45f8d72deaf82cca91030452cc3a8b71a230c5a8a711e14ed59575a47b9aa0d535c354b33044ecc38491e65bca9859a6e56c608b8a8aba8ac95b4ccbb)
(br 20
(k 9 28 0x55cd391e56ccf87b2ae224c29b719a8d8f52ca2ca7b9931a140c68469b0e16ac48ab8d52ba61c9b8bb2ca548b2aea29eb88abaa629eaf8b996d4fc27631eb38d0ae2b48b4b0e4fcab852abe54c1a650ad62161425d9523254514556454c6aa6614f40cc78f72e64cc0d4c91ae34c618b74142e63985f98661cae861882a065d86394e2369f875aca236698abaa62367b8b9a660cd2ec5486f2ca294998b5a063dd451841ee4483ccd096b3543a9790816943cca51772da30c9f9755cc2d5ad38a2064496f5a441d871731e69b87b856a8a3d45289d30e354184818529e630cc3a3628a46d3f5941cc81a0a09f2f2055224a119a1856910740c594972e22d2514b8ace698698cd17e3d45b8b51640ea2d56534240cab98d30a414639d21b620a4dd030eb27c2752b1ee548354a930e515330f517335c35cb50b523c3dc8d1b63a4c11372e6ac823681840d65514678b74dc3cd4f17f5cc998b9ab63425f8799855645fc8194f41459d071a12be5cc7988d9a6c683cc46cd32844e98d4ac5146355d27e276b484f89b414ba9ae1a63045f8c734235c42d2b31a4cce9125c9)
(k 8 22 0x1a62ecc987535261cb9882a66634415573362be79882a7e2666b9750b389d5c4615871ee30aba87516a69d672765cc6d8c31e656c348ae9d653c4dd032da8d89b9930a557c7b8db34e2fca78d72e656d6519e56d1b21629c4489d1926f4c39a72ee53cb2b5a1ae9f869aae1a62ec2ecb316e30c63859a5635c64a0ab4861cbb09d236b992b16e0e620cdb1d64dc2844ad5d3064fc73885a8a13ad193b0bb4cc2ec5b14e18e6796617636d032a446c5d57326e57d530c70c346c5a8d32061d4ab97527e4ccad8a715f3dc4ec514812ca56c4ed4f2ee62c62c691e628a6489db5ab48b48692a641cb711b36cc10d09ea0ea5a4b52ea18eb287aa8a1ea36c4a9e64cc69869aa61eec38a9a6e0f31a4b995727e30c69b1213a5285481ac812ec7b8f339c2fc3dcbb1ae30c69a0a28a30c408a293a31c53cbb40c61))))))
(br 155
(br 130
(k 8 26 0x29613e998e28d59bd36664d4b0c4ade3546397930a594c387515a585031925cc32d531533ac32c5fcb395933d330b3b0e1fc6389539253c6b8a5a0657cac9616a49d16b06f2663444f8c75945845509f54caf8bf4ac2ce99ac2604c497930a2dd6f2be53cac881a762fc604c72e624c679531332ce739071333acd484cceb324af17f2ca3ac5944ea6640c6ba7e12236c638659d65cc52ccf1452ec8184ecb78c90e631c9f95e4aca59ae2ee3128199f17e63cb29071b65fcd994b27e5cd8757464d4705699e2165f88f0b596d36cbb13632c638cd9ce41c33d9312b10b324eb02444e95e598c70c26b836cbb40c52ca2b061ae11e2fe5bd032ec6490b0818932ed5d4ec42cc096551d1b)
(br 178
(br 93
(k 8 23 0xd752c6686b11e79869a1657c678bf0771262846b90b36c34d9f0b331c52c9d16730a5a50317761c66d3b10351c1b6b799f17e28a5d4d098718281afe18227659903296758a586dade3ad2b0db19b5145152b1d62fcaf19f54c13a2fd671036a427cb71a92bc609792ba16b5dcb3aea0675fc34d6f16e3ac4995931e6bc1acaf19e3058b0db2842fc2bd9b19e67c4092b2fe66a6616f40c1a55fc5797559d4519a06f14723cd096b38652dbd4ec3d5690bf34c34d2b0cd33c26651c699796f47994b2d612e57834ed2afe6dc9d8cd5144cca597e16667ada60c34c8193b18e2dc508cd12651cc1b3e06b4ec79b0a08f0f634d6928a66c508d753d1b)
(k 9 30 0xd7206182bf89f1a206b09e24cd72a639c4aceb12b4cc599ae24c35c8f12b2e46886b9821fc638a78af34c34d071ce1b675ade1ae32c63b6e12b24ca990e1524f84ec9996935c838e71963aca989f256748998ba8af13e57ca79af13b514d711b21c2948d99b4fd0327440c6d8911aa2d44d8b710e54c758c725c62cf31752fc3cc3ac699222bc6092b3340d71fc4b8d309b0a4569af11e27e819071d610335ca29b633632d4f0658c135c688eb15a4893a33434cbf52c3345b95916a2bc6b891159694dc9a117f67d5d0b306706b9b64e9a140c35cd30a59a619c5b93e2963f8a292e13a7598f2be2fc5ac5f8b50d636c339e629635c1fc6b0ce36c35c9d17e95881895aba41caf1730cb52c5b90709f4ec758bf15ecf87592b0cb13634cd71b62fc34c9595e684c785f9e6305330b59d61d231c4d95935c5f8e48d736c26c758c49ae66d034fca7060caf0a2a36399ae0e69d85f9692762d4598af24ca9859c7352c4f87f18e28a6990733c34e6147997f236ae9870d3274c796d09d14ec599b25668cb995351c1e631c4e87540c62c35d690f33d51b0cfa964f88d96d13e508ae8f33ac5fc5dc7589f5d45496d2b246c60a6623618279a8a18e0bf3cd6b2b263c574db1d22a4a2a7e0ee34c7590325c29e6ba761a60eb34d5d0b940d470a94ad0b))
(br 208
(k 9 25 0xc181d2ae97eb593b2968d86a8bb3043049f12a1aa5386a90357c1665d90323657827d4b1aa25452cb52be754c290327423647836d0b40cb989d2a629cf50af0599ae5a8bb1aa59c46d872ee254324c72b251ca98f533c2ed2b2bd5320e584ea9730c2de9ab0ce46cd7859d8135e27c799ab17eb586b9821663562367aad63cd5d079b4ac78cf98f2fec184eab20cf6954b07ab02564122c086bae6d2b0e091574a597f71413ad28af30e564798c12ba5dd794cc0bb354c2aba724de8d2b021ae81895a963cc35ca392b57c3cd1b19e1812ed7f0b595f28e3a46bb8a2b49d9815a4d30678a14cc4989d12e30e36cd1976614bc9893065a48593b0cf0974ec4acc152cb38354d71ce4ec6dafe0f636c6489b35e4ecd9849a1641c658e734660c24d4b46c5ac39d7f3ac3ad590b357c57c1149d2968183544f94b30636c67aee2dcaf9032765643d989216304d3060afe62c20669ace6fc1ae699b757c5b88f3cd45)
(br 180
(k 0 0 0x0)
(br 196
(k 9 31 0x3445a85a9aa33c658db1922742d46a9ae2b43549506a89b574d71666ac4b95f1a6a790733e14e42c34cd55dc102859261aa4e9531776f42d46aa760eec286b9792ce1aa738771962d44e92a29e2fc5d2b215d2f2334750b42044a91a6084690b0d307398e34c3f8b75d495a9657c304eb05d0c129c5b92a19b53caeb0a54c16f1d452cf309d8ea6985d5d4a98eb1725d854cd7274610489662ec6995e1ae19633d931d66ccd18cf9a651cb99610d754cac8952fe4ac6ab0e1762742ecc118e7a835cb51aa274bf9472561767a95315e54851d752ce6b47a94b0bb2bc549832e66f44e9531aa3ccaf97f40c1e63242166bc578d32cc509793763a4d18ea2a4cd8698e96956b2fe06bad66e4c39af33e66d7534aae8b69d614b5758b09d14eb98c2abe1e66a9032c21e6235594fc3d4ba825c59a961ae2ccb68952c22967a92614f5d4eb0142a5ad6ba9a61b6c398b19e2bda90c9b52584e996f3662d4c1a760eb5adb72fe12634c85a8e19234c229a336663c5a9611ea66cd693a296959732b254c4eca5a06c0835c2850b2cc818d31265fc648499e64ac1a417642d9305dade818d35d46798330e585470af07f52cb786093a7a87490b1ea1ea3d8c119a1945485a08712e5fc658db192858c097633ce29471141e65bd6b3067387a840c53c6bb024ed752ec2eaa7926276b086899e5744a9071824686b8d32fe3cd3f0bb1923cc1026945d53c1695d0ca235850c09823d4714cf29661cb998315d4ec9f8a90489762da6b9831e62857510316a5cc5997f2564e85496e6aa3630615916e69ce18db4ecd72be4fc4ec564d740c234ad1d619619e9da960ba8584684ea16344738db1d640cd99bf14b4ec5b8afb06cd8758e71ea2346d8cdb7e2dc508cd302648598c127e46cf30f308d0609e65385d19ec997f306274818b73542ccc185faba1ae5394b2163cd2b0f327611ac08b916e24c5e4c119e36c5fccd34d45)
(k 6 16 0x5153b28a42c2e6859e6488e715227e7a9610b59775158113f2bca984fd5d19313f3cc57b4a514838e94cc704d48c2b4a4fcc1017545065172529e62a4bf87520ebc8dc8a2b0a3d47995332442d47))))))
(br 153
(br 130
(k 8 23 0xb7ae2a5aa62b6b7864a0e6458116f5b4e48b89aa4fc5b4ad8c3ace4fc9da3618b5c4b793e176274ad171594e28cd98118161c54d9135e166db9bd2b6a288395b5741d683b4a23609d61d7109d19e5b45fb36574316c08b89bd2bab39722e26ab521242741acb385f9762749fae230864875a0eab86581ee2a4ad13e3b85d2e254c1dcc92cc2fc2903dd9354cae9575e4694694a9b0235eb29772e20ee6995d59c2dc2cceb186354659420b71ac17669853a16275670cb62c9f8c20b791b594b31871a65945948595ab382e8f7284ae8b296719c284d50a141c910c099e4fc5bcd3152574e95fc2dc5142ecbf2ccd385293e166b98d501bc4f8d32cc83acab785d8c22ee594e916f17ead94b191316294648d518b2deb69815742bd5708d9b63acb895b19f54c27d7f0c339ca58a29810d541c8d98b18627d6f2852b)
(br 172
(k 6 20 0x5cb4a73b1a294b59772a4bc89535a31a4eb0e6f4b2993122574c08b9835d8717eb0861c69ac2b79530eb41c5d9a92aedb8d7a8a714b88f3)
(br 165
(k 8 24 0x36cc0862cdb16eb8ade60cd793a3cccb99f16141c36d7718b165644ad9972ce604d7979514584b90ad17613ae28f731a30cc199f35e304cbb2617736cbf059cad85d08a67ce2b7a2e47997720eb79796cc1d4b096d20e64837e6796f5d4cf96d2ca5847a9a535ea9871cbb99741c648bb1e65ccb3ad62e233e2d6b797712a3d46498d3024eb5a1755bccf9872f231664ccf97720e42cbc9455c4d50cb1d66945a8d71721b639c798e91ae1143a8b514a5f8609021541825f9aa20e42cd58ce2ee514509a62d664cf70a931a3446a8b517630c598e716b604698c12742b662cb0b0e3dc748b92ba30ee498131a2c2d28b88d735430eb3a0e34ccf6842e22ea858b71ee34c799a959c5f8a11ea6bcd295d1d26b45156532e1aaad98b256c78196c5ada3ac609913065acad95d2e65e4c79c51d55dd57)
(k 9 31 0x16b1ae32cb8aca0b7afe1615b5932e2b299f30627cd3864cdb95b694cd82366bb4a60cc79931ea2353f5ac64ae659c2a55318255cae8c3aea354595790eb6341525e56516b0e4b266ed6d27e67cb889759435c3d59335eb59795cc6098346c63d912b654c649573665746a98d6b41932de2365986194267c5fc6598f3364ad6b16b62d6d594d39912f2334b39573065746a98d2ea3249135206bb5a2e4316b9961694cd90715e59cb8aca54c6495d12a3d4a28d531a6a4c7a76025c578f72ce27c9598b64cc78cd59573192322a29a92ae634aeaee05fd1b64cd799b02e59317f4fd6d16d63c4895b695651cb644d395d0d2ade2bcd38c93065accb98f32256d3b2ee5e45fd752ce6344a8d52aee285c91b059d9f31ec9aca19eab98d18d059aba65d2b12e40cb38cf31e2eeb89aa04fa56c598f2f259cd398d6942ee304cfaca6f48d8cf1a6244d69932ae54c7484ad6516e5dcab9a732640c658cf2b6c59832ce5e439d711aa6a45c58d61c08d87b99e6ac618b75b42063f93a305652aec98d50d727cc89af31e60cad96b34e61cc6afe19f0cd5fcd298d31e1aeae8950f73d57328a54d3b68469c324c397718b33ccbae659c66da931a2e6c19bf1e65fcc797115b2fe69d3b15b514b79751ad2dea99d12c264581))))
(br 172
(k 0 0 0x0)
(br 159
(k 0 0 0x0)
(br 157
(k 9 26 0xb5a061b66b44d8618cdade6b86b9aa07b18623cd719234cbb0399d229e699835941a6b291216f35ce704b96553cd08c742c31c5949d41d6918362459464d4f192584d0873ad641ca984ba8e0a935c619531a6748858d71ce34cbab026244899e6bce098f2d635c53cb31a6255690d324cc09450d7574448aeb1219ed090721654cb089164408d19640ccf16e6b86b91e54c35c5d986206638c912625c23c5d8b790308f30cd709d2cc398479121ae67853ccf24cdb083206d18678db34c35ce70cf29e8585d9032a639c53d0b33eb3840ccf1ae83a9617651c698eb20608a102598a51aa30ca98b38bb28e5ac6b447985312186b285992254c528418c2b793a6b8b3a1624c30a5a4d72162d2568c91222de5ad810af224b69893225754f1473062bca9a0e31653cb79670e66ccd18971666dca98a90d732c8199f1ce41c69a9682864c933dc3ac13e30e59a8a5844597631ce199b18620c5398f09f2ba184a396535e67ca99a642c54cf7056b1e0d31aa5d80de3d4bb35d651d62756f18620acf90b0b29427b832d912d65dc858f730230d7120eb484fafe09f54c6b95b1865ace71d29582b4594cf04e9526b8498d226c3d8d511254c638378570e62bc4b8cf34c5a4eb1ce15a1a66b8cb18e858a783423796b274d715e2dc8306bb4a3d4828c130e54cc496f32435ccd98d2a62546a8cd98d1a65ac6599e31aa786bad260c5950b1ce1927586bb0a24d750c72a67ba3651c5389f10b0d53dc8d96b31e53c67867866d932d636cb088f13e30c498c71ac4a90535c33d7557573)
(br 116
(k 6 14 0x20a2c256d4b2be2bc52cb58a10ea51c5aad24e8cd0c4a96b282947f1a68284f15252c9d17e51c5dd5f1866e5570b542c3dd5d)
(br 107
(k 7 17 0x6985fa0a5997651ca98e72963cc6186994b24cb98658d327c2bdbf065ad260ca580615a59351456d1b2eca383f96b54c32436d1b30c5acb499118651c7aaba2964f8f32e6b78ae96517358433ec985d5dc27457a0a6fc34cb9b1e1a6a38e729c1a609532c9d2ba714608a98f55dc5d8bf52cb496b57c5150b)
(k 9 27 0x2de51c014aae51cb894b60431c9f4145a8c1947594e2b822d6c28abb1e1856056916f5fcaf8d50829732beab8b52e25a46a96516f1acc6834c1a45093a304eb0c93cc498db0a72fc54cf731ea5839c9f17e5fc6304d94230c698f30b2354b28b28bb3ac5bc6331a2fcaf62c6bcaf862d5319624c798d31726246a9a70de1fc5aaae37a5bca59a93166e4c89a131eab8de93e5085914a2d4e2b82142b4882ac220eb298d17ebb82bd1b3d413eb487f07f414c18c319636c3dc990f72a634ca587b93e67c6b0d30fe838498de2a65f87b9e62a62d627ca11532fc54d570c308ca58cb1e67384f8c5afe41c7983f9ce0fec78bf18217e284f711c2941530ec50b8269d8b0a563cbf827da741454cc48aa1263786a17109f285530a11871a664cb799b5ac60aca16b27d572b61bc154af165450b7ad616c5ddaf1ce61c3dd050f724c594adafe1ee34cbb2961ee5954718b57c29c34c61b163cc498698f33dc3dd5b18b39c62d7319f52c29d5f1ac30c7b9eaae85a59315f1575a4b88e738232c5a44f1761bc3dc5c9454146a94215727dd3157176d78c142c5147383545c94555c669933065c482857ade5d81558b2b65142c2af97628a829713ac29c7398e116a98309e62ca1ed1b0f30ba39c358db13e34cad8cd5cc6043d48296528a049234550bf1ed6b14554c624204492e254ce705799f2de2fd7330a11aa298f2d2714dcaae0c72bc34c9f1af46c46cbf1735bc342e098d19a2dd530bc5745b99331a2e2b49732c22d61fd1b102319ee16e1aa578c72a630c2f8cb1a615e7b85293e2d2308ab9ce1ceaf8309224e8af8db15f1a6355a128a59457d8f2e241437854cf72fd0b1970324a727cc10b73dc1fd8f06a8bb2846d9a622cc991b1a92be5bc5289516e36c9d0651922945b8db1a6354bf52cb3)))))))))
(br 176
(br 145
(br 84
(k 9 26 0x15d0c95147398d0c7a8abc89d93330e6349f8588e7174b68f72e640d590956d46a4ac96a27e0e76c456da92f259ca398d2e6b894a13f56481aa6108e716e54cc38c1296274588830c93dc5d9b90f746c898cda8e236838aca06574f503485d9eeb88da32c5393f2064cc588ac93a2e2b985d91a1e4574913d4c089515a695ad037a762fcd796728651ca595f31a63c3d4c7a7e40ca99455d4234d29553a46a81748f15b11b1121969fb162284698716e5981ed035e46f4d10bb39c2ecb539a1bd2354b047891514958ad1064a89db1a1071155d0c916ada8aface6b4244d502e8b32544894b15a6b45d91b28411a5797b16e2fc739732b228a648c12da6342354b0bb6b405aa59ee19241c5f8db574f50c73a42fd3f19640cc08b72ce39c4e8bb276d29c1113276a58c113f5742bc2d322284dc87b93b2e632caf90713a2cc8194b354635b51eaaab1216a5d433c999aa5fc3558f1595ec9d83dc6aa667a89d8eb1960ba1bce72b22e25d448a063d5450d28ba5d4648e92f23aca28899aa2854b05e5451bca38c7b522b4448c946da108d08716a24c911ce3d4634379761764187ba5656452cc908d1224ad4512b1b419d5d0bb093102304758b928a46a660ba31c890952a6234738c933c0d21a95a15e32c9d064a7e11631e39d3f0bf6fc5ba8a52c13d8706f46c1c8569551ecb6823cbb2d420c790810f22b4579ee2063dc758da1962ec8905f9ee23c9502cd4540c5c8f718e63c649731ce4e8514bb31e39c6484592a6782747bb0239cb98c94ac4512b3a41445b8738ba0f26e413ce7324af9590e7204a38a387b07b3d4d7aa628e4ccbf95d31a39c5b87b5cc39c48ae21227482dcf713a9594a2aa10606b2bcbb3ac8383050351c898f531e2967b8a188f15e7392b2e61812bc7a8791ce5cc958b35743ad3f35595)
(br 174
(k 9 34 0x1792aa448f35dcb991b1d640c2c45b8cf4ec1b4224829623496d36a694a29750913d42249508931c1ad8110503dc9f8eac4aaa6d4ba8f528444d711021ea39c7b9130c41ee3cb722a65e4684f334a6d4639716b440c5558119e514dcb2a0819372561dc6d8952bc751140f72bc5992a0693041d142204189aa0ea2488284935a60434d55102724ca89118e0da5085892a5d46a91a09256851c7a8f2528b50a520a5c4618bf27e2bcaa8f305516d1e4d50491024682a8b530415e7b8b10af3544694b17614ac08bf4ac124ad105276514d28f5055354114b51952942bc9d973206dc96d0528b5154958f31ea1c460979042c082b4a71ee2fc578b10f4604490589aa5e5a10d316a3c86218e3dc959071d63045082d1a633c6d2e415e0cf204a71ce18e18257879224248b709126cba8579422aa568ea30212809075114759451810e2116228bb0791d44894a102468958f33021e63487b9b6091415452a641c244eb10733c468451b4c9)
(k 9 24 0xf515a3cc1ea3dc9d97927e3ac730eb32c748ada662664fce713f5cc1cca995b46c4ec6389daaa15aba874922236624159662f2368aa8e714a6489d9b64141e64e9eaa58748b51625e45c8450bc9222cd4507520a568469e61d2da8758b53045bc18aaa1727a81ce568ea5557540d710a595a2844904e9923cd811120f228a224618eb2364ccb9834a76b79a51ce2d41e437a488e6ac8354791862cc5a8b115a186234738c7162aca06018996bc8eb0a73d4738b71624ac5696d16a4ed4b02dca50aab125897f35a35495912c08998239126092a0244af14231c5b95913a1149d8da64846c6085fa6641571392694a297234a2487a91b604e08892ec4ec4fc1969fab2172a2a06276ba87a9926041128197516e2843492a2667b81aaa299e5d89f8bb2ea3248f173206af8a397117151423c890c92844ecb91712ea354598bab52818739892543245c45cab23555514527e40c5a88912a355d5155192b38b8a0a2aa2e2555333023dce95bc5bc5c54520a5d4d298127e1e41e5031030c15bce912a8d81763a91e6043487b11a192678a52a619ec48b69723824ad4516d2d419e479ea1963d489a7e08d3a46484eaa6828624f557c6a8c092aa59021260cb64d0329617223ca1b1e2ec17e34912316b38b704d1240a828abc8f25084498d4ec5c8cb3923ccc696d2766b5031ee2d4248db0d25c45d9ea1451e4569056c42e44ed4537a28a6991b1452bc515c908912482b022de1ee11257a8a236a59730af32c2bd3f22613a798798f23acc90818f244c348eb18e34cc79ad176604569b12f661c65545113414310cb0b916e624248829922253f2864edb90658c340c30d811661eadf8dea765ccb3ab21ea1ea6044aaaa284b88dcb6a302a28d54ccd1)))
(br 153
(br 172
(k 9 27 0x5286b8bf226d28cb13f1023dcad895206304f537a0bb2a44a8c31d23445a8ad6b41031525ab1a5bc4a9935c42ceb8a8a2dc1fc818911862ecb799302ecd739cb50a2b2ac58e937644cb399334654c3d8d328a245a56e42d44d16e1d45b4d787b16757cc98972062e4f51a2c38c986b86bb2a34c488bb3926f4d6b522d44b8d115a51537061dbf35e2ddb711634c7b8af1a26458102fc39af260cbd98d2544fc811a23262fd8117256c515711b9644c59433cc20464d43316067952254b317eb39071d2605572760608af0c4c3b262d473832da52066b47b9bd6dc698d112eb98458c39af37a34cb7ae62ce9b873b022ce4fcc89d31cc799431a2b284a85789d18254c2bc609732a5030c3b8e5ecb79712e615e8198337a304749ce1bd2168182e9ce2a8819a20951ce3a44b89f18681b1a11a28a549712e69d83a5030540af2161884931a818bb1d41d4398649021824f8a916a15227c9517e4dc39c6485b9124dc69ade032d45122c38f72a46987512417e549723a58118707b9523448127e316bd9790f76042a4b90ad134248344ca9832f22dc798f22a49d1d22063888911ab2835e46865a7e2e4a91a23dc9d8f30ba3042a86789d1624dc898bf18636c5d96a1a21a2d78e2182324753d555)
(br 116
(k 8 25 0x1a52b43dd2b1261ce4dd812a46f4b7ae22dc2a4eb05499e9d80cb33c6d8bf16e549ae1cc2046797120e3dc5389d1d634c9106baca4189715a634ae8ae87384e8572bca90e63dc5c8971d612e698a996e10256b2a16527e39cd72be54cb8aea12b15a60c65a6e57c9d9776ccb296d4dc2bd1b1023dc4e8b29775c46981527628435c9da96296758c995736a4ddad12b1cc4b98d15ad094a0ba235550ae88a204c90b930230240d3712e2dc3986093a554b28598ba1945496a0c90408c952c5699e4e93f2fe5dc2d63056534230c958c92fe46cbbae62fc2dcd313b1ce5cca51656b4594b7abe27e3245ba6e19634c7b98d192d28c092e1825a9551d44ec6d)
(br 178
(k 9 33 0x1b914b514e493f2de064a5979276ba93f1623dc6098b059cd757c608f712e7a95317e34a5c86bb021b6e48b3ad6316c391b1b72ce9b8d48d0ab6bf8a5a561762be50ccb2364ac6796b1723ddb90569b613a27c4993b1661dc41881256304c38bf35c8d8899723dc5096e0d8afe24c5090336e9b9910d757c7a92b5142fc328f7256738bc9432b65fd7309d1b6aa8458f72364fc5c8bf0a229661d812d432c2aa7b93f30eb58b51133525dcc596d684a2834962234d52a4062604ad8bf5ac959711220da498db0ea204d104dd4532644c7b8eb196644e495b2865e46a54b2a44b87516f30e2b659cd6abe2bedc854a6e5b8af854ad65bc819735fc182b5aaa2447981265487596ebc86b902244958f3044cab93b1948587b2a47394b1d630c608d317f25ce49a91e640c2e23293a3d4aa8d496a5c8898ea18b5e5ad0c3b7255c3a9731226b4695791a62265b47b93b1d676cd390b392a58f325652b4216f35c8d8b11422d4a28d53926e42a53711a2f2aa854b061d44888da5616ec38f37042dc498b51020eaaa9a23c83586bc5d55b296598692ce2849f840aaad48f31a21e44903587390b16b32cd717e1ec60832cc88b91ac4196714e55c959130f62c4608bf2dc56ca59792766d8a5a8626e568658b720639cd51b15545095209d2062a44997325636b5a3cc688688d51d489)
(br 100
(k 8 26 0x2763722e6ae8711122eca58152945b8a109a2b4368b3829cf532cd498d1ee5d43d4350e7174a98458491671e4a515a2845b89ba7e46ca9991142529572963dcc197516e2eea284d2aa2b55d6541743d48d02a0ba1a8811864889d84edb9295710d49772a5c11820204f52aeca8a108a46da913a57cb99710ae9716a575276294c08ea15d34a1b4409750f54dda1171174a595f36a2e24ed4511a604bcb920a50b33025788db7a5e4c1a6e634c8857abe1ea7b8eb29623660836b4a0e63d4d49a529657c6098d14e2dc508ad2a4b889d6b455c1ee3a9ea6e4c09553445ac7a97f26e2dcd49bd31a1531245babe152ea9c10ea5c45c5452de4eca58c10da60465)
(k 9 29 0xea3547914a634ba95734a0a51e55f1ea1ea2957709d26e3aca297712e46c5d8ad1a12945c4ab96eca844c759451e47a8d20d514abb99111a52c61ca58aea065fc5f98d0de3621e4caae62bc40c578ba1ce0aa498c114ad9ae22ba368499a22ba1b4a295315e344b72e4296b896f4ec3d4b8945052ae6bb9220f2514bd9a514a081b2aaa9712547385551327eaf8ad16e64c8d84aa6e0f71e489a962966983d46a9551e4c11760819716e47917e6d46e4e728a2ec39d791a207a154528b9aba194609a91032d46886214a344f51130a11d639c791822e6bb82bd035145e4f53546a46d2e414ad097734a634b7a76b580de92a3dccd93f3d4b99711e45d91b654d09371a126e5cc689715dcd89136b42f219e9b869122704d689d2deb58bcaa61723684f902644aa9873b2c08b99812ae57cd69b62feae8f5126224509872be2b4369911a2234b69bd31a294a297934a5c8913822546d98135ae4835c2fcf322640c9f8eb1763056b2a64ece48d12be248554d707939c758bf1ee2bc5b9571772ba46c6955713ad08c985f9ceb88305950d75cc295372aa1265c865abe0b5b022dd95354328bb9955c41aa6557344c555572ea236604a594316e59cc393f2fe2446d977515790759131796056b12614b5e5451a52d45e5d940c2e66547b93f2aabc8c6abe14a6d85289fad65dc4991a1425cc60b5a204f50bc9b532659c6594b5c4d297535a3725b98d30236dc91714ec1b9575770ca644c197110357c2fd4b1031ee6b4ae9b935440d8b2aa182162b589344c2c4b5860832d8727e5748d8c15ad9506524c7b9ea03695d08aca9ea46c569132e24ac609b62be2ea5fda119e2fc8d95d2ceab8bc96e11332641c6d9a535a3d4d7a969d9816a4a9)))))
(br 149
(br 141
(k 8 16 0x52cd75bc688f7284458c31ce31c39cbf04707f28473ad22d22dc638b328630c514d72964dc284d30bf3dcbb0a19811665f8eb2ee2a42dd6f0bf39c930b317e65821cd31b630c194c71ae32c1eec08c339c34c608c71d4574b53a5952cd0520ac092a39cd684699556c255431d220a50cb38b3152ab8abae62e6a983254528639cab9531955cc509ad20a528b50bd95732254aca20a2ecb7ae22e60c49eebb94318639cb8858a8e54c1c4d29766445dd376bc55d6f574af)
(br 165
(k 8 24 0x2ca2dad0abe54c619ce174274c916e56ca397328a3a432453b0236c31cbf0afb2a414aa9453024dc538af9471b62dc648a93045f8ab95f35a54cb89a62beb29262ca28aab9431a635c6d9812ec2fc55d5f6bc594a38c90da7b8625452ae17eb2b1e1ae3163a4b48699ae59d471b61d66498f0d72ec604f75bc2742755f0b92d23a4d315f2ec458a39ee2be7386247f13e2a4648f715f5a56d07f63ca10508b16a4304bb1ee1ae27ccb1552fc698b984f94255c7b9722ae2de57d475a513)
(br 116
(k 6 12 0x304204730f71925c83fa6eca84f90221682aba152638ad95d5bc31c1cc549024e827422a0a2d4b298f2fe35d3b0c10b1574af84eade3687b8b521639d71)
(br 212
(k 7 25 0x61ca3854b164ec7598d28e08ac488d152ae8b9554554b535a30e2bd37054aaad285994a18755cd89936542bc508d99ce4dcad8c3a8e0d2659950d36245fa0a5942265d96935a2055f05a95220aae859ad261d6f0e70bf3dc549a1186654798d31ac5bc15eb797627c859a132a6b8829691b451cdcae207514a32cda9572aa234ca8e71e6ae8a92e2194c9)
(k 9 26 0xc794215e57c25463834b3e1fcaf839092204731671e5691660b3344b90a117616a5996721615e8384a95f32c354499ce18e50ca51af2dc57cdb0f732650d8f2a42943f95b182724c48af9434141763a9a2648378b32ce304738af89f1cc4a8791720fe0a72cc65abe54afe2aa20a102aa854caf1a656d372242045786f2fe6a9a505545d87f2fe3a98e114588813726b4828142438452162c59f35a448a51521771a4da9052fe294d51051550af142554c71524dc1d4b51621826ab3e3cad20a519f284608b50d24dc5d84091260454ad26d4b8b921a61d65793b1e615e7382bcb330459c609553121426a8ad0da7b8578eb16e14abf85985b95e234619aa14a699051e6358bd9ae5c88582ecaf15a2e4f70ca9ee758a90810ea60992ae8578cb286624b38bb2ae5b4a3ad22dd5d31e2d2c095f192344b896505295e548638a1aae2dc6aaa630239d3701ccc75a4d318f16739c699131a21b4b29725f8599952ba3245a5052ce35cc196b1891725cc4a8d51ee6d45a95706b84712a8289d0d63dc508d696a6d4368d15a53b0d5157654a91812aab297130eb78638d715e1872ce5c4408b31865d9ce5fc32d071b63cc18f2ca2ccaf1a25fcb910b27c249a62aa13b624e755c28ec4879863926294af1a61fc64ca71b61e4eb0799b32762f6a1aba5945a5813dc2a4c89691b60c19ae549711a2654b289f20a3ac35cb89722d2c58b49061a68380f4af30c7b8f3624ab8549715556f07bb42344c88bf15263c55446834d3708a2dccf8d520a3dc6090b4ec34d8f6247982bd0550c285570688eb2bcab90b1e65c8e0aca4480e72bc6d952274451860e72bd5d0db2246884e8f213a6b8f318742c604599c331e5fc5b96f3463cc3289d122204414d13dc624c132545)))))
(br 155
(br 174
(k 8 23 0x1130748af34c8db021d2758b5ae65147985c9ea0f20f47991b2ea1342ec6d28a554568c10ea648b59ce17554c5795b0c966c5fcdb17334caa9131753cd770b916242d030b313b34cc996d32a354c384797941c6ccc9aee1b61b4839422267a83c8f53cc738b79073665146a8b90f267c6997f13e8186da7e20e39c2c4f554c1d5cd040c911ae2fc63a8e63c4fca71ce5dcb589daa614e598b71921666788188936c234369d212a6995ec485d8aa9ea2258f1d4ba8e928a5e42c4a532a2066a8e707a8bf35caaaee5cc40d530bd95e2f6819871ea5e44ed8f2e652c89b3e11b2fdbf0bb32444cb98e7206284a993b42c46c1cd732a624caa8a9a8e44c6999e10363c699753cc1ce9d9b91e65e4819872e630ebb881a0e162578a599e5ac9f684166608c70db2a62cc61d1305324436c64a365d93f0c11725885799e1623c857953182685471535e41b4508a51d62bc679d215e12a9d8db2e641c5ad3f29d05)
(br 141
(k 8 33 0x9117e3244693f1421a22442bc8d3d439c818f51423f8548931e64487a9621926783293a11a2a8ad0b11472a4b50a911a224604349ae1e47a8f325436c3d4c497b684d48d72ee3a4bc8ea1d1255811aea389d2ea63cdf97f2da2b45d8b52162de7a85a97215e2c4d116766c648e70d13ccb98a3ab6152d4851d451ea66c810b52cc56d771d2ca834242d8f2763acb994b2cc498ad1a612a79865a8e3d45094a0b3192409790c93443254717282852ca91d25a4568bb173324cf8c4a7e5dcbd8d12fe34acdb5a33606593a2de5d9522bc838b135a4fcad87540c5b8a5ae6206498749a63cd65)
(k 9 27 0x6d87593b2cc5e45fcb364ccf863a165ec2a432aacb7a5ec688508d706bb6ede8bdaaac484aafe5e4b482e8d52765957540c2542a4648db2cce09823265d46fcb3ade2fcc799f216304f30c38b79934ec758f3704c197b2fe1b4254d1172698819263cc599732262c48591e39c51cf52da29c5a53b2d654c20e638d71e639c68b7a09d27c838bb1ea29c68874aea3f8a38b70b29261ae658f314744cd98549d6478e710327c28e1136f4d723c64a761b635d6b5bc4ec2ed130fe5cc5cca992e678bf04a8899a2448e7276039dc15d43a8d52265ada15a4748f51722a88389f12a1b4b48db02b8892f24f8956845c8bf34c25468a0a13e0ea5a47a844aca174a70818ca548db0da44c7985492a5ac2a5530e71963a43697e2d4c152c36c5d82ec56cdb33e3cdbd31e4e907192d68554a90db5ac818899032a6af8488659aeb28839455fc234b28da2fe32aaa96527c216528dc9ea284c907975431eca8ea2da5946cd7f1d6324bb8649693d5ad18912a828c98a9a065bc6d840d6f56ca28829a51ea54d6b2aaac81e4608892542285caca324f30564a740c31c7aa965dcbf9531c144c41cd30748a91aa5fca72445c8ad1d614e3d4c917f2265650b0f52aa678ca9657542b442cb33cc810af16633cb68a73262f2aa8a29925a43cc5dca11d631c678a715e324aa9036242bd0515b15eac9a20653cc6d8c719e2bc274eb0cb12a698aa8f33443aca72dd3f)))
(k 8 30 0x5a8a3a0a31a172254b49ae39c648d0a8e2d24995e0b12bd732ca0e71ae5bcaf3222f9710d75fc8594b09d30c30cbb3666b8858de2b4528b70b625c3184e9365cc35d5315e1cc324828bb0cb1a4749b61222b4b315322431cbf9af2de3446d86b93a2b43d8b51862bc4ba06196498659d62065886b9ce2d239c63cc950c8f1692de39d9f0c715e15e4e9ad2e28384d9ee0a511a41cb78c752c3789710339cda87535a14b35cb5189644a98d32ea0a5325731753a42966b9072feb286857328a254c098d50c5bca39772fe50c51d655c4cf)))))
(br 106
(k 0 0 0x0)
(br 172
(br 153
(br 155
(k 7 18 0x668f55546a4adade1cea29772da27e79b825aaee2bc568cf1d66fca9b260953cdad1953241d63cd6f1971a964d770f334d5d2e61e60b99aed894537268475b261ae324aa9a12ba67cad96f37e2ba738de8eb595a96dc554a98a51ce414648c98e735cd696510b40cb9af20d495535d6b1d639c33d531e65dcdf8c9a7e5cccfb4e1e66bcb99bf31e5bd8101d555694b69732062cebc9a20e72deaa8eb1a62dcb299320660507)
(k 9 26 0x16a0b6b266b95b15b63cbcabe192829bf16e1ce9d8afa5e59435cf3065ad69189197159c1d45ad031263d4828b712a32cb29a531a2ce689c1554ab8aaae630ec08aa8e72ca0d6648bc86a1526b9570a540c324e90da8382fc6794311630caf8d304e88d2a4c895f02a568c90cf2ba52981634b984f8bf27e574b78973022ec62cb50bb29440c8b1a6126648b70b52ce3ac5b8bf1a656c8395e4ed7118b15e3acd392320650cb99a21a27a8c59e616f2865c4e718b5ccd717359450cb989f27e6fcb88f516a2866882faf625e59d6f2ca2065cdbd16f1ee3a4bd8d3694c0aaa5c8bb8e718f10350c1c4818af37e3acbd97757cc592f10b19a32c6b8c3ace73861db919a64cae89120683ae21b728631ec98d11a6c3891206bc8dba766bc5ada517160441c81b2a304c19a72f61cc64b2a1825d8c30d740ce759c499432f219f1032756b286458b58549ce6586944c8ad2f6228922dc668609c10b918236ca91963345b9022ce4bd3b14360468aaa25e25e5e5553d45ecb58b59075c5231c1594326b89c72862dcb79c13025e4c595b0e719a30d5515f4bc554d11ea594f35142d61d265a0a2dc2bc8293f0fe918659366bc2ce738cb2fc48c324645714146990341c246b892a2e25a83a56b35c414c9883a46a286bd873d45ad651af4bc41c5ac979ce6ac4d874ae234c2ca97a761ae4bd030a91827a8c389109d1d2b59961ea5f8698e93064ecb90669bf32269d6516e6e4cb93f19f634b797b2e25e4c19a230ec0aaa08295a549a137a2d47a8d135a604c88910cb2ed571673cd53))
(br 145
(k 9 21 0x30c23cb52265ac839771ce0b53068186d3d4162818e72d62045d97f2942bcb98e60a723ceb5bc3045c9ee50c20a758898eb15e604a39733dc838a3a06a985c8b33166049d8cb34c40c75851ceb64c5985bafe5ac5c9070c939c1d4f30a71e6698538f52045f87399e9b854d471862ec7396b2862065a8739032ccc70a70c151c950f31791e6269852aa1e61d64dcaf33e71d772f62ee6989bb722766189d9ee3025f87ba86276df8638d32fe8387b90754c604574f72f223c599b939e67c839bf18e4dcb7863996276758459e6738d58cd1221165d93b1372cc33d5b15516b41caf0d3186b88a98c315d2c58b0af3cd0309da062aa5d8bf1ce3cca18f71472a630cc0b9a2766095d3d5450751ea28e8187a993324a196b0cb0b13d4f309d2b422c22c539923347989d1d21d6aa857a86312df8ae9ea40ce718932651c15e4e8af94e29466996b891ea297b1361d4759a515a554b58b526e1ccb10cf24c798bf22650c9106d9ea3343ccbf3dd3f)
(br 155
(k 9 26 0xb306b98e27c5786b97f326b78734ec838e70d32be4bc648e71ea1cd0b040ade79851cd318e56cc99a22ce57cbb8d167c29c39cf30f334cc98aaa8e42ceb0c99ae5e4b387353b5fc5fd550d32fe0425492f6fc2ce5fd932ca4bc4a9e62aa41c51caf33428e5955b2cee0a062fe44c838e71d6152c995314e0d740c6391351c64c838f51b65cc6b875a16648f31031033ac838b709151c5f8db1536bc23d3b0a71652b4e707532451caf1050b9a062f2858ea2e4a28953021fcd70b90d740ce914727654c899ea2760fe858eb31cc116f16654c738f30b29661229d8a522654c4b89b1965b4668b698e14ea38a395e41d031e40e65799e17340d852ce69440881a8e528b71936a427d6b2de16216252a263ac2ec659e628e2a84f9032542ca408ee05f8eab292614a29d950770e25a8b39720eb42d4519e2d65782166bb265ac5d84f90b4bc67a7669aba0cb42c13e206c586595a36c6799abf8a99d615a898af0624cd36e6c56556c32cbcad62aa738594bb8d3625bf0cd3247a86590309f39cb2844d7f1ce40cd298560c41d551832d669b5220610530abfa162b45b96b35e57c5795b20ec986d8a295d0cb56ca9aca13e81865b2619a738d79ea798819553a40a962460d65172818b7079b2689879ad61e67387990354cae8cf35d3f)
(k 8 22 0xc695f03baae20e818334f35cd6f10306daba2bab793b5cda709d1024a8af8af98ec28799ad031cbb614548c28c72d43115d1d4a18d71a25fcb882b5572541744d5a42bc35c3cd731ee3456f3161764eaca2e240cc28f334a274de875b1a35d532aa31e594335431a65ac818f3081ade8986990354c31d0b2ae9f809ab89070f75553b2a63ac858f32be1852ecd2ace67d55322624b797b2f214ec5827cd35fc27d0727e16655491085a8679a062fc18e1a6b7a763ccaf9ae0cf40c164334452ec29cc91e654c5282ed8733e5bcd28ca186838589d62fc6b9ce2164ec27d031ae3cc7b8619ce574f51430e75fc688f32063d4b3aca55d45))))
(k 9 28 0xa789d15e13c85a9e31c3186b30623c449ae1a632d4708a29642c309860d759cb298b2e63dc598ad20c2a4a3aae1861d4c90d710b302a3a862e23984e8ab8aba0a2945a9521725895b0b72ee41cc9ae20fed6841434cc1aca14aa187b1421d4a58c30c10ba2a4b16045a85bd575dd1b03a93a414738c919a32c1966393e30c594b92041826b56f4ec85a5611e1ad27455c578c91962fd811120af35c5b8c719256c4fa7630c1964e9ce11e8584d12e828cf1ee2e46d0958d717e30c4ca363ac3085291a1ae698c136a17e3046b8a72de5a84693e334276594a511e27c608cd0b433c4146693b4ac569520b3236b298e2763682a4cf19a6d4638a72055d03786318620cd718e2c47bb4e15e67c5f96b34a334684a916f52cae90b55414a588db18e2250327e18b4ac619732b6165342334549832b69597334e324bf9052e29d8aba9e19285834d4f0b50af4ed5d2ae4ac2b4b10b314a7ba36236738b7a0657ca18b787b90b2a44ed5d2866d4b88d30eaaa8b9875a369f88288db722e46844519a2746382e96a1d56d4bc694bf975102069a161725aaba3ac2fea3822a368185495a19451da3306b286390323651d4b15b2962caae93b35a2d52b05b9ae3ad3f027e329524ac508d3594ae82eb5a234e2b123242b555005ac488a2045a89712628459aaa0c43c8c12364fc554d713a6f42e97535a2a8312b790312e33467aca3049f8ea1b537))))))
(br 131
(k 8 24 0x34d0b196a4937042d4934d6f14229ca18db18625ebc95b05252b42c698c30c34bc4198e25e9d94710b55c51d5915e1864aceb12f4fc3ac2bd550cb2749f9b70a39962e44896b4dcad84fac633c595431675c433c33d67286274359ce2ee42c32c9d09d1860d4cf0913342dc6795e09d2b4b19432ba334a5891163594e497134c32c698af4ac32c5b8c325e1fca11af1262a44185fcad29cb29710cb184175630a113a95854a1675a92998bc8d119630c6796204ea6654c5c4cf14223d492766bcaf94f2b64fc126a4afe2c4b48d728e16b4cd2b46c28e9993b3125c4a189d9224ad23)
(br 155
(br 164
(k 8 33 0x9d026d1b296a18879762dc3b88f3066bc5396716628673852cad0432a4cb5944f8b919255426c5982697e1925fccb0cb1849f8bf8ad1361fcae99b27e24cb2a0606b32c508b912658cdf99b376354958bf2240ee5d9671362cd1b16e15e21e5fc9585793630eb1aca6042cad0af23342cccd93a60c09d234af34e26c658ae94e5fc344cf5dc594a1a7e16721ebb93f564db0cd19215e658549aa39c9f9d6998b285c8612ecd70470d6284c09892766ccb695d11e584b28baa865e50f2be60ccb29630657c49a3653c0d659c770c253d0310f17657ca188f14333cdb1aa1332a4bf1432e433c64a7e09d40c5f98e13a594594ad17e1349f94f2cc31d2b19b19e57c3f90311e53c5f97907f46c4993f39c4cc599d601846491e5d89129628432ca72742eceb1ce35427cb304693a6393f17233c958bf2f2aa8248cf90f2ea694b79811265756129e5543092b35d0b)
(k 9 25 0x36d0b5e4b29631925fc5c8b19d640c738c727e0b2912568812c6cc84d05793b206448cb2f239c638b31ae5fc46891274388a38a389d2a44084d246e085ac89574a393313ece96b37e64cc492328620614e13a5d93b2ee8793f42c43cc710358c598b907b3ac6fd7f13339d97050d9743cbf8410e27045c90b24651c6b99e2861129984f9ce2cc678cc8a92ba858c72464fcbf06db1232e17232ca942c578cb89f18e4fcbc8af5dc4cc8592a0cb2243919e1527384ec8926651c4f8cf2f235c5e4e70e2568738b219927660481134224bf55450c9f999302134df8c724624c5557717927c648b32c6196bf89128e4ecd10d51030895e4345651992042ee40ab25d85695527440c790c4976274c902ed651b6ad8af1d62743c9260cb40cb11ce30627c638b3102554a394b0b1704b18879a248c7399e2b648c9d9031d629c6098925411266c958b11b43c8a71827045995d15d234324cf0ad192408af97285ac2192091324d118e5e46558117f30456c858912de4ece490233a4a84a881704738316d4112ad88799e39c858369d6254598c70d12c56d))
(k 9 25 0x46c4e8bf2ee6ecc182dd63124ab97f0d70c66d86b98631c0c2d0b0217e6585785ba1e1fc509af19627c5c8468990fe334409ce16e13e879123160bb1a6b294b1664893a13aaa8274db1651b6cc8469a25549309d54c5f4739a1192b882e5651961125f8b72a45fcb7b0235e68439ccb13a26cb78b711230a6610d9326643cbe84913e0ee5686b97650c31ca105f9a64884986b8492ec1266997e286b18910ce4495719230c34cdb1c919230c538db18e3098102ec493026b8c319236c2841498e0bb35c6da862de34c459664e85f8c72a40c21a66b93a31c598a11521bc2742eca71524495b29e2fccb42c0ee10c458af2a46bd99236604309550b7aee39ca996556ca79d60b92c65d8bf122334258d0a1663c1229992608b124e085790f2fe2fcb184984a0e54321663d650a717e3085c84999a7585d9430c229cdb10b324638c596e0db1dc36caf0ad21c858a71ce354648b918e2dca10cd1b631c5f8451a22e44c8af16e5a4b30c5a66c083b88b18e34c1025d95a31e5785d9661922ccb91552866a8b727418e5c88d1aa3341ac75932254508a189a54c598ba7b824c892ca5c45394f13e2bca18790b494e698691860b90a127444a8e7585d99214956cb18c90ce46c6987915e66c619b60bb43cbd96312a17624c3b89b2f658c9d1062cc3f82d2a497653c5acbf12a362429a6196618b7b020cb43c35c659a658c418e61a6ab8398bb36c2fc2ec608b296734cc0a1e53cbd8b31b6538c39632ae292698b49962fcc70b49763055d17117e58a1617e27ca78a712a2921cd0f2ba46c254b11863ac5794b39c1dc51c8927639c274b908359469834d8b306a48aa9650d42e4b2a8613e154858c92cc5bc59cb7844a92c184a9ce694c095b28e52d693dd61))))))))⟩

theorem closed0 : ClosedState 0 238 (0x10880040014000000000000000000000000000, 0x450151b1028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x80040014000000000000000000000000000, 0x110158150b1028000000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, true), (150, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, false), (160, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2.result
