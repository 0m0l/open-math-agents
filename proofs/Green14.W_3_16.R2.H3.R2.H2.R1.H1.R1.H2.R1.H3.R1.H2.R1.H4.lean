import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 9 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4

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
    ClosedState 0 238 (0x3048014100000000000000000000000000, 0x40b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x1448014100000000000000000000000000, 0x60b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x81048014100000000000000000000000000, 0x64b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x1040014100000000000000000000000000, 0x40b9028000000000000000000000000000) ∧
    ClosedState 0 238 (0x1001040014000000000000000000000000000, 0x40b1028100000000000000000000000000) ∧
    ClosedState 0 238 (0x10044014000000000000000000000000000, 0x8000250b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x11000840014000000000000000000000000000, 0x150b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x801000040014000000000000000000000000000, 0x102150b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x2000001000040014000000000000000000000000000, 0x8102150b1028400000000000000000000000000) :=
  ⟨(br 146
(k 8 27 0x399d614f61c9d857126c395f0ca9b8b3a5a0ea195651611cc5752f242524ce9712ec142b09121e43ac7f057166166329a61464584f8b31376cca197133a2862b4a799d126b787f08756c2cccf1655f453c8909b97628c8d1162764bc9189329c8f13714f25e48c9b9871655c4bb2a41025d9b61234b45bc9b93e24cbf15b1671674ecbe8624a88eaaa88725a9b97131a24eb296a09f1365ac7710236c9d9a131a184b28890ca29c5a8bf1525c4cd087166152498732a22ec3a8538469522cc3c88b0a621c3f83d2841dccf0f607f2843c8a327c1dc710170ea1c44386b1d61ec258650721e4b787f0e626c5186d11a1342ecb3204194610a91761148903393d11a508a1ae21ec3b93b0e20feb390f3342845389f25a5244789319d28c368bf16cc7)
(k 9 31 0xd61475952b2962b42a975112276a897d0ab9474b4d513b11350d5d0a895325a4eca3a4252d731131b52aeb2ac20cf11321ca3a5a57453ab61aa28e19e6a9750c8a56325651129695159c16615a9693a1d4a89655642d4584d514e32427d851122cc5690216a32a6aa6e0c72248f2f243d3727cc19332426743f86f2e652c9b10624e2ecdb0be0d54aca70a3a1e5f4a891e3ac2d4d310f1763b8415372cc678c2877126544be933166bc84bc8f2e25743498d2ea5e4358933023ac4a95a0faad82ca5aa5635428695912256998b2aa21aa9092711e564bc97e59d4912303498e32421cbb0b534c1acad0a49232665450f29c4b52112326e33456a7e958a497510636cbf95f19a3ad5b19e25a478a88a8aca5f8b312d2924dc4dc9b0e63ac539632a626eab88712b17e58c668de17e3f94b12b2ca9f8c7a7625a919732be23c931871872fc9f9232ea57c998c592a4ec62ca4ae22b42ec8309529c59890a0a2e2348eb09d36c8b88f2b656543054cbb18e6e4308c917e24c698b34b4775542d452424c8283384a18e4e8c5aba1d464aca22431d5126e2b52b1d66d42cd1309b96a698b4b2a16ac286392a16f5946348792733aa49b511210a82961286254bc95131248d5512d23ca10b28b29422b44e89530a5d482971242a49672f249c479592a2324679552861aa89a9e05a8a19762cd130b51ac1e85a8fe61cada5a254a796328e5b4bc9552924bd4d0751271762babfa6e4cc4a9852422aa4b41d59530a25a484b51022a44a93754c53cad96124eb28598db2b653c679572c650ca48bf1264cca98d34143342ec6992d2cc2b4c913a2544dcb517e9585485f92a2d41fca1176256c38c7a760e62ed5f0bf2fe9b81e44096a9689b97f17e1dcba95f334c703198e34cb1850a861ac4188f0ee49c31d3b4bd3d)),
(k 9 35 0x2b62922dc35a7662cbd95f13e50c43ac628c4189b28e574146a89430c49814dc8fa76694439492ca9284f88716e51cae89b14e56ca1a9613e878ae9234bc2ce5fca5a4621c5b90f27a534a389f2ca50ca4ac22926a9760af4dca69660bca8a51cb09762dc5498129a55d710b34fc1492c663c4392f1665d8c926e2a49e83d95a28a48cb587f15221c8b08f2464993f19a60caba3ea982ce4f887166354a997647d27029c918890ae5d4b29494ec524c595f58cb088324e26c599768b848c11a654b597f2ce2cc43973245512a624ca399d2f25a45689d9525b44dd5d137524638ae8d25d864953534a79554842dc28d2307a49c3092119a12323e54cb32a44288913e2b46a89111716931c56c87aa610a2845708f9615256316708d244569690a315421489192a28a28892ca2d26398d194142a2aba0a1514af1534dc6852313749c51cb293b0a126e978a92869289b95518e908a298b27643c3e83ea3e554da8af31a5a4d52ed2b0570a188b9261925792223cbb18e25c45ccd1172a415e919462dcbf15317667856537246284a589719a116a9a6628a2a62cd1f28e55c1ec4186f28e2145389b2b655c9593b1265684ba66256878a897e48c17ea291228c204b70733344ac598851121ec3b8cd2a25342b50f58408f922184538450d215c4390263c4289b29a5d8b70ba24cbe9231123342768f91a2fc4196128e47895a422464ec5b97d494639a618e2aa2fc3d92311f2dc4d83094669869a6654c24d3712225c548ad15e49c5092a09f15e2dc4a8a9192958a2a662564d877057a5654c5189f1525995129a49c2ed2524223cdb),
(br 137
(k 7 23 0xbb54c9593308127a4ec2c9432048f97626c3f84f84f4bb0fe4ad2d31c31d892d42cc570a90b31264e8ca27a2dc598e606f2ec850b393a27aa99732f262c4d87518e48ca399e2ca31c3487b30a23431cb510a1ccd312d037a5a5c4b99472662dd650aa9c848cc725429e33d2d2ae1fcb588716e2544d9aa1aa27463afa0c71669e8a92fa6141d4b50ee19e4e88525a355210b512d354bf)
(br 128
(k 8 22 0x598958852d44a96d19e6d4ba82b5431a62ec498912b44496517e2552b08536c4ecc95141532c65d8b54bc9e8b323c5142445a8b315eb2ac21661a66685710a16a328c91b62a4578bf4cc11e1266d91f2a627caba8a29c5489512b2cc3a8b52664e86749995732a594479892de50d1f17e36c9eaaa0b31765a9452ea51cac95512a6385252b2be5d4b696915e0975256517d584a99aa17e9f92312328633c639531365cca78bf09d8852ec49a560f43f895aca091514d3155334214a90b34bc9982757d3122dc5498511e6d8954e416e50d6527a654c297519e48d27)
(br 143
(k 8 22 0x5acb497d0a289d50cbea7628a598565434f450cbeb261669689d9750822bc498b325a21c3baa6043a8a5797948caf8b18aaa4615aa192f1669c9760b62ec9d8472b24bc1ac9327e306969530a11763545aa462769e895ae657c4a98e0bb284448a28e62a4b98930bb23c48cc717e25c4a96e1aa4f5210b74cc1d4225450752144683f99a10a1d45155525a1148109f28a2b4650b315c2dc9507b15528a9598e2fa5f8668bb31e2545b8bf2461bc9088514e24cb534c932254516a5acc1815cb79661b49d0ba1bc2ecc92be1665acaf0a296660c43032a8a298b7ae609f2cca714914b515330711452b4378951522142e87b12629c478e611e4b5230c91632ed8b090976246a29aa30e1029186318917c29d9f0aa12629d7305b11e5998e13e2d4244b334ceb)
(k 9 28 0x13a16b2fe4e88d1a62dc5f55328e6456517e1765f4b39aa1a65f4598a10ea5b4c73023543a98e54c4e8b3372174b09ad2861545696d38ab482856d624675b508d05db0e324918ad274ce8c389115aa489c90a28655c8107a0fe3986914756c5f8b2939286624759aa6e5550638ea4a8a98b296f2fa634c5849966a48a9ace17f525610b09aadaae20811692fe284c493a1424697618eda8390492b4698469222fc648b70452cc4aa8a10a2ece48b33222dc5f831926255951731470915149397f0aa5d8cd1a63245b8bf0a131c2dd8d36a13aca85d9272d26a89568451c2046f24654c639732ae2542149319a324548b70fe3426984e9b61765f83f966308be8bea8a6542c87d2e6604aa91232a1272d45b8b698eb29910aa214a48b69615141575146393a644a498116e4e4b0aaa2cadc85949d142d084e8c216e2765d8b296653c6548329215ea2861342a98275656b42e829c918b713627cbb354354894b42cc2ec2ed5355463d330bf52c50c5798e2665649d9954b4af85a8755cc31c52c9694212d2054517e2a608aa28912be50c5f8e61429c8772662fe57c9d8730f650cb78bf28a1dd6134c1a44cc638cf61c4b95f25a614ba867ae653c5f94524c4ac46850a5e4a8a28a29550ea598530ad881274498228751ec538690e6514448a10dab085a92a2862e84e9922a42d4b736c36c4ed2f1664782b24b93e2a44a94b0af5bc37857ab625a9c8bf8468ba1ecc709f23c4b53f2be2b64aca716925a34d2f12d2a6a79d69e82cd5308a6145a95728625436d3b26634d21)))),
(br 117
(br 139
(br 143
(k 9 30 0x9f056d4b1ac274918c321c274790876d54512229661a662cd7d13359c9d93a4b49c84509e69c30c7917d6d42eaaa684c682844e976448468454f40d6a28524bb21c5aca122228e9c8792aa4b49e913122b2810e27d452ca1c49d352234508d311e2ccd085d226634448910ca4f4810a15d420413e2298629c950c9aca3a84f44bcc787927a4e8a9514838751226485996a2561545985385484e95a438970812fa4fa8a13a3c85d22630a4a8912221d42bcb52ea2924ccba85d0f25ac91aaa2aa9084ed5909d24c15d2b2d69e8438951654bcaa94514b4f49191e2aa30a2bd4532425e52c8f31a44c9e99f2d62ca268754e56f0b527258ca399b13a22610e3497617458dad07b1fc29c8f147114548498b52bc34d0b10b2cc2bc40a5e0ca29c698a110a2544391a13a3125792f11a194859929b89b94b276224469330b315e5d4444a748497899a8a11159d391332442cc88996242b989528e48c52ca29732be55c12d211214fc9592d2462964b48111a2969c8a59662229798644cd514f15728a4dd5527e164b18670c251c549131594bc9685a8a7145285390971262344e51327a27c548a10f611e618ad94e5d851d3d0ba12a51ca797d2c688a5611a2a459875142648ac94548cc7)
(k 9 31 0x6591b15e2de409964e9654f4ac861a7627aa49792c60be9193f2424e43288f1aa538569362a4978aa8752a61148d8ad1525984f46994e4e46a89795e48cb5056a8a484c909796f28e4e4649454f4698d553c55432c970fe1a129cb324658c69a6e09f2cd1320e15e19451430cbe9655549d1aa1aa5a89b09f13d11a2a4499071024ea560fe2bd370a2a7a2bc32c578c320e3c83a92a17490883859a426a94e17f4ac9c8af12e2a4ba85796a4fcdb25e13e12e4ea262ea27a4e87516644c979929988913712b0c5b4253853a8e14e3384b93e3253d27241cc709b95956c16a5089b8ea9e89598329c5fd3b08f52ca784e9832d61cc4988f36c2fe4dd3d2b24b4a5856a8a97853ac60ea89844c21c649662353d08709e3189791320c4bd3b047a7aa589e92614ea38c325c4f42e8450fa2b4549853661545a88528a354ce9714e49182bd3d22628a3f8b52aa174398cb1aa4dd3305152b1261d44cd134f444d112d623c9d896a725f44f55511332c27a27a9e13d4acb396b2c64ccaa9752b24b54912b1132ce9994711e5aca792f52c9f0a98c92aa51c3d88d4dc96845137654ce9131492aa234d525e909762962ec4f49698e27c2d51311363c52d3f25e5bc8d84a95548434d4f1aa2150b))
(br 131
(k 7 29 0xaf515012ea8d831c4ea5e5cc999392ce5543c96515e9796312f2b4548732665ec6589314e2d23c9430ad5c55914521c4e53f2fa52c34cb51592fc648b7ad6292908978aa96727ea2a8e8f82d4c788b14e4e464893242634be95547d2b10154c25e5596f0c25144498d2a2654519534949b913)
(br 99
(k 9 26 0xcb09d152242242978772ea5d94d28a25c9c849a6e5ad4709592f2ec578a712623c6594526e53c44d2d4f429d5703083d25e44d114fc4bc968cb15e524ab96527a4dd2513d2b2354598cb2ca17697891a6e23d3b0bb16544d5b11146c554494c91710954ec5f93d12359c2ed2129a4689f9022261769c9aa2ce438a489d9763489e92117e25a43a560cb2043596306b50c4b93e1491dc3387f0be18c5f8872861ad4706113a4b44493d0bb484a499b13e5582ec9d2421cc9c9252ea1dc1d43b89f2544f4af1661454ec4a94d2843f98606b4f5650aca9234cab96311a5142eca117e2cc578951520a912c4094727c57d390b2ace648449474ac25469a420a151523151246594b889f4940bb25c9d1922852d4bc2aa5d52150cc097b23655cb48a157cac97127e5249c84faca13a6a85d93d4bc13e4ab0a12a918a48bf2464fd7d03d2aaa685249519427a4f84fa725acc193f13f2ac4f53b13d6b4918b4a5e2264bcd52d41944699288a3e25a48cc497d0f2584ae9132b2544a689502a4770832d457a4632ca489f25a9c854a8a152b2891a5628a6493d0a927a5251b4041fc4792f17e27caa89bafa2744a9692be5344ed2127e2ae9184fc4aa7a8884fc9baba8d85a895286554b29134044bc4f8a48aa15c808a70d624c4587f0da6943c89d33e57c9083d17e324ab93f4b42928883a84b24213e9e87d0ee3986d0fe224468ab0ce2cc5f8a913a1841d5470978ee50caf85491e292082cc93a13a598a70b52fc4848905d25e5097616a4bcac9473021849184f8a729a224bb1592749fa022a24f45cd212d24dc9f92d0a9554c947d0b)
(br 95
(k 7 20 0x53828a5da6e2ac3e86b0a909295653854a5659c5a8b3a6e8f88f93723c2ee4aa0212529cc348c8d87f1253025cc468952364440f69b89b947316254be95622c2a51b11b2cc4dcb547c4fc47cab5950b05d0910a9214871464ac2ad453161566d82a46527c42cc31452ea5442a56523447c598aa8f9652e24cc5593f2ba23e959132422a2595251451528097525a55c8899228a47d1b04695247c224ab2222bc9509291e4448d8db2d52f)
(k 9 25 0x918c31568095d2ca50c8892111218548ca29764b49293307728e04e986438c924a1861ecc194351423c4f4bc1d4a10f244c4a8ad2ae145274478932d62766a96616644c21cc30de32490897a8e5544a93f2ac2ac6a95f0e61e44a9130722de2cc8993a6644996a10e2deaba1610e2ec55cb328ebe83f8b334c12f21cbb27e44ca392108730c10e4e9561769c8c911a16a4a847942224274ad1472ae9e8449a6888438a291113a4b99659cc392b28e0ee274c34849c8791a62724b42ba46266da9990d530ac581e4a3a96a2861856a8a2466a89d29222c5492a2be13957d6f21c48c4e92d2d430cb883b93f48c484bb147524225752ac5bd3d0c312a22c3c8bb2be484ba8b396a2762ed4d15f176c582ad5f15530d3d0950d530c4855551c2ce9c8d548d1102447923c484d515619c4396627a48c25c931661e44393f4dc2542ad7d0d34dc45823d370d650c4f9712cc0ee0fe9098655cbd8a928610259923091254d5054a929fa165382543c86b514b58750772e613a599555bc3251b0ce29c50c5990e0b3192979730f629c9fa6e0a713a6187f04b4cc5984a8de654d092b10e6a8908908ad30d7d0972d21dc4ec3ba8a55c55cc91215f4224ab13d21c9f0532024e4448d51760ea978b512f2363586a90e2ac9ba8e11e29c559a60895a4ba892a424984e843a8a60c9b8ab0d229a5152f12f4b4514d51451262ac978b529a4a897a5691848c5d897274508b51212564e4919aa179554950c351c2d4ab1335d48d8a48b51aa4cc5992324297851d5f4f5112bd1f)))))
(br 109
(br 131
(k 7 24 0x10121497a02a29750ca55cad9650ea5444ec9188b2544889f92f2fc21e979552b655c3b9432264b85192330c5089f8a329c40451cbf21e44c3995323625c518ab25e6985389192b32c9d0b749c28e678bf4944942a44e99e6484b8156b295122648d3b28e678770fe2848b96f2360ee4e96a236404404c918644c6994317e2de9592619e52521)
(br 137
(k 8 36 0x43c9693a16a9994d27e2a6a385aa7a224498b2a021cc658b79522cc08b93a9989f32a4b88910f404a389ea4e4ac829232a2494a6ac210145c5490529a5449592524643827a2c6508872ec812dc13a8b9231425345b92513b54d7d04f4a14bc87a3616a5590b0bb29a40840a5a674878b3a725cc3586907d25c9096a24c2a9752a2224468b38ea4149285d99226c2225995651c1662ad1117648c82af227e48ca392525ec58b386b2140971ed6728e49c2d48554c13a2d8a390a5484b89346c1c44288d2ca2744d9251662de8b873059ace9984ba7e43c27ca94ec2a43246b2ce2cccb13b12e2725a96e678548bb2fc4b543)
(br 133
(k 7 22 0x13319e27e969112424bc8b81965fa3626c668a116128c5aa7a11e22e9e8b52744b45a90f27e21e80aa60734948dafa22ea184f84fa924fc5994327a51c979174ac22e1242693a24e82a7a4b42150129eb088f1055344b511286544919210a1494274cf16a2fc9794e0bb43c4b4bf29e5348d91724250d6f)
(br 161
(k 7 32 0xa582bd3d4ac9395b1454ccc28b545c18624c658a951493ab2574564958cd37256c809712caaa89ea0a22e8888097f27658c9391b222614828b52aaa48b29452e24fcc2a725349692104cd172425792f51c46cbf15e5a4478bf19a614ba9052aa8b9391161d45a8a12222664bc52d1b4f44bd5b1652b2a785790e22ea388da4e5345b52125a5d89dade27655925246544a989f)
(br 135
(k 7 28 0x153014545c5489f1462eca993a2229395e998bf96e20c2dd512ae2b643a561dc12d4ad4512a62caa97e0ea479791522bc42883136276228a316e27c59d652bea295125a1f4a98b291e11aac85b8aa099a8aa49532c628c5b93b0ee4b4ad91b4bc584a98b722e53c4bcbf2365144bd676141452152f6543a85f91709b2dc3e92a25eba89caaa1395bc2e2428955848d92b29e5f4caa468089691b0bf5144d85daa62d44086493a28547)
(k 9 32 0x438a4afe24cb585848892719664ca70a15fcafa661cc4cca295e102274a78d32d61c43389395ea38a388912a5b85d97746d172ba13a2bca595f16e2fd390a74ec559532a22369792113e4fc20a5f91715252c828a32ec5b96346c59c8113e5549c92d15556ca388903a85f99e8d95b25a5549c89323c0ee8da4e25433c9b064a2e24ccb05aa4e24c578d319a2245488d12a4cc97847a8a4e4a706599e414a5aa617e5ccab02ec6b1968d94513625424cb308d1223249789529c1772d22344a893152b7ac2334579af5545589f2a64fd2b0d099525e16624c6185790e958a2a3632a4ec9c92b52c0b52bc1d4cf07f205650b5684468c30a61544a8715a15143252f23699a2e25a12a8da9e2725553f11b25aa3895aa625ea685d859aaa4ec2cc958a72d456d4f133254559534444582ccc194b2368b9670fe57c4a92b10e5645dc6194e53c468a329a51c5588ba5e9389f27456caa9950752aa598cb13e534958ab2a622e5fa429e82d295a8a5e4c48752da5d423451445c8d5242e88da7a1d4c488daea2e6ca95b4bc29ea293d256af85148f5944bc8ba7e2be4ec979492e656d4715b56452cb8a6657430d5514917ea88a2a7209d4cc9593b0d224c4d8a313e2a4579a51492565d49d98927227c6514551cda99530a0eaaa96516e54447afa0a5a2ea28b3b2a5f4599592f25449c8acaaa1f44798529e5956113b2ac51467aa60cf53c9993d32aa692d4044ecb38a11662fd2502ed454ac1852d22254c9f925242534a893324e4bd23))))))
(br 105
(br 133
(k 9 28 0x2562ae2fa20a9d85da7a3344a94e54c4aaa666b161945999311e1ecd397d10a3b84092b45c4859947c12a4fac2256b789e90e48c29c4396128e968b08b34cc47c47a9e1126691712a3a9a12264cc1688d32a4ac45d2d1495445a49694b2ae544ac8cd10e214a494e296be85a89f29254cbea9a48c13e524aaace2ec4495311e8884ec9f0f2928ab146575370ab15711e52c594810ce1e49996710a538872b644c5198614e2ec9586b2764145691f0a71e44a8414ad32c2ed11095ac2618cd43c4dc14e5da7633468c870a756cb896329e156958b7866a8e4849994d2c653d990d644c41813e9ba3e5943d99b2e228c4796630d2f16725e8d83b90f13d22252492832a3e13e5984f91e23e4aa6e12a8d8c32fc4bc5093704f92a12c2485925e23445b262ba92865095174c092d0a712f1ac8f9933024ec27c732ac4ac3f83d2cc2ba9e8ab22661847ca74042ba4aa1e0658c329a4a8ab5749287d0f244c5990113e5185397e11311e5089314e0f45f89524213e3028fa7a1669796a03994218490aba12a55830946604368bf224c7)
(k 9 29 0x59a7a1472ec2dc3d94d12228c4d96a5444495d2562544ed014dc26696aca494829231862424dc8895626e1225d90e16e254bf05b8ba88716e544ae902414b29252ed2f15d2565c4909252028d8809390ae1849e88d14657425489106638cd88b1964ec8b89ba5e24a1d4a795528a4e4918b527608717e9baa24cc21d051a133419a9b9512844bc4bc4d8770c654c99a6e569760a9a2e4bc8da6e3f85254325a4cd8d1770ad54cae85daa256c8daf208754c5b97d2c263c9996318eb284ec5f8870ba444bb08756c91829d33414398c71469589b92a28a0b291e6694512a9d95b25615a2dc668752f62d45096748c234c48af16e5945a98e46c1764faa6256524a98a119a59cab8bf23622c5e48f30c2ec5a8a11ec4ac4584faa616e8d9252b64b4a38fe8f89ba262560aaa6e584cd0955d4a289112b21d490ba2663585b8f22665f95d14612a21c5b93728e28d392a24b44785f861a7254d2313b44c594aa99f15a4acb886b15e644c19512ce5d49691317e5151f09c92a184b291319628c8f98e12a17ea28b546d0143c498b78568c3514b595d272126558730ee23e4788929c565810ab284b08ababa2bc4e4752ce23e55d0112554c514cb48c2ca979020ea59c9798e157405370890b663c439371535e549022cc319a8f95929221c9b9472d6a188f90118e5146596b25654c3f937292879132362962a68fa4214e0c35c44483b956329490ea2a63f96728e44c8d92b2424dc80a661452920d6439532bc254b711a2844dc9594e2924dc9590214e4cd650a74849785f96528e53c999433025646693912e6345a9852ea28aaa82fd4552c2dc499965f490a3e0f64ac6592114263a2e06192259c6686511a153404a394332a4cc54d552545a88948ca4897a4220c8d91353507))
(br 103
(br 131
(k 8 25 0x30c102518a90a31125588f23e3549b851a8a15349c9d11f4bcab82dd4543c29692a269d8186998a9564a58ad0d62fc89a2e1554ecc70a32d445c52d2525ea382ca97a724948faa20795144e52f24ea685f8a30619469289d29a51c638b510e18e97a9219630c9992513b62c5f97929a2bc89a360af2362dc4688f0fe31ca392f45c418a32a25745a92524e22ca689315644d210448664e90a519250ca0ba439950ea28aa68c730c224450cb2a4514568a92d66549291a2661e59123624a55865a96192c185197e0ab495130a5a8a3489983aaa69084dcac9811525cd5523e2dc8090f17e51c898aea766a8229391aa5a85795b4bd23)
(br 135
(k 9 36 0x9f8ad882a6e54448d4527227493896a922168884ea2eaa92f0519961fc9988d1aa518a92e658ca986928a1dca39170a94143c92f4dc45c21d2552c2ec830d62b69189694931c49426e239650d66595e26e5a891916b388292f25a5447d15d12f5253b1456744dd1b0a314529cc30549124bca29a124a3545a98d2ca20c918c32365f856c3ea5a4cca59472ba1d4a88575592a2584a993f29625ea38bf186b28c599610232d0544c5cc17e0fa658af4146a9612b65ec9f95328e5cc4e8792724445aa6658c4391309d28c2c8831134bc5251b11630c359232a2bc89192f13b25a8985194e2265f85f98625e8b828d390a34b4cb0cb5141ac5a91326e1651b4042fa27d7108b112919672ea2045a84cd712ec6395314b4949693729221c5f8ba9532ca22c618448c912254c46a8a60cb981dd53494544d508b58c4dd2718e4fc4fd23226828928a5a768d822c5da5a30c9b93b42c30c2992351c46c21c9d4451f)
(br 128
(k 7 17 0x8f9371525542a4bf1661543a83b84f8a75244ec5996b1535552711b45c8996a23e46d51149152a6847c899021029b8c31952e22aa5a11629cb58a31365344498e2aa10aa6a461271149189114608a9682d2b428d7d0650a73542a87515a6549191a25a2b49b8ab236574ac8c70ea544c9)
(k 9 25 0x32cb09731532929696b49cab9230ab2a62a5330b32d411a6498e46c4bd4b2a224e1a42745395b1124448d95d32c554a325a20a6388d95205532cab02048d88932d2715624eab8772fe13e63a4a15659c2cd732d42b48291b24221cb195f24aa9a7a25a2c22ac97923494be8d52365f828d3327a21c8b93f2ae4bc11e9e8b346c8896f13a3554f0919921764944687720a5993f1594b4b9b3645cab9812d25449f94d2924449193359c222599172d408749c5991715648cbb5e417ecd93b29a5444e87910e28c889231f4a982b4598bf1523545a8c91561225d8750ca922a9a4e60c1e5170bf4cc4cd0516f494a88aba46aa8a58531564f454d3b2ba544bd85992531c5251b05d192274af95115628c92a6618e57d5715314e2ac3f8a31666594d0ad25e888929055cc495235fd3702ad5322c978d526e2aa2d4b30f6075192538ab15263833996093ac62cc9146c2d44e89395632cad0c748c2ac8d8c71162fc8b98612f30c968a59662369e8c3a6e2ce30d8b0c314b2cd170bf5cc9184f4c733e49d532ed1f13b1533165f4539232a255c54cc70c74fc55d1b29e2369288da7618e46c97a228f85fa2e1fc4bca30a34cd7109d84d952b386498e156ce8bf0b2ace5a89d0b3a5a2a25a8fa12214b5fcb52a24949795d24e0e69d84899615654882992234639661462157909f0e630c324cb47c27a52cb30409672c62a4449732e296ab2574be9231672762ad250b353c52d9d12d2144ed5112f2e25ccb695d2fa53cc5a9a2762da8b93313a2ac9ea425e42751109da424b4b1840a9a0cea589ea4e8f82a94d2965b48b8d529e67cc49050ce96a4095d0ea5447d2ed13))))
(br 163
(k 0 0 0x0)
(br 137
(k 6 26 0xfe31c5f9231421cc9985d2e22a42852b1221d45d92d12b0a924e4fc998ca2fcae8a32a2b285b49598e28d0502393a428488c73550b10b23e45d0111f1769289d92e2665b880a7243ccb)
(br 131
(k 8 28 0xc34ad2f2461dc0812b22769f92f29ca98259563244e52316e5acc316a0a91454e52f4ac33497a4a0d64ac8b09d59d1f153044a8a2295e6a97d2742747509531cb095d14559491a7614b47c5156721e9c85d14b49452c9185d24a31cba95d24e5385399a1fc13a3c94515215651464a965d50126e2962ca5153b4ac2748090e24612a09526e2053354cbf9952d255c91ab215e8092b06a92e20464a9615e2e89590e0e64dccd13925663a2e0ab52c9198f19a16cbc8c910e2ca9c9832ea654b392b0c74949baa22ce2ce918d510e3349f9752ca544d59952d25ecae866aa649c4cd4926ea699623e27452c91a028d851501044a8a539270c24dc2b95f16e31c4dca913e24c4684a9452ac3f92f16a5f899818627c9d4cc2b8d52be5344587f32aaa8c71565748d9510ea2d4929272864bc95a4229a24e49443c5790148c4f89192a21ccb08a57c5b87f16a4bca3)
(k 9 26 0x57428628d372ed0f1264fc23cc315a0a95245253729a20ab793f49c075524ad25449d211371cc9e82a5491864f490a2e13a28c871172cc5543a9510a319230d251864143c8a95852b14945c4e89b92a27e9e887126444a684896511216c508968ac9654f49d26e324a682e93711e5d84f95226e8892349c1944dc9193a28c9f9660812462750f222be8b190f24e8f88fa4253807f21c8297623e4a8938bb28c5494e24c599aa1371fc45cbb54c07f29c6a86549cba90524a574478a92ac22e5da3612a1632a630d1f1062252722e4cc51840a1e46ccd03687d23e4fcab1251942586f0f630c438930a92ec27c4912515c2a48514326e2ac2a93d324122928a946c4ac6493d4142ac28c9335428c9b8932540fa9b99a5f824e4fa6e4b42a421d272ec24e5db1a24eb197114943c1fc5712d50ca88a49274840ea5d8d52e258d1b24616329ca189d0bb4dc55850aa62fc24c4f9522a62b83a96624e8792310f0812ed2d47c204484bb1212749e8ab104368a4849ca3126969892e62fc828a492a5742a4274d55942253719a2ca508750d50bb4855114323e54c4e8752aa2be5d8a939a2cc50c8fb42152369490755953d4ac47c9b827d1f2a62a41d5272e645c952362e28785da5a2cd7504087529c174a908149c1acb32ea5649085d85d902564879713345f84f8ca1ec438ab4945249696519a48c35481404c7)))))))),
(br 106
(br 131
(k 9 29 0x5052328e182a48e71475e4a9891a2e32c938a39410ea678999732961592a4cb1992f2738998cf2d26645aa2e19e1961c4cb1ce22e75b2a12ad487d1ae9993a266a19912920a745d3f13756c4cd272560a918e3084d133304388678b999306592ab596336e0eab78611520e220a660491c581274ae84eb22a0811661a6634c638cf33a19ec084e9960cf182d496e28e2a42a4cf18e91851d8d56c33c3046588119e2fc91a662d4e70af18e2fc698504af29c658811a92dc7397745cc8b6a0e751c638eb2564fc55c998cf0a2a0879292a885794324e2a431c9d0ee4dc18e608bf15233c919570a944c27461091545410af5e4f70538cf1335e4c88ea266548f72262ac658a0aa24acacae2aa852ca70f75e4294cf4bc0cf575790ea6447b98d2d207b8e2aa8a518d645410c10a95e55914115548d510f714e9787b8a919645cd6927236a4aea25e45cb88d709a2745752b2864fd8514b09d32caf8e71563aca394912646c9595124e8f8275411ae59c9f96b2ae54c658b509d46c8992b24e0679368b8591a62d6658c12ea2fcb884594e24cac8608548358da35c2a8c30ea124308712745a8bf0b2a08658711ce40a66073aaa32ca597933c34d3315528e548590e7304ae927256918918ab88511e29c2aceb15e4e8bf1412d4699ee1411022d45789f27448c7954420c54455a8e49cad9710c24aca094a1862944f8772be24c8d8ab24e5447592b2b231d1f5f448c4cc7b91319648c9d14323632c9993f2fa8f9b50124c316e48c2094b0c351c9d1410a414e4a8b20954cca18d317e2d4409470e40855049d12351c27ccf34a2a4b8b6a47d5509d5454d04dd472b658cb9854a5618632cd72ceae8ce9676348f8bc99e1c415ea394a2d44e8418b5a865e49196926e4ad850ea64529)
(br 166
(k 8 26 0x57ca788d8418409490f71c4679769d93f24e52d852aa35c53d3310532c618be86785d9ce55c6b8ee53cb592727e18e5cc61a8e29e5cc9142c1d6b9a363b8f624ccc98324e7392d2aa52ca193310532c618cc99e166298d72ae178919412662cc6189f24e2166791f09197649ca594361453c8f99612647c2ecc713e75a264e86517e352d085907b98212d0f748ca08c31964fc1dc731c45493a2dc5f8611414cc9394700d71dc9d615870b19a94bc99abe2be2c81dd5f09418226a5a09a6657d185704415b508d21621625a3ac770224eaaa1022e24e99511a54c1297d16e51c1cae62165f85d848ae217eaa9b51a66246147c2749393f2362dc9985d9d620a9d8a097328e32c9da2614912a2751f2cea188208235d516345bc5cd930a56a45b9511a952cb5873a7e0a529)
(br 148
(k 7 29 0x548c10b18304bb48c6796b29632c29c9513e1669d85da4e5045cd2b0bb34cab8959ae9b84ec4f9ee55cb98bb0bb2a4658b3296146a789f1562bc5da762a4c58bf1a630c15ea08a32fe4bcd095118634ca5ae6444658b34ac938a3a2e33c4acd7039d4748d796748d86ba1628e45c8d90b56d5d14b47ca1991)
(br 137
(k 8 31 0x4f89b2d426c7508b42c4698d16f254528a914f50d79282ac817c5b96709a4fc93943282705597345e5710388a5102505591365c5c93b25a49d92b0826a450456c8fae61ee4d8eb2f24e9b515b18418420c9d15232d9102d4f70cf35c11e7b8b72be35c6797629e1c5333aa4e85a95729e624a58913023a85a454911185b534a282ba91f4b448c9f94f286c287b85a87b9763a98d0bb234758ab0b72541d5330a39a63ad1f0c32446583a9ae2b213cab95223e2dc5e4a922e0ee4f885a9e1822d4bf0e41525cd7925a45c1fc8589347c3a83aa222165d97d1844445f88d22e678a195f063aae4b48f9373dc3ac9f0eb4cc5984899630c13e9f94b26e51ccf0cb2ae54c9b93f2866b93a0c233a55c1c4cb2743a8ab8b234cc88abab633d4155450c9994b35251cc8b420f722e53c7728224651ca089f29e4998d0d72f28887b9173ac67852a7632d5d)
(br 143
(k 9 28 0x32a4bcc6ae61ce1665d57325e42d790a8ae6208af93e1475e4b1a9e0c72ecb1b2209d21646c4a8c139cd722e0ceaeaac9913dc0712ed7d28632c6994f2963220115f48898d2e25653b5446b86b8ba89daa2304bb27e53d0b22ec28255850831ae2450b2ea34c3a84aaa212a2c89db52352a784ab22828c687704eb0a2fac68529a654c619432665d84ec998c319634ca8a0ab1873a8e24e6b8c10d753d490b518e42c8d84aa924142684fa2e09a6b8af1a620a608f72fc35cad9b333e62c618d3524b996335255cbb96714924e24c439050ee2dc4f9112a62d55f17e5ac545472662be6bafa4bc4a871296654b8a560d08bf09d3ac7ba92ac9893aa5d43899132a5c4b99172566d4d48614b430c8b8932be2044b92d2d62acac8a916a2dca988899627e7392726e4cc1174cc9f953156614e741432cbf0e733c3ac999ee22e29e999a60a999131a95a924fc678eb1a627ec282049d27e2cc54a5a24eda854d9350ca589f94353c2be959b75441dd790611225f84ac9d20c4b57542d55)
(k 9 27 0xa386083893a5d85d4bb2ba2fc4aa366142ec60854a9250caa88f1561c4998bf244614d71552ba524a88d733c2a21524ea465245992f30a758678b20ae8a9182544bb39c9986d1220a73acab93f07531c8d95330a4bc950e732c2a4cf0aaa664bcb31aebc89d9a627c26635ca5840aaa4d86b9661dcb495d2864ec1f499a462d435ccb13e53c2ecc708d9361ac478a70ca2d4cf1332fc2758504cd492d2554a999e35ce714f34d170675412ba684b992d45ca3ab62762aa99a4e12331c57824c7711e4ec4ed9d2864b4b494929e15213617c2a4a75e49d92d0c61f4eb09195227460b0a5d825a5d9550bb29c9193a5746788f2045f842949544998d30ab1221a65f92a2766a44e8bf27c2bc5d8d08a7aaa6095112333c2925d96a3a8d73dc1d6554609571065f44d8a3176638ea2d54710b0ea978c6b0a2dc5f85aa4e13b184cb0d724e15f31cb5aaa0eb09b5f5471bc554b713e2bc9b92f2964e86b95719654c4f93b2962bc5b94f26e9685545b93aa086392f2a64eca788b0c23ac4294b12f2ec5793713b49c184bf56c25e8588b13627c498cb26e1cc598bb16e2445a8bf34c19335ca996b1a627c5baaa2fca0a662aa075aaa274aba8e56cc748c41435d4116f27e2d65785485484a90a2443893a4fc24c755046982749fa928594f5545c4ad86baaa53c698a716e2952d19d25a152578b9b22624c2a461232ac5794f55c4b41ad494ec4b4398bb11a3044a9a50418b75bca493f5541257d13b49c1c5415a42452f19d0b7525c914917332251ce48410da524c157410a1d5052c634cd294316e54cc6860aba5c496b422fc35c29c9325a63cbf863a7e53c254bf276309ee0554bf5ccf715e4fc598c31762ba444618af266244a58b31472eceb2fa1553dcb50f75244452f1492ae4449d9d920465815f555472a64bd0b35c31ca494a2925f44895510b44442cd72e2c2aa246d2b))))))
(br 146
(br 133
(br 141
(k 6 19 0x176419562d44d88f2ae738a18af98e545472b62ccb18ad14b0e74f4d715328eb888f99e0e7524ab97128ebe86797f2be9985c55f2e64154f0e72be4ccbf11f0a339d6b)
(br 99
(k 8 29 0x55cce823ea3b1628c4f89b25659cb795d1ee55d4325e4144ac1527b9471dc50d1f524545b5044ab2cc851d71152414acaaa1492ae498c916abe8a388f926a983b8979b628c6797349c2a4609962be1512fd4731654caa8770468bb50c33a3e09350cb52ce32c598a18ea2a2564c939cbe9122ec388791024bc1c9a12a64ac9395b0ea5dc286e292b20a55c599a10eab79892c60af9ee4bcb78bb1d633c6589a22473aba5d42ec611593341ec3395d2a61c44d8a322623c658aeac656c5987ba56528224a56d411ac6ae21ce648b54ec2b25d9631ae6d4c48792e23245a8971521d4aaa5a2a617955d5f28e49cb18a917331224c50d5f15f55c448a917349d75095b0e304cb1a12b69d86858b2c6c08208791021c4448751ae2a55d0b9aba342bc8d71512d4648c16b424e528c11ce60414a3055f69d490a530258c958b52ae56cd28d70f2324624a94b53d)
(k 9 23 0x1ae1d4678cb19239ca58bf2f20c12ec9f13b3ac5f4b50a396a2cd550b54b425e4f973102324a792d276ac87b8bf1ce32c679121665289694325e35c4b5d123e3245548117933cda95229250ca595529e5cd51023c5a84099eab9ae2ec524aca9e334b993b0d734c34cbb9472ae2fa6b86ba965cd1f13d26655cb98890b332c6689b0bb2942054b19273829e9987f296738ad25658c6994623e32c4f8cf2663422a5491b65645a97949c23ca79d619e56cb882b424d3d55c5d9ae2b29d832d3d1ae7388f8eb50c39c39d4b26c182739121962cd730aa99e47cad8c11b6224b195d1ce938afa5639aa629c2fa6b9752ba39ca18b30e71ee9d85dd3b26655c4ed7f33c1534ed4947c0654f4b9aa64cc599435e439cbcae220a112beb6a0d751c738b319a324a1844a56aa8a49572b65ccb89554b424e1734cd790bb6157d092204d092d56450c9992b1d6a892f05f4a92be2d5492ae30c6789999619ea986791f4ec54c979661330654bd7956450ca39ce196334648c325e3dc6798d2561526b9b1312564389712042a454cc131a324618b51ae2ccc497136a9684b8648ad2ec758cb19aa8ade27623e5d96325a4bc64864aa25c4aa93315f35c4cc9eaa6152958978f724e32cb306ba3e54d430c11ae334529ce0892ec2eca9192334618d351c224e731a5c469953304668738ad4f44f4a925626c978699ee30c3344d99e19aa88549ae322648b527d8b08108910222c6ba9258cba8d2a5a196528cd16a324da8b331a5c45e555664ab)))
(br 130
(k 8 29 0xd09792ba2a4bb29e4fc4998230cb888f25e152639572b632c6d8638a398d15253c13b27c89564b89b52aa5e459873a6655cc112b27623c5d9b67b81ee558c772549033a448c32ed5915f0489ceac97d2fe5c4d494f15e998cb28e31ca4a3e23e4bcd319e23e1ce448b9a562562ec1d6ac97e0c269899ae24bc679ee26654d4929413b3ac6995f1024bcf724e33c618cb2a656839d472a626e32c4d9572c653c95aba2cc488a91d62b4b89b52b68d81ce65a3629c698f718e57446c7ba6e2669787b8e711232ca49d61d646cad5444ac6d91b342564a89792926b89988faaa2ccb187f08d0afa3ea88cf2c62cc478c72b2304ad95d0894dc195272e2554bb13729c978a92562b46999a15d3acc9)
(k 9 32 0x68c2254311e54c619711161469e86397e8d86495318628c5f89b3aca79072ae2bc5253f0a1a362ed330ab26630c6b8af136324aa92d0ab2fcac94f1066788f94e1764f86b85da86938999ee05d96314a638c947c34c8f982294488830ea2d45b8ad1a6cd863b1a58c1a62ed5d1636b4a78b54acf705f4ab0c73ac59a56bb831c7530c659531592fa3349b8cb2ea30c6158d0bb5745a8c939c1a632ca995b2c62cd37186679523ac5596f33a334649631962ccc29431ce5cca79830f756cc699118654db5075956292738cb0ea59ca789b36a9984dc112559632864dd1f1532e66586091e156639762b453855a562cc61a4e3161eebe9b60c347c9994f16a2cc658a92c6324568d30999ce53ccf1d68d86385d84798211ab98a916a4acf71b655ca79330a39125f51f23654c9f94b44c3ac5388d99e4fc9382ec52aba2ba639ee5d4ec87bb223a48f9b56242562ad73024cf72b65d8959d65fca79572c632d370bb19e32c6191e09f2567b9a654c3051b2661763ace28c935a54cb794f2c63dd1f15d1d64dd4b0f736c57ca58db44d3d03a5756844f5894b451c256be9ee4cca993f25a39c8f91b5c53b09d8a58ba8ad2ec548c131a1d45646391260c1fcc329e7592d26625aa982ece72be2de56a9226e538a999e1873ad711ae296838639a68f839d5949c4ed5d0bb4ac33cdb0db2566843a8eb1371565e4598c70af3ac5752b32a608a49221735bcb71ae276678559ce4cc4ccb51335445ac378b71b66980fe638811d249c9d88f0c431d5d0e733c4485d90a528564892de2a52d3dd2f)))
(br 130
(br 143
(k 9 36 0x4ec4987729e1c427d592e24e9a129a224669790ea544488c923652c2cc8d9634fc45825ccb2ec55c63a5e30433cbf13b20cb989f8c730c46d4328e15f25e51c4f897122254ba845a8652cd0a92544648c129a56454c51cab49cd742c999370a697e276c28912a635c23619e152305336a4a99432242c667b0a30a644b49a911654d3b1330a624c3a86510a6149f13b31c1d44699a13a3e8979ae26653854854a36334a19512fc19c328bf13e274499531221162e8b70f631ca52ec2f24dc5f92f304a494330a5446393f15635ca58cf2cc2b26753b27e11b5356d19a54cc897909d5542ac4eaa2176564c70c11d4a38d75cc22d4f08328613e448a194b2ecb79332a62fc4cc2253b2a6a6844ad26442ec50c5d56322458c9d8c727c1e93308b2fd490b6a9a5a4939b509a1769b98d2f2d484f8bb0bb4cd5105d85d899a4e4e84099a4484fa9631d5512718e25ca4a9e5c42a65f5272366b9960890a70c7615594ecb89512925b4aa89daa62924b86ba9624c2ccb1a7e53c4fcbf05d8ca634b39792e6664b88752a21ec6096d126244678d717e8d85588d10e1ec3a88f2e251c48895159304498b32da52ca78a71ae2fcaaa8685860855ae62fc4e9867382b42051b2b23346085f98e0cb2ad2b2a6858a3aaa50c999a60c14cc5b8c90559a62745656f1261a6a885db2254ca493329e9d8d717e0c72a64e99511a244b68ad13b34c2ec8914a324608bf36a634b89334ac2cd3f05daa61769da8616328654cbb1921d4b692f2fe35caa9514dcf7)
(k 9 35 0x3996f14149c9d869a5e4fd0b15e2dc2fe2dd471264bc5ac1f46ba8e5b4608a516649c49d4118d5746993b25e8598e17642c65a464cc54c2e6608609432bc304b70c135d553424ec2fa35caa9412a626cb688315a724979761b659987116255491492821125697e09d9b6a492f2e255c8114a2aa54c4a9812922143094f1ae10a5f8a557436aa993b34c54c5cc5b88513e48c9d09d6a4c092f1021649d9920be8a32745b8bf0a92cc2ea9213e268af07b1a43c8590e213a4a9a52ce6d4b899511a6342822ae5794f24628c9d0a94fc268bf07a06f274bb5543983baba5b42aeaa95d1674ecc104193a648a531cf712b24612f3ac9d951196504a5853ab618e51d2b12b52417ead96627cbb19e49c5645f8eb1631a949c668a52a652c7587395e5cc4d9762b4ab8aaa9222ecd97f09351c5cd231920eb224518611923356d05d875a2e2bc4d94f554c995b342324bf92332c2bd2b2a2998af9752da5743a8564a39950e24e98e2945689d99254caa84e8892bc5545d9662aada863aa2214544a497e13e23c64aae1852ecbf9573325b4388a536a504b194913a55464a86182738a38cda469981125d95e58c428e72b655ca4af20f62ac6089d155254408a398e0c123d3b25617ea0863881276294ae9a11d46a4c90bc94a2b55105993a21c4087510a224a8891524eb14f24651cb39532b6224ab88f0d62eccf3dc2745cd4716e1d4ad9592f249ca59511ce33cd74dc2be518932c66744e9950c7152c28ab1962924887d11e55c2ecd7182738951663ad370cf26622c598c71966246197712a2b475ada54c28e9b949504b8828c548528cd2ae31ccf36616e3a8d715e14ab98c1256254649231663ad3757417e5b4a88951ae274e71d632d4309d53cad98d2d234c8585d9b68d94d))
(br 90
(br 123
(br 93
(k 9 28 0x11709b8e29d8d70811a4568528cf0654b46d88105a1140e2969ae0e23e8a68d24e8919ce47a5a3493715a0e4b9989102102d497123e5f4ac86452d2e2aa89b9ce3a81890a18b2a69eb4224c54c9d8ab2b6d29852de2de48a7a4dca087d2b2554a197d13a13a958855241d41c47390e0ea528931560ea29c568d227a29c9795315623ca68b315a294251130c735c5381d15a23c418b306a1c49d0c70d21c8853a431c4094916915635caa834a825349ba7a25a35c5b93b23e1950ea4089b0fa21c4597d1132dc44ccf31c9d15334c5f89685f0de4bc429b620856c4d8d76843489d1b62fac28ab09d31c0ead09852042743902ad2d2748faaa09d245910c8838a5a244752aa5f423da129a2ac14a3893a27a6d8816d45f8a21132a61a62451f4ec7388532a554a3855a564bca0863a6e292a18959b6022c8aa20ea5248f95929a2a2a99810a49029e84786219e4f48b8a50531d4a09260815f4b695517e0e46d90a282968639ce0831d46909e937102da8e20d22144784a2c84e86cd3b4f46d89bae61955545a4aaa7a36d2d03a8e2c894933a694244b982915a214a48936142e8a49731ce1444288f23ebe8b894d2fa2c847aa22680d291a6e4f48991f1b6bc8d989324647c9594110a5649784991f1a636d6d2a25f44dc8f95929a968d74a433c166678ca3a48991f1ae0b4149490650e433cab08310e2dcc70590723e84383327622c6789a1561949114927a47825ad491325650c598a532a4a4af8ad2aa39d3d204a9)
(k 8 23 0x1370b748cad92b09548cad96b27a57c5b9472fd6f0d24ec4f50b0ea54c4e88115636c25c4ac4ad3d1491d45b85f36c36c4ba7647c5784b91e4dc2dcbf08592e7384f843a6e27641cdb1414ac8591323e93825d6d2f24cc9194129a5648f97d4a4c1052a4611e39d0b27621c499531022ac6d9521271569b8830d636c6b88f0ab24e4cd0b10a1b624d070e725c9d89d89689e24c3487107a49c429792a28999e12627a106549b61525585b25e3a48f9371661261369d8b71b52a42a51f13d6ac47c5325a2bc24c5b0a52cd2b0c98af2766ad2b0a94dc83a46059a7a204a90b61064e8c9aa20e23a90744c35c27651d3d1ae4ac4f53f25e48c10d293562268f9521d448ce715e1fc2d827a549292e235cc38861c43a9ab605a512b1529592328e2748985389516c21cd75bc1789b0961fc1e895b56226418670a927c09e524a8ade44cd5a1604f35c338832ac2b116638d3))
(br 115
(k 9 25 0x5997626c24cbf14e2466085d99e1526b829d5104f51ca5a5e27c5e4da95513333d2704ea668b85b5234a445c2ed1b4ec4cd2d0bb0c66b89b94626e3b85dae68d87113726c23d430cf53c19c6b97e2169f842caf9ae998998889ae8b855d4724c1ae8596610b176598b712622c42d4b28e2ac4d93e0a687531caf93315635d0b2de4dc5b8c10ba11e40aaa2de2ac94a4e0cf11e858bb4ec19a316b1a1628c478b728e4dc9d94e9e8294bb1262bc4a88f14e2742fc9f09f35c558b713715266826c5f9762a44f98e10b4f49992345ce90b328e1766b89b1225242995119e08b35c5589d10a0764a8931225c51b2462fc979860fa18e2a2b997d2aa52c9692928629a1dd8527a5d8c10b4a366788f04b9ae51c3597329624c4e94330c46c9e8c7254274a7052a362dc478a72fc2a6998bb27a26e33d1117e23c33d2718e4a4b31731852a24a45397630c9ea7609d98235cb317e4a45588f28e31c9f12f0c74ed4f06391e53c23d550ab254678be94e24414e609ae0c724cbf09f19e2fa6b8c714a598638930a72ac678bf3341dc1dd292761661a4c70b30d29e89494e0ee4985399a0ca1266389f1225f97685a3e0c335c28c6193a50c9195512624428cbf08d89715652c5b893274488cd17e1642e92325419c558d71fc30c9b14e27d07)
(br 109
(k 9 32 0x30a31d5f2361fc4894b2de4fca68a3a520d362c8d8d649cbf8772f2236598b70bb2fcb192b15654c46c5d8a914b4b42051125649cab9ae9e8a1a760aa93a8b91125251d330930d725a554a88791224e9492565f4a68bb3a44f8ad8b30a194e26c488a31062cd2b16f03a8d215ca389d2fa1348d98229c5bc3e98e16c3b84b9766b83b84ba22a788889698e5f82aa54d4935c5f9d211b35c850bf0fa2cc7492627a31c6844e8c75249692910a5f51742c2ec2a48d9ae1063495f27e1ac3889f28e1ae4443297e4ec58ca70d749c52ca493328e2bc93af20c745ca9aaa6789588ba925352f06387742c9491748c27e51c5489313e2145da164ecaf94f13d45c55c50c9e8ea27ca08c9916176888732fa36a9d88ba7e4e85d8ab9ae505510bb2dc6988893d49c51c9689327e5584d89125653c4f8a09ae9986ba360bb31cbf06b0bb10e5991b2f22ac6b92717e51ccf44c15545c5f8cd4f4286a094d2fa5fca3a5235cce8cf13d52435294b4227a5f5790910cf55c6694b5444a5230cf4bd07)
(br 107
(k 9 30 0xea409a92047486f27456c4f8b74dc4fc8f0731768889992e26c5185d98e0ba5e4ab09713d26e5d89b1525f44e94b25aa394f08b9760d2559a64a444ca88204bb4f49992950c34c5d9890f652ca713d2aaa683a4b750422245d132f229c8511155c45c33d791566149f94329e52c5394d2822749e95749c4dc8b94d15252c4e9572824a51b09d0a393330d1f13644c6987f41c06957d4cc9b96334e31c9389e9a6a98a715357cbb94145ce29592864b4a685f50723e564968e91462aca6aaa614889792a2a4851d1f16e26c748a314e2665d9370bb34c8d9112ae9785248f9271522150711157c978a74ac302a3869226554a18378a90ba9592925e0c723626c418732a61ec438ab13aab8d31762fc678698cf252564811134cc8b92f29e3b854cbc95f0bb62d3d25628eb794f25246c51c95a4e4bd1103487715a245a12ea6e4889512f21d4169992de714a09592865554909994115629c67aae24e1dd492362a4a5917252be8959852da504a695717e45ca594f25e6848d94325a428be84bd1b30c4f87b0852ac55d733a424e52c51d492742cc8d8caaa6274378ab4f44f5791114a45e494ab22ea9784e8a72fa2fa94a9a29a4bcda95512a6544e88894d27a379590b24a4be8a6a8ea884a49f156554ac97d28e32695888a5e31cc09a614e32aa997b2ee674c891b05d5e44f55513a5b4b884eafa28e958444bb28ea88a38de2faac99915f0ee544a594d14d444be9a92569482a547236236a19990de564beaea4584e8390ba2a4b79a132613a9e89e8de96a3e8586784e95634caf)
(k 9 27 0xaaa8658c9387727a25c3f89eaaa2761dcb78972e2a788f98e8592305986b42c968772762a48b8af2b42ad4733c2752b1432561f4428a91232ac488ad27652c5992623e2b4918a58ad41cb38950fa2cc749431064ad1b056a7a41c4b8c70fa254a488f28624c30d1b2566688388393a2ac9491b2fe53c8fa6613a4ac9191b0e6608216aa88592d1294f4b78ad58c4f53b12942c9f94f52c6396f15abf94712e678932663a4a189ea56304578b729c2c6949362c641c539460a8a7625c5688b8974bc6185324e5549ea3e106428a98b32664ecb7a5a15a21c598c728259cb79332463b84b8ad1a4bb12b14650c999234dc11f2eccf146554b99330e63a491937136166619432565f815f2de5d84b9562de998a304131c4cd2713b53d0b1112a64fd7910b2fccf12651cb98b7256282aba2604f55717331c31cab1574a45fa164cd1f14b4bc4bd4329e1932969e92945c41d47038a5242c8893b28e2929793329e9589794b0af4a53704087725283a4621623e41d4b15e31d1b11f09110e2944a89b4dcab90723615628e13e9b99e46cab86927648ca090752c52d0b2568984791304589f2a6858479634a499a3e50c5046249f22e9b859a3626e45c4589323e4a4bf04fa3e9784791b2dcbb14727653cac9412864ac4f4b72ae54c9490725e45c23d6d2aa5cc54c5691b12a4dc6a49ea5225e52a3e2f25388ba922bc5e493334d3)))))
(br 170
(br 42
(br 102
(k 6 16 0x9193d2663050713e186738cb26e4ac599132821414dcd30ad19630c47ca714685820c610d22040e8110721c46483095a5582fc4f4cb42c918ad2564dc89891a0e45c95)
(br 100
(k 8 29 0x244a09463ac8ba6e31c288690f224c608812a61561f441ca70a722614742ca095636da90c327c20c8394623ecb853a8653c6a53710b2829583e9961160c22095a4e97d2b2534888e718648c6d93a2cc5f8ad28650418424cc741c4b4f715d3ac41c859460e4564b4941156608510d21e448881634428141184739376a4cc9c125a1a43043d8ea6044f92731c32d530268eada8268e62145b8ad16413a504634a331ca99b50fa1746585108b2dc3c9510592cc274c113e2ae5686554327e50424933182174ab10a2459109d32a2aca085d22218453c39c9990b0e75043593a2fc2824449d18256b221641d48126e0a411)
(br 96
(k 8 26 0xeb11725c4ccdb1d60f44f9631ce5ac6388f29e1aeada2e0e69bade1b6a387391713c24c41ce71864f4b8943156a58a085053324cc9a26133654be85d32c4fd4d0e7226888a49472ae32d2b0e70e6918899490c339c8392b09d48c4cccb22293852d1714b54c1665c51717157c839530eb5656f1132dc224409561d650c6998e29250d4d14b51c2229b8c764c31d2b0cb49d1f17d1912f25c4958ea31aa48cb222ae8bb92329e4cc5595929a66c31c4493d06213455c6950425d531414dca38358a992e5bc748dca56574a68815244cc759ce2ee226a08a48d22ac55d3733625ca982aceb39c4f0b994e2a65982e956524569790f40d71dd411ce48d2716f47cf7)
(k 9 29 0x5f51f25a0812ac498858be99e598b70569868389735c2fa679ee19e9183085b89755c9f84ba1649c4f94918633c4ac35d2709e44c9f99310641d1f25a63855a2216618e8592339c27c619331062b49589111752ceb11708f19e6392321630cdb08b9ae2927b8e71d6445372741ee48c498cf1665b88d117156619a60c70cf2cc958db13e19e938eb0ab35c42d4b12221439c839862b49d28c21624e44c9e82cc933dcc723e27a8b9070c739c20ceb0c727c5686b8d24e875a2213e33c6b9070b33ac7387592e1e4b709d2141ae45cad0c633c7384120e164488811b60eb45c9194124e39ca69661e439c8d0ab25c3b986b7830c8392d10b47c5194b10b33c998408c72ac20c7713d1b659861a4618e888349ce1ce9b8ad12b1ae5b84286112e39c399d64e8a09232162343b91f1262144b8e71227b8d329c27c5990b09f2ac9e88b11f1d6286af96b24e2faa98e71b623e24e998a8a7a52474a160a4a3e4f49f30615c6da222fa4f48b90720c083224a48d742c748a79b622c5b89e9863ac83a9a2e6a49672a25ac38a1650c4593f29e5c49994b1062dc7593720e9589b92b48c9d0c307727ca794b2a64dc8b88b95a113274b316e36c2050710b48c4599e1e444c5b9071ae3e8599071ce15a53c4494320e8b93d1235342924e93329a2242ccab32a64ca19792a24f50b07a2163e95d10a25c69922174cb05e49f34c7b8ab20e2de7587b9165f848c19d0b2221466586b85591647c748a08859ae41c918831d26383953430d670c35449b91705f2b44ac8b8a992330c32ceb0eb25648cb798e5b8538b723e7b93a174598bf1a623495))))
(br 100
(br 166
(k 0 0 0x0)
(k 9 29 0x39c9d31cc083aaae0e760457a6e0eacc99d10710a44c5487d07555c4e99d122c885d19609125636cce863a0e35c89b524f4608a90c11148f89d08554d953720b3282664488d493a28c568851d44f8a910285864444ca99075042dc410ba082608b795a214408ea4dcdca2e09d1ce53c8b9230f221645c598cf1d648c73ade41c2b45908d74431c8b8e720eb59751d418e4cc756d413a63b3213f10442b2213aa9ae210715744c3024dcba9911b62cc2cb5254d3310a117266214598916a51f0e713a9f8ea32c9584cc858a0a264ac2c87910a6442b537182244752a6da885aa2be831c6d853a1635c2c8ea2cc4f88f2a21742ec6451723e28c6189f17e49cc685393a09b31ce709d5f48d0751f423cad13d23e26c3d92b1ae2155312210a9ba225640f75042cce715e47cd296d07741c6d8812ea13a4b4269b10f21f4b48ca91a5d4408822146a455c568cf504399b53626643c87d102214591823a8608a091a6143c8a90fa204cc99d74441cc0b1a056b229e9370c7274b4846a8e08d0b55331a245110ad6e441d5976413a6389d1d6334678d71b6578930188ad5cc6108f15ec089e9ce13a4ac99a3e03113aa0b8a4b41041765791f1ce5f4cc89d23436db504135d950458c70ae36ca9882136398cd10623cc096915a348c88f21172749199111a4f4b488f30442db906396b2fa54d910d235c6785b8f251cd481648d35251c4e91e8882b51f56416e2ec668b35047d08b2142749109d18e13a31c412ba5a4ba8a08eb2ea4ac609b94f4429592229b8eae082223ac838ad17d22c73875a3e4e9170b2c8869018e88941644ac97104122c216889415f41c8a08d22de25ca792710a33c1051f22e39c1c85166450473873a22c584b4c71f49d0b23225681049728e3ac6086b2e64ac8391709d15e6d8758d72b46447d0c71b641c73936a987b8523a863a6e1741d46d9222de548ca902088444491221442e89f0fa47cab))
(br 58
(br 102
(k 6 13 0x30c5d8db0db45c8f92b1661b68988b95a0bb47cd311f26eac86192719e2b54108d15a85873895a161b641d231022dc598578b316e5e495a7a504c7)
(k 9 24 0x5746792305988135cbb14b4dc34c34c4b9ae504ab88b16e8988f8cf41c45c9b90a06135c858c320e5188395e17616e699d61072a2678999a64dc9e9ee1a623c53873113204348698922544f86b90b28c34c8b08faa65c42356f3dc4dd070b73ac1c4af0c41dc8f821696a3e4cc9e9761aeb986b96e1664f5570bb085ade5f442a6644d4118710b22e22e598a335ce716f28239d430a18db42c8996b25a55d2b20e5bc4f8e72d650c3f94b4cc5d92715744c41d1f16615744ca189ea3e28d0b11727a6d88f94711652c3d8db16628cb58b72a641d2b30c22650cd72569b830ce7095aae6d93748c42c2dca399e4dd1109199e41c6188b9b6578839172fa4aca089f0ee2cc3dd0b2224dceb0971111846191324e41c2cd1f0611dc288458e9204524444db13d3ac9396e16633c6b84f22636c4090b1864985b923216738958db2164f84783d8d2292ad88107d2dcb88a49d22225e47492639cbb05b0ae13c248209ce5644192d23e12b24c8f8e727a5d873a4e25a6d859a2227c838e221639c4dd231264443c94606ba4e3889192b1b61589b1d61e4af31c9d1411330773ac898db16f3dc9d0f748c2de8b90216f274749ce1ce48c959761ce9685046925a2044b5474f441caf1a947c36c1ce45d6f3ac958af24651c518b31a68889691f29612ea488f899986738999ee2929584f51344457857a4613d2049192d22269841c9d2ba15e5d83d3ac34c24d4125a2bc12cb30af48c5d8999162dc47c8911723e2ed7911f2462ec9e90225644d1112d0d239c8893a398db54c2ae6b8eb2d21332d63b94f39c3dc8925a292ac891ab634c2751f11f2b6888a08a09ce9e85f4892b62cc759b913a2663ad972b2222a793d07741d7917d22250c8392311234c959b5205370579ee25c398a70f751c8985bd1747c15e1cd4127a95859a4e0ee47ce704f15f1ccc78e729e4449692748c1f4db31cc1))
(br 86
(k 8 34 0x890a332c918449d62ec7b8e90621962c8cf0539963ac7b8bb19a30c678ee02408b274518f717e3342119e164269371844886595316e548a48d223d7d2141e80cf2a455afa0943b88b2e25644890a1c46098d2f20c41e85909a0a808249c7b87b2a66b8cf0d611c4793f42c5184e9964dc30d070320c57d0223a42c92319a4283d1a66344490227e2346794f26e4b4a194719634d1127a033c5f16e22e8386b92a11735c9390b0d723e41d6f56435cf71d622e618c10b720e3dc67a464e875a2222dc509a102a895331a22242ca9a7a228a88a9030d490824093a10a4780901864093abe82a1a4228b327a1a82d)
(br 46
(k 5 12 0x20541224918a9304be84d12322e42c6d907182bc8612a20b4248cd)
(br 34
(k 8 24 0x41c8b854c9b95b1d2a092b32c408c30cb48c8f9110c33ac32c62cc31d67393a19e7b8bf044cd70b74ad411ee998c30af39c32d231333ac9d05793a39cc71a62fc1ee408959126088bab619516e8ba3e0cb2464e8d718634c5f891982bc891aa2444950570c70be544ab1061ae618db19e34cbc8bf42c22e52454d1f26e2bc35ce71d619e918714810811accb22225a47c758f716f39c9194153420cc3274bb044c1965b8a195e8bb2a3ac88865a164e8888ab47c09f2dc4093a5bca38f730a3ac8f96915e30c18911534698bf4f41b6549670b21c4248813325449b8d317e31c448c131a4f48d)
(br 22
(k 0 0 0x0)
(br 70
(k 5 17 0x18641c7b8e70c223e6786d8c32bc2ed3705724422cbf1662242a24299a63469869a7a102638c1)
(br 166
(k 8 22 0x32a20e2eca79231ee176679111ce29c5bcb715e2b6a4873a8619651c578c347c9d17e244304304288696d4698c31026642661228996732c5995b29647c408198c742c44d4708116e7b8a190748c31c919d6204d724e31ca59852b64447592321647c4d834a7a20cc305b8e722248c578eb30c410713049d2541ae15e67885a8e48c32c831412ec30c6b91f22642c5d8db4cc6a48599924ea493a2fc48afa0d495266442c812921ae388cb1813327041c9492549d0b23a43508513d31c9f88f16e29d1f39c5795b2964cc9187d29244c69891a0e3041a8db19e2eccd)
(br 62
(k 0 0 0x0)
(br 102
(k 5 16 0x4f92b254698549790543f80d06a0f4692a2858c117633c6d87111213595)
(k 9 30 0x54c41d47266bc92b06bb6a5580902abe8a98bb16e2ac573a20bb5e4839131d606f13ebe8872fc5b8ab3a29b8690512541458d27a1960439962dc690c21dd172dc49224d704920c7b90b0492ec2ec8f8c61b63c8930d727c38afa2a404a2bc4f9ae444a488308932cca8a216e4a90a02bd0723e44c88afa2890b19629c4187712e0840e99e17619e26c5385d85395209e8b87395e24cd70d70ed7d0ee2542ec8310432cb58910e25643792321614822c9513e034128db1761044789b2f229210826cd7256254858ab24613e888388525c435c83af216e3384d9763482892220e0482bc6b11e1447930c08430a3492b0db0db2accb20ebe85d88911f51c5106793e9b89510706ba0e44c888f75f48f8998f620e739370cb2542146d93e5b89585f50b11633c918e722e62ca18bea262fa838348c2116558952144885ba7a61b8a1372ec6d92b20e3ac3c8cb1ce1845386b1861dc4d05487102a52b0f65d8cb1462dc3c85d986288770c2254851221a8b32744f4c113705daf24fc5e4eb20e26e65855a16266615491474ad7d12a19e2dc4ac8909a20e2e642ccb22650ca792b0cce896712a2cd5313730424c6127a544cc84907107110b24645c89afa2ac7585b9b61b64b88990b1d64ac6d88327c4a8be8254151c4479860cf44c9189729e19c758a3a569b90a0952220a92309545ca79730952dc5d88909515621c3d8cf13e2ec771ce10a548859b6186268538c3094cb0531d63dc419660ee4f4c127410abc98d2a6124269510e21e87221613a0ce3893d16e0d41887313e20c2c8d2544c7032d230538a38db2660e87113e1449f8e742c4acf719e2dc9b82eccb48c51d075f433c9b12a246148a48cf2fe39cab91f1964fc839370bb48c4d1230342cc2dc5dafa1c4d488313653d170bb06b8eebe8b70e726c4a85d89653c29d2b08548c5f4a4996244598c106731c4186a2fa36d112746053d0b222481))))))))))))
(br 82
(br 194
(br 190
(k 8 26 0x6791b14e55c938639d626e7b91707f26e9489daba13b2ee139271632ac3f89d8a626c5f97353458d2314b52420ca4a1626e04199e25c6398b22e5dc4993729219e698f715e27d3b0fe8f92311f44c5c5672ec1068f91b2ae52c9b93f56c27d071570e90eb224aca76524225270f74a48383ad0b20e9f9712b454441ca8937164b489d3240d32d6a493f42c8d8e922641c9b8f72966249199315a2bc3d9ad3361dc7b989252214668b72ae13e9f94b47c7491b20e4dd512ce5dc20e9490b1ee3a55d13b5c52b)
(br 158
(k 9 30 0xe727618e2fc4a93e19c3094b16614c4b8bf1764dc2fcab1067589b922156668ad0ab2dc1769da36236bba3e2764dcd31432562b658c4195f29e1768f87715e6b4a8a7665457d4d1ce7b84ed372d257cb38a72ae4fca698712252c4f8ad2b64a4698cb33c1067385932a50c4894d15a4ad2704b49f3dcdb061d37444c89692f236c31cafa5a89847d5f41c4dc948479d62741ce5d98e2928d8949062fe46cb792236c1086a57f0ba55d95075abe4dc39d4b30e56ca18db2e65a4451131d636c738f68b88f9270a91a6658cd28655c9f8a1a2e17e758659b63dc47ce70bf2fe2ce5d8cd69c2ec739172ee4ecad9570bb32c2fcad27e8d82fc8311625c8f03b8932fc5388f13e2aca58e72cc27e94a5624e0e649c9d9812ba59d630a94b44ad7f1ce24e4acae9492f223da712e23eb99b517613f62cb304ad1f19c4a979112558d3ab646cc70b31561769694925622e8d9512750b0a884a47915f545110e7604544c0a962529b92d1644887f156274c9)
(k 9 26 0x3aa624af96b2b653c939172c61370bb3dc8994922464804ac488916650cd0a6e2e6898c49d2525515745245da221d241d8d0e9286b88a18a191e5248da1612e9d94331613e639730e74dcc8949544b19a53022a4b591724e8f85244f96326e2de4ecc6963224b597119288ad209db0229e8890b2ba66442912ac8ae88dac62ba2867b91f1755446995714e524da9950e7444b4a6e2b2c69992e2bc93f13a0e70e72368f91308352d3b14b27ccc8c72be1566252313b0c727c91a7e41c2ec5f94913e33469857c69a3e638bf9129781849190706daa29799929ed49d93254d19305b9d6ae90b08f8b9a96a693711223ea191b4bc33d3f322246bc88395a2ce9d89784490725e59d3703142cc8885a22a88db2d2948a683b93e55c0a734cb38f75342b8b715e4499118e4fc2b66385d9568987b8b18bb18e8fa8604ed6f68489322ba81c49d92f2757111f2444a46395b27e55cb3894a9e50ccc8db1ce2444bd892e22c894a6e1a65686ac3b8a3176d494d1ce64c458b719e36d490d4a5264a5a0166a7a5e949a10c5a76445512ae12f3ad4907ba6e4bc89296276899271962526d8184f729e57cc59271d6a1aba2b64e8979d22268d9072e247d2b)))
(br 186
(br 158
(k 9 23 0x43a9e325173ac5d96319e1a6ad8bf15b36c3dd4313713745ca194f4cc2769b9561762fc5997962417633c4789b2e64dd4146c27c5d96332c1d69d94719e2fc32cbb47c2364cca0a7633c658b49a623651cbf8a72b66d95f5342ec5bd1f2662ac8da221b69385d95316e1a66794d13b51c9395702ed41184a795f19e5e44f8b714122c9b96f18b4ecf70c71d68f8bb9370eb31cb79534451311b0bb54c4b5412e657cab8db11b324519470c923c538eb0c93dc2ec2eccf14e34cb314f2665acb194714e24cbb95f25a3dcbf0cf1969388fa220eb47c57c8f8bf1764982a58b0a919c47cbb1922d92714717e1d68f8c924e3b8c399656cc742c68450c244af1162dc58ccb2cea091f41c17e5d842c73126638a392a106c191710b236a9855a860bb31c5186f29e59c478e914e9d8a193727c4ec459676cc31c42d47126c3853cbb1d42365f95e13e2ecb70888ca648858c918e5985f85bac625c409871174dc64a6630e2dc2dc9518e2ac538bb32ce7)
(k 9 28 0xbb2ac47866db9324ae97926e51c2c8950730c44dd492221f4408225c407a53cb99c136a64448a3e15e8388396e36c2b4c90f719e36c6993723641c408b744c75016af223e5e5510924b4da88f9496443287d1b92b240848855af22dc638650fa205070aeaf232c1287d1c4390888979331962fcd692e65420c3e8cb01c98e32ca98911632cc655641289782d1ce41c538cb574655695e4b88c929a4b47909b81caf26555101caf20623caba2b41cc2517d5a4c897129a20e6483a8e24b5a909b8be02f9cea38c9a1666c39d6335adc81515919e5b9d532a6a41f5672a45447391f0b26442a41fd492229790b282638592b622c409132ec6988594e0bc976638ea0b2b8831c3297623c15147ca097f2e27397e558bc94911656855cf70739765c51f23614e31c969414dcb311f1ee5b8c907397644c2051710b2b4b88c932c1464891303597629ca09370ab32c650bb14631c3a8b226e69847a8e0ea4d9711922165689b9ee678a090b3522e22c9b60489526791f10222c648a71ee1d447cb709331d0708994f2de33c7ba82574711844dcca9892fa48c9d97131a5a4a69411a90bb0626a49128225c4ed49544409d223e2fa9b89b89994307392351c8ba6e28e8890b14716e524bfa3e2be4584595a2be3ac9195b21650c97ac6ac9691115457933214926ea8923276694b38ad2c62a4c09072bad499529a504da853d63122714bc8bb27650cca91164458c23d413a4196d496f2a64448391f1b642ca68a39431964ecbf881216754569672fa46cdaa6628e939c13224bcb49516845e49ba264b451c2d2564eb2a617e8d875a6617646ccf24e2fa8391347cda864d595e4204d31b623e7b8e963489))
(br 150
(k 6 23 0x5fd2b16308bb0e4ad6723e9e95b0e762c47dc529e5a5813325c44ad531162a42cb2a2d2c089eaae52c4895b29e63456949644c48d0ab232a565371912d2898b8baa302e08a4b521331854d)
(br 190
(k 8 28 0x45c298919b3544938db2d226e51d29123252998acace0891fc9ba0e24674847d075c4858ab91f1962ec2c9712665a513032c32d372148598d3725e4e92664fc8f9296a4a69811a915a48cb995d10b2464cc6988f9d63dc6d97351c4ece90cb8eb17e34d4924636c7b9331365ccaeb1a1494dd5904cd492ce49c7b9295e48f8e917f32c63a0e034d0b2e651cc09271b6638e916e4dc8d907266a4a564cc7585915a2cd372e649c658d31b63dc859b33523a4ad899a461972e6a49374ec47c758f74ac565292ec648bc91f5c447c28ed49124a4918711925c499a9a09bababcb6a2b232c9f9b525663ca693b44da50858679132744488391e3064acab504b59a118f5448f8a8a525e591)
(br 158
(br 173
(k 4 6 0x1475245bd4d25246c8911b52474ad26444ad89)
(br 160
(k 7 18 0x1d4c8aae124b98679968b8c726e33c24cf720e1d6578db6041d63892222e15e3f8ab2ec0854d1920cf55c2bceb20e34c5d8b220e45c7b94715d2bcd488bb82302d78bbabe62d8d0858af10645c9390712a10665808d634cd8119262ce703a8db1965744e811604309a9316244afb12122a8833c63cbf574ec9d118e0931c4b38af604668e90752ec51c4f8bb39c1845d99636ad88659571264ac59d471ce31da90cf0ea6486495754431)
(br 210
(k 9 25 0xc705fa8e44c27d371ac59d1b0832ac4ed2905a46722654c39c4f95320c88a8e20e578389968f85b8a48d31b642c38a8e3a8d08b5b02ca90b1ce5bcb99132a6a3859152444c39951ee31c418b70ea39c4f95351c524a90b2236c3b1a47829d812cc302c39d20b4a92d08f70b21c4ad1696445a4c8b12292488a9847d291af604488a729659c23e6989124e29ca58cf1ee36c899876846046686695e33c93065216738a9b2a0b747c31cd31224dc898cf445471b928e28e57c9b9531532bc7394b684c48a5b2a1a6254538af25231cd993744454c31d5f61d7f067a3628ea98af8c72365fd0b1135a436d292ad791172ce2cc51d4f1ee4ec33c638d33264cd1f19644c2368b8b4a769b83a885956204659676544a4d09930710652ad696e4e4873894a9e44cca86d94d2a6525732ced98a491729ec883f9371b92ad890a9a3e64cbd98922649c5256f14f1d647cc48f72f242c89ad2164748a9ace6458d085af23ac898858d318e8f98d10231a54d4d4443dc89844c99877152bc9b932264cca98d29a8f85913b3a42acb4b1232cb3abe5d9161fc6d8b31ee15a518c70a2534418af0922044f85f8ab13e1245cd4d0f72b58105fa8eca8bc863a8e3c8409472442fc888cb15a39d6f0af15a1a6a38a30ad1856908d9b62362046394742c31ce70b224445d531695bc39d371931730b231d7919636d5f0c759c7b97614d2ace90c46247b9070bca8e739132e632c14e94afe196ca88b8e71a688846cbb14e4a42cd531291ac4787b0893a4488a3956858a49071962bc4889bb5a1643897f117444ad5742ba41c2d657d4d2a664494b0e2c9c13921fcdc9671222acb499231a3ac1c4575293025256922646cca8a4a2241d2b)
(k 8 31 0x15360432d1b1b6a58c707395d2d659d8161cc59b135222205942d8763432ea58a3a8644c579123dc839275744f81eaa64acbf8911922bec6873b826a452d5106a05418b421d234e8898b2a66d4a689d0fe2ad8910b6e422259d4b1c454c9f91f11e5bcbb862cd79a742d5f64419a8f9572a632c698db1ee0bb604a9a162449f9131921116855d372342c89895cc03d2ba50d73192164658cf24e256c391b604dc9a931241cc8a5211e2965998b3525bcb391b252254748a5a8e8b88b90735239cc595719662445ce923e445370a38fe22e24ea596315646cb39074a42c675a222a658d0b2a2156738a987f57d79))))
(k 7 27 0x32c678bb31c6d8a99ce1125593322e41c47c8f52489897b6a664644e90a692f30e5cc5694b37244454a924cc9f97f1924ac899993125c4daa363429b8a6ab220e1470b537196524858e95e42bcb7a5634c6591122e49c55a86544738a89d228648c9798b1513a473a8218e14e2dc75192545070c733c2254729a29ac69790894dc8f8813325659515d4a44cc9d))))))
(br 186
(br 168
(k 7 24 0x9b85fa7a324bc9071d21042c84ec610c48f84791627c7503a9a635cd088b1d655d1b02168f852164752b251ca9957204a483dd4926e41c6b89d9d248ca0afa166578cb2b43e846c498af26e39c838c316d444c92442fcab0f20eb52489042da94f4c7)
(br 74
(k 8 28 0x63432c2f8639474ecb388b0f62cc5f8ca635412165b4d299b1ce61c918e93426a4448396d447c870bf24439c6391a5c45695227c3a85784f461234d30d36640e63a86130c0b71d4a49a632c4890205391f27624d59065504e888124e24eda95d1d43dda11520c8a8231c245a10972ba888ea11e288c4991282b782c90229aa486a4a49023265184b96e2e8998d0a16282b798949c5485f8c31d624c639a1312444549d12353d0f7051a162bc444a71ee639230cb2469b8a90812b4a08a0b3a4498209e91128e5c4b492f28262cc6ba24cc9b8713726a4c113d2047486133a5e595)
(k 9 31 0xa709350c8944ca48339ce1eea79730fe24ccd87d1d65da6e20c34c8591335c6189b8a72dc368a7853a7a5e4448d71a651827d3718611e3b92e11228c8d02ec891223a4a48d32f224c4b88f0da9b9412e230c468e636c45c6d95e22c36c7b87588f8f711a5d9110f748c2ec7d16e34c8989e9ae9b8a7ae229e8596609f22e34cbb1ce36c39cd70db2bc2bd070bb22c2047d09317644c5784b8af26e35c6187d1ce4796e13d1b62bcf71ae48c9391720eb9839c6b86b92e5d8c30e75cc3e90710734d1f07d11e36c2eca308b2bcb887393e12225c93186598598598db1ae4783e94620423d7342d53083a9244c4093b24e6a4ae9a15f43124453d286684b895d2b2044ec87596f1ce5b4e91ee27aa488d2f21a451caf035c7312e5396f24e48c898db1ce1d65789e94612e42c51a5a4498e0812ec5789b16613e1a65d8872265049389709f1332049398f10b51c978a312e6b8598bb3ac35d0708f20e5792354c0d745c9d8b313648c89aa65b829c8f90b26651ceb1ae61844cb327a2a64f48124e1c45251f0d21864f89715e6789d83d9d63dc978bca462ba839ad069af2ac88989f35ca484f8b3292a0a6e13328e18650499a1648cdab1a57457513342292d49375f4ad0408af0579d633ca186923cad2b241c3c87d04790754c9101ee9e8b2568791361f4e08a392239d37033cad2cc410ad5f408f0733acb3186166738294f4838db0cf22cac91a11306d8eb4f51724e27a8591a35c6454320e27a3c92325e5c43056902c9913dc83a826d4ac87d2da4b4c73240bea165d93714656867a2624c979110cf2bc25c5b9d631c6d8e70cf08d325070fa07d6449110747d1b)))
(br 194
(br 22
(k 0 0 0x0)
(br 86
(k 9 40 0xd72747588593e30cdc9b1312644256a48e92044ec9bb4223e35d692e26d44dd7904fa16a8844c9d26e3a44eda133c56c67893a16ae8d49c123625c5fa163a4b388b24613cb491105b45c9b882644368250e23ac2a9790621644895d05413f2762dc9b93a2f275883222a48891a427d0713f1762a295a5217e4dc4dccf3dc16452d1f2a264afa4294325e11f2263ac1d2d097d42cb188fa562b2b49892e23248892313f56c2924ea0e6d44dc9197d10b44551095a9245c488310b25a4129112b22a4151072a250ca78cf4a44a4a889d25e25e6b89496e33cf7214aeada4b49e827cab10213b2568596922e4bc88963524b894f2ba14946da12864b445ca488da1653c969ae23e839b509d5e43348d92a05f916254ab159204f7042cab62c7ba7a09d0b5a562da97943524ae91329e2ba9d89312d48c1290a444da84e84eafa48c8992d19e4498d2f2276b48c4a7a5c56f0ae93b11f4b44536a5a4449130d26244a88da7a5c4ac8969712b24f49d04bd49114349072f2d691e1d6085114758d345c969070d712a7b866a7a9b8c9027c5482fa8584922ea48472864bc3a5a13125c49685651f30e5c4b493725a45c8990732c81246429910522869e8250da09235c71274ae9b50955e4c68c11920c44885905441c428cf1ee24cac91104548c9d94b09594b1149d95942c4dc41d6d3524adad0cb4b52917d1793dc7590b2263a4a191f25a092a48250a3054489710114349962fa618cf2463dc4a90a3249d12906f2747b8b74f4598aa19a2a4408c1065a92be9232e217d4a4c497725e524488b3182334698cf5646492d195c5)
(br 100
(k 5 15 0x3adc12964ec65923216ac92b14d574d8835aa88224bc8b9113324a5912e25a4969a9)
(br 46
(k 7 30 0x4a48985192a084268612f26349b84a8859114f4a592309a184948bb4ac4ad7d0b98812ec8990756420c552e241c932163dc6392f0e229aac8bb19e36c888c33321243c84a9020942684293d1b62048891214e2a9710c12225e424a9245cbe9ae16e524b8ad211f4a46ba5a19658c6b8d30aa1845d8c324466951)
(k 9 28 0x4796e7397e7592323612629d0b1295741c84d22636cbb137704448a72ecad94f1b646c899070cabf8b183583b97e8f97d2266248312d6447488fa9223e2463a48901429247c8d92f224969894ac0ab4ac9bafad484fd4d352605b5042d7d24619eae92d36a5b497b5241ca19590a21a5a10979b5534d715d216bc88104786916e4f8792361ac74811082054308be95222c41c949b625e50c519ae33e1a47b92f4ac22ce09792b26444189f30c2bc5b8db1ee1b622c9486ba5a5f49b83b9965d82eca90a92dc32c499232ce459791b6678154cb1764f84ac7110626c5384d9766184220415e9d8831ae49c9f9691d22d2968859514ac535132f219e47d4913b4dc5ac32cd711e52c29265a765e47490726ebe85acc19731ee2bd1f0bb4b46190725623ebe9794a5a927423e0c58e24bc41a9a5a45f55928636cbb18626c1c54f0712bc5bd2b16e02ac88a6aa24e9a10b23a4bc9075c41ce36c6b92b13f2fd7d0ab5349119a27a2165e4b49290621d2aeb521a4549590a204385798635c9d04f9862bccb246574408918738ac996c98b48eb2ba9d8348812b26195618e3f8918c3196574579161527b8d30892163dcbf2221492f25a49193a564b77144f4715291a62fc8b8b725e48c8895d2d2545a909d88594913a4f8af1522dc2bd1f0cee2982228229792b23dcb68ac8454a4a88b22f25749108592320e46c6b33413aa8ae21522dc50c42c889431ee609ae18442d2f2a22164bc42ca491b1734bca591335c9d0e729650ca495125e3dc89a7e18e216b9a7612f275710a8a1605f3265451f27e25e748b724eaf8c590b4ec24ed4a962162c8558c744c52d0714b5c49f0e708911e4f99a12f1864e8d717e5642aca927a44ca89111a64892353495)))))
(br 102
(k 7 18 0x10714e08339c63cd30e23a488893322ae8cb1a65049f95f2a21153d0ea2364195942c14e0624450b1669e8d325e48d4d0c744c409330d0894b02a695f1024dc9589eaa2674b495947ccc84789fad24ccb995f2b252ca092325e4dc42ca894b28257c9f9372268d822a2e1ce408b189594e565071515c56d)
(k 9 30 0x12610b24cd728e224428b30d74dcce827ac4863a26a6b6a7446d4910a9b22684ab9b54ac08da7a6b9432d63dc918eb18e64cb387ba566d5291d2744ceb0220eac9710a38a98a3a36bc8eb0bc99645c3a93e196838f70bc96e5bcb58a91d68986b966244518b71962f2499ae046b59910e22a67588310224451d1122641cc3216081382112127505c11a48f851d732d6c0b1aa68888c320e2bc9b9411122dd514f4196c09114acb89692b26747481125b9ae6a44f8510758af32c4acf71712de63497929216144a18c310231cd71061964449b9461ae32c8b9111d6156418c21963985b95127a31c85b521021e45b8c30c220c7b86725c4506924459851873911246558a596e214858530825c43b8558b7216958619d611f24656432d110e42889308239cb31d213e578f70d731c0d26b92b1d6144489912163dc13c6b98e5cc35d0710a0523383494e104418489d22cd6f0541d62a634a964dc7b8c712e1dcb78af2d2296a884ba22564750b726e4f46392f16648c7582bd414ac7b952b693a0bf13705446a5224432d0b019caf4a46589316e638e93525355d14d14116d6a41cd6f06ba52bc8b691f1ce13abc96f13c0c54717928e2448b8d7362504a6a962dc4b8a94f4c48bcad2216ac88914d3a4c88104388739d632c5381c8b26253d1d23a2a1889322ae8574a591322e9e95f1932ba52cb7a1649c9192f26623eb4894ab223e4f4d4a9a27a4885a4d74dc574949a93322049b9692b2274a6a8e888b384f494aba2de24c53923296b6862624ac88913a6450709b9121d67b8a726642c8991f13ace8cc95d5c4dc98229a5741649e865b523a451d790c4448aeb3a13629c9194d266504a38ee27a4a4971296e4d3)))))))))),
(br 121
(br 139
(k 9 30 0x2666184cd592963f8618d22529084f9212fc5a46109508f26493a92256538809a21292864cc9597530caa816a7a14e4c836aca12e43c8d0ee1864f81c95a2949d0b713e4045394312e3448f83c97e2642c880a925742fd2325649cb309d023d7b25c9589fa9653c4851b2ba43cc30ba5245f97227a3a88da522744b96a1c44087511a294508ad1325bc8785914e17e5c88b1ae49846cbf2ee23c4089911a2b4509271160fe6b9b608f23e4ac47c9f92e4cc4cca723643cc312b1ce2cc9f1b649d3511206b22c23c6192e1272dc731ce12e4f83908b15a538a50f212e124a788b30e54cad89f2cc0d656a6626a8799612b4a4aa9432922942929497e1b45c877133292688538b922c2d4db214584a49223240f6568bf1152925c4908891234f4aa91a2ee4c8468ad24415c9508d2944a48daca1924544c889236738234c913220c8f8e714ab789383f8894a4a4aa616623c9d09527c47c528c92dc21c5b8649b65083c8a71321244589f13a5a83f87b2364f4aa94909d14e8089ea5632c4f89491626a879862b22ba599725782649593546c1665395515547c2d51516f274b90b3324b484f49f972ac94313d2562e493881372614275652ba32422d5913d4ccb4aa61434d5991211ae5d4b89690fe5bca785c8755548d89d5f44f423649a66a49820ad8af2fc3ea9232cce91513a40426645a862845b8a70d152c478b329e21ca3890890a8e4cc8da4e36c57c22c609722be485532b252c304c92462b653c5b8891ce22ce098b46c46c99a9208f48c4e8b928657caa9595853d16f1211335f4a597216f224cb1b627aa49991695845f84f55b46c39cc94d423c5c9430af30ca58524bf13a5986d0b332450823d4b4f411e3d86b30e5fc5a85fb125a4a185f8872cc649b60bf5f51f4a4bb)
(br 135
(k 7 20 0x18213a1352751f27249c9f28e5bcad94b1a21469c9352b22249192715e304344cb2748a95117e56ca71591512624d53f20413927c49a3e49c9184fa6a5c824c68a3e8d853a9226211f34c29c9d0ea59444943192688b529a5448a92742c28e47c91931344bb)
(br 115
(k 8 29 0x27e4aa3e284ad94b28653c41826c9d2ac23c8fa6a29c484998830322842493925c1c55909594e5749f88711a50ca788113620c368f216422c9912b2b4a48b90ee13327c2562a68fa6652c9fa4221c3c88d92a12b1fc9989d1726185bab62a6a789089750cc109a93329290a4e11e30430ca7172578a789b28c254908a71124d42b42551b3045289a94624229c518ad22a23c9a9861465088d9221824b9ae2362669484f8ab14a29d1f11b2b45789ea4642c28cb91325f85bd3312727c458ad27e14e53ca193115a0a42c8792924a8bf14a6589e99219614e4a49c97f2f658c3e9492aa25cae95724e5cc4ccb491632c6191b484ad89b21648ca58a32ec4fc4a51f11549c958951ae2ac6584c89724e4e89f851a7a4a4b50a32fc274275530a34a45a8bb28624e8f9572568585793f30cb3)
(br 107
(k 8 25 0x2dc518bf1924ecb989596a949552be16a8f8958aaa7e9e82bc69a5628cab0be93eb084a8c10ab4ac65a4e18213e69a1624e4785cd1f0c92522dc698b51862652b29240485a3611eba89491f5642fa5a93322a1d4ae847c349a625c578cb1865bc5194e1331fd5311e16a51c9a9492ba4cd1b089305211494053f29a5444053b2b21469e88da9e1949c94326a4849585194e3024e44ba3e23647c8112642c2922fa3fa3645453982292aa95f1565985a929099a2a2528088f2ba2fc4886b1661843e9922642bcad064a66498b193315e538948a732cdb)
(br 143
(k 9 29 0x27c6993b2665f427c27cd34a430c790b21b4449530ee13d5dc6195309f2ecb91222a6528b348409f34c3a8931122445284f97651c40a429a91b04798618690a7e49c0bb1124e87f12613e5a88d484509711324fc23d6705388589f246558972f69e846afa6649f9a60ce1d49392107f27c7903cafa5983caa646cd10568b51221f4408894844c8790c312e24c4ccd3246264b906b4fc29ca99661662e91b3040ee698c10aa93d3324ccbe868ade698b312219934cc110a5398324e4fc8da5604b93e304a988f2c614e9991b30c9504f4a792127c45ad642c25d3f0fe60c4f57b2b64ac2d45da4e06d2ed530ba9764791b2464381e49face23caa8891065d42549c88d15a16449875092294488894844e53d09d2364e49e9271765995f0bb2e430cd32465785985995f4f46899213a5e4508891322424a87514a534b2851cb92da534ba8891324c45553d2ca5659508b0ad14e908ab1761869e92b2be595350698d62725a9a215b12a4ac9d8670fe49c9c93a29c689661766542ec959864f82551b0954ac9a8d1176a7868887324b704a45b88f254aa8991822d82cc9e96a2bc2bc750d227a6490146c358a717214e4f8ab13f42c5d45d4b32ec2ec2d51b0932e4d115b2422bc9f8c323654c4fd0b34cbf)
(k 8 29 0xa584f95a2648d88d9b6244399472aa4f425499a2a13e4cca50b3324216988b53449a9392422ee4cc6d851a9e564398bb9a291821d0b24627cc109f2e4509b657cba97327e59c36d2110a24432c971065bc4c8599820bb2ac9f0b354c42d2b0cb1cc15e1ac4b93b2aa51ca195327e5d4909962ec9d0c946c32c8104f8c12745785595a404528a1254166538810de2845689923c2365989711e1f4998950e6204908ab13e2eca30b493953caa9472424ac196a392961c2c8a5135252448ad2ba524428af14625c508a39322526486d9761668096e1493048088f2865a84f88f04094e5997214e4044691b2a64c4558bb0a72cc62d0b12e1766594334527))))))
(br 115
(br 99
(k 9 38 0x4fcae90f30c9a93124e14a49c6093119222e8f9472720b732ca9a1ea5830c5a8af50c4f92a09d22e2d54348417698aea22e29687a5e1dc1862ec5995115e2d54326c30d670274cf202484a38b523e2ec9e82314a49d4358c304bf0b308707b10e1ccb707a67c3b8871ac6087f20236e5a8509766184a85d926af84e8b320c284c9071234284408932944485c96945d1f14b25eae8a5b2622e57c9e9475ec1fc9b11f27c579570934fc14a2844e87f12607a5a8248b32ec4488313e8f95d1362bc8b0a58369668f85d94a186b38af13ea781162dc6b1726184318259c578a513e14930c931172244a8830ee8785999622a40427cbb15e93a56021a0222ca398633c658bb1bc25e2e50f28c0d22421eca69470ee20c2993d0fe618b52ae27c5295f15e958959022d6978619511422fcb38a51962bd432f25646088f912524ae9561922529590f2625ac16aaf85a97e5d85f8de1764585ad3d11e5ccb0a2a0a65585c8418b692b2ec3c91611422c6127e8f88b88f97651c978c61764f45c9652c25dca694922e4c4ab86f1424fca588f91e2bc52d1514326c4c5751854bc52d0f30c19243d1f17e50d6708a8bf26c9789712a2ac4188aa2e30c479675742eca31968d8ae88f93f2ccab9630791125a52b252079252808ab13612cb8955176136ab91511f46c26d4709b09b1e50f131252b185d8ab49c174a48652ce2741e4950ce4fcaa99d156304b89661294f45589b28e254a4a565a89894632d0b)
(br 89
(k 9 31 0x3c921146304ba9152a61aa12a6790112911a274bb07b24c485ab0bb2facd85caba55c49d2f06791f1825a89312e19e2549d17e5585d8be93550ca693d14655cc595d262584a4ad617635d531271354bca4ab624253ccb09515613a25575093a9e9095927a4581cc7b12eb38c9594ad96b2c21e4609152da4c49e94d2a2564ae8a72be66ca796727223ea993552d3308b09093a9389e9211822b447cb91214a4bb1272442ed5d12a13d274b50c11aab3890aae4bd2b1012565c41e95b2d261caa8b51ae2b4458592723244792930c2dc648bf19e2443553304ea4e6098b2a6584274cb14b28c4d92f4fc3042ed4b19e12a2563c93a58c5f92f14b2566186196a09d15a6792b09532ca98bf1aa2446085914926432c971723244f43251f2962fcbb4cd1701e5172a616a608c91222642646193a0a12ecb906b1aa4a43da5e9984ccc6a7a2b6978aea42958619332d69f89b12b2a6aa8a1ad223caf06195e15e53c9595515a18461c81040a522564a96a3244c8b91221224e84eae24bd3f0578d632e5194f54c2d44acae95e4985f8d512b4a55b04c8c925e56cc89a9332564ab927454c108094f2524c55313a8f82748086a8732fc6595754ca5a662562bc5f8c113a5d4ac8a32ec04e9e93f2ae2baa792b1762a6b88aea2a2ba4897d2b2182aaa4227e4cc95894ada22a5855507316a2ec56caf1aa1029492b4f51748c2745846a8951822fc64a7e2a25d89f94f4ccab85353f24647c9895d5d448ca58c113e574418d71764cd5913129247c9184053f30248c8f94f4a44c4d759c13a94864a0247cbf9552466045da8614b4a4aa91f2ae4cc558d72a26048a8bb4f42e464ae209d32c6094f1155c45d9730e652ca892912735c13a9f95f16abf8aea8616b4cc4cca359c22c5daae2961829f94347d5304aace2ec3548b4ad0b)
(br 139
(k 8 21 0x252564a48790e62fc64899847a362fc6b86b87f4fc50c99a1e2369096a0672d49704d2362144d8972525c83d88b0ad46c770a4a1e0d6484429632562e53311e16c9f89b0ee5398610e1cc9d2668795a4a895a7a1b42e85924e0d2458d51922fc3c92111a294cb024c43a921e4aa92117e454b08cf1926592224222c2b45388b4ccab853a962524f4ba96324ebf99d142266808cea46296aa8a582748b4cd1f12353c2a6a595f29e2968fa5650cbb05f8a49768d9a332e50c5a8b913a33c50cc329e12959c4c94925e324448d71aa2e45da562863045389d11e244448b912e324318bb1ae499552bc50c4ccbb0fe23c5c84311611e4992b0e620c5a8af13658c9f)
(k 9 36 0x1822b24cca74ac730f28f98122a6186711620c3a889087ace5d4ac93d32c9d2ba4a88d0a713a4c83c88b2845f48509b24432cd511f33c648a517e13109b46c9527a5784f4c142c5c89f8cb12b1362bd0f27c16e65a4e022c9d30d2b14a23c3f8ad0ee27a609592924e49389117235c5f89f19e32c4f50b2ac13a2dccb25e26c5791b172236558930c347c8592e0f60c326626a2e8d547c5c8a72ba60c57499a1e57c5794f4ac5f84fa4e42cba9592ec142459492660bea58971361e4578b72864bc0291328f93d31227d2b0f225c57861a9226c950c335c478a724e2568581a4c32ecac89597233c5f96a0c32365a49484aa4e29c9c8c91762e53509d42ca304f84ad6b16a8f9562dc3c8999ae50cb78cf0c12fc2ec1f49f32c4683c85b9966a84e97223c19e458d50f223c5c94a0c125227cdb9472de5d94e0b52665d9260ae956938d50f24a4679592042ec4e53330c2d53f06089d17259d330e620c3b93f18623c5b8a71024b861a5e09fa529592a08b2ecaf14f2865189b03b92a32c2dcd50ea2fc418af14635cae84e9760d26085d9222945245909309530c5f8d712247c7908f8a32664e8a52d65743c90223e5c849860a3e32c4789b2522745b8b92251b48428c4495518b132958c90c132c28c91216242242949761763544c8da12b13928c4853f22cad9431365bc4c95e15e4acaa8a312b6244853921623e5d899332132b893a2e44f45da3658523))))
(br 133
(br 109
(k 8 28 0xd12561a4b18ad11224e0834a4b50e626c554688ad0b2598688f25c4ae9492cc2487110a22c4b8695844485a92f34c4899e27e55c979275bc34cbf13210e49c6885aa5e22c24a3607f17e2453f2a24bcb188b13246cab91e30e49d530bf24e1dc2481ac2992a21c6989309255caa87714e9588d19628c8088911e164c706396a23c404a72962b44c92326620cb094f236344c304b202554bc93d11225c4789592711625c9e93311254c9f2e61b4a1859132244418d12b626ca78ad166508468c315d22429cad1662644899211e49c49d2914e4aca197614f24e5a455d4330a4f4a9a5229c5f89b25614949cc71425842fca795314f27a524952862b43aa3623446c9111e164448a4850a524ac468569222ccac85091211e498a714331cbb08da92544aa8710b21e4a194f11e2ce678a10ea234448914bc55cc911b264d7)
(br 107
(k 8 25 0x12a12a9489d98125658c42869a661824ad270b32ec4cd592aa43d5310f4bc16a2fc4488fab2a9afa25ca892e5f8bb3064f43997728656443860a5e266ab92b133176948a9abe5542d2679562761ac999a65984bc73325490b392ab7893ac218227a0b2409790f21849596912e5549488d142599aa23c2625444d8b321e22ca69871262ba9d849859a5e9584aa4e47c2549e8794a4a713d0a54bcb791f2ac5d88790e23e5f880897a925a41e53d095236292978d224e3f89d88147c0d2a4a562ae4ac5ad4932a2aec39694a44f5430692ecb511b23e4bc428bf3241e42ac81147254b49152ae14e9583c9aa1641b52911a0ae5083c86925251d3d09791a6491f30cc7)
(br 105
(k 8 23 0x13143cb793327a5fc5992f2b62e25f853a969f85388fa1e11e5f8879722ec1e4b33444a42624fa1e55c4bcb35242d45989f047966bb859ab655ca393b112ae864ca595b22a2fc3a85395a9f891246574878891322ac5bd2f1726782fc9784f90f47c9e9a221eae9292a633d7308725e5249493d0932e4bb9474ac4046188b2ba2ec4195b2e651c2cc8125c3445999621e4fd310a35245c85ca2a5844585f0ee54c4394b27ab38b389ea7e27cae90f043aa29794d3324c421c9e8b352451d694ac4fcb195736e604b794b29a4549d95328e4784287511a1312d4a52fc14e19d6727a52cbc88f2d2564c313d12b59cb99014a443d1b09f2021a2a584fa5e1b42c8688ea13e6190f1934ac2565c8695c45fa3e2562949488732cc7)
(k 9 26 0x17e29cb992309753c6198328656413a6886094e2ec879a25ccc69012aa5346094722a50c558bb13a49cc70c71253109527e999510bf1762b4438972a230d1b0c74a42ce24e2394e4cc43cad0fa30c648ab28e2ed2b0c1053a7e46c5655d31d3d0518c730e4cca794e304488832e23245689f2362ec2c96614a14612929649d3f2e25996a26cb083c9aa43c428ab0a309f24e598ab0b32b49d09f09d43c8f8612de28cc09232966185846aa7eae8618b588b21e404d50792d43194e22458ca559c30c530c31dc14ab397223e47861a8613e2e49b129286518808b514a4f49d85593eae8528ea1674044a83c8ce2ac4d8a30b20951e4d513a5c45c96611626c3f8850a547cc931c2fa2b42150f27a9f8c924e166aea660ab2cc910a192f0ee6382544086d1cd1f1361f427c5a98656ca78bf19626427c9d09528c998911062b49709d18e544ac9232ae50cb890f27a47cbb05395b43c338891962ac598bf1632e422d4d13f4f457453d2720c29a3c8a1b1a4f4a49462d22b213e5c89b1e430883302575550b21592cca486919643c428892c62fc418ea0f249cbe9610b2554a68690bc92a9191f4042e4bb13116a2e4978a313ab88518459724c85191f1761543e9926899e0bf13a18ea39a24cd53))))
(br 135
(k 9 32 0x1271a23243d8b71264ecc195922a23c608c70cf2ea5d867a2e22e31ca19331323245aa960d126a224ad9391225743d86f22e678a710224c6493b29631c7923e4ac5c88725e13a21c978b71821fc5d97528e28c9f9670b922e2ec3f8b726c8086889529c50c6b9aa5446789d1725a46488d29a304519392ce28543136544a393f14e2ecc711723c4c54f131272544a7a2a0e222c5453b0b626cba8a31764f852c2b2a18d512e5fc4e85331d3f1ae59cb793547c0c94545db064bd2b0cf0cf29c9c8b715a5444c51519223c468c12566598625e22e998af27e49c8faa617613e618c70b53445b92f2a623cbf0791552ba9c8bf14a2b45a84ea2a2c29f891092164448c91722ec3446929a91822a6589aa864bc5d832d1512f29c5da561764ed1f27c5c859c7911a1a45b9531822945c8892a25d4455390cf4bc538cb0aea5e4042c88b3222243c99729224d2b17e2722fd1f31cad92316714621c9d9532b62fc659431594042fca998e2e49a843a5622429d491334bc18b172aa97919629cc08b71865c4b69472869c9631394fc9d865b0613a99863a3e5a42cebea622864ec97aba64432c8faea585150439722464e976689a622e47c978891a62926886893a51ca688fa6a2664ec958d12465d89319652d1b)
(br 105
(k 4 13 0x2929792910e25c4988f17e4cc2fd0110650c488bb)
(br 109
(br 139
(k 9 33 0x1ae8d9552b64ac46c1d48f2b69495a5d45a44688d8bb02917625e44a5233c1895a5549e857cb4a524f46d08d144af08f2365b84794e2524d81dc8d1fc2864782252924629c428010625793d0af234aa89b22c4a56108f0d74a4ad95517e29c468338b725c219751163487d005711ea1a52234b895d2ec9dad22142c9b12665549e94225e2346507f11a224a188f16e26aa78c911a5098131a252be873276574ba98922a11e9e8752ec42955242564a489209346cd11152522347910209319e2bc3894316525c9789b13f35c50a521029e9552d44a42fa949891862929e9592d46588f1a24a85385250146c990930b5a7a1012b54904ba7a4849d91e5d92f1362d4ad88da2a29c658cf1024884a48f05246f0d24cc4694e13ca19872e224c1cc3d8532dcbb0509552c621d5b08f50c244b31262dcb889516a5785690112a4a53f057a023c87f1324bc4a42bc248a5a6a2869988d2764bc918999432764bd590af5d44d5550b74f501242047a024b9062529f8aaa2a15e9584a450c6923c3591526656cac9766182b6248978b315e80a921329e8a108d2242255502cd5b2ed2117d5641c85984495e6587905f579554b88bb0926649d9694541e5610bb27a564b534415e3a84795a2245942a97616a176998d24f45556f31248c286568971164f420c599232ec57a520f61e44c86931248c910b316a2bd2f33c9d08aa561644b9010a10a607b53c9d88b0d2418590a10c64984796e0d24b89d90a1fc5a9762564a82ec5b88e4bc4b93f11e3585a89516e6789594f2bc4045f12b12b1af20c53d0112aa5895afe12e184679155cc3386b0a124c1bcbb29c2d4508af12e4d85d8a735c2bccb13d2fc274909632e64fc2f95925e35c658971362fc4a84e94e5248d1150af4ac3c9010892ec938a11354a4678bf324c7)
(k 8 24 0x2bd330c925e21d010d74544892329657c2dc57a7e04c9925cc3d9ae20c218570fe1843e8b725c454c303f9422acc70af3449795e534918ab0af4f43e88328635cb492126a4c49489515a1845b97e17e4986389316e5449d92129a4f4688bf29250c4894f15a5a830d2f1a24e822c5a8b317e949491694ac4a49d26a9385cca488f12b30d2914f224518ab1695741a4851352445f53313d08a468568a30451245096a292455270bf52c286b494933e4f4958a331e52cb98870f61d44689317e6389d1a226a64894a4657cbb))
(k 8 22 0x15e26618e9785a9692fa948a7a2a8d93b063a529595926a48431d1f13329c2bc8908133c4cc8d97d3044a89927a29299a024fc42894a2a234538a112f3245683f98225e95897a8613f50ccf30c4bc58d2b15eaa817933256498948d557c31c454b315e40467893a522524f4d511b0e6648499860de14e6a8c92e621c61ace276ac8b7053a5233cad32c2525f96f2c65a4608a7106236358d50a72d41244494a12636847b0e135112b490e11a21d5f0bf5549585988b4f414a4a434ad25545393d11a57c9598e284bb))))))),
(br 122
(br 138
(k 8 23 0x4cc6395b2b22045e4544645692d4d30638812a2a19722a630c4094615934c3d09d3226a422cb92b24ccbc9412ac33c504d3112234ce8b23221c430c831d419b28e61a864cc9f18b2c64accb0e7172186b494f3365e48b9371964bcd4959266b6895afe196564af94f18e18e27c678bf2b22242acc350c408654b5544d705b4b5254564c314f51cbc86193e1864ac5392f31c5b8cb28254d390d30cf50c61b1a2862ce27caca6625c479621332da5a4cb2a4a19572a266cb50ea694ce88f0fa22ca39952d616a22c9c8ab3122dc9b8a72a24acc8ad216350c4599114e4fcc497f352164479475f435261ab2286448b4a2e2c607116ebe8ab33a29c9d50413aa192b2c42d2504e08b711e564b5979152ca88b15b30d530a9634db)
(br 154
(k 8 27 0xa19692a639caf9674e4ab851cafa862b4cf1022c41569ca3e618cb26e1692744089514a16454959162224beab60aba72a18fa644d4869a462b2bf85897946c5e48da2e0f750d6b13929c4e456caca4651cca9912fa998a396f544116a99331562e6069274aba7233cc889730c1854e4568a30ea33cc31962245789724eb48a19aa1b6548e71575f434d510a894323e4ea366b860445db539a714d29ad2f257cc5ad25bcc39910c335c9394f2a66a4ca93714e48d3d)
(br 158
(k 8 24 0x14f0cb5b4c88830e7505675bc53a566449b99b19e53c0fe29e4e8c2a3b021a616a2e5430fe2ac588a71962c66793f64c22ca399362cd285396328e54857d2b0a950c9f053c2947550c3f8cb3166949b89f604971430951231fc55a8e27c3991e28ea48a084112622427ca529e51c6a8c096d2be694c694f5245493f14345c7385aa3611210454ad26b8ca85054316eb192349c2246b8cf1261d44189f29253c2c8db0c746cb5841a2e29d7f0b51b635c658bf16e2e436c918a531e39c459890b555c9bada2a41b6b4a9e29cd89534e419e1862d5470c32dc558a95a453834d2b57cca9172a68f834d4734a2a46196912e1a48f92727e55cb5869a861a6558750a1a7248cc4869a8e6d8238db27ebf8a38d319630cb58b4b6661d1b0cf45c4e4af98e16a0a316a4e8730b22fc578f70f28d95f15635436ca51272242aca916332cd7061a865ac6594727d79)
(br 182
(k 9 23 0x26608b0fe6d88d84299e2366bcc32a62868b8a0a5e286998739432b64bc999524184186d13a2bcad8a326634c618d62365ac9f97b47cb38998af62c4cccb58c4b9590b50a08e6698bdab60d358d9b10a2ac1a63a95b14e5046798625cd48504d34cc30c8b96346cbf86d8a50a534c9b86913a658659520c31432d4db17932c64cd315225cacb5a23656cbd8a91934fca48ab12e5bcd4865a666fcac8875f4ad059cad95aa088f2be2a4ab8bc93353ca198d48cd28c750c9f9892ee2e4286af9a639c5b92f2f60af16a22c5b92f17ea093f56c286698db55cac818ea19b6a782b4cf2869989b8a088b48ccb0918db50c33d4123c31c4bcdb16a2e40ea6d85a2465b8228ee2ac1dc9f94324cc30918d653845a3e9c84585596a2de4989c90e13931d1f13e48c31c4f9b61435bc9191f27e1dcd29391b621cc3141674998a71231b623e578f762c1866989f1ee5684e8b939c2bcb11512925b82c9410595bccb1432d659c9995295832ca7a7e4cc2dd1b25e4e44b94311b1b663875083126504519572861526392f2561bc9993a2de55cab0ab16e6986997e47c2fcf713333c28c368490d216e1c44587318134c1c89f8af8865184384d96e3485e4a794634c458496544f8830151165593a6941c53907a0c23c89c98e25c229861950970a310e23c3b8795bca88215f41cc6d96e4e45293a2fc1acd334a3dc27440b021b62c83dca333c3dca92d4d7)
(k 9 28 0x184d314657c55861b0a5e44b861a3628eb78cea662a5431965fc152a19472e69f85bd4318b1a622c8b8a91ee58c32a8eb38a1ad649c27c57c2b55b17e6197f312294db061a865bcbf9b754423634c4ba866dcd296f27e544938a52f62a430d6b47c34ca8a6e2d25381c4c32d65bcd28a93524dc99a560c284215b51c49d6336ebc8569722b6bf9515a4b985bace0712de2a4a8ad236d2b18134c1c5372666442c9a92d45bc4cc5b98f28e266678e711223caf9a3604266619562a455ccb0ad1468d89996715a8b895ad60cf30c5486b9123dc478d356453856d591a650d79028d8130c2be6b88b14e5ecc6b0e5ac349b65fc50d275242ce45d472b636c398a311e2aea18d348c17ea389990a112578ca92e20c112c0a8631c25c51ccb27c2744b8af2c456c9f9431cc2b620c9b96b48c43957286b784cc595fc32ca1a4e19627e2bc63ab60c28b8b18e61862ac398af50c50cd324e6b85896715b0db5bc6924e1631a44ea8624eda84f8722c69b95106952412e6dafe644604d32d4644604893826a435ca8ade27ead9494ad41)))))
(br 138
(k 9 25 0x4e456d4729e45c574a898733eb593f1175e4bf86dac61864fd330d5192304359c11d23dc5f93e14f34cd70aca9e858c38a79ee5440ba7bac64fc9c8558db34c6a8a7a8e1564fc4fa661b6b5a862ba2bea993f0c335cca9331d251d2b0c914142c57cbea725dca781f4db30c4dd6328e0c729cae96b3161fc31d391d258ca38bea7e95830c6f1ae8595311e27cb185a9eea193922e2fcae94726e3c93f13a22c5388f1ee2246b8449922c4324a92c62b660858ab26d86d99e498678ab0ab42d270b6a1616c42cd71563344b8bf26e998b48c09b69a83dc9f89f98636d2b22e25c8592729e33c1ae85a663baae1822869593e31c8b98b2f222c53858d7935420cc30e925450cb13ac18e7496e59c0b72548315d2a29595309530c254a70a9b1e51ca087b1d62ad3917206b3ac63a2e6989c8c9186544b392727e116a192f1562b6a391e1a651c45845956192998c322e5f861aae29e31c5b8bf18259cab8b53dc186559632ce6789984ccab34c51c8b29e33c8b9ae1170a731cb38cd0d50952acd31ee0b72acd719ec08a91164d8698c71ae2ba958b50791822c4c328caf09f1732722ceb189cada564164aca9e282c898d4ccb495108334c6d84e51724e7589f88326ead854853c3095d2a699ace4dc759511b66484185f8ce324b38a913e55c654be97b31a334609352722a4b795729e999591b61d638a8e32a59c575334ac30c5f54725622e30c3f9b633c858a0a9e6b9960c34ac2822f2c08c932cb6854d6d4ac858b9947564505914cc162a99a92de4d4be9852ba2fcaf9592a258c2baa38cb1525b58b26e11e504ae9592a2614b19391525b847992644bc8ab3ac2f2998859ae196be9912825a4479512be4bc8b97f28e4b8116558b54ac4acc32bce7)
(br 154
(k 9 34 0x5fc618f748ca884fa6e39c758d309750c48c8b22e4cc192cc88b96266c089d92ce2ac5c8294e5591d2ce9b5033c8f0d632cac9371821f4c09510930cb3ac31d570891566d91b15e2a4c911b39c6a89993727d9d139336246a796b1a6684ad89f30246d67574af97d1335341d64e55928659caf9b523653465a3e5a432c5645393f24e53c348b9aee3a5391d60ab1a6294548b71969c96747c5a96b26e23e325a92de5f4af8b793927e49ca1a9a326a88b38c95fc6a8e70cdad25451b1433264e4b496719639c939372a24fb0a1375740c34cc4d8f719ea795f06795ea1832c558cf22cd315f15f2ac3b8f727e5bc548b72ce32c73a3e2868b8758cb49c45ca192736c1a6ad9732ba36d234e44fd595e453c335512a65a4e09172666bcbf846c698cb30249c4d2d2b386494f3a4325b90c350c156a195b0ea2b48b96f2ce2557d3aa674bcb221ce2b68d95316730c604db1d623c748d328618654c9b95f1a650d5719b1162d4699792a653d1f4f434c16730a1f44997f5a5812f25447499d46c39d5d2e61a350d5715d62c2bab4aa62f246d5f2b64dc54d4f15736c9f8af9ee0ca34c1c9953164fc7395726e674539512e65f4cb064d5b5e4d591b33e4fcbe9952d629ac09172a6286b78b9aa22b6ae864a6e2b69e88f98f2e654450d5333e324ad91727ab49d62ce5f53351c236056a364e987306b495f1a62acd496f16ec09862a51f14626ca895d022d4333e3245289f1822a47b96f2a21f58b156499670ab2bc50d1715d56c9f8ce88ba86ac8ab9b62364f4c895127e57c4f99617336c5e53f1a63dc4d95153c30430c558b5604518af27257ca89592ba53c9f9ce14f2a237e30d395cc8d8e90cb2b659cbf91b574a685cd4d6444da66266574a1854af24fc8b8cb1b6be89995749cd7)
(br 106
(k 9 24 0x14a35cb58c084e9ae59cc4b2231eda92311f034a926b96e1162a5472b65642926bb4a2ce35d7f149133754a3995246565a90429952d64ccea9a51d662ca94aca88418a896f51c2ceb18eb2a42a46b0a71f4458b3861a56c58dfa92216478418678a922d4312b31c3acb1873a862565593e2c63ad7f24e21650ccc92b09e49cd70b390619c7b97f30e5ac938d318e91b0a28215e4194919d3acc39692a655c8d83aca49067b83dae619d51c931411266755b1791cec584985f4dc304999732d25049b88f19e59c9f17314733a31c7d15259c62cd335e55c65a562662c6a4a1615624c6189b1966bc738cf11b51c60d5f0cf61c3d8a48f7256a09aeae8186919060d68d93f11e5dcc58ab2ae34c9b8bb857820ca91ac698c312ac08549d61522c89308352459ce709527cab88f51c46d0b06b4ac59ca389f18f4ac25c959931a645a860a0a56558e716917951c528678c150420cb746c2924e986256af8528e718618649a166b84ad5f28e64d1f0d749d3d0d32ae50c4eac66d41c4b1604c484fafe10457c75822cd32163ad5d16331c71485ad22bea0af218642cd72e647ca895902c94712aaea9227a47d2b07935a0f24eb220af13a30c2088d0e75e460a7a35c958b5a3e214a89592e612b27549322c68a4b4a12a55c3f9810fa39c23c9318e5246b90b2f227d9d0574e713e2c4c98eb4f453c60b3a6944b875a6e256b992732227a5049b89f31a5ccce87d13ac08852a25648f96965475)
(br 90
(br 194
(k 9 25 0x14d4317d18157c312b6a562be9792712756ca38b6845ac66fca88b1ae625cad9271aea1a922869c98b32a12756cb1af229e61a4e64c9792b14610a1f4d29d28586957d5cc49a921d26bc618d3544c58afa8e6549caba11b2b6459bf2fa2fa2be74a560851265f8ab143116638d35ccbf89591b07f5cc5485935c46c4996e28ea8842c6791b15221636c8b0d717d4911b3024bca391e2141098b1dc4ad39534382b695d2f2524ada6e14630d232d259c574918a1b022dc6085897e20c4999113f3a44789c8498a74acc715b45c5cc9593e25648c9b0c722c5cc4f877116518f71ae0691ae9592712e29460a920cf1a4698c346caf0ad8d31dc6195d162134a698b2f246ca1858a4615ab3830cdb2ba62cbc96723650c918d22462d891b562be48c930618bc962246bb89194a0ee28c671ae2b44f95ec082dd23654175694f40d733d5f24e1a54acb791b12e27c9385590b35c5684190e62cbb8b111b33c2b4d35f40c2d59952be56cbc89f24e5a57310b5fc58cb4a5e236a38b69792ce534a7a720c349cc096f2862b49f97b27251c5791b15f2ac69a7a1a67ba3e186081274559732be214ae8a914612c4986717e33d1b0970e635caf11b48c30c1fd234e44ad0b16327ce7)
(br 202
(k 8 24 0xab85059349cb9981326334b69512a648c8d8d3085535570db4fc9785491b4f4aeac62ae57537058d0b236638d327a8f827d6b11e2e44592331646c5595e12673822c429372ce4cd412862a44087388daba3a5232e628659d7d23e5a4a8873a9a27c29e499b6a389f96317e48c5f4b9a1619a6196f16f54c9993716f504a38b18c354431c999d228eae85f90b1869e85b91f15742cf71462ae32655c591d24f4db024c7311f3356d1d24bc574af34c37e4f5912fa31e47d630fa5bc15e9eace4dc5bd4713d704b48db36a55c59d5d6052b0cf0b71021dc9598613a12e2dcc347c938a911f3dc3a87f11f11f0ea23c1bd415f44bc7715754c55cc342c13a6185491f42c830a51864d88d8b728e51846cab2bc604d30e915e53cb48b710260430ce75746d85783a9d22a42dca39ce2e44091f4f4d7)
(br 218
(k 9 25 0xa50a38ad30e57cad9262ba4e4af1412c6ab8a09462e455c7115749c9fafa66413924ebe9162bc2fa9c98e14e7387b9ae15750c5b97329e4dc939815a44f82aea0afa19ea1a1615b286ab94f36d79053d572164bc7385d5e49f98f256605a503c9475f4bb8f714e42c3893f33249c99a9a069a86694939b130245c95afa28e9ca3e312a8820c34d3924c4acc32662569f8b10c742c4acf725e13934cbf0951021c47b8a92b45b8a1857d434e4cf067a164ac9f09baae4e4a78cf5fc0691c44ac291d21945c9a619e55874986126108750ab3dc45c6995a1864f95e09c90a3a4a997f312534a78748fa4ad570ee0a4db0bea662bc9c9ae22e398a52f64ad431d25e4a791b3366a4a89a5143256254cd12e2a435cab2fe2f622c958d713e9c8b4a5e8f83045c9ae2dc4f85750b16e4084f946256498499861169c861a4673ada0f2152334739a914d5f47490a45cea9b93025e43a8858c99262bc256be8722a4a7a82075504ad169695910d08e210b34240838a46b686047151c535c115728e748b68e93025b8749b61811d4329262a42042a56d2e463c698e722e2a44d8a315e46c5b8930ea51c9c8a6a460ee6d88f9694ac45c749b91525a58917455c388af57410b57c579c15b4b48db1263522e838b422da9184e466ada704dc9a12d22dc6d8932a6c39b106badac49410af1ceae8538930ba2ac5795d1b67482a23e2e4a51696453d)
(k 8 22 0x858575791376041357d2d21232beadada2145e456c9336d3912339c42d4910b18656ca48fa0af4f4c78e72665248d94d51c5f485a3e1810fac385792f31e2dca389f2a63dc73a3e499493266bc9195325e4dca393d2d234d6b31216d34c63aee1490751849eb0246ce93621a63a4bea661a93a55d4ac2ae9189e9571ce5cd471d2236a497d322186b68638962ac47c8d90642c4f91e0db4e491a4e14933c5241026793d39c1c51f22c5cc610e71d422cc106b4ac11e858e72d225c3993928e3f89b27e11f42cd309999e2f8db0979332ac9e9471b626c518750be28e699ee1a6578678d32dcd7))))
(br 82
(br 202
(k 8 21 0x15634ca985f8ab36c35cbc98e22c53c958db1d62c4530c748c2c66d88529a6d9924cc5b51b12a29a5582acc72821886d8c74aca3851d7d5e416d2fa49baa6b8b38c7352ae8478310e669aae1d25f4565576e414cbe96f17e34c3a9b534a5e42ce5359155caeb0210b26e46c69883504559470c0a8246cc917e4ad3d0cd19e55c162379a61166b89595232412a4484486708b35ca906f1c4ab0d329c34c6ba2e27caf0a69d60c742c678d316ebe8859ae2d655863a562fa1435f53f2ce53c3acdb8d725653d6361c53d1b14d4bc9ea3e28e191106b390b25660444893254648a7044acea78530595e43722bd4114133c448bc92b60454cae94d2da59c958d32ae49c64a7a2f21843135c324bc95d0de4fc6789995627d3716b47ccb)
(k 9 26 0x24c428a32e63ad390851f4575c90b73a462c56d731dc42c7593e0cf3249ca3e0774dc66cbc88356cc683ba9a174c893d12a0d64f9c923e6581124293e47cd48cb18e724498d30cb16e1268f8eea4846d4915e32c4d88b1a64e49993713d2b25344194f1165cd236bc19c1f4c90d329cab0b705794e6389b14632431cbf1393a46d88f9d62aeae829cd31ee36c9ba7a32d2b11b14f1b654c1dd2f5cc9c93f30214f42ca993925e62ce092736a5dc18a9a2a6958a7885a6633c9c93f25e5e56d17d27e4e51713947c624c0b224f42a46d8cb0f724c34cab27eaf9ae25e25e4f8bca664ac8d8999622baa988faee29a36c65a46a382c465abe2e46985488f8afa8e64cb3b0249c9797b2de4fccb23e2dcc493f1625dcb38312de5b4c0a7a11657a9e2be19658c20d1f286a78931494fcd596f302d18a381ee6b8c70933254d25e1b69fa9e1cc93ae616e9c89faa224e3268fafa057a9e45af24dc52424ca492b156cd8a78f724646c67aee2922286595e2dc6d8498f61b64f92f093a924bc9598b2ce61cbe92342d5d05f9a629227cc705598e326858d319e3245ba3e19e4e46493a10b50cbc95d1a649ca79472724f458b021b63ac95a6e48c31c9188b2bc48c7592b0c742c6489f32ca705d15e32cae8658ee2fa5cd1f1af35c588589434e432d3d0cb48c4e4589261b30fecd95b162a3a2ec2941))
(br 74
(br 194
(k 9 26 0xaf30c1cc6581862a8e62a4a495e39c7b8eb0a961c518c71d25cc9ca9a57cca9693222dc04b47d4d524a897d07d64cb78a904b32c7493a958ca8958d318656c748595aca895919e4e54708f18b19cb3aba1621d630d3953c15e30c524a70ba2dc54a5625cca95929e49cc1181272574b6a2e1963dc698c7136204559491461a4ae83dc65916292a7863893644a90b145c704c10c316e7490609d1270f65594f12b28c228cf0ee09d5f4cb17e618658ba19eae8574a91028585b8c345cd7057859d1f12652440893a16618b11d24e83315125620c4986f0b24e48b83332cae88d17e151066b18a7afe51c5752b2866085752b2dc9f16911f1849b832c69a9249c1c4b6ad22869b88a24cb992327256459c2f88b1ee42c478d7a92292498619733a55d0cb11747cd705927a1520cb30d671ae14e5f85f1ee34c588c1114150cb1d2a88b71692364acd588510b32c919b10c34e451d5d33a23ec795126e10b30ca19471774ad490bf2361a6578292462dc4fccb12e305175f4ad)
(k 9 28 0xae9a92d614e668cf30234c558b39962a413ca0906ae8b7afa2bab49571595cc75a8e3320a963daf3365acc49693825f4358932e655d6d0578cb62d3708310b1eeb38fa2ce2a4b4b221692d6ce86994f1cea095118f27a49c46d811733223357d2a25656350c0e42254721654c6093f27a8f8588c33525ac8f9a12463885b8bea8e0c32aeb39824dc8f94f3a45cc2a41a86596d16223e9e85f8c24cc890499522aca08225746187d11e1462a4638c31d62c8c8afe2da74906a6835e73a8e19b5756710a24cb59a52e662c748aeb0e0b15b551147302bf81274f56330241a9a326b48419962da8f9592fac68a88c896d1022accd0e214e274c3352504164738d60f75b4b10cd63432c8f8b716262d931576942ceceb022d208d58d9119a55cb59522461525bc63993196a09374f41263ad431465ac7b8669a631c5b957196282b38711676a4d283356b47c408538b130c6049d534282112458c325e5cd670e229c408935744dca09690cd534c08a923e3e861866a9a574e94ac2a44983f8ab32c939570a92bc978f7099a36184cf0b71f432d1712f31c8f863a8616e5f8738cb30422c6085591731c8fa1614f2742749734c23e2dc102559ce49c9d1271ac3a8b68970b64aca794d0ee5cc9e946146499813225747490b0b22fcc335c4cc47cb71ae33c304bf1332bc4ac388a7282558539d21829e8958a350c044274710b23a49593d30c112668bea8e4ac5a4690b23a41a54d27a7584b8bf2c49f))
(k 8 19 0xc72a49f2ee2dc97ac64dc918a4a5609f3ac5ba3e1269c9471ce16e2bc538919ce14e85996272116958e728e2bc659562922c6a385f06b14e1948b08b5acbf828d434ac234518fe28636ca39372465a4bc8b4ada59cb58fa5f8498f70eb2dc2bd2315651c738cf0c719e8597213a1723384e85ca5624c9c8971366395d067204368770a736c2bca304b98e2c8558790d22dc4093e6182bd7d13f15e2a4cb0a92fc24c8b1230cb42c479430c333d2706594e45c3889b186544308ab2342749701fccb1b6604b692f08a2c81fccb2a4b98af28c1846d96e15e5c8858ab3dcad0be81d11a2b45488f95d53ccea921862c8638cb16e36c5f86595a1fc378a9156498a499e0c3524578ab17e33c30ce72e41f431cc315a36c4e9d213a0ee578b713e12e568db45cc9)))))))),
(br 129
(br 138
(br 115
(k 9 32 0x2c8549364e85913e13e35893324408e90e21363e8549464c42bd7901f44993a6384e9362ee1883388658c5784d54f35c324252ae1649597615e325330af23c282554c91d224c758a310a23ca70af10aae8b184e98e5a82046729627c07e6393a324ae96613a28e5492a29e1d6648aa2723c840829caf325510598a32bc3085d94e1cc3e88111e19c3ac790b22a43889516a5e491045d5529e6493d0e222e29cc497d27427c8f0e9244555330fa4c44a91a0fa2d4ab08711a51c6389f15e1ae204bb0d62963c85e4bb06f28c358a6176204b30a94ec958ab08126a24cd093b28e2347d0aa9764ac9d9512ba2349a9316e4504a994f1662549888111a51c95b321ae5a8bb8a58910ee9a8a32462bca992f1174ec4eca7a8e16a5592b0978a31f4af8b30ca2749e95114f1bc4f9553122bcbe97628e999d213b45c2ec8b92b0f6538d709d256498538d628299992608a085d912588a584f8a726c162538a928c7592b12b0ee5d8611552da3e88b902152558838aaaf24ad3311731c2bcb53346a42cd791850de4f4a39331629c8411a95d44f4c11792c654c4093b4d43e89e8f230ac0859aba1c45f49a94732a06d2a5412ba20446ad2544d5)
(br 107
(k 8 24 0x60864aba2544e8649522ecbc98333657c599333121473029e84db3a5cc3d8b32f22a2304aa8a70abafa224a917317c9c837865324db1eaa089c9332ba6a8af83f94e2bc999721691524d45ddbf172282ad85c9aa152368af256a39ad17b1ec99a9e2fa50c690fe25c5188f12a6a4ce95732617d6913a6246a8a927228e5c8810f259cb509e9521d4598791d234c2825494e2741f4b92fe0935dcb4a9e0ab8a95d4b693153cc49632d229ea08518af5749f0b314106529c931462826d8a0aba2e4c90749a63044e8b92d41265c9aa9d84ec50cbb2babb8db3362eea58a7a8e28ec483389f4f44ec2ed8964cad814d771ea53ca3aaa14e27c2e4931362546249d1bb55452c6da723d851cbb1262bcaa8950692a42bac49822e48f13d13e1824e8b31025743a9aa28e2a46084f9ea36c578aaafa1ecc596d32c2b657d3d0a95e4ce97d2ba58caa8548c233a648478c7196b48d50c92cc5a93950517)
(br 99
(k 9 29 0x4f9412fa4d44495b2ae5b42aa13e504a919c6a8711a62056907a664ae81b6bf912bc8ca8d128e3a82549f0af93e4ec20454a8e14e558a391a338d517930427cbc93a0f46909f0755e59b01524487110a5449895d1aaa3ad2152bc83d1a228c3901b89d39e13ec3952574a88c112411723e5041e95d2242246b26235419ca951c27d9b2f2c48ca833aba9813325448951c13e5495d5546a8d116459846aa229c9d2aa51cb48750e22042c9171790a7a7a2be5a53528207d6a5552a43aaea0645058105491a6a8ca9356641288507a0c46695d2ec2bc2245188d21c4984eaa6146bf85da2e17645c539072964f8554bb1ecb907d17223427c8b97d0ee2a427d4f176a387518722e262a793a0a751c8399a22ecd89793d246aa9d207b3a42e61a4752823349f0db2ec5496a0af0af24c4f84990e5c85c91208d225891872a44ece90891263a4a3a7a2ba414b495553c83a562ee57ca790525e29ea395b2a6126c582088b8d357d230b52d256ca995f36c256af9432b654ca78b3a825789e88bada11abe90529e33ea0ae62fa5c84e84e9a253ca34e429c2ee5388955429cbfa862865fd950895b4af85545798b246538a3176654a995f1042aa5d4892be1522ea2e0c091a5396d152414c48b20af5045055559c1365784694e20455aba08d29c1ec9d10e28c4297214e8f84d8558930d22384e86a1122f83b8b21941647522625e624a08a329c8f9a213b36c26a554a7224558bb1464ace911714e4ac3b9950a73a429d6731614e3596d23e44cc104e9412d252c5daaa6a4b69ad32a1129aa9e15d23440846a9e11a5c8468c145c688ab2ccc9)
(br 117
(k 8 33 0x13614314759cc90b2176988a3962172478a1a764e45e5413443591f0c92cd2f2bc498612661f4658538db16623cbc95d12a55447c6d992214c38d50aa9765c85d95212e3f826c9711e2a46d99321c3249127227629c658f21b6b19a92aa5d97332a5b44a97712219c9e95d1aa2c45c865a7236c4993515d58c17259c332b6dd95f29e27269c7517d09d1d48f1632ce36c5ca5e2c63253b0cb09d324538531522e46a8b113624c3a91f3764ecb1a8e25e2f95e8b8a386f4ac09b09d2245c95e1644cce93244a87d2be1d233a555430fa4e46d956272588aa97932c2c4a711e35495a0e10745ccd)
(k 9 28 0x8394f16a1d48fa8e62cad883a825fc2bcbe8811262d4bb05ca5eaa93904d92e34427c4983b25e50c438449365d87499a17c2c50704d93e5a84f85c8b527251c3589f2e62c44987f18ca70b913a24c2ed8b2bd1703b95e918675071d29585e49f0d147c4e5415a4be9796047495e4d44f87909264c124a92fe2aa53ccd0555672466b4cd848aa64d4af13e124c99920c497d2bce594b12ea39a61926082259529656ca9955316124a79931227a8a997d5b5171392aa20a8f9564ac0a721c324b48851522b6378aaada4d4af01d26cbf82493e26aa784e95b64c0ae5799a2ce5f4c145c19a579552ae53ca893125644cb18c91ecbb32c4bca393112e17c339af31e5fca78ab2be44c4792b4ec5441993528c4e40d22c4d145c2bcb485f2261f49d9512e615e5897622415e5d95228c2eccd09c857aaa25c6994b45c7493114626cae91a22e15e29cd10fa44c4d8a911a334518e9244574811392ac2823a4af2a64f451933152608af2b68b9412ae54c3987b07925c26c8519a1761aca191a14310a2ed172a4408504a91646095f06b0bb2da979572de1ec2ec590af3a4891462ac8999207b58c2355512e4384e5552e65fcae8c12963d4cb19d1430b4b0a5049e99b2e657857941674cc857ac68b8979922822d297aaa2be9c8538cb33a554899772a254c518ab1764cce908f1f42a6caa62a38448b527c1bc21c28ca713e4e4c92f254c3b95d2a206f504ab2be1d45884b8fa14e544608a31566686696a0894bc50cc93442c4d309d07d2da6091e14e33e29c9f32d0736c45c9195b16232c32c8ba6a3243254112328257c4d92b5f445d3b15624cb3)))))
(br 143
(br 139
(k 9 33 0x2a635cc497713e0c72741f46a4d71ec469123127a9531242247516a1eabe83d89d10e568448bb9ae5383aa5a112648d50ee113274d11532264b86a87b2bc1ec578a71526097611e1ae2b26892f2ec4f8ad2e65985f0bc9766686386bb7669c21d2f15a51d4b0a386baaa342a49765ccdf8cd2969e8468b315369cbf92f1ccb38b10bb0d60f619cd70be274588570e63544a8cd0b124ca58b503592e5c85a98e09f2b4af13518e51d7305f3441fc578ac93e5980a64f9762d85ec7b27a51caf95307e1fc2b8931665ccc98ee15e4f4599930d65cc2b83f3962c4d9893286538c994b0bb50d8b34c0d667c21c29c3b88f224688f558c2043707f54c5693d15b28619c4e98b28e4d49e95f27270c119b70de4b850c9d12c27d332ec2f8730b335cf30564ba93ac292d2aa66c6a9932a64d43449a8c4912c0882959272214be935159272654b797b09a52c9a9550892b2c0b0a5a4348d52a6248259472aa29c4387331254ccd0449852bdbb04693a1924d45e5592242864489d2f652c60b0a1cd9709d1a2da8c493504927c345532fa355a10d13121ec345531845b4829352c42c44e840912568579951531535256d2d25bcaa9354f45d43355f2965646149eb2659ca98ac95318e6857d0ad112588439a2899960b11122342348508d554d11722aa608811771a22b49515532429ca50cb4d456c51d670ea554bb8589a22e449865a6a17c6257d0cb324af0ac8631625794b4bc24ccd14b12f55458d4722656c52c8d27a5ccc70c0a8e58cad8579223cc2aa57a7238a598578b31d452cb1354eb)
(k 9 35 0x5cc2ac1732ce2a44e955344adaee1a2758cb26a14e6149c8a527a3ad890d11bc35c7d3cc34c6b9262ea35cc49490a725c5ccab2f652d79058d893cc8f18727d470a96b43acaf0f60bca8e5dc698d12923342d94e234c597b0f62cc5794b2aec183ac6baee59c649e65386d36e334a49cd3466c4ca8bb31652c598cb0de196d69bf0f623457ab231ccd8d52be1ae1e628e5d84f8ab31cc38d6af635c3555b13d2c5352ce344a596a09115a23c9c94731e60cd1102294b693512e1cc798b11a61ac1430e4b19a6538638b327c06897931d632e617c27428e68ac653868aee1a22d4d36acb686d29205589f3cd790f32d4bf939192c584b0c71633449c9493125b4569312eecd8559d61a6579761561565a87b0af3449c8c910ebd84f8539493162d4c71d6a58aa8324a73cc3acb31bd2f0d592f28e10e689763cc398932f652c4d44f8bb31656c3b8f334c6b8cb54c0952ac28e3395e1d4568a716628e978913446b96d26a28e4f9774141761acdd9ab1a2324ad9e6153554a89312b21cc798d71aa5f4689964e4a58b31d629d33))
(br 153
(br 115
(k 8 26 0x2465990503b98255ca70eb294bc8579722a44289196a1849e813e5994f3049d10709320a2e44688514a5389d2be4484f8af28c9c8f305393e5583785489596a598712b215e5c94b1223cc4f4a30af2acd50c91fc28c51cc12da4c4538609e6588256499820f6578811d62ac3e8f33344ac4acf335d23325552824e4558b11522e42f95907499259c989430be4e49694a2bc53cb31e619a8b8544c9214d29050a3a9e5644f8cd85f4148b85995e608b514f3545d4a0a7a13e51d2b14f54c2cc3f85f2a23ac5792b32653ca195757c50ca38a3ae654c9594f35cbb)
(k 9 35 0x56ca49766fc295af1432f267474b420923043f09f13c9e8ac9672e62b4b695d27a9c8b38de18413e4e9120dfaaa3a4a19531364e9670c21cc379922ce588a995f64c2bccd07b49c08d45c9e95515a3242c4d514a2546689f2bca9b1e4ac51c4d9a928652cb99572be01c0e8cd26259c91afe28c2bc306cf98f30e3d53928e24ee8848d8f08c95857b160dc2749b1951ccbf88129c0de4689e93e6fc39860caf504504af96209f5547b25628d6f0649393364145049f16a2c4608cb1bc2ecbc8a082f229996be8750772ec1ec9b27449cd11232829e85d8e9192448b518227250cb1068afa1d4732bcdf8578a7334db0db22e2b24d9232a651cf302bcbb18257ca99171a26d8be19d176334af17254c8989f24c29c79853a2e3f86d8f306dab24f8972be196a995654414a19c890c21743486d0f21f4398f30de28c3f8578274a52b64ac3e8591e61d431a82648811550892947a85f12a28ca90a709f1461d541304294d509f1aa5a8b905286713a2d4348c11722b440a2e544ab8a32ec07a8d62d43994b27c9d1921172a26597f2bd530bb14e36c6088b95e1412ecbe87f28e2044a8c957c3049e93e22ebf8af8c9a2ea98799aa22e5c9266b82aa4f4c7a4e6d9391aa1fc4b89f37e64ca885f25644c4d8a73065dc4994753c00ee3e8924e86f0c25e453996196b397733615aa194b1a23344d8c91261d42f87f0af69cbfa2e5449594f12349c588ab2cc3cc6d86584e8a52f236c674b11823a4274c90fe254498a08a716266cbb8ce0f65c8589aa1964d8b30be57829b261962cd7f07f2be79a2e53ceb01ad9f31e5e51719a5445892b09702993e5795d51c67c7d0af1bcbf8589572fe64c51ade33e3f85f4af0af1bd2309b0f63266585f18254ca88b919a5fceb0ab1aa2e4930b153d07))
(br 93
(br 158
(k 9 32 0x2ea55d412721523d4528528a70f52a46708f54c1bcd50672462243a9a214a188539720de5a93912328e1953426145293551dc51b611ea989a9aa4ec408a38db14a24c599231d22042ccb51a2c48afa724e9231525a466a822d4b995d14e2e4408a50f62be958558ce36c23d3b12b55c9c8be156bf92d31c1bc3341bca92a23a4bfa4665827629cc729e4e97f0ce51c968cb1824e49703d98e2b4488a31622d4478972a611e188931563f8d30b30b790e2a42a49307b18c598d55044085496a31e5397f15108f4ecdb172684504685792d22a46a853a769a8378fe4e4d71350a74ecd397328e13b5d44ecdb0ea574958771622445289b1bc31ccd1aa2826584ec6591e6bc6a95d2562d45298b172af89a93b544a992d1822cc6993e1ae2823123d8de2e49c8d11d634c559532bc574b199526a554d69e617f4d435d8f29253c4d4bf8d516a9d9830891662e55f13554c4d49313514ed093917f0676a46692b2ce4ecb194151c2d4539e6146224304671aa54cae8b916a4e479a46738af9792ba0ca3a82cc96b26b48a396959caa8c99695fc5fdc535a0b39aabcb2a2f2326b496d15e6e4b90c9a825fd3b1c55242feb38e70bcaeaaf9932da2da6055b0c0a8e62cb6af64ec5d4b4aba326a984e8c12e42bebfa92d08bc8af3342349d3265fca99692ba4b4274cb13e24c2c8d31ae1b660912204304910592b459ca91a91142a4448820de35cb49aa1122bc3a8693443266a8655e4598a39752ba54c4ec7a9b6a48a4b0a1e635c4e96a335890b3b122945549d4e517)
(br 147
(k 5 15 0x63aba3445795f286b79772a62d458d4f12e2c47584d4a715e304a79531626d87f)
(br 163
(br 139
(k 9 30 0x6093e54c891aa2345299607111e2aa2497d1a226c6b9962449d08106f32c61195172b18af98f0dea184389e0851264148d1aa4e8a71021a45c91e11e354310a094323c2b0c654c274a789b27c0964f8630d70cccb25a334c701a48723c8989b0d635c2c88919a324528ad18267c2756f08f27c7509d2260afa2626c968cd27ccb09d13c5bd3b08f1261bcd75fc124b102249d2f21d421ca709d66c688310ee204568b119a478430694b4db1d606367c4b85b0761dc3a8db27629cb19670d635c499a62fe376538972aa1acad87593650c31d5f0ee15f1266386d14e204568b911a15c9d8c112e478b104e91e1dc969b618e15f44c378372ba5a4bd89b25a2c49f32c13c2b9a62983ad9311e3f834d413525f4df8af95d19acd96709f4ec50cddac614e6d86146d9af27257c6593a112aa8cd2d2574b38d32341524785c93e6a84f9621a63f85393b3ac67023c4286893a18c870b111e2b811e3590e198448d7aa6a1844aaa27c3546f0bdb02bc8aaa9e26a6699658c24cc49ae11e3a858a7617d2343a93b06629c56c930911dc648a516218c50c5708f11a1dcb78b20eaaa83348f1ac6b9b62b208d274bc99532cc48a099b2b27a825a863129d8afac613aa787706534c5c86589d35467065ace54c298753765649d9633acaf0ba94e57c1fd892b650c589530ee23cf3)
(br 115
(k 7 22 0x504338c10a66145c8648978ee2043f88517927ca70a70a513a2bd411624c4bc936077504c72561363289d38a234324448ea3b8b495e5249c832a821d2c48baa5e614554af88a564958af90a192528b989b31d4f0608fa0fa348a50c159c518710a51645483b97250cd50772c625a4d8a72d40be4992b29e1fc29caf07f28cd7)
(k 9 31 0x3e8a18479b62b46085927254c23c4f12e54425ca30c6a092d0e9282ae8a7afe0fa828a1a7609709753c1b8a324c531412d22865dcac94f1b6aa9393121495bd7d0b79ea2ac5199d1b665c5655f06f4bc6483d4524d52745cd2f1696d41128989725e26c388e91aea08a094aa78b95d4282b7981272614bf9892d2545a334215f5d4a79852fa12f23cdb0be3345caf24988709e17c3a8cd19248cad93b2561dc21c5248f26c4b8478a190e10e9792b22628c48c978ce14c3546493b17c9d06f18c17cab34423c6a8a50a54bc3785f57430ae6379392a6344668b912e478531414bc9d895aba18c0369786f0a624c5c89e11e50c5f123047aea438972565746689794a4ec298a888d1722943189724d4f14336c558861b62aa9a8ab286524d09893469698e03390e2789713a24cbf82086b1bc6d95f22650ceb1410469531d248c8f12e4b4c719215ccb04d90e24c478d715a1ae9686895632c4b8fe0752f2218219ae17c3a41a4d50e215c558631222b44093a25e6d8638fe2825196a1634bc5a8d12f20464ecab0c717c478cb13b0ce4bcbc8979563d475846996c481561bd2f0fe14cad98e36c2f979196318c110e06f25e0dc4d8d70be1b64798e11e194b48630fe438c150414a6d8ae538409a606a93629c448e92f25cc358cd0d321d2f1264ec12e324a711a4ecd195b10e24ca98ab36c1d44397950c3448f1965783d42755526a354ae8615432941e84497213a1f4a903e88d2a2ba95f1aa2e45d4a509d36d4f0528ce668248988d228cca8e90b214a448ea0711553a54126a614b49590b219ca88811aa26cca8c919a2e4d086225e968b18a792f274b50970b52a2cd8cb1131bd7931c6993e1d6588f3)))
(br 88
(k 4 12 0x1051dc5c96956caf16632c3087d16a4e4798e7)
(br 168
(k 9 27 0x135025a765a4cd8f618936caf8b32d2a08a095f54c295491594146a8a79720ce2143245754906f214a98448be0c4a506494a0ce44949124748a792f03113cb909323c1d40c44690a688978d14b46a84486d8d65cc428aa90225c988a7a9212e5c8e9046a5e479531553126d97d0f55d44ba822be6883e8a22c6409310820825c9491ec0f6de88f2fe2e4529531022f8d520a4e8449350b2294988bea922ac748d1334c70db175274428ab25e2944d49d504a783d2ba1d4609750ca07b36cc496d2ea638a50da448cd0db24441549097344344a797d14e48cb91aabc8449230ae3544395f0a72462cc898771563a4a512f26c518af92629e96864aa625c488ad1fc1ec3442746494e1fc958510db224234b313633429c8f09118d2f0d121c2755312648c23cab1aa1d62acc112f2e4af0871a2204498ab1aa54c308a78fa1a2a09a60b2224d09960c72e6448810c72949889a8c92620c55d0da0f429c648a30ee2cc478f52aa4d45907d14e668d514f2be5c814e4e98e2957903d912658b1aa6102828c112234c9f1e618213a74969136564135244753241d4890c9234c28ae8d7102528ab09d2e453c538a49924ac6b92d1356149886490254c65089172428224c1414224378b331c122324959550762bca18a329c608c7112204cd99a354e7)
(k 8 21 0x3d44ecbe9b6638c1504ba8ba89a8c14ed4f07d57411e18e9dadeb18aca5a09d2764797b1926248296927232cae8c154c23c504a793a5749c95f48c07b274959692ba9d96304148cd10a189d9ae62c3a97734eb1a9e4ecc189b14f21c9186bb1e2e4208748ae282468d11d632c9d1825389d8a72bc5545681b44088723cd70cb25c2b23566b91e334d392d27625cdb0af2aa5384b489136574b498e26a13a5dcb69932760c26b9892a44d5992ba2deac8a09895a45a52d1bc57c32cd495e6485b4ba95d25ad485319aa786d8d712d14f35c6a95d1822bc5c88d2aa478532d226ad394358d1714f11e69829496a2e3347588b98e414658a32ae3f8af9531415bcf3))))))
(br 88
(k 9 40 0x3043343348f2ee2d44993b29c6895f10e3545c8d30492be2544894b272574a995914a6594319a58c4d89345c518b51b65f43a8b92764f88386b1fc1a6a09561774d52f2ce0a716a5592d13a53c2589b1aa4e45c9ce14334c4f86f16a59c970a799626c2b9071724bc5a9ea276988a789b1aa1b606aa8ebc9962ac7394309f112669870cb504b6a0e1ce27d6302b94eae8699a214e5c8658cd2b4cdaa202b86f53ca73365fcb189d1aa2ac9795f15a14e4387391e25ceb0539ce9584f826c124b389132d171260cb0cb18d170cd26c498a30962459d13e08945c7592d26a5f449853276a189d2622ac354a1a0ea38378a739c36c558952d40b2aea722e40ea3ac1d51726228c49a8e4b45a8cd2fa56cb693b20a68829ce720e4b49c94f2b61bd2b1171a21ec558b920e56c9c8d51072d445c9f1674acd32bc2ac978eb26234c659513cc304b324e2ba56ca89350cb14e34c2e4af5e49d830466a8e274658950f23547598b2722e45595116a4789c85949c1a6a0883996b192b13b0cd23cf300596054745c3793b2fe3acaf2c64ac5a8f315625d6705c94a4d4699661361464489515219c6a92b1e64e4598b939d3d)
(br 83
(br 163
(k 9 31 0x24c66a765e4658870c711e34e6d8439962fe69a2e2ac6482996a135296df92b0c113d0c15d4be9633765745a94f1d2638299a629295835b4e9d864cc71a68b86fc52867274294492625e44d8db19a296a89351a758c559964f86389db0a758659170c38b934e6ba76a18a308509189f2b6ba9a50b4b12654ad9634f4b385d5892964ac9daba5542a505123344a198e244568ab0932e448cc923445ca592b1363acac8d119616abc89f1561f4a195526a8380c70ac9f2deba8be95d5246887f0ab4142ac452f213634c5704ed432b2574a793e2ac5a8cd2de3443087736c0db14c692bc3250719315e27c8290e2fe21ceb060a9e2bca313b13b6944391a2de64c31c9897d32a5cc3592b2f661c3e8cd1a264c568b51822e49c9672f21fca32fe3ad235dc18c58ca89833124e4a18410f52ea608c908914a568338a515a244648d72c6544af32c518a19266dc72c294af0d624c3e84e95a196438b9aee34c5d4d11550af50cc916a28cdb0d586d98e64ccb18221c6493934e28c304d316a24cdd97b48c59c5249e9ae958274cb3124e4d399314618e478d71171fc6253d56c30419657b6650c518db3ac2864f9562aa1642ac7d2722a4528c907d28c32cd11263a4a1827cad156344279b62d4304d30c123d0750431c63aa223cacb5618e4487910a2444b8a916a2743a8cd2f20b934d4b12b5240785d4c7296118318ae17c5794f1075ec5184886487214a2d229842ac64e45185199252c918baaaa23450d5d089334c709d1ea17ca90a494a27c4295534628cbd8915e41a63a89d1465a85aa0e192334ad0c736a2a4d097b25a2d5a50c9344db0de20e1d4874bc0fe3494111a2d4758ab1724bc6d9e60a7926608609ae0d61464d992296bc8499e61e61d8408530d62e4eb0c10ee3ac3f8f32ace7)
(k 8 19 0x27c0b61ec579754d44d8ab1d67396909f2f26545791736ca492b17f6249c84f89ab061043f8db18332c27d8f1a25249c9893cc13ea7825a528db1521145ab1234c5c84998f1ce2e4624a51896b4548db27cd718f2fe9a88b91a3442fe5789f4ac6244f9e658d3b0a52ea554575570a5624312da9263264884d446b1e294ad2e669c558abac63ac5e4c09ad32a5b4ad9732ba69cc4856a0e918a91126b9af1d259c598af0db2d4488ad1a2334698eb4ec5546ba561264ac9d8a516a524559ce1262d29a95512e28c4789d1d636c698b33cd41))
(k 8 24 0x2922944489b2f23558918948c56939136a38a31b62466a96d2922acd68951234ac6b89115a12a2b424ce94ecb50b33ac6a424cb52ae9a85488d08a2443086914a2ac448eb15706b8de4789f0e230427d071463a45986d96a1d228c7531c568af50415e41cb52724b42488934c39c6b8d32565c84799618e11ea3863a7225c69863a7636c5689134435c2d4b328236c659e61ae152354d76a4bf86b842639790be54c35cc11491d4b38579a224456cd096612a5a86b9472e42946586b8b32d4e90608b55d4ad0b93cc1d239c4f8af1aa224549b9352ba97b2ce1b6caaaa29e5fc5e55f2aa2d4d394b2769a8c49854e517)))))))
(br 131
(br 123
(k 9 25 0xeaa99390ab51c358ad0de494748b514e2ba54d2b15f1a61fc5389f58c759b62aaa993d28e18e15282a822c6bc89795a0fa5a8d517215a4acd31731a611e6d8c716a14ebc9512ac256a09d2a4857c51d492a610a9798136c524d327ea195b0bf8d324e28cb194f1a2a4a660c75ad130a912a28cc59473022a6698a99d644cbf0615512fc11a6395623d2312f0ab3245f99e4d431c5ac930b11921d450c9f14a244ad891b522b433cd31413045a8b7aa2302929b614e19e2b49ca46494ab29e12326d3317d1a65f8a9a921332463ea5616b26c9c95919260c7488f10e17e544ab1a657c9994f1a25eca198b44d570a1ab605f28e4992f12f1bceb13614e5f8918a72f61dc54a66136678b50379924acab24a27caf1530d31492acaf94f2a62a49a8590ab304c71a22aa5886391e162a1863a260b136ccf0b151c304ad14908a6845299531256c558a92d4305331722bc33656d412fc26c56c811520925592b16a15a6d8b948cf5)
(br 103
(k 9 24 0x54c688c71622a456c272ad8ea2ba4d96b059624a5899a9226a0ea4a9ea17e2d4910da2aa3d48134c12a5788a8cd1265bc478a517e2dc9b10a1227a897a962e4688a951c11c6986b11e0d27a94b102524ab18b50426d232666049e8a08da282ab94b0f54d450d1724a6988506909b254af15749c688a92b43a43588f3364bc4683b22e26cc913e1ea4e48285889791eb1855c7509e94ea482c9522ac29c9f16a638498c72923986055716e2fc5897b15a2aea18a4a962457928e2722a2ab9352fe1eaaa94714b5248b9a617d50cce9832f20e628d230f24d482a4e17e31ca48a492324e5a8a91ac1922dca595325e4e48a93531c548a30e6749b616a2829c9591720de9a8d126652c56463a2e8985ec518862462dc791592c651c55aa21465049192245c1125693d246544a38b1092354558545232444f9252bc15a238569a21c4448231224e8a0823a661fc9a851a4614e9384111226649c590998662dc9295e55c146aa91752cc932c152658b115627c5c8b52862bce7)
(br 138
(k 9 29 0x7a8689b62fc4692622e548b695b2c44389f19a26c89a725545c89ca5e09b4e4af036d635048b89731e1a6bd8a910a1b65189f2265bd4707f13e1dc4295317e29cad9132f22e4748932ac3024b8a324436ca189b15615e6993d2f29a9050532263a4a794b2be51c8291725e2e4aa89b32454c2ac192225131622a4cb8f515150c5552736cb78a7504b1863ab652c605350fe2bd5706daa24e4b493d2aa34ca38934ac5541d48f2822aa898689265e4748bf22e4149a8c92dc1392bd412e6998a894105cc6899250d412d62e4588648b22542fa998a7aa68b8d4a6a29caf15157c6d8172648aa9a25797b1b6a38a98b10ce978344478950c95cc9c8d52bc344b114e28c408db17e3a4668ea14f2e68b8324588b745c931522042dd051aa334af8bf25e36d630c925e57c24c8708f45c4689b03589b2bc9d10236c3087d14e354668b124428e57a567585f8c915e664a889d16e2044a89f16a3546095727e7388294102241fd41324d48cd12a2c53315b4e46994b22616213aa99b60c9504e70759921b6c09511a652d472d20e72a613e8ba8e58c9c9796855510522e5044a9793121c445d6927e2256b0351412722c87919a324c4922089554669171562dca884e99213a2a547122654b48d56749a8a397918e04fa8224d7f28ea99251552da5fd1711708a29d8b09f2fc51cc591367c1bcdb09f39c2c6a99511ea39c64a7e0de9a8d60a32aaa38a38249252a40cc691632dc555991475a5411aa1e454c58d474142dca9a721692dc558b1182124488cd30a6a4698eb2b662d351f46bc39d474accb)
(br 153
(k 9 34 0x48c254525175fc3796f02d55534c668731aa2e46095e246408a913e0698a9554a88d11721f4ab4ac0ab27e698cd2b6aa8b905194f34c4ad7f1562e4b7b3a22e568b99a22a44f89b2dc2e49599d1360fa4a8ad20a14e24c558ad48c3589f2fc6483f8bf0589952dca395d0e24e49e8c9136304519510aeaa93e16e4993f06a93e182199515e428c6f06b13f2aa5b94e13e2922dc4a93d1121c4a8aaa4fcbc9560ab0b154ca3aaa2f26a9a206614a4f4558920b127d5109f63c12e4f92615d1264f8f614724cbf15113cb7827d534fd8b15328e184b693912613ea886514e1cc590732de2e69f84a8d673a820fe4085384e96e18427c13e1bd552bcbf8d616416eaa9620af27458a7209f274c58b15e44fc4f89118234c9309b316124589471a62385f8b71f432460b2616266a2e29e12e096204a31aa33458c9d09b2ac9393e5bc24cbf0bf5ac504a709f0b1a8ece84f0d65ecb70bf45c13e298a73162343f8a3066334928d12a216e294a896b2c44495e1821fc5587317e4ace741429e3544f1562dc3f86a9512bc2bc2c8ad54c554c90378ee122a98c91f41dca98712042ba54caf0de8ba46658bf96f22e156578c917e748688bf50c2d617e5fd415549c96315952cae8e928628ca880c927c95996a09512b263caea8e5bca79772ae8987393915a2e4648cd12e26c3545fc74a5632c2dd410a918c5547f2c6a385bad607539db70b59ce5f8d30b1a824ac7b1791d2d183b9561ce2b2828cd4fc304648b91362bc554b719a34c5f8a09052c47492554c28e53d050e754c810b70af2b43a87f0c595e25cc919a2e4194d31aa29232c9504996e2384295519b254e90b90a493a24c4a87b1aa5b9771f43a4810b90c932c669ce1aa254b145c2ac428cb141354a7925286282698bf344eb)
(k 9 26 0x1392d46486f08f1695541bcc9272638e71d6282a48758d30f24e4a58b91ce48d7914116a48ce91960a5aaa5b8c91222b432c9b0fe56c32c9331e2d49189195e0d6698578ea1ea6d8b911e2f24e44f8c9524524e91ce8b8256aaa823aca49af2f23a4578e718345c9c8e0840aee0d532c6b16339c2c8891721a6478ab0c936c74a4631216ebb8e752c2341fd412965dc978b715625e36cbf19c4798f30257ca78dbab6282cf8a58fe45c24c7725610e5789599615e669a614b36c9703559334d491171b65ed430a339c04e96e8bac655456ccb29612695857857926b58db98f39c28d431561432fcdb3ac4fa8e5384f86b1512d2aa9172e6414978af28627a91832c9f1e413ebc97356428ce70a8aaa758bc8cb56c15924a4156f32652d511a227c3496925e45d6304f8895e59b07d1415a482a5613e5c84f8db31245cab85912e3045a8b715e2f25f8eb25613e7388f2a43128ba721a62720d6554d32bc2e45597e3341849c89d19a658578eb50c3ace712b0ce2444b9521a21966996317219a5787d13a5185593e1a63ac559b61967a88f51cb1)))))
(br 137
(br 121
(k 9 27 0x3ac598cb0ab13e5bac64ecc999d2fe13e188c128e16e7588b90e27ac781891e22e969762a20862a29e9552baa0aae63c758cb0cb51c609765ac3c832ca9aa21e4b598126a51c971591d69689e8b10ae1d44987f2d61e4488c112a2a4f522e5f82a4bf61c27c156b18b733a3042fd7912e5d9af28e63c9d9460a92fcc79571562d45185443697e4f4bb2761a245cb595716a5e45f96ea584f851cbf18213eb98cb0c11171fd3d2ecab93b5bc45c968f512d2d53f0c11a29389e95f0fe60c4f56f17227a3795714663c9f852d171664e45c93e2ae9393b0bb2d46a8a39a2176a893a156151286cd9d11924f4b486935a12eaf9273446a9a31555ac3342b4588b51764b49e86592a2b27a87b344ce8c11920ad19a4f966a986a91e0b5153564549762ac6085aa7e5acbf02d43d8a90da2449f24e5d8669965ac5b8de61c1dd4706d55536e2b45b99f26a26aa3833a8625cc993d2ec554b79968b8555170bf51c559d64ed1f093276504939472ba6b8958b592b316ab94726a0d52ed1f0b5893504ab05a9566b82fc60aae1662ed231ae4d4a3aba0d50f228c54aba2e48f96b30e9d85da5a32415d4c417d7927e59ca89592fa5b44e985146e49b30fe254b58b32566889691f3acf7)
(br 139
(k 9 30 0x3493a294304439522c6429022c6678379532766384eca94b4bb17e2542b4b30a5a760812a65da3e2dcc485da824989f09a976624428b50ea2a64e87b07b2cca089513e3985da660a932d3f0bb11261cc99c92de5e4c188f0bb4f44a89f15d4cc4e94128e3269f8fe26612e5652d1594e4a385653329e22467dab2be19625581044a66254a78ce0bb32c771394f49f8750fe3a49f18e1d2679631592aa2cea596318e33c3b8a596e1fc2d2659637442c4e58a52ec565891aa14a624aa8d54e457d7b15507b5ed7747c2d226d472ea60c9695930e31c51ccf2825b47497b4ec27c2b2bb8a593e8f9332826b9a61592725dc9a8c952c4b869b126fcc78c71aa244b3a9658cdd98b51cbf8a3a9e504a988f13d4fccd97b2ba57c4f56b0b132c24d6f14b09d32cb5a6613e4dae63d4724638b11894fc9c87a99d2fe4e4b18d718e19eb587b5bc176b1a8e18e658cd13f5cc07525c668bf554649392ee182a18a50b73a432cb315535c4b4bb4cc19a658b719ebc8678968a3a7a5da7625a699b619617924c9696e2965551f1aa0ad47cd31552c447c4991e25a2aa8f93d2ec2dc69a7225ab182b51f17223e5d8cd2c654c6084f058a3e698d513617d47096a666d84693d3125dc2ec969aa50447c850b75cc4b4db31ceb)
(br 145
(k 8 23 0xbd96a5da769d91533c588b334c36c5aa7a0a936c5597e22a68867aa22a2428a1a4e5e433d6f1594fc3f89587d176324c712715958c4287930e544bc97b27e3787aae618e176a89871a22941dd4f162112698a795d4ec3f93f077162938f555c2c45f9150590ce638a3176324378cf32c1622a4ac96b1925f84796e1525d88115a17668851a4e1ac0fa5b93a7585585d4c72ec53d3d2be4fc32cd11624982b45545a96f2b217cbb0ae1b42ac69afe33a6487f16f4e4194d11dc9582947d2fa0ea5a8689620ea758ab0b51a2a88ce8dbafa3a4c78565731d454a821755042e4b51a2c0811e548951a4c38a317c9319e11511e5b43d85d95aae863b0e19e699572d6504504c92569d8548bf0bb50c9f87f09d12a6785d9a6674aa8813d4f7)
(br 154
(k 9 24 0x17636c9327e454aa87597519255459a7a1d61d624c6a8ab17631ccb24e15232cd713d3d4d08de2b232ccf0a08de7b823cf74ec2ecd30bb0eb0a593e2a5791d22e5470d3244b787514f36c13e6d86087a6385654f4ec2dcc90a596e2ed551670c7544f524e1ea2d2a094f332324988ae9d25e4599ee22a4ec4e865286554454cb35c7d0eb1b61925b8c72ea5bc354cf1d29691f06d8d23dcae93d3b270466cbb23ea391513a52ca78bf27ed49553325044ec6d8bf16e4989d99e54435c8f8db5644ec6d8f230e5ec9d8cd29626c6d93d2d6574c09d938253ca09a609d1a46d8592a29687b863a3e0d26b8db1a94b4aa9413a42ec2acd716e5dc518ba9a623ea396b29636c1d28f98e26c67af208135c9d89b12631cb92d41968f82dc5f89b12a274cb2c4968449563d447d3b0f525a21c4889d36cac8cf1261361a69d9ee11247c4887116628c4d89d12e2a4bd8bf2de52c938c71ee5d8244a3a3e3dc969d6352244564a927a5688f8bb2e44b48f8cf07b3dca9941324d1)
(br 143
(k 4 9 0x1aa6996a2dc638f70de3245d96b)
(br 160
(k 9 24 0x1ee4acc58b11152ec6d96b0db4cc4e5471476a42a636c5f1151f45a96318e5459d1514f41924e49e889256344369ee57c7507b98e2666b9d217f31c6d9d611536ccd13313f2546396e1532ec294ab345391922a51513f63c24c690933345453d36c454b70bb1262b8b1a4e1263f8348970c18b736c9e8b31aa254d39ae1ec2dc9b15d16c3fa662a25884997b3567b86389e9b6b58d3055abe5549f92712e4cc4d8c71531a6b593936e62c1928a8a516a3342b49d36634c3049718e53c4cd6b36c7755c6787b8638648c73dcd70689922dc598db33c30e33cc75fc58835d7f34c4f4ad1971b6294d48a8aae1b68a8cb8db16e348ba8c918e62c678d11662d53d1821ae699761ee958ac9aa9d80d66b93f0e69986984f9ae2a51509f2c46a89f94609f36c51a4e1a6a781f4d722a54c558fe15216e23c9e9a65f835d331522665b93b0b74f4668b124c0fa8a9272a254c328c910a2944997617624c5883133261ca889719a28c6f13d34427a27e999471365b88713f49c2dc971827582a49ca2a2946b84f8d72749f8d11821826998e09d4cc25435ca914a5443792e1523f8a31a24ec5d8d533ccb0f70c751c3a8498d4a8e5746097609f2745b98307a184e088d182ba96d27a1331b62545b8cb2c55915a24436a5b8b111536c36c6899e1a2ac9991824cc19e688c71b6d493d0d362c8907d0b72252b09993a09d27cf755436a9991516e51c454594e4f5)
(k 8 28 0xde454c72da35c488751821263548a96a52c668b306393e698379470bb2245c8cd166af9570d30d72ecad06f1a61a6af8c74ad5d13a324bf85d89f0f62acd11470deb580fa4ad5d2ae698a896a1bc4298330e5ac6389313a5b8638d132c574a38c91a65ec454d730e6d83dd5906d24c4495f19633a5b8ce9b63a48aa9e0690bb1a22d4f727c598cb09f36cd19870b753c3788f2c43dcaf8478d4aba6b8cb1a62c4449c53723245b94f4f428e34435cab1895ac3788d2a616a588730f608f66c5c8d72ec27c9b3dc1054b0d131c1057f1472242ecdb0ad1725645d9a63a44b4c915906f3dc7494b53ccf)))))))
(br 130
(br 117
(k 9 29 0x34258cb69524544cc6aa4e20424eaf97b0c628c3b8f6266bc9772dc13a2be95a66172664bfa8e1bc4ccaf97f1664fc529892a52b5045556b1554c44cd6f26a176ac925115204e7053a56438579b613924c598b72b25acbc8959ce638ab0a3a569d9510750bf057172579621524e85b8c23242bc9f92623c19653c499528a8c797622a408a3a762f216464aa2266196549151f42bc348c119254c3e9b60b945495853a725bc165511926382ec9c99693a462764e42ec939472a657c5fa562ac9f95156c0b91f51528e494ba9792a29782a44499639cb1981066864996999632a65fc9f8ee196598999624bc2bd4f30a07b31e32c9f92f11258caf16639c9b1331820fa4e4cb13939c638c95cc29c65ab623c24ca38b32465cc579532fe53c53a7619615ec08c0a76624bc94b0aa95ea985d9ce122a78324af2c6354a998925e57ca394b0cd39d3915d5cc604bca6a2aa5e49ca828aa2e1474cc272578d50c22e4498b1afe57ca793f0bb3251713f3344785b97e4ec09d0f6ce98914654cbb36c54cac8cd28e738b198e2ac9795152425e6080de5d91e5444b9552ce274a1a821b6a78811724cc3e83d94e0af2ecd50af1b64d84e8b924a4ccaf87f29ec082a43546f1411a497976134308752a253c998ad5240a6609662942ecb10892545245c8499761ec5048713f2ac978a995e2ccaf8a72b60752bd2316726224c479474ecc715327615227443a5e28cb98af12f1bcc90c90f65244cc4b88d14a53d532862ccaf97e054a6a294a492b28e5f42c5412b25f8a093a0f699951089256608498ce0fa4085da4a1663a853c2944908d17c2a93f11e24c7d0b94943a9511826384cca914129c528164a93044acb198e378449892925e49539cf7)
(br 123
(k 9 26 0x548739621d44e8b915312516227cb33425f46894716b342554b794713619cbf0e71ec2fd8f09d342a48a395328c58c31ce731e51d2f4ac6d4aa96f55c0fa2a49895630459849a662742cc6399b2ae4acaf06396668a462824d4a795f1232bca98970e729226c51d2b1a29988113a1ce5c92f1aa55d7b09598ead86482ac97941112344d794f5752b4ec2fcaf92350c0c69d805eae9514bcc7163155146959a32be3788f1262fc1f54313b1848f454448bf25e544608a5162ae89348c5744e95e33aa988a89192f29ca3951654524b795f15e33647943272a084553b053a7610a54cc914aae8c105386b1461d4468a51623044da7628ea08de28eca95527c98828eac93e654ba9352aa2045f84ec89162d09313325449c98913b31d2514914e504929660d529d79155163256ab94726254ca19270c493528eae95308f544a09671724c53b14160423d5913b524d12ec0791a2578a91622244289717e63c2286f0af28d3317623c3095b0aa88f33661cb595d12614c9ca46ab9251ce1accf05c9562fc568912a62bc4e89d94e5f46085982053b2e44e8af32a2445686d2eca18aca4a53cbc9ae2b22ccbc93111a4e4574bb28226c6b84ac6493e19e2ed533125054914909354ca08a52b6a885054931c13e9998214934454c9595b14a2b44e8ab2d635cc918e53c3e93328214ea8899982ab8a0951060a6657ca799b2a223cc49232b6b9b5217318225c6398124c5e4a92b628642989256928ab8648649a24786b18e26cb595f14e27427cd718214a344a8925292a08a3a9e2c6a98a095d192304928d14ad3b0a08d24ecb198725648ca79331891662a2a099e11e63850cbb35c504a50afb1250c9d99d2aa2ac9999209f17635c959890d2448791922b43a98226223d9b0d12621a25994f2823049d88f15635d532bcdb0c72c64bcbc96d14e2fc438639ce554bf8d71332ad1f)
(k 9 42 0x22e19658d1504493e2dc4b87f126aa98b2ce4c43e9762ccc082ec895246a8d108d08a95e8b87f12a294304b10db24cc98a316e2922f2ac9663545c97e52ca785248d2b439c5794e17ebf85793617636d730a50ae9b652c5fd5545cac89d1622545b8a31721766aa7217e27e1b6574ac96716e5789712a1fc2ecbf45ccf04f97e55833aae05f9972b22ccb58cf49c3784f8fe17e39925262262b994f2da7387915e2b245c3f89719e53c4a89b30e2bd390e75244e4ad2fe65a662ee4ccc90e704099f19e57c57865a2e17eb58ab39c65d4929e26d332fe2b4648d1286a9811e5798f5549a9892b233ca194f48c2ec5fca0a2e9d88b8b18a0a768a87f12e54cd70b90d723ca9923192176aa9150b653c3995f17e2c4b993f0cb4cc3fab60db1234e43c95917227c4e4d745ca48cf31c03595ea09b65ac988286a09b6b19771aa27ca98c712a56c3f8d71174eca58b115628d472a20674ec50d4b2f60c61cc6b8533061fc2a4932c60c107332c8914a2aa5243b8b7172274318732625487512233c13e5d8a50fe5f85d94e0ee17619c3f93e2045389d24d33151296b98950336609631521843e8312922fcbb0ce255332ac54c2755907345c2fc7d24a5fc6b8a7296152c29662c654cb98951623346088f16e4c455835d1719a2dd592da51c539514ece71634fc5789708ba76638c91a28f88b88ba92554bc9570fe2fca395112e28c67a5e1525041f53922a29437860a4a35c9d9853066252b)))
(br 139
(br 117
(br 143
(k 9 32 0x2e65783cc5715e204b6877296454528bb05d234b312a3342cc3248a9a23344a8894bc5ccc1056c652cc798912e64ecd506a96625e5794707e1aa798cd2962044a8d61aa3047b0d11cc0892ec358af15a2543992e66c25cac9662c4cb0f32964fc9e93b27262c3d97b126166b991e1e60ca25cad9931262c4aa8572cc3cc8915b1ccc58578d617c2c449a961dcbd87b11e438999552964ec6a9350cb51c174bf8f326a24c7f095294408c134c2cc2b4c90873444287b0632744a88916211e4986b0c14ccb98d328eb18658488d21745493d24cb993b11e399631660b1344790fe19a4387d10a1664d46513a1a61263ccb323419a4689608f0ae5988513a19a4a8de0ae23c6089d12a3a4a48890e62aa268851261a4750b10cd2925994a0ae3cc7703492651c3f8b32b62145488f14a3042ccf32e432c588599a6304af1490af554528f62b651cbb94b06921c6093b0e65d8348bb11a4084f4b1abe266aa94b2b6292305471395cc304d31492f25c93b32a1729a9aa538a48bc89d0d124d851595cc57d3d11232ac989eaaa0ea698454ba8a918256c6ab1218c578bb172294cda8e11a3264b4932e64f4b69926389f82ecd525e4e42a8950d562429cc2982325490cb12aaa84996352c2046b16323c24cc72761823249fae62964f46085285d9aa275491594fc3cc9514957c58d552cce7)
(br 138
(k 8 30 0x1a954d412ccb487910a674cd8aa91a2aa4e8a917211e9c87b2bc2cd7f1811b62e5631732fec785985798e53829d392c412663a8e08f0572cc399922543d8ee1726a8cd0930f6254588cd34c22448c772b624ca98b311e58c929764bc1921446db023a4998d312e24c638952dc51c598730f6354428d333631c4b94b2a61925056312a26a548b10d11661ec4a8d519a4882989129c58ccf97612abf8a0a9e312504a9a5e9d8478dd82dcc9274368791474e4548911760d6d78952d62ccaf2fe4bc9b13d2461d2a99792da5acb482a64e99224c67cbb2f62c4b496b18e5b454c8f5545058f16911e4f46708f2e6bf864a960af504baa9e1330d25d86a8ce5fca7aba28e29e64a6a1921525d88f26a5a4bd94b3261e44f0af09559c478932965b4a7a7215e6999615e1524d8b307f2ec3e8548ee32c2a5390891961c42c87d2444083e85d9666a85794e1aa588950bb334e7)
(br 153
(k 8 21 0x1730a492a2cc5ad551bc568caa7e33a2789f8ee2d6528b1a723b97315a26ca38cb27e2dc328db06f2942a4d509e2b66885b99234d7505bade32c4e92d2ec19c5ac59136294648468d514e59c339661dc2aa9e8b11221944489d19265815ccb2721966a8d61b634432987139354528f60a759ce909d09d2ec6a8932dcaf05d9811bca48b18aa94e9f8a3a5abf8528b311a182578bb12214a4d8950b7224224469a2334698548952c43545886092a7382ccaf0772dc429263f83c82c5550691d4af07524c2cd5f06f6dc2cc6592a15e4e4c98751765bcca89b16e2043789521432c2ecaf19432425432996528cd0b31fc294598cb0be26c32ca72de234589735fc97)
(k 9 22 0x9c9590638de2c4408b924c3589d2ce5541b313653a4614ed396b2bc2d6638b91aa59c58ac612d29c9197312e59caa86b1965fc4e96b296698658c6196a98f316b0be15929d730cb56cb192d0db52458cf357c0ee3cca70b62744699b31e52cad96f29e214a99230c624c578fe0a54b42189789d11297847abe2c46a8914b44b54f56c2dc6708f3042dc6393625a19c23c9d21425aa394e1e62c4a38c132c166b19352824e45b5d30cb70c3994b2aa13a798973461fc91ade2a6bc86a9412a6a48aa9592be0770c60d29199626c1193b38629c53d6b0ce36d471af74c4eda30db18262cb595b0f657d63059a7697823d6312e4995e5d8e70cb0d12bc2dc2dc8f2a44085b9b61026984e85b9965982bccb1664383f83d9523b8b9aee15e3253b0d51822463f8a514756c56c9d13b2cca59930e63cc2dc932ec15e5d8579aa3cc4a9a552415e5d9551d256cd69691aa52c5c9771629685d84e9824e45285d9262c4b683b8fe254e705baa607f54cbb16236c5242e4bb2cc668578bb32c5d45883f95f4b4f309d196398a39a64b83a8a997652c5259315e164338732765cc6993909d2ccc70c4982182798658f21e6dc93f1412bc569471a62d65552d12d3a4a5829e5996715a3a56b34a23c5793f1675d43d9415242dea3874a9e2bc4957f27e5dd7302bd2327e6a9b524a294aa8c4abe15e69c5b97f32667c3c94f2d252d472da3cd391490bb51d3b29d3d))))
(br 121
(br 153
(k 9 24 0x15a2fc4d96f29627c2fca716325a23e2fc2049f3044b4304bf56c52d930ac9793048fafa33a26c9d0b1a3e258cd2ec26cb704e94317e4da7e23e2f854949272324668bb2f229c258cb16e58cdb09b0a532c2589d14924cb18a9a3e57c54d3f2ee1ad5652d11f27e5b9a62a626cd70608eaa58d117e25c6d95d564a084a996075304650c11b64883589f17e114dc9592ec47db51522924686bb5a196324738659822445485f9762b2329495f4554beb4a13947c2c559153524258e71721729e9412d426c7389f12a35c554bf2142dc254bf16a36c4f85ab665287386097d32cb68bb159214cc9752ba2b23a82aa5a10a64864a7a12a274a50bf2b25a82ed5516a5cb2a1b62ec738aa94e13a49849a8227c52c5f159172ae85bc89524da8a4a7a2962ec753d47314b0398f61824d97e2d44f85483a8e627c9684089f14a2243707364c25c4b0c126c574408ce1aa358304688cebe82b4755e4bb08124c4e85a99a2720a525c5f95d2965dd4937e334d301acb11ccad95333e24c5d9412dc34c4e49b14a292bc86b0ee2dc8f8be0e614e648930be2b65b8bf35c7f)
(br 195
(k 5 19 0x1a61962d92e5cc3786713e23c3f99f28e35cb79672c62b259a3e1ec6d89b)
(k 9 32 0x971360d30b132d4b0b9ada6acad8f54fc3047aade1966b8c48c94b53d10a39ca482b256cc998326a654b99533362044e89511e3247385d5772cc5b8d6554db8d71969f98133e1ec25d8b47c0de3055b08631e2cc6089d2f26bc50c7325ea58771962dc3049f1c917e738688aa95921c398b71828f81ea8f90e3443483709614c27c9b05e13c3b86f11e57c978b7286338b78e71364bd9f09328e5642949710e1a45b99f0bf52cc19232864bc4d9a65d8bb93d1aaaa9892ba1dc739392825e413aad9962dea48b7b065d8db0962de919b30bb51cb99431492b610e2fc4f8d32921e44e8db35e2b615c8f62ced9b325ea5828ea5b1657ca096d182564a195b35e5fc979772de4b8a594719c21cb10d31822f8549471a22aa3792313e2dcb393605705632d4b2b25d4af9430f636c4db3e0bba926d44e9761ec6586712e4d49e85f36e4e4a398336667cb994347c6b94e2d625a4bc09e3a88117214e448b7af2096234ad16215a6085693a2929c840a868f810eac8b32b62051f182354c196f0d5524a0b1212f4b49b2ba0fe5bc6a82dd1f17e62cd48d52de4952d0f54d429d5d0c15040ac9b1750b9574a0a92a39762b25b4ae9392d25ccbc8e729227d4b05d8ad11e274548b32de1024f87b47c6d94b28e1b82faac8e725e2b29288fa6a5b4aa98303590e4e56f2be36cbb2825744f9732964b44db3e0d18bb99d08cdb92f06b66c7aa3e23ecb8c12ba1cecf9830895bc1043714721c51cd12ec08919d12c7aa3e65cae95f1a230443976096cf92f24625459b1652c6d89b19c5dc4bc408d331266c5556b2a623d1f11a5047a85f93e1762942e9232d6504338952de3d44f962312a498308f83593e5d8a4b3a176c089333e1ecb596f1a22544295d5e44b49b0bf52c68c3586707e13c3788f91e27c5f89b28252cb70f539c6d8e635c56c56d754fd63)))
(br 109
(br 153
(k 8 24 0x33d472ec9d0ce4fc2ec971922fc60b3613aac8cd99a15e58c2749c9153363049e91a3282c6b599f32a574a395f0574559b744235bf0a517c6b8a496309156452d390692b2648a19ae17c6695f13d654ae835da72b62baee25a35c2f9731ea1664b9020ee0fa5547482748d2cd6b1ae3986857715d5257f0c932c0d65796e3324e45e55937e0a62f8cd1265fc4e5730bf1f45b82f89d50c5985b8cd32c1d52d2c41264d8be9ea2de2742dc651b512450dd50911762dc5a8ad1ac454c91554e433aaa8f514a2d5a915d3a45993d182578ae8a4ac6bf8bc96d2ea57cac93917d525770ca97714c2dc529762cc3093d2fe1f42ec9335c6ec454698b5162304bba863d4338b71ae57c5f14915a2925d99a0ce996aa8548cb454455730855245245796a2942ecf51cd41)
(br 138
(k 8 22 0x35cb199f10e2d458ca730e5ccaf8770bb2fc4d849a7e152658aa8bb1cc4ecb70935bc56c32d4b2aa10c2a4f51474ec554658e62ec5b98e09358c2fcc76041eab18cf2de26c9f93948c2ec659662c62721d45d9266989f8431a61cc489392be4bc35c29d9f25e1ccd593f33a21c6787716e28e91ac63426bd5518127e48d8f13f32c2a4c49ea16e56cbb15b063b1e67c488bb0e6aea7628e5049a97927a2cc65865aaa5a46b8555ab2c615865a722aa2d87315b2765b8ad9635ac5552f5bcaf)
(k 9 32 0x23d2356c7a98b29e4ecb493925a35c5da764e4b49410bb5544e5a304e0f41dd5b1d24bc6bade524d985bae65ac564730a711a57c9c85b8b49770af312c081dd6f4ec29e554568bf6752305796e7aab64e4a49765acbfac60aaa46578872d609c1e8e90a6338cd8d397663c399732fe4bcb59495e417691b3e11e2eca49552722fc4d9ad3365dccf96b06596b1d2b7a765fc5b87b25e5e4608530e66389788d0f6274589412cc23d870b328e654bf93925e6ccc392e2766985d8bf25e4e4a49792e634cb58cb12e17ca7a964fc2bc60853d6f09752d8314b5cc1a46255b4fc2aa2ea6095e3669c8e948c5249d9a616f48cad93f0d352c5ad551aec389197f27215225c5b93a2469f8b5a962de5d8731a663a7a2f25a4af8234a095b2bcb98cb0bb3d456cbab1e17cd793b51cbf85fb7e0af34d8735a5dc9794b27ea18aa8a48a4aaa4ed632fe15e9c8469662b624cd71392c42cc2de4ec59ac6224c098f1ea2fc2cc969ae15e23c6b56cae8c703d48cbb02dd630c65d8979661e42a8cb2baa5831caf50c4e458cb7853162122a192327257b0e1435549a88f1834b42985b0e65aca592327232d7b1432964e49185b0e62c46b8b31965dca4a7e15e33aa08a1ac65dc6394b2924bcc4af212d18c278cb0be1dc24c5b0bb14c918b186b96e32c2995e2c5470a1a965bc3993b25e61c9713b282698ad8599764fca494b13b25c48cc713b296698d74f4cf)))
(br 75
(k 0 0 0x0)
(br 107
(k 9 21 0xa182994305393a1126090213cb78cf0332bc294569ea0fe5f83f8930de598428590d2224752ec15a5d8892825b85a93e0690a92bcbb0b34b47a9362964a89e94112d2cd5b08f85daa63d42a58713e4e835af666462c5ed433046a45da5a1e44d4672be14e5785795319e9f8678aa8f50ad214304955043682b4a510a4b4bb0bb2044fc1ccaf23ea980a64e9121c45988523e33c9f025a82176499151ea1ce198ce1ea26cd54cc4f54f32c08206932cc71725dc2b8af24c2ec6b14b0c712a3546329c18e5d8b189e19c5a97315e14c7b0308932ec3129eaa619c4a8792e62bc649360489496147a8cf2eca38a915e6ecb989550c296c993e09d24c8f8672b23245b8ad2f633ca1b0e0a92925d863a3e4f48a8711723247487912a61c26d4b13e59a762c62a61cd7b28e4bd7d554ca9250b32fc4bc890956251f13653cb388fa7a5dd4b14b0cb2762a6a59672be9e9632fa23e29cb189daeaa4925153504acb2627a2a6a39b714b524af8af16d5ed390cb5742a632cc992f14e8f8aca964ecae887136a18208598ae1365a8bf16e2862ce58cc15d44bc6d17257c57a2a16e136608cb22a13e2754111f2d45ca662ee1fc1fc18ca71668f94105e2fc244af2ecd3)
(k 8 23 0x1523046a8b90cb3243a8b50b61ec2599b19a5dc9c963143149192cd89d2fab69412b20bf62d552729983051f21c1fc608871262cc929392fe9e8b5b1253c0ee608bf19ab1865c448b1aee3d42cc6b4ccc494f5bc979761761766598929e6789b0bc8659522cca995933a2d6999432ec4cd932f617c2c65d89b0a95ecbf11e2c66789548c254918c10ea3246797f2be58ca198e2aa2ccbf96327226c272658cf31d3f0b189b282574bb14e50c58d7b30653c9e9732461232ed6f11e00f93a27c234b108d1acbb15d13e4888f14926c9197327a6ccb312a9d85da66564a7b4e14c448c91d21ac4f8c727e5bcb98952a626c2fc598c1060966918951364fcb9ad61764f53b03597ea188aa5e23caf))))))
(br 153
(k 7 24 0x3ac5f89712a2bc5185d851857976538cd0549ce5f8738bb4e415e5499d3023245da8217e7a8d12b691853aae68527504e72fe4e45794f2623444b9830a79d6674cc981272a389c92a2aa4f99607d39cab06f26c2729199e35c29e54c989ce126648a79d225c5b86499e57c3c97f27235c4f96615e6d85b9a62e49591f)
(br 123
(br 145
(k 8 23 0x24459c504912a4555793323a42a4b692719e1529d95f0a924c305510b1604cc89d9d25d8574b50573a4368db112958a989d9aa4bcaa8b12e42feae95126a18e2a5411412d69d89d8b54ac74aae0b32d4589552ba3a84693b0db224aa9920fa2a45a9ea2e63d436d794e42ec5ed5f07387f126304b793f58c413662fc638409363d42e4d30153ac9383b8c918e6d86d84128662caf98f4eca70d51762fc36ca91b65d8be8ca5e44d893256166608951d611a5f89598e1763244ea724bc5884acbb2a22fc518911626a94e1823244e8ea1c45ccb50b51525c95e2a250c5b4c0aae1d455d2b28e0eb14c9305cd79624c595328651d390bb0d52dac4a762865e4690cf09b354bc8bf28e25412c8f16615ea9a7a27a9a81672bd814f49c93b02aa723256350415ec097d1d66e4b695f15d684c592712a24ca3aaa14317e1d55d15f2ec489412aa33ccc9393d4d1)
(br 157
(k 8 30 0xd518e2e436847d251cc4096b1266e4a195338a25c4d87105a0da5c85c8a71024685c9aa1aeb48750932242d47d03e9525884f8753055d16b28628c4989727a5cca992f2be152c7a822d2a782624994330ae493d14323ca795123e54c518c7a5e29cb19a25d86a84a8811aa2344489d0b53049f09f31c6a4b114117c624d0a5e1265c8b1a3e1726784fa5653cd30b194334e204b59b927a2aca9112614c08ad8ab2d613ec3ad228e608910bb35d3503d8ce93e54cc58e908f50c28cab1265d9350a739c24d1f30e53c678d73240d6c5858c890894ac548fa2ba2d4d70bb15d2a5250450b26a4588910fa1aebe86b8ba2354114714735cc28d150c4f417d58d9d19e57cc18a19aea09472561dc9796b2a63162c6a19a2648b585aad24f53514724a5b4aea626d8988648bea824948f08f53ca98d08d166ca395f08f2bc36d2b0d12543251f0d111e47ca19aa11e58850cd12e42ec9594e34ceb)
(k 9 34 0x688dfae60de648893165ec4d96b1761a4578ab13a204e70fa35415ea098e2546d85f94e4942f26d9a22822c63e8d5061324438db24a345470bcaa659ca886a8fa16623ca8ac6204928a712a3442bcdb0b3a82afae62e4eb13929e494688929262e46d8a716b0eb24c6097635cc1b1e2aa7a8b58b5afe32455a560d116a28eb98b32aa35d4134c2ac24ac098f0f551c3a9a727e6d92b1660af5047b32634d5b0a3866d635ccaf95536c2ec5a8952aa3045f9ea302a98af9d649c9a8ca8af1823245497926a4384e45a89517e5e454a8267a861a91812a6a092b36c126a09532fe2d5830db63c31cf5054a8267858d4110a3d45c9366845a58b14e28258d6b17e0b195e2c6a992b36c574cf34262c5f9762045a53114157cb694f1ceab83e863cae8713363a4bf97b2e660c5cd952a661da115362429d5128e1d25aa562aa166959633442e4d31894946153926a3162f2b19932e634caaab62ae51cc399526a494428e74c42a295a9e1ce54cb18598fa7582cceb5043d5434bc58c6cd2f05da6a759831ae324539391ce5ad1f)))
(k 9 27 0x1bcc753ce916226c5498905d8d491a5494f30254428c815741023e8da4e454c58d4f3164f43a93f2aa1e4a89395e413a5e4164bb2a42f25491e1f49c87109b22435a820a91bc3c8c933a1c4c586d0a623c5bc7b1365782a4bb18e5a89eac65b4748cf2a25d96f27e1643a4910a71526483687113a5782d4af2f23c89796b4e42bd810bb192938538931623249c87a598488a30d64ac44853ca351c224af2552324a33a19e31cce94148c5742bda14f4b69350c7544988ae9d22c6b489196a192624668b51622bd250aea4a29cb69512d29594f25e9d83e93516a558574cb24aa589d92547c544548af17623c64a765d4ca98f2aaae9411a6282af869a8e50c24a9d9265e44ad4f09d16f4ed6b031caf8bf2da95865a8eae94f2624f4bc96b09d505531751929a84395524e68857a720a71aa50c97a8e6645ad89336296bf8bb9925f42244ec979922e5510a8a8e7486a98967454424c4d4d151cca868a9698848ada19234cc2aaa14358caa9892e65fc6988d1264f4a5af231263cbc88114e2a49e8932d65f52527228e494e747c12a274af16e15e1acb10fa39c408a899a2f2498738bb16317d1bc5b87394e5798713a1ce959522aacc82bcd13122f2b9857aa651c7382ad5528e1cea9ac65ad390b10cb2bc5b8e71b62046a8f20d12fc9388116e31cb90af16323c49d5f2869d8bc8bc8c72ecce9472565554f0c4aea5b453d51272554a992f3a415e2fc63d432aa13ac09a21ac3f99d24e32c31d3b1ce2dcc948ceb12b19623c4d89f27e2bcca97929e29c3f9770e624e9a9471264bcd7)))))))),
(br 133
(br 146
(br 99
(k 9 26 0x519274ac4d8e72b245c2d4899732ae204428770be32c688b9152a3897147112478aaa3e33c559950ca102be88d10e0924d83d2e46d8a310a25a47ca91962ac6986582246b5f4ca85c91a6082b90715932c968e72be11a6d8850ab6646888a41416a4793d2562fc3f8851361c42b2519123a82252d1a6345890b199628ccc8d30a936c5a8e717241c7927c2a4cd0a915939c758cb0a907c50ca388f22657c8f92b282344658cf54439c8b1b6152468ab08d334bb014ca3912d98b91521e46996f2be23c2e6a38e71fc2825d8b31961e4772c60e7544b18a311e1766585d8f65746997e2fe0721d427c89196a396716633d8708fae661c5917956c2a5071490e75452b07593e4ac5d91f19630e9d8bcac623e55a7a52836cb50b92a236c2c88b1a617e3c94a13e609071494ac25cb302e9264b4a08c12ba9e89d94926c558ab8af879156b189ea5a4ac609520a95e4295491822eccc9591a6659ae1ce04f3ad4727a52c4d9410e762c9d9152ae2ce45ccf14149cb182994328e55cb9a2613e958182598932a273abe1ce2c69e93b47c39ca094322656c9594617147c5f93b2864ac7b0590c1224519910bf24e4f4a8a921dcaf8cf36c2ac2944297e65c9e8730851e44089f16627a5489e89a152609ae256312564ba849aa2a087941cc9)
(br 57
(k 8 26 0xb31565d93e2942e8932d66986790e5bc34c97069a3e4781fcb793b2ed1309723e4c43f96332c998b188b0f230489a4e19ead94309f09f34cf30cb36c2b22962695a1a42ec930ad324214499ad25a654a90ad1b624c651332b24c4939ab33258ca095117633c770930932ec5988e14b27c4f49720c2a4609961022d45495608b24c5651734cd70408ab33c9e8c92ae56ca197f18224c6888f9164cc798db24e448a58458cf0ab5dc89aae4ecc78db1e64d85c4cb13b47cbb95b13650c55ae63425445258d27a34d2b0cb28c52433cd72a21aeaf88f1b615722c32cc15042ac9313325c57d3d16306b926609512aaa59730b12c632cd323e83849c9f11e2cceb06b1072562241d4b324e6089b14623c26ccf0b92944ac5196223e2cccb06499e668678cd1dc2ae65c4b53d33c5591f33e13eb982cd7330426c8b0fe1726b85dd574ac35695a4e5d8294b33ace7)
(br 71
(k 8 24 0x25cd713639c09673858a4e5f9571a22249716a1526b8771ce55ca89b72fe56c5696f2e22964d99e0cf152458f316c0a949ccf20e2b4a38e705a99e2fcd7332544ab14b15653cb787b0b6454648b112e0e722c8b9712c65bc2d97e2a45689b1666085488992e2c43b94f36c4985252712739c8394328c30439c6894633c7997b1ae45cb893d2a24b4ab99617e19232c988ad16a2e41d5591021741745f99e968748cf5444b4ab13d3045ed4f0f317e9388b92628647d7d04b92733c65d2d2f65ccab867ae23042594722c1dc45854a5a204a7854ab22aea8840982136659ae1ae53c5f9b65d80f2304528ea738b91522b4ad8ab1120c149ca193b27c525070c12263f96307545c4ecd10bf21452d2d1262ec6d9d60bb27c5985f27623e6785710e57427cd71a2116838839b6454d3)
(k 9 36 0x11f22e49c749151364f9821843c8592c6554959570b325c2cc830f62b4458850e71dc58825c96a2e6985d09f29434cb509f14a56c9588527649c4d8b33cc22c25ce71171e45699205f9ce4f92b15a1743d8b114a4ec798c9116214498d328c47ca91491d214a10cbb3326844b4b5050c9e9265d8b522c25cf30971263d95905694aa884998249c294d30932fa3cc9389e96a4f8c935c2fc2fd1734434c998bf1592ee4aca793d0eea48a30a5a7a8f8e741c2a44f44b842aa21ae458e72ec2a8d315a6780533049739c939472aa58c95877112294568f320e0a5a3e2a4c11ce49c428a516a27a184b935c36ccd02a4c11e61126492e2b4cb0cb23e52c5b13d1511492b4548c957c4185b12e1dcaa89b112292959272e619a304304b31ae32c51d510c14ac27d432de7387389e9ae8b8a588b3cc32439cc122e2952d065af6a78418ad29eb18a79b65d8334bb01d1662245689b2c64acc12fe24e438db1e6518a58659ce09b39c8b07b35c55d1f11f2ae32d6312d28c938ac89eac6a7825a5db425743b8cb2c64485a8aa1ce47ccd050d772e29e9635444cc64a0e11f2ec5194f22e49c6695a67873839cc92cc438ad20e3046d9d6408759270cb08f996a39571262d4c114922c524432962cc5d85f9e64ec2ec22c5d8a30fe28e5f92b12b2e6939823ac4284f96a1745287713623e2fc3f87713e66874966738182658931165fac617e344348c91e6174758b51521d64ac4d8691a22b4428b51523249f4b451cd3027a2f85692e459761a635854b1e176b78c489e41c5f8c913e26cd714b1432e225d5724e1165f89d9461574f4ac8b323e554939ce2ae4d8ac8aba3e68845873946838d333cab))))
(br 130
(k 9 26 0xc73447395f2e2644c484fa76162555411022745c89d941534204a1ada17ea78698e722c33aa0a9224e3dc3dd472de0fea49575ac5253309b0e72aa33493a9e534cc9890b317e1dc438cd13b34cd10d35ac196ac8b90bf22ccf0e724e32c4d8ad1a2818a38e72be534a7a92195316a392719e40ca593b1b62747395f31d310e74fc53c55489262324ae957332564a88a0a926b8ac94f19257c4497524e1a222c3453f2beaa868aa21064c52b0b4afa5ad4d0d152c3447394f524a181d4c74ec286459ae8f8be94717d32c9197b30e52c6d90319e26cd11474cc2ce999ce1ce8a8bea4e53d311ae5d4aa9572ba50579058d49274c68baaaa50cb59792962c4a3a2e17e50ca78db1ae25c7b8d31a2334638c9172256ab8aaa7e0a7aaa6996d1ce674a18d719e5e51f14149c45c6985929e624a69912da5e46888118e3042a879192544cb058d47504658cf35a22eb691f0eb50cd294d2fa5dcb58c917253ca5a921a652d230cb15207d32c9d162334458558cf39c5c8c11a64fc2ac679ee09b524524cb2fc1a6a49d331675819a4095927c6092b1ce4fc6b4cd07)
(br 138
(k 9 31 0x51cafa2636c839430e67b8a0b3e1ee4b87f07f17e2ad8712b282b7883a9626c5983e82a4c741c5c8b115628e4b9631661260bb44c9f2562b23b895ade48caf891895a8e3f9eeab82fc558a88fe0fa478b31627b95f0f65aca5a6220e2ec5fa2e28c17157cbb1d2564ab98722e2d4ad9632de4ad3b2660f711331c748cd1461ee5d87ba622cc33e57d3d45c932ce4cc5f9433ac5cc23c2fc9d8752aa5c4a082f91e2742e87b1d649859ad67b8a325658c9990753c29e45c63907156499a60bf1a67b9e62ae50c9ea7e1b6938bf93103bb1a7b9270e953c44c5654f63c44c9eb0258c5f95514341ccf0c11522f2678e909719e899431e634c9892b17627e5f8958bc8bf1f49f05fa824788384f99ea789996619a2746098e01098e4e84e99e0c428c448aa2463c86796234c5d8a893f18e4c4588bb0f234c49c8f29e5f9a213d2a4748d30e656427cc715750cb4883afa8b9962622b26796f2ee57c648e92ae1d25acc49992d25f4649592668ba061665744996728e4ccb593f0b333c668cb1591362fe47a9e08f19e74864996334638ab0cf19240895162224224684ca952bc94109f8bac485597e2d414f2cc8b17f2fcc593b2ae32dad024cb317e74816af21a44a85f912504588ea9e827c8b18e28e3e83e9664cc4cd4f13332c4ccbf4ac1626784797e2c6a384e996266ab85fa2e13e4b8ac8489969f85f9d653c63d2b41ce7)
(br 170
(br 58
(k 8 24 0x3247493d07d6d4ae9690f227c1842f9ae39c504cf14947c799761b6519590cf08b5043e93f23e649070691d20fe6494f0e24f483a2e1ee688792744486792a1a61a68f9072824fc738a499e26cac83d9a24f439ce92d445c8f9621ce47ccd2f22fc39c8f8af9a2524649231474b47495d12d2928b9791595d4839431a611345c699071d25e46888f96a9f87489319247c5892d4f43245a89d19e292598d31492ec2d543332292ac875a261468193f162a091e1ae10636c8388392625cb50fa2244a8678d113e3349b10728c34cf311f2c44b4f70b13ac738678591923a44ace72cc27c4cccf22e36e8f8d71b6256458a4abe2be47d270e71fcbb1cc1c42d468895a92296b88b992e5d88d09d26c2d49f941092da9591132cc2c87914941c3265a93f28234c739492fc4fc6499a0f69e89f9412264f57909d28c324890a3254c7)
(br 42
(k 9 30 0x6997914d1ae11e698c71d6ca8e70f22d4bc88324cb9063a9a448838699725184485993a558449b61d25644099e1d26582249f0c21e41d8cf11e2cc438ab2826647486927a5f86784e98e428518678ab2746d85913e32ca085c86393a228b3324324a69031125e4ae89711e1d24088516a488a684f8b30b2638cb27a33cac8bf2f24a833cab0890cf2745c88a19e8184e9666882cc638d11b65244096b29e45c9d04e93e5c8bf1246542744793e2acbc84902a2e42ac5c8bf4ac36ccf12258852424cb90520e49d27a33c6585f24636c4cce90f22245f8919622ea2c4b493d36ab3899b621683a54d089254cd15a0b117eb38a30489a214c9f8e71d24ccb30b911e5694d03315a27c678b15040cc7d0c91a20e65889d0d32e4798798db3dc274e71d613e6384997e2f812d1709d32c408c918e24834cbf0bf47c678e71d6166638409462f2ae8a1a06458498bf09532c6387d162344274688b927c799561463a4598b13348d0d129241c6d8cb0e74ac638d71220693325645c92b64c5a49eace2c4b50b91242d4e90d13342e47499219613d2ac5c92b28c8b88711e35c759411b6256254c7149534669122e81ce5ca561712d51f29623e4cc64ab228e4fc8911f50cae94111f08903c93e58881564ae86116a83832d3140c2ea2753309d1a6a081ed41102244ac96a5dcaf91f09d11227d6b14162d49034d4941c638b317249ca18c5a7e8b85cc8f9922c422cb92ba898659271072669f94128644cb99035e57d)
(br 158
(k 5 18 0x748931a22c45c91647cb38810b92c66d4ae8db126dc85f092334568cb25a224468c9)
(br 90
(k 8 23 0x1c88f10733c7382b44b88f0f2be95d28e4389f08f9a633c689561162fc2d11f0ba2284cce927e5c85057344c34cc71361983b93e28c1c48b20e2b4488ab0d0ad23484b92612620469a923cc31ce706918e28e6b89108b524ac9760ab35ce914f1166d80cc79344524ac8b933c9d0568c72b29f9411415cc4fc7330240c9999a09b1743a4319130dba7e8f8ac93a4c40e4970a9524958bca666057d049c53d4127ebc9330c62689722c664cd2ce2041d0c72f235c748cf0f711f49c1c92328e34c2750712220e9f8bca8223ea1849a264ac34c214bf3a57d1671790cd7103311408f3a49990722613f5e51f256be8450e723e2a4c38f72c633d6725aca817e4b479b4259c409d924653c9f8cf0cd4d067886668a6896b4208f275675a46112d0ab1264b46d88999e2e8174cf1e634c5f95f47c22cb98db1ce34d7d0388d2a6867847a5a3c85a4d3274b1)
(k 9 24 0x28c1b63a4bb22c22ceb22e32c4fcc71591d26688b2b425c811360ad22cab0cf2c68185588a1a12fc8d27e32c2045699a1922e4c71842e47d04509b23e114b93441b645c658c71ee0a299afa1245648105932433c5f85d97231c6591a1f4a90799722fc2a4c912e152518f20f22a4648816d422d2d1791132a48f93120e25c518ab326684a792b0b58611b645c4d12b2ed330084ab2a47d0bb3341ee54916122688ba2f21071d28b92b05327d7d2ce53c5e44989f1923e85c88bace228970bf184564cd0e4524309690d7152504918db18e4585c9a225cda8cd53417e26cd11a145ca793319e0932a4b909f1725184f92e5745683993f3a415aa494327e5a45c9562e639c81a822861755903e8c72a45d865a2634456854a3e3357922435c839270b93dca793313325c738730d732c5188308927c758649b617235c6d90719627c639411a228ccf1e62665044688928629227d2b08b44c25d1f0a6a261ce958fa45c4aca09a25d874865a2e47c24cd10d121c32c9f0d136c2ec8b0212e4ad0d718e266658cf0c25593a19e1332ac589172ba659790910ab32ca92061667b8eb0cf1ce66845946152256a08ab31c206658b11e63ac31cd3116334519a21121a2558b111f11e39c6594d2d65497e14919e2925f88b246be9992e2564688151d2334588452b495)))))
(br 186
(br 90
(k 9 26 0xb181e4bb9512cea38b6a7e2929d8bca7a8f87396617e4d88f294408db15a654bc91f29a544b696924e6645e5592662824ccd19672b2544be89d524d70ceab228e505791172fa6b4ac979524aeafe27609694a24c5485d322caa7a27aa89ad169534a486bafa1e64d8a395a5c86bcd72765ecbb92330e3dcb79332d249c9f89e92358c4e95953c27eac8bea92574bc88fb42534c492356c16d1165c923316246bb94f1793dc9f896b265449d8754f44fd6929a574a09992b25254313f282282b98cea76172c899929a14a5e42ca7a0f2c48aca5a0ee58c498bf29e5f4a39410975443aad227a276c495915a3cca9096ad224cc482e8b91e633c8faf2574a693b2fa34a2619e2fc6e4b90b924c3a99919328eb48bca3e28ea8823d4726649c1953d1475fc6249d23e282739a509d24eb982cb5a2e4a894d04ba8e5fc93afaa48ae8c4af25a4938f28385f90712d0d247c388754f57104f9a61725f8ab14a40c34cbb07717239c998bf35c1ee45c4397e27a0c250cbea8213e2ac9d35c4a88187b976698c9aba226a8a8e17e17e73a4609f40c6993324e2fc498bb36ce9)
(br 58
(k 9 32 0x9f29e51c5f851c6b88d14a34d4114364c22cbf2765dca8a9261caf93f2464ccad826c9d5c4408c09ab524b5a8e3729695f2ae6bc399031625cc598eb0c95b435d3b0b13446bd4f05f9d234c758b10e62b4c992d48cae84591718e48c08f5054729e5f95727657c678b314114745cb99b12f261d8d0611174ec48d4f6dc9f84999356c276c693f15b51cd16243dc819791e6a184b4574e727e51c35d0322c64517162b88458458e73a4678648593221a481a2e1663c8891621ce1162497e112638b99a2112969796542cc2ec35d492063043c93a57435c812f22c4688bf4cd3d09b09f5cc5f97127ebe85988f2be33c8b88917e4fd692b214f22c57d3d0cf3449686997e1a2524c70bf1022746389e90639ca78d128629eb993b322292be9791d257d1747c50445cb59872826bcb3aae16cb49230fa2d2a78246294f7136a096b29e3acb78db22eb98b9a4e27a5ad1f030a766786389d34423c8f8d12fc4f48b87b97e56c9d8d72862d68f8dba7e376b7a5a8983049308134c36c690fa344648771362c4738a50d333c182738db28c47c608d113a55c3b86931d07)
(k 9 30 0x41c504504cb234da832ce96442354f08d39cb695b08d4fcae83056d226a69330d2af29e89ea0609329e5ac9996d5041c9d12a26249389d286a489ea3e29a58c688ad4ec2a25248d56413a749020d219654861069224408d718e2e8a08a0a26664c495b29a56428e939592864eca8a9247cae8549a23aa9f8b11672fe99afa035d490c75e5412a25349f8c20d76e4bf8b18918659571aeb38b3a664ec35ce72a218e3dcaf8b39ae2cc9db261ce818c2a0835c612f2d0a7a2c6524e913b24e5444e9691964f4b688944c2fe99aba56c2ec568d719252543083967504d082fcb3b024b4a49912ee14c59d8d4f4ad840d6750c3a5ad141564db9490a6694759a330e644ad9b93165acbb97915f6853d14141c41ce7141564b4b2628e89844cc915a13a31cd735a654409b72d230859d0758c2cc1d2d0a7a2ec589634ec15241d491765a4ae9b52c6bea2e2765e44ed592925f51f096a3e2f2624b9a7a524f3044cc727c5b4749924b4998b917f53c6980fe4e979505490f74ec13e205072be4fc9695d276b18a792d47c504504a1a0e56c2fd130f2574a793b20647c45d2d2666b81d2a0ae664c8196b1ce53c9393b2922768f9172665d8b99e63e82b45c89e8ab1ec0c4490ba23cd707733c2d86988fac65885c9660ee12e33c24cf70b648c9f92d3129e9033241dcf305c9ae34a6492744c5cc67a0e19229e47cbb1e627a5890739c30258c5da7a0bab995d20e28c4789f1726385691f17253c31c559332ba49c9f89f17650c4990332431ce716241d4722ca5)))
(br 202
(br 90
(k 9 29 0x9691f2e6b69b917e51c2c94336a27e5ccb394328e35c488f32c62fc68a3e48c899672e65acab8ac973206a18f21ae348ce99349c49c5b51f27440d335f45588f8a38a397e1472fc36cd71e5312c63cc4c4b5ab225a39cabaa225a1c834d475cc4b59112d3456916d0cd23e9f82fc6906bb2620cd294723e34c4e9031e468a6217950d73266cc856489a5a55caf9911a2274b99792962269fb120d25cd410aca62548ab9030bf39d5d09d53c2a23dd69162334518bb24e34c5f95d33a2ac136a18b104fa864e8d20e2a093329e1652b1470bcafa2fc47ad21649f94f3a2624cc91f13a544b6a0e2fe5b54d0bd94b624c08cd1e658cb695d37e47c2a59325a1d4a89d14f42564f90708f23e20cbb26628c4b8b32d648c4ac9324e1a624cf71471ae7386999a1261264f8a52fc1ccdb3a410a4c473aa21c4349d933a15147c739d253c5a439d71274c085c531256b9854531322dc8a890715128e55ca18f320e8f96330253cb9af207735ca7a06098a3e40cdd9b13265b4ceafa55c4595134210439d2326653d590548692965ac49993246bc89d069126156388698d72745c5513a42a43d4f45c44281a24f93f0a34ac4d8cf0849d33228e2e93d4b4b9)
(k 9 28 0x35cb594709f1a251cc716d48c2c55913a0d25582ac89534334b30da991574a39521a250c162308349a28987920647cb594d3221162a5311695745653308b05498e34cd12ba64499a5620e44c4e8b345d7d0c129e4ac398d319a41c2cccf23e7482b2989272aeae8b4a562e44e96727e2baa88224851d239cc689d5044c503095a8251d2d1592a22ba2e52b32e224a0a662863a51714122e3245c9472664ac3e93f31217274a0e24e2265a4ae927286c88b127e41c26d995342e4989b315635cec947312324e09b52b217ebca3e3124fca38c9282564bc86354d32274a9e12d1074fc6b0c915653c588db2f22ec972ba29e7490313f156a184fa6623e2fcaea62254504428a78854ccab92d23e6b88391358c39c5a57331e57c659631a6534cc9571724c46656b26647ca7a5605922c839332565a44cce91332e4574d729e07d3a463a822ba8b96315d22e64862b694a29a224558a3166304ea95102a0c4b986113a6e4c88711172e4d0840d173a5813161d2c391326222ebb93f11757cb18c5ad6055b02749772c659c3c8b9262a687499216b6e5510e95b4624448325891622cc549164c4388b94b4a506987390315645879112528c116218919652952ae82ac3a5571ee1fc4f93f20e2c41ce549721963a4c91d61ce5f864a5a528748b945c2c4748ea998624893453d))
(k 9 27 0x61d8d096947684dc8f72b26d49f89faf229aa79074cc2da959312fe56ca394f29a1255d15d624668449872623026252d0615745ad4f37229ada8e91072c46357918d5645754722c5644c56d25a1ae9999136a3a4751272762922de4fd7917e4acaea6647c74afa1a63dc738dc95f2f223c678eb3222bac491f11f4b48b0cd53c918959473125acc898129ec38afa7e29e2e474a9a9e88f90716d0c711623c678e7152324748bfae6399771ee51cd88dcaba6453d33256493883a7e0c22a4649590725dc898b127659ccc8b93221d52d45c2f22fe5c51f4c4b594d11f45c9189d9ee55c4c53329e2f2898ae8d341c13e98a7e23e2624794f20e5a4898ab0d153499962182938f3039c819492fe62ca59335e4b595d5f48f8912ae3dc4c4d31130e43dc610b94fca790751c11664c99a920a952cd58f727e57c998af9ae14a8b863b0e292605910bb1822fce91941d2bf8d1262704d899127e36c569790f2b695d181149624a386936261cdc95d2621e4810d0a9279874814c2e94a2fc348c10f2535a12e42f2a3a469e87491f3225b4dc9494ac5a49d98f2ae5ccc09ad20e6644e8b487536245c999232bab6854569644675b928e0b948c9396927e4c481973312bc898a3e2ba5b4b3951332294c898f28ea0851c9f9ce62426d030722749198115a5ccab907058a3ec988fade5c4abaf2262b48aba462ecc48cd2ba5cd5115723e938a89694ec8b8b3a660a955c2a5432064ecc885950433e7391f17e5fcc7859172604b99570a95045056d3624ccc8a565357d0bf8db2e251ca92ce5045058119a274608d327e4ccb196d2ba5443aa7a1ae0932b65288b10a5f860aae33427cd30d717435c69a7611e34d230bf4fc4f48b8d340c51cbca3e1ae6d9d2da81a4389912623a93d17247cd08ad4b4b5)))))))
(br 131
(br 123
(k 9 35 0x27219e0bf4ac5596f1b627c47ae6564b395b504b1847a9e3ac9e808f5cc698ab19e2fc932ba1b69e9632ce56c95a8215d24c9ea72a385ac62ca1a9e2aa758e92f218c554b72f6b98ab2b64f4a39632b29f8698934cc9392f24c8296d2b258c458db1d223c5c8812d63446b8c719e53c9c87586db5635c3ad9d34e68cd994f2c64ccc487551cd09511051331d4d315520a34c9ca864f449ca798920a9781849c8ad34c6893320a4a84bc3457515a5449e9b65a8978c697e2d4a893d0fe9585a8a6aaa17e33ca693d31a49d33695491472860bf0bf2acb5ae634c1d4b719e5b49325e4f49992748c5fcce869ace9a86088b0a092b3acd11ae1d62462b4688eb0712c49a9165f89195b0eb24d6f0730d62accf10553c1553acd14bc2ce91aae16248cb52bc28e4e4932860bf09317e53c9f92b31c418959460e2224be95f13e5e4ab1515b4c888f055cc724ce92ceb995b50424c1d6a098e59cd10a335c6793544c2fc36c5598e5246b8d32860db31ca909a9a258856c558b15046b8851022a489a8e0ab27d2b15a2bc4aca7895aba6085889f1820a336cd115635c678ad15e9785594916e44cb395127a2829588114a2b45185911e2fc35ca91a65a855a662e40e6244db0732fc504d315a24c27a9c972116998aa90219e2fd6b0a90a623cab0a304d2fc698fa27a2a4574b92d44bd2b08117e60a467a84cc2ac689772924f45a95524c554b72c612e58d2f1152929589a8e66988719227d1f)
(br 103
(br 105
(k 8 20 0x5186b11a2448f12245c5a8c711617e3894a20440ccd09d0498f54e4b508b294950b51dc2dc8908f1865583a95e0a32746d9251ea22c498bf14a4d85585917e2dc47c9d2c4332164408651d24a85b9121624d89c98e1e8529720ee31c31c7a93636c4a8b711f2c48189114614145caf095146aa8458813340b252c6da7247c45c791634bcca838ada1263486d97e1165c96a418254b506b45c409590b52824f4a59592a2a482968ba92998a190307c61c45d5714951c9198613614b40c932f662c4f04e46916a4a95117220497889266102ac8bf3d440c1ac952bc2b6998b508f27aa58ab47c3d45a95727a24ca492f36c2e44bcf5494ad)
(br 129
(k 9 29 0x2960a955416c4199319a51d5b0b597751c93916272af8a39ce52c418cb554a58e7116194408ab28e35c588b94cc1162d5551554e4ab9595fc4e51513354428e5a9551555ac998aaab28f82e4533253516b59c4cd492da1551862e4b59511ce57c89af24e4a496d29a58d3d143133554324831ce286d68c3ab22bcb69752925c4c494d2c65a54f1a21a231c518a92be1225ac6493510e27c9985ac439a2418532ba0f65a8638ea2381acab16c61cae86a18e2c963163156a5851cab23c5e57b0ab1868f94f0b522a6d8438af24e53cc695150d2f0ab0a396a5dc438c329e56cb58db0ca13c4991607f44c730ab49c6589e96331c22d330c915a5c4b18c327a5b445aa22862242b46899235c298c31621260ee1c9471929c86b855a86248388e729629444ab20a654851cd762435c8b16729239ca59471125645491e4e85581b4ab11c2287537e1640721b4428a52ac6b2e24f41a4b51bf0cc2ad8b14756c32c5308322c6b8419271cc71c558548b559cdd99b2b6194458d74cc50c359ce57a8209d18928e5885f11a21c3988323c408ad8770be618930772b408f20cb5102334ac9510cd2b4448b615a4e4b915b11c544ad98e2b662caf057aaa4f45a88b04762c6195613a1862387f1622b4274690ca2945488111222ccb061075344578b92a2294c905291e2b2344b112a20c348ad11232c4d4cd0922046485a9412a4324650831162d49393925e578aa85e4d128e30c1b8a50ee5795635a460ae91658c9794114a56458d4752c4e57b08b2c45ac3995e15ead8579220b152cad86632422c274d713e164ae88132c2d44988e10632cad0b58552d4c38b12f2224ac8c919635852cb51622b4ba8c92b62bc6595229e58cab96f2663245689315e2752309196a0e65798611620ca18b92f62744794b39c32c2d4ad14a1062247909d22c22cc316c4e49794109352cc708933517)
(k 9 33 0x12f30ca88c915253c2ac30d6b1ccc30d618c3f9562e41aca91ae5785587615e3d92529e66d6f22e18618f2bc414918431ea66d432ac3d87922a9386888f15a214408a90d651ca88b620a24e9197f2a235c48cf522e51c8b0a304e88b26a48d432a251c2d96b30d9305bcaf30c324939564f4a789a8f64148b9495ec1a21648b95e22c488a93263b81561ad232bc8294f28e45c3d925116524c99260519065446498e4d8518af58c4f45787f1224bcb59471235bce70af19a8f84083987b12a04756ca302e9064588130c648a90ca13e5ca72564448491720f4648b70f6204548ad13e68c428930a63d413e5792762ca885ca3e22cab0ab0b27385c9491ce51cd70a90951167a93626a2467389316e324a08a523e2e45489d3a42ac7f4cc2bc2bc9c85058b10651c4ccaf22c20cad13316cd185311f1ec4d88f18e5ec3564193d17e2b422d471ae57c73a866187f55c58c7389d1591e459d5124e55c63a960a50d11a42acc911c5d4570925ecab94b2c62244cca90f205611511cd10c9214548c889e19217c5302f88e3081a4475e42bc9380e12448d512ae156a58b704ccd15547f2742bc65061a8230e5795f0f2266739050a9494d70d718618caba2e0aa8aa244a59410ab11735c35c5595a1e4118a51625e42b4352a23241dcb72742ac4a85b86a294414a92bd331cc52c938a91ac57c619231a227c488bf1622a45791607312a234428c310615c489412921243d87716e27c3289a9169991715e51ca79231640af1cd330b122c414ab09d2449293d3121066494d07324c52ca917e66cb495f1ce51d1f32c5444e89f1022a2398a922e24e5049e89ea722b69a8b197116aa89473d51314b1021467a8730f55bcad9132860e62ea9a84ea822a432d151029385192628eab8cd1250833d45a98e1dc50c58d275242b27a8939a22742fc790e651ca68774bcdb)))
(br 138
(br 130
(k 8 38 0x19251ca794b2e63349f92f28226d5525639ca188111e09a609123ac549b52ae5c4c08c733a6e4588d3034c892fc4089d19a0e6658c72961a2979592a24d43456d5a4504ac9557641a6589412a24d4c31550a30732a4698a098eac96b1025445896d16456589054aaa9c8658c713a0667586595e2b25549b1a60f26184489a5444088215e4e46392b2e45ac4d8c70f2282268591222fc554d11023045c8e21061725785793e1725594304e93527ceb0ea096668d108313e5484e84195250c758cd1121d4a88b90e434c5d15736d79)
(br 139
(k 8 23 0x32caa9a61a6bd9931525bcab86993656c5b865869a3ea596b0a920427e69845a9ea385b83995e55c7a99528e5dd3305a96b2ee1fc57a667385a88f0fe50c32caf2441068f94b28e3d45488f2ae244b5ac617e2bcc9065a664f88d32c448870fe24c5a8cd2be0e92d46595b2b2304649862725896d15f1969e88113d2e4a1863ad652c1d458a5e13d2d49784e97230c608b108758c53d4134c2bc9791f0fe998a794b0c326ce740c31c1995e6492512a1269c94b2be1cc2bcb90af4cc4084e98615e9783d0af2e6258389ce0972bc9119a09730c4f8b92c42c4648c71d21cc408cd1d41d4d314f1961cc1d5ab2dceb)
(br 151
(k 7 22 0x2b22bab48ac95e698619ea2b28198b554a895f0aa88734d4b09f2ac51c910f516d5ad2b09598664869a4a0c31621fc34caf555331472c649cc39510d352c9f9331521dc6489f136214b709518e2dcbf14f0ab186999ce0c70c340d55099aaaa39670c234cad839c57a66c392b286206688a3aa22aaa5844a4a57ceb0b18618e91d4acaaa1129593f2b649462d470ee6d8578f513a3a45c8b51a26d4d69892c65c4bca722065647396924e52d35)
(k 9 31 0x32c759cd2fe55ca59a332a494b58b5186684b885923e5ccce9b9312544ae9690ab4e49e8999d227a47858c63427d7d554605470c13d4328b20a4208ab13a1132a44e87d10a40c738b731a17463952344da9810c72d55506d8d62dd631a630d7906d8cb1ce31ca912a274ad8f51474f449527167104ecb12162235991251d45f43446585accb2748193e6b42748d06596eb1844ca90cb36cbf0ba0da5886887a1592a458873164274d31472b23a8bc82687a8752debcaaa2a4ce84fb122b20d6bc98958c3e9822c627e2b2608d11744e875244890738ce99630d470e65741e88f31a31cac9275a444c4589109f304588bf1a630ccc8950ea51cec8b55c405d24d7911a28e316a184fd732de4ccb39430b5175790a93ac2d5815f4344b70750a41d4412b20b3afa4e8b111a206d89d539a1625f8b528e38856581092ec8605bd33a6d4913821a239c2a4579261d6588a38ea5642c4d333ac68cc9ea22650dad0ab85498e898b729e5643a9471ea39c758af0d134d254e433a6885598e3ac2c8aa8bab3a26ca90ab3045b8545432c655c9393f2bc28eb39552be31d0305313a998e70ab2062a46109d0b261860a7a64a822e419218132a68c548b55ccb3a8ece94b30e57ca09592d21035e4cb9cd13659cda96f2b65ec758c0a666f4d28b9afa52c9f8c0a8e08b5e417e53d792d23ac9319a2dcb3a260d31d6bc9430c340c999bd17d2e6bb98128e2c58f2b29c807d44c5b97d5e435a725d42c927179604a895d14156462cc92d2658c0aae29640ca39ce186172698b526639cda96947c2964f99b1a63acc58c32a2604a08c94f53514b15e9596d))))
(br 143
(k 9 29 0x564b19571565dc938d724a53c5a8af2920ab0c15fc9a9564b8bf916156a597125613ab1804cab1cc53d4914953413cb118b45c6183d91729220cbf9712c64ac5496e26a2aa55833296294a894d13522cd732ccd89a89113e30c32d1712e52c328932563245c8e916a5f84d461ab2524b197d0811622743a8911568294b1922dc748b9256534e704582989a8452ac9f1865bccb25607332d1717e5dccd8b912657a6616331a2944f9951969598e3025d4b69512e258cab8e929231c5254b3125353d045a7a4fc5a93515ea3831d6f13555c4295917e524a88af29a51c828a919a49c448e72f6a1856d330c331d2f0b51863262e47496d31a5c4b193d1cc4d55129e5644d54d2924945553313d156a382e48108115ac585c9560ea534aa9492862fcc99171965ec4e8af16222461a0a29e156c08325b4565511353a49709729e6055b155292958c99592663d4d59632569782dd330bf2d46892511e32c4589795624cab8aca7e6045458b16351c4bd2b12f3a42d474a7aa5840840a2e16e4492f1492ac748830b74ac5a4c3334d31550c11622b5352925a4af94b11716a344c71352ac47852d17156698196ac8b527c6395b29234ca894b35c2bc87055aaa55c555592da6348b825c9d13e35cc88e94cca888ba9226aaf9712d258cc316936e13556d5531a20ca895f156524b89632da52c9315515b5a45497b1ae32c6889aa9e624b887aaa250c8b963296524aca8e2d632caa8afa6a15e5a8a596b2e4618b6a92624b1a7a1514d4448d1152294c48b12921a6b693d53503)
(br 88
(k 9 30 0x2bd5531a50ca890325e6e4245710db27c1034f46daf2478bfba22e2be811ea8912ad845c7312426a568b52e2cc8b68504f55e4ca88926a4955907ab1ab481688f36a5484955119a32c4a9710c21f45a95515230cab09f2463d48296925e50c3c9a214a1d4b88e227a2a4c49992b23449793a0d126a569721234f4ac94b19a5bca789e986664a698924a2a4738b920a45c9392f58c4946898d224b695b2e25a5892fa1eace87ab82534a18691861e45a9b90f524a2c89d0e2664978b920a5552b1a52aa2f28b957179494a7856b122aa2c8b94e45e44487388922e4bca094f55427c7904eaf2294a931214a1d5590cb1a640c9588320a1e43a9a2112a883ca7a1055e49e98d2b256c8b94f0fa9c8591032e42accc9390d314b2263ac690f215ebb8aa87939c25c89097a8644d0309d2ea1745b952bc85909d2d6248758e722640c34cab9165c8818eb0795d4389951725554f1954f5350a920622c308910ab3045c8b510330c278db05493a5b85597e7a86985199627c9794f2c62bc7392b49436c19a6d95922e34453c9c96716a4f4c340c40cb48a925439ca520a1864f4448a91ce7a9252aa1b6a58b917e1229f86d96e47a8e1560a939cc116e1dc7a89714648c818ad0294a90459522dca89350f2664aba8e5c451d2504e9528285b87a206258555e42485642aca91d615c5f8b71ac8910516e2c84495a4ac29e4584e95211ad2826a7a254528b1a4a40d3932c5a8558e70ea2b44f92b1d640c4b99a1ea0cb27c9fa6a52cb68b52ae494ad89725615e8290322e53c9792317e1cc518b734412a2444e9251cc1cc48af23448183ca8e2b4958ab0e729e1366589aa069c84e471124c309c8d12bcd309e9a62bc758e72e533)
(br 78
(k 9 28 0xa78eb097a0625caf30cab8619ce1ec3f87716e68c40d5b0af14c61d2b02bc97126819a20c340c9b10652c2723243e8b910653c4d88b30d230e728c12e618ac9410922b4548359161528281acaf14c2fe56a2e4fc9f05353c22c2458711a204258690ae1ec4b8fe0eb27d4b07b0d691827cc939c3247d0af2941232042a96b15aaa9470f21124a8a527232a9596e6584887f27e5fc9195b1522b49584a8d104927c519511120d65486112612e3e8e71554fccb07d3ac5b8178a31031ac524658932b64fd050a895e3b8758fe1965b99255852cb71567484a8751a212ea78568fe12ea5857a5e29e309570b74ac9f8f51226984184f92e56ca68750cb3245296f29e2d4cd8b916e2de7383f93613e6183d4534e732cab94f4fc2b29f96f2ac27c8b94f3361d45c95b1262d4558e72bc18412a1f92e6985b89f29aa58525551ea9792b35c2bc084528cb15ea388d1922b49c82d5031962b4548c915eaa8db18e22c4b88113e2dc3c96a3acab8e72921166b8c91d407948cda8ea32432541172654c30b91ce2a4ab8af13e31c6b94b0a52d4a09ea28215a2247a88f40c548c90c13ac578e7186116d08b91794e54308b272246618ad29227c2a4d7192d6839ce929235c9ca9a103504b78a0952684a68b52722e5130f51d22d4a48c91864e43a5552ae9593f02bca532c7a8c31722d4a69391a63a47396f0c140c408c0a9e4fd3308d14b30218ea09490c72d639d75246204a51412d430c2dce9554524911950b5555a10d711ac48748348c118681875a923a8a495a14a30cdc9553249c8c08a51d63d4738a917244c618cb1926e49cb6a2f216aa08f52921eac492315a4e5ad45c1125acc895f5d47a8b52465543d539034a9ac58ca88a0d4478ca8721e46085695250cdc844a8e4a82feb38e7206554af96f15e30c308618c71e4185b716a1ae5caf21962e4e08af0f230cbd9d137a6d42d5a151cab8c94d53d)
(k 7 19 0x1030fa69aaa9a8fe2d4758c30c34fc4fd0529e5049181f4cb2a25e4528eb1862d4959ce0d32e46517918620c328cb1a626cb7064b1626c4fc7d1ae55834c959951565c8f52aa1b44a8cb13627c7397e0814fc5248b1a625c5f8d61a239c758750d722c6195e1161dc4a94b10248c8b875afe5bc39d4f3a41d630ce70a31562bd3f12b2fca585bafe12e32a5f8b70ab35ccb0c348c73)))))))
(br 129
(br 143
(br 139
(k 8 22 0x14915e659ae5695f0973442b5051d22fedc882b5a654bba6623c638aaa9e292b48ddae211ea182453320a4544f99718e35cb48d319a22cb68418d752c5a543564979592ae64c528b1152304af8f320c6188f31250c639692967a86997b5cca38bd96b16b1ec6598b2da2aa2e4568b552c748a5abe2e631c5ad4b1736e46694a64c2a42aedc972408b5a929e879847b262743986505f114ea8ad1622962ecf50150932e4748cb08f16a2e83d5596b456916326d984e8cb5ac2e4568ca96a4085489d3246381ccc11026b4ca8792e2564488c71a12d4da8c9034a926d4b88f527431c710478ba588ca9d23a8ca8d30cb5644295b2962b4c48f5192b38dc94b0bbaeaa493d2952d)
(br 121
(k 7 19 0x618bb1625e42249d0c30aca664b9732bc3095b05699613a5d8cd19245839ace1763b8618771521ec578a52b620c58972143224648c30d62b43e86109f32cab1431723345289515a14c4e9592f656c65a8e0d615a658610fa15e3b8891064381ac5c9862b4b503eaf251cd30af92d186998564cb1332b43b93a56c7a9732f621c3d8d315b09d10e4596a6b85649394712e56c5692d172618a9112478d1)
(k 9 26 0x17650c2988307b53c3998e18e4789115a65c13a638f508e1fc68858cd12ad470bb55c2aca78a798e1e46095125c20c5d8c72bc18e5a8cd1564f8648f557c59cb485d8ea634b7ae60af16a559a61971a65a851d753457b027cd32d45595152c27cb692d296082639550e91765795f29232a62c51d4f1a657d7529a0da31d8f11531e649860ee1ea5642994d2aa67a660a92b53325c9e9570adafe6b8bf92757c5ec5dc8b53c47841ac617632e564ab9963a5b70bfa66cd84b99b21c554d31512aaa3835c1124b9152ae5d93e34c35c5d8b111e56cb59263d47d15f13333c6496b16223c6115519a2b6af98e10232d690cd116b982ec2ed6353d2f0b495911e32cbe8cd12e2e4648ad33c638d32aca3a9e2eecb87529a564938678bb0cf564770d255c608cd2fa5a41e45ad3d15953c478d331cad8ab17d0bb6fc978cd116b985595209f12d33cb91526b86984e8d72e4ad063ad25342ed7327a2945588b1ae748664cf2b253d332d455c3d95b0ad2ec13eb991e13e13e5d8fa1761d8ab8ab9766b8cb0f51722b42b4e92ac2c65d84e9aeac84889eac655cb48f518e3a456c751723c8558b922a2e6a899261a6a04f916524b38b924e5ac6395b53c9794b1562ec15e9a8791722c455897a9a1042acad29629ea498619630c6102b49732caba66999273125a4a894d2da524bb9672ae1dc3d8b10e62e4b986125e2acb588722430c658579762c4499431a668858c564baa6a458c7186116698bb0c724cab9512fe26a24cad0912be688544d12ac5a54d0ad266a58aa9635242b24594f1a6a386885595297856cd10558559862b47724e32cca85713e988b6a6620d9b0579a255d4333c2f24d4c30a532cbf9572861f4ca8af35d05)))
(br 137
(k 8 28 0x2ea8a85d97d274448f50fea398e1724ec28e555352d4c896d2626fcb18aca4e16a9688933c31ccd15524eaf851d352964c4af927112334b69620aa99e2a5352be4b4248cd1124e53d1315444ed4d0bb22c689672ae0c71a2b597119223ace52cc686391e4d47484fae62e6aa93a334b1a8e19e31dab2f65ac658eb13e36c9d27622a2a875a4e08f27465ae65354f17355cc896d1634f41f4c12be14b33c9e9ae19e53c6693d2be4549dab608f2ec8b25a1ea4d4acaa21ae39a821164ec9c86696209eaeae199f2fa75caf99b2de12e14a449592de4f88317d35c5647f2ec2d45f0b4a5a30eac95516b4f4565411964e417559c5057d2749e93951c674b593952c2d4b38b11394ecba85a98632c24ca91e46696333d17)
(br 122
(k 9 34 0x45ccf26a55c459471b666c608638408aaa868b867ad6176be8cf91617c8b9762a42596313ea393b1161ec528572fe2c4cf36c50445a6a18e36d5f0cf28eab89d98230e5190618e5589d86788351cd308354411e1412d4cf1b60dcb698d67cc584b0e619e9d85b2ee57c2d4d31ac5fd5b13b1dc3f82d22ed412766644ec4591723d432724c4c589cab64d4608772be93850c9398eb98a78c72ae544b991759c20c45cad847156a08a324e2c4164bb11659c3b8d32624d46d95e2de618939e652c2245c8a330e49c8b8c10f22a46985c9591a624c56b16918a381a446a8e5ac59d230ba56c0f24eafa294568c30af16753c2d88329649cad8aca865882b89f22c5f47345c408ab0fe15e4c40a8691461649c84e4348892744f95f2ec6d83095a174529351591cc408a395622e6199e2fa1174f59308ba828a92d2624e49a96729649c3f98e15ea899611545c1d49f1172ec5893127652c919360cf1561ecaf93929e15e45d270af30c6086794615e32896aa226c458a48ab19e3999655c49c8b87327c45c548b5182408b94cc28c23c6d87b24e56ca893309e1765186dabe26c2ecc30f21fc9d04fa664086092a52c27c53d5f2b650cad05193a3984594a133274af0bb2721142e8591522946096a10645c5d96718657c5182bc9d50c27c5788f49c4cc7f0ad52c2bc7332c4f4ad9330d622ca585a86b25430d171260a330cad179244a88a5a8e4d444810e5693a65815c2495f20c6d8470ca1642286918628c368ad15f0cc9688b2ec0a64e8792bccf14713b0833268b9352729e9672a249ca598e16a2ec568c115259c409893325a43f95b2a25f4ac9312723cc6194b26a49d7313913b2ecd335c18e51c9a95914710e59c79a2a2bc938751272c5432ae2868b8772a24cd2f)
(br 116
(k 8 31 0x15e4c49a92322e14729e8ba860cb2d46386b9723046693e2dab7820ccb2bcada2e2ac6d8c30cb4cc22ceb26258ca686ba764d44ec45435d3b1564d46187727cb3aae1067384989d266534529352ae4d92309b1550ea2945c8b51174ec918e727435d3353c35c498db1d608351c6b8772ce204ab8a331c558c319a2949a93329648caf8cb1ce27a7a06b92634c618af2ba39ccf96f10253c6d98f04e98e91873a6a9e951292478a4a4e06da7a282ab8af10a49d3b2a22629a9732d65e4ca9550af51c8a86b86b8811a622c9d96f22a49c63a9e2bd430d72be998a193e18e65828c3d96b2ae2149a85f1ce454a888331c65a465d83e82ec9b2d4ab92722e65c5694911539c999514bc0409ce9e8af19659c4389f14a48cbb2b645c668ab1920c26387d24e4bc50c2949d25ea38ad90a2544bc5551745489)
(br 158
(k 9 28 0x39c688b550c50c3c8a197212323ca199e574b99a55e4b5971312334df8bc916a386788b2bc33ca197b29a5acc49cea7811e919632fe66caa99e6857535666c969c13426d4c49312c619e659a519b2d48a95551ca6ace2f2624bd9671ce5355f0caa82ab8a7a723cc33d4b0618755e4d69913420ca5fc4e94a0ca4a8bc95f29e5c5430dca9e334b5967196aa8b514f6d4555a514308a99630c498a385d23c4d96712215e4a8b12ea18e2e43c8592946685cd4f1d5796543aca39231262e2a1a7215a2ecb889f0c72f2a388a95213ec583a90211e498c5a722d58945c39c36c9a931286a7a760639474551716a22ea79910f24e40d2c48b2246989352aa2e4a1ab60cb28e56d7535a36caf96b34252ca68e752418633c5293a63c498db0b24c44095b1562e4ab9351ce998998bb18e6e44e8c303aa8e36c99a925c45254d09d1862ed951522e41723d8f315a534a08cf1521765054908132c45caf11e22e63863b1252839c27579294608ad172328c49492e21436844d85326628cc78e72ae152c494a654a69411e65e445cd294b2c6204988b951c2a4db2d42944cda51b69c8df9671023cca09af2b658c9898f1b664ca6822da131e64cad96f2be5346d8f31cea1aaa29e55c989af0bb4ecad94d4d4d7)
(k 8 22 0x419cea189d063a2a5bcc695d29a5c4828ad0419472bc51c5d98e22a3f86393e22aa1a9e20aa8a5e25e9183449a9769384b54756c246a785d9a23cc5695d1862c4cb16a5551528e36c4592d0458db53c5f45aa8e4d54324611e93897aa213b2464148f2aaad82764793520a4b54f2462aca88be25e49c6b0559a21a24e44088d2a24d4528a948ccb14755c544a184ea6a56825d4f2764bca384115e27c4d4ad0d66188a8cb25e2bc5595118655c418ee29e7399e12312753c2b9491273444d996194398812ae3cccb8b927639d3309b1b553ca88caa5a534aa8bea6a52c4d5270cf276544ad0af3cc30d051055ccd7))))))
(br 137
(br 121
(k 9 32 0x4547a8b51a2644bc96916657ccd98b0e61ec658658b314d1125b84f08b60c3d8b9a2a9a8b991e938caaa21a2a1898a5a8f8b7a7a36c294bf2b625a3d40dad595b47c938a383699a304cb0a927432c8b0bf04595649c2a4cb1922e4bd8399122751f06d2c44d84e84ba2a6d96e1152ae5fabe9f817e12e8a9969f96730255c96a9617e518939d60122688cd14a4f92d4d4649712ae26a5b8bb97b2ae9e89aa9a2de6082246892e25aab92750d1f0d156ca5858d1f17e55c618eb2de52d470cca6a5a4ab96d29a2d2969590b6172a891510a3d4a382b2961046d93d2d4ae9392825d89f82dd794f49c855d3d254b599d0b5a3ea385f93f1fcc38b69672d22bebc93f52cb1832d3d17627a8fade12d25c9e85da8251d5b24e25a27a4e87f2b62e4eb45c13f4949715f3453b1630c30ca12e9e93922e4e89e91218b49c9f9312a24e49295d2c65a4a095530e23cad8cb2dea38bf25652c519ae192254408a52d6574548b116a2e427cd712d2ae57cb898714a2545a89d1565b86489e22e35c8f0b71fc2946fd2d22a51c5b8a312a2e49a8bc95225a5a8969a25f81dc8b87f2d64ac5baae1149a95516a608bc89a9a22e43453d07b3042d46b13516a5d8458b745c2fd3f0bf35c2ed310914ec22cab47cf7)
(br 123
(br 139
(k 8 20 0x14a15a24cf523e58cab9392e61629d85992212616e9d99257c2aa1526498b1621fc599264b8639552d616e5496f0e62cc935d424c970fe75c678638b666c3695f27c2763d4cf1ec1929d8b31222b4a396f24e5acc114f09d15b2245c8a933c18e41a762da8f9392ae28e5d4c90cf1661dc3d9392ae21cd11710d24f8648d127a55429464a5a4e4971751ea51c4f91f27255c530f52aa5c55f09f11e49c2053b27a25c4f51f304bb0b901d4c9182ba9392dc688950ee2c4528b31761eceb09c8c711e304930ac9ea25c3d59728e55c8f85ca7a4e4bb07a976cd89c88b07131d6b07317c1ec478b52dc12a47ca393f12ebe88b56cbf)
(k 9 27 0x2b2192a78a92a2224c88e90c95d4704dab2e2aa4b55f16b5f4564f50b532ab48a6959122688aaa722722b6b4aba32a5a53127a08f53c5a95f0ee25c9f8192408a909722c588a512a28c17d2b53c5696e27c574ab05c8c711e2ed5d35cd386b8b529e324ac8afa3ea181dcd733c454548429924e44a8b4a6a176c186396a1755b4ad0c931a4e4b90cf2442dd2b09f23e2dca79870ee20c5a8f668a762865d423eafafe3a4a798709f5545596b0932445fd5d09d33c2acd7272bc84f97155c2d2c194f51c5444e5570bf08f31cb52ce16e4e49a92b27a7a9572ac639b134656cbd85f97218c16a5faf215c278bc88311e5c45ed7f0ae5d8870498b52fcb72be458af88f61c3d422c9316a194c388113a23cbd8be2aa968c904985b946234488548f6254bf15a274439a21267586042c4f51725bcab92b2fc2fceb10eb58344c7172304568c94fc2545684a9a24e42ec5a95124456c530bb45423d5d0bb24c5e45c8c9272308ab1d267a462be2a4bc85d85d9814b44b53d1592d23a4b3a7612e51c5a9791121a4a90b5152604d15d457c1765aaea2ac399591822349e8890972944b4a96546dc2a4b52144ec950bb25a4f4bc8c11622ac328a910a368ababa49c9c853c4f88f2d656c28c771d62ac5f97f674af959112272598c4af28a8b396b2be3a4b49754d4aa84484a89d20c2c8224d12c45584197e106528529271a2ba83896a16a2742ec611222d24585a9a24e4690cf0893455f0611b42d445469304f509709d3441e9551f4344c70c718420d712ec9596b08312616c4b49722c1925d8da1713255f14a56c13e6388f2d457c5b96216e9187a91512a294588b52ac2ec2ac933045ecaaa7e035956638fe0e655c5592d16a5ec2ad6b07d0a322c9695b23c28cb725616e324608d116a1764797b12e4997e1762fc9693b1272aa648c10bb2d4d70a50c717657c2f92622a688b11822fceb5cd41))
(k 9 30 0x16f2b624617c2a4bf05f94351c95aae9388129a1ea479510f54f4304931571964b81529f84e53f55c478b71064f49a8753024ac3ba2a2ec45413a5455709317e2aa3d47f1763243487724e8a8e90bb2ae2fc8925653d4115758c988498a94f54708f1ea49ca1ade11527ccb29a0cb16aa38b727e30cad94f48cc70731225bcbe95f27a184a892312718e4fc688ac9392d43c9ea6789e93f0cf1d4a688b2a255d2d09887531ca7863b0e2ecb789fabe4f43b9a728655c9597b4ec5a5351dc57d3d28625c2743f95f4fc4f54b1250ee4f43e88f146b784945aa7aca88fab64e423e9a83b66dc4e8cb1225a53547d5f10a52d510c3276c08caa9a59c2c68fa8e1762ad2725a05584596f2ed352f65fc968a947cb38c711e28c36d473620c34d53f196b981265d8ab47c6197e276c395d17b05e52533aa584f0b927e3fa3e5749c8a593a116c39630bb1dc4f56f14b4ec4f55b0c90cb5ccc396331c31c5d97e49d1713b27e52c56d7914b51c3f8db15625c5192734a4d4a69872a24492b047976ab8ab84185a8a8afe15292854a7a25a52aae2fe6593b0b1aeaaf97659caa8a5a2e196518a593e61c295272b64fd4109ea2e1ccbd8772be0974d458d171868f9870a5a821cc2d4a0a6a45c61a7e27a4eca388328c4fc8b91226a45d2711f27e49ca097e679ae19a13a27cc717f4542824549593129a2949a88f0da4e8b11151762dc569392569384797e57c5d493a7e0bb51d5132c09d0ae2dc208952721e44d8c114a6395f27e6594d63c1252ed174b4eb)))
(br 130
(k 9 32 0xcb09d1824e87332c15853166086274a90f22aaa4825c9d53c5ca3e17e6195715e998d72e60578c32aeb4898a9e939890af664a6861a66494a09392929597f17323c52c2754f28c2621768f9964ad430c329e9f88f8a93125a49c95d1ae28cb994926253ca1a5e1592929996930e504ae9152fe5cca795125e4e53b1361a639cab92728626618e3d8ab1928f8999462ecb981ec2e8b328e1769a9a64fca192f15228c6395b1922145792710e33cd115b0531dc418952da4bca494f26635c608c730e28c738ab4ec39d6b2ba5042baab85684995e2c455c7b0e215e5197e2cc63d3b25e1166491f063a822bcc498f1025f45c8c952452464a9e30451c5c9410e60e62c45c93b146499493442a44e8b118247ca198f25e53c5c85308b174a49ce372324a489d1829982fc62d4724c5551f29e29ea492f10e69a567b829a4f94f15a2bc599332ae3052b2ba2de68857a2a5e49f868a4e22ca888f36c1062bcb98a90af28cd11b62ac4c4b3272574575810af4ccada460ac8b32fcc99ce34c6b8c92b650c92869a7e286619731a253ca39270e752c32d6905247bafa6946399124a5b51f19d63468868ad253c35cb30d732cad865a666d458a761ceae86ba8228e9c8a393648d1709993939c6388a8f70e731c578db4ac3dd3f0a7a569787398656ca88998f748c0c157d2b13e1ec518db1a632456951246256638c313656c4b8af11e4fc930578c74ac73a760c719250cb59ee23c658bf186545490a09ee27465861a9248c3f9792d65d46095115e1494ad3311e5d89392f2925e52514745ceb)
(br 166
(k 0 0 0x0)
(br 139
(br 122
(k 9 29 0xe70e72d66dc9394b28e57c9195713e5d8b71023445f813a9f86b93e52c8b16e2fcad82e26b93a254688ad0f2679960d72ec4395f16a1769184e96e24c4d92f11e16cab92717e2784ecd709d32cc30cb0bfa762d24eccb09f55c32d4915a5d92f0d74fc2ecc32b627e2cc588b52b20ba5d8bf14a2ce4fd6b17947c2fc9b0e74bc3d86b9862d64f9572469986b8a48a52ba99a4e3982ecd71fc1cc6b8c311224c3d8b728e494a791f11e56c27ccb2bc47c4ed3d19e454c715f0cf51c4fd3d23e48c8a95750c3055556cbb15a5bcb192728e1fc2ecc12a496868a7e2b6679410b36245559913d1e45fcb3a6617ea484e8d2224b4841a76312a78c70bf18e8f8919027b84f4152084bf09e23d432d24b44f9764949793f29231c8f839d434ec9989b0c105d3dc638c32cc5b84595a1eca597227e0cb51c9d2ba2dcbf8c12be2b25d8d113f2fcb692d1ae2945645da3e23e35d6f1724bca585d86595e9986b8b9a5a5049793f4942ec4589b0a92cc6b8651fc17251cb992f0ea4b49295d2825788f9ae6245fab613a2e432c891a252c5d8c116a9e899a9223e32c2b28a97607f12c2ea660bab785f96e5245ac4a9494f447c3f8a4a7a528ac8a52d626c4cd9b18615e419890b714ab7ab6159274d71cc32c54861a2a4f4c4949204f3)
(br 143
(k 9 25 0x13305d98b52caa9894f4bb8baa762e4c9840a5e0a51261acc48b313e398c98a621c9787f2fc478659861551662fd6b27624cc5899af630c478ee5fc2ec3f93b58c3253f0bb276638cba862aa2b29da9e5cc524aa8aa87736a1769e87f12a27c324b30c913a6187495a2fc274398bf4bd3304eb6e6d53b0b71a54ecb90b717e32caf14b32a58cc713b50c750fe4ec6597d27e2cc4a9732962441dc9f195224d28bf05d8ea554328e91964ecbe95a1765784e98e2e42ec4b4be8c9a96cf93f0cb13cbc81936a3a45794a0af2743c8a58fe16e748b90bb0c25284eab25a9a619615a14a5c9a62969da4a6b88a85c57532a2d48a89eafe27a5d84a8b55244556309eaf6aa9a656c524b493f2c659860ad61712ec2cd593363665288f15e2f65b95b2d621463a5a176649ee05b9729993f2f22ee6496b1812da56d7316d2e6c48bb93f302a1864a5e3724f52d13d2d637264b163125cd4704ab422ccc58a535a624b894758c324aa92f5a42d632e40895684bc92f1a52e4d68b528e50c294baa7aa4899949376294ca9a531664cab9752ee5c4688a499319255cb59b9604c496928e50cb9afa0d0ade5d8d32fa32cad94328e5ed250cb1762aa76cdb96f35e344d28c696f5b4979a72ae9986357d16e4fd751752945b5690ad99a6045da862fa17d2fcbaa665ad150bd97e5f4e6969286418aaa8e0af2c6aaa4a1330bb34d9716a266524c68753022ecbf1953452d08917e133286cb99f18625cb497673973564f3)
(br 116
(k 8 28 0xd71842e94135a2d465966a489d81ee5f95f15e33c65b42624be89daeaa489b34c4499522a1ee524969412ae49c9f92f0f623ca589b1ce5bd7316351c19e65ab616e0f72f64992d2ae2bcd30d326c5554b0b34ec35d5b16b39c47839d8127656c6699327e1cc638c111a6585553345427e658c7049b4251c599eea1a7a0a19ee2bca49a639d4f064a5a5cc5b88311e1ecbd88514b22a31cb796324e4cc08b2753d1522549396317e3344899e53ce728e91850d230d34ccc30f7047926166c493b3264b4a48ad34a17361c05264ab6304b8aea2e29ca7a1ee4a8850d0a7a59cdc923282234ce9710d0afe6749c8892466e4a085d2d665456cf715eb98952fa215551152b6a3824cd32aa5049692332611aa582b0c257c9f82514a1cc9d18622a548cd2669e8c113d1549c85910a254cb3ac3ac638af16e1553accc9122e4678d31822d4528bf28635d25)
(k 9 29 0xad8176a38d1564cf97713e22c9f9272c6204f30eb2cc5654f0af5cc2fc7315b31c4b53b09724cab8e709d92e2e44e4578cb24e5742cd3b0eab992f0449967986588e1d6a595f0af20c5e46487f08226ca78711122ece713b6ec0bb1364eca791e6596b1021d46887f16a2dc398399d62e59705c9d653c4dab61ce5f95745432c32c9b33c45467849c8a91e1acc19491825e4af93f10231c4995b19e65a860c1172294bb2c65e451d4b30e39caf8bf1e61fcd70eb34c24c22c969492ecc08bf27e6b81ecd7116a78498d720c2d85252d16e599a61764782fc8b29e20cbd88f1aea186992d31c22d150d22d62ec478b729e1a6bd96f27e14a969492bc2ec9b2b612a324a498718e4e4d29252de6584e97330c12a65a962c4624aa8bf2f26e4c597b0b623c6594912d34c6194f33c4b418b5d45c9393726b44a96f35cb5a921792944a9961ae4095b4cc59c598bb2721ed570d3172494b98b8a9606b93a33d495048aa760bb50c4a85330e4fc504605152da2da5d89513e494b30f7286479571892fe9d85d9ae17e35d4b2922ae3049d9550ba30c6ba661764546b9252465549d8455893242a44689d182254baa9227e61d3932ce702fcb58b713e5d8e620cb9839a862cc324ada2a0af2eccb0731e456cb11674e4a38b78e72f632c9f8cd296112605152aa2d4528b11475e43dc9fa72478698f71825c8d70890d7254408751ce294aa8b50f25dcab9b91663029c8739772e49693a798968d99712f253c2ecb30b23cd150798c31a251d151e413a6585d254112a78ea3721812e2dc92d18259891136372454d13222744488a88f32cc90bf9715ccb9053caf33e1667b94b2ee8aa722ce0ea4945d2962e4e897313a114dc9a135a57d4913f1021962bac39792cc34c65936166a78bc92a166b88cab6a2929c896a4a528bc8752ce68459d95272174454c925aaa8d794930259cc897114a4b45c9551896855b3ad3d))))
(br 121
(k 9 29 0xc903fa6247b2e1b67a95e5ac4b99f1255bd2713e658bf2ee57c9c96d0aa93332ca393559c5c89b2fe0c339c5cc7383f8559b67a8b926a55cbf24e978494b588149cab836d2f266989352725653f17325e2049c95d2fe26c5c9312ae4cd3b09d9514bc3ad472ba4d4bc9692fa504c397730232d5b0b397e56c9396e11613139cb5ad234cb38a3aaa6e44c5991951f4a89251921522c8929121a65c8cc8e74cc4ccbf05aace704ad98b2e6624c09691464947596f1a62e4aba7295835e928c327e5bc6485c8c351c3a89d04325449cb52b6579351b62044ac9f27657c564ae86da4e59cb495f2da5449a93b0fa97a8612b1ce5f4afaba5549c97926a49c9f9413dc5e439c6488929651c5c96f4ac4793f4f4332aa84192b19b2e42dca90ab2f2dd8f70cb92a7385ca4a2f6478b31dc978b5ad22569d89da7e186a18989792565bca199d2ea23492b9a1594ccbc88313a50c7b93f2ea3e82c8cd1551594cca91822e43e8c92fc6643245cb72624b493b57ccc88f1a62ac5caaa5e4ce97525e32ea196915951c468beb5a654c486117e1f4af93b22457cbe93f1923043e89d2762d2b592b5445645f54712b17622c5c89d4cc9d96a1622b24ccbf10222c27cd316e16e348891792a4544588a91029292709d39c13aaa8b935a5c4c489112a2a4c13d45a46187d16a564408ab2ea4cc6499d4d427ea89353024c4b49592ce1812bcac82faaa95e62c3ea8e4ec30c5a8af4d45a53149c51c6197e1725e4548579661f440aae1ce2d49daf61762c4224cd152494bd92f2de1067385ca7e1765985c95e2fc9593b27c2d4d316b3dd730cb19251c668ab1022664492508b2c44d4b50811355e4b94f51f)
(br 153
(k 7 26 0x12b027559102494f525e5c49d94126a0bb112aa89f11624cbe8cb26a336a7a3e4e47492332cbd9af34a61caf8bb3360cb48d6b24a4e44f8afa7655ca0a7a1765588f9352fa51ca093d29e1229197e27a988eb0e94ace717236c4d8d3)
(br 123
(k 8 28 0x304e7332a3a5623cac96d2ce2e4bc93527e2e61411724e4f550c58d6b0b32bc4f4e715d15d2bd2b08b31eada46189316aea762aa4aca08af1ce5cc9a9591929385992b3a40fa9585745c8a922c2e47d48c6998726a4e47493f2fc3d49da6247c1731165d95528eac8eb0274e75a52b27a23e9a9ad1752be61d7127e50493a9e27e2e29d89dac6176bf97d0af55434d4714f4d473941050d553d4638d31562dcb395b2c65449a8772821d5231431ce244c48bb1b64ed3d08f1262dc4f91f18e5f89d8b715631ca38559ce1269185c95e29e598bf0b8a5e6da565a96b1923597d31a5dcab8978db20cb197f2be59c3b8be8b4a62654b5a3e2a2598a1a4e664bc93f29e17947d3517d4e408f5cd3b4f447d550831eaa388f97e2da5e4ce97d17d50caa9991475440a65fb1e2ba938aaa5e4fcab8bea724d5230bc9892729193b504d1)
(k 9 37 0x274a797b15624cbe95532a51c9d95d2fe5dcc79812e67596730e5546554f0b70e730c548b11822e44197351c5f89d8e72bc558a799628c5a4758c910626cc3893146224548b9196a5a56256b58959472d453c65ab21869c89d99e29e9f8959ea276a19791a255c1f44787a8b6b12104c09990e21674f4bb9554e44ad5d157224574685551f42565a8c33a46542eab896b2de5b4e6979326674cc92f3a45e55d53c256748895444e55939c31d4312f29e5b4bc95f11e2acd12b691819939ceb51c7a959065a3e52cc395d4ecbc931272272a796317e57ca193f19e55d250a3912192658b519e1ce548b333a6e4a194f3322aaac93f2723445595b2aea0810a97a566d8758a08c11561c44e9691d25749d996282598d116e2bcb18f5032d5531257ce72d647ca59954ac39c9595d2d23d48f8e953c5553f14159cbc95b0eb4bc32ccf18948c4ad430b49572fa9589d27e2e4bc95d286988db49c2461d6a78b539c4f99d12655c6493f1224bca391f1274ec9c8db2b650d35031d2351cd3)))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x3048014100000000000000000000000000, 0x40b1028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x1448014100000000000000000000000000, 0x60b1028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x81048014100000000000000000000000000, 0x64b1028000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x1040014100000000000000000000000000, 0x40b9028000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x1001040014000000000000000000000000000, 0x40b1028100000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x10044014000000000000000000000000000, 0x8000250b1028000000000000000000000000000) := closedAll.2.2.2.2.2.1
theorem closed6 : ClosedState 0 238 (0x11000840014000000000000000000000000000, 0x150b1028000000000000000000000000000) := closedAll.2.2.2.2.2.2.1
theorem closed7 : ClosedState 0 238 (0x801000040014000000000000000000000000000, 0x102150b1028000000000000000000000000000) := closedAll.2.2.2.2.2.2.2.1
theorem closed8 : ClosedState 0 238 (0x2000001000040014000000000000000000000000000, 0x8102150b1028400000000000000000000000000) := closedAll.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, false), (104, true), (123, true), (133, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, false), (104, true), (123, true), (133, false), (130, false), (139, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, false), (104, true), (123, false)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, false), (104, false), (144, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, true), (148, true), (131, true)]) closed6 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, true)]) closed7 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, true), (148, false), (141, false), (155, false), (106, false), (169, true)]) closed8 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H4.result
