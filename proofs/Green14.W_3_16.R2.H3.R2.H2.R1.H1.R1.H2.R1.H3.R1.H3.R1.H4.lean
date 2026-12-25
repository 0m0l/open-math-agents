import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 6 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4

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
    ClosedState 0 238 (0x8c0140014000000000000000000000000000, 0x50150b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x50880040014000000000000000000000000000, 0x50151b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000880040014000000000000000000000000000, 0x150151b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x880040014000000000000000000000000000, 0x1010150151b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x1000080040014000000000000000000000000000, 0x158150b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x10000080040014000000000000000000000000000, 0x10158150b1028000000000000000000000000000) :=
  ⟨(br 156
(k 8 31 0x14b26e4d46588b2ca274d710e0c4a189725648c6189113259cea9990da3cc65935152be86591e26e5d8cd17e1372ec9a8b127e2fcb79ce1a6688ac8d118613a2d4838971965b4a7969152a58689764bc58a061a213a52d6f1ce2fcf716931e2dc328174931072dca93662daa38d102a8d720ed08655fc286b48a3aca615b90d34dc2a46109328e4689d0d38f33344e8af1322a44acb716615e8383799634e73866986276a3868a0613a6bafa20e39c4ec5d9ee2565f8d70d74bce0a6a38220634d851ee162214bb0913341dcf3296186a18bf565450bf26e25cc497328e30c5b8bb1ce5ac9d8a291e3345a92333c0b5a062dd693a4598bb19a2cabf8bf1ee624624b5a5628e1aeb4a9615e2b259a5e1a66784e9ce1764ac33d4b206618b6a46638328e729e19e3b8469733cc1bdc10368de51cbf0f34bc1225d9ee2dc4bc5f8b50a13dc818b14d43dcbf98e19659ca58bf28a68853d4b35cd5)
(br 154
(k 7 23 0x1b950cb196717f4ccadabe2ce53ca9099674308cf382a2854aea2b6d3864ade15953c738a928691897863ab2b98a393f28a6a8ad95959435431d236a45bc11eeb8c7276b8a9e7b95738230cbb88935651ca1864864ae2a297f2ca33c4aafa1ee53c25c61ab65cc818c72860ee40d5f1734fc13aa78c72869182756f28aacaf215930c698e70a90615bd033a450d37)
(k 9 33 0x2fe065ab2e08cd1c14ac7b8d130abe819a618f71ceaca766d456d5f12b17640c5796d4bc2b2998d11ee2c4818c73625b4959122da2aebe9522b69f85fa6e0cd1a264b3a1670f35fc489432aeac82a4bb18632cbf94f20655c6392b1a6254508d15c406b57c9dab231c958612249fb222564dc54aca19e286aca9619a1cca58c926e50c7b94f2ae296a99650819924dd2f13725e5b8be9855649faf20f625e5d8d72a656c4e8b71163dc618648d728e2c4ac8b338a254d08a919e5943dcd34ec3dc4b8af19e40c639ea53c5f8cb12f1864dccc89312a65c5f8c739c40d070810690f27b8cfa0e382a586195e0d2638579960a14bc41cd336a50cce8bf3821924e8649a20f2588aa1a6324c892f30652cb28b117e31c890c71a65988395251d2b0ceaa613ac995919225c5d85dac62a4d397f19656c819433cd691990e741c30d432ee694bcab22842fc95159324b695733aa2830c8148c48c61362192615913aa145286ac9796044ccd11332a417f4cd451594ecbaae213a2f29f95f2d65dd6f05c5335147b9433726647995b2d61d52f097a7653ca594733a55cb594314541cba8755a417e34c4cc3247b9694ec5d1a2a297d0a966423ccb2d61d5a1163624b2820d3b0be21c588990ae3cc4797512a50c4f96b28e2765993f0974cc39c9998617634caf9471864ccb71a22fc2eccf13f41c34c9f8a91663345f99615b2d458cbb1a6818698e748c2ec619b334224cb58b32964ec58d2f0e732cb989da0e344679430833dc22c9d9a648c2a4aca0639aa616f40ca28b71a6206a987ba4651cbe98131c31cc48d713339c2fd690bb17eb293b4dd5501e46f27ecc9372966445b8d10ba204d5))),
(br 121
(k 8 25 0xc93d4b68ad16e2946094909f0c92cd45182594cb0ee2ca3685ab5a12e3c8a994922c6847b08b5cc1532ed492e61e4b2a16176918a48d60c12de5cc972ca5a4db93914932d3f0186abb165a4b2a16614a78b286d5cc53d2327e75854d8524635a6083bb663557b4f40894f4bb0fe56c5b9632e630c6bb220f258c9c89cb529a813ca9b0a51cab8a13226646a89716e2d432c5917656423c509865885cc7917625c608e099228aa48b50af3545095232a0612c46a8da2145a8a51391630da25c2b96f15e5889f33a214b2b0a5242d42e9024d4d31a52722921dcd293733e2d6b193f0a54e47510a1a65b84b9525f854c5f97627a42cc1aae624b28a7b1e27c525592e64e42042ed851ae2fd6315b1762b6ac95e2e62f6ac8631a154cb18eb0da69857952978a98bf1aa5cc2fcb49651ac594eb2b22dc22ca993534c3325da8a28a22d231531ecf7)
(k 9 31 0xac86a94b31255c3362bcbb5149f8658bb1ee1ccab94f15e2a46795a30a9ca4627ca38d709793d0f766cabaa652c9b9672b26b4a39a62b2b98ac891aa6b58bf95912f5b5630c6864d4b27e4e4979ae0da6b8a510a634b731e5dc579576ec3dd9b14b32cbd9450de5646348134c548cf1ce5fcb5aca0a517e66c4b88128e63cbb98925e55cac967306514d31aa5fcb5a9212366cb18d756c13a9186d0c289d1722d4d3292324ad9ae3d412620c5c8a717691902354c30bb5a41063585397631c6089f95a2c6588598cb1e49783058d21c32c3a97e18e58cc30fe15a296408cb16625c332a289ea964dca497631c294bf0bf2c6498ccab2698638b325e60cb988b2ee67cc395b1861169f9630febf8b18bb296296c99670c6a964fcb316331c64ca58be26e31cb793f2963989e906738638ac835563524a28c352c29d2f1635b410e5d9595bc525990b994a2924995919628a3699934cd742c58cac8d335233a9ca6a19727c565470b9a8e4b87317352cdd8cc9922e651d3515916316ab9a720d5304bb14517658c6053515b5247b8caa964e43256953c5645a54716634cb986d2fe6b4649232729e81145a94727ac99ad28a0790f62d4a11a651c608b1174285a9031cb55b4a516b4d414ac9819ad64d5651470cb27c608c91ee3029e8a2a9618230cbf93f594398922465acb28be1ab53ca5a721471622940cc81142c98f73224d4514a38beb48c08971472c4b296310a29e9c9911393dc8b614eb)),
(br 106
(br 158
(k 9 30 0x75a9e2cd4b34e66c2f94a14a53cb6b1e39ca1820cb78bf12ea5ad61a75ad871861bc53d4716d14b62d2d03cceb53db517b06f6f459d151b551ca599318603162ceb2de12ebb8b757c28418e819521ae659331ee296698f32562e634ceb4cc5998331e3cc8997b3627049599b36a28e2cc9997b36ab9ae22e66046f0eb1aeb786b8f71965b8c78f716e3cc899a22269f852cc399316eb68c328ea485297350c1aea5875a8eaf8af9375dd650b8abe2d69b93336a30cb98b6a8637e67d4f16e44cc0b7209d6c46882dc6049752c759432f64ac79ae230c6154751461c5b55f1eeab8898b70a95ac6b8af27e5dc618eb1031d5552463265ec7992b18661c63cb28eb5cca19710eb57c2954b057b0267ca5a8e1862aa81a2615561c2855f296a286d4af28a918b71470529d6b98a2b825dc614228aa26e898c08de634aa84aa462e25b9a614a2ecb585483293e5c8a297e1765b9ee0a952ca3854b0255ca4a5ad0807a01357caa9e6da93f34270cbb94928e4b431c9fa6e2e6c587598b20d6b30e35c698c315f3162aa75851d6b30a5cca4ada684e18a3b4e28e9ba0628ea28b58cb28e3ad1316b1473ac698cb1eea58639574ac62cbd99f2ee614aa9132d64fca2a460d344ca39232563449f94915e57cb58cf16632c2bcd72dd89)
(br 194
(k 9 24 0x872844a8bb0a71862ec3dc7b12c5b84e95e0965286196a1760092ec418e70bb196578962d49108a9225f85384e85725c4388f0d12146b82e922122369790d72542ec294a71647042c90630814a5395529240c3f8b22ec4e86d12a3448d0a7ace35c738eb0fe31c3094b16e44c18cb5176292bf85a8ca2fc6912f12330c2948712f2d62947f0b32d43ad7f06b9668985e4612545acf70244f734c798b32fc990b744c5b88711e25c7b8e71e631ca387bb823444193a1644882345f8cb59c2fd2f16e578274b318e25c578830b22fc7b83929430c5b9423825a89d92b1d632d7f1e40f27582cc6134c658b51222fe818af0f72fc798309ce27cb116b1864acab8d30a2ace588b708339c274d727614529c29c953ac3165d89d15e5e43c89513225cb985892b3cc758a13dc9f83ad6716248cb593b51c1ae104bb2d64fc1fceb0bb1641ecb10b13dd130bb1622d4368b318640c2ec618b513a2c4af16e688b28c331a34c15e4c8d31344e9035242fc7b8cf9862ec6885d12a2948d1dc1472aa59d3b26e50c5f54b0c75ecb5a262bca492312e3442f63d88994b5ac198c30898ee5d8b5a5e0f62fa060f62d42c4bb2fc1dc52d2339c1a24e8830d629c298c312a48c5f8af16e4ec9b8d732ccf)
(br 164
(k 7 17 0x5dc6b8eb1e64fcd0ad6342b1865a6625e9d94309d14e9586899e13a21cb29a11d630c358b91a2a581c94f12f1dc4392b1744ec3ac979a234c3cd4f15f2969584396e51c4d05ad892865d8d30952dc34cc714330ecf9ee2d62ce09a7b9761ee6986899667c9f85da9628e5a8c71862cc3f8624bb39c30cd70d333cbf)
(br 188
(k 9 22 0xa38ab8698c71862c4eb0eb51d7306b8af51cbb2662e63ad5f27e514d69433060ee978b595552c1ee57ca192f0f21d6a58950d32bd7314b30c30cb70eb5b42557b0ea13e5d8ca32c2e4978bea263dc4a8818b99d6d58751631765f41d64b8f75aca185d91a2c6678bea7e1155ad4b28e178be8af97d16e1791316b33ca3ada16e50d451351d6aa8548178bb1bc258d716e51cb89a73165158914b1ab18452c8d32c1ec1ec5da0639c798d59d63567b8a61761764197b16e34c3c8971135544a84b96239cc58bdabe176978eea78798cf1221ee4f8951322841e6359662266584e8f729c28a6791352c3ccc3097a0632caf0b329627c4a9352be29c5788d31c4d4be8f722648c3dd451474dc244cfaaa2ca57d2f048ac6a58638a915e9f9d62dcd162c9f34c5289126e1a69987907b33c4a93f12e12a5786884d13e7b85d8f72462643c92f27e52c4189522633d6b0cf2cc3dcc709f1b46185799614a2c4639ce12a33cd70cf2dcbf)
(br 182
(k 9 23 0x7b85b06d28e2a46b97358c16ea59660ee9ba2a29e356a593a0f31bc4b8cb18e0de738eb18640ca58d71032748709d44c0de2fcb905f5731bc7707230c2fcb703b8a932e5159933cbf8658ae05914ecc89d19625ca28a963c44c44cbf27e132798899d64eca5a8e28a226a38cb2ae50ca58cf382604a50b90da1ae3aca92fe514ab94b1452952b5940ee5485f87b867b323b8b20ee5c9d535a0446652b16e284b1030c59942c78a11ae4fc8718f4bc5b9472968a8a3b8210e3dc5d8b7382e4821d7f256b2852c5933c51cb914b28a51c3c94a31e3165283b99e0b2a7b1a0591eeb995f2864aca28971574bc2e54b0c70ee4385389725a5cc5b9132cc1a65c91553c6104125659c7397d2be2642b80914a21c284f719e52c3693a0de32ca583b94f28e528e71673cc2cca58262e69581dca51ac2e56b0b32dc2e4972c45ccbe8c316e51ca596b12e0ee5a8cb05994a23c4c95727e25ccf18e5fae218b29453d4712e34e63cd293b5cc5cc9d1140b7214a1162274678a58209ee44c32cb10ee2dc6b8cf1730f753c958eb1e6514290b28916a41dcb129e1844c98d14204a42865164a917e1761ee548d316e33c618eb13e35c8188a9664ec21d830b352c9b97204baae352a78678c32646d26e52c53ca9142705ad15f1b555c5b98b05fae6a39451ce52d7162413a28e2fc61704dc99729e13a50852afe382d684eafa1ee2fc650f74ac0d31d45933c2845b8ee3621c80c257c5789d31e25dd92fe1dd712c495)
(k 9 28 0x11313b25e3dc9993f29c3f84ad652ec658cf1bc899521f41bc3929616b0c22d4a927ea78312bb93b0c21ec8985792f226598392a45d05d8de3cc9d0a90cb2752304d04a5f8678af17629c438f713e1e47503b9a627444cd727e5b8378bb9d64eca28999ee3cc9184b97e276978b73445fcc48759a2266678689720de4b86996e5881f46f06f17e2d67b9a20c2dc868b662d64e837b1e1a21f87586b8bb29e33c659131bca90bf6042a4a290348c1d69796207b875122b9b1a2e86996e1885b81dceb1ee40d232d62282445d2ca2d65cc2652b24644c770a610a508b116e32da10285a10a12ce44c5f8b348d890e0a46e28d0b6213adc8548ba1a2c086f09d1ee5b8390610a92747b8bf3b244cd0afa0bf7045906b2c4951812ee48c818689d64ec8984ba9e36a95861cd31ae3cc3c9031774bd73199226184c30910d22e8588592540f71f5650b12ecbf983196255a10990b7274b38a91222542eda109d3dc1e4590791743dcd15f535))))))
(br 99
(br 97
(k 9 24 0x4e8c9a261722d43a85cafa27a5d94f40c4f52327e1ae1acd302265cb16a18bb2c61ac3f84d5131261ecd311e66c9191614752c919430a658c5d88333c48c9e9ce25e5cc5a9ae1ac9193f2965144b8b32921ec274e711e328468ea33d3b17319220c4f88b2fa0baa18931bb4b458d7f24634caba5609d34c4bd031471949a92b14b20648cb93321ae9684e97614b40c9d99233c6694e3161d46989522a18f0bb62d0307e284678950ae2cc9d0751ec9a93f28627c959a213a5b8af07913b0867484791519257c4b8b7142668b1aca0933a52b2f2184564b192b29c53c9d0932465bc648b72ca53c9fa7a15e61d2f16d115564a499b28a48caf82daca5bdc9049a561d45387b306564679a640d070591452e4ac93510a1a1174750590ba5a83aa5a27a2d48308512621cbc92f07f4d49f0b927a648b293d1925e4a113b17211e5a8b32ae8a89e88d2bc4f429cd10c232424cb50a72e4a797f0fea38284432eceb)
(br 53
(k 9 31 0x27a699872de57d2b26e4fc3dd630af62c3184692610ca38468b744c4788997329625c4186514eb585ac9592f52c6912f5ec08d35c872ec14c9f0b182f97d35d4b1ec44c1266987d0921d4648871663385316e25634852d135ac1cd9b15e27c5d88f22c3365acb986312630a898959767b89f0a65eca3a8615910644d872962bc9f9472fe2e44b82d51311e2dc3d92f28658caaae69d833e5999925a57cbd9b34ac3f8970a623c4f8930b321cac9ce09f3dc738970b524c4797e05928a555851d22b21947912a27c348710632a45f85da862bc5b8a119a6584d45b8a12ca44c4f85725e5ac44d3b3dc578cb34401b0965b8cb31222cac94314b1ec319a60164d329c95b16334cf8751ae1cc9d8a92346249313e3250704691352cb58e72762eccf0af0275a90725d8b18ea1762e90e0ea3445098524c15d350d13242bc5944b8d31765ac49a7a5f4a5029c9d2e45d8791922a44a85494a14ac392f2c628434475234274528cf0492a43a81089bab244c21ca94f45089e9ae298369b72be5ec8998b0c63245788f0468ca41ae607109532c2982f05916550caa95e14a5da7a5f42354533258c2a44f4a50d22d6b98bb1723246527c20c294cb0964d4af89341d031a116315e6252b25a6d4a39990af4dcbe823dbb26a2262997f5cc1944a8cd0e25e47b91319222c57832a76d3858c654fc4ac4ec9326e4fcbe88d2feaa8b9abe0730f43888d0f61962b84fa5e13e899a2046aca6143a8ca344aa8beb1aac8538a511625c418d316a24c57a0e2be2e20d15954715241cb785d2bea592f12d5244b4c92aa206ac88b0a728e3244595e2e25653f4f4eb)
(br 163
(k 8 23 0x2945648716e6fcc185d17944c40cb52923124a8659d23342741a66b9a752c34c6589344c29cbb28648d3d05d869a7a29c57a0622c9fb362061962d68191316e9e8af16958ca1840d132ec918a62c634c2dd3712645434d8b0b2a2645869af63345799b24650d730931732266994519a52ccd9632921d4918bb4ec30ac484fabe5ccb599b0d34eca1a9e28a5945788716e4544f8b526a3349d9a20bb27614d1333c5cc44c4683a49329c4585a8c63442f83c93b32c2a4cd5946488729e1e4b193f0fa5388b0fe31658cd3076324388970c61321fc5c90621c8982f0be4f866cb295e48c27c9b9a614d150a90930a92145c87f0a944d651421d434d1509321c2f2468b910e57b1219a5d9d613e2ecbf)
(br 75
(k 8 27 0x145164c58e91d656424d2d0795ac41c9f19203c9d6538a51d23344389513e2fc5b8ea2d65998b2fe969932ae5ec53d6b3866d4a297d0bd9d62ca96b3227a2d8a58c214a65a0612652c8b05d1075ed1519f10e16c32d2d10c0ea81b0e1961d44388327433210e4e8a11a681a860f29d87589526a2d45288b0eb1a64f85b93a50c2cc5b05918424cc90b32ca27c5b8ea13e9d8499962fd1306993d52ccf0ac91334cb285b2765ac648cf1669f8c984992d0c24ec52996274e708715744c9b96f14e2b2a188b27652c07ceb19a2fcbb)
(br 31
(k 9 28 0x7b913068a26b2889b0a1b4548952de454f71aea58898b6132aa8dfaae33c8394333657c4ec4995726a57c839634ac2fce70d31ec28673a461ceb58a5a060198f65384f9ee3341d4e70e72cc554c09c90f252c4b47d24c39c348ba44ceb155075664bc9372de62c5553b0bb40c3dcb983a9a66bc6687b886be83a9d612a9e85fc669961ae5d84e9a621434c5d16f2ae32cbeaf227a75a8a0d793a4a98d17e0869e8cd25e1ae5d8851ce3ac3a8ca12f5552d0bf12a8984e85c9261a4aa85916e1264c85c88f176274850752844b4a71031962eca909352424c6b8eb10a34c5f84ea564bdaf0b911410cb1a8ab287b8669130ba49833c991143258507529c5089d0cd07b2a49507539cb302cc872b24f4c585c8b98a71ce5989f0d12a4eb17e7b8cf20e40c62c9d10335c4ac6bb0e18b52ccb091ab29f8ac8b712f2e42e9a60ba564a29074ed156240f62464b4b9a5625e2742e8c09ee739591231fcb314e1665ccd716362c5b89692617e35ccb2ca31615c9799b196898194cb4ec32c3d8931761e503059a9667881a0e0711264542b8f707539cb316a12d24c2647b1ee22ca712b2ec52d073ad9f)
(k 8 27 0x9187382e87b2b2285890a67593510a2d439ca50571fca189d16e33c838d7189189174d30d32e24ad4b0d34bc1746794b40c29c468d327c12a1fcb30672ae4588f15913a3d86316e33c838d312b17e33c479351ce978d7059a96555030af3dca5a463345093f2c612a2692b2d64685b19a2849d9661452cd2f07b41c4acd709189a13a438a12ec25e598af33c2cc11e5991a18cc90a71a44ac759071712e4538bf1ae10e5d8cf22c3ac19e5989d2be8a9ce1321d43dc9d25e25eaa949142254d305f1665bb1208d1d44e83ca0635c48ce708717e5d8b732c3acb585f94a2742992b1922dc658cf0cb1d6818959764f86b8d30f6a18522b267cb195f11e5ac4dceb27e2dd650294d31722a44188516a4d43ad650ba1d67487595f2aa8192303c8131d27596510624c7b0d335c5f85b96629697ae633c738bb196968aa84d4529a666c17e698f727c20ceb25eb9875b3e2cc498cb17650d13))))))
(br 92
(br 154
(k 9 30 0xa296735ad09c91421e4a78e927644cd4844c5f9151a62cc5289f28ed08b1ad2284a48af2e24fd7d0a493b35240d692e22844f913694cc83a42bd2b133256b189797651c75a924fc5ad7314959c08b2d41f52f58c569031d659d551434ec094554930fe898c5a2ab28698c58d71862cc6887115e1fc5683ead65bc5d8eb08726424c6514a1b56535a514b8ab21a91a91dc738d12924bd5537a5ace89c53824bd592c648ca197f33630c3c8bb29e5f4bb86520ecc92b3926b4c596928a2aab3971274664a7b9a1992d6735131ce62c958af20e1a6758d128a5c4b116709596717355c2757d58cd393b6a4a196f25e1692751329e514b8b6a1232e61a69593b09d206a78d1554d6822d552fc6858b0bf5148ab022fa0b1a26c598322c9d8999d24bc3265ed4759c738b8abe5bc34c798b320670458a8a10322c206b8af62cce48e725a6a54f13b20639d490438bbacabdaaa25e276b39132e24b4aa97620609734d131ce17ed6b0231635c96858a761623cc62c9d22cab84584d41c22d45049276738d594f0e91622ec8992d2465fd8b40d590d30d314a5884d15227c5d825c7d3442c4710e9454649d6ce83689d14320e2f6819a621cb386b85b9a6898285032a420e69a461165f89796625e44c5f9e606b226bd9032d6cd82289d226618b59ce1334bc898cc8d31525f85f91e17e4bcad0ba2c41dc5551340c53ca195528e524578c315a33c549a25d8388c30a534c29c4f9622cca49551a24bc25d1308f15e5d8748b1116368a93ad79)
(br 138
(k 9 30 0x1570a38d36646baca53cbe86185d86d3cc6997e2ca0c927d7d15f5cc9d94f3dc4ac5d9031d65ed4b0c302fca715eb294f0da1265a8b1164e90cf17e3dd550aa8c31922dc3a4b6a8ecc8c4a962aeb79690b14dc1b54529e2285545f86520e62ca397f2864ec5b969296b298d1320b55557d3b27344e861861cb59e61fca58af2663693b17d3ac838b9a060da678c597d34c274a594f17e34c5a88512629cd70d68da4ed6f5b4a2ab228e132ac95513e2ec5953714248dc10bf1623323cc979071d608b2fd432ae1e6a794b2aabc87d0520cf1bc4506d60474874b821d6a38c5b1a5a448c246aa98633c648bf1ae194839d939a7049dab20f2aaa4625cd989f31a5f4ea9cd38224c6496b27e246ac843a06155206704c596f31a5f4b593f165b50ca55ca394b2766a483b1246857d8b12e3cc599593aa316189370c93ac50a7a17d2b21145fb5a5947999d0bb35da107989e91662cd733612613e6b92f0f6a5881af612f2cd2b0819ae1bc998f32ec13e2dcf32565f85da7619e91849a0e3dc759520d30deb285945ad55286e29ee2ca1267b8c910e5786996e0eb594c318d27653ca1b5a16e838698819862dc2b89f0230ae7bafa0b23dcbf0b18bb15e324c094f2ee81881a5e2fccf04d4f4d1)
(br 178
(br 82
(k 7 17 0x3cc34c29d8b5c41acb322c9f8699e66b8459621163987992e33c1ec29c2912e5f5071ce04562cb797d0ee5acf70b30ad4ec738b108b4f4ab92d25634c34cf31713dcbb08b13a316128771662929b8b99975f42b4b9b521ae798b10a58a39166b97319e2a4ac8872264b49fa7a08b34c9f88741d031492e62cceb)
(br 88
(k 4 4 0x4e9a63786196e0de2dc6d)
(br 90
(k 7 17 0x51cd0a7a07440c2c856986748cf0f2292a584984d44c97866493226598cc8b30c35249f1131d24bca58eb06f21d6b09319e2ed5907709f35ca900b2839166985d9ce35c24cf32fc2646183799e4ecb788a1a641c40ceb1e604e4389f25e1fcd1)
(br 50
(k 9 23 0x34c5f8a70a71645689f2d60da65c1dc9d40c34c2ca0e17e274e70b71a67b8619d62bc0843689908a2685f8f709a0ee69a920b730c498bf1ee2ec2ed6b1732cc6111317621c738eb13e25c6f0a49eebe97927625c61a8a0975146197e2cee09b52266a451c8997d15e81881ad6564176798eb15934c5f55f2e62664ec498899d613b3a25640ca2ae21a65b83797329627c618b72f21eeb5a5e13a3f9a204193a2bc1649728e564d31ce3ace9137126173296c784596e44c9b9a62cc739031d622641cc090328aa396b2b29e8568799a224c758830be2cc2fcb727a40c7488b2a42ec4689910a1e49f87f3aa24c539c109334c50ca59475c41b45f0bb13a29c4f93f4ec6646645b90e24c9f84f97e2e22781b4b72d63ccbf93b2862cc9f92d44c29c790b58bb664539d50f2be82c9d24584fc186a593f2dd7109934c7496b2b2296d684fb0e4dc2c88a35a17eb885928e3a4af05b93e50c4685f276206578a70b72cc2cd2b17e11a1acbb2a4d7)
(k 9 20 0x1a21a252c798a5a6eac8e715935cd09710f30d752d470bdace22c9593b1ce3dc270b8896618a394b1ee22d790d7186b68b3a920d3274619571a22bc438d79ee5b83783c96e6784e87b08a14e3dcb585d85d92f29cf310333c5784e91330cd1024c4c89a6988f1867584ea761a6564a58f722630c4b97e2845242fc56843a92a3851d132d63dc45056a92be82bcbf15a3a4349265648b0bb12e2bc6d09d0d33dc7995915e1b42696e0d113a798cf12617c5093b11620c40c799ae39c0a8691d6548aa8f310e2bc758b68f31843dcbb1863a52b0bf09d14e3cc4c8a11ee698e71ae0d11bc259760d11762a43093a2fc1505f9e62bc7b88b21c34c265032766784e96e16e618ee29612c438439762fa33d1325e2fc24cf71265f9771d64ec9592f2263dc24ce92aa28e6894934c51c2b49d10e4ac7384c97e5ac6b8569763185d8f71b411a5d8439a21a45f9521261dc6193b1d655c5d9a13161b46650714b51c74ab203d97e698f7276554688cf12b2a41a4678d144c9786d0d330cb709485)))))
(br 162
(br 190
(k 7 18 0x1e4d156439d491d61a63454b0de2a45f97906193a1847588712e1645484a1525e45796d0f26b85d0872764ac13a81a963acd08234a71762dcf71ce1b42c8679520c22ee4e9ae1e61844c8971a61bcac8c32fc850e713a34c2746b15a3ac4b8f72b2528de5c45c49d31213a68868abe58cb4981362292208613421a2aa868ab212e2e8688f266455)
(br 82
(k 6 16 0x2ecad40c53cf314b35c75875b4213ada86999f3dc192b8baa25ee099d1525649b84ccd71a652c5889f12f16281869a6e152738699d62567ba7a17634cbf029669a0648d712b251cbb8b730e4dc6b85d9ce4eccf)
(k 9 31 0x3884d25668949159064b32ce8c09553926645490709d674798cf3445c5c129e4ac6954919f09d07993a6893d2e2ac8cea8e2b2276ce98633ae08d2a92e286c44b88d15251caa9a54f45d15a1161591353d17140ce282353d1ee3cc37ad25bc3262fa6e0de51d4f15958c4f4b70aca062e84ea924ac5253b08d7045646652313b3446494915a1745b969555891141bc2e81d93a58c5d8590d234c3c8af12e61c378a390a2284e93d4ac2bd075c425ca906055f2c64dcaa8710f26944535c2759d12b6644adc117e2b56d1c511663c4994720e175717045694f30669caa85daee296b385ba5e246624bf1c125e35c5b8f610a1165d9671bc52ceb056a46588aaa7a20e4cc818f31864f42ecd10453ac5f82a5a5790142b191a53cb39695e5b502c44c8977149587934a52433ca908222858b3213d2a5553826d4ce83b88515235c3f89311627d070312fc56b4213204eb4a40cc0ae2116ce89e9236d44ad8909d27a174ceb261642484e891a7a5491a1865b868a76132b689db420e7332ac868ad23dc52d712f213d3322e2c493a1c45c579714b68b68ba1e41e5a11142344cca59034f41742509d24d4909e99933a5e4c49471863ac5d88a1fc4988502149d14713468ae25645659d2761242c8a92921748d3420a8ca08a0bb35c5989f17e194819b5032af22a42b2b39932749584e8cf2e29d9a213aa491a162d096d1421a81dc791422345689d10a17ecc937199134ce86899933ac09c12aa1623320be4ec3389313e2bd9d10a468ad17e4f4e088b2e22dcd89a113d1755902c445714bf97904f54752c22cab93d26e605231925642299d23433a2285d3ac12322d7125e39cb499d3323adb51694ac9d86886891a4ed550229eee0b1205d6844aca59031d64ecd0b12a48aa02dcd7274678c928e2c410cc31ee3acd087111434830c9d14e39c7b9a112e1bc3f8cf264498bf0f22b412e2e8b719e274498ad21461)))
(k 9 33 0x19e5483082ed4b1d2548d3274618115f42a81d0bb9ee59c9796326e2fa568e91552fc83947034afa9d94f35a5c432a92152c58a585d97e1146192f31644c748aaade074ac96a2f2554978451644fc5bca91592ee2b2188e71e63ac7b8d32de5289b8e7524565c51135e4ea955171154c4a7a10327a1f442b4a1e62ec9e82517d2064bc9bab2184114b717d2fc274c317927a2e8cf13d3ac9daaa5c4d102b48518666cc4842a565ec30c54a464fd5535235e2a9792261a2da8652e26b474b320e72a4b99b513244cac8870fcb32923dc5796f0871ac2ccd30870d65f87119215218b1a16a4e8290b5152568548597142a8a491a0542742d05d0d43ac5f42ea92284d494f0d325e2c98108544c524355e425e684852b20a4569372f222aaa1a12a53d0ca069524758d3246564a397725e0b57104eafa21cd11342fa54833c358ad256174da8e917e3dc9e9522bc758d3292d292f18609d19e5bc978bf0baa48a936a2e2c696a0ba0312942c97b1d651c9e98b17d5dc618456957907496acc84e9796256d07b2e2664689493121136647593718620c958a138a525554b40facc86891a2b22e9d539a6d4b493d0d240c7498b2f25b4d09ad2e25886d)))))
(br 155
(br 117
(k 8 22 0x6528e6240aa4788d12a688539321663f8c496213d1a2594b487f0b15ecaf15c1547317d2d42929f963246668b18969961f814e9e836962658a90fe6645a9631323585945787b3445aae61622ccd309916a2ec898e90d6254508cd0e62947703310321c528ca5d8e925e2c6599130c61fcd38732e627e6683d9a62645895a0ae32c12a689a64b45787b2061a62bc690fe1663b8bb24c24c2e8a112a21c2b45289332c32d150b30a71ccb10ac9a244c428a5296b9815cb315a668588a519a4785896a1962345a8630ee4cc5089314a334bb25c0751e5990bb14a5243483d0ae27a498a108d1d47495e6483392f0fe214968329762d4334ad12d32ce7)
(k 9 26 0x25e599ae4f92f2dc5886d1520fa1944b8a71665d8771a2266668c914b0bb0fe6b97e25e44c570d30d72ec358b150c195130952741057b1a21662b85ba9257c185330b71dcd30de2a4538931ec0b7275131922d45499316230635a7e2bc2d41ae568af14e1dc35c4ea7a524b386313e2c42952f1a25d83589e9ae29d4b1928199b11308d2ecb99472866149798927e1ec64ad61769182262185519f06d154b59491cc1520c25246558d8918519c2a4b71450b1154d10d325c1cd2d08d19a34c96a8e0e69e9760732fc5ba7e0ee2865386b27a48cb587f0da40c564c90c92dc599b71324cc9f8952741fcd72e615cf30d3027cd316e2cc2d8a91a25aca3a26a58bb15e678798852be1d4bc94325a51c5a82b0f35b4539152aa0da1d9492965dac625c5697327e2bcbd91e05d8cd1944787f0b6b18684bb48cbd9991260f30b3274bb154568aca861ac3c85fa5a5cca593f39c27c44cf30de1cc2be2442557728e6984e9661b4968bb35c2749e9521e629cd109513ec386b90e05ba26698254f34cc254ad0761bcbd94b0212a4970a49ae3cd3f0bb23c274524a29430d1564194ad2ecaa89509f2a421c4f96614e2b49f94b1d21e4398951663a84e8bb15223ca50bb4549185385395264844d3d14e58a060d60b2a8e2caa4a7a344649232aa14e60d5913d4cc9f94315513a525770a731210e3d95a29274a0627ab595e13d4cccf03985713e6997e09d08727cbb39ccb))
(br 162
(br 57
(k 9 27 0xaca865f8d308d35cbd9070b15656912e33c564c30d36bc60da50d332c5a59b17b2c62ecc98b73cc1a6b196559c34c7990719e62c61a5e05b9a6564d7b561a6418932ca6dccf8972fe64cbd8c31969d86b85d97e1acb299b19650c6195914333e30d3b30625c799ce1ab4ec4acd325e594eb097834d2b33e41d652b259d691222a4594c493b126564529631064e8b495e32c4b9af12b3cc73ade2c632d030d5999564bd9af33650c4997f2de5b4bca662ee25e95aae06f40cc493d126126358759860ba0bf4d59d2aa62455065a7a6045494920e2fca5049a7a6b89e8cb2dc196688d59623acbd93d3425c4c484d0594555957c16e2ecf720e3cc818cb0c233c2b4950e258c3c85d90e15e108678ad1541ee2a97e39c725890d39763cc4b8551153445eca48b31ceb293b0f332c67907206cf8b39992ae5c4af9631a22b4b293516e21c62cbf30c20e618b70823dc818a51ce2cc1bc790c32ec41ccf274132c2955067965312658799764ecd118545475ab22b26ac67d2b2062844e9aebe82dcf70f72946792b26612e598bb33e2a433e33e6594a27ce70a540c75860cb735c2f60b134da72944e86915258cad0eb30c20e6985d9ee40c588a50cf2062e8698c3176b188190767c2ec75869986d38ad2f615a2a4d724c63c454839a116e2ecc0845554af9572de5ec335651331d640ca92e22cac58595654b0f303cd9f2fcbb1a65fc41ccf0e760c62d031d61662be5d8931161625f83096e39c5785d9d67b8234b6a2a2aabe81faae57c07cad3342ae818b69ce6182e8590e22b44e9a52da1bc6683888a33c5c4d1382604c297914a9e81ce5d99d08d62c8b0f62dc62cb108d3445bc69a762c64ecc305bb0aa58eb56523)
(br 71
(k 8 28 0xaf57c4e8eb166554196614c097915a2cd3d48ca188194a1629a861afa61c345632760974d52f0a389340c3c98752c294b717e13d1265d8b70ba294f70c341c3ac7b9ce2ca2469e8b113a3dca394315552c9d97b0a192e15e919552961e6af9031062a4bb09e9a256850d3d13a6487996e1e62c69197e14a50cab98714348cb797b2aa52c5f8a199a2dc9d99613b30d070659d615a334c327a73ab21061764bcb29e614e1e45488b246758539ce2466593d0f750c2ecad28e25c838b18bb40c3dcbf1bc2f21a42c4710d614e3c89914a2a437a065245f8cd30e4ec7399e1161962c4cb18629c49881b262355f0a655caf05093532c5d97d2d24e88319233422d232de52c9d8564f30cd3ac9d94b2ceb18798ee1432ec9f16e09a334bf066986838a78bb18625c5b8bf2ee4ec6699e0b32c4e70b71062bc20d9b12662cc187b1161761d659a9650c4b93b3dc3b)
(br 172
(k 8 24 0x40c62d332c637a595150af4ec1357d035c528829e9351220454f464b0a5f41c97630a2ee5943dd23704be93b33a2fe6891518639d43052a7aaf854a9616619641c3b8951c4648a91852ec0523895a57cb2832c5d8c36157d0be8af1862c4999962ce5d93517d3dc17dc10f74ecb29a21c133240c6597750c918f362d2f2ee6bc659472be48c7b95704a8e2be8588cb3cc27668a6635e2fa68a8608331e5db7e2864ecb79872c610c99947246c5865a0e1ce3dc698bb2b59d0aa96930a595674f42942f8619a25c54b0711523cc698c319e324588f722c594b727439c9e89ea4657ca59d60cd2ce2dd3d312214b29a533257cbe83917f67459)
(br 78
(k 9 24 0x3249e8b316e3dc9d94709da92a586896214f4ac3454b1074ec4f5470a9276588688a49925e52f2340cb524e711657ca39c124616935ccb06540c5986b9a6358bc8f21862ec8329ea5835ccb1862bc5b87721c176469a20d639cb119f1633245785b9667b8a395725e5eca792b09591a6895f3cd7115a1ae34c148d11ee4a85d9331961a67b93d6e41a25d8af1a635c598871621245494214a1a64c8e20d74f45b97938259c5894701d9962ec2a49596e33c978a11621c435c4ccb71a658c9d99d3021c4588972954b14b41c40cb48de25ecc8819a227a4acf30a504b94a1c4798c30d65d87f39c31ea48d13dd6505b9762549996316650ca7a9641c91841c2514b52448986458a490725c35c790ad55c3b84a99e2bc41cd304a9a62dcf70324f763cc19a20d724c838af14a3881ec57cab9862944694f20ea58258cf11a1e58315e19ebd8bb0ee5fd030699763445b9071ae2cc678de0770f6264b289315227c379a21c4f35f42ec9d88b0523cc4a8b70f221c5e4c31922c6978e70e732c59ccf12b41c2c5030f335d35)
(k 9 25 0x2b44bca506f2a5491221c44a8c31ae1e42a41d8931671bc0827ba86039344cd13529475d9905697e40c528799ee32c1521c99a30d4912217662c65a925f859296294a3871041344698c32342ce5f8cd18618f57cd1296128208a519a1085ed433064bcbf8d335d6539a0d11690a9344415949198112ada94f05297f1845fce08b70944883899ab682942297625d85165133344648bf33e1dc5782685f84a798a3af60724cc979ae1662ec610f330c2ed2309341c2fc7b8b324630ca59ce0cd3cc738550f2254b38499ae658b392f17d3dc1554b34e5ec919d626a0fe2ed7d24632c6ba0607734c458d72ca0de548489ee324254af16921c184bf079152268578d34bc52ce706889a91835ca92ec55cb48a51922441dd7735e51cc494b3342fc6b8ba53af20a525414a1e4d31861a452c590f7325711d614a66864b120bb34c34cad33e21c61869abeb285954b19a40c3255f52457ce70bb1ae1326994712a32c618c90e733455d8561c40c17ec3a9657ca915f1926847596d2de694999570b4a86b28d716e61c2c9891435e4af0c348d3d1350f71e43f8cd12a48cb681e42f23c932688550d1244b68d75f45f44c87b9a26484c9031d639c798d710622c6587f0e22548512b1a232c2cceb0c940ca59521c12cc418eb18634c498711749e81522e969196bc8971ee34c2c8be99a19ab28950826e49e91a1920b75e45f8de0ec51c7112e30c3724699a4d42a84109316e6b8d12ed15)))))
(br 78
(br 190
(k 9 29 0xd12ecf311641c5987108f0712bc538870d26a44684914a3245485d933184cb16e28603aab26596b1168188333c4ac344cb27622cd30aa92a614d70c315932c6488b16e2cc528d726634c388d62b22dc648b31865ac30d3b013e4bb06192a1825a6613e54893107294b8861a4613e698b72763526b82dc294555925616e2b2b486111a799963c86588d16611a11a659861166993b176508ab8b5a9e58c5daf207925c9a88b1767386b84aad223c2cc8d09f34cb29550273445ac4992e15a64864a0e2d224cb506d12a5b8a51031a26a41a4b72ca1ec5697b2a4166368a939c1b4bb10714f15a5545488316a0b34544296528e25c498b50da20c4f8a91e42b85aa0e29464a0622c738bb33c1864a96513212c818832465545a84b9a2186468bb14a1ae838e721d4b08196a61416ec28852666048395f192234529ae2962d4e71071a22bcc59432564cc818cf1a6b297710714b4ed5526aa482dc5249f28e294d30621b45488d106256206a79961472d53b0d348c678e73a4132a79972e651c6b8ad2d252cab9590ad2862061bcd133259c33c6baf25cc5cd5559435ca5ada0de42861ae21034d4951868187f26a20cb79672c655c4b84a9a653c468598c333caa87709f12e26a818aa15a688c90c5a6a26a1b4468492e2324652ec1961061c8bb0ee22c6495a42b0a3a429e9a94213e52852cb99ae23caa8a52661dc6b4ad0822847496e11e07b555332462942cc991262dc208388d20e241847ada12e508699d25a825c618a61fcb193f06d2dc6b9e68982265b97f34c488d11ab052a587725629cbb8aa91a5ac5489a864b1e1a4234d3159244235b306944c34c3dae21164f9760ee5286481b4bb1a2554b299d2e6298273362943f8951554ac458b73cc2261dcd315c2b49d9ce0299925d8b32bcf7)
(k 8 21 0x2964d4ac9a652c998378bb284649ae4fc32c5d94b25c29c598ea11314a254d359c4388f135226624af9570d356468867176554b58c927c35c7f0cb0a48bb4ec6592b2be554d714257a764d43186d2662a44f8672d61a64eca78c34ac358af12e32435ccb0c32ec9196e22a52c6993b2562ec3a8b530a524da8a50b32922a43696b12b16e5d8ac98f30c55c528ee345656a41a6689231874d45c49793b29e1dd2b18f1a41c4af09f2941a4c906944c8a85996e16e4a9ee2662a4918b10d6196598b52e64fc25cc31ee1fce70f725e59c6156d2f22aa5dcd10b2aae8996329e226ac85a89aa56b98a7a7e12f594b89731735649992315957c565554f4f3))
(k 8 22 0x2c4f3344b49652ae4ec20d8516a52c4b89195a11a6197b27a2aa899762be4fccb2fe39c15e48ccc94b0f2619631ee3242bc7b8a50ad4bc3347f093254b30952c6538324b339c2ccbb0b315e29ca90af27a7483482f32c2d257c9e88d3344d4ad192192578e90a532c3a46495215e5a8ca058cb34bcf70bf9223c8b517116a48d3f1962d25797b0ad15e25c7b875254d13ac2bc6196530e2941985b1662c4898cd0de24c5a82cceb27c3dc972f62c62c4e72be2dc770b51a239d07))))))),
(br 172
(br 138
(br 162
(br 158
(k 8 20 0x3341b4cb18e1644c8951ea39c5f9520c4249714ec618bf953614c090716f6249f8b88a940cbc863abe25e2cebca6655c32c6b981276302bfa86468f30bdabeca89fae257cdf96f1a62e4bb99f5fc668950bfb3e548739e62064fc699871d6254b79c5276c4879a8e0f65ba4606bad24682c86b865a0e266978eb2344ec99362aa995155624a380a55540c55422a463ccabb82266116a18aa98b2bc75863a0626434c614e74ec50c6953b20653899869a765b8c28991a6704818f35a431cc48490f6254e08a937e4ec75a463cc591762cc9d96f2d25fca39670e238a7a8918621b4548b7082196449622e8619890a950ca39570715fd05)
(k 9 29 0x16327632c73933186174d78698b914e6b8659922cc35cbb0ee48c35d4b1d62442decb93335652c75b62196c59671e608b0b93cc5892f50c9194b19e5f84284d20e1ae81ab62f656c2ed3b12f4cc3240d2967a8bf93b25e2fcd2ae225e2069a8579ae5c4a59231e618e5f95b65415283854b12152a18bb2fe3ac9a92f10752c4cca1a0a312918358c70e725cc48bb1865c4f505f4f34fc35d3325e52c895e4a38998ada862665dcd397f5ec14d4b1763ac235a519748c1e65fb121ae5fd7105b9711a6a59670b72fc838839d6978c48658c8b2e625c1107302148599ea12f1dd710b8a0ede854a0a2b659c5c5075f40ee759071723d4994ed5505dace1ee9d9791ce52c2547991608b57d351552dc25e9d94b18232c4390324617cbe89532a2dc27d3509f2449d06589f09f2dc758e717130c9793a1742743b895114194b30b31864686083116e9a8609ea3c85c41c48114711441c911822249d13b1745b8f309f1863cd352644d4bf02c86230c468c731225c408bb0a760417e4f9320625784f9121125b8b1b7212aaa82ed3b51ccd15b0f32fc4198731657c639230c315e2cd0311a196678819ae26a5d9690afa063dca38811326249f12339c2dd2f12f52c25e5d89312e69cc494730656c9194b3ac25e3d4bb08929c59846b222dc5fccb19e50c6b9354ecc907928e27c488cd1e6166624244798b730c668cf0e22e8aa92f2b658c189572861b49194b2d233c388bfa6a234208799126241ee9d93f13e224f51cc3d49d2c585))
(k 9 27 0xba82598532c1ccbf2c6a99711ea15230658d531ae6c447a0e33c274772de1af56c32d535fc3cc274d35ec54c6e44e99652c818c317d56d750799325ca7e1ec3dcbb2d63ac20e3c8a197220e358bf19a2c4758e70b293a39d6f17d254b88b38cd1962bc5b8d3073206838b198633e5faa69982bc5bd750d71e641d7b4fcb487b1763acb5a9e1ae12ea989f8cb40c8389f9a660454d4b1d62ecb4a8e27e41c3589f99635ca387b2d25ac5d8eb31c0c13dd5328632c13a54a0e5cc5d4b5a6618e918548cb16a324b30e730c6982990729e7583d1533122c47384e91e1dc6984e9d6604950c29972ecbf8c320e5ac07c538771265f47b88969c3044a9070e42dcd30d348c810a92e42ec2e4c71ce15e31ca935c39c6189fafeb8a760c931c758c89234fcb395f2d24cc62c30cc94ec2ee6157f1623dd4305c9ae398918eb1724789d8db9726a4bb1220c350cf30648822249d09f98ebc8bcac617241c41d7f2ae58d6f4d439c7b8bb1631ee34c8196b2b6a985bade35e5c8a996f2b65485996f3ac9a95705c96f554d4a662aa50cf30ba8eb554bb9672e62dc999bb0b756c50d872c65bcca97b664c5a5e05d9d6b48818eb30e5ec4882e5871865d8cb28ec5815f6b48b19ac5a8634c4d463a7e2dc40d231734cc4fc634999963dccf8e71712aab58d38f6246554bb105604b985d8f355d5312f035d4361ca397b316286b98d39ee35a5c8a199618e69ad29d85b8f308f1235ac6250332c1ac759720eb4bcd3091acea98758d320460c5b9861ce61c828811a657cb99ae10540c9198727e57cb995331c1a66b89518e5ac478cb173382758810e74d45a5712461d64895320a2d67ba761d62465993316e30c6598112234cca8f317f4d4cd5bd3d))
(br 150
(br 69
(k 9 24 0x2ec6dcbf15255d3321634c818c11cc2a49d14a1622ecd08c113a7a89f8da13ad697306bada16aaaa960593d42a84d3420e6998ad14a2143298d071204648b98649ea0e2149970ee1e4164bf1d5710ad2e62d4ce8b98ca322d68b2b322e6b88af165192998b993f16465c4e8733222e2b98ea0e6294770c10892a4bf09d3d42ec4e8bf1962241cc4915a0b2cc8e92fe58b8229642c5fcf71e639c8f08186b955604ddb3e6ac578d31a11ee4085c44e9763dd7b1554cc555a517b20647867d812da62dc11032d642cbd8bf4fc0eaaa86b8ca324c687f0813d47bb12152aba7a27a13f63457ad634c6dd7533a0cb2a55553c17681865ab662cbd85daae34cb194b2162fc1acd751c40c998d71e658c2c59d2ea66454c919812ea704ce99932e1a6bd8589ea162b18e2889204b2afe1635fc32d034d442cbf2960b11cc7b88f0ca102c8ab60730f32a44083cae2228548ad2ce6c46993332a7053d2ea2442a8850f50b5550229521963ac538911ae33c608a922464844a6a3d49d5141127a88534a5145a8e9186644aa84cd5334e00aaa8aa8bb312cc86b95551c3a4aaa6a5fc59d450a9295650310ee004248c110e6a4c596d09aaaa5b59929e2240e8859523ac28ace8da3d4748cf27419e34d3505a5945296218b294b290b054aca29440d451ee3ac6555f5fc654679020cac48a2aae9e9720bdb0248d3d10a2bc619131d655ccc8ccab658c69cada6a12e2ed4f10b09729e75a8e13a62c275754fc34cb28e90bf5543c8b69ee39c6586d19e1ee449ad2b63d4a794552cc7)
(br 91
(k 8 21 0x2a609d25e1664fa666b8599822266885284993e639ea324638b32de4d4a285d9ae1762292f0cc304bf0f72963da267b8f625c979471ae08c9e82287e11254cbb126296748af34c44c63ab626667854d132c434c4e89711e33c6395316c3121a624c164b31522bc68aa6296d68b93dcb194719e918a58d715e324ad8cf09f2a4cb0b91d24d4688af12e56c658c730c13a2255b1826246996515e2b6548274a91ee34cb11131664f832e5f8c913a3446b196b584cd5318b27a5d5651a66a41cc9f4dc664224d10a72a44e8439021622e8478af13a3043306b27c4dd1315f162274549ee12e648c32ecf3)
(br 179
(k 8 26 0x39c6585f54cc397b2de62c678af07730cd496328a19c3dc7b2ae998978cb2e662c679a90ea594b59574d4a7853cbb34c1a6a7a262aa9b94708f2fe28e25c5949d14e658a99ab33c5dc7ab125ec2265d8d32a658c9b9734bc51cd495f166594112cea8a20c9bab615333d6b40c34c57cc58c319e515031455bc2a56313d55c5bcb19ce858c697111228a5c4810da5cc515470aa9a51922449d2ca2d413a2b545204d49910ca33a4785d2ae688265452fe398328913065ec6987b34e3a4899233224cc5298d2c65c4c49972d65cd8135a2c65153529e081a8a68833a8e4d49b84c99211240899b1a169344ab8c11a66946486535a9e8224bb2c440ca52e4eb)
(br 212
(k 9 25 0xc140c51cb698917b36ebf8f31355556513727e6656f0cc9555945a89a10b5b4d29ad3324dc268b51eae48a39371994fc55cb51a71a74d55515515a3889bb161867a8f71d21ea152aa93f0eb4dc859722b6102bf92f0da1ec595552aeb793a1952e4aa8b51862da555650a9192408250b91354b0638b96642044d13a14732c599524bc56c7b09d4cc2e4d5a96c6832c5295248cca897b8255442cf51729e84e95b09a8cf2aa408b28cf56c40ccb1552ec4ccad97731632da14dc594d08c11b4275ad08f634ab84ea9e5c40f6324568a516a5556f12f5c45c5831d648c85a7a34233c568b51225c425a966190b0f6594c4853d034bc6b8cb1995fc42d571754fc35dad27a0f636881ae212e398aaac648c12c40a961d619ea586d0c9664898cb26ad383dade1125d98e3a8d10cc9d65fc2e6638d326e4f50b15f27e324a393529ec58a39651a255c9f8b326a53c7599621632c75a2618279881a462f655d3308f2ae53c61d5552c2448982d5653ac5553314b48ccc8cb15e3cda70671e632c3a427d0b5fc35c7b18d4bc2e55510b55c4dd6917553c3b84cd6512e3d4979554f434cf75bc5f)
(k 8 17 0x31644cd318b2f6818a59ce2aa206a9996196a38a99ae28ebf8bf90328a48c2a5891ee4cc97a7a2a612ea38c3a8a1969f86794555c5b54b42c5fc5fc6b9a69b89e8ad1a751c695991d213a429750c728ace8b2b5a2e2c88911924dc9a9d608a0b5664c725e6b412c5946d52c31a554c716255ca5a9e4cc05fae2a5aa669c54cf515a4fc7306d2ca2945a9892ae6953d0e90da332b89c11622e29e8568a50f2244148411cc3102245954c650c706b2960e2a990b2d427a42ca594f2d58b11219153cbb1221a6568569923a4812d4538bb1923d46790b1222fc6b89915a2c41d6898d733a40c648f56653714f1554dd3514b1223a49e95b1961963c852c8115a27c6087326a758d70f56043a4a78791ea2469e92f40c3a445155324368bb27475)))))
(br 154
(k 9 33 0xbb1122dd671a632cbd96b1a2aa8b9aae33abc8d735658c59d6f3065e43998111633c6b9ab2f608b6645bad6aa95715762c838579993022dc4598b12f55cf32e41e8aa95b1825e4b38838cb22662cbd95730e1dc609791ee27a698eb322b78aaa462781722dd551e644cd58d75bcdf86bb523dc6788b17162ca90f30f348d4f16b2deb497f0b49632d65dc589792aa44c6b95b0abb16db91639d432ea2de478b79651ce22c5fc1ada915b554658753926159908b6fc6a4eb4fc3accd03d4b29572e6cc97f32233a48cb7a9e5c979050c8b2e65e4a79721812d25c8b5b525cc838d6172758cb62cc28cd04e8b996f1335acbfaca53cb91a94bc658952ee5e466aaa1d43ac22cd716634c3d8bb122182798cb2aa1d466a7a8182dc2e699972b794f2864f4d397f352614aa9694ec2b6b19431573ac45875a7e27e918b714344c4f56f17f4ec6fc6a55769c1a9664b998b58ca795b16e978e731c5945ac0648af16ed4b066593e2c42b9430bfaca27cbb99a39c58ceb1036fd3f33a1ec674bb30207519ab18499766744b98313e604588e734e5bcbf8cb2d62dd552ce4ed3706b865d5f0b61bcc19bb2ca25d031ea0cb2ec56a463dc6986ba66458bf99110535d3b1d637e3ad370d72dc60ca195b11266858c65d7f15a2a44bb3a6489dace26e274b187aad22ca5b9cd2f622c919e609a27d710bb0d315a3246199a16340c578bf0f65c463a462e22f8cb17f41c5b93b2ce2fe9b858d673ac2249d9ae0591cc7589d1ae738448b73cd8509116709f3cd3718e3dcdf8cf13750c3cc8b12f2fed7907322266b89831ae1ce2f899a0a0cd4dcd309130a645031372dc0c122c54afe3ccc093716e5bd235e545)
(br 158
(br 153
(k 8 24 0x6190725e0d72ece72463cc79aaa72c618d7366704c59731ce37a32c9f97720a48c818f31d6b5981065ad65c475a0e352ab8b28da2ae2a49516713a688829714ec66ade10322d430b7a5e50cbd8739961966b93b1552ce2dc758d32ec2e232992594334f31552866892351448c30ce716e1ecd78bf12e3dc688b316f2ec2ec32c67ae22dc598ad1925dc5f8b69ce6bc32d071aeb5873b6e34c2ed571e6a982de694e71a51a2714618f548cab9432ca5cc9d6b40d76944a8d15bc679c937a6043049f9553cd37)
(br 159
(k 8 22 0x2ca5543cc2e5035ac639450a954c0da449e6554cb19e264738f718e6683cd6b0cb40c5b0a99a6839bf2ae0f320665a8644c1ce6696b226bd8a296b1451b4ab98937e2aa839d63124dc15e79ad640cdf8f7226414970f32467a83357f2065ac19abfb16226bd9570da41cdf86695551425c66a86312102bf95754d0b0cb0cd246a28bd9d65ac54d8b2e2152e486593a55c42cc2ad21a62bc5a58b2ae3acb5a0616b40c7b8e71ae828b890b61cd686497f081554c7061569514625051ee31cbf9132f63d4b58e725c414a29ad18b30e34d030de206918c72e48b)
(k 9 29 0x658b78d11ea2542a5036345a4c1afe122ca885aca1eaa18528cb12ac2885a8e10362c899431ee82830e8996b5a451dc336e2fda7040ceb51c85ae60689722bc4ab4a654c895f116334c28b79ea7984157f35e2b4d28cd16e089a16b9916226a38a39b735e1168199119e2a4bfb162eeb58af14741c414c91ee1ec5d88190b0c1102699af12a1d47b995635530f31571056e4aa95f1b95c45c8c1ad22d2bf8c740cc38c11ee1b92ae859d617231c65af62e21644bcc32ae31c9b89a15e274ab8f73d49d840da136208b2ee2769198f6154313b59c67c81b4e4149b8b8b9a276d289db0e624abb0213b2d257c97ae2554799035bc2fe6992f2ae20e9d96e19254ca18b394a0a52d244916104619470a51c4568399625e415ec08b2304164604a52446044888d0763164783299235eb48c713a04527654c4e92314a389723d4164415c430cb70596240a5572ec81a86064799472ae2dcc89951af30ac08490f718e4c8890bb059604abb825545bc55cb4b0a2e4ad1811ee268ca9852aa3c831c1cc8190b19627cd35c4c389134a614311c53d42b4658b7186244950b90da1e42dc5db0a55c188351ea2b4489920f2382c09a50e255c5c5c514a30a568c31922449d1432766944f89d15a7144585c8c923469d0515534a4b95715361431cf50f530a4c982408a19375943ac2c491848ccb274a99430bb0cb274e717130431ccf15335c50caf0eb41c42c994ecab85784195f1d6b3a062fc35cc493b35e324608b3246312758bf21639c60d8710341c50d5722c48cb72a469448d852f25bca995526e31c3293b031234548839231e62ec69a8e1e6ab8818d0b0abf8bfaca668bb95f1230eb19681afe0eb4eca9a5e206b28f50d325e54cf31532dc5fd0510355c4ed4334545)))
(k 8 21 0x448ada764ccaab3a2aa8386d12a30c26641d6328e2c69b87053b20ebf840c4115a20e658f71a69d90310e44891554224710da4e84497e0452245684a276224d10ad13b1ee34c5f999224818e739a4cc61b422aa42cab9031320f639d6318e3442a5cd08393a2dc6683d0b268461965216cc87108924454d471ae1c8b18594f718e39d3b1ae254cc84497e55d9107b1072ee2e4a193a724c597f26e344c88c928e91856ae211639c618c71ee34c4197117e41c39c134a1ae22e2b190312a2dcb399d4ccab8b3afe1ee649471aebc8ad8cb907206aa97f3167253f)))))
(k 8 29 0x1652761ce638a395b17222c6b97d16234c9f8bf12f3349d8e758c959771630eb0c7a766389717ead8f745445451cb923c3ac39d3f644b3818e8188f112b1abe2ee1a64aceb55c4ec75ade0d3206b28af1ee324759152ae04989d2044f881ad63ad4b16e2966492f2fe16e958a58c950c9a86152b2fe4d557064a969f98e29e2aeb585cd8f0cb1d6b595752c52d5f1814ac4ad355bc0c73ac61aae50c31cd334e35cb686393540cb893b6d42e27588320a6ac5798720655ca78cf27e2fc9aa8e42d3d1aec0aca1ecb592f1621b4b38bf19e42cbb8ad15e3253d2be39c26a2a5473accc9ad12a5fca189dab644c56d3f4dca9831c5a93540c6b95719244cb193f1471474d46489d27a5c89aa6e28e205530971372a6818551474d46b9ad30aba89e8cb13a2dc5f93f11633c7b9572a6548549474ac4fc408b2a8e08a649a126e1d4850b7a0654c959851b52d)),
(br 128
(br 106
(br 154
(k 9 25 0x4ac9d9765cc34d131ae3cc12cb30bb40c184a51320a712c9d85b10e1e44f8a116661b561c14ace705d88991627cb18b71a6259671ce4ac0964fc3fb565996a06125e3cc478d71ced58f70d430c5a8b3176578c713f166658658af3445f8b116a2ec6194916e9592f2f25544d947035a56b58799664fc3cc61ae614f3dd3b1671866ac9f94130a5f4bca460da2dd1311316210e2c4d332c3ccd701ac9f44c3c8cb29221c4a8b140c7703cc6959ccf9451860fa958d7276106898b52061ee68ac20a14ac44ccb12b5cc32d830cb31c598899ae2864cd4904a9ae1a64fa762be50c9d8c739c4ac879232264ed9f05fa2632c7b86926c35c2fc63a266186589f8bb2c651ca78b135e89973286254a4a061ce2e6818f74bd7f0f310e20630c9599b2462ed1312e142978b3a1e15e5f8b112f39c4ac799133dd271130b629ca186995e2fc598d72924bca583c94339c13f1dc34d4f35e5cd1308f52c1dcd740c21e22cb132ccf)
(br 190
(k 8 22 0xea5a85514230a3baca578c296a5f83089a28e294468f217e6593b12740c1354b14f6043485e49906aae8579422c85286227413e9985797e1dc63879a562966986b8d233c21d03065a064ac638cf1ce93a9214e1e60d31e49bace1ac4dccf2bc4d8d70c21864e8b396e1aea588198e4a812a8195e12b2fcf31ce32c5d84ea9617e6385d1b452c9d8af12340c5f9a213212250829883164164d70b30244784cb0a0c44689b0b318e2844892a2ae528bf0a532c294bb13a0bb40c6d0d73cc33cd144c2aa69895a92234688cf14a48c578f31ce50c0a6489430c21a4344772f2554478972ba5d8958af31c54ca109d1422546791349cf7)
(br 196
(k 8 22 0x798898d30a11ce938950d216a578c75ac658b109d11334d4718633c54d0f1131862ec659ae0b315d26d3d22630c2d63797662c12ccb02546f226b59471ce32cc58c31a6b394b40c2d2458818951ce29c5f8b127e52d5522a5b4618a39a62e8b70954ec6cc16629ad65940c72ed6b0d660c8994b1a227d870c762c5ac9516e9583cc9597644c4c8c71062841a44c84fb0e69863d5d1a26149f9792bee48b592a52c14c9b0fe51cf72ce9e8e71134fca99b912a52c5b55715d4ec4e9a52c65cc2cc2155d2962fc4a9534ac664da8952a6a093709baba818a9850adabc852d6d4543dc44cd321e2ce73873a6e27a8188190f2964fccb0533442cc52c9526e39c688cb2fd550da983554555993425bcb58aaabe332a9850a7a1a2a394b3aa1b4d691560523)
(br 160
(k 8 34 0x1553666ec2c4b32064dcc6a2658c5d93b29650c2849b07759cb293725653c2c5b91996a4b08b0baa1ce3691528a2c2b6b1e11e234598a72c2244091551744cc555235e42643dcbc95520691b8227428a7b8c312333c799a228a44c32d611435b5470831ee62ca292f2be2bc3089d0a135cb7048932148918b705944ca59a925653cbc8a128a15e34d6112e274a392a10363d6905f9131eeae9030ae90348ca58871ae4bc8a94538259495b1e53c9b9690612dc4e8378cb24644c489451e6688a196d26ea38b499917449067943664a5)
(br 208
(k 9 29 0x284574c72262ec618b316a2fc5f9a63784598eb285faf22cc578c312e12e5149ea8e07a0946913a38ac09c92641bc3a8c315e44c3289f1662fccc8850c42064c8a718644c658d31762cc2a8650a25844e98d1043e893840c1d25632c618bb5744e95531a6049108b08b12ea388f02a5544c8b296a1323183494227c1c87d07d2ccb10990af32c664a117e2f25d8588fa31c264851662d5230970899a6509491ae2d4b70a11ee2e84d8af1ae2fc4588f10a2447909909b2d465863cd32c65dc578f70fe1d837892132284851431e45b8bbaa610a6b8af8411f45ac03a5faca4bc2e93d2c2a49a50d3634a589d22a605ad15d0b112f27459c10e3cd5d2ca55ca58f74f4912f206b574a59ae5542744d0720e8c58826b46b48505aa062dc5d0f729244c618b1264264651661e58505d83a2644589d082528b582142490f0b98d65a8f22ec2a8a711310e13acf8d22266189761431c4f4af51c328d28ea1f41aec296e292d68578b55742565d9ee17433c0d6c29a66341e4e70791bc0883907515440c4106f6b451420b322461a85d8fa15e7b85d2c431c658b52864cc7b8bb2261445894a2281e8af2563cc0993dd6b2f63cc89850a962fcc08b32066987b92e26c4589d10302ba0615e67841256294b318631e5b8899ee3cc2bc5997e3c85087d07d2444d88b0ea274b116729623c9784797e614a48b119e26c9e85f8b13cc2fd13206348a48af09398e8189b1e66b92a1650915746b8292965242454510a5d82cc9931c618798bb18e30c6597919e25e818a2a8623c2ec2c4cb19e30d671ee578588ba2ba1669394b1ee44cc089d48c6d)
(k 8 25 0x4ac44c58c2cd370b34bc4d9ae25e538bf21e1e62ce598c7a56166979ce5a83112b1b42d6598b5a5629cc70f30de688b51165256b11a514ab8b12a650c4889795e29c5f94b26e26ccf14b20633c588d732c7b8818d65298f2ba10c199132762cc3696309e9225887d0ce02c8d65298f1063443286116629c478722561b4c788522c2c4490c791619c6896a15d1b4692ec18e8996e2e62ba1098d27e3dc3dcb72061bcd303fa0631c678f72a652c9d8cb1a60ca5292e2c6618658d320610626d132be43ca593b2ce3dd47))))))
(br 99
(br 145
(k 7 21 0x54c5f96f2be624a38350964dc9595d0ea24c83ae61ecab8451761a66583a9ce36c578a9a067155518b2064556d02d585174275551812da3a82a5a15841d55d0b5ab2455ad055513625b54f458c2fcf71ce28487887a06be8548a993d25658450b0a5286bc1d5552c223cae8c328e35a348e94f4beb4a1ce40d351031969381ce4d96615e839371a62ec1526da0644ccf)
(br 149
(k 9 25 0x6d9d253c4f82981fcdb2dc5394222c5fc8984f93607f36c5fd1317e49a0e13a2826d94b161604a7869aae1d23090a1d214a50aa609f41c3f8539b6618338d316a1b650869aa66643a45093a19a45a9209512c4285d0de1a434c9322a29cb58a914a3e84f82f94f28a6da8630e0b53a4d31732750f1851aca09452ca164e08291326d8618d31325cc430c19b6508bf11620c58c9b12f5ec29d0f26a5785086114e2fc9e9762cc0832843097612644cc09491f4539730960a75fc4f850ad2698bf1351a67485d9134f40d4438504bf24cb30bb17e504be95d12617c4c89d2ae5cc274830932cc2dcb996f44ca7aa62861a68794f1494bcdb0930710a12cc5b883136b495e7b9270978f74d41ee5d926214b586f1320d65285f1831ee14a2f89922a514498b18de4d44bd7f12f2ec30c49945174b30b306d2bc7b8cd8f21762481e91620c3f89f10a5f9ce1a61c4cf8871072bc939532262ec5f8d119a33a1a4748a52860f4a90aea86a29890e72cccb)
(k 9 23 0x5945d8bf14e35c2dc5d94253cc19450db30c2754921e3dc598af1490f22e6b28dfaaa0ea4a8b993a12a528b58a52842ae89883b7a9e858da151487a0634e738a18a1a1e20689849aaa5bc738a1869a9e4bc2e630d4f1662e6978b9abe8181754f43c50c36cb1a9e4bcd708795950c8b5ccc091534265ca294130e59465850ade838509ee30e22665cd28a716651cb59a925eb9a7e28653cc18af94336c5f96f27e51d570db2864bcb796517e3dd4910325e2fc5d9cebf82cd0328a564af88184e9b6a788b0b534c53ca51ee1965cd3f15758c2a5491ce345611131062cc61829cdb17619c36d130db2946650740c69823cb1a06a58529ce2264d8899a267a6a0a140c6b8b716652ca494f2d6a985084f8a91652b2294a49362923da0e2a68785a8a114a2a44d8a594e6b850c58c7b10a548c49423121ec9d14a1145954125e1cc5f8284a544c12a5096e09d29cd336c36ca497613d284b31ce13e61c5952f04e96aac8b18e62b23d8ac9263a40971e458c6725e548bb2ba2843a8be8751424e99936c24c6d9a625e34c4bd6352c136ac94b2cc61cbf8db2a667c9794f3262ecafa7a8186d84f57b1693066da0613627a4bcdb0963199b2d609b334cf17e2ccaf4dc2748996311314a2ec14d4310e57c274af8950a93a4538cf16a58d610793445cd832922269785d8ac9966bc4a8e953c9ea0613d40c50cb339c20caa9430fe60c738b590e254978b313230c2956319e16c6695e2269f85d9162fd27)))
(br 71
(br 155
(k 7 29 0xa90be952115274972865654510a594499b626c568b10ee0f3124d12ec3c86d9661ae5a93f14a1872ec5989327e6686693e1ae3f8524bb2dc10a9f89fa925f82297d40c6b8a910a51c3989914225e199a922a2542f87527e6d8cd2de2d4528b717e5781652ec668bf16ec189b36ca1a1e0951a22b28195e1a29f8a516a15e4d8b31812fc4987f2269185fa0e292678e7)
(k 9 30 0x276594ab8498a28b31633cc25d43382564db4d43cccd14b2fc3cd6116144c4ec3b96133c50cbf8cf32cc689da7e26a29e32d4b09792e898cd12f3cc36caf2beb78acaa625e33d0708994312651453c9e94214f36caf9613121dc9e93a5d8a50f22c29f8f312f2bca99ae14e25c3f8a919633ce705849d13b53c978a73322fc5788719a2d4c328639c2fc832a6878274db29653d7b186b08b15fc56851d6161cb28a52c62b25794b0b1a8a50ca59136ac274611e6704d3a6a2f627aac9a226a5989a9ce0d14bcb49872c22948787911627c738cb1bc5845857f226704598f327a59ca18a70de5a98d0be91314f2ecc314a6b86b8ad1664bca901bd612da548b51ce5a4cd93b2ce52c528c399b1aeb193d1a26accf17f4fc2eca7aa6818798b129e4bc50c4d54f0ee234b49b64f4669532fe276898e717e7b861cdb2264fc678349ce3dc3f83f865a26b78bf0c0ade39d3d0e71e62990706584a94e39c299072ba33d5527a4fd0309d97d0b550503141454a9833c7394158cc391552c5b50f0a913a7b85aa7e4f42ec214a915a4684f4a990740c5d8f30951a22d45f8d62b4738f70daac8aa88a8b12347b8b527a578be9592866349e95d196d68a094a2fe2ec7b9132864fc5a8f320641c57a6ab0a460c397d2eca98b0a761766897f27e8182a6818a12ed1313a2bc2764b82ec9744ca198657c4ed230bb66c0a622c7496727a51c4292316a678ad62c44cb719a24644cf71132fc2923354f0d124622ca7106176c58a99032cc1a2538d61166b8a7a267981a4c31622a4428a10ee2b43794714a48ccd8e919a2dc5f881a7687840c459861bc7b8a513e2a4918f31662fce705249d31681829d234d4a98b714a27a548a195335c48ce927616e35c5294744c59c6b94515e2267998d2b22a57d1532842c2275592a62dc9d93534465c5d99a0f319435d135bc2747489a9622dcb78cd43c4fccf0b1186738bf32d27))
(br 78
(br 104
(k 9 26 0x14e5781ec49c4884b13e24cc31e432cb126eaa8538ca254554f32262265d8aa96a26a5682b4b38cb30c36c8189b24644c4a86f25632cb11431264f8850db13e5d8b511c1b629c49053aaa50c4998632c5a86993e2bc938f312a0884f4cb06f0fe2389f1e65482593d2bc659030c22544288d29c3b86f13521e958619062864d8b492644c12440d4112a52c8989b0de1fc879a925e0c25390e22615e6592e15e2c44a95210e36c36c5795244c4b8711865d8c491349c2ecf30af1e64f86996a3583b84d8b388506a9585494e53c4692f2ec798792e644c4c9ee15e27c3793729224cc498f24e5041b60993b18632c93a6a26a24c9e92b2ce4dcf31612a4185850f726e4ad2f0a095e2642bcc326e25cc09531a61b6978bea7627c65a2a44c18652d5527a44c97a0604dc790cb235590922b44513e2b27b8a0a6a24c3cc352faa28488b108a4d4538aa0f25a966083b0249d610cb5e4cc87518624c4c9372d20f2ac9891155b4a983b96a6347d)
(br 105
(k 9 27 0xa14ad671ae5e4c326e50c598b506106a2d4e95f4c68b13821149e8a390a4cc168605850ea4ecb097d55435d6d1c51550ea63cb683a6249e9a50931d259c9e8f71b61a409061989554955240b0b0a958b0a464f4a48be93d4dc5892a0b4c696d149554554b494970455429045214114490c41162287b8eacc8196998bb2566c459849132be9473322c4615b90bb3dc1693d382a288a830d032e655c9d8152c2514beb0a2443a999196265590695042ce41c658d725653cb9981316292d6b5628aa09132b258458859aee5bc4cc878459b635c7981905215c5e4be8495042c49916710ebb8d593f44c2c45b8f23564f8488b128aac82994f2567b8b99552825dc95b823b82964ad5f29e6644d88716243c5f4db2265bcacb566186b8618d2113142084c325430d031672d4228770ad27c44c6d8a61762645717d2cc0b71dc691365e4818492c430c4fade2fa564d69130525e4a284d8d24ad410aca0e1624fd130b140c87996bfa6a15522a53c4b89f15e35c50961614a28ac8b12e651c498a14dc999410e95f48d)
(br 90
(k 6 22 0x226a78d716e48ca187f27a4bca986b881936c289315e4ac4c89785792b25e185352cc11681a0e08a04859ade0e21ec9530c53c1849b2562c4a191312a2ec538933cc9b8e9)
(br 101
(k 8 23 0x2c24ac35a958da51515382524564551991472352728221e0ca3a4af1ae25c5d90316e2b2939135f4be8af27a1947915a5245f46916e5cc5f4552263a4c68afa82332da9c14cc5f47505653d2465b4bc8551221c430b0a0cabe94a14a6b45688d2b2664388a12821d4851450db52555051ca51ce52c898b127ad283a48d09e17ca394b1621149e95313e8a8aa95f50435c9ea8a2fa5249e95310a505ad15a2aa4ad8929e4fc9395228a21cac83483490e11c3e8b327e27c4fca7a261e4504d5ab21ae5149593f226e08e71dc508ac9031422ec1245987944c5b8899ae27e6d85ba1ebf89f8bf9b65485d8bfa1e2dc9f90328e2468998307736c579620f209f44d0316e284b38b3a8a5bc878b11ce35c54a4e52d35)
(k 9 26 0x2b8872bc3785991a22cdb0ee0ce2781ecdb11a29435d0310a3089da260439526b8a743c2a43b9ee1b6508439ce1b62889a9220a22a89a8f71c4114538a914a798338321b64989a84287986d234879b61c4898a108d26c3e8931a44f89b835845ae64d4498b995e2a6a485493e51cc48998a13ccd70a755c1ae99a1e48c7b92b20e5b85385246b142234338711a4418b316e4b89b92b0972ccb11352825648192f29e4dc4d4470a126aa289a96224c41897a260d45996d27a56839c818da4bc919c116e25e206a591316e21c2968193e22c5089396f2c444cbc8c214f40c994d42c2599132ce53c40d0727a5148aaaa2062bc9509595e1fc979072c253cb785d84f1031fc26d0f5fc4ad6927a6d89a8710ca39c59887042142368151262544c9ae0db1fc5bd2f0be12b36caf1074541429a8da15ea1895a1e1427988b16f20e3e84584593673843cb717d29c8992f05a4f4d71071e62bc9f1a414214e359b62ae8389f22615e52c9e96724e44c97a061427984f8b715e5545688b08b28429081a6a4ec7398135c184328922c404a9a84116244c4d88335a1e42d1b122624428861052154b30aa8431ae51c692c25a49395335a1949ea921ae26ab388b0e244c4193d2a60b4aa8b32924cb0a0a11b4388f31ce1a43c87512648c539552342bc35a6d881a6a49c791ad1444a89a9e62066b89916139c12c738af24e4f42a851296554b48c291aa289aa922de39c818c21ae29e17c4fac212cc69692da4f48a9a728a27a3a8f31ce2bc69079a2ac48259231ad2dd53114c3)))))
(br 57
(br 169
(k 8 32 0x8b2fa49cae95913e25422cb516e26627cd70d71e45086b9261ce35c9b15a5cc4ad4b2861ae4ac2d4f330c2fd232761ae58d130b7ac668848cbb0e722ccf0c341c4bc24ccf136818cc8cf1864b82fca9206206679960b73cc959331966685d8872564dc66a1e2ae57cc59072e650c6888b16633c9d92724640c65a7e10a524b093d2aa50c4c9590b72a45253312b44c979230bb284b98cf0a52867393b12e2562ec933dc26e818310b23cc3a8b728626ec08bb33205aafa9b97928630c5d8b316e8a9571812ee95885103634228b1aba32ca48c4a7a0931eebea8a20e3dc6b8b3a063025b94128a5cc65aaa169704d398d2e60fe5ad371ae40d6527607f20e2c56520620c3b88b1765ecab91528a2cc9d8cb564d3)
(k 9 33 0x15917635c3c8428b5136ce8973cc58d331662bca185bcaf13e5ec3f87927a4cc8791516a9592320e17b2fc3cc9192b14ab18991425bc9f9ce17314cd10db33c2ec798d120e33ca58b313e1fc2a85d8ce25c5653f44c2fcc2834e579b6aa96518935ca4857a5615ea18d129641c36ca591333c624f312ec0827c9514927e344a18b11ae2be9e9261a420e50aaa16a3b82845aaaa42850d732968a82c5432bc15ec4a462aa89857ab2226a084d8bf36e25caf8930fe4f4689490bf3cc58c3f8b352c578aca865ac4ad0f1134fc2ccd7594d309f0f329cbd95f25e2bc3799b14a2a45ecd71ce36d030e767cbb1262546885f14219cbf8b72de27c3f94327641c939031031766b8598bb33c2eccd0bf2664dcb294b13641cc093b19e40cdb0a12065685d8d717e6182925d835c678c310ce72b2594188cd58c0fc95aae1523f90315a206339272443350f10319a4b89999609f0851265f9762645690312e17e6b8950a924e25c5f99e19e2ecdb0529762c4911274f42b448ab21b6669161b630c5b9410a49b60fc9590f0ce4bc4d8b71a20be6198b2829982fce758c1866daca1b643d570bf29c1ac599964ec32c5fa0e49ca183354319636c9e93733c2b2659691ce5e4be94112a21c838930cb30c4d8bca6a58c29d2f1a536c9ba0611a1622c9431694ac4c89b3cc2fc4ccb719e40cac8cb35caf0832c655c2ed4b0b32ae5f8930bf3cc5645dafe1424b8498af50c2ec589ce1b61c53b13b33cf707997e2b42b5071161dc5b8b30b336c5889a9421a252d03276142658a59ae058ace2a8b334a5a4b19490554ec59d6516f50443cb38b31b6d3859d0f0ec2c45690f1bc36d371af26aa58b296f4f52b34d45))
(br 50
(k 9 29 0x30a2d4819d51d24553d19a6d4b08a933215a1f4acb1250c689790c0b4aa49410b714111a35c3b9691d241ca18a194f2b26995e44c2a5030950b22a4b51033cc09f604b52ee36c36ca55257d10a06b14b25c851261ae2fd3f2562bca19492c2564689b624c3a85f2fe1fcaf8712261dcc38790fa3cc4c93f29627c4da061ae879070ad0931fc4f8b707a14c5dcaf0b51d28182bc8195a0b2688a736c36c53a8635cd35942ec6b9ce26e33e6d89ba6612e818cb0aa30cb6836cbf15a604a98b1a6612b19a2b56513e176798255491163cc5b8991a417e66b0229443ca962c2f24998626e3b85a4db2bc27a52cd341c30d031a54ec7389e83c94a316668a90de658d60bf2ec7b8a0a564ec0fc418b712b2963dc6697e5388b13351c254550af19a2eccb0999b6879070578552fce70cb40c19a26537256698334a71326189d8469862c6958f313e10a0825d95934434d3d05e29439d070d0ac630c579272565f8548610de1a4469531862fc698851a22442a4ad32c4ccb199a26a1a2578a515a39c6590e02bd7736d331e62dc5952b0af58c4f8e74dc6b0539a60c2254db0d33dc2b4b70953cc2445393210f34c3f93e1ee32ca509f16e0de5f8792a4186959ce07f34c6584f99a8388eb385f479ace4dc6985d2a62542d26d99a4f4a597f09e9b6af8b0a6a1a24f42e94b1365fc5d89f30c27d0717d53c18669a1e27a73829ccd14a26c6d8999a67b8879bd37249c8396912a14ad08992a639c5695f2fa4f55950c4d4839432c24f42fc6585d9b64ecbe865a6a2c6a589ea5e54832c790c2c285793212f2a495079154698c335d45)
(k 8 18 0xf208d1ec5a95e0794cccd2ca11aa58aca7e1331a26da8654c37657a560af2ec9f8b50fe9185799e0975945d86bb028986da0e12b2ece701dc978d72265fca79432ecdb13e52c73a061ca96a492b0962cc3a91528a174918ac89f2564d835af610311428a5690a284db3cca19531452cc918b10bb40c564b513227c2649b0b51b62cc57a562925548195909627c755741c4148750fa27c498691220ea4c8a1062c083a4ad09f285130bf0912865787d1322d450c9f0bb40c524b309f35c2fd1316417c5388718b2864d8b32560ad5a41ec772bc27d13344d3)))))))
(br 158
(br 130
(br 123
(k 8 27 0x1670d2564bb8a516e132324a19669989f10624ca38b72bcb096f17231c31c22d531721dc3489f17e5bc5b94b2ca525730c928436c67a4e0db3245f94e354ab862c2e4934ccd305ad8124e1b46396f2be6ac49a46514cb97f3163026d8532ae524a59760c91aab392312631ceb0bf39c1665f8b90b316b2bcc718b1732649314b17e4d85d85999231d4515716e2ec325530fe594eb09f15e4e86492326650cbf9b61922ed2706f2466a82b4bf13e294a18b316e5dcd34ac1732845798e4cc678e72f223c938d51a697839d2f28634d4f)
(br 105
(k 8 27 0x7759cab95d2ee60caa8a512a266294ab9d6172af865a964fca189590715e33c59aa616e4acc293a172b594704ca560b209d4cc99514308712e60e2b09b61723a4294db31c32c589aa18e3ac45862cc0b564a94316618e6d93f0b29185c4c2b022e2c795d31227cb287318e164b99612aeac94f03c9962ec2c89597233c63a2620e97824c14e378bb126578c329622c4f95f4ac52cb705d54c9f857a860931769594a51c515150a9a8a6594f2b244cd702ecb330e70cda9571861dc459a92c262cac98128e36ca5ace5cca18d719644d03)
(br 159
(k 6 15 0x93881a9eac9030d53ad370db50c2bc759622e66189197e6197b1922dcb78c717e4dcd720e19e30ce72ae17748ca7a2a4bc13a50852a062fc67a262461b62c51320650c93)
(br 195
(k 9 33 0x12733cd50aa2065c9572c25bca595315962c4389b25e1aa958679031e414339d271364bc9724606733d1310324c564c326e3243f8bf16e41c28a4585da6e154509b61ce4ac6d92331c40c5993709f2ec910bbabe39c5f8b715a30cb397311e51c32d432a62dea59031aa26c2ceb795916e9b89113e3244c8950f26b85fd2b2de2fc4792f26e1aec58cf2b20d539d3308b2441863392e11640c5b9b62563c819cc725431d0745422a6d89b81666d8cab392f2ba51cab9a72c22b29189b3165d847a86176a989196e1ce618cb036cbb4dcae97b2d657c7397328681839cbb35432ca19232066789597334e54ca392325e2dc679371fc31e6a8cf13223c3b9471922dc459152465c8142959472ecac953132254458b719e50cd705852b196514bb0ea30c9186d059972294ac86d1868188f1b6255270939964acb1073a5640c4597b31c31d072bc1aeb285da96554af9732f613e6189728e2bea99070d71372bcc794712b32caf98e30a9395903795e25c8395f50c5945bc4794230c4592708a32d130cb0db10732c36d8f28e578a3ae644d2306d92657c264b32ce54c2645ac9329622caf8c32ce19232d5335ca3a9208d48ca9893a262268399e0db5bc36c2851331c4f94329633c5988991625c44d2716551c3b95215eab895a5e0598de24c4d88b2fe1fc648c324e63428ab3ab244ca18bcaaa57cdb2ae19ea9850b1627c5c8d54cc27c9397734e5846a8632ae5fca186589f4ac2ecaf1852e42bcc713341c47859a5e26c31cac9867382bca91650c1ab2b386f4dc54dad2ae2a69186b8b328655c459a927c6d5271a158432c33d3318152d711532c2af85286f4bc4dd4940c9d)
(br 87
(br 213
(k 9 41 0xa296227cd19d135a624df9492d25c4d78b340cc989babe12332d8b34e65c14aa289f316998c916e2665f836d6730c28a9bad65cc26ec0aa609530a574b996b2a69b88b0ee48c489af14e2fc619aa50c9592f0819767388195f1861c4df9472a62dcd78bf19250c738d71533a5590a295d16227cc198d34657d3330a65caa8c337e5cccf9531aa64c9798b1aebb89b9592be6bc73a9e28a36c3549198b206ae8a299635c2749535a34ec286b8db1792a4a749c26e48ca3b0636c6a9493466fcd789b92362ccb9692e25cca99771372be59c6a97135e5dcb485b0fe2a48a89353ca18c916e2fc978e723c4cc0f66b87715224d0324622c649721ceab8c98c9813a65a6e64cc0a46524db2f669c49d732b255c499472a639c9796b29e2c56f0c30cb2ee99a0e137564a29af116174b386f2ae53ca495328e5ac23ca51373a4454959662465092f16e1762c43c8750b125429ca135448c958b32b23f851cbb1454acb59572e64cca79b624c1d4b38e907a1e4388b71162f28a81d942124569921aa1ac588a10e224c458ad2e4eb)
(k 9 31 0x3062ce694c69710c9ade95899aaa6d84acdb55c5bd7333e266af9591af266939470db2bea192f0c339c62c3a53716622c5d99336e67cab9270f22c45494725e30c7399e0db4dcaf9272b2515230a705b274678aca0e6386d93723c31cb90afad66a859957196a98b795f28e604a499f2ee564a999335c5242952f31a49caa891a8e5644bc9198e2be51cd72a62ca604d49594dc49c49d6b5a4316a28d719348c9bb3e3162f2a2a868183296f1812ee2ecd52ae1aacf9530d530c4ad4506529422cc90bb124152d497214e1e4c70b74bc0a932c1ec489769b8db186256638e91722c448caa9aa19226ecfb4e55c60cb991e192978ae7584dd334dca288719225c3f9af1572fc5b84e98624cc59a7302266ac94f36c4dcb799e23c5c8d50bf54c36d8d25e0c319e5ed3329e27c4d9ce1371a4b887f2a61b6678c311e4bc659762ce5dcc095f2d654c999550db565231370de41cc7059ad64bcab8b726662cd398d115324248998ae5ec324bb0c954c3245d9b62c46185b86f29e1acbd9531864aca39aa3264ccabab223c4dc5546f48ceb1272be2fcd997b26e50c419ae26e24654c2b25d93312329c56a6e65866ccb65c48cc316717665ca3a4e4bc32cbd92f53c4dce708f1660ea9b8b8a46638598bb2e41ac32cb325e31ccd9531b651ccf0cb16733d431372be39cd740dcf))
(k 9 30 0x1622dc5f8af88f2863245c94931644c514d72ec919070bf36ca78998c91471923a4499832e65aca591332c5b95320e55c354e70899451662dcd791663c6a8bb4ac49d6f0cb48c1fc23cc315a5cc6594f3162ecdb18160c899592a664ca58a92e653c5c8b340c40cd50974cc23d6f12a2c4648b70fe5ec8385c9ce9b873a5e0db2926b4b889b1525d89f14e1525996b29e5ccab8951622565c8b725e50c91907266378af84cc5bd452b230d710a552ce724644c83873aae2269384dccb36c35c739262b2d482a88d2842b4ac9731ce30c63cb70cf2cc594739761766b87493322c4bc95aae0a132c73a4e3684b89198e14e5d87724e2263f810d2b0ee7392f2a4166638639961ccd586da4e22c3b9330cb41c36c93aae4a86792b17712e21cdb0fe2e44ccc320e54c4cc8b08f1166b85db160522a62198e2ae979475240f6678c318e32c49c6f1b624ca386a91e28aa59230cb56469d8116b18128ab39651b631cab92f62c44d5317335c594a29732aa564196b3b1e67c3f856a969b8618b928628a638d735a5655f02a45f32ca586789322c978750de4fa06de93a0c70c309f4ace712a55c918618cf18e1235154b2f681849957136254638b344c5b8c90931c10e2ac9471ab48c528529623245b99612a1b4918a541c9d1bd2442c95d1372564bc3f94f0c713e6a9230c744c32d070a29ce8a86594e196678b10b23245b9523c857cd513e15a53839aa636c648afa2a23ceb))))))
(br 172
(br 150
(k 8 34 0x1768187b2ce5dc5f9611ee32c4c8831262cc31c452aa2c4694e7052a2664cb996b1d27043896f36c618751e61222e44c8489b62fc194bb20618ca99af35c3d8e90b2244639550912d44381ccd71e45389316216a678bf1ee26413a2943d8ca624b983da063a42c89114e3dc678871262c4aa8b51326d9523522c47516b39c1d45c8db1626185d8d718679aca34c0ca624a90d4b4ac696d0b994a39c61ac22aae09c52de1d5231d6302634d10b0b1a2a971)
(br 155
(k 9 33 0x5ac89844cd30412c48396f1923a45484e9ae514cb04a9a6c08a7079ade5d844ccb36c594eb0c71d691864cf32461a6898eb5cc59c639ce06d0cf1a62dcd11526acaf8bf32c5a81a2aab0e0d66985909f2cc30e549d239c93145196aea6612a0752aa659652ccae85996a514738b919315557cbb0db17c60c1664e9ab5fccf8d32be14e978e759c352c385d8ea1fc5394f0cb34c498a79b630e2f98e3ad0318f59cb78752e6614d48b535a2542ed8716e6d8bf03d9653accb27e31c2cc999a62caaa8b2b1219329caa8b530a67c9f9870fe2dc49a461454cc4a93a266594cf06d8bf196574c5a665ccc993f30a2e436c2e58948cb113e1332ec759ce4bc2dcc9aa62ca554c998f1ce838515ab2de4fc9796523c0fe999872a639ce906f13e61cc99a717e2e45a89925e24c2e69995d5ac4787f0c926c3d8b70db33c6398527e1932a4c29552ecd712f19f54c19867d6748c2a6b3a662a64bc5a58955436c5f16930a4bcb99891a22d59303d8cb59c32d5311e3169783458160c54d470db17c8396927eb28aa85f24c48d4540caf)
(k 9 33 0xb7b16514af9872bc2cd131653ac6398f0cd39c09b18ec395714e73ca7b162aaa993f1a639c2d659abe2d62ccafa8a8185f832c3c99e27ca51762442e9cd16a2fd875841acd12de0e22c9bd3526340c4ab90357c2deb98da30c2a8751c545457cb2b5a0295651fd8b574584950752deb884e8cb116a981b367c619bb39c32d972de69cbb8db34664cc78eb5c4bd90335e162b29810ddaca65cc08c33262dcd1b4a344ae907316a287b82ce2b8f32864bcd13024e98f05d103344b91156a4af8e2b4203c8ea4e92a2ca1812bcd138ab7830d81514234e7555330db2ca30c1b650c9d2ba60cbba661ce5c88f1853cc5ecb2ad25fc758998d6895584b4a0655c0d7aceaaa66b78c98b0ace2fd5f29e196152b0a262c239c1ce54b423dcd58eb38a5a43458930a5757305857328a57c5d8bf32cd38bd95e39c7598e9386386197720e2c4798bb1d649cb39330555731d65b5771865c4d6907584af2fe1d6af8999a64fc2bdab3860bf99e2dc5f8833dc5d91318626cbd93f16a25469852a0ea983cc8395314a6b489899966c0ade16f35a8a98d09d604529890d354cae8b998e27ec2996079b1631cb095319e312bf99641d450b39552f65cc79ad630e5cd3320e23c65863ade1fc615270cd18e9f8eb39c31c1ced2ac22be8a98528e1472fecfaa620ea28b9b560c362ca99a611e5553f40d23)))
(br 196
(br 106
(k 9 25 0x3cd5f28a5dcb393727e26c3f8b129e44c678c715f32c20c9396729e57c79976176818af1bcf322a5cd2b0af3dc5bc9709d31c4ac6b98b3263dc259761e62bd370f753c9f84dcc5a7e12a578f73ac142a29932ce57cb998b2de12c8319e13f3cc3dd2b34c09695a2612b2cca48d31d69684697624465a4e4fc4a8d114224e589491a65e42aa9393a20c8995722a81ad6050aba95ae209b9d6258d72de44c818cb52c316939031af25aa784d8f33161832c45396b32d371370b53cc659a62fc1764e89513e2fc4198b0bb30c658a735c31c968eb2ae2fc5d1034544b46599e26e3cc30cd7196a58969ee17633d1351c10e969792ba55cc38f71650bb4dc4b22a5545245d1375dc5552b14744c61d4554c32c3a87ba261ee4dcd318605c9a61e8af13e22c938599494b489895a2a2ec21cf73ac2566597928a6043194f26e31c6789596634c9d2dc3ac256578b20bf0c74dd5d2ce6b4a597930e738bbae630a52d6d04791a3ac818bb18e33c5887912226c1ac9916ea2839c579321791649118e2cc3c89b0244e82bd3718f1d45988a44c2c4162819272263ac6988b18e229960f22442c4591862645f8b313a14e2fc3f8593cc2bcd303493a8188199e4a92d1556042cc2ec589965749584dcbb1964fceb0b117632c4a92718e19c4c89d25a33ca70790d65085d96e1767b9132a440c3adab37a54ca5875a7e30c4c8b39664ac5f91330e3cc7b8b734523)
(br 155
(k 9 29 0x57605550e61b69f85989a206508c912a3a8c392627e594c702d174594cf34453c759131ce2a82bcd793f594738a138a34abb88d10353c6b8553262dcd493a2a42a6e08698818eb2be3a9bd19e689a930e5ccc996f27e352898d7a8e5b5b5032c81aaa3acde8d314b29e1353f16d5cc679a2154d48a91141ce4687589f9ce5945550330e1622ed131d44a96d57436c758f320633d490d1049154648ad19a15e29e4a91a31c2549d1ce524b2b0a1ce40cc085d2e412b0b752ccf8a5a8e3ac51d035b452d810bb54d652262f6bb81848d53c296d49492d25e4e299327e57ca79132ee1d5a50ba3284ad492f253c235032f633c5254b0d761c7584c96e095234dc8f26042e85c8c9af2704c09492d636c598659ae292958bf19e578c0aaa39c3cc6995d17eb28798d305f40dbf06b8db2ec658b729624c40c9d05a264648d115231c1725785d12652c274d329c0aa46923176c38eb0d30f43c96528436c3ccc08cf48c738eb3354514910327e2bc2c8d717e244639691a450b5a0a90c293217ec598152ca995f226b28209266b4c987519e324588a12921752d1a50cf1035944904886930aa48ca6d440c6d8f319e24c089a214e44cc09492e41d4a116561c34c508912ec4fc819520aa0a86045b54b1132965d8af27eb285499e4bc2a5532be3acbb94f2929681155d15204423caa8479426892d2c44a86944504519e34c2a8f30a74fd491ce4b4da8574492c4498a16b42aa69829c573444b8538ea2dc3f88f1ae39c1a42c96d0925d84992f2e634c2547b27e54c7398e1262ecb90bbace53ca99a51942beb59672a661d4914b1b648ccf1741fc11e31cd11b68185b8f24bc0db3447553c31e228d21651b6229ae30a1d5770f32549d2d45545545ac9332c4fce72d257c5c87396609a4fd03045206698a3b0230240cd11456e4605530b6ace57ca994b3ad15)
(br 99
(k 8 25 0x2a632e14e2e6958d71d623d6f0eb67cae94959457d2312b2542566b9031d644c6512d69454cb6a2a2dabc8c0aaa09d5542a62eb0a13a0a8b5b1e1bc6d82d11a324e286ba2abb8b79b52066a434d134bc4b4aaa9e1072bc668e71961ee174a11235e448c6514b23c24695966166b297f12b18152cd75143ac13ab5a8a5ec9f923226938508bf8bf24c648498f213e4593f15e53c2e4274b54b429e96b1e2ca54caba0627e53c7b96e1aea389595316e4fca3a2a25a5ccc79032da5752309d1132f65d92b49da712311653ca99d65dc9795f2961265f8a591536c918c313a5fc69d072f6958de9962ba55ca59554fc25450a2612b3dc899761b6678658a795e818598b987627c2e4bf20e63c8997f19e51ca793f196076819a62562bc699ae13a35cab9472f633c4597327e4ac898eb49c11408a3482e9422643c96a0b23a9ad0da3dca48c94b58b)
(br 169
(k 8 28 0x5d0f65c8d116e15ed689b19a30c9f8b50af33c738688ea302798bc97e11a6b857d2b32c41d030b311a75855d5f2e6978c092a16a898598cb226246759072ae5240cf41d2340c6b8c59e6478a284ea56b28b284e88f28e2dc2a4871d62c4524452d4d28c94b444c4ac344755543ac819132d45ac952f218633c818af1a62747ba5e1a2648959814545bcbc97f2f6554ab98119640c738952d6a282563aaaa33c174b50c9454c989519abb8838ae99e1a69596f11e57c39cbf27e5cc75850a262aa96a46398a28b2a9657c5952d145324a388f2f21ce4fd2317940c5dcf31452dc15c4ad153ac454cd0eb4bc2e51319416a5c89693a5145ccc919651d4f)
(k 9 27 0x5a94b34c648cf12b35cae94f28e40c2fd272463022d55508d3dc9f8166aa89a284328b728e604b894916a2a829cb50b52962a4cf1ee3245d05549d10357c688590aa5245ac97aca3ac4504561c6694b0b30de1552312219a4a8a127c579712461ee36d6b0b92fc6795f2f20eb29648d9332c57d0714b24e34cd7169246a387985ca06a785dc6989519248cbf8cb3025c52b28e57d1515f0eb5ad2f05f25e478ae84514b31ea49c10593028a8921622065d8870fe39c6b89914e0ce176578b2116758911ee172698d11922a4a112725e6691a17e55c8397b1ae5e4478eb15e40c5fcc5ad651ca788194f4bc36c93abe2be918ca12b284678eb20e2fcb694f0d31425c9872e25245255f16951c41d2312323c5a4afa962ea8a1521b4a39571d62c4a782d1ee3242a9492aa968229851422ae8ab5a1d41522e24e8f35942d4b91965dc838b5a9e3dc3cc36d6549c246c292a11e5e4649d63163cc6999720e5247595729e3dc6ba8a16d3cd2f09316561c35d2d1a63dc6497944c134659ab37224cbf9072ee5146b9692ae5ad1502e89d2d42e4114bf8a1514b69a91ee5243a820e4ea92af9670db4b56509d254648c0a2a48c36c5b8b90ba60c9195f22a2a4648759763dd4b4ad6f)))))
(br 184
(br 145
(k 8 23 0x2e4a388f3365dd811d64aca197f36a2bd852e64fc89839c5d8f73161b468b0a40c164753aa0599eec29332549f8959d6206244658e733c2551354cb095d0818cdae639cc092d2d44e93318b52cbbada20636250cc28aa0aa7394b0af3342843b18f356958b710315e2a66794731e6bcb796d60416123c5508d194b695d0bf31ccb0bf0cf50c21034d436c4d097730a5bc8194730237a8a2ba6e4da93f28e1944e87525a5ccd69132ee2deb3b8a14e50c818950a1a8a40caf27e5cc7b92d2eeaf85f94b1961d623d5316d51cb78d597f2c251cd096d2066e4af9c551417622ca387f2064cc4d8c30f733c5fce72f65bc698b99d6a996d60515)
(br 151
(k 7 16 0x19320ea29765ece795316ea78f70a99ce59c6d97361c6d53f1454cc53ceb15d2ca66cd188f2f64cc6b9532f2b786b90329e5cc9993f2da5958b09993f29eb9aee1d62ecb586aa0639c7997715328a3cc998bdaca2de9593f0af27e7594a3dc33e819734545bca29b614f54cc957c5dca994f44c31614252a265b52d)
(br 167
(k 0 0 0x0)
(br 180
(k 6 22 0x6ac8b17e186698f752c6385f9675cc5797f2ba2ce1975dd6557c514738f72f63a4b98b52beb58ae8bb94b1aa5ccd6985594c095f50c2fe155456d52b0b9a96898cf173454819471654fc51da7)
(br 153
(k 9 38 0x1b5064cd72745db1e6edc50d734c595b50bf3dc3dc738c9aca539db59c2fe6bada2fe36ad5a861b6d18cf8d365d5f3063065fd612ee34263cbba562cae0839d875ec595795145a8c3b5a2eeb98b0b1a30e16118d6d56d34665cbf92b1865ecbcabe67d9b0db2e62d4d698d36aae8b09d62e6d38b0a266046041b661c6a9c517e2dcc7aca635735242ca5c861d932ee6a943192c59070af9ce15e8198145459c89ade2d61bd22a40c64acea29ad2ca196a49a32ba3ccc197b2c25e4d398d0d764c5957f0bc9cebb90716e3accd98b54c5b42fd8122636cbb98f0bf1b6084df85d0b0996524bc861a061ce5f8aa342ed881b4e33e62c57cc58a917ed08cfb2634cd70a741c3564e8d31ee5dc6d81db1e324b585539a1758151439c8196d04e94a5b5651ee18667d812e644c59c8996d2e6bb9071a6254cf09d6b418735caf85d1e640d9f226226c78c31ee2fc6984f9d61cebb9aa20e18b605a11d65a8c790313e09759cc596d0ba6b4d3b565cc39cd514534d1518f3025246697735a66cd19131d62d4839155bc354c79131d66046989d6354b)
(k 9 26 0x3545b95d2fe14a62cc696157cbd96b2862eec98c9ada5141ce578d3057aa6574a289f1a66385f90e2866598b0e75dc50d7b18618118e578bf22a6b8b297757c8396f14336d871772ca29233ea98af326b996d18e514eb09d1e6454638bb1d635e698b296d57c39cf70ad1ee57c618a131a5cd8f0638fe3ac7b8f31a657ccf9155bc39c258bf22a1747b89d31e6aa9609d24c6597317327cbfa26075a962ec9596f62c5bd1313a63c6186f18b34e23cb69b935a2266b889a565bc4ac6b8b798f17e33d4b32ec0b3e24cb68c98e660cde9ad2fe19ebd8d116a6bc5396f584378b69b615316ec099f38ab38b994b3ac5b55f5942cc758cf1ee65c7997f2a65942a4cb17e69cdc96f35a14b595134fc62c5c95f2de2d40db62d4b6b4dc8c9302584a9aee18b196a5865a5654cc0a92103167354d70d32fcdc8b53aa3acd08b6996a382e54b1224fcb78710de5dc6d80c25985993a35c3c8eb0e2a98898659e65bc7b8eb1b640c73a961ce40c1c4cb15e296bb96d1b6b394a28434c5d8f31b62a68193f09d51c35d6d1d65a8bb8a51ee2ec40cb517f5247596d23c2a65282b942754b78328b92d433dbf18b18154d470b55245b8d10b91b4c705c8e752c6193f2265dc1426042e45908a5285d0d70b4a38eb54c556152d))))))
(br 208
(br 84
(br 55
(k 8 23 0xab94317651c15f1945dd4317755c96aca2ae8995d28eb08b38ba40c91861cbbac2266b296a2ba55c97b8a24e48c5088f2fe4bceb1576042ae899232866ac99aaa34e18ebb92a1735dc538bfa5614e142818a49032ecd597749c4ad2d081ac2af873a4617630e939ee1ee7583ad1351c2bc50979292c0852a5e6a8585733865e44b9331962c291a2a14a40c658819762fc1cccf2463028383c9ce36c324eb0eb28e328539232665a9154dc36d6514a3544f8b5b3622ca1a662ed6b15a5dc9b8931365fc938cd16b22ce737a31cb49570930bf35c5544e97663cbf86b15a36d2b1334bc28631d6b15a5ecab93725e81853a8e1aa50cb28b09872ba65caaa66af82e8db38a918919330ba838bf92b26e4bcae9af3ad45)
(k 9 26 0x19e36c9796935e68ccb98b16e5fc4f9430e76f4ab8738cd16e4bc3b95761c27d2b1232fc2bcc71034b42ec6d9233dc40d0709713e2fd1309795e3dceb1c10919d644c8197f166754c7875a926a9811d218e2745c89569451c12e2e8eb554af8af14a52473ac20eb30251ca994a2b4a19d51872d4650abac2206aaa2ac683582c2aa996714a49a71064bcae9831725dc354b3256c686597e31a8994714e0d5634898a112a7b8818af14e32c5092d14a59caf8b512e6d8a28f73ad271771ce2c4538cf26e23c294cb0b293706731d773026ccdb1136d49392306594a31d030c708f294589d650c50833c7b8baaa86d844ccf40c7596a1963ac5986785299658819c419832a66594b26e26c5392b12a4e92f09119ebb8c0a5a19e898759ee2dcd5031cdb174658b31ce40d155cc19240d2716639ca997726e21c4189b09d1fc0ce9988f20649899a2a196958bf0cb33c9783f8872ec1669b97317e39cde8bb17b4ac4ccb28af9cf5ad2714351c2ed2f0d5a6e5ecde9555dc16699aa65785b8af8fe51c438a591620c979b62a652cc68a5a9255457cd52c2256525274b4176d798309f4ac9792728651c245032ba4cd1309d0bb0d62aa579491ce5cc5a8598af2e427cad2262fc254c189133c5ccdb4ccae9470bb19e968b991e087245031430d516620c9d07f33c40c9f0a539c274db1929389685f31c2563f8af18e36c4f8cb2069b831d2b1774cd1561cd7))
(br 74
(k 9 25 0xa28c7142284a7354af1b6678770d522c7b8ea24c568a50b125e2e8daa2a1a60e638a8a1e63dc570a118e3f8d719a1e82291e0e23287b8751b420624cd31841336d4e8b0249cb50d709d31c16e3a9e63ac2943aca722a33cd308f12b31cf70b71dc284528cb28e31c9b8bbaa628a618eb2bc2844bcaf11661c478c322635a44c9d40c31c1d4614a524630c35cc75dc7585fa261eeea8cd132b989992b2a61dc3f94b18e0598624ea062fc5b913161226698619e615e7b84e94213abc8eb3545a8f20451aa4e9030274b4a56ab9ab06aa6e819230eaa8a37ab0a660c33545b8b5126514639d62ee1bdad0d6af2554ae8b995d3ac5558d1455a45dca2899aaeb08622ee11eabb0e578185450af244244eb30e264c2a9219619630cd79573064bcbb95e2fc1875ac91a0659818af613a958639b614ed584e8d53cc2bc4acd52c475a4e1962bc5f8911852945a86505d3ac668aa048879196a283f9aa5395305a8ba0e6bb8798aa1c4b113712630c9783336a2b4379a520654c528ea1375cc819ad2d28a86a8792062dc4998e16740ccf177352634a99611e61c4509551aa4e9a61a6284658931852751304194331c2746388f2cc568514af33436d2708f24c23ccf0ee1265f85087744cf70e41b52f6e789bac23ac4549791e49c2c5ab2bc49c5a91519a6058730a0ba328578910da15e4586151429c790cd2926b4f709bb0a6f47b9732be5a45e43aa2a2840a9b51272ee4dd5528a4e827449c6b9222dc32957256578f30c20c33cca70f35dc898bf0f33dc1965389b2264dc979d612e61c538eb1322fcb135469)
(br 164
(k 9 31 0x2943ac6502bc4cd4b594d99a320e5a430a6d89f34d773260fe758f330640d3714b23cab8758b92d661d5f28e30e4cd2f1854b42745aa4e3dc2e62cd3317e2ec759675dd650e749c2853739a6b496861abe55c4796931a16a7995d20651cea983296b089692b14251c6192f2ba3ac348b58ea57cea84ac7b8cf13ac5aca1b45cc95a4e192b098e1ce2846688f61c5f993294ab96719641c61830a5293a30d030a51d47984ea664bc39c65883a066785dce720635c930c0ae61d4799a32ce4cccd90737a67cc392b16762d8d13375469469af257cb085d9d65947baa607512215e798c35dc8185a8c728e30c51ccf1e69392d0bb9e6698a38d33dc14e14e348b92f24cc4f8a5166508b52a640c979d601d2947b8bf09623cbc94716e2669398117213a2285d1271d4ea84892d2d4599766a82a8a10eb1942946a8b92ec1949319e3dc2948f1921aa2964cd3727409d244538932d62e58b40c5dc329321226945d02e8651a65295d1426384e8da18e1aa3ad2f206114c69a513249c748c91d5c506f34e5747985d1d633425ca99872ba478bf1832bc2ec9109d08717613a6188a2ba488c735c2949795725640c758af2b4698b39ee099a9657cb48eb1e6b38c330a3289b94b09b8ca52c1959f32633c1a43503b23d65052a6e4aca598b5846dc309ae1670258316760452d85091574294368c32ce40d690a59ce35c6d9270a53ac1850309934c34cf714b07a348a599e228b492757c15e488eb1ee31c5d1ac4ac4ad6929632c52c3b06d18e6b8cd0bf24454d5f09914a1849795f1d631c6786d16e2fc0ecd34dc2c22446d8f32ae54caf95e30c308b70912ec7586d1ee2e96606250816e4e8af2941484908a2b41748b06534c7142e97608a368699421b634852aba3dc550658bb296488bf16b1a45c8b31860d25b89935545)
(br 176
(k 7 19 0x33d8729cc388a0d2588bb9a6124750d324e5dc48947154244c91872b4048479370c431cf71721621423cc538e71a60e82bc7990348c29c4b0a11bc5b8ea3ac31cf70f703a5c9aa1875cc9b98f1720af6946587328e31cd31aa0627381e4af284a50f716218739c9b94a51c2850309a1c54507baca44cc592730637aa59232d2174d39730aa61c6d10329696915)
(br 54
(k 7 25 0x990a131c3dd5304112462c8f06f27476d8108f69c93835c54d7925e4e8eb1ee1fc274790e225c2ec579531723cc758598db2f27b895a864bd85099244668ca2be51cda8eb2e669d15036d791ae39c8199f3026d458b5a2a8bc8ba1661541ccad256578cd18e1040af33c452e41285952b3dc2647b82a0712c42d0ad0d40e23dd652ecc2aba60449915122284296958daa464dc5d0ca27545)
(k 9 29 0x16730218497844c9b8e229cb389d1ae31633c5796b2fe59c6bb520cabc8e90bb2e4294eb11355c55d2b1574bc62c5cd371b64bd77286b28188aa13a55d1510305ba6e2c4a992f44ca18eb0a748c1e4551ee7141743ba2aaa825a63aaa51d270a192318b44c1ae578cb5dc2bd811814dd550bc916a987ba8e294d514314e49c678f73065e46b8d31b63aca39030aba561d6b5845a8640c6d8cb2f22064eaaa25640d4b246a2806e17207a398799aa40cd31e4478488a2528659030942c5130931841aa488d711e5d86905782b9225286935a2a95509a0bb1a61ccab92f5dc34c5d9aa1a6818899ee206458ea0b96ac3989b9aa15e47848b5e0c31fcd328a14a979133ac142264d50cf1aa104a50792e426a4e25648c9399a16e2ec678f714a0d35ec999230550d21d45e52335577061c7bb16528d507134c308bb89a1a4b90c29422446d9231921c5b5029d774ac614f7286184349b50d33548198e0abae6c2aa60794bc678c397619e498679ee54c5cd2344c0539422c4d51923a43889191e2e4af0d54bc639270348aa5946187519231c8b0a72d44bcd322675819e6a8b161c738a711355c9985e4d9b564bc639973ac61cf70354755a52730a635550c312225e2cd371721dca98e719222c5b89f17e266af8f233c6d8b48e21692f23c9ee61c75815c491ee2e4bb0958e22e4ab8e709f1ce1ec489531e65e4998f22a94a18426a8a0730d31e42a83111e528151ce18f5a4351621765a81692214a289232aa1a42699a0e80f2698cf246a282c46795e5cc91a6e1a41ae5c89199e5a85a91e55448c750b128aa98528818ea2d4dc9aa28a48cc39270ea6682e4a516a54c739730a75dc459871966383a829454c7516658b56758c393744c1aa124b298705254c7530a33454cb518e51440c1ccaf0ee528579ce34c2bcc91ae5d83c8cf16e2565d8db1a6256639232aa3543487528e44cf71155d))))))
(br 109
(k 9 31 0x2be51cd1907694c09872862fe959331c117ea584cd5f13334a44ca29810a195e61ca28d6ada5fd2b15f2aa6b5270a919e515c118128a44c6794b2e6bc90701fd7f31641cb3947694af9272ee6a54914b4fc9d584c283cc1ac6ba2630a44c18aaa57c62d7313f2e6a585894a16b5dca597324ea48d6a665149d0b228a296999132aa5cc5a952b7895aba25a5145cd1314b2ceb0832b0241c75955286478c3969316604598998770d22d44382bd4540cae8711672344cd81114274931d63cc0ec819a644c33d4b0b551c5a57314b4b421d3f0b112b4bc3994729633c53838a064b44e93f05935ca51030a92925291e0d2152c089d554306a497319a41cd893f1a6b6b0e344da95f28e6a4978f306116460c3b2265744bcc38921e65cc59913306344698e62262bd0313f2961a28197f306226c392d23c40c979d61030a668b023a85382b4cf1a49f8bf1662ba9782c94235c4bc275030a70cb40c498cf13a2842854b15c2bcd70931cca5614256978bf1855ec40cbc97b514798a28d33ac5dc5b8a73522dea28d32be9982fd8f52c61d3f1953713f09d0974b45395d19641d5730251c30d4b04ea2652ca3889ae635c52ccf4dca28af8ab94730630d2d49c5ac899d62d24fd430a713a64c579430a734c898b79875cd2b1432aa23ca392f3dcc7)
(br 163
(k 7 24 0x196c2a5a55cb48389a62fc4987984f8f34dc618b230a36879a4e1e6588cf1853dc8395f30e37204cafe6b8a717b4dcc78cf60435d272c257c6d4d2ae641d030b48b9a069b9273722fc7b9a220630cc38f32bea2868869a5a354d38f30cf26e5a4b095f20e8193f1ee5cc7594552c1ae658f320e3ac13d272ae26e81a2626e1ae89903574206b4a861d649d49)
(br 91
(k 9 27 0x3dc5cccfa964e92d11e4dc9796f1425cc9f8af19e2925285917e24c5d9ae14535cb993720e4bc95aa612d614958bf25e284ab8b126618e25ac29ee33c69a2617344c4fd375741068986ba66284578972e60b34cc9308b4ac638b517e548af92f19e55ca28aaa664fd270328b33dc5395d2aa284354458ea2d44cd370218fe5887b9492941fcbb153296a29d616d0591522ed4b294ae86aa4e15e1aa54949176274650f71b4aa89b8ea266978b6a0e29641cc714b1872ba9b9b50d769c4fd5725e555130a49572aac28a933e5742eceb2661b45744c89d24e3a8f714b61d6f0d70cb52c758f71422f69587736aa2b8a16a6882bcd715f296a283fb0a344aa8b78bf24e3a8aaa26798968a725652c4996f13a4fc579371532ec1ee8998e142658d117e1d644cc59a6266678938dea664acb795335c196a58a5a264acab96924e4dd810a5ade27ea9961292554524ae96a344f313312b35c3ad4b19e3444acf75156b06ba5644c9793f1aa30a35d270d157c49d5d12b15e9b8abada2baa284fcf31372962dab9a56a48a599e28a838a286895f3cc575074cc2267b98e1ee52cc089706524c639332a58f)
(br 181
(k 9 26 0x18e0c3a6e4b4cbaeea598b2c255c326b69a94aca195306d0eac0831d771772e55d07b97e2ba4f8cf286899551a526ea283347f28a50c538af19e54896a0615e0fc638d31962ec9f8bf153614d493735c1fc6b94314e0ca298592ba40cc38b11421ee2a44e9031ae63955169514352d235d5d1ce4bc5bd4917369cb0879a8a5e49f85ed5d09d52489a6e26ea98d393f1ee27c658833aca18515491ae61c89a962a652d2d0d312e62cabb02758f71622745f8cf19324c578758ee2a64586a9ce2ba658aeb4e2ba799570c9aba694418c3a925844e96d2a660496a560d34dd3f286d68d48d4b165142cc6bb268182bcbbaba4fca289d286584c097949c44c40d2d10352ca1863a56196588589d63345cc9f94b2862ec7592f3dca91612e625c818eb19a6a40d66b8931762ee209031e63ac6785497e335491a628ad88f717331654d7913760415a6b8d50a92ec758f319a3dcb7b4e5753329413a3a8a11e63ac5c903286514d11030fe2fc5c8354998424aca909d2b4658d31e618754c4b54b142354938b5169554d70cb1425e5450e716926e52d45524306a592d2aa2945a8d52a666cc59c10e71e6a29812f61d81d8b492b69c5a8a11e6688458750a1524bcae61d26a47baba1ae4ac658a119a29c7b8f317e50c4b4aaa265b4a5879a6e12ec08c0aa6c285cd4925a13a8995d2a649c4ad4564c604b694928a52c9b9d626e9f8962e632c6b8bf92f1a26b4c09a32e6614749a75a4798cf2f240c898515874cc584a28f71a63cc93ace4fc515430ae9aaab832da924e66c4b99f2c244cc095727e4cd6f0991852bcab99f2865e4758b7a5e4cd550c7a6665cc29a32562664e8aeb0e604aa9131e69b855d854b46f)
(k 9 27 0x5cd9f1ae39c39cbb052196579270bb3ac508579272d231c8b10324e9f89f9e617e95862d731420a472cc9af2698c18b3ae64fc31ccb14217631c679932e6a58e91332fc971731b107f09d40c25cd31eed48c714226eb98c399a64c45a96226ab834d132e69782bc9b8d69585a51349c35d436142966b97928a524ab8b117e39c9783599e10352c3f1ee27e75889a4e2bea18a4a5634a286c5ae654854b6a15f62c6156f2ce4fc695330899a69b87b91e1ae2bc9f907266658b79373cc62d4312740c34c6393f1ee75866ccb8f74ac3f895b1633c818c3b3e2be9994314949cd50f730e5ecb49b532e50d4557434e33d032922fc4dcc39ce57440cb6ae61452ae4cca52be34483877292698818cf326604d70a510334c8992f3cc574aa9772ae166738d71733ccaf1333dc44c24cf30a540d3f0a52be2a48b14b15234c97b526c4d29932fe60cb384bb022847997b2c2528af14b1b4b982b9a25b4afa5a2923ccb492d2be34aaa8b99335dc1c16c5335142064bb021675148991637825d8150c59cb98b999644c9693f2aa302356aeaf62e6a185d9ee938998a28ca61852c24caa95a4bda528630c5cd490c35bc2d4619696145b5b53621a2c084cca48d16954517335435da94ad8f))))))))))
(br 123
(br 137
(k 9 26 0x19ece8b114a2849f8b3052aca548349d61663f8950c92ca2cc9d89519e5e4cd0750772fc152aa90a324508594a917e9a83b8c96142b57d13207733c5f92e1523f85d9d6162458a50933345849516112a5e4b68eb2ae5cc3b9550c92ca15a9a89912a348a55bc52c5f89719a324ab8bb2cc8f19d10a17e3f8951623ac599793446989a8b096e13529e699663cc5486997623c584c90bb21411e3b87f069acabf9ab2d2235710d303da6a3f88d55412e47b0e1a61a65b8d21a626a0823495929e5dade13e2cc950c92aa1fd530d12e22a4c28968b894316e2a53b4d4a985d8d116e4285ad355bc16e498772542fa5b8d26784994a4e82153b1164acc28450ca55c4ac919763cc758b312b342174318429322dc4b8b28d217e998b3027294d30498ee1344f9530d25542ea5a2ba294b1041a9e4fca103114a30e229920cf5f41366983e97e4fc6783f96650c33cbf96f1d62cc5d89f675650aa2c4d12e46345287504997eaa8aba9e2aab78aa8b729e2658109f2842a4d68990ca6842844f94a6d4349414b45cc3905fb42308604930c290a3aeb09a11f45fca09424ec7486f17762cc2ae62645d9af1661d4e59a91876d43a54127e55cc4a5a256b6820c85554a1aca31a27e4e8508aaaba4b4b88591a21b44c8ea9185c48530a0fa4998930233d7905f54b1d6ab93b51c06b4ed6913b0fc3441a9421266795928206b5852d05b8d69585f93f2de2caaa8c253c27c675655753531c5c45c86913261c3f8cf2e658c2646391e13aa18d0b1609b2dca105d90a2c43b8cf13f34d791790fe5842eccf30ac083f92b13e5bc5d8b930e33d5517313eb284292b2ca5f8528b70b72742dca10a12a5331871429381dc4f88b27e2644a89b1522853b2c61fc439a12f219e638f31d629e284b717e9a84d8589a62fc5c8b9aaa2a4798aa9892ec6d4554b4d5)
(br 149
(br 106
(k 8 22 0x538fa698ee1765f84f84294a2748b02e8b38ee5da760772749b13b09f0de698872c40d222d5748c5b52d04fa1e14c978bf39c2fc3b8692bc2920fa5c85d09d2c49a89aaba5daaa0b126c2bc9d1431bc2c8da10a4a825427ca734c438bf2924cc428a517248c3689b15e5b86981dc5b2fcf304183b8439063792f20a54c1c8a52ec5852316e5cc4a9521431bc1c8a195e12c2ed350bb48c5b89b2e668848ca90a529c688790b22545b87d25a2642ec4a92d2fc5798e0de4bc5a50f1a62644a86988b29cb98aa853976638b393e12f34c9b35e4cc1768789b276a18a19ce1ce2bcaa8952e6918344bb2fc21cf31ac16c29cc729e48c2a8799161dc3d89b0de344488e715e2a4a11231421843a9490b621c2e46b18e3162989516312a21c6896213e3e863aaa1721f4a989f1a231c358a51e69785c9a615e10e9788b0af27ca789b2dceb)
(br 99
(br 117
(k 6 13 0xa588d0ea2f8b30b329c238b7afe595570af58c1cebf96f1665542387b2aea9811a599930f6a99631fc2e42cc471635fc5793b4bc08e978a70e75fc5985f132308aa90522a54c599891423a54f)
(br 109
(k 5 12 0x2652f23424d0f14a21c1acbb1632dc2f84d88d2bc1423aa9e14231653afe14e53c5d97f50c50c61)
(br 185
(k 7 18 0x10f2a6d296f2924bc4e8b716520c538c094b25e3a44b03f2960a52fd5705750c5087399312616caf0af14c338bba5e5bc538b72cd15306584b692d14a184a089d14e65cc38932de39d2305997e20c65ce70ce15e2f8b72966fc3789f16d43c12c9b1af17e9191604365d6316f25e2dd3b)
(br 211
(k 7 17 0x22a29c2cc930fe2dc4f82a4a526ca485f92a1264c8308a516e134b905cb42508348a74ec1fc4193a3129683784e96f2e4978750a72fc5085293e18b274b722a2ccd315d28654c3889325a1ac4d9631661fc58c4983f2c250c9686b2fc292b0afeb28a597717e58c43d6f25a14acf88a9661fd23)
(k 9 27 0x8a8a9aaa514c58a117724653c26a52475163594595850d348cd08c686f29c7487b10c12ac68a91726141bc61142514295746356125a0b31652958d19f4d4198c916e10e5d9630de1665385992f14c1665f86110a284a18c92de58c438a71a62e85386997e17c431712d65849a9650de31ab695d2825bca294306f58c9db6a0af5bc8788a97e9185d87d18d2cc2cc4729615e298c4a5a4985984a97e4545793b29643c8b0fc2ca508b910a41858d8509d4d425e529662826998912a2c22342185d08a4b465d3509a4ec54c8512d2e55506f5144ec20c9d18d2cc4a8d328ada8598722de3085fcb09a64bc578c696650c2ed635940de5098925e2bc5953b0b339ca5a2a3583243797f27662ca789531ab08378d30e76343d8861810de3ea920de1cec68ba085176aa98b15e53cc68936bc34c5994f30631aa98c693631ad78b291a166bfb3a1652a464897976254528461c12cc348d30a55842cc930bb3242947111c34c418b31262141bc5d1af524591491ce34c4985f95e4ec6b0bb13e2944689b2ae53cd08932841ad630d316b2bc3f8bf48d0504154f55c749832d650c2e45daba0decf86b0fe30653cb786743c3d85ac9b4bc43cb70d32fc286cf8bf12a1fd2315e1d87389332e2dc9a95d25a5fcb18bf05f48c969412ca20cc996b35e2fcaf17139ca48a797f0f24983ab0e5b42bcb904695e3f86716e29e97b1a25e5081ad5313a2844d8a708a8ba2944e91a11a33837ac616f235230670bf21e29c8506f5145094f0ba5c8549661669784196e5d88794f13e2c65f8b725e1d80ec9b14e2cc4e915184234594a51650d6524b91492fc598134b94b421c35a2a2924ecbe8a12464d45294f1662dc9d09d2ca2cd0534ddb)))))
(br 92
(k 8 31 0x8517e0ce4992f34228445841a4629441450c0ee498622dc9d077624095550771841855d0a107429c5914a1051323b8a716e6b44e8a11364b42e83514a5880d6468ee20a554b114a2dc454144c96d3125dc9197d14e5241789b286514528b725a5f8498870de2dcd08a14544b44ed153441365f81911a264a497d2de29c1fc9d27658c5548709d2dc1dc4514a285650a10a53a4b285faaa4cc53d6f1553446325e6982eca505d1dc459231265985f8da1264f8294bb13e548a78b10992fc5089f25e1a24e9e613e58ce70a916516254c5b8b30ae16e3485f0a5114979a67582c43f97e21c4c89d13e3ac9784f88b24c2ec6b166284748b72bc2cc2144e9762dc3162cd1514a24c3e97114225eb684d3ac7495d25a13aa4868ac22fcc9)
(k 9 32 0xcd06b1221c43c89959435e56a861e61225db3e014a922645baca585050996841ac5d9670bb2bc3914a1a26481acbb2921a2a18c217e2ca668d32cc454550bf0d12bcaa8878ad1a20d2344bf13e2fe5b859ade5945287d2ec39c3d0771ce978578fe2544bc5b9e625e1664f8c59767585c4bf24c31a1a2c0859a2a2b57f0692eccb859ade1571dd630830fe22c878be13ebb83449f12a22c5997e34a9d92f34c3346d8c092613e598790a123458c5f8de264528568cd0f2234334a5132ce8ceb6a06b2ec598ad5b415ab096e0a529c6892312636c34c7f16e17425468ac21a63785d9ce0aa4589117e588e082a9a23826d95e32427c2ecb31a22fc5389312a2642ccdb11626c5b8649e63ac698052b19571c42c96d2aa345b509316e605651c126a8283b8a15843444ab128aa8a28a324254b314934c4c879a5e29c4d8a99d625a688db0bf16e3ac738db13629c7f0bb1b6378c239836c5384290e09256953083324bb0db1c421c670be14225e5097f0d65d90f0ce294238330a653cdb2e62a4998ee1f43f80631dca995e1e4d386709649c7b2e61f42f87f2cc15e49cb32640ee1a84714254c3c8690be2643e87f2c44a83b91615e3249f0831665cc458378ee43c4a87d13e3242f92614e25e5989f3cc2ec5396e16911a6d8a520a1a43b8a716e4d85d9ce3a40e65984b1e62b44286f1061064f93b0b094925e624b70994143c88515a284a71222340964f8ee0fe4d89309b16629cd10aa9262345286310e2dc2dc349163444f92f1661c4bb0a096e1dce934c9d))))
(k 6 19 0x33d2350c328eb16e4bc969352cc538a198e1664785297e42916a19591262fc5289f12a5bcbe91530a1cc638aba464b49a9a60a726a69a762923ad4f)))
(br 138
(br 131
(br 155
(k 8 28 0x35a579532ee53c8193f2562e45a94309325650c4d98f2f66396316e2d4588af31226c358b2a8e3a9031726142faa594716452dbb1890752ddad3322963385f98e3343b86b4953a45952f34c29c4994713623c668a915e2dc95895b1e15e5f891174206578b916a2fca78c72be2749f9632862aa958de29640c998cd28631caf9633245cc678c910331cc396f0b292651481a962869f8538bf58c5552b0d31dc554cb0d32dc669b61262bce70b915e1b4c28a907f4bc538d10d352c2e46d96218e2dc5ca0a3342c4e710532ceb)
(k 9 26 0xc927e594b895f2f25bcc329614228a29ea596515e699a90ee2869d96f4d430ea19ab16257c5f97f2de6a5570c95b4b18e70c397b31c5ecd316a2e667c52d4f3020a59725a4bf95727e2444ab0aac8b4a762be97a6a2865885555954cb29592d257d431ce35c459532c62bc9d8d11865b41bd5528ea2a060a79a640c3097f0ee9a8bf16e33c739a92c65b4aa93b2de54d9b0d72b267c6797b0b92f65cc5dd8328e33d031ce19e5f8aba0ab08618752e624c4585714e2e41929a88b0ae3345b93b2a65bd4f296276638d31551cceb0d319e284688b52fa27c37897992206738b71ae51c5f9430d352c4595759c2c2679ab2d25bcb38eb1265145cd3b32c2bc15e65839caf5145b8bf1222aa668b51ae0cb2bc459861ceb189796f3acb694b1ccb9867a8661c698b985648b34c344eb1361a65f92f16725ea58758da19e54869967414b904b14235c5a85891615e4d8930de32429cb916e6d4254971350ea344aa9a6192bc824ccb0732dc6494b1ac0ea5b8c91725950505c93e2bc6998f1424144b86b192a189a8679967381b4a196f31e4ecbe96d564d690530c33c61a5e3a49d4cc0bf0c933c24c5398ea197f3564bc9fa6a1dc9d88516e5b452c31d3b5547596f2ce2cab18a59966d819c4585b95e59c6ac7332caf92f14b35c2e8578de13a5c9630fe1651728289b16a3a46692f04ea8a378aa8b718e24c08649967196a995e10a24d430618e62e4a194228a16f2bd531622e850d614d472c50a960de2bea194b2c64bd7334c2744eccb3242bc549ce16e17257858986324668571ce32c3a8ab94e2ae4146992f2da4eccf98319a638738cb52ceb0ab9261dc758cd1622dc61863a5e2fc9d8cb36d2b))
(br 155
(br 104
(k 8 35 0xb1afa1412c25b4b98570ba2ec5a8c90ea2dcdb4cc588d525e13ea585d84d85f077514589412be26cb0a66578870de1ccc59a930a554479b65cc36c69a9658c9793f0feb28594970ee23c879b52c6d68555b54ac52c36d731ab2bc5cc8f0fa1b69f869a8e504af87762419f594d695e15ea093f16223c4b989296598aa81dacaa9867d452c251ca188f2f64fc5d9ad2c69189598e2e65082bd450c21bc5c8c92e651c6a9ad2a65943f8bb1470de594b129e0e632ccd0d352c192b78b29765052f0c931ceb07587594b1a61c45c8c719e4b99311e2dca3a8a6b45143d0db254508cb27e282b99530a39b62987f13e498598770ce61cbd84e97658c5a8a90af34c4c87b0be15e4790f1362d216a3b8930772ec14e5791e1968793f0c25fc504bf992264db1722ca51c87a961a61d49506f16716523cb09b63ac3e8b316d17452dad0b348ca08931425886d86d976324598539a665cc18b92a69783788731d03)
(br 84
(k 9 24 0x6b9262562fc32caf0e912e414cf06b2ccd398f4cc2966598e17e06b33d6132e5dd430c78b335c9786ba8e57ca0ae614b35d3f06b996a784994b2ceb18595432e62cc4b8dd8f62dcb5973352b2849ada19c6ac7328630eaa8678bf2e65042ed5f2aa5fd9905797e5cd8f4cc0ceb285d91e4bc5fa96286274959a925e2ec5b96709223cb094b58c21450c932c69f8a185faee23c878b30b597f5844ccbf514b4899aaa2ee9586b97752c52d8b09586f24c5f8b731c52cb2a7e659b654c4ccd58a0ac62c4398bb48c32c2eca788f12a3a46d94116224c2c8b29361d2b995e0f2918a9ac252c2c25cc2ccaa8de6a4a795e52d2b15318f324b994f1aa2d45c8cd16e09663886244594668af192b19d614f0931052ed2b1365846f2a61662bca789b0cd0af4bceb11ed394b0b327469c998c919c2fc598cd48c29e59ae615e4ccd70b317e4cc7913317e2eca78d732c9f9ce1652ce63d6d1d662c28eb2a9654c5056319253c5b47499720a53c31d4b28654caf8585415dc52caf96d62c5cc5a56d29e62d8f5f42faa094f2a624c978ee161504918931663245c8b125e52c8297d31253c4d82554129e2c482b3a5b5450c735225cd09b520a6b4ce94b3163acb98a5936624a994f19261cb4b8606b1366d94b1d263c4b92f19212ea78a7a0a382cb8775542da6d81ec5d95e26ca994b28e1d24f8b9992658b9b2e2825995f0cb53c4bc659d61767386da7e29e3ac6b8a10f624c7901bd6532ca29622d424cb909d14b32c7592f16a4fcd515d03)
(br 54
(k 9 25 0xbf1622749f979296b29b673409b51c9f9a32822e5656a4cb85f9ce3ac919032be133594739031dc5acc0aa61431d22845c9231ae624c0a8e54c594cb5cc5b52b36a53c1765f881a0a31c25cd58b92c640d4b05d9ce66881859a567485f8cd48c5aca98b718e59cb294128e2ec6a8b9296758a18a0a8e52c5f9b6be84e86d8c496654c1dd030af3ac5b8a7b52be8d4a822fc5892a0678a19b62fc638851422cd656649192b1d62e4a590334253c2bd7d1aa58d6102c48295e759832de35c39c5d8d758c63d8719e50c17e65a1e2c29194b0cf18e2ec6b8bf0c258c4885919a154428991926d9035142dc1964e9762845f86d96621e579810af58c5c8770b184fb56a5a5621e6054f16718e4bcb28d596352ce716354c2c66d94548c4bc658579052ec6a84b99a36c5b8c72967585d90f065a0a61c26cb08992d21dd673165787f1261872ec649ab35c598b91053ac6392f12f58c18e82a9e1969f8758b152c0d732d470be5fc4792f27e52cdb40d85)
(k 9 24 0x31c5c86d86da562dc08cc731e2d636cb30db50caf0d333c0be339ce1ce36c2e43495e5d8878e71d62dcc90db0db25e579ae1ae4f86990e2c43093f1361e4db18e3544f88d1323243ac589770f652cb90c754c59859cbb16719c63a461b6274698be1b652c7590f16a34c6a89f1729786b95364d030771660fa588eb0b12ec4285b98e1ae4785b93608c4f82cc7915c6688d0b11c428a53c958f214c6b8d48d254c668468a21ae2cc4108d08c3895e08d1c4b08d70fa624428d51242dcc932c0ee6988f2be0ee7590312b32c638d727e25c54d7307b50c2da58cb3ae6335470cd17d674a296d12f2d46519d16632cc095525e5dcd694520a5e4c494336c1545a86389f0f46687f1ce1b6b192f28a5e45c8d72fc51c6b86f1ce4142bceb2460ee6689319e0ee1428199618f1943349931c5144c8499d635c39d4b4ac34c5997e0cb206578d717e33c24ce727c29c9f9632fe52c388850e61844789312f33c4c84bd652c41950320a6db0a2061ce959b331e6b4678cb1d651d4f1641ce3b84f8e72fc5097918e32ca78651d6a086157d09b12f36c4796317d4cc5f5232bc63dc11472be554a5b122e65989fb5a15e31cb392f35a25c5b8b13ac5f4554c48972865cc598bf1a12c42c54736c6985b49d58475866a9e54ccb06da1e4ac9195f2a653c9f9631222645f8b31d6828698b12c64fc4f8b713a15c8282dceb31ca10b11362dc4c9692f2334b99c150424c5b87f1662bc5a52b05717427426dad1b69988d17e6b8b48b535a58ca79052961746b95f0de1fc4988293e2cc9785791e2342d499050afe2cc57830ad2234c70b512332cb69620b132ceb40c95))))
(br 71
(k 0 0 0x0)
(br 169
(k 8 26 0x578ab8a29663346495e5d9ce30c58d5f2de1cea784997e1ce28a5f98b1d257d230771ec2ecb189d29ed38b08738bf22c5c9730f231c4eafe0e70aa5cd854bc5fcd30b316134c4d857a4652c4a96e50c1422ec918932e639ceb0f622ca18af17e275550bf26613e498eb0b12bc284b729e6586655516325ec294f5ac17616a4989d1424ecd30b914267cc18af0d66385099255c5ad7305d1ce618b38d310662cdf96f2e62fd231812dd0f0398fe10e4e88b1d652c2e52f07f1742e44e96279a5633c81979)
(br 159
(k 3 3 0xdb26a35c2c4cb)
(br 149
(br 106
(k 7 19 0x34c7390e60cb98c326657c4f9e61e634c6897e10e5d8c714343c5b8a594f3ac1ac32ce716e48c9990f09992315e738b72962e4bb03f2fc48cf30eb62c69879a86588878bf16627cb797326631c508438e717ea58792762bcd7034c6f172b08c287230ad48c29d6174615231322845c4591528288295730e0f3614b2a8a4ecb990f2d634c274d71a22cad495f0d352d2f)
(br 99
(k 8 18 0x4ea96514af94314360c31246a466d82d4931cc0ae4e90622ca786489d94f2343096614e20a36ccc9ae27c6594f17e5d8648d70d22bc598a129e61838a9e4bcb295f13230aaa9431a22cd6909923435c5b9421b624d4b34c30c3f8a913e29c358851764bc9d8bf18526a5945f943296344d32ae5c8a29571575a4cc94b0474bca78498a71925c8bb3ac20a69869a8a36cabafe08d6f42bd8128a2fca584589d25e2fc64caf2bec38a2b325b46654f14f30e13aab9735fce7)
(br 92
(k 7 21 0x2662744988516e578de0f322d4b35c9d87f1d620c4d8b10b708a07493a3b8a135ca58509622ce53cf31c94bc689a61a65f879aae0d13ad230b313e1fc4bceb1a22fcc909f0fe26c438a71ae2964e8458da344c310506f4bc99843a8661c419571a248c4f8c92962c45f97628630c1dca294f18622ca192f142698b597d28a324b78aaad29d8458da0de5494b13e55d0f)
(k 9 30 0x2aa30d631162bc5485fb1234c0bb1bcaf122334a58e09a61a6d39b62de4bccc9d619d1d63582646f2cca181acdb43c2a4e71896d44681a47391ac2839ca9584648598e2328166668cb13e2449a8b77041ac658b217eb08b11a6162619e60b72aa0ca2c8a12a45886d26a1c4b896112a2c62bcaa9d612a69a0a063cbb2a4c4885286244308a71cc388f30f61e44f89506b2dc0fccb12f3243250518634cd70d30a118f35c758db16e4a8f30e21424585d91a0e255c5902e9421624a88d29e55c5717e1e4248b088a166da8851921a12fac2aaa70430a468951b62fc290c212a688911542ce599af36c5d86b1065785f16a2dc508c90fe15e6189f1ce1766b97f0db57c30d7b1432be55482a662fe4582c49193b2ae658b09b62c2618b53162dc648b49a26a45156d14550cafa1e28628a32c9d92314250cb69891435956716930a5b4c49655acb9897ac62c22dc4fafe57cd30abaee39cb19d20a29a6878829ce57c978f32d2714aa8e935aa78a29ab25e2c22d2c29a92da57cbd9892ee18468a1e1b6c58f31a65cd4b1890d30a92ecc4973166176508a78f61444882ccd31c5b10b70a421c8791a29657ca79632ae554b986f2461e47485d8522cce70b71844c86b96a1d2648a59ab2aa57c52ca113e2bc2d4d330c2cca788d13e2bc3b9e614543d7f1432be0b6658991922dc32ce908d34c5550f0a7176a58abafe514db0585632bc9990f29634ca78a12fe68afa1963025546196d1555945552f1773a41dd632bc5a4a10c25fc2dcb292f43c5fce088d2e299830abe0f3594b19231923446d86da1ea582d6b495519260c9a99b60430d0f53c594325632c25fc9195f302b985790f08332c688c91b648cb9a7615e3564ecbf8930ee324554cb10652cdb21e27d575bc9d))))
(k 6 17 0x1ae819a6538c931d3511a26a618598ea2c46785e4c736cc6867ada1aeaa8818a13362c46594b08d17252c589521b42a4db12a2c6b494f58413a67a4619e5f8c29552f253cb689f2ca40d0f)))))))
(br 103
(br 131
(k 9 29 0x26aa59530b110336c618e917e4144d4cd3360932063ca265bcd596709315540c738912ce5149b9053122b4a1a965ecb952d0310322c9b89b2ae2b4c48a188b30cb785f503514829671352bc30cd70d23a49d09b11336d63063a965cc9b9632ce66c458fe296a9aca6342e652cb195518e334d596f316b28c326e0e42e93516e226276b190312a244648ad1622fc549b62cac1a5e1b691817331c8502f24c5245689127462581162a596718f254ab85b0a740c3b88b15e15736cb18af50c14b36d372ae5c42bc4da6a2543b88b5ec2149b8772c2254a79432964d5130af66c292a595329e25457b1a1722aa57a466989a86d8358834ed032de24636c9b28a16130a4152352ca48818db44c26c6da6e3354705289d0e90472e45293618c4d4348f62c22bc9334c334bd8e6116738a902bc83564a988b15224ccd98325e818b995716740d230e952422ca38ad2ce5542e8b11a612a498b717e14e54845936136918c91ce3354b0d31862d4978bf19a5244d94b16c30e106398619264e96309d22c54c5916e13a39c378a728a14cc585b246124498b7172578538c34bc40c4a9ae316548cd1363a53b07b1369b83444a84f8b92d43697124cae8b1186664668b717e5ec548d32c613a4da269989184e94740ca796f26e26e1ae4dcaf29644c4f9871221991524d43e88d14a415590ad11c2bcc92f252c5b84684704720c819622068988189515e6b93a2fc13a5b8bf1622bc8b0af0af4dc594cccb)
(br 137
(br 129
(k 9 29 0x1720619765fdbb3564ecb5861af22e53529626a624a1b0a59cb685d9062ec35cb92b43c96d09d2445285cae61cc584a916a26a2e4368a90de234529732da208569a60830a6b098e02493a568b919634c5fcb314b31c528560e1a6a23c9d97f5845727e06d172569321472f29a94319662c399632ce1269f8568cb49cdb5940ad0e220c48acab089691e57424eb08a613ac58590835e469896972c684d45484125ab09aa1762fa26ab29b61b69398b60c1062e46a8c7594d10cb1761ec5996d2ce55416725ccdac23553b3163b8584568770ae10cc98912e6c38b50be9556645555915509f166a097d58426aa097d5dc5f53b0d752c5f432c5d8b32daccb5e0ad5f4cc99334e51cac8910b3345ab0831666a93a15a1722c4b994b1222b5610851765cc5886a8ea6d44a9a2176aab7a0ad17d2aab08772ee5c4a389aab259ce298d1a22949d0f21226a905154aea6618628e5d967192554a593b3061ec49aa62c626a5d8a9996a781d5551590ba34452ace324bc96d18e5049f9531b653d2f)
(k 9 32 0xb324e2544dc2952d2b42b53330211e9d89d8a61762de9d8cba5e5b46187f27e3b8b293f2fc63413e2645f8a516ecc8c71365856530227e968b281ec994dc53cc72460e5851430eed089693a2de27452d2d0b94bc1dd3318e53ca1a6a28216eb28ac9662e4ae85856531ca194f5c42b43b92a6981865694129e52c4887519a13e5a89697e29427c9d12d18c274b70b2972639a61b40b71a4d314a4a8d115224e65ae604716eb087d15a2664b42d9aa1ac6a49696612a7487109d8ee234529724dca196217e2a44d89516653c6896f09d1322c4528cd1522cc478d52de5749f89b2464bca79531dd7916313334c4a8d118e26c9a825cb715a0a65d89b0d63a46196918e50c6588f4ec2ed2324ea385b83697d20a5bc9a93a54c1fd7317d4dc478bf07317c9f9261765c4c29612765b4c49812e62344a86910a41425d5d29e1555543aa5e3a44c9734b43389b2c21e4214450854fc2a49f8970ea1c49d0bb1b46889fa6a11e5853b2e209726ab08d350434c5daba0d34fd435942745d8d31ae5c44a94f342634595355f411e2d6b7a5a3f85bd2d0c65aca19730bb4d44b92609d12e34caeacabc84ec5ccd31264ea8e2e22b29d81a497166b084ba8e2fca195d0d7664b185d83396b1cc669261fc26a1664a93a69a660a092e4e85b11a15a648b117e2cc9f94f0a923c9192d32c2144bc5b88529e968594852ec2145d92e93812654aca58ca193b30a2ca5a8712f25bc4684797653c2dc9b31cdb))
(br 129
(k 0 0 0x0)
(br 97
(k 2 1 0x738c7)
(br 167
(k 5 19 0xd712e504828b918e2c46a87f1ce2bd3724e6d49a92f0a620c9d943)
(br 145
(k 5 29 0xde6dc2dade2fc4d96316e31cbf88f1265eca19534dc9f98d0ce49ca38d30fe4b4b593b29622c878bb)
(br 157
(k 6 24 0xb282c2b996936d6531630e878979ae50d4913354ca385512a28ebe93a5746395525a6d45893504ea665c88f)
(k 9 32 0x2cc1529994708535c699870aa4144a9852756117e2860b099639d330b78ea598951654145c8489a66149693a2fc4783246d96b5b4d09ab1a64bc96865aee58c9a8bf52c2e62e4879611ce22d3314a574c292d26a57a9226abe8cd0aaa6652c978b954c51cc714302fc698b489d1a64d93f50c3f98716e0d66b8d50a628668aca4bc5957743c9695312a1dc50cc716628673832c7487d0e629c5b89713235c4d82593e3550f16a09b41433a828e909654ccb1a64e83b8ba176668bf035d5932c1d2659535dca285910f2fc7905543d99626c6b8630cb12ca98578e68792a082a1e3245a8af1764e92617624ce70658bb2bc4d9660732ee324d694932cb29a213635c3987f1ce1ae598bb1a22fcc3a96998698152b299b2824e89519a4145f8b51a25744145f9761ae6aa6610f2ec6989750c6388f51c0f69994358c27e34ca28d117e176a59872c62640bb50c3890a1b4878732756512a07315526ca185f1ae2ed4b15e14d4907316c58cb309d0579aea18a724c2e63a4588a72864e85316665877074a1e2dcb38b520ac78692bc599a912a2ca6b8a511a0471ae2949d3022cc5a85687534e2dc6887b2bc66457ae6398275592aa2a82bd650855dc5f92e15e0af32c2985f16a3342a99b1cc5ba8213a0d714a3a49d36a2c2a295d2bc491410d0ade524af1770e56309b286264498a096e1361365949d0b235c275452bc0e65796628635c648b31242bc4d9220e6528ac99a2fdbd03d8b3274c082c8aa5745b8bf12e5d86a56534c15a4e8972c452413a4b8b332c5d81e8749960a61d44a85f16229c1ca8612e2b45917628628acd966578575653020da4b94b2e65242d8690f22ec5385d8eed381b4af1540f6598a73661dcd30589362ccc3955176bf85d8b304d91a658a535c574cc25d2d14b12e12a3991e09b50c2d85f1621d25792d1a6136a584d9ae1a6c4a8e143594b78a90962dc5a90f0b22ecc736d37))))))))
(br 153
(br 78
(br 131
(k 7 28 0x8d2062bc4684a9866586116a2e59f0b648c3184f9051ec95830c46996588234c32b2c785650339c2e4e92960c34ed2f0c3206498324cb5fc4148b0cb0c3196819af0c223430c6586592e58c95afe2a46898f44c26a1b45494b2b24b88b2a62846b87325629cc79232dc1965793615332c898e70ee3456f0819ae3f85b8a71bc1d24d44a9134acac82bcb126c618959a22264594b1964bcd3)
(br 137
(k 8 25 0x34cd11723f8349762e61fcd70be116618554972f64ecc58bb0fe4146a9414bc4bc508d71265b84d937176818cb09e3492e1cc428b116a2357f15216e498bb19226a1526487b1062cc5d8b540c40cbfa4e28e52caa9592e422c2e6bf99b40c69955176618698970c940c5986b9552b22d46b0d32ec3d8b91dc5952b1a20851a2bf8a51522c4648bb1721724dc3d93b16a504a194b2ae234598bb40daf0d486b5fc95a0a2fe2e6699aa0ee978658850e62eca58c311a49cb18c917224d6f27c4bd8f)
(br 161
(k 8 24 0x12a32c1e44aa1e1ce3086f54b57c27c6f0c32bcb190f1a23c96b15a3245a9932be2ec359ad1e650473ab229640cacb5e13e2bcb10ac8e71aa25ccb1a68282ec58d2b2bc2bc9737e684c99d71165b4db043cd7594b18b10b957cb886d12a1ae5a8c920a7489b8234594db4dc618f367c958e717908d19630c45971342324beac22fa6052b57cc68ac86b93eb68b896a25439c6da0a1ae308d526abb8538354af39c748344648b51269b8b320a1bc568e740c5c8958af34c2bcc30712ee5c46196328a284eb8952f23a4b68ad1a26db1e1af4ac4c95916265cb988312a43ccf98b0be2e4818f316a354618d113e35d2710f20635d7f)
(br 149
(k 9 26 0x5b9552da59c3a42dc618fe0c352d0f26a26a30cb392a1bc16aa593e19622d930529961d26995e1262c21dcb7172634b697d0de5146a93513e32453052a924d4b6945302b59ae10f1acbb16255c0f634d6f0a710a26cbf8b11fc57c3797f13630cb70b763c2feb08d32962ec3da1e15a2ccaf8c324c43c648d124410a618d313643c588b316a2184d87496e5dccb2146f50448874aee15a4c8b31262945043515715c2aa3b9411ec1acb118609907cbb94e1861d20f99312c282d690514e2d8749550b6cd85bae6132504589a60cb186428b707735c148af8e62a4488e96ac2ca1ecb1983302254b099b5246ac6d1a22a46ba6e165524af95731a35c6997d2c232432d731655546191a5785d8648a091a294525550598de4d4c98cb49c24e298b6176698b51a2254554939ae5785844a99331a5bcaaa9259c5949b43ca597f6bcdb0b708330c4d4cb15207f67cdb14512aa586d96259430c6b8db0fe359e607d2aa414598a12da12c0dcbb24e658b514e17635822d5f30c2ec6f0d52bc5c8659ae196648b29d21fc67c588c33cce7)
(k 9 32 0x14a2d4548b68a12dcb1aca54c594b90488a912622c4b8cb594b312a1a62ca6baaa2ca5b5030b539c32d0503aaaa2dcc90e71ae3445b9b652caf89f0fe284de8750d11762e5030bb3cc738c38b334c36c738ad2e6588564cb3a435d6316a1731963445b8de9ae40c469b652c3a47f13e68549594594d5035cdf8a1336a38d516550473b5e64cd09972e6675810ad1722ed050a095243c5a96333a27c6a9a16d435e658d5166154379052463a415e68868a06414db16e0d15b4819812a6a48c08db2c61c479b421fc32ce70acac21aa4d9aeaa843c23443ccb36c3f8e71ae604b189f1620d732c738d30d136d591593cc5257f0c21a25c97b10f1a227d4b2beb28829aa54d770568498bb0ea284db1a219635cb31032c43f8c796e0ea798b90b7355651d24145dcb6a922ca738da2c25b415eac9a21ae5494935a414950b583f96e6b81aa5789f1ce3c94b16e658549e6292564799a6324295990f309729269973166688bb029caf32c5997f12a26cb18b916e8282345ccac99634c648b50773444a8b30775bc1b4d72bc2ec234cb1922dc5ad5543c5bca58c209743d7f15528eaf9b6be86b8ad0d715a2445dca099215e5d8b31591ae378b096e6d82a4af1362dc388c917252c790a92ca2dc2a4b93cc2a4b10db0db1762c45c8b713e56a0a1967381ecdb162354950aaab25fcc189b1725245b94b65c1ac4a9a60579963d8bb2fe3246a88d1725bcaf8711262c42f87f07b34c4f8659e668a8a9b935)))))
(br 88
(k 9 28 0x959d643c348838ee4ec798599ce40c0ea688cb16a3347583445713e2dc798879b61a22484d99658c759a6196828954dc17e838eb22c26a43c41ceb2e43689112a4ec818e716a32c549d21d21a61b634c5f8a92344a8b5103414b18564db13e2a44a8d1514751762444b8b51a22fc2e9a7142264aa83d9b61fcb586716e3b8e74dcc682ea6a28a2fd070658d320e3ac739d716a9bada49caf0e70bb15e2dc4da6e27c4187396629c24ccb11628a555531450954dd0f057996818ab98615e1dc688ad12e2d4919631450ee61a0e0d14dc668671452bc458971867981ce95ac64dc6106718632c668af11640d4315531e9389784ba6e26e819d20e71865d97213e4dc5d8c31d21fcb792f172758e60a51726988b1864ecc792f19640c5a8db0d31525f83b8db1965ba260fe55cb99032aa2bcb68958b32065c8a99e650c97895a1e0d308b2f2658b32c62dc6893e898658c20eb4ac6896349c44c7997e2c261d3b0af1272c22c2a98b94ac4b93539cd5)
(br 93
(k 8 28 0xcd05d2fc0af04a0e4e75146a8b9594116b28933066b8670e70b717e354d752c284b19d611a24c5082536c166344a58671b6398ea0a64689312e3443b90f14a5f87b16e32c8182584a2b4c19530ad345652822e4ac9a116635cd32963ac1940ae4695e2dc529b60fe0a92bcdb2fe3385f8cd1b65a80a115c4d196122328a92bc73a0a0db1ae2ce0ca3d97e334aa8a52bc5a8f30b29e636cd3142b1817e5ca8a604d696314a1942850515417e7390f2964140ee1ecaf36c154f31d632c7304f97e30ea58d135415e468bb8af0842b4b0ab20a6528b5159554564689d615eb684dafe0423456302991a3783b8db12e1d85a9031541b62b94b0fe338688f31b6398d51d53702b868a6e0b9154e720a5f8b70e752c414671451a66d8338338b713632c458d74ac69839a8625c6f0e726e878459aa3092f0a12760c393b5fcc9aca6b83f0961a6658c90d11ec618b725e0ee4f822d9940c50cdb0673ad13)
(br 137
(k 4 7 0x9f1922dc658cd1373acc78bf)
(br 73
(k 8 22 0x1ce40c2d4eb19658c25620e5f9a639c4acd113e25c9d8c924640c598a5895916758959522bc4ac8783b8c31666b9031072562bceb0378a5594a93a409a83ab25c8c586d8af0b92fc32d054ac34c3994210532c67d4b5e42843299a17d1055ecbc99f2fe585652bea182e48295f2a461035c16505594cfa5648cafb6a0af41d5551452cd71d25c89119225c5f82fcd134c35cdb14b3ac2e45512a1d42ca5c95e1a21d9050db6d458ccd19616f514b096d2a656419a6d8669e62a435cb30af41c73868a061361cccb07399a32ceb594514950a98f62923a87707539c3787d11a2e42c94a1a636c828951632a4610524d31a23cc75aca6842cce724616650d7d0af40c4a96a3285dc5045dd5d514c096d0d3185792b22d41e65f843c1b9a61cc549b635c59903065b0e2e4671ce13636c7392b2a657869a0e0d12bceb0d11d2414ae86f1ce1b4598d715230aca28a5dcb09812b22d45515d37)
(k 9 25 0x1ae296959071ce414979bd1860d1594c59772b22fc6b90f25e31e2fc97a0e1169d9a6324584284a48ca1a682854b3a5843c8a514230ccc8bf4ac4145f972296bcaca55418f4ac87acaa18548c2325450bf06db42a29232be1523ace92c24bd630b30e91922645f8f32e46687316a57834c5286996e2a469caf2b2b287592b58c6b832a4e184684b31921c8750bf0950de7585b16a2da878e71ae1a6a596335415e668be8cd0af505450b3a8a43c3f8972fc4a85054534269808d1a6325775f54524657d5d0be99a5285f9aa072748b92960b315ebb88d13e152a08d51d62e473a0a2922febbb5a1962cc6890320e3cc759995b415e2dcb18e920a548194d72cc15e549b61725a85c94a1b64889706f3ac1dccd0af0ae2e48789f12c094798bf29604a6d89f34c094798469d234c14c329b619a828220961525b8b302536c2fcb916a40cd10bf0a128a15e2590a2cc214d30770d443c7d16a07736c6987d17e41c798b521e4b83b92210a25c690e71e63f86da0635c3905f9b635c658a90e640c344eb5fc414d559419a1b66882b99212a6a95e0ae5f87f21e27c32d071ce3ccbf84d8cd1962d45b8b312a21e6a82bcd51fc194d134c2b2468f22c6398ea0d336c7494b12a32c8290318537))))))
(br 150
(k 6 15 0xac86d9525296936a35679a9659cdb2965cc2bcd740c58cb69a62ce52d531c92da758a5ab20a72a4e959436cd08ba0a7206b28ea2d26a8d28a752537)
(br 93
(k 9 26 0xc397f24e27ccf9570832864b87f2de1614d4db2962deb39af0d72fc58c6da9e30e2fcf30bf20a91863ada29e75825c9f2ae2dc419af08236ca784297e5b4d308f13e2dc6d823c4997e31c4d88614c5b96f11335d6504329ea486a8ea142c983aa461fc6743395f2b2758415491545e50314f27d630db1d65884f9961431a26d9450208652b235c82aca53c41579165169135450db1742341748f2c5030a99626a8cd1452fc2b40b140d67136244c58d50d26596b1420d66d8933ac2846b972578b58cb2f654c3789f15e524639230c28b1159414549962faa48a4ada2b42c54f10558c11e368a935c59cd10873cd0305b9e658d4b08528a69cb797f08f5245b96b2ca3ccc594b08f2c666c588d750c3cd4f18343cdb1630d75bc63d0306527c354818b95f4a78f31a28993a0a9ace60cb696314a50d8b2962ca898b294336c27d030d12caaf8b18ac9631368194f3061a213ac2ada2b22b26589b17e334c58b72d6a295e0ea2e450c8197b2d658cafaca33459d455740b9164690db40c4e96a31260c2a98152427ca99832963cca4889a066a8d734d37)
(br 88
(k 9 34 0x8396111e2fc6d8a713b354a190321e3ac15e5a54511a5941387496729415c6f30e312508359aa0ae12a3794f2963a44e8ea819961a62d96f0fe0d33065cc3594b18c2d95343cb59630a90cb34ccf89b0be1bcc39632d61fd1312e1671d2578d32c67588388990f354b70698ae1ac3b90715223cb502793a2863122b86b2bc2d96f2d631ea596304a95e2b4bf87548c898eb10f34c29cb510f2dcdb11321e50cb18b728a48c7599a21e1b66997e15d34cb19131d62dc478d10db1d65a8898eb17423d0324c574c294f2ca16cc398b2d624ca194b2262a4b78cd1d682a6e2ce53c69840c4d8931b64e8b50d3106344d501d4d30de26c4793a25cb5823152574c19631aa344a78933565ba262c2a18838c2196578a7107334354bf0cb3ac74a6a0b793f44c4d84f15e50c759a623c50ca70da16e9b844cd33441168397e27c4dd0f2e444c55c6594b4d42c95d14e2fcb78af1612ce8194311a3ac40ca19723a4a990f30c1a628434ccb043a1e1fd030bf1a6a5881ac60be75a6e55c579e61352ba2845a8cd316898d51b62dc7593b15e29c5f9451132e527)
(k 9 35 0x81a86b19811d62c23ad072da56411aa5a8a354594b6979141143594c48c91262d46688198e2e4af17b5ac5b8bf20e5bc15e81ac6196172cd96b2de7585fa961b640c611aa28a4144a8a516a5b41c8d50c2565230d120a8195e5fcb785b1365cc3387f12e254748c92d620a638cd0751a22a44b8cd1d65ac5a8818cb594db0c22dc5f8668bf41c32cd70819b632d431053544f865a1eda843c3f9031e42a9bf282354f30d116d2863cc43d731995256511a1a2a08b692a0eaae8b384f90352d451856840ee799aa29648ceb07f2d652ca290313e2ca5fac61af594ae94b1ae2c6c281e5852ba1c9451d25845c8d1564d34dc4dc20ebc9590bfaf22d4d59b6818bcad63540febc9e650c50c8b276a78a085a811a228c92f21dc5c86593e818228cb3cc508a59aa2fa91b0a14252c479a21651653cccd8d513ec29411ac24632cdb19226c5b9522ce5f5490a4a066148389513e324b58d516e2e5054dc53d350b28ac98e43d371652d44a89f0873544dd0526aa185c9062be48cc311613536d3b05b8d35944189b20e4eca79853a49d0eb15d50c91875081a865045c93b1d6bea4e16116130d0729231d8d)))))))))),
(br 128
(br 84
(br 99
(k 9 31 0x12a050936ba99340c27ccd10a2dc24c7b1763a49f8bf2261248f1a41a85f1ae8197327a554ae95b01a95ea193f1425fc2bc8d8972ba4fc399732ca1ec9316544c0de5090a2b65b8b18b1aea2c6a78b727ea48819430a72bc4284291e2fc5ba2a6d88d88d8adac65bc5d93d28a8196607d2ca8d88527a1cc9f8e92b644ca98b333c7244dd5d12a2fc4388322a52cb79490f655ca28af2c629e5dcbe861126142ca83094f50c19d7f14a17c28449a266d86d99e2cc5ec11e1bc57b2a224db19510e2644f94f3a45cd4b16344c30e6d99e2929ea0626e514a5820d0367cae97614936c36ccb0af58cb74d453c40d5b26e2baa19ce27a224285133dc2748d93f42c2c632a8d9b62cc574498b714a5a4af2f63127389f0f75bc46cb2ada2ca58d4b16f2baa485f99553c274a4a0e32c858658f71662745fa2633632c73a8a9582aa5f8b35cc49833cf750c56ce72964fc5dd370934ac50cab9772ec24c578b732c16f36d572966244a94727a33ca98b517624d4f17b2b62ecb189f94f2845994b12633d1304289355c9e8bf06732c57a0e0352e6184508bb2a624d771ce2dc598cf4542ea284c692a1b62bc66aaa2141b6b9a6a1968a8a7a960ce46c579931664388d8b32c22bd3d08507b5cca39870de46c499d281a46058caf1245b8b2a560e6a495519a296a18419426d84ac852865d89ab0641c21ca2a162ca4d51308a94259810c3f0b99072dab194b2aa2148a89235255c9e96d28a524a794b0de5549d0a29350ccaa8523264b86494222a555890b2a6e8d8d488522a2d4a29352aa2cc4a89a90e44c53c5094321637b1e0de14e2ec9eb262e84f86512a5146899a16652a0626a3246795b28a2944b8c497673a5e2561ec4f9472460d72cca786b1a92ed0310344c6684e84d49d106574b295522a5144293e63c5097d1d23349185d17e39c2151b32c44c15cd74fc2a6b999e2dd27)
(br 141
(br 138
(k 8 32 0x35c5dc6b2fa51caf9652c62cc4f44a82d4f444aba126cf93f1436544dd650f6176b087f28e57c33c459571434ed631372dc1bc83097196839b62c650c8389b16658815e5da6e4f4a9947196325030cf1aea78b08cf2ae23ca19530cf53c418b71262844da4613d35c8714f2ba21c3f88f2be58cce9752ca5e4a196127ea58af89da8654c3b89b2e653ccd0af1ae5f8359331262cc669072a64ec5095732252c6594f51457ca595710626c6b86ba9e9782e8bb16e29e65a4e18f4bc9e92356c31e939770cf4ec5b92f14324ea79ee2ae35c2ccaf2ba17eb09ab33a514b28a7a4e4ccf3)
(br 162
(k 6 18 0x4dc850aea6e579532c256c49867a0626e40cf36ecae8b72c256c678c91a25b4508d61e640cad95d29e644a996d4fc63d2712f55c35ccb0cb1ae99832cbf41c26e5a499965372254a5ac29d8428a134e41d2b)
(br 186
(k 8 21 0xdb33c6735cbb12e0db35cb708f3dc294979361b65686796207d33c458b72cc0ca6786a26e14a4f4db3342bc4d8933462ec4599234451c5b85794a0d4bf1426241328197d1d21747b8cd0d719e5f8b70d72844996a16e2d45d85a97e344649e60a540c578b71ae8389b96116e0af1cc2bcb31e6344508a799a16e919335f417d2bccf24e42c294cd1e62d46506248f5f4bf17d27440c508931662925f8ba4a833c5798327e18c2ec4b1261bc6d96d0bf48cd190705d2c45b94a1a4cb)
(k 9 32 0x1892d23dc5f8e9039aee2926b9612f655c6693f0b31066d8b76f4429630cd42cbf8f74eca78398b7ada53d2b0731ae1acdc8851bd2dd27033c3b8f72f63e94a63c128ad09a0d45086d0d251c3a49590a2dd690a50429b69d9910a51aed48f31ee2768589d8850d428652a7a16a214368d6478674678bf2da4297d3521b67989d9273dc8189210a40cc88cd29e50c335375e41342499117932242baa04293b5a45b8b12e2ce8ce94a53c9e9613a26e4d496d322334ea8d72f2228659a91621dc7b8bf24e0d418445372334568910398cb294e909a4ac509610d21b5b109d89d9b6169713225e4668528de14ac78a10db214214b73aa3cd2f05d95e1ae27a678de0fa26c2d8b511e5285da9625c33cf712651c1ac9d99626e748f306b1d25e44586f1ae63c4dd472fc2f23a4ad8f723c958cb1e62fc3e99a25e2ec35cbf27a1b6b98a799a106658931ee5b8cab2826e7986b9792ae574b099336c2c65daee22c4d9431262cc2cd0b27e21693897a0616e588798329b6668978bb9ae5a8669961b61b65f8cb4ac2cc9589397e7baca48c99b3217e4a89d0930952c6134af163574228b707321455cb515753c2bc8f0f349c2bd6d0cd2da3a50315d1249785b8d70a52565b46794329e584db28e1b619e2f8ae0852fc8b0cf1ad36c36ce93223dcd48b312466aca1b948c9f8d7216214d68b11d24cc3356532c114818cb1d2124b28659a917633ca797b15e2dce494a3253d0c91963445787d09a1a41148527595))))
(br 71
(k 9 33 0x206658bb2ba206b78579a221c4a96716a2dc648a79434bc40ddb16f7044d4b30cf69c40d071352fc738578a293534e2846589f16224c6494916e624bb2ba798b794f3b6704d396d166274f7036ccb19e2d4c78e911640ca789797e3dc6696d56c839494fc50c81a7a16f4d4a2a962063cd8d2a605da9e16662ccf40c4986b2ba5fc4d95b2862fc50858c56d4f26a294a396710362cdb2bc14a9f9152ae574cb18f27e5f4d386f2961b63f873126bb86da0e0c6ac25bd570de7b8578aea9640ce714b2ae5dc5b95d27e2ec7baa60bf11450ca78931423cc3cccb1ce14c81a2a1036e4a515a35241c689551262dca78a5206275350cb3a48948c27e5946489516a634498855848393d2c652cb48f714217e2c27baae8989f8a395e40c44cbb27a54cc49ae11548c6a55d0b0b6a31aab8af17d274c588a9125a4a595d62419691a7e2b44b8a528a594a98d74ec4d451c918659452c5030bb57432ccd09525c35c8305d8cd0ee8196a1965b8871661665694b15d15a2bc6b9ce1ce6485d9a22fc2869d9ee28e226284b71a22069a85b9ae1bc918378d73243dce73cd271452060f32ec2fce706b33c59cb309d32c5d51349cae8c594929e55c9d9072b63cd3f0baa4e5949d95516a9e89342c40c26a2c65851527a2dc509b62ba8994f0db5144d4ad1a23ccbb27e27e6482066d94322653ca296513e48c36c899454ec688ad1625d8f315d2dc6493f1bc0ce5d96a2065982c4930ee69c3f86d8e61bc5985b8d61ec4d84322627ccd1491494fcbf0bb20685851d0325c8389f99e39d37)
(br 57
(k 9 30 0x1b632c5b8a59928a96d2260942ec599072961ae799030b744c26660ca195b12655d612ee0d49e94b32d350c90b8a7e6587f2942953b25e08d32c4c9271620d6b389f1661ec858229763440e86494a17c58cb706525eb689ea76b78aa8db0b7584569271d26b4528652142e632d352969589515b1b640d792be9995d19e6e45d96315b52cb28adaae4ec4496924e1b6858429ce0c939cb28cb4ac22a6594215b36c438771122fcd70d717e5fcb19672b639c9daaa16e2566da5e1632b6bc94b25e42cab93b2568382741bcdb15d3ccb085fb3a2cc6b89b4cc32db90db2ecb18cf0b09b6284ce9a72c617483a0659443881aae2ce93883a164bc668998ae9ce95b32a289f96f1ce5cc4a9032fa918b50818b336c524bb2762067387397e39e67856ca2a5e35c818cd0cd27a5b9430ee34435ccf13364c8395e44c3cc338af13336c2bc3393d1ae42c509492ea2ea6d833a261b69d97615e3f8998cd19e36c3512eae85b8af20633c58d5b34e16e8399314542c2fce74fd370599163cc5d8872c616e28a528f32fc9d873a6e1964e84fade16635c5b8bb1fc4ec6b93720639d3f1370bf1169991319a2267b93d1274ec6552b324192938bf1364f44993f2266789f9432ae44c358ad16e20eb990348d53)
(k 9 28 0x4fc4bc324234bb19a2eeb995e3ccbf88729e4fcdb22613f325070ee1fc4f8e70af0fe10e234529764fc1a89516a224a99ae2665fcb287f21653c838f32a644c6b97e2863269f99e35c5d9ae17d032fe41c648bf16e2062dd3b17d25452867a6a53c9f88192e6d85d9ce4ac8583350314e2dc4b9e612e8985f4db226192b0a662064cd3d13705ba6e3592f2fe4cc9d94b0bcac2b48bcada15e838cf13710315e4dc6b2ae4ed5b13b4ac2b653c958de7044bda71a72fc61c99a6e2668389da1606b2bc9d95758c24e8199eb381765f8b232c569ce26e40c9994b24e25473853d9f4bc9d9aea284d85f94b19a4acaba8a206b198d0bf4543e8b52864f55313b206748ca3dc06b4bc438a12ae5d91306b5cc4a8e928e0a72763589308e2cc524cf96e44c4d9730fe07e2dc5789b1265cc3f856cb70fe999ae16e2853f07f51c29e5d9166d89f20e0db1ac1f4b314244cb99473dc206214a493b1263a45097d27a6d89f20e0d4ba86512a5684692e26a738d692f0d70452ce6d94b2fa3389f0533dc4d4990932265b98d2da10b104104d75142c29aa7a11a3cc0487d1425e4a49455540ca4d4959130da5ccf32762844c84a16e206309492ae0ce238a11321b4168cc8fa22aca9555d436c818872b42b46b85d90e7383383386135c5d8f7062234a50a51ee5b42355515a429921661b62bcbb2c43245b84990316e588a58c95dc184a51455b440c6510312c4d82c5334ec27d4f14f48c2c4328a52465141a8a711a50c7997d1422ccaf1452141b41ec8910a26c5093506553ca58930fa0f629c4f052ade2c44988d57c1ec44a8a41c14a4b96e20c4d4a79161166b9b62ea25c348b1081aee9a8db20e2c25b88d135555131351b69582c5750ca554e932c9d)))))
(br 48
(br 116
(k 9 26 0x1320c41dd6519621c3e8991d4ab8ee3dc4ecd709e23634d0310331cb512b2665ba9215a6685b8aa1744488d0ba95d3a2a48baaf2644d887111a2255524636c0ca335652141f5b509b10aca82d55d15a2dc4488b3a21944e88a16f2dc2293a6991b2962149390327639c468cf18611e598618cf17d24c428b73341cc9914913a09d1a68193b12624ea7afa2145f4619ce114b50a496a1265b8818ea32853d7d0b3274524b71436d431d1310a4edad0669660d31cebe93b01524c3f93f2d4d688d10b29c5b8db08aae92a0568991d44688508aa49920e70d313653c52c5525619c50c5992b39c5bcf724e4fcc70772fc31c730d72dcb509936c4484b86518623c3b8db32445a6a18e1b525441c971ae18e5b84a8d32764fc3287544c35dad0d33dc25d0b0c339c574bf1374d448c4985f8ea5996a0d32d4a713522c4488d1645d4568db0fa2244d8524668ee12e4990310e1f44484518e698650ad2749d8cb11a2146d)
(br 100
(k 8 21 0x2ea4d4ab93a1166596e42c8381884536c3f8cd1b6625752d2634428f552422cd711a57429ccf0cf29425cf70b21b43dcbf08d91a39c3b92b136116568350ad1ce3987d13b294268f526a5984e8db15a2cc3f84e9166181148d0fa5d44987708d08923d490478328ee22c672a632c53d452748d8458a71261dd5d07713a4285907f19e36c0c53b29425c3dca493a1f4b711b14a5247a9350cb1cc4188f14e5b4b309d1b4bb11b0f552429c150b30fa14e4183a9ea39c459550a722430c9d0529165da6a16644cb705508a20c3a8d20694d44d4890741d41eaa494a2c81363f94a1664783192620c3109d0bf2948508196630c3e84d9760ea53aba2ea2fc8a8891b4c7)
(br 106
(k 6 24 0x27aae8f71ce5a92b2e65b429d3b15d1b4990fa23430c912fa274bc8818c72542e83ba6a29429d6915d2dc5d8cb)
(k 9 31 0x31c9d04e8c71a42287ab5a5c47b8d31264e89791b55cb706933cae9655a44accb1761ea368bf09213a2248d0bb2442ceba846d5d2ea112d68771a61d42fc9511b22c3282ec6919534c9388b0921b49d14512a206be83489249c3299ab495a0698c70c640c618e72aa24c9d1ad19a428830fe1cc951962ec368bf0922441914515a24e5b8cb17e2ec2752f5e431ca51662d49a8114698898ea4ec21d151792dcd48f510a1049d19e13531ca50a52fc6244592a2ea5f42689729656c9399d22a4ac9b88513a17d2549baaa0b43a8bab5a5b4b515518e21c618bf02a29c5b86f1b624c7388d0da254ba97d5749900c43a8c326e49c4b88711a2ec9d06d2242b4cd5a4598a51224d42911b11e1945993514a254488f71452e2668b50e42aa0e631c750ca5d4d6895b6a5e45393236c4587d1222549a8cb11a1b45d8b20b22669b93f0ea20c4683392a2643688b14f0e657c6794712aa982e8991fc2ec9f8ae24e4786390a24e2ec9d93326e2545988925c19c4904ec3b8b25289b1862cc168491322144a96946c2945951b2443d55d04aa366982dcc71164cc618911a623d351ee5543dc5291b26e18e5f86393714a599030b318e1946b1752364a8be8b76344dc6192b26620633d1b0baa362cc7397e2063185f9ee0ae2768d9a610a10c498e70be2dcc717d14f27621c9e92f46c4ec8f634992d226e31c4d5630e65f4698639ee2dc174d485fafa40c9da362484dc33d271ee4f5751ad3d5532d42344dca70678b72b423cf3124594bf2a6154206be92a3dc2dd5509b2065a8229660d2638a53345a449c7b8db2365c48f27e6e4978b4a7a256b686d966214725791bd2d43d49914a2ce5c53533a6244d4a78b70f746c7053d1271bc36c8d97d27a9b97f0c74fc4fd330c30ea4d52f0db26e4d49391b312dc8cb92f26649c6989937632d9d05998e52aea0a55d58d27549))))
(br 72
(br 76
(k 8 28 0xb309da362ca1258d3924d49b9b51aa6443558922ca193710e3dc7989b26a1ceac94b0ba30e498711373d44faea6c48a86a9531364ac354a99472265f44992b246619330591ee8d83b97e19e9bb322a646c9b8d510a24c4b8e716221c7989b06ba363544289f2fc1344782d0ea4d46a986ae96a29c6d86d07334456d4505146b28626c599b64ac4287514a23425cad11649c2fc8f2ba2c436cd72061a2838939032d419e4d88f35426ce706a97e36cf30958ca41c24d1b11a50c6a8a299e19e598e730caf01943887d2928191b2561b423caf10622c5991313e2d4798a49ae24cc31153dc524e71ea26a554c68f51346a8619622949d05d0819664ec3e8b216aa489314e1a43dc1dd351d40de588da09a2d4af0d525c2c5450972fc2d42c8bf2145681cd7526a63456945344d3)
(br 68
(k 8 25 0x20eb394a58c7b9aa5543e867c650ce9b86a89226c2fc4589f0de4789b88f51cda9730cf15cae89b88f3340ba5d8930cd4dc9702946b2ecae89714e3986b8af1aa6986a8a525423ca113717e2ec659152a6176478952c42ec214d719640c838f71a625c3a8498bf0ea578950d53451b08515e1b4aa8578ea5747a8b10539a2574699aa01d2fc9502ed552ba2144f9aa344be9490f532c578b21aa3e8d70f5285890730aa2ec1162fc5523c2951b0a52147a9892b44d42685289a82a83a46c6581901a1944f8289aa1f44d44d5241542d2ec0b46d1a22549d)
(br 20
(k 7 27 0x6b44dc68a6a634aa9152ba056b5a6a51b0db2fa9b87d0d6aea7044e8c31662eaac93d1420e4bc9a91d42a806a1d48193a2fdad35233cbc9374d436c23d352da1343693d2a6284d488d13adc81ee5d8b68924e9533d42c8baaaa11e15e6594a2aaae84785d8b25558d052aea56c818092ba6aa92164689ad19a2b4dc8939ea1a5753926f49d8b31b66c4c696d25e6d45d4acaaa0eabc92b0da65491915624294b1)
(k 9 31 0x1765742a82b9a6344328b295d58c36d3f02e96a234528951155f5530739032d4688cb05f2bc5291e2fa554b2a76033c8f1dc0e89197e5a8871b62143288d12411e5a9070da254699160ae92a21c9595e214ac92f2961746d9ad37a25cc685297e26e5f49e9552da1cec695b37a624618d32ba5d8b30a50a50be9426d97641c818f31032cc4a8d30fa30d1b04f1aa3981aa194bb5d47a95928ea984a8d51962fca98cf166478509ee17d08b1ac8f0cf4dccc92b0af1ae3cc9f97e11e30d2f07334c7b85f8a51ee2544285d2768d83b8d318627c81937354b507513f4dc269a927a624b68352c2724c68592ba1b44585d8c315e634569a226e428358bb0cf3347b8ca0442683503a25c3689b2ba1d5650b222c6ba361545089392a54c2e8be9892ba28ea998d55412aaa8ad2744ccbb94b2fa08f5f45fb7a4dd350f71b62742eccb1ce35c678952ba7a8d22c61332fc6993f13633c40ccd4dc52c9d27a4ec13a378b30a996a29c4685a93e2a65689d5652709f957266ac8bf4bc9583b89d3d45d51b17d17e4f4d50f717d1741755909f2fc30cad06f4ac8b0cf08709b30c67afa41c6989f3443549b87b8cd09b4dc95b325b49e826e7989ba16ba9556254709b89d1a4194aa91a34c1c82d0ba166688bf10a1965082346533446ccf06525e619b635a31658cb093a33ce68731426f42e9c52ce4bc5bd332aa24eb293d13d1b633c438970e63cd7509d52c21cd526e9a892a48838214bf4dc1945d99510a688491a62ba3984aaaa3dd45))))
(br 180
(br 147
(k 9 27 0xf3066996578799762fc7391230c598b5044a922e851c6d1c4574ba94556462c950819123ccd105f95e0de5d9621e611b3cc508d518e448b312a1c846c798c79a2448cf28e2d45f91312a2ccf70578b132c5694b27646c378be9764ac3ccf717e44c858730c327442c958bf31c31ce71a45147b8cf92a2145089d16a1f4598d519e2fc6396e20642cb292b36a6547a8a7199284428b715e23c17ea488a5143e8f72265281e63448d5145b9c118e50cba97d2920a99ea3448d97611e578b722440cad0fa28a508cd6241b92b21633c5b8a71a222c5f9131ee15a274a18a14f46696f276074228ea2260924eb2a6345ccc795713e2dc638a717e33c7393b45440c7990a0f72345088a90e214638f50fa2b48590319aae8a53241a44288d2ce4bc7986196e32c898cf17e1126a8529765645982fc42a926487116a6b8ae8710a792a65466afa1042486d192114284a5a9232c4283894a0c32545f8cb0da588819124f4e9)
(br 151
(k 8 28 0x6b45248f36c738cf16519e214ba9a235c2ea5792a2367b8214a531c2c56d08d14a4e84284ea2aca85b90309d294d52242ca528d516e44c798b31860243543119936c8a9b532a254a1042a3613e23650cd14542dcc70952745942bd156544eda7035d8f5dc4e9ad5bcb68d235a0ee0750dc9e9132922cc5f8ad37a3689fa0e6245b89f3821f41d43e89d344454655d4468a531a214c90bc91e6744dd8f08f7046190718b3065ed670d12cc8597f2962ca9584a94235c3453b2da39d450a10ad8c94f4648b34f4838da58cb399d4541c84531a2fc569650b28d2428469a21b64a86db2a31e58862d032762ccb2a8a018aea5093b31a134328d10822b453d450fa675c5058d8b1a46184e9ae284898b320e5b8b795716546d4914531a4f4a51aab885b89f2d40deb28b72de0e29e8492b23244489d26e1b4e9)
(br 149
(k 8 20 0x8d8448d665ace39c1a6b3a6eae8b6942a283eb5a06d46c750e7075594c71b508b0a10891b4c71655155d11a58c53cafa962c4f50bb1ad3d49d0579123285f8c906931c698cd17f3062cc7b94b51427a2b46d8d28dae206918eae93d19a2fc5992aa99452c262c568a29a62fc2dea28d64dc50cc715e6548d87d1666881894529433a52c7b98335e345652862fc598c927a5b46687aabaa48a585b89f0de0de7b8a2a9e39c798bf224528af354334a596a16532a5a8cb0ea3345757d0ca2749e9630b32baa588914a324e9)
(k 9 28 0x2753d17d2965249510a36c6d56315a294b290b1662d4574e928a11a1265787336c3187f22641c798d51ce42c11446c95113214d684917e3346b9a62ba4fd5320622623c8d9492ea1946a88d94a2baa98a499a27cbb03194a5745b8af0af2544787d08a63822949274890620a195e176818c39a646ca989f0b142c5f51320e15aa48c588f2fc738514cd3cc284c71aa1b63549d2246d07988199a34c3e88521644c4f8b720e11e5782392a1766786798e2fc892f22ccd10db0db11e1dc5f89f2a61a68990b0db40c0ad61c328a728a1ccdb2fa2dc85976176738d70d731c5f4f307509221457942448b30e415e1428d9131932fc678b75d49d844d03594b783a99a1362bcb38db17d154ad93b236ae8398c71b62748188a18e574f508d15d2846897611a31c40ccd0fa2747a8ca0bb9135744a8cd292568653826246389d2f22f26890a29e1aeb28f54f41b415e6892a1fc3e91b20e27c2bccf1422144e8d698e1b6ae86d96e39c274d745436cbf881b822ea688689e615d23cbf13a1632ea5d8239a63344e8a159d451a442c5bd1b2b64ec6d84a94a4f4588b72ca21435c2dca119e31c6693f16256c8daba74a6e16e1a615e126286578da6d90b0fa19a4d87a9e629c44cad96e54c3347a90b524334a11ce0746b88586527c08f5744540c372ba858aca514be87d344528a28798da4e8ae85f94a36c6798e4486696acc85753d1d22dca785d15a5ccb094910a1730af3d49d90336c738d716e23642c5b9072a63cc6b93f2fc2fcc70a39eae089fa922fa5155910344c7488a99a1a29e850ca396f2c2624bb9a73265ed03166514ad93b1d22fc6688f0b342c798b711546ca9aba9b8a53241929e8b31a6344838391ee214a18b11d2674be94915a254528b51aa51571))))
(br 188
(k 8 33 0x638f715e0da4c8d313a06f2ec3a8af33a594ca90a5080117e2b646c428a73541ae5b8cf14e2fc638ca0b31b44506508a5287d06d25e5148d0db2065685d86d33415e284aa9453241b4552ea2b4b282ec6d1661f5351130f4094d5135294454d312e2e2554cd13a3882e8450b30f4b11552a61149180935a074b091b33a634be96505d9429a84c8da1c836d6329e4d458d33176392bb83697e3354908d93226a3dc8d92f15521622c65a921ac66942236438bf15a0045896149c3596e40c498af19630c5f8f5176634aa9491660d41684c8da35abe8390b35d4ca8919aa1aa1e8b11151742a8750fa334468ad3442886b8db12632c5d84d4194db14e14a9788d05f2fc2e8b732427c528ea0c92ec498d695e674b2871214310c721c1921cc324c71e61891326a4cca29ee0ea4b8d31533546887d16226459)
(br 74
(k 6 15 0x24e46c6794b2ce4ccae8b10b32166683291b19e574d719530c5741c51b34c2c4a508dafa1c4b512716331c679611629a82993502e96abe88529e19459)
(br 36
(br 204
(br 100
(k 9 30 0x8f14e2dc598752bc8a95303a28425cbf0f5114898550ba16646c958af0973cc3289f3dc388284c71f41f5951370f31cc50c8f14546cad0264af3d456b126341b41746f16e1f4bb07a98e5f4ca8772a623c8a85d0621342a9450e22fc40caf5541145b8ad2141b636ac20af3d48d84d04a5142286515a27cc69152aa584428bb3440a71d4c309a36c6b8c713e28440c3295e2dc5d84528a266356819452ae2feb083eb2a10e9386bafa1966751306daea5f4a1045ab2194e70af3dd3506d9862ec368b7454584852742162aab791e40c5f46522a1767b98d09746c40d5315922c2846d09f5844e8ad234256a299a16f2bc15e9b9231964ad9d0fa1341326da6a056a8a5791611a8d8a294245415450881a2a1f4958e72ec284939032b21c42a9952c2334c70bf12e35c8392b1ce5cc9f86b1ee2641769b91b2b213c358cf2bc114b70af2b463846b5a2aa3a90a26e31cb0847a8a1f4214f72a606f1b4bb3d55d)
(br 44
(k 8 23 0x2a648c51436caf2ba2cc738f322a40c6ba6e3dc0b55656f24e42c5f8cb15b5144593723c4551b05d1126a83a8d5112638650fa1a6688678428a710e4bc2bcbf12354c419aa186478970cf17e8d89a8f35142d4b70b53dc186579b61032bc6a91b2a63ccd110309664cae9350ea234838e71ae2842ccb54dc30c30ce720644c428db31c31c214bf0fe33c438b114e344379451b68588d92314522c25d332de137214db133236858a2a56699320579451bc2e92329eb38832a658ab21b44592b2fa2dc638850b791e4cc2b92b18e5949a91516a514a114e46c6a8650fa344bb)
(br 34
(k 8 32 0x1a62c47b9450ca19eb29452ba5543a85d22642ca98831e640c7b8d612e478e706b214554a29164c82bd4932c44c7d16531c34c638af35426aa493a0cb4d4d7067c2bd030b619c378a732c9b83697e358979ae0d74d49904b912478568ca0b63e879aba1a67b84498eac85bc819a649c6b86999e54cc48f5086634ca9611965548a84c86d3446a8c703a1a22e85511a5985642b43987b14e6d86318e4489f1ae0d7674b39121274d48f24605418ab254c4699531a4e836b12292575552363126a8b31551f4565150b7214088a483a174064650b1344bb1472b24dc588cf25e2ba3a86f2464d42645d0d731c5989d1764542a8d12d43dcc4835a92112688d319e2fc4d4d710a04451465858a6a34c4d89d32a1946895a1b66386796a2cc3e86d1441a85693711e388cd)
(k 9 29 0xcd053a6a2dc49d47334e297529e62c49d672660b753d2f2ee2aa6d855c6a8fa9a87bafa26a36cde9ad2aa4ac3b83785a25c5d97d1124e94233d491350b12246d0b1454224f505d88b2faa48ca1123a82ec2a86254cc48872842e98d2fa2cc5fa9225c4e86d1491d4329b52466547a91523423c22535236234224511622cc328b52b46544e97519a4ac4284acf717e4bc6d8f519aa49a25143882c47508928622c0da5d91e32c61a6a31c1b63d4892741d567063912aa8a483a0b11d4cd0cd4546b80962893a33c618bf14e6f40a8d731a514b28cd1942e83505ba6a3e823cad2145147a83510a22c6191a2cc0483116aac8678c314e2cc588f515a10a7b8ad8d30bf2d42b53323627426cf701d0d351ca98f54ac05d5bd591aa2b263a5ea487a8cf36c61c26a461d48a94509b09393a39cc31372fc428a10af22a214d30a117e6387b8b11b626e7a88f0fa21450aba368678194b554ca28b125e49c568b320c0ca2142e83a5b89387a99e31c6b8d30af3542d4a122a1ab56c274db1422242e8a715b2cc5889b40c1164e8ada8a35456cf72262b69b861a563b82845d2921f4368750ca0ac98635c9d19e49cf522abfa6a26e3d436c9d16e21434d1b1654ac5f52324e22a25e8198e28a67832899afa1d46a8c71ee2466794325649caf34499))))
(br 162
(k 6 18 0x256c8aba4d42e8d526e1c44e8c8ac25f45884d1121612063697d16726e56c8593b19a5f4bfab23559d12f5b452cadb8211e50869)
(k 9 38 0x31c5bc568f711a26ebe85da3611eb096d27a2fca58972164ac9d9370fa2dc898db264478b127e5842a91b0f33dc468658539aa234890c74543545b8c91ae29c5787d1423d4bb09395e5682b42b5373d46ab2ac48234a115e2c4429b532a584690649331375bc9e93b1167a8f738a49c46ab23355d1370c493a2bc2bd590e22ec5887d0b1224c88ce8aa3691b03a7545081123689d162d69ea6542e87a9aaba8354588c726e46c538a10a15d4590aa2fa3899536a644b087d3525a87a9611894f5bd026e3a933236d681d0aaba838b2a714d485d11a6f4429d22ea162ce8cb15d0ceaba9b8c31a61f463ab22ea4e858b225f40c76757536a0af8af1ae9393a53c6796f2664fd61322094228730e24dc4dd5d3245d4574ba92b2ce2d59d36a33abe8252640a70ee1ad612fa52c5693706a648b10e62ec2295d1320fa2648f1a42647b89b96f564b08693d42b24e9673225745b8b516232cb09374546aa6a13a5bc9b89e9432ce4dc274f50d2ba8ad13d2264ac5d9374d41ea4c86915a2ec2a94322aa787a99d56c3884c8fa1ea5d48919a29e4dcb110a0d556c8199528651c999675b45d446cc92ce354a198b09a2155f032c8594b2fa4dc99aea1f47a8712362fc7b8bb08a174c9162215611356a45a9a21622b24c8ad11a224574c913a1326a97563426a6b45b8bb1324dc99aea2ea7a8cd0b21142e89b96a26a26a2d46d8b76b46695b2560d49b98e33a4d46d94b27e4cc9b9a21bd5dc4d4859031e6265272764ac9b83a8f54cd7d093ac237aab96d2668d81d42caea2ec9d96d2561f48d83a94710e5a8455744284acad93246ca589d35426c8385d2165cc5695f2b64ac9d94f2963a4668db1336b4a10d50f52d43e92f1b616e508b695a2746f5610f556466b522ba4686b56d4f40ba354ae88d264228cd15a36c688b763549)))
(br 116
(k 7 27 0x16a46caf92b26e56c9e94f1d4c992715e0e612731d031969a8b899a010d035f499942ca86557d5b4c696102dc818ea35c2a93727a36d752740ba5a8b731a0f49b87324e2bc9a96216aae8b088a13e274938451b633c6596131a1b45b8af19a324568ca2142de9995d24e33449c4298eaa88d84fd032962dcb52ba36c568690db21466aca1420e2668ad08222c5885b93a214b0937294236528690da34c59)
(br 44
(k 9 33 0x1745314a2bcb895d18e2dcc906535c6882e8fe0be478972aa0c418e46ca299512e5746891221c8506445814a428b7324618d11d4598ba8e228a454b29550ba468b39aa2d43e8d30899121e63a83d12f23c4584d1ee174468570638bb594469b51ea454ca87baba5148988a8ba14a4484fb222264590a1b610627c3d85d1265989b91b11e31ca997616645864a5618e8987a92e1b66190703395e448cb1b45d4ae98b2c625e3596a0323dcd312f24e22c30c59a3632c9a9aa5081d414c6d1662ecaa88b11a648578a52143e8651aa008b103cc5f91e5a86d0ce2dc7b8c71a634425cbb1b629c6585281862cc1550b23cb519624c750a51cca48620ea29487025c3a83229cb51a221c498ba0da18e2ec698972ba32c688e6448528ca0a52243887a1860d12c49314e36c368cb0ca3e87a8a512e33a5798d0621c448cc72ba6448a9550fa6482d53f14758c3452331a4cc9395309f574126aa99216a8a90a2662b623c1886518e5fd371a22b6838adb2249c2155551431c4f8a726a49ca29161765bc5295311634c5891aac8508b113e31c858db176089454574f51aa36847aaa1743281d4554a12bc5b91b14e3542e98d21425c5887a18e46c9b96a15d3d4978db1625c4da98d4ad8966434899)
(br 100
(k 9 34 0x19a36a4dcaa95e5143683696630c7a85d057236568c713312f1d48a95324e2fa1d4ad92b09a7b88d3820aa44d5532a05d8baaa89d24e4ace69c126e46c569ad33a4289785d5145554917519d176369492aa9a85548d15a41c4189314e2a67baba14f08523c63aaa2b4a292b334a1031ca28af5c4d68db2ba5d431c712fa508cd0e41541549a8832ce1144d88d1c41e88f10a274175452944d456ab2cc8334528e25546393d14e5244e8825b432c1155fd7d33a5099517110431c5d08a2fa328369ea26eae83353725e22c5f49d2ae6748d04ea6a569490cd5649e96d31a26a564a509d9375f49598d2924f456a36d481ea514db17e54c3191b28a31c5b9122284eae2054169750454d4be8da857a92328448820d426c498f306a32c5b87a18e2e85794a05d524a70c72841b65789d292674738cf22642ca285799636844ca114e2fcc307304d1423685d06a20c3f9661754bc4295d1b6134310b70672bc31cdb14a174550449ea114438358ca1422a82294a2dc2dc5d06d13a428b32e209a189760a72248a85d0ea29422831335990642241b4f52aa654132454b89890da1942698d714d690a0322ec5d166104568710fa1d4469a213a02e8af13e4c8448ea0822249d1430ea2646d0641b4b306a019912274ae89708a0c85d10a4781b8992ba514618b714e114598110825545d83510a1c84c94a2b59909d2343e86391633401)
(k 9 29 0x2ec6b89f0ee5549d1672946a89f2ec7986d9961767ba9205ba6a5d4be8a10e24e9a62922bccf0db2c45548a88507a5946a85d12633c5b9a257436c4f86511e13e4e8850ba3546d05da920f42e87512e5743b8a119e2ba5894e14a1b4cd0b70f7294538af13533c6698e0aa57459c6d1a25f831c6d13a36c2744510a1942e8cd624d108e34cb11ac938579aa15e6183a94e06d08cc7143554478639ae1aa31c8d9270ea35c8504f16221c898f728434c639061622846888187aa986394a0ea20c31c498771a6368a52cc1a63587713e1ee638ae86559c6b8529662c44796e1860ea2586196616e698850773266b8619aa0966385b92354c64d2b0c349c9d13635c5f842a363b8c309b354a183a98e0735245b84d1ee5f48a8d31744783b9420850744793e2fa5d43b99136a23c8a8d719456ccf0570ca2745095d06523c090971c430c3dd2b0d32664d8f309b40d350958ea0ee4b8731363d4679665a9320c4190a2cc8ad11a6a414869)))))))))))
(br 130
(br 116
(k 9 28 0x27469966182758a522613a54c4999619620c25cc136c1a69992b1ce838658b327c09d2bc4287f36e58ccd93f4ccbf86592e41c4fa6e13a4dc838eb14a1fc508db099827d37286588a9a4e266958339b613a21444942658930eb34c8395e1a65684e9692a624c2589f0ea1843b0234cb10a578a50c22244c89526a1643a87f15a27c6551c25c1bccb56c08b162579031b62cd1b12e5644f9861332c24fc4ccb30cb49c32d372b64e89b03b9d656c8993b1422a4ae89b1b61cc4fa0e20c6196e0ad36c9b8b30ea27c938490ca2a4b095311b0a54cc579ce5f85b8c135c0c11a6338e71622cc5f8608ea20caea664ec4f5612962669792726a30ca7073893ac261c4d8569662748d8a516e51ca9a7a2a615ea385931a52cb896532c4bd071b609d4f4d706ba7a162aea6e2fc8991e08314b4ac978751822dc598a70994d452c932a64dc4ad1b09393a6b95d4f4b198e35c4287f2b652ca38a705995a46d3314349c4b88b1066d95711e2dc5f8578d70c21d45f86ba6e658b10cb24e5844589715e46ce711b26c46d0718613546cd30cb44c22c51d3354c4dcc733c2741bccf09d2b22942e8932cc5f8959b6196328a391e29c51d3714216617e8d85699e4bc959520d312a574a38851168d8bf35c32c27ca920636cb78a709f4dc5fcb192b39c224d70b10a24a9821a6758698db30d0b)
(br 131
(k 9 26 0x42c549652fe53c5f8cb1821d448856a1650d1b14e3ac9e844d47216ae89f17f31c54d554dc28e8d89b98e8a8b1ab215ab48b1aae52c4dc738d74fc6989e9473025d4b096726e19e59d452ba29cb994f14750cac8c727e2deaa89f22628e28eb7a960cf46ca294327e574639ae2d25e4bb95929e55ca58910c727c6186ba868aa6a10b28a4ec738af63cb985ba2a22a6194b17329434ccf26a50c42d134bc46c9e93718e634a18d73725844c98f0a9284b988515339c50d652aa27a2a55d2765142742a4b166454c8d943276a49630c70a914e6d9b331e51d0b4ac2642dc2de6195a182538a51623540b2608a12249b9d626e8589b2261794548589314e1c46646916215ec0859362184224c109322c2bd8f32c1126583595e2dc5297e16232c6199e2aa0915bc5f8a51ac2b88d8fa724db9152e252cae9430b2354d304ea922c4608d50b24a8664891a668819e568de1963d86313219e498a52c619e27cb109f2dc33cbf046ccf27658c4c89f1162fcad16e294588e6216488398ad19e2bc489ce19651426c9d0e62dc5396320c1cc6091b31a194a489d2c624d2b0cb44c27c7387f25e4fc274af0cb54c489d609d0c25b87f14229c4285d0ce2444d9530b733c739aa12633c568bf2c64fcd12a533)
(br 137
(k 8 25 0x1225d8759033044dccd2d234c294498c32b626c32cb31422dc9a98e11eb08638b32a624c5b9371614d4b893f2aa254509592664e854ceb29e4fc97933312254c78a51a21649b8b316e30c5f8d32c419a1bd271b62945b8d31264d4998c726e6783ac6790b1a252ca99962ae6d8aa90a24c2c649cbb127274a98d114a818b4ab62a6958acaca4ec9793306d89f15a2653317e2c4679891894fcb18ae93f35c4cc5b9d64ed371a64485f8589031422744893d0b733c40c951a24485d3549398e4bc3d8932964ec668b32b62c451d3321625c5692b09f19e58cbb95d4dc18e659824fc5b84b89d31623c9e89bb023046593b1064acb487f26a27e8195724e6d88b1552564dd5308599631c668b72ae5f832c59851d5731ca593a574ba9631031969987f09d24c31d3713742c2dc8b1222b49f8b1095a8ea98973aca9)
(br 149
(br 164
(k 7 26 0xeb1ee2dc2fd335bdbd25e5a43ad47594a5989165574af85fab633acf94f46c2d244ac20fa58c5998b31c2bab294e1760b74cc5389f17e39d6518e6253726a554a998103dd6d46c399530cb3acb08359aa31c738a70c726e2fc4585999634c31cf71aa14a73aba18e46d4b4f41472ba54d3d13d52c9d8c71aa5d96335c52c2dead953604bb96128e67462d6529e50c9d87b94b31230cc58d758c604a1a662ca50d991815549d07baba58d0b)
(k 9 24 0xd76053527653cca96511b28eb886d33258c3e95b15b674688b286b3dc858589430e2ae84a8ad2163346bada16d2864993b3161755328a1613825c49d32a664ce96d2ba344a9ace15e354608d119a5bc5b8b189d4ec2dc5f99936c39d4311b54c0fa8d95d5cc19a36d5d26a7584f4bb35c2749e849ad2698b9a8e2d214a739451774d42c85fab63446d99613a196a2a162bab29124cc39c6d9531b31a650ca592663c758b7199312166a2858ace54ca19ee14513e39a660c72842cc9315d27aa1899b1635d1b03059d19a31c68b329b8cc9aa3265ecad9692fe50c8d8a2b02554b6a8e3024e8ce95d4d4990338b70af46ca1aca1a45097313631c27ccb0bb0c742c9316f0db514a710b634a988b1aa09ba660b32ec6f10651ca788721619d514a594e1063f9b627c608d52742664984986f13e3549d97626a5384ea160bf2ce4eca28c72ec4e94a14a63d8d09b1262fc65aca73836ccb0fe22c8d8b496526a1648d9ce4cc6109d2861ce598658ae5bc6a8bf15e4d456d1b1a251c5b96216d64c598c714e5543089d19926e13a498578b10fe2be4f8379aa36c668b74cc274a9b1a53c30b3a1aa57caa94b2369e851d9333ab488da5e16e2646d89331e514998a70de0febf8b4a3651c4cd5f11653d5b0b70c096e2bc8da7a63d893ac2dc9a9470b10a14f43094f1122caa1a361352ca6396724e52ca398f3ac2cd0b0ccb6631d5316933254c31d3d1124e8339b91d69981acb71821dc4593b1ce2eca99433540fe8d94f15e26cdb3dca9))
(br 158
(br 84
(k 8 22 0xc109f4dd9364d372b6624ab9152ecb492f09b9b64bccf28e1372ae51c67b26624b492f40c13a5650317e5a4ae8e711e56d3509ba062b6ab95d1031ce564aba766389a84eb26a585fc3055d4dd0b0c10c6b165fc5bd7329e352aa8891424e828eb9ade52c858b723c5fa4e24e296599ee1592fe9994b2ae2845f8e718e3dca3aa613a4594314725e6049393b29e2ca9b832c6795abf8678c09a2489891032b633c54cf716e2066d8e72ec2d293a868d81bccb2864cc7392f0e726c5993b1d62dcd5)
(k 9 33 0x1ae56d1b2c259411a294bb1ee33d5d09127c5fcb72ae2fe9a8489a22baa386b8bb5a41b624c9b8659374d4589532ec1624d58116946ca99c12c22846a56d1bd5e4caa8e26aa1851cad94312253c4fa6a4dcae8c119e4bc9384516925422a4e891142578bf35c691910236d695f2b6d489393552d6928e236de9572ca2d2b699531228440d2f1a4a99372b45749b8122509ae2b44dd471d68d8a713b22cab8f71642ba31c9b8b24d4b48d12b65844e953286ac80932753b28e348f718e34c5f8d117612a5884916e304488a51667542c55d25e54d8d0a794b5a4af96722a574c496d286584a99795c42fc29d7f0b22e22b4b336a6540915c45f95d525a92f20a75248d8bf996236cd9762fe9b9b118250cc6a66266aa859d2714f51cbf94311b4ec5553325e28e8588a9550495753710b26e5f86396f27c565530ad10b36a2b44eaaa738979272de524a991b0ee2dc568d30d316e1dc979272744d49b97b11626c489432a62fc4a95d182578931426b8a39ee4c88184e947524b89aa03a1b5372e6584ab94730622c7b9275743289d1ad114ea9c110634c554aea6a184a194b26626abc98d0bcb722fc950dc92a2b2c4aa62ba6a85d8c10da5cc4e9531c15e4a79653aa8d82764d8d52ca27c509226888d86a56d1422dc57aba594ab82b51b64466d472f2a482c52713b2540d746c41a7624caf94f2b651da91591265fc56b125e4584aeb5a11b51cb395914e2dc498731a6688b093e2862dcd5034c9535c4f98b11e50d2f11b2f256ca19ad2b25bd355a489))
(br 84
(k 8 22 0x33c39d630cb2161964e8bf0a73043f8af27615e7382dd7f1967586d9332b64fc608b71122fcc993b1d6b195a15a4cc738cb19c3ad150e72c433c9f04ea16638554b318f32c9a8d518e29458a060cecb9af0ee659732a60db2bd33096164b1833a2a5fc2bd1b14f22a58c68b262364cc5795a12667867ab61b6488b70999b65f8659d6a389989f0c129c5788f2922942bc4e89b12627c4799631e8a860a1607711e5790b10e58d4709f31e59c1d04495e27c9a9422066887586f15342cc7133196234a9873ab25f88d850d8f42c9a94733c63c85a7614e30450c479152bc398d4a360cebf8a518e33c274b312618e9d8818c26d8608cb32e31c8d8cf2dcbb)
(k 9 33 0x1b92de6dcc98956f4638cd17970415d675652765b44eb92344ac89126a5849f83485da6658cbb99305d892668d514a266508d1099b5a8184eaf20bf12e594a78c2244591cb33aae89990b4fd7515d122d4a92654a284d409b4cccb13333c5b8c71ae35ab994f2746f56d0b23545f81642fd631844894a33549069254689452bac09b11820eb1811a4bb96319e2445f8bc94a09133ccd5240ad4ccb191b0cd33c594e71d60d22850b09993aaca925d8a391b19e42cd128a3059901251b5258917956cda9151621332bc498eb14a13a28a35c6793e36cbf88d1261d452a66cc91b2765d85d94e09d524b72ba1992ec6594204e8b72c6cc8d72ba4fc67a920c8d50cf344da91519d1332b228e35d5d27e4d54915913a5b9957244a8524af2fc103524e4b324ccca99d26a454cd15d26ad88b116711e50cc98d72fe42cb793f2a62549a9613926082ee5d93b5d4858ba94e19a5f89514a4d4aa8c20491225746aa92392508d1163266d694532a6c44a8a536a2c56d0cb8ee5cc0b23b8af12e26c469822dc858d51992fc39ccf1ae00a1641b49a9826d86b973524585ad0b1a92334529451824d48a8c213522a6092a2161962ecc11ae33c9f0b719e68af211a524568e73662544f84695e2065385d96222ab7840d152da27c588bf19639ca498f1dcbc85d8c2126bf8caae622a5b9590bb33c126aa8ca9ae2c45f8cf2fe63c35d931155cd0b0af2b258d536248907598e2248d8a513a354554c10d386b40c8d9430d14cc29d0b122a380ea498af2b2608c739c3345b8e72b436c8597e27c2cc4e9ae1033ac304bf2c499)))))))
(br 138
(br 131
(k 9 22 0x9ea9e1866786b15e2c4a999d2e65943254352c8d9470d70b752c8914f6e4618bc9a63ac59cadb522eeab8a59475a453c53d4b2ce30c9f0d30af40c585472aea18cb1ac43849a8651c29cc312e2e6758c10c72bc50d6711b2fc30d4f3253508f1ae50d591352c2196ad97913b53ca990b1a627c759672b2bf836d4b2362f26b93b0932065d469ac2234a39732a63d53f2c655431227cbf1223ac24cb118f2ba9e82493b37e6d83784f8eb5f4bfb3617ecc834c758a9554b72d24d415e44935132304ae8ae9694f440ca917e23ca184c8d333c46c29d0336c34c6db3215e4fa8e27656c36c49ae629c9f94f2a608f3acaf15315eaa857a861b6b184da0609124ca13253708b08317e27c759325849e84c92227a6b8951350b16a4b18b70b120cbc842c652c646cbf1ae40c46c9513d4eca913d0a297e58ca913e5544ab2217e2ee58c4a90b27654aea2c25e435cbf52c08d6642a57d554585b71c151c42d91147194c68f50956a43054b2865e42aa4ea7a28a5fab20a999663c6056f2ae1753d28635c6793b0bf46c8584f98613aa58579a240cc94cc13540ccf04ea062849f9921373ac6895e206608759ce2dc5f84c8858b710336d6f2d253c9e94330c30c9f0af35c2849d90b0890c91d42549b1a21ec50c8329c5f8d70db2d440caf13b15540ceb0a115e9a8aa89b9924f8618eb2dcc709d18e2ca6b9371426984f8819ce33c6194327635c5b8d33552f)
(br 122
(k 9 32 0xdb554a1a460c116291aa62144b842c6190328e479672b627c5b8f313d4cca181ce9391e5f873a6e26e6d86d1712742bc245370fe4cc9399910619e858b713e68848d3d3dc99058c81ad2164508d712a32caa93f0c22445ba6e304bc8f70a997612a4e8c149c305331a419e564554d10c3174a289b5bc5f8d729e50c36d3716e9786d8cb10a39c6b8cf16a25449cb7186b0830e9e8ad9b652c7b8d25c4aa8c10d711a9798e10e2344f9471221765892f0af2c64a81b6c48752d249c979332bc498c71233dc2ed0b13e1b65b9a214724e6394217632c4996f15e2dc638451ce3cc3e94e12a31cd7091afe3ccb494714e35caaab22640836643e9965147b8f313651c6b88198e2744dc4994e2645b9821ee0cb1ae4f58916e3dcc11325144286d142ae912799031b651c5d94b2d26a4ce8752ce244a997332a5f425ca79230cb11e53caf0af194be89798e2c814f18e478d732a54d99164a5ade24e48dad0a991e9e848c5956c3cc63a8627a9d8a2a662064bc25cdb18226450a6e2e62aaa9baa11224c6b49914325c4585797e1764f99108f3dc15e4692731c31cb70abb0252c979422a63529b93d24427ac0baa2a625e9eae205a264c493b10ace86644692f53c4bd671d356c66569312564ea99d5146d011e6d8bb12ecc8a11162aa50cc73921845912f4f4d68b72d2e08478c70b749c6093326e0e8a993713202bc8f13e1cd99164308c11324dd551796b454d430b4b325c59d018e3ccaf1ee1845e4b31b42cb5a9e88a0a19961fc4c89f25e15e6788f4dc5b8c303993d26632c67976a986da162aaa28c73442844c808a0c9122445095e30c5b95907726e52cad9331e650c5d9030c115e33c7990354c4884883a27649cc71d4196112d695e2fc618b73222cc50ca10f733221c6d8bf654284911b422545574c9)
(br 158
(br 100
(k 9 27 0x4dc2a6344bf97516f33c9d4ccb48a9a96334ab84e8a905b8ee25c2786f1424cccb13e36c61859166344eb09115256d231754ed6f12354c4dda71376b431ab7ae233c4dce71ae28e7984e9791ae39cb993b2be56464dc94cc51d692ae50caf08f0cb13a33a4e1b64dc79873aa66084cc36cc10c988f2bcb99551ce284af97f3ad371593825cc548a154ca59432ae1331892bd372deba92757448c2dc6d95f28e5790b1d624c9d95728653cf70b78f32bc9d89f1ee39c508798cf1ae39c509332cc5b8bf09d30c9394f0b3276758bb07342ca1a5e2de3cc53d4b25e55c6455b26650c575a94d432c578f31d623c7b94f22c07595e2eca786f0d14ed371ce55c9792723ccf8bf92f17348c9d8c129615e6d9361d6304468db30c2ed430bb26e678a99ee089106c587f1ee53c608a129c36cbf14b1374ecd706715e4dca992318233c7b8919325986789d8db4dc4dceb2b249c7b88b42cc709b835ae615e6785797e2dcd494b57468899ae26f4d192f24e17136c5097b1521944e8c11862dc16e3586528630c4e9ae344668f70ba5fd3b0af0a933c5d89d1d66589b8c49691d6c589d169284d197f15d5cc68975302b785bc6057f31eae8d1346a39790a112f2e2758598933dc4ed4332a5e44bcf30af35d4f06a53b23c438c3142166634af1812767b8b72de3043f92f0cb53c23c598cb42c36cd487525e2dd5d0eb26a4d8bf0eb1425e4a79e6ab8548ab97e2669b9ce0f31ce284998c7604a18cb2160ba6b84da6a2de624479d61523ac6ba6e2ee978979375a45c54f56c5cca79c12b650c5993b54d1b)
(br 84
(br 106
(k 5 11 0x143266488d729e9a98d17748c48d890eb26650c50a4e11235cb71272ee4f85a54f24ea385d9230621353b)
(br 34
(k 7 18 0x27573286579ae1969190b29e1662d2419334ec35c9f06590627d5709f6aca98578c727629e6b8b128e28e668b519e8189784e93e36c438d10ba2d45b9530b23349b9d60db32c6b94f3564ec8b13328656c4394727653ca99572d2196859031d68d8759ee09f2fe3ad352b213aaa9692a6174919ce18e4dc658670cb2bc2bcf728e13736d8f0579b68d86d99e2762cd0b13b2366b8c397126646d030d72365c4bc96713e22c46d5d39cbb)
(k 9 29 0xbf85e5711714d45cc6b2862dd1b13e5640ca4fade2844a82545f89f16611e43a6a2845b84d35c4d448d772b62dc998eb3124ed3711b13724e9a8bcae26259b0b12b2a986b89113ee298d28e5542bd775d53b4dca19572964cc5092713e4bc3588716226e5986d97e26e6789b8c142c0d4eb2a617e7b88b0d72763dc8590329e2845c46b95d2b653c6f0bb24c758c498b51d1b23413b27c6513b20c51c3908211a2ed7506712448cf71665541fc3385310e1244f8c135c23c6589714233c3387b1322dc24a3608d24c678b724e28e28e3acaf2f233c4f8c129c298d10d40655842bca38496a42eeac8b2469351a211abc89a8be0d24f8991421882847b8de48c8d8930590e46085d8f621c5b84122421c6d9772ae554858eb1ee39c20d3b16e3085d9430f75e42ed8b09528e338b31b4c70ac93e46ca39371475d40d5550822849a9c512a134cd0c88ca5a4b51b51621ae24ea384793e5bc0dcbca6e28449cc723435c2fcaf29c6886119a2c25ab2a08f24e4cca70509965787310e1b65f85916a1227b8659d63045b84788b1422dca793b2a613b3ad370af1d62fc4988b32cbb1871ee51c19640cbb25e2fd1b1822bc7598e0ca7382b68d859a5e468938e651c819352660cb18940c8d13646c478b32c24cc3f8b98e69b84796e21c46ce735c1945a465845a062cc36976236564b093335c04a479375542ece70cb1123dc911420ca48c128d728ed48922e80c436c332b251c358ca264108610a255433c5f0351241775c4650a425c4f85f0ee29c3521985f1accb05f1ee498ba9164ec1944c8820c22d25e4de975195350db08209a679ad0da168134d70d627ca395917955443821162276288990c2714ca92716ee0841897a06448d11422f2266d492a0149d)))
(k 9 30 0x9b94b2e656c658a733620cb39431b66344bca192726e13a6d8d131cb78951b52e259d47143162302a39cd2de254bc8b513e176d6a6a1814d42e88d14e286284af31a6b8a594325e0ea9d9270af62c62c8b16e1b52843a85791a4ecb9a36ae95903a92a4d4c109f162334c698f19e35a6d8d714e2dc5bd5916f304142ae8b12344e8921b62d2356658b75bc7b88b1762cc698bf19a304f30c32445745e53520650cad9b115b3ac9b88d58431a689c10d162c668bf16635c6086113a5e448b12266a99551aa1ae51c27457cb089316eba8d88abb6a6a4adad22ea66858ab26f53504ab02ea8103274d715e2445a4bb4d4c6b5a0bac484dd690492dca39732ae40c9d85d9612a62dd591552bc13ac0b12134468d5114254a98c70d6624d68451ae3542697e05512ac086909a31c19c8f2b2284aa8d70b489f2865657f1ae2543558d0491272854709a554750c4996254508db24430aba1814d42ec2b2c0a6abf9a911a1ae624b392a7145e4c096166c2558d04dd812de54ca1abaa384e91b3cc5855502aaba6a8a99572aa23cb0baa2c22698216e0bfb5a575691a62bcac98e62451cb11e616211e5b8f31266d86112218132a5d54705d29e4d42859b2ec1ad8909f1425b85795326a799960b12bc5b92a2ea66850c9b962194b08c71e6754bc88f09a6b4bf1b413728635c8592723624475aba4ccbc9356041cc6d09f13405557432982348a11642a611eb49791aa0425549d07524c2fd8d2ec4a8578bf05536c4985d9964889a93e2d25b8244b491e46c9389504eb123595714250c9a8a1a9ea39a24480db2bc56d03166554d6b1234ca98b726a4ccbf957142c09690db50c4cc9f15342c5fcaaa9e5dc6a456d6f2a627d3b15512351d5904a8455542e9ce0b359c51c4bd1b53c36d5b1691575e4bf11b39c23d5916950c565533cc0ea27d890af1892aa818a138233d474dc99)))
(br 188
(k 9 25 0x25416e6d821d612ed353322344283d067ac658c6f2164bcbb0db19c2f99316e31c508a28468be59c678a12ea11a978c397e2dcd717553c35c4a89140c2545f9ce0a625e4d8a997e2445546b9031ac2ec7712e4381aca294f2c65d9d654833c6ba5e6a833c658bb1aa21c4b97532653c508c70bb3ac5b90b2a4d10bf2064bc5b93e16e2bc498ea0e71d640c6d95215236d6316e11a5d8753340329b6688cf24646cc98751aa3346092242c2cc63a0617d2a4758c72ea4bc4a98f246738a116e2164f87590334c990850439b65787f2a6284638d312f1228189f09f42c31ceb16e1d60aa6691b2860cb4d43595540c9986698e48c0d67397e2c6698198b3aca15e5b8cd08f40cbf9b65d81265498135a6d9732ea654488611454bc4bd4f0852fc3a82ecaf2341b65492f32659c429752aa0f43a97f66427c4688504b2dc674950c239c8188a3522fc61c8d16440cd5087284d72242fc4791b1d64bc4bcaa8c72e657c8d95b2a650d0308197326cd711b24c4bc8d99e2062a45150b0e71b4478eb09115223cb316e2166799a3522165f96f2aa6584bd7330246c302ad99a63c334b18a917e3455f17732c3354517d5542f97f36cc9)
(br 206
(k 9 26 0x1aa0ee40c498b71b61f4b10c20ea16a818609b631c58cbf10e4bcdc88593e4c8738af1b62cc208bb0e266860859d5d1b4be98319aea8225552ba5849511b2be2ce705470a18db34c9d97315eae8a38bb1ceb1ad20cb22436c1b6b486daba449761841885913266dad04cc6092f254ba8bb1aa28489089574d70ba97635c508a39623ac36c930bf1ce33c9d84493b35c819730cb27c7584217d58c5f547584cd86b95e42c759af2fe23c35d2f17e358cd12a0b4eb88593e1d658d4f06b9b69db521b62ec6a49f30635cba866842664428956e458cbd851c35b325d41486118225c4e8892c22557d55416446cbfb82554a29611616541cd8325e2c46689d93e2fad495d6242c41766d97f19639c75ace0d736c5f17364c2c5b32762ca6a4a989f1632a65796e2ce5145b933276352cc98963c58d5519a254450a79a95f458c5d9b61b6264508520d753d8f0d712f17e54c4a9b31623356317d27c8916366c1aed494f2dc5744d9d6d686b8411d632c678e706d5d4be9aa548b097f0206b195256ca38e70af3ac918d675ca79816a4698750e717e2549f4d436c759831ce31ca98b71b44bcbb13629c8906218429c5506524c2647f09346c0da978db25c0449b625c658da5797e11211215e6db5a46caa8872140ea60c9d90b1ae5fcb4a5e5081d4893043ac5f4ad9752be4ecdb1a926a57ca28c159c6649a8c11ae26c5388a2c6e095329e5549d1a90451b4aa8d4afa1942ea6d92f10e285c114f214a906d0a923c2a8312aa7045b8990891d4228c1334c9)
(k 9 30 0x1a2b197f0d7574175451ce31e28eb482bcbb58cbe8b1ae639c890e70db1a4b38eb4d42c4b197e59458c588b39432060b9b52bb8caa066b8971772ec63cb4aba2dcdb16739c85859cbb3ac5ec5796f33259d651031aea386b965206a2952152a7827cb99470b328e27c638cb35e57d030d72a6a7ad2594cdaea06da0639c22952184d593b13254ca197f30230627611e819c112a4bc5baea4fc30868a8a304d49b13aa35c1622081d0b2ae86d8021249793f16e6887590319a2c4bb2fe18446845182274344d318e27c40c9510342c5fcd722425e3a9ce1a642c6d97e18334436cc90259125dd671ce2c4254cd1826a4cb0bb9ceb08658b18eb13e33d3b2be32ec78b1ac2372688bf09b17e2252f18f17e32ebe9ce1a21a45f8cf13a234cb9475d4a96245ed653b20b20c139c5092f2c635c26d031030af2142fd6736cc90c93ac3ad4f3525840891745d8973245b8cf13e1c43a87d3445d49d16a0ee0ee7396216610a6489796a2dc608c719e2ba739a90af2fc990af1760ba5099a25e36d650a11452160ce63a8e4fc648584af29e7596510327e3345b95d58c42ccf14f27c53cb19ae142142648b13525842296539ca966555))))))
(br 154
(br 123
(k 9 24 0x8944cad864ca395b5849f92e3ac4c8af27a55ca48db28672c25d4b5545d9230a1152b19432b655c4cc2a96625c5951311323c2f2998e711e5a46b0c952c36d3f16513d2ca5252b3049689b16644d3324615ea394f13358ca18adaae4fc286a49eab0844cbb09b36c578a496628ea599e16144c959a65852727a26c479552f625cac97925e48c524f52b627aa58a5aae4fd6f27436c798b09ea50c899812ca5655d0c91234f4e905bd5b3022fea3a56334c99551d648c34d430c258cb2851d5b29e5254b05d96f2ae524a7a969e85d93d3525dc56c3a8b4a8627c9e96f2c2959590b31a65f895a4619e5849594b2c6644c799d166604548e927a565131131923a55557444d790aaaca55c7392311352d3f31c5244b94730250c28695aba4fcab92d1494cc4c8a10a12565545759934c2d2c095b3cc4b4cca9e2927a875af21ea1a6508f324e3ac4f4bc97614254a266a82ed5b30224ccf94715d28e5857f2be136b187733a0bf2de4d8b7163674459af322142c08a39264f46045fa862c2cf8b49991d2ca84c8c92c250c154af2cd2b1772d22fcd59652c260cb799d3326a4a395b2c6ab85795b3cc256579d62969682c65fa5615e4e97f25e23cbc8cf1694f4af8579d63cd4903b8f30d62fd2b3224f4918eb14b2cc6792f2be5e447a4e8d8ad8649693921425a4aeac22cd2b11e56545)
(br 103
(br 131
(k 7 17 0x1a61aa324478c340c30c6d9792fe34c8b0b13d422ce71ae18e4d830d5b2bc55c555031ae44ccb15b2fea284e858a0630c3f86191613a5784aa8a2d4978bf1a63a53311316e13a6589111e22c6a84e9622fc5a4a496a48c355710c931c51cd352c5c4af13658858ad236c4e8b496e15ea48a395b2966b8c08db3242c57f14930c2a4bf1d214b2a49e85b93a3a44f4d30d350ca49472b4604c71712d51b)
(br 137
(k 7 22 0x13f0a90b335c4c8b09262c4618bb274668b50bb31c15263aba12e24cdb0d627cc8891112548590c21d4588991d217659c6b91e6052d2961832ec618b3354354ad850cbb1662d5690b232ca582cc19ac22b4638bb2a417c5d9635e4125591bf04eac25d4a58926b84eaaa09931c7513315a1c42f891132294a58b33242b6cc8db09d1b6649690b232c5dafa1525cc1a99a8189fa6e2d25e44d84cab25849993d26e3a4d3)
(k 9 28 0x2c65cc498e70aa25c3f84d8cb0bb1cc4b8b30514db224a195e1ce6483ba8e1922a4b798319a56c9346c46cc711b4fc36c5d8ada36918a191b34c51c2deb197d36d4915b175274c094b0d70d750c6bcaf0c91125e4dbae61b62c8aba928d9231863024bc5f94b186524d50d70d723665a4e09d0a92ccaa8d72b63343245d91e6d89f24630c9318128635caa8328953545a85d95e12a6049d0cb49c354b317726650d611867384cdbd2d2574c0957286ac88d94710627c9385794e30cc708f1962bc588cd34664c918abae619699861a962e2554b3155564978c717950cada0611246cd3181173574c99592469b8c096715e6b4a39b93526c4ac9572aa6d4ad93753d3d14316a2bc818819ae2fc3b89b25e9ea363529993f1031669394517f5642ca5e51b58c36d670c8a7aad863b3a26649d5507720626c59a4628a1b6598a717e20cd304e9ae6184594b28651457a9e15b5fc2fd471aaab92d2642b41268d95e1dc2a4e70a9292998830598549ae8da861ce918cd1862ae6986498e4b4e91931322dc6894526e59c618ad33a2069782ecc7033292071122cc851147604d8afa15e128211494f4d48b193f24e5fcb7ad22e21c89eab2112638be9495549d0515846482ecac89727eae96f18e9b8b2864a065fcac8acab64ccb4961514db12339c2062cc6196928eb78a728a32c9b840d6315e5d8e72c258850caf24611c3586da6e2c4a48972c235426cc70fa23c618b31ce4a84897e1b61aa588d726e2544b899164f5)))
(br 153
(k 9 35 0x1b6cc8d725a6d4d89b92ea19d2ca2f22a5751a689864a5a5bc939bd02cccb09f24e6b8c996e2ec278eb57c618bb33e56c5992e1bc35cdb12d1fc69a2639c539af19f2bc6556f06d99344c5389f2de2c47989724e34caa9575fd9916333aa4840cc915283ac22f26a4c0865b624a8ad967264a592f1790db5244a9b11822c4898cb3d444c7a83550c1ae899792ae40c4b8e715e16e12abfa0e12a224f50a5a0e3d5491130cb5e4bb17f1e635c8997e03e3d4818e72c44b4e08f5184d50ce8ee35c1dcca99d44c7a96325a264a4883b0250cbc9751e66ad59167059d492566545d9b10db2a45b93a578c928663c839912ea27c356a48b332250d4b2f21b69f849d492fc604bc8c98b9afe5dc939632ea6044fcc98bb594275432bacc98f17e8989f87aa4ee480db25693a925c4b19b1274a59073926d4c89795bc66afa12766c799d90ea55cbb97138271455581362296524ad95f2de584e78c11a65d45bcc095f2eebc9aa3026b4da9a91826481812248187515a30c599932ca264dbb62b7ab2048912304c08d1352ac965142724b89753161a720e5ccdb92b1aec09593724bcd4a92644589b56f46ad5d4f47483a4bca7a6a42ee2cc930db2fd2b31651c1b695ac62566983a56356c176b1a9226c1845c495a7a1dcb195f1ce4fc979d607d16675963050a566e4459b64e8c99232b636cb193f25e3245f96e3024f4bf9e61755dc36d631d26b8549492f22c2a38759d22fc648b7afe2ee6b93f41d1b0a11322a4b18b31d6184938c31b618f4ac332c896756cbf1912ec2fc5db7232436cf509d52c9789519a56545)
(br 158
(br 93
(k 8 23 0x1bd584ba99325e51c24615aac8a149ca912732448d5d064abaad8d315b52456543062d272923ac8f33e564bb967286604698b0aaeb48525614ac17123d492f235c62d6925656cd8a962921a44f81eab498f292284abb0e3ac5a5752462cc62d7919c52422c1ced5889b0e5e58b15d584b7ad20c41ae528c2112ac8b3154688438b72a422c7399231640cad959246206a79271964ac4f8e71661ae3586497f44c44d2f274c7035abe59cba8835a4a48d72aa292c8912162ae8b315e2d460c898f520655c738af246292598c0a86528a48292441957114929615eae96f18234cba8b21a962c711695e4d50d70d749c958bf0bf36c6056f2460a135c65a963245dd5714339c5bd2f0e756c79a36057b52604818f30db34c7051b5745dc7ab922d2b78b4aea226ac9492f253d37)
(k 9 26 0x5a5653acad95746c4f8e71810ad5a47489b92f3ac25627c6d9d2b786d8748a12aa16491a6e6988d932ae8f529e1a6898352a3a3648cb38b4ab657c4ad6113e55451c8f29e44c7aa0e17e32c46ce749c51c51da918146c698aea6e3344887340c5d5792961ce0eb6a427ca91ce3445f9121645a8b31326a893ab21663023364ac6b8d698eb4a9656cbf8b4ae235462db1079ad2da9551695842be35ca799552da918135a6a4cf94f5e46a4ba99529edc9591a72ae81852d572ea5c4bc8a5b262b4605472fe4bc959612b26e46aa920f32aa918b317528e8194910335c53d13064848af2ca9492466b4bdac26d444cde9b52ae2bcbaad21aea582bd814ac6f46f561356655a912b099206d48eb1e648c619553552726e1472dec59b535a6c5b115e524cf9b535a61c918b32ee4ac11269d695bcba97326ec08c0a860eb6a4c7ab62865dcd89752b6378bcb2a149286b496f372324ba9c535a6c4ca95b5fc30c818579e632c758e72461bcbb973166938a49ad2f25cc818a132a5dd2f083b525d4ca86d9922dcad8eb25e2cc79aae8d93a0db2de2de918731663444192b2bc608919a62f63d4ac9ae18150c9d1ce2b25843294926e7985555720e2c29b89ba5657ceb1812921d2c58d72862aeaca065e45bca19692f25dd751432926a4ae9551225c4c89230b25e455ca935427c839751e63ac2ce654a3aea2d23255736232a749795bc5bc758a3b265e4a18d757c3247a97ea5856d6f0ba8166a4aea3ccbcade56cab99b6441e6ba9a72745bdad1d26a54b0c76c4a395536a4dd4f07586491e35d731521fc2d87302756f35e5e4d699109d53ccf8b50e6305731475ec97a062466d83a5736d453c658d731c2c29190322c5f8de8c74ac32d4b1a90b33ccd549ca7))
(k 9 28 0x5ecbea6e53ca592d0ea5c4da8d5b3219d3ac7997125a39c6b94f1dcb785bdc94ac1523bb222b2588be8d5aca5bca295d1844b56914f2265bc51559236334c8a06226236b1a860c9575551691035bcc7879a5e32caf8a2a9e236a1955296bc9571632d23acaa8b4b56a48ce9592c25e4649492de554a18d75fc274b49450539b635ca19131621aa658b7a6e26e7391226e2b2a29572c226c6a95e1452ae4acdb2d228ab394326e52c898d20d25f8a7844a6e64840ca19b652c5f98e7a8ae9456d4bd881ac662c29e81ab69b9551864b4ab93f24e1632b681a921615149395b2e64b4ab93f7244582bd033d423cf310318e55ceb047a0683850d37354a58698d50bf31ca58cd4ac3ac5e4ab97f103584db0ea524a1881aea17936d07296328638b1881b3e3ac5ec74aba9b9671033d46a83ba922069392b12b52d650d71371e63269596714923c5ed7f2e64b4ab895a0e4fcdb10350c19358d3727e49d7516f52c9d0db2360db44c56c83a6e19a2651b1dc10744c44d032ce6595252c1523ba5650c5cca593f2c644c3504e90621c539d620620e548c21aa40cbca4e2aa618b09631652c25bcae83a96340ca5a361b6ad9270a109740c585272ba59ca5a262e695ad209940c9b8b73520971a4939b63444885915e11e448d517e7a84dcaf25611e4f90712e1845a846d0730c32c3b16e24e5f89b9a6749621a264c4f97b18e4ac67cba96119d2ea584a1b7a4b4aa95d2ae64c9394f36c658c19750af50d030c19b6ad895ace1b61e69b9d62f21b64ac67d632ca2fc968c9b0255c58d435a4bf8b48c249c619620d725650c5bd372fe53cdb1492fc224958af13e589ea2063262c4ad98b58c5251b2ce6a4ae9552ae49ccd1a952c2c6584618cb29e818de9e63ac69831cf531e34cb195f316354669751656755d17f55418e8194f31e62c5f8cb2b6bc8bc8f552d132ed47)))))
(br 158
(br 106
(br 164
(k 9 25 0x182e28f320661cab9372ba41d472562e6dc94b2b65dc9d8a38a50bb1223dca789d2d21661763295252c799035b451c8f14b2662669bace1762cd8b6a4b08baae212d1d62ee9392b2959115d7541532eca90a72ea608aea662fc6184e98e56c2cd6913341c32ccf04f912698d79673dcb70ab84bdb72a4619c92d240cb99c11821eec7aea5c47994b2ee51cc4af20b9b224b4678f713a5e4b3aea5c4799373522ba49d47266c085486596e3ac738d316a2bc6189911a1a23a8950b725615328e4e9ae1a62c84392f5d4a784e8e71ae6587997e38add8608a39522fc2c91e5d82ec9d0c321c739071a62567994e0d6254cf0cb1864cc698590d72ed8f15705baa699af21ae0a939c2a4d7294a989f16e604ea8d11a63ac7989d2cc5e4f76342fc4c8a398231c4a8d116d2246045919e0b2b89790a56445a499b8a14740ca593b1863ccb4aea0925b85b9ee7a87386f35e5746b8f70ea40c2c89112b176c896d13731e305790598c1256c88b713a3dd271863cc5a4c7a8e4cd65)
(br 174
(k 8 20 0x64429c2bc8d9760eb2bc8d16633da90822aab08639423dcb484a96e16e0bb39c39d3b28635ca38eb196c085d8eb2a4125d51a959463444da91224ccd58b10b13ac538d49ee5d46994a17619ec088da6e4bcea9652668182567b98e2c4818d7122508b48950b27a9124dc54b523d4a19551ae2fc578f31862cc288611ee1645a8711221c88187989b1a655c81867b0ea38a39064cc51cf73722a42a45a4f7294a981a640c598c319e23459082224224a16245287148c99)
(k 9 32 0xb140c7984ec9d1244789f1625d92f0fe2643888d12a132269120bf48c5516a688d708d93317e44875444a460c29b8f51424a9552ae132978c7ad2bc8608616a419e9386b85d8cb31a5e547256378698c24cc2c44ca464b4d88b57043444c8064248651a64c84c8c23ac2a8bb48c224248b31621849d16a2284b5475c440c2ceb7903116a3873296124308620a719e1e84d038b026244d9a23aa608910822d2624450452d42484a8ca0a8c490310641c738eb08a6e4379b10c26a4b498f1ae34c458c113e24e52c29d711792742bcd117141c55cb89e64cc448699ee4c896162304508bc9762e89b8d10e40c212d51c9d831266b8981296224266b899e49c991d60e42e8819a21225d8b212a32cb709b0818411d65a54712e20c35c44c75837a0639cbb0eb13e2dc4d87b1ce639122549d1222d44c85a8bb26e2dc5913719440c1bd131964dc4195323430625ab99330d759c6f07252c1bc5885d9ce32cc58a106335d030cb0f744cb70f74eca1b1e0de40ca794314225c578c71133ac958639364dc2dd3305b9d65381ac9b93e53c5799610e7388984897640c3594333c4b035d030b62267b94326628e758e72ec4cd371031d650cb117306f4cca717416e4b4d72261ac5089d1623ac738972cc57c5b85baae0de55c8d9962667589993e176a59475e413a13abc95e2dc23ccf15b3dca1846ceb4dc3dd7f12d44c32caaa0e0d65985548339c2bd2b48ca916912d5c44b8551224cc4e8b113e2ec1c8492ae1ae54c918599873565e4a19614cc6a49f17f51c958adb7a31c5e44b9ce3025949989f2562ecaf9912c2bd848d8137adc8dcb1a2064cc91a962e667ca792f08b46c4b891a8eba8a59ee12b224bc96126e4bd690890b363c81a4e23649c3f95b12a4bc4888f2e625ca3aae20606393a166678d651c9198f1ce1364385d05b44cb0b5228eba8449623dd2d2a4a5)))
(br 141
(br 178
(br 82
(k 8 22 0xb68d72065cc758b25d4a39832fe56ca79270668cf276c08d73a4448509711621c4469750c2b492d3620e251c124590ea62c9385119a52418861122ae83882ec819475a4969bd2da6548911e6c4525ad0b72cc6b88a2ea49ca59472ee654d49815e413ab88d489d524274613022062484e9222844cc7101d2244cca19ee2766050b17524e5dca195729651d791712ea6c45b8f7302216bc8b24c83dc6d9765e44dd470ad976a18c09a90b33ac73a560e719ebc8a20f70b23ad2b19a7484e8bb11e2645a92f10e1fc274b717e20663825e598bf0d623dc50bf63c2ccdb28e2b616c4e8b340ccf35ca9)
(k 9 21 0x5b8b24c8b10f75a45096109b96962c134b48cd1865086d4a92da4c8c5a8e3483493a29e2cd3b17e41c9b86ba9e6d84e86f5b41dcb71c124c63c1dcdb1422a4ae84cb2213a48b1618b2fe4ea8e2dab09755245b44e8a21c1256b888f31e388a3a862e228e1ac0daae96e2cca19795a42dc490992862ccbc8de5845c5d518f19e06935c9d0b6b1e498b792258449d4718f57475d912ea3dd491d40eab886baba5a4d69b114953c1d4eb27628ec08a792d2da124da975362e28a93a4524b48f710e33c588b70ad1421525b88f19e24cb50349b63dc548b12442e2748f30e24e8b491a1622d42bc4e95a234638db1432a4798d71140d2c58da35abc86a056c51d8133c6f19a28e468819263ac9d8c7ada549911e615e4b4bb93313315e5bc478cf2ea67c968de2d2dc92f29e4ed710379bd0f751ca92e24bd7914f276644c59ad1d2a4856cb49ae20cc794f28e30c6097925e31c5f8cd126266798479d61527b96e0622664dcbf85bdbd206335732f241c2e6c5a9ea49572861822fe4e9d20af2ae4c8da292a382ec1d15e53c359470b749cbb8a79772e23785c46f29e0de9598b0e92256f16106f5ec48a76548a497916e5cc4e8890da7984788b0a92dc3b84c90617661822c9d1ec438bd9612344cc910a95e42dc46839224d736c65))
(br 93
(k 9 34 0x6552422d79164b486b8af1960ca9d8bc96e1042c8c90d7276a49a903d654969521c45d4cd0592842248183a1fc5f937166ba89d952604668b718d2bcd69a932a2340a8a105a1c4574c9124a501205a234358cd3521342942cc6bad2196bc8cd0676a4358c11942a42906519a1244895317e1fcc90e216aae9d50a96543111e1a4368d117514f103524b30a48872c22dcb89775d4329ae1715a444a860db1ae15cc98c725e2fca95e41712cc5f9535d4739ad1ae2ddb535228422c294244d7266549433aa2dc5842a46b88316623db5062754a10858d72a5a90e25a84882a1b45d00d7275493025e45f94311a1c5751923345b9b1352529710ca1a4304658a197935c328ad2561965f9521b424cd10a96b44784a06d09d06ba92b088b244aeaea004045c501d184ad9a916a6c450ca4ad20b423c6503dd4f5d4358ae97e206659533a650cad92b352654528191aeda8528b515a0b4269431ae6c4578b11421a4448d116429e32c348a126e6d4b09431aeba9953621885258d37a5dcc79231ee40cc08ba96113a284599c5256689b53526c5d51820d71a21ac449d90da1aec895d2464dccaaea6d440c23d493464eca59831a654cde9572565fcbb9230b51acad9616246246896632ad48a48c95a4344b48b550c4904ed692c2574a99775d47b8e70c92fcad92b0baad2644c090314aa18818b229eca84ed7562469851d4935c655a92f2b885e5956b47506057925a1dc599ad2e21c4a51923345e48d3122c23488f0da3443a88a32a0ea29e44893812436ca56bd4f26e6f54938212729e604a9a92292c4852b82062b097735c4dca48b55745a5435d455)
(br 186
(br 116
(k 7 29 0xa99472cc5a8cd2662bc508eb3a2734e49b920e5c4b796d2a66045a4a526ea48a48b52ee54c5898153cb08a794b2c22fdb10c9162ea82949d1a633c5788d0b2224329ae246ca8b486170435c491810592244c86911a284324f71621b4568615742fcc98f71d616467822c166458592a623ccf294ca85791221cd719a2843686118e2b4a9)
(k 9 32 0x2b57906560419e52ca9142524a98b73026b89d067aa65845254f0c72461646b8491162dca93064b449d49356dc99b2f61b96055351c524ad294234d12ba1ae2c2a4b225dc36db50b302c84789231c838249ae0624ea925dca52860ca29253ca9923254b0af2362349d51a2c68a39530b1174a59572ba5244eb1229e0d6698cd1ae274f314f16914f2953b30214f254588f75bc2a561286575710a7a8e54c208a3ac24b4d89710924ec508ad1716d46e4668b31ae54ccd88b2666f49d8a12e2a495d0b466c0c2aeb6a334a58a92a653ce29c12c228ebc80ca48a921844b8cd1121c4249c92c2c699205485795a31c6b8611ee939810aa3ac798b70b2bc94f13a344668492e25742a4c965415e24c9d90315a5c4d10d132c3248914351c6bd6f0b49a24a9372da41c5ecb89732ae1a240c79b16312bc8a3ada2aea1a9e0d2324bc86d32a2cc5099125a6c5611431575e4a796d1626c47984492aea8604a3b124dc839432da254308b22f22e291aa62166b82482bc528ad1422c992ae815ee29472449d8d739a124274b72e254c2b449caf2065bc758308992546688914f12a48899aa6192e684eb1214a2cc64ac216e0e82449d18b124d10b2c68d3971276ea899893aaec09d10074690b2c68568923342dcd1122284798b0ae2e48858649ee33c248b720e2fe798d7645491d45fc4a83dc6528e35c51ccf045a8e3cc6ba1629e2dc499332a65c47b8ea2a6e896107527453c6b89d624509375246255d1a205d244174d714220ca90725491424c95a0626d43cc54d0b2663dc5d0d76c46932a50cb5))
(k 9 31 0x6681475c4aead24cc748cf32a2d27982e982125b515a5a8348a5274488748528cf6545b8a112a2c85288a3022444e9920b4103604e923436842cb5344325c50c919a2dc2a8691a2bc86582d58928e10b1655d6d49394b29e55c65451ca597b2ae29450b7a50c418d719e5756101a5616a4858d10b27247b8a51142ae4aaf21b56a42286d2165c52d0574951ee42cbd94b2ae3342686d6a42e979714362349571a208abc93a19633cad06baf25746691a32435c649896040d6c096129e4ecd49892da5e4e28c119a31c4c86d13a2b4e90b3216b482d2a4166b489392d2ae858b7266274678ca1a24ac2c8d71422e2a392d3622dcc78913222de3245892f2865b4a797b29615a4e9471964b43a5c92c22bc489892ba345952f22542f264b8a114368ea1aebba06c09570fe3acc69b11a65b4b094a27462cb71820d76057919a24429495b820e9575a90cd12a2a8e08d213435d2d0578d63685495a1d4302bc9a219a274f31924480e75b5612f24b5951792242a87530216aab86baa61944ac549d232aae9c5192ea949))))
(br 99
(br 147
(k 8 25 0x3366bcd72be031adea3ae61b6a586d98615e5992f17e28ea78b708348c5bc4a8a95545857f09f44c35c818fe2fe44c40d4f2aa7586194305a93a6d8b31ea2952b09d14727c29ca114a2ccaa8a3a5685842cf516e294579b50a53acc91131d62eab792329e22ca186b99632e48c9d99b2be50d0317e4bcbb1610895fc5d87f25e52ca192b39c51caa8bb29e678648bc90b166294aca922dc14b6a49593a2dc6dc40d75132528a12a4524549823a435ca38eb0a940cb52aa25e2ea2a44ca06688858d757430c9511333642ccf04a9963244595ed382d52d1493d440ca50a951caa8a4aba1d62926d916155324c12461064a8969a21965b84185297667835cdb2065786d81ac65256b2903166634ca84f8bb32a1c49588b35a528a116a13e4a8750752dcaa9231a21a2554c92758b)
(k 9 30 0xe909d15f3a4529af33e2ec738b0a923241fcf517e2de7ba561ce4798f29e14a51d750bb33c1876a4ac996152b289b9592cab98cf09526e7385a9ea34e4dd2f0e71422a891835ca736c9795e2b2294509a6057ab6918db1265947a90b1a66e4ac97f32e2b2a19133dc3129ba920aa982c487a9422344c8cd12a2a45a94919529232469899294524899435952b09596a74aba28e14e42c61d654dc5952f19e52c7b83d55d2b65e4c68e71a63acb089bb6a5fcc095925eb782bac5aca44cd19732da5e4c6895312e294f1812f2564a38cd50cd39755a42f648c5389bb2634c7594b1ee19248c7bade14a5bd2b12b0ea22c7b89f3d44dd651a72f62cc4a864b6a26eba8a18522da898e91735552f5745c54f2fe9d84bcb08b09492b2185891d248d5d06226eb4829d472862cc64cd72a620c249a614a678224a3850cbb4bc918e95744a8b32aa194cd0574a72865e4898e911a3a9823445489d40c192ad8bb0eb2dc29cdb2b22aa6351309db16a785da062064f8bf1a6ab826454cd7524358c7b2244c658710a7224751420b4da9b10996e436aea6a422417651da910e4aca9132284194d708928e3a8a38b2b28548bb2cc9180e83a8da8d71326b46902a3044e9712d4168450592242846d624081a76329472a43aab20b21b4c90490a1174d88c113a5d4648890daca82d2a4aea2245509d0a7864b02d68da292249c10690da188bf0a73041d4448a135c284b3089654284608b21145a9ea1595cc1525cd8d3b22de52d4918d6e4c89b15d42a8bb12e16517640c49832966164649521545a88b0ea1c42a5491ac5d4a10b754c6a4ab85d2ea0c4598c936222c388a1654524f5294594e2854d472fe4ec918b3112ba8cf1923dc3885d0aa654369d216929c9589d11e2cc042b49592d43ad8b152114b28993452d))
(br 155
(k 9 28 0x18f13a548bb3823cce2aea56c255951656a4655590591545d4c095b1e6154ac9951d2368a10e91d42a4b51921921924ea92292274ac84e9ae41caf9652c26d4e4857b62654ba8a13d42a4ba87555425c448a9192688648950d72561b464b2615457c60afe13a798578b2302a487a9b5344524d31612a6704648bcaaa1522759515a1d2da9b15d40a932ca4aea6dc958deb522de7986996f5fc42c7993e338b78e719e34d0715c32c958c916e1ea798cab8a29483854cadb26565a70f3302bc8d3aca2deaa857d932aabd8254aa832952bc8cda923a5751552be2d4d89953525cc304a49553a47a8c935abf8e604b40c4a8db132524b484a9032b4ac8a510310332c36cbb51c4f8758565231766d91325e1b69d8b516627cb98ce16a28e81926176594658f55fc3ace707595e39cc91232fc8385a8931766b835cbb0b53ac83a161927984c8710ea16aac8cb1122cab486257552416e56475154668588891b46482c8c916aaa88d1752aa188aa88a3a2584951522aa34cac8b71ae3246d95e16a1d63a97620e2923a4d31ce0d35fceb33640ca50d715919629458a0639c5b87f17e324c98973d4730bb0bb48c524d30fe23cad98733c2c25286baea3cc4c9551c93d43a8b692a35aa48a495515464d594cc2caa3a0642c598991ce244999591d46497f20e2a4798db0db0af206658e72fe52829caf35c0d732caf2542c4f50e914e2a4aa89f2d42bcbf0758d70fe5247394a624368a4818aea3a8b11752d434827d875a42bd650578eaaa8a92ec5947a8931b65d46685996a1547486d0592644a8a90752241d54900e86d12a3a8e95842664a864ac25547491a0d71d440cb319a2fc998eb1d22a46d85a608c786592311e4bcdb0fe2ea7390b20e5fc8999e0b2154132da8932d4654b31b62d24498918955419e44a46182b08baa92564d315d5d)
(br 71
(br 169
(k 8 22 0x312945919251d49192489811821b4d89955d4228ae8c948c575591a25e40995c4918c162442d492ba2923cc37aa49432c25754740c5bc1cd133dc6046255d6e40bac48c0a92ba85daf2216ab82ed2d21652c58957184f50968c11d4de94f32a6e4ab9b13025744b4f57541ae2bc2bd031662ed2d103194758a3aae0b4ae8ad0eb324469793aa5486495908a754528a94ec2b49690315e55c858d7276524ae9d212d6241425a952da8bdaaa29626495)
(k 9 31 0xcf03a96d52cab9c930e6d4dc969362644918d14b42a98d16a2340ba9694b3166f4c69691d640cd885516a6e5750d7192528de8b52065d5950a95e455d590aca5a624b491216a4b4a39d22ae294bf9671521e65b4548f764cb497716a2bc759032b656549073a964a864aaa1bd344659432263cc578338da3a8a4a0632232979372ba8ba9822fe12264b5a0d71d4b70c928e3045b9122ea64565064aeaca868a46162228284285752d23a88d08aae844ab22d23dc5792a3ac3244494a30e2ba609755542cc6b8bf2d41eab4b6208a1b4e90c68cf35c35d0b10316ed49231032b45a8f70f62cc758c90cf0fe2c47b87ba162ccb28eb5542d4b397f27642c758f73125744398d246324ca85d2aa2c4bb0a38b7254ba87596a1d25285299e1b4b2b6a54a4e0b8aea8195b2766d4a48d116e27c6480ea91a067397f10355c2bcdb1ae2ba36cf70bb04ca465650313e39c48cf72fe344a48d72ae7a813a918c329235cf516a798aead2312132224ea9c10bb3247b9ea28e1aea586094b5cc5cd2f2ae3dc6da920c140c5d87727636c2e92336a1b4578ca0f71e67046b8e91d5950551143a4a58f72465a84c8c92d22b4d10b5294294578f72a42d46d4a956d2d04e9766547b832d733cc548a50a5574ad8b520e4b8a58a594a6ac579612b22ccda95f2fe5ccab93b0b556ca496920e758ae95b24652cca84e9472ae549691ae4a86b8bb0d72b251c53d6940c4b8f72961032e22d4a91ee748d12925742e2969e62ba7a8eb20eb28c585baaeaa8588a78c32744f97b15e1d6418b31ee2ea594c78a513e3d8658659ce9d84aa8e1674ec29cf728e1fcc594f2ec3dccf0a91766b8aa8aa9965a435c6f35e35666d230bb2cc48cb99d61d652848c61ae6304588bb0b66bcc78bab0657547065a46c585d98d4ed0349d6f))
(br 78
(br 169
(k 8 23 0x32a5644aa660e91d5750b32a43287496a2567a81d42d58105a6e4548e908a33d33524c494707f2462dc448b7a560fe33d951492d419eba9d24ec6549f52c2ea59c508e908a744919812b26c4ca8ea34454a5a0931594b46789696e654f5286284dc8c085a224bc92336263415e4488a15a548b51d2d684cd792ae4ec969b10aa1843a8549ae1c4488d316a3d4c69ae59ce09bd35a5e47390b1d652c5a9571322cc698cf524959430cb2ea3ac818b519534ce9294312604bc8d15d41acaaa662964cc68b2a6b4959920b88c14cc4cca93a45a9471ea2546892d175625b5)
(br 183
(k 9 32 0xca8e91925b4c495906a3cc9d95b1ea152a583ccf52b6324a59a235a2a86e4a919449c451830b9a8e6dcbfaea34ca59072da56d491815943a45b56525e56c64a5627617535c748b724641c6994a56ca58d1256c6854b620da55ca78c3126564a38939a22b2524a38e92be53c839b15943457b127294978d32b652d6904ec6a56501d295271d241cad8455242dd4b36a6549196a1d2524549692b635c5a96113e3d4b2ae214740c30d2b2763cc9186b9b65646584903493620cba8cb1b41b4890b70d4648a5032d0319e2dcbb9692561ae49973594ad92305a524a90a50a48624c8a48da052b52b29522caac8710aa5986a4a90751b595149192508548d729274835c5db52654ad8f3162634c086b9121d43483299e48c69895ad22d274855312324a488a29235c748f532a5a84c9a296811215234a4e24c8389b256304618d32b628595081a4e3a94b1664a840d2716641c6b9a90d260c6092b0b3206549b11d25c4adaaa0db0b76542b5a92feb68b3362328c12a47a9d90b7754565c10aa1c4ba86b8ad1e670422af2284689550958d63a8ac8c59672e6548661520db2a46b2ea2485d4195652a44102bc896543a92a0a95e4b10950b088d194a91a42ea604da8a12ce40c759232b6549955c45a86b8a92ee6dcb89c5352184bc98117159cad92b15a5640d6b997106b62c8392b12b124bf959152b28c1175254254a152433c659732fe25c8395914a36c1b632ca920e2d4d70cb4ac294b896e062698b2a921b4e90358ea2a4798d132533)
(k 8 28 0x16a5c47a9491a21144682e256da935a55d7b122304de8d129261cbc9755944a995044d2d1d251c60995594488550da2243a8d112a2d4ba8c9292624919791ea5a54b2aa16532a6343d8b116e6d463496ad24ac35da9069254c48a12a422c751863042a555122344122509920d4b7a6b92b2fe6d4968c92d2d68549d22d415ec686b99e3246357f1d26f4ab9772be284b392b3726a4c4a920692eaa49ea938608525751662925b8ea34422959112294aa8951790a53523049591336662ccab620cac68d12461964a8c9069554a91751521755244b84529449057cb764c7496731667c368c31421c4249570ea30444b52b29b32466c4c68d12925652d0910911a4b50693d533)))
(k 8 31 0x1712663cc859071333ac7ba92302608b520609759cb99912bea59b132a362c48c596716e40c96b8244c2ed2309934575099a92304cd98909f3ac89aae20e33d3b0d16b43255d06045a9032da4ec898ea48ccaaea6c4229ad372575d50245491322852d14a6e4bc8358c34cc3cc9995e3668182852d55c6255d0cf2d4f505785998250cf517e2d469a5602ed335e4969732ba50c9594a35ca90b316240cab86492b2944f92d16a42ce90498bf87b1e6bca66574ab92a02d5494b4f52f22944b5231a2704b69bd15d634266b0952254d893b5643ac578f71a65bc7a9031892ea9687aaae3444ab6a2f2246c48bc9522662bc4f8a93a46893b0c156555)))))))
(br 137
(k 8 28 0x6488931a2c452b0656c33a0a142c6d324d99032462c43298d2b6114674a52da2eab8aa60ea368c920634c6d8d73023484938a654ac98d0ca214528992da2249d01693a174d10ac90b1b532a479612da274b4aa65a84e8329a2b2852a662667481aeb09765cc9f8971622a65f8a99ee324818c11960e6998db05b81a4ad1272ec9d17e52c5a95314a2c444923192734dbac2264cf38a13a35c9983985646527474aca2cac89231821745a84498915aa9aea548b88ba8b53dc3ddb505999e2ae7baca1d235cb48c91821d421cb558435eb28b29ee3684e88918232c479033d4c582a49d0bb1422945a8d71d41d55b1612b6b285fa565b50b030d595943dcf5344c7069ae62a422433c2cd331ee5483f2941aeb9b6a11e369890aa067976548b313634c2a9892dc1ee379a209d3dc4ca4630cd5)
(k 9 30 0xa982de56d4940cab97f2c218e1d50b10b39c918b321c5bd2f0bb6d456ca39e6206678529c94cc9788f35cc58cb2e22846898112e2bc488ad16e3cc5d94736a674b69950da31cc494536c28e4e9330b227c648893dc3ccbf033d992d24796210b18e28a142639ee2b46d9ea112b691b322112b097115b0db6b49d0a2a165bcad8a29a24c8664b88c9515470f713a21cb097136a2da3a94b1b6428da84e8a115a5156919d5c43456d17e2e2224b13221ee8db2a6342b44c98d04d6d41c8c68921d4c48da8b25a8b68649ea528274a1169132132758e7186b394b31a35c599aa132b2836aa28c93522d4b8b0258c6a9951ab594c686117652cb69614cc35c42c5f8af16e32cdb29619336d472fe216c486396a126738a3a3613a798cc8f321635cb196d16136ca5a661ce2ecd505d885594294c71422365a8b39aa7b82087d324a909d13309f3dc5a4d73546490b1b6a4a5609b1031814cc8d94b2d223ca98759ee3a827e3aa663dc6487d1b619455152ba8852b613a31d650f7114449951621663686b8f713e2dcac96928e66c658c333ce9)))))))⟩

theorem closed0 : ClosedState 0 238 (0x8c0140014000000000000000000000000000, 0x50150b1028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x50880040014000000000000000000000000000, 0x50151b1028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x1000880040014000000000000000000000000000, 0x150151b1028000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x880040014000000000000000000000000000, 0x1010150151b1028000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x1000080040014000000000000000000000000000, 0x158150b1028000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x10000080040014000000000000000000000000000, 0x10158150b1028000000000000000000000000000) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, true), (138, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, true), (150, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, false), (148, false), (156, false), (164, false)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, true), (148, false), (156, false), (160, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4.result
