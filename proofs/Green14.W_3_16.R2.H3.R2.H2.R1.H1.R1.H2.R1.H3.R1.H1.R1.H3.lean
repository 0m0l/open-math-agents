import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 3 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3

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
    ClosedState 0 238 (0x20010040014000200000000000000000000000, 0x8008671b5028000000000000000000000000000) ∧
    ClosedState 0 238 (0x8040014000000000000000000000000000, 0x1458f50b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x40014000000000000000000000000000, 0x5afd0b1028000000000000000000000000000) :=
  ⟨(br 115
(br 148
(k 8 26 0x2fc2151718e15a3042c99a17e1a89794217b5dc5254f3022844296315629e63a96334af94917e2bc4d98f2fe5b4b19392ae53c97acad284085098e174a688b08b3349994715e1165f85593327c5759d6545753d056a2e304d72622c65094f156668b91361c44e86686b30c3345d0c70b294240a5e1145949796326253cdaa8608b334c88ab0e2274a1a9a2cac28af8508fe4e497a7a21e538a884da365f858d2f35cb512f03f45c4f88b15e53c2e98526622e5f96607535a234b98c90b56d55d0b5534be94b154304a88cd3220cd27ca88a721e4082f8cd0a721c8b0ba2ac57858ccd284334608b92862ac4e8af8be2bd1b14330e334ce9631125444e98e2be4c48ba7a15e6b81bd172cc45ca19311d631c5983e9722acbf4d415f46d854842d45fa461122cc4d8b92a21829189192611a5791b1561171ac8d92326650c9d08922e2fcc715d1729086389f43cd5)
(k 9 27 0x10e2fcaa8cd524368d716654c43d0525e2fe1665f92f0b953c2fcc919a9a8599055345a4635494c44bc5f8ab4e42e48794d236818908908d529c668b50cd4e43548b0af0c753d2315f46c4842a98629e2cc6192352c1863acc704e98eaa94b2be0c730d2318b18c1bc6103b26a538538368a52e4af94b18e5a4448530c235cc59aa1125595314f3165a91b4bc4bca798143d51046cae8a72e64584f8aa8c116a35d2115a3492f081156818a198e33acc96d11b5344142d55533a35d6119a26a50ad22baa8896a6214e2c8978c7063aba908c5a9a29e4849d12f5ac60d6110318e82861c829168da922429186092f28630c29c90927292a78af0a89aa4f8aaa9607d50cbf06d35c9884c52f28446c53a0a5c88d82798e10a4d4c32c22fc4f861a9611631ccd14e64a8e19d27427c67cbf09d414a382fc49354c187f12721e5794f524354508b21aa1cc354bf22421e8290213e55887a0615e8d841549147355210690bf224a896313a43ca7ac23221aab28469172fc2fc40c89156304568af14e2346b13a30c508c89ae4c4b906095129e50c43d1b52446d21206584cd0a117229c2e54b13a6bc909030b92ccc94cc102a99392aa30c2fda70c112d0d52fc116a4aa62757709f1bcb68bf8fe1ae50c5cb021aa3525c95e8b89cb1e1251714e20c4994309d4e4b68cab4e316b18bb91635c658c3a9a3529996b57c62c8ba5e30258cb68a70fe22c61861861b16978af40c554509560a757cae92f19a2dc3a8b50d25542e5810b92be2342c98325e5acb698e22c50d170495dc45c8910335db5103177724c089a8de22c6196b2ba049177525c945cb8ac216a5fd230a4aae1165f92f46c2d45390312122c5dd490a15b4a1a8e07115e17460a2e0eaaa98f11757445d5f28e4bc45ca709d30c27d653242d430cb94c53d))
(br 117
(k 9 26 0xdb2666d89996e52c829551464e8999aa1b69792d14b54c27453c895444bd391922cc5f827d272e454c519772ae484618832862cd290b74f42a62b4518832aa27461a5e24c919a31b6040a4e5b9392c65455b27a2baab90e1862526d95e16549c4f93d40c56c2429393a2fc398872c63543553d344155272a885c986274448c92d2524cc8d1053cb68de09f08cc354455cd161c5b4da8528b510626d515742bea799513652c2d22485a9492965289b575290b190226c5f95527a55c1f9390af8a119c3b89b322ae8c320a2a2a5aca979811965344992d14e6385b84f9860a130caf8d111a1863f85310e24c0de4e90630ea78a51232ba4d84d8a52fc54427c6720a52c3f92d12357c30d7f0a62fca706f0a1344cb31c30cc126616e3546884fa4233430e5394f0fe54c669822fc648d98c32762dca995d31d270c310616c918bf2bd4712913d16e13c3392d1ac5685312d26c27d5f09b53cad84f8c31263047f1b609f4146d92f1dc57caf0b71963783590604fa5256c9695f29ea58a79062526d8cd0a54f4a703fa7a36c4094f2529183444d93e57c658a72523345c939106304578db0de998aa89698727c3796325253cc714b2d20b496a48c495749386da6616a0c9b12762469c83b94a13aaa9470af00d274979553628286da5a3929e84a4b4ac6668539225084bd4920a4e49693b29e5544b4af9391924a466a7a36c3049987f2aa624c196927258c9696531e57c9494f52c24c4f46f29e32c96953276638a78af19a4bd5b2cd17)
(br 129
(k 8 27 0x1614d45c98508e484a710f25eaa9232362ac6a8b52621dc668a79552760a72e42495f2c25b5b52620a360ca18528b316d08cb34d4a12aa62c4fa9e26d2f1692aa08cafac636a43aa211b1259f02493a688689b53344c42496a33e93853d832aa4e54d02b8832be6245296551d8131c2745395e64429c98a0a28e31c46c6390e4e43d9960a88874bc284c32aa2725a85452f1869d8978d116a5544fb122729898e18ca68aab0222c65a7a05c8d12bd2f14730cd397724257c29c7d2ae11c458b50ee69857d2127a4155b049c98b062ac5a8d52ae2bcc31274149088927a24ca3a6614a26c5093b16658ca68c71aa11257c43a7a4cc2ee4ed472e690824d5f28c24261b1e4e457c378c32ca16d4f13b49c4849991b2bc0c32e46396f112624b494f266a888733e2bca495f43cd7)
(br 135
(k 9 39 0x1332724144d95f2de594ad86bb22354a795714229caa812945c2baa64cca19ae48c8b15b20436845a7614956cb70b6a529782843e8812763b99a2522a69796527c2629992927427c9793b54429c29d510ba53427ccd15e4ccc315131c29ca31920c35445087d19a2522dea883b8c753cc092704507535cc595d644a69892d22a296957050a6631d3916d4bd6501dd4f3166145f8912aeb292d6544e409d1f46b15a5cc43b3a35c34c39aba62c9783e9330fe24c50891106618c0a360a130cc74d41d4575332ae8b8948a494d2ba14f28444850aba6746092f5458522e1d49989d06ba6a1d43e98d1024b4b895d644550579854a44e86b9021555b0c315a98899b3a4c4a6873362604c29712a2154ae82a63ba9253c2a94d2a248c398f60e41484eb1235c7d0ba17c3f88507d28c27c30a2493b4a43a86909d2a2179890fe29a0c9273625092d27209249cad887236488ad8e20e20d24e8912b4498c7098a9a4b4228930e2274830912fcb51312a62fc578a11822928d98b1ae31d0504193a54c2a29c96aaa9b623656c56c4396e29c648bf1052e4518d518e688275170d31a2284b713333464866a5248ca898318e28ccb08314217cbb88d18649c4888922e3246893313e3054b)
(k 9 33 0x50cb5284810fa1fc568610b23044482ae50a52252418a7912534b717e24c4389111a5dc64851a660e627a126b79630e6a793d1725dc4d88d14a1ad2935c4ec57d4f20c4ec9d04694a24458ca713616e4e9470b720c8715f54c274afa5e14e16e43a962c64a48b03788da7a6b846a5e20ca589b13a608598afa5e6a8c90a733435c22cb9166414aa8b525a54c6a86a936252528a72fd1706b94b4bc5f93519221d510a79171172521bd2f36cb987f2fe3245c8ab28e22cc302de6d8fe50c50d2f05b9ae4ec5088d9554bcafa7a11c4157f09b27a5f82ccd70de9988d93351c2fc9c9291822e45a8871664ec4d89d14e30c668d51dc4f42e4bf22d170be6986a90532c27453c5fa5291837a72524b492f0e6266af8bf0932e45bd550c92924e44e4b31722c6978451169a8d78d72b65dc2154f19a4f446a5212f1dc5f92d2aa1cc6b8b62be4148daa62be414a51aa17e4da2e0532866d94e04896617e8d95336c45c73094a3615c9d95357c4d85994e2e46a88b55c1bd5111b51c46ccb08d11c5588303b91b1264a459a2e334438a708d2945c95b2a251c6a8ab34c46c359862b69195e25e9082762bc8d93a2dc96a2e16464864a661023992327254c5f8ab34446c35c0de5087f0e652c43a2e22e4489315629cb693b2626d8a7b021429188b19603394222c6591b2fe2744d8a72ae20d171565cc9894b30248c909634f45bd470be16651c978830ce29c558a319648cbf0d7544a698e2924cc2b8c316e29c5096f1021332be20cc2a92292aa93b0e6574968d72961fc22ea490250c9894d2722fca99b6334a38c724228c5585f1969389f))))),
(br 148
(br 131
(br 109
(br 97
(k 9 26 0xcb85a82b97951432c5155353c5b5952c625e38895a72b795916b29e9d8b78e60c3ade16c519592c632d4932e58527014693a6a23c288550d61cc4a8cb2e65096d15329e6dcd2a7607619cb79592da55c65a724fc4e52b60c2dc4a8a4b2208a348790820a6255612561c4324a11af2048502c90a2549a86f28e0e64782a92e32cb28871470e623c75043524a116a214a30b511e6985cc51c65ade4ac9d9461a46748511625c9d0a3af2d784286f08613c5948727609c9ae51a560ea33810ca35245e49f19b10ad784396a22c6995a06baa625d6f0696049585a8fa27cc108f12e5f92613b60c51d1b32e5b42152b0cb1ac60c731455bd8b09a99616aab93b28e9182dc29e9d91e514bc8d211e2d4534950b789d926a78b7a461bc8d8518fa4ad3528412a4e9962fcb1046c2533634c958750a21f4a116f042a4e1cc8d92f54cb989f06d1accb8b9a8e142bd8289622a6b596312748c46ccb1954ac9d17eb38a789c92b0572dc4e8d713e50839a9214561c39a7615a2c4519162ca35cce9612ce604b983c96e55ca488b1491ac2489f5741a45b9730b61643e8d70f22729d8a318423648c9d32c13b2dc9d2e608a8d96d2ca4b8b299516e564b696109d5243083c8d66386b92b2ae1ccb387d29225cb286d0b20f44a8711023285689d3242541d4ad162654cd0932fd01)
(k 9 23 0x4eaca568409822dc3d83493934c3dd3f08f1d24282153f60c2b450ad62ba2ca748a94ec2b49519d27c588adaf617360d351bb35a3dcca8b12c260cbd9a72be5ac4fac61622dd2309713e6247bace0cb2b4319ae2ca27c3dcb110a1622154d11b1062a456ca3163304a382ba9a0cc5889f14926a668b29965b8589261961a43da4609f54cc90cf0a51232fc284f70ea10c46ca319233cc704a98e10c972ae30a33c19e528c91429d8509ae3029a867aae0cf214bf07b32c2dc63a0254832d3533449aba13b196528870fe1dcb28274a395d5242953b1965b89303c952224d699e0f70bf33cb59012a44503dca55742186312e32c499651126483495d12a24cca8ea334254c106b952304652f2b68fa09f32c2764e8cb0f628415a2b85b93a284549ae1965895713548c4eca99234042a66b9263dd4f0272a7aa65b89334c294b299e09f2144a97e17e1a65287b1d233c498c131c2dc4e8c10a49065489316228407ccb11b15b2dc7319f29eb18508b113e9d84e8c131c1fcada4eb59162f25942c634c8d84194a428c58ee2b44dc9514928c9aaa60ee6b89383046986b9021a4298ee27c184348e6a48972724e92304599e60c568c713625cb18830e63a491a7615715733cc28ee588348812762c42c85b93b4d44288b2ba2a44b89f18e334a103e95727628455c74a4e25c770f22c4304638d31a42685919a2fc4295d1d435c5e42dd4f08746c25cd71364ac830850eec589d97928c62cd316748c2c619a4faa60ae5189aa462744b863a364ec6b9427b8ab95b13705fa92329d2574519831836543f9391535b49a8bc95b33ea38a48a933e9f82f89d0e66785e55327e594a692b09551c9a8b146c58c3d8c72841ec6989b1ee1a4409470ae1fc2849f0adaf21fcb994758c204530c71d28d8a310e2b45895753c0c21a4e90f24dc5889f27e29e9a9821822853b24cb5))
(br 99
(k 9 32 0x9d92f26a3545294e1d45b953136e0861a024dcad94f11648ca111233cac89315129254c9b94f079192584ad9ab18248cc788926e64461ccd11e54c1aa97935246514478a92753b010d3b1f493116ce97917e3dc0c32d25853b1962fca49372b64bca688d2da24e4acadaca334ca96327e3e85384d4b0a7626a9196308d704a699527e4dc97b0626c2144a99a22c7b94225616330c2999129a4fca28cd25e524a113633cb693729e1ecbc845ab6a986189d049895b3a2749388513661821a5e654a10f65e49b95b1163585c94a02153b6749396f28a6ac9f96319a6195b2a65e49789f0ee6648f28c112a696f13548cd59272b64fc2ca9595b54c7b8cf29e5256702742544ed3529ec189fb2a524a310622c6a9450d25ac4d9864bcb395b2022247b8bf14a2bc549ae25e59c9196a29e7483e87baf21ee2ba9d9832ca23c5794608b28ca11496bc4ed9f13f64467d6b1ae0b9093304a33a41812c65b49d946c19861265f830c9d9364d49f8e913a33cb5061a02b384d52332d1b0acab660c2d454c4589d3a45f99f1ae9592f0af1bc4d8632ce06b59cac97911e1ccae9811164fcc190130c2fc958f74dc3a4978f61d22dd1b049a5644822cf70b72ba5f4ac96532a4dca293f0c62042288d3a4b39830dea78bc99e09d2d461a462b64aca716732cd3)
(br 149
(k 8 32 0xcd17e0c313a304999ce09532ca987b14a1dc9188b2b61fc448a91365786197eb385496e16214e6689d1822e46a8c916e60c448770fe27c30c8b62c5752f1263dc2a65f89f10e4bc5a83e96e518539230578d66192f19624cd309a96224c338850b392a698cb07329c2c4d50c34ec34c7716728c19657b0612a4087399a2467b87b95d2ce4ec579721aa39d2f192146548266699ee1b43787d1865949d8771ce32c4d96e1624f9420b793a2bc399812c60f46084f09332cc79461145a8d514a1a42d8670de1fc5791b1ce21d83254b592f0c3292594499571966043f9a608b09530c9c8a530628c932fc3b81465c96526a59cc796f1aa274608b554c978c915e1f4f71526b812a2bcb72ca15c22c5ba922341165ba6616e36845902114298a48de0a12ca5cc57aa6ae845a4629a979a61f44f91b1ce4ece9)
(k 9 28 0x17e31239d4913e5ec4fd670e76d459c8332a5489f926354b28a718634c09d9ce61b161dc5f861a9224c2545f9ae60c35cd306b9862c84cc6b92a50839d951a6a786187714f62c5f8a911b63c30d8509b5fc34c618bf22d2313b23660ca78d323cac9ce53cc795f28e48cb28692ae1dc4996b09533cc18a10c335c30d4905b19263c3b9233348dae627ebc89d93e24652467867a661a64599b0a135c34cf70274c346c3f90107b33ce72ca27d670e729213f4ec2751b0d724c57850866a9e7392a0918f660d8b0c346d6711b2c4b289f28d3526e1591ac1bd6729e2843e8bf1624e43189f95d29a1ae07396b52467a66bca8a28429d832f612a46d950b1292528999aa1ceb3952182274c31a648c29ab38a70bca9e2ce588a515a5744fc5328aac8b3b060ca498d714214e1ccb394608a6689997e1ce4ec3da9219e2ceaea361469b853cbd89db3ac185196916f13f694dda665742d94d30663cbdab21ab5841a99148c35c590d75244ccd30b146c46cbf02bcc329e2c4ab8d727491891b1e2666784e8f634c1a54d59c27249cb115229cc88538e728ca105294e66851a6e4a814a1e567564bc8bf29a2cea48a11332ce5895f19a2d29f95728e1ab12c9d93f60c318ac92619e24c9d9452be49c459460fa2769f9511792bc4589d1423049396b53c9b93e9a99606b86b8a118655c2c49309b2bcd309b28cc18564d74ec116cc93b2ae73a6a26a4ecc18f71d29f84da6e4a95b2da09a946548d31860d314930c7ba6ab395d1810fa614b98b5152c193f05a9675255b07b946b687ba9e3a51b2ca27d53))))
(br 128
(br 109
(br 155
(k 7 24 0x5089d19a2bc568c91622ec254152b28fa4785d8b71ac1f4d705a1743a43e8af33a146588ea0fa2c455031c9b0ee25c66aca1d45789d15a228218ca2f21f4548c205498e2ec7d14f3246783e9622b457a6a34c24d33074aca18e2c4955f4324429356145f84fcad8a92d20fad798b53c2c49333a5f4ab8af276614a5)
(br 97
(k 8 26 0x2dca987b0fa9584a98e5844994b0c22ec4595728e53c3f8a312e15a1162044b8b70fa658952740d62ec6396e41811434ca4a6a1e43a85d95e1fc6ad5713b3244d5950af292a283480bc552848b0af1c46bd6509d32d4f23c58435e254b493b08a46c2f2da55cb28254369490f2509652da55c41a8a1d54f095104d71610ab93b0da604a487123cd79532ca17d4f0c220c2c8569921531ac418b70fa95832c4993a6b85d90232a9232ca696d332614289690c22044a92b09a6545095d2ca0790c219c4587d11e3a9461fc4f8930a12b46993615e2dc46c8f0ad32c4b8a334a6542c8550f21f42bc9d9491364a865b526682dc4792b4d4ab8ad03a08f4d4a28ce256b386693614f15a4788a1364b8478b21b4274952c40ca578952921841e4931ae324bf)
(k 9 30 0xee1a610a51ab659c59c832f62ceb197313f46c25c2c48f42c4ac750b7254284699362b613a859ae2c69a85d89aace56c7489548c5949aa7627e4ec31ccb0c716e10ce48750fe27c4e95716532d4f0a79964b85b9463024a8cf0b29526689309d12b0cb53c748fe61c9789519e5885493f13a25c398771464bc499ae2ca2dc979472761943a8c91621522c4a50a92742185529aad87b8a12762746b88d8552ce5344e90a29eca95b25e5d8fa12b2a416e214ae99305a114578d32fa2543ab4a2b6a28858ae6b41f49f0b595a584508b194a2a4498d3163194a29af2feb28d7aa62a6714ab92b1a62b43ddaf4d54f5245f82a46baa61d2525650cb27c5150b16213f54ca68c756c1269fb0614b5cc7b1572964fc57ace19231ca31a619655c1123063583d9d234c850af254588594b11923682ed651f55b1634d4254d70b117e59c638ea1365082c4cb154ac8b98bea8a10a1ed630ea34c6b8955255d09f9532c6548bb3022a6ab9390692a642d5b2f61af32ac2aba2b651d7915b27eb39235b41525f9571232ec7b84f93625c498589062f25b8478bf34c5245b9531624e44d53b2e625c498832742dc950bf1762545b98e0832ec7d0572ae1dc438830fe0b4348d326a2b42ec551261ec5894215a55c588931064ec5d8af2941ec428690b148c9a96509d20c31ca313e65854c24ca52ec28ca91962c65783d8692843a8950af3241765cd453065743a8952c652d0b17e6ba9e458a492f13e528bc95913e2a845b02574569762a4329350f619c3a96312a51c698f709f052b4a25cae97d28e58c6987b13ea496e12b1dcc90b719a5898f09712a2c45b8a92fc1623b86ba5e27caf13529e67cb189aa8e6ccb69672b642c0724b97f2b62bc3b88b28ea28d732c5242fca993e42c514cb0bb66c9790a0a535ca9a760950de66c4b9ae2944992b2162a43d8ad16215e648cb13e3346985087d51c334f726d33)))
(br 99
(k 8 28 0x51c9193509d112654b49350e9574548e714614c2f89f54c418a912a26cb19af15e0832ec2ec9b27e5b92f14b48cf74ac52c749961760d6a5959146618574a789f39caf88b15e1426591b59c3dca48a518656c8f09f16a5f85794529c46ccf14925e6b897a6e0b74ac3d87493646c2546128a354c195915b59c9b8d71491265f85aa46136518748d71461ee5086122c59cac95b17e35c679372bc2d4478de2242d43a4b726e2725791b274284a709194e659a615d58cd591b13a48c5195330e56c525370a12d435cbb1674fc16aa48d734c29cc305496a5f8524a732c684a492f16a958a292b39d0b)
(br 149
(k 9 26 0x9d15e4cc2e8872c64d4c196724652c5a8ad0f20b526cc314e2661646196327e214a495d10228a74996738a325e3345f82dcb12d22044686f13662c5192321621c07f2d45b99513a53422d4510e2a69b9d2142668418bf2da21c9a9911642dd9d27c64474b3e1841165ba6630c4d4ae8c329c5ac2665a8999168585aa462bc8d8379962fcbb89988b54c29cc359cd3069a1648cc192f2961f4648b394b13e4cc5f97616e34c812362fe2bc4d94d1811f4408931424ec6a8530f65aca490b1464bc538bf30c668d60610de22c3a4b51860321cc339691165893534cc194b25e0c32bc5ac9f59c27ca30b73542dd1b0a49a68586197e0a687a6986aa16524a58cd17e538748e726c2d47d25416442858a6a11a3287397662c5688110e2dc97893146334528af236254358b52a42da918ad16e21c28c9f29220459cd32661a64a85f8691ce53c2d45d8ee4cc528af3a412a7483e93e2942ecd51ce2bc5392609322c2ec9f0d52dc5287d0de1ecc19770d348c3546b09f2b4978e715e50854c54c8b1262fc4ed231465d87f25e1bca78ad2666483b84997e8d8538214c9574418a50bb48c738b3a9e4bc5a87f12a4cc2dd1b1265489d85d93e1eca79332362a45792f1ce1f45b93616e16a9d8bb0fa2bc5f923334f7)
(k 9 33 0x7b82848b0d529c3986b2ce33c29c5fa6e6989b2961794cc9d8a12ae60c3993716a54c9c97316e2bc32caf9332ca216a489bae6116a98a99362b223ca286f16e3985b8b54ec32c9b8bf4e4d31373dc3dc14e508a991e16a2ed370de26e4cd670bf1ccd313b32433cb392712e1f45f9969a87b93f52c9f12729e52432cbb16a42c4d9632a623c5792339c2fcd723656c52c29d4b17655c9397713e28cc913a54ca398729e4cc35d0b1ce2669785188d99e5a89995e1ae5b85b92aa499109da9e588a5b0633421433c5ba367b81922ae29d6b14623ca79164d49985196e5dc4f94725e19ec38469333dc57a925f8b685e50b2ceb19831635cc1f53b2a624c42cb515e23c508b70cb25e4ec499ae4d42fcc586d12a21c9a8b515e54c5ba9e1ae4ed3307f21626a215331ae5244386525e2bc5b89516a738f74fc33c23ca5a6a1965f8bb11b3dc509532b6918294f72a62d44395b12a19c3c8b12ce334b18bf27e4cd372a4082194d72b25ec54c7913621c4cca497e2ec678b3a4613a59ce70692c46ac67a9632cc3))))
(br 149
(br 107
(br 109
(k 9 25 0x1262ec1ec9d1121d44386910225424d0b16e07a0a32ec9d893294328a91963242a8950932fc0e23a9820b7284548e618129e6146089d292a993b196595351f4176348c902ec7d1262b95f1491a55309d0ae658658de1762925688a2542ecc984e8bb0ce57c5295a8583f82b94646cafb362fc0ca28cda9a90aa1a48117e1466489516e2a69a982057126a986f12a0a63b95e9985093904eada4cc13a408e621cbb07b58cc084307318c59413a1812049a87f1f4a110e5d8c98c21e4a31520760c49b0a325458c4d0a33040fa4ea76061142519333dc14cc717e1822ec6383f9428589c95e5a83687d1022ecab94d08a1ac328b506f0930fa3d8670d2126438730d62e62ec27ade1269c849aae4e81f4930932ec978790c62d435a760612745189a86f13c228810ca514c095d26c3c92658ca48ad0ea4ec8d8630d64bcab86f1361a4438b52542747f09d0bb24c50a1613a0bb5b4a793b2c64fc4383d28a1544a9425b80da509461c48d92f27655c408450d61943c87d0fe42cc905aade6043f9351761c412a9a94524cc102b92a5942287b0ca2dc9a8338278fe5145085b8e64e9962fcc3)
(br 99
(k 8 32 0x4997d16a4d4c31526ec5d8298c30a74bd6b0d510ec989b8c3176274548b51aa54c0b98306f4bd3b0bb0fc27430c5f9263d8b593f24ca988b09e1e4a134226c2289503993911a0aca99421f44dae62ca4e8f711230430d490570d60acc889b09e3a53b17e12a978af9a135452c4e8f62a45281849314a2fc4d8b91524bc539765181f453c6f4ec4587b16c0532ecf718258c3983f12a2fc338a32ce2d4af843a5e26c771490812d42b87b07b4ec2e46d2be08d34d2f306276524c30a51525fa1618625ea4a360b534caf09314e42ccb)
(k 9 31 0x16a2ec30e5d96e1342d95f13a176a786f0a142c26c690bb4cc1825d90b39c2d446c34c398750e221c2b986234a109d2b42dc770fe294524891ee16a8587b97e2a44bcc104f14e3542d993302224858a90e67392a1761a69784e92f30d3b0a90a92dcaf05498230ca582042b87309d6745f8c104318413ab98fa102a48b5b022245492a63c438f714a174a30409863544e8650e6524448ad1366bc2e8bf2dc2986f0c13a42fc771922e45783b9764985186aca8a9626d330961ec6086f07f01c43c8725195724c4685398206128cd509314e6cc2586911a5084e8f62dc379860feb58255a14ec4ec6305196f2546aace16e4ec5d2161dc1bce91a62bc5d99627209d2dc508ad14a14aae87393b2fa1bcb50691ce438a99725d8a30751421726a84516a61809d30ca311a5ac6a91b10e39c39b062d46092a2c8cb0d22845c87309e63c3b8a5136524578b59762245a85d9ce1bc3c887236cf830ab2933302294294a1146748a289232455cb926a2d44a9690f23548d8c36445480515dc6095f29e738a11aa1e4c30ad07a2ec159262943a55d0caaee2ed3308daba53c3c8951922e42ec9d2242eca90951122b46549d1d23045d9962a6324438b717213c5291b1a113a1fc5c94216cc78a911251851953153604b191b2d54b03984d4648cb274359864cce70a128cc784ead61dc578a559c4cc60d5f11a2bccd98f16a2e44d96b27659c4394e04e96e15c614408660ae5284502b23416ec28de748870a119c1849d946126cd8b5b3e30c539a616e2bc6197e1530af15317d7717253c3f867146146d38570a921c2e53324c5386f12a26c6491b16a7b85dd450eeb588d0ea13ca786f0ae5acd08691ce57cb99b154cae8753a42858314f1f4294b50934ec2ca49a662ae548d52ce29c24c872ec649630bb26c2e405c248a713a304408692ec299a614e338951861762a4bf42c8b)))
(br 116
(k 9 28 0xbf04e89b14259c4389f2be10a859230b74ec274c7195154d315e0930e6648cb29a58c468b715e2c4e722c054db063aba18e6992a0544db2a6ae8d32ec4e8b919a5282be6585b8ad1452c42f89b34c8b0d327c254db0c90fa2e44506d8458a32ec588ad0bb34d652723a831c8b0fe3344a89baca2b4850a307d2dca515e03d0ae3b8bb04a9b69198309524c2549b2ca1a60ae26c5c96e32824c69aca5dcc195f2464e4750c7196324c1893172428919ce2946f03b8fa304568b110e2e43088b1368586d8a9a9228c668af18e5fa9e0de2ca514ae84ea925dc418698bb204b70b724cb385b9ce0ad60453c408d3594ae8a32ce2144a89b14a4586997e17e85a6617e29e192192498e717e4584596e28c979761450eea98b111a1d4b197d14a52c97a3620c4ec22cbb26c31c418a51364088d92a0bf27626cbb13a3346088142c29417e5d9162dc9f11b4cc0bb1dc3a88d0ce1fc514bf22cb28a510231c9d85148b266204438a512a5946f0bf2dc4ccab90626c2dc2b4bf27c62d2325e699ee2dc498a13324fc579512ae13e399a66542c9330f722ca582ca722cab0885a9a136668638639512aea484588a4ccbb09f0930c127cd317631cbf0571ee518858858b927cc588726654cad8ab97e18e3d863abe13e9784f95e0bf3dc5789b1462b43096e0a99a62fc9f16e1f45794aae82c48589f2ba6545352f0b7322214a484e54d6145696f54cd30d329a608699464a89da4611613a4d85f15a1acc786324658cca98b2662bc6089539c18eb18d346c12627c979830e648c2c98e1fc859671462dc274bb0e22c424c5d89d146b98a48bb13a28c450bf2c6ab863863aba50824cbf2bc26e274bb4ec524c086910a48c9793b0735f49515d14f55c5192f15d61c664590b1aba2bd6709f1264a8c094953421cc0b0a2fa9d8b187f03b2744396e29a5748d98e6983b8a68c716e0f54936a2bcc136cb5)
(br 80
(br 123
(k 9 23 0x42c5d87b0bb42c8b07d28d5d0fe0d64f895085976a785c87734c22c4fb161a64bc8589514a27c830a78c7324e70bb2b421cb10739925786990b35466869a6624613e5d8d32dc0b19065b8a50f61c45185d962ae87f0a921c568af07d1766482465d8c71463e8aeada2b4578be07d3242ca379762dd4f133514699b6073246638a31522461d4529762b43f9451722bc69831cbb22c379360931a627c5d9772761765b8a359412475d5126ce983face1762ca2dcc711648c5c8a30ba548af1aa2542fe704bba92604a99670a912aca8b914a0aba7e2545c9516556d13f3545b5235746bc34c298ee28c5c9532967043f8e08a315e106698c19b659c588428feae8085952558518505d96f19a2a457b02c394b29e25434c7f1535dc5251b2761a651a6a18514c348790ce1fc919330770fe5191b07f2a44e89508722c34cb70d3354578669ce2e58b2d419b32a4f89d1162345d88719d4bc5c9a62a427cc70931a61525ba4629212627cc731620c5aa1618e34d6710b53c998af09339ca7)
(k 9 34 0x10b0b505894e6752f27c2164f92f59c1cc6a88d10642c6b29c2b8b72924ec418892ee17cc09352461dc4398e32a33a2dc4398e6acd788d14c4d85a92618e59ca309513a29c4495e2b45c82142043d29c4e85726a48c5b8b11266180ce5a8af23628c5c8c759d4f04f8a359d33029aaf96a4cca988d0a730c9785394a20c9f33414530c9f93719224c5887b1361fd0b106186998ad2922bc5b83732c126639491064cc448c914a2c45687f1bc10e42c6189d192b38af306458518c72923e8668b725e1f44591b15e5d81a8d52a4a5825e5a99a2c46584cc8925e578a7aae13628c299a625ec58548b51f424c3b8fe0f62bc35976176618a687313b13b0312d41554f1dc6051b06e29e4197612c1cd6315d2245794507d13753c6f0d99769982d46b2a42ec2c48315e27c519860d24bc1e83710220c3a87926c2a43e8998618fa4e9965b86584fa6615a2bccd06e15e5d84e9a613e61ace18634c8d8a31523243789d0fa1865b90e16f42ca48b715e4e45489508d976c085db5e2ce4e82149d0e620c3bac617630d9d04e8d61dcaea760b71ad450d309d20c4d8a30bb59c2f89f53c2dc3485f1522bc4f9450aa26c4191221630c519260fa274cb31cdb0cea9614e428bb0de22c42cc28aa06b2ec5b96a18e3a8659621626a88590e19631c950c70c72ed2f0588d616e4a8530ce8b12da2b43d8d64984e9061065786392f2ec254cb09329c2eccd30ce7))
(br 179
(k 9 29 0x9b2d43f8bb0fa216438a924617663c4f9ee22c34ca70458bf42c2fd6b152354368c927c2a58f0ce46c1f8630f621c590de1ac5747d0bf5dc6852304717e4a84fabe2166382046394e274368b92ee2ed2f12f0b21ac52c9b93f1463347d12a29e6388913a4cc1dcf71331eec78a78de16ab185493351455d7336c850b517e2244e44f88d17e604ae889053a5e2346f2460b536c368d514627ccb9452c45c9a6334548ab92313e7b81bcdb17e9986a89f2ec11c31ca30d64595e06b21415eb289b09f2fcdb08d0d32bcc7095204459860d094e4dc4d8833b28594f1b61aa2ae618a727c31c85a460a918231cdb1f45b427c42ca70e43e89b0db30d330d318e5d89191626653c9195b13a0de538bb116579960a69aa21c608419965492f14f274b18b193e54c4bcb508b0fa8d8548b50cb1f45ca662b42664592a2ba32cc707d17654c5a8c707d4cd0b0c291a5784a8ad05929cc304e99630cc588527e4bc649361064cc918918638f62c499863a5e618d514e27c858d62ba60c8d8588cd0fe3044a98626a48c3ba9e1162a4a713e14e8585da66186978918d50b12ec618c918231ccb11ce7)
(k 9 27 0x6493a354b58691122e43b8af14a29c6086192a18539c619764bc39d1b19a0bb0ce214c28730ee2e4978cd14e2d4e726cb785d8a32a42dcbf16519a30cd30c342c4cc1ccf715e60c5889525e58c418bf14642c9f05a86193a42d493625a49c85aa7e1869d8699ab3dc21658cb53362a47b93754c595950c195e4ecce90b152524294bb112ae885a8a6d85d86088319260c54c872c619a3184197e2ba4dc4e9951ccdb26616e459230bb07939cae8d511a2fc428950b29ce6445c88d2c4c30c304e9b654c6097620c36c9b19a3544a933116b6830ccd29c2ec0ec4e96e17c6189b28c1b65d8c31064bc998b91aa3049d8bf14e8585f90b19229c9d8a315269cca97710e5b45f8b761cd984f9ce16c3498314e3043985b9065d87392a1469182d47709d28cc18952c620c274b72460a32d4c10851824d8549926d9ee192574588c105f88d976ae82198e1523c854aca62c648b299a3044e85f82197614a8d831d87236548c919a1546248d93a0c7594c116b55d4f08db261fc648932b634a4e9511735944a819ca52fc6b4c137a48d6d05b96d2744d95d30242c5189d962334648bf30cdb11614e53cc08aea7652c589570a32dc9a851a460a729e575652ae24c594a514f2ba48d3532a14610aae9233066544198960462c4194911b53d6d2ec6bd3309b0950b095252aba0ee5885d96e334594c10a55b424cb294f6542c53336cf70cb0f729e234af86f1062dc3588714e6549b9332ec31cbf12326632c9789f332b68c118652cd509daa64bcc299510e4dcb289d98e56c2c54b10b53c216b99523164f83dd5d524af8b9a661dc61aee05da6a4e81f9521766498f0b110e49860a461768d8a99361ee2346a92313a6389da1611614b5949d30c304a592a176b685d8c34bc5943299a73b3a5347d)))))
(br 97
(k 0 0 0x0)
(br 155
(br 109
(br 90
(k 9 23 0x146c599f10e49ca784f15e1ec2197b2c60b219a14c9508630a1c46094f2b419ab69460d6aeaa62e642c6304a8d642c4289f0b22ec5194f34c1f4a995d0d6498b28299262bc5b8971512ed331570e69d86989d0fa1d44296512631c5d856a92096de8593a42ecbc84a9a628c3c8710b22ae9d8ae9269a80b27b9260a64f8790e61760b88707312c1eccd09f58c3dd3315e10a35e4088712a5b80b96f17624c5b85894615e3d8a7ba210a1889d8961623dccd34c5fcb08a99a655d3528424c52c4fd5331cad84f9e62f2998a30639ee698a493559c9d80ee699eec5831d3527421c6f08725c27424c4ea6a2544f8790e24ecc109f15324caf1391825b8518d30a1274398cd16112eae8a92c49b0b19270c65446999e21c5b83594a2927489b07d1d21cc2ae398530ee2942f87d1649313307924c6784295a2a424c9516e2946104a8770f22a5792ae9a89989989733c4dace2a62143b95b2e60691649336a5843c835aba4d4750e90e227c1846912e49c5492f2ec0e625c9a92658830aa990a1263a8770e221c52967097254c59272bcbf1490530572ec2f93b0de25c4a89b15218c8594268c6086b1573dc28d630694cc5f8af0af33cd7)
(br 178
(k 9 28 0x13f13f214638811764ec56c74aba4d46b87990a3dc76d4f1791d4a496154c54c7bb1e4d4979672fe1e6e296f14f0c11ed4b1855ec1ed0b04996f3023dc97979196ccad60c154d3b03aaa6748ae8b13522eca89a313a304408e92c2ab89f9531eeb682a53f10a4d5831f454c5b83e9e62bca48ca0776645fc3a55d26a664d59a7216624b58c2aa660c9f86b8b6aa61d2aeb2a32aa5a9e2a63997b2c2b9823cf314f0863dc498c919a08503ca90a92c4609352ae3e8adaf6332574e907d35e32ac634c674176a486b96e2bc5689b0ad6b4ad82bc531b43353f584588610812a2b98a7b325742b4bf0ad17913e1f47b95225c379672a21529f83dcce8faa4850aba0f72843e9832ce2ec4bb5e2f2698ae8bf3a41bc5b8d319e2ec4b86b27414c811630ad2fc7b8b70ad334612142fc0bf2a42a49b1ee334530520dc1ac6f0591f4698971761523246d09c9524eaf20691f4770930ea6b86b8bb15e2b4b9ace1922dc5d90215a15a4e9d215232c308771023a44b9823289c89faba52430856b5e19a1f4811952a45889f1b13025ecad9675842f654857a92292569732bace86b9425286082bc2bccb19e298bb5e42ec5745d8fa34c5797e10a524cc8c113a26c4b8610da5683087d2925cc65ace176408378751466b84e9d22c42fc5493f1ee20449d671ae2bca511533)
(k 9 30 0x4d45885899e23c4d4a31262a6668cead62aee285d0b11d44d4bf1922ec5245083924e60c749575346089d1f40bb4d49d94d3063a4ab8c11f5b52da5f460c17e2995e266508610b14d421621635cb3a661841dce914d5e442d7d26a4a98932c2ec58aae15225585654332c28c113a2c46bb0a5fc509891260d4524c2aa655c4d53f1f455c2154b1794fcbd9536546bcc48c25a47495b1535b45b50b09f09a8f625cae8931f42a6b6a162fc304b10f3224951a627e9983e83a47d2663347b90b17e21c589a511234c524612544cca9b5e15eab8a99731962bc699574d42fc5b889176624d75345345783d962224308a6aae0cb09d2c47d19b1dc23d3b1735345755315335d350bb196428cea6634c574e91542f61836157926a58c998de6bc4d8d317e0de6b8e93166257d10b1e612a5195317e2ec6989fa662665789a9695cc1c49a8813b23093b0b7524748851d54f05bc2ec3485b1ee25d35216624668fa2bc56895079a6a37a9e4e4b489aafa35eb684f8bb15e254568ea32829829926284589670a9b3a18ed795b09335c224614a912642c588219462847b89d9492ae1ee49976ae865877126328ce865b0ac18b38d71769984e8bb3a47d04ecf72662847d292544215851a62ae2926397e32c6683e8cb1ee2ec9d89d14f6149c8932a40ce2743c8fa6546b8a1196624b71512b56d044aa635c6589514257824da55f4a5)))
(br 99
(k 7 23 0x5b41ae2b21894b5ac4f13aac96712c2d669b3a29ad197724e14b29ca342cc3a9253cad8b728e60c9a9630d70a10b996324ec28ae9961465d8cd5244786ba6a33ca70f753c7484996a3553b0309731d2664ce96d0a649ca5a922ca8599529a28caeaa61651aa4d47d1b41a44a8cb146274468a5112674978a116e0a41b96713e114678531ee35caf)
(k 9 25 0x1ac4da9215cbd98b14e0f31429984e8fa658d182ca6660cab85a96516223c6089530a30a2fd4934c33c7d1422924cc4d996858678d3266a983e8b91aa368af0cca6628cc18d50ae1b4a995715e62c508e92962f25396e0b73cc6a8570da5dc748af1ee2164d8de065b3617e3e8ab860a920c129cb58cd32c2caa48a32c2b185b0570a75244b8ee16e5085d8da14e0d4dd89311e524669ab14615cd327cf31622bcbb82c43dc588af1464f9a61acce84f8c131e68c668f709f34cf30799762e4608c916332c7d4ec17e4f8b388f2d62844084d8d66985fa961769d8aeb3a0b53cca38871462bc530bf0bf1826996ea98bc9671960da3e99e05aaa6a493b18432c3047b97728e1ee508b12ce58cbd85d9964f8af1bd350a335c26c2ca14aa49a113a6d4ca9571aa5cd0b2b658ca59962bc55c3e8a489fa661635249994e658499aa2d4cf25e51c42d3b0ae93624c5faa60594794cc3599e304b199f19a60ca7ada16352c5256b17e334c1a6a2162ca2ca4d53b0a12165a8a505aa76499673dc6595b2662bcbb09f18216c51855cbb1dc9d8a109f32c1762c58b2dc1eea4b1e10ab3813e5ba6a0774d4bf1930e62b9791ee9a89a996104468a12ec2fc5d28e15962d950575742fc6592a17e4285d9aa5385947d13a2c4b694732a204528d512611e5b8c2292176aeaa609f5245b8bb2d426ab28648c113e6bcbb2ce368a490b1492d4508cb4fc0c14d4979760a72c629549136648cd14916e6595b0cb4fc3345b9422d46f0bf01ecc112a2dcc293b2ba19d492ae284498569962346a995272538c968406f594cb0bf3244084e96e2c45949314e6046949f94a1ee5a8a11aa2ed333cca9)))
(k 9 33 0x6781363dcbb4ec51c9789546cb5824ca394d11a4bc4f96726c208f719614cd308b33cc721625e33c4187b10e2dca387f0c224cad8a3aa62ec8d97e12632cb18978b546c274d335c27c9d90b0b71a64aa8a4cc2b44988515e27c5b8cf0752ec574294bb12e49c428732ce3b8d30c10bb1825342c85519214f102b28732ba42c978cf19246cad15e1a4294a135c2bc6514f2141ec8592a9982748b1266585b8bb20c16e2549d2161421dc09eb285f1d4bb0bb092ae85b8aa14a6785098e3242849b0ca27c4285b89f2ba658fa0d32ec638a312a35c1a49d0ce1531464e8fa32c5291e10a1f43483095a2dc4f84291631cbf0a32663045789b0a78d71a42bc870d70c49394d1425442a83904506935c612742ec3f9062944289f14f0852bc93025c615942e94d1822b413ec6862074228af14a5f8348a11362944a8c10f435c9d0ca0ac1e84f11628c5293f0c44b8732b6146a583097634abe92711b724de81913e0d2c084d942176cc84905f8d25642688a10b0c4510bf12e608ea0852fc1ae3d96308a308af1462dc5294d12a2c96a6d85189d82289536c3aa9e2a230456893116604d285d0f649c698cf1462bc2744529a2553308f19442c9f1724fc4cc8316518228c4b88b14f614698cd1762e48d93604a8a136cad5740db2ec3f8639261ec4689f2b25dc9d94753c7b8952d620c5793319e428a50d307715a2545792713625c439ae24c5c8cd1ee39c4783998e5a8de0b51822e49f1ae39c5b87b24e51c4189314656c0aa574d316a68cc38952162b53b1764cca7))))))
(br 154
(br 149
(br 128
(br 156
(k 8 25 0xa28770a73d4d314a2d45489b0d32eca48930d34ec3dca115367c1ab2bc3b9a629c4d95f2762a44f99f41c0ca698a915e24ca789b17e5b891b0652c9785cc2dc6893a594a894d1ac4ec578e655c4ed5d14624c3b85145b98615c3787714a5084ea9e1423dd3336c142c192f40c15ab39ce16b14250c9d20634c5f8508bf1261dcdb32c13a698bb1ce32c8192f1f45cc998b39a64ec4c89517e6bca18579464bc22d231261a652ccb1861868184f8f72065085d9a26a854c59ca124639c5f8a92fe5ecaf8db574a6853afa28a40c9930a152c089d14a2d41a654cf719667c5f92f30614230cdb12f40d6b1671a62467b99d1b63b816e699ee1bc2eca325e60ca28a6a4632c4bd0315d36c28c6d821cdb25e302b398b54caf87aaa2534c30a2b4260ccf98b50d8716749c1bc30d6753cc7)
(k 9 29 0x30218131c5f857440b521644709f6e4be863ade4dcb98b3aae4ec31d5315a548c1a9a51431ca7aa218e1531a66194f3522d49b8838499b66389d1aa2a2978e70d31aa2a4569ee0f731c891712ecc2b325345c4cb0c759ca1060cc71a64cccbaba514328bf70418e8185d9ee354604d318628ab0a860818c75149b8bb2a254c36cd317e1327bb321a454ca19512242ed4b29a17eb393b1ce3587b836c6b15a6d97f14a2744589b2e665c5f96e2fe35aa997628d8b0d329c1f4b501cc4e8c732e5445195762cdb30c34c6d8a5164739272061452a23dca98b52be55cbdb161867aa5e1ee2de3ea6613e4bcaf96326639c61a8632c40c658bf26636c7ba962ca30d4f013cc35bc548294735ac39c34c7d2ec819270d32d429d4b0a9302998b287d32c5152f285491070818c31f4c7063a96514a99ce65430c5bb5e2bc2bc569951262ecdb14b27651827c4c89d2e224c6b14e28ca79333dc2bc5d8a294e2c8538ee18e0ae1ee5d8a92464ec7714e1a42ec9f20e0ee5b828d0730c30c9b0db186a587b8b710e738dc8e740c6442a5494bc53c5389d1162dc738389b6264264a5266d49420348d61c4498bb36c5385794649c3dc7720639d610a31b66586d97e0af264a78d111630c36c9d20e2041ac36c7715141cc71ea15e27ccb14e16148ca98c339d67048c6b13a514a792f292534bb2660e72665d96512626ca720e18e8189915a1ce618cb50cc9))
(br 123
(br 156
(k 8 20 0x15d1a2106549064596e16e5fcc708b1dcbb0d548cb794d15e524a329c1a25187719a17663a5e176b38388771464f827c519765f8595532ba738979ae1530b58d63e98315a20c4ed232ec588bf1ae39d431970de5446685896517e27ca89a24d866c4f98e5147385d9625dcb28b5b021523285d93a26c930b713b31c9902846b2dcae84e92a28659c4bdb531c264cd05b2fc3444e8aaaba29cc39ab342534b118118e4ed510c58bb162ae85ba765dc5f899354d302dc8b1a628c3a976344354951ce31c3555153c28c284c70bb18e3781d44e9422bc5bd513443446107335cdb09d0648d635c388a535234cce95536c4d8b117e354c78cd1ce3d533)
(k 9 25 0x1650db25e48c6394b2de16b0a3324b70b24ccf50d49811f53b1cec586059d16f5a46d8252e2648b5266574324b78c76658b073b22665cd1816a4a5864ac611b324999ea354a10c90c918e8d89da46644738bb65c35eae8d12769b85a99126622c698bb1aa24c979ae1b6a78b289f2c663c3725bca5992a98f51aa39d670bb14f325850ad2c6aa8648af162274c7828cc194f2ca35c28cc94ecb4aba274ec9ab33a53cab8b52caa983b8d121c3245b8a9106cc8b495d2de2dcc18bf1264f83256f10e276b2a86192919764cc5945789316a534ab9672861dc5f8d746c594c78f22de27641cd12ca2aa99850b3224c2c4770a92ca6b8a99631ae2bc49aae0bb1bc3e8a953c594b536c5bc286b79812c6b49232ca4d89d8508c38d71f453ade22ca99a629e57434879342224999232d273ac216a09f28c5bc316c38b74ec72d812ee684e08b7aaa30553051902a78b29ae2dea1827d4329cbb15358c176a28a70fa5444c8f53469785a46908716ea985b8d111618e43aca087344bb05096e1dc5d93e0d254c29c9f16513e30449976d184ecb72a6d08a28a29769785949f14e55c9794529e16e4499a6985191b0b59a315e324a894d28c3d38653c6b9b318150cc796365c09f34c5baa699835ca887a54c2b5650736844e8688a8aa6594570249512b43e94f0ad684230a90e635c5a8cd4cc4cc5acc087a514d49af31615d1b0992965a4c98af152614aa8573166a52f36c2a65d8c12c629c2ed4339d49))
(br 153
(k 9 32 0x6498652c5d84f84e85da4e152499c90d76a43c84e8ee24e4f8670a946d611326d86d97e3325881ad6119a2c46a866a4e81819263ca79432aa27d8320a6194b19a2c45f8d53422245494e192514a9a0e0aa94f102354a8b521ae54c8d8c136c299c937632cbb0ee27c6a8810f22d59911620c518a720e3344d8bf1866b56109d2645545d9265b8a8853a061aea58d12ce27c828b12e42fc24cb91022748296f19a27c6d9a6167196588cd19230cd690529673869c932fe654c796b2be604a196329e5345889d05c95d5845489516253430d431ce4159938232232236cd7302d499d2965544cae20c32fc34cb717707351435d1b36c54d4b0c30cd2365d9ce14b224b910729e39ca5aa219a538d0a0a09337a2ecdb0fe2045786d92a3444f8a90d732cc796b16b16e30c3e9552fe64c5797b3166ec5ad9117222c688cb31e27da520634c2aa3ba0a41c538308c139c0549425b85959128a6b97f13e5f449d5536c8190714e39d992a24ea9217212654c3b8a50de26c5a8bb35c5485796e59c544e719634c828cd0c3aca172d59991a6a28a994519a6a440d6117e34c59cd52c459ca286b9266d85d8ea12a1421966b8b39a20a932cb736c35cbb04c9b63545a8b91162ec12a2a4d732c578770f22c49306f29c4f8524c341c0a7584a89868186b8a716e698659271ae524819ce24e27c1b69398667ca498f2f662c819071a62dc7394b55414627cc33d454cb3893aaa1f50527539)
(k 8 32 0x10e0b27389311227239c4499d2462dca498e27c4e4d3069aa65f8d8992146508cb1a21ad4e41069d8af124ae99518353c6b48918548ca68c0ace2a630c5189f324b48b2a8a6d9550e708b1ae4385f9a631c6885a95d1866d89197f53c077524b74ec29ea48b928c65b2232a172698e74bc0a71964bc3f9464dd8312620c3b8871a655c4d8af1ce14e614a69691126b94f29222c2725194911220c4d89314a1fc3b95726e34c6588b15e39c4f9428185086dace18e518d519639ca586196b4bc5d069b7e6accb9830d627d812aa4dc2b88b14e584a294f13acc82559925e58ca793b16909dad25b9b629d6f0c252c5a503181304224d51761b65a4bf15329a20e4e8a74e4604b1ace2aa2845d93930652c40c9b93b17635861ace2fc4f9723d4176b498129e29c8185912a51429cb939c1aab58d129e2b46181dd391164e86da6e2c68d85932cb1))))
(br 141
(k 9 29 0x9318b13691947292594afac24cc31c8708f39cf729632d4313217ea8821d492a22dc739ae286618d31333cc162286286678b90a911231c7aa8e60c7d13a17732c579453023dd79292b08611321c90c736c228d31dc798bf17619e6bad6a49832ae4fca196714967c264f50a9514589773022d22e6a289d1766146593f1625dd795940698589466da8e55c574cf2861eca4ac23ccd1068a8a978d50479b61795dccf292292cd85d97e254658bc9ae51c2d458cd13dc2d428cd1354b2833c6daf26644996133a3044a9621a633ca48c72ca55c508d71813dc68db115d2d4605952764c866c5a9764bcf35453715114925e2dcae9eeb88548c093b33c4eccb2ae15228c65a8e0a954cc907334c55c60c33d474ecbc8cb36c0cf2c4a31ae2fc7a95713634c7b05705fa66588d72be2d4a1ade16236c4393b1ae3242dc6d8bf16a2bc669573dd9b0d326636c478bf10221c3d89b19235c2dcf71a407f28ca939cc928a21c4d86d11623c739572766046b8c116a204cc89312a0b15bd6930c2a4b916b1322945c94317e254cf2963d43d4999ee5d4de89d54c5a8c09a21534cd451336a428d9f0d112a618a2b36a48588bf28663c5856f29657cb59532ae5a4c18db5cc33c36c32cbc8db13b3dc4cc931ae16273952266618499721d439c9999252561179184b48d55c45dc3449d9772d66543a94554c6689d1aa52c4d98e2862d652cb797130e6d981186574999775941b633cd12ba31c525651aa19e4ca6e1471ee55c6b8e7292b087395231c1eeb09b61b6b2861861a66a288759c0af07328d81344604610f725c4d8930d12643442f268b029b85a91626ea587a94512e26445b621aa4083c92a35c292c08c58d725d6b0b9132ca836d6f0cf604c303e99e6386489917232c458451aa39c618f518e2555d0b11731a632c73af232463ace14912ac087bace2e46983faba35d3354507)
(br 145
(br 128
(br 161
(k 7 21 0x3d4564910fa224cf08b254698519622945a9aa12a4389b0838a734c4493a0d35642ecc323c19e578da0935648109d3243246795204eab21542c8b115a6045798626c9d8bb1924e46a9ce1aa152409960b530c3dcbb11660c2d4cf14e2e68392f0d219e5788391e15e6acd30a332cc7)
(br 167
(k 8 24 0x6d95906193a3245d8b51732a40aec58a7126638fa5f45f80c31b6b78af564c194b3624e8b52a22fc688b15541275647d2fe2545f8ca13662d530950b707b31ca5a0e32c6884a97e0d4349aa0d32066a8b220615313c55c83a062fc2bcc724e2ed590d217e5486a8c30c340ccb0d359c36cab8cb2a6648618b116e354658af1927391e306649926d85d16b21c448910f234c5a89524e2e254ade1a436da92aa39c5d8d4ace54c5894b16b354a10cb08b0f651865962146b38ad0c73445486392a2062b4574cb0a730c3fa961625d822cc30c31ce6397d26c2ec738b754c52c4a8ca14e0a31f4c708b41c2ecd30b24382649d0ee1fc6986596e13a57854b0213a328b11062ecdb0c72fc26c116698c32962a463b162fc5d88183085e3445f9971766d83547915234c2a4e732c36c1e45bcb11aa8198113a2b45523d79)
(k 9 22 0xc31ce2bc5f8a991e1b6b78c729617e39ccb0c335441c23ccb2ae4e9b640c5a8bb1272bc34cf708b24eb992f19e2f230c5a8d115e196b58d327e58cc70b789b1164ec6597d296839b53065747b8b129c274e70c31a2272bb92f59c1ea1b66591e5f85456717e3dc22cd329639c9d82e99615e5d89798b13b2645da066a82f6aca0e3449d94b1362dc5d85b99932cd19b12ba5f4a89020c740c4e93f040cdb1123445aa0e698839ee68c5d8c0ae620e499330c339cb387a8e72062d55954d550d514e1aa67830cd52fe6988115231c6d8116c597e57c4185b18e2bc62cdb23c34c7d0a939c2bc9b1264ec8186886893a2ec23ca920631c40cd50b70b719cc3061ab22c5270a31625383f8a92fc3445886518655cba8b717e124568db1922a4cf16739ccb09d0cb2762f214c7916f36c2bcc72e26195d103072116578e70c32c4cc89b2544e4b514a0f636d730638f21943689d2a41866d9752ba3483444a8f26a8818c720423c6891219636cc902c468ab2618c90c359c54843aba60c7b8819b613a60c6d99613a9d8224b11392d4638cb1542dc5a9aa152324811f425416a3c8811ce22c5d4492ce3449d0811362bc9d99e102448a50819866489d9ee2fc2bc7b95213a6d85389b1ee36c9393b23c07949d593546b41d61)))
(k 9 31 0x32c499ce514a9839c7b94e24c4d983584578608b934c4ccbb1555fc30d390a95cc438b711e1a62a47b97328a5f85f84e8349522945697624c4a92f1ce26c408c150c30c7b8b09b513a6a45b9a25881a2b0b3639ca297725eb88568af2b22e22f2a18b71921767b9a2106459330951625f8b90ee204cf0a72aa4bcb889b11e21cab97740c5ac16b5844a9622d4979572f6272b38818cf1322e4608b52745b85892619e1ec3595d2724bca71920cf2bcd12961395853b17ea880c3ab2b794b254a696b0d62bccf15140ca293b2ba53c6488132c5e4b39523ae1592545793b09d2a4544d133c47aaa19e1626594b12f40ca788f60c66455459cd5206ac8de9392549d8a91a261c354bd93b1a2b98a6b2a22c555532ee5e5591555f4ba93a2fa6989c8ca09559c9daa208198634c7393b2ba2f6c08b5554ba97d1426d4649a92fe40814e2de73ab22d4688c916e4e9811a6136a98a153c1ce819720e740d7128a2ea2e4544c92aa4e40af0de2dcc3274528b12f61966a95310307328ce712713661ccf172186654a988b0fa324528a919e0cb62c5287b19254ccd8cf28c5c902ac8589391525e43d97b172324a8ace0a733ca98659622e45a9a208b1963545baea5080de578cf16e65b06102668a297e1122e44e9a6b0a662ce2a2aa98e09d2063045a9530d65343f8d319e2a43493b1965888717e31cdb13918ea185aca109d28c2dc9b18e55c1465e4ae99f16a26c9789d28a509b60c734c930b12bca58584db18e3553b3dd07))
(br 121
(k 6 25 0x1512c65ec618af2065cd2f272136998e72765c42ce5f94b1a25397b0fa34c8188f2a658cf52e64ec458db1ee544b5a9226e5ed431335844cccb065a66a7893)
(br 151
(k 9 26 0x639531762d40688b2b0aa9867af26d96f14e6a47aa6e20cbd99756454d731ce14ea48699865c49c8b38e70bf34d3315116240c9c8e710629c6193352c0f72bcb98f514e2a5370cf30cd70564c318e4dc7389111e35c574b79a62a4f509d66cc88b7ae2266a598314e3dc3dcbb2d251d431632d62ec448a90c31cea582254515a344a987a9ce3dd330d714936ca98ee13336c648a719e3444f8f709d39c9b02bd4550c5256f0ee2045b8a91432ec650a186b9422d426ce72a2344c315e638618ba8d115e2ed4323c1ae619aa1a29b828cc914221d793161bcbf85a90636c4498331c36c5694332e60d8717668c23ce70bb5ac588d505687b20c448f5176678a2a6630d030638af0991dcdb14623c538b51ea3549b97e808638688a7162254a88aca6628aa486119a698a1949266d593904a9a6bb8770cf27c548a48b71822fcb48d319e5643e95d26e51c5a83d9626d85755929273829d491b650d9b0508d136ca3080a863dc5bd332d25444cc73ace3349c87715e2a49bb161512854b24e33ca95555909f5dc5c9b51513544044b28a28a1eca10c316c4b8678b50cf20d4b155186186639b666c674acaf62ee52c9b0d29455e4aa8c11aa1ac30ca13562b2ca97b2ee26ccda662aa2b48f0b90bbaaa80a8e20229628a2b463965202324548f66788093651c5aa860a719e6a44496915a2d45493919a2664d88f55426cc70cf36c5c8619ce5158b0b993a31c239a315a2bc041ade574b48f6b5933554404a108088152454c63ad63588f0cf2e4608b49aa514cd98b146938ac8d316a9b856420c991a62d4b4a8636cb140d07)
(k 9 40 0x648a315a2945495740c588d732c5b9490cb9ae9d98310e1864a830c2f65dd3315e5e4b79732be55d6109da6657c54aaa20c66a0621c9d9a71465dcaf9011124e4b497915a5f458905554ab8335555bc5c832e6ed5940c7d161172a49450a335ccf09da06cd845b163065b8549790a91822c209f18628d33133594b4995554bf9772ae57c266524459951125dc548c15550307b35c9d165514bc81aa5bd55584568a72be55c6090328a58ab229235cc597b0f62dc6a8792ba5acab8950d72f266cbb96b162ac9695d45bd0519a65a0e12a2b265ac60a92d419a8182b5872ea60c609ab20a3353b0cd22440d6b0fe19e588e38c32aa57851b3616133c8704599ec5a0e1dc15540cc32de478b754c2aa8386bb067a82b2998b11754046188f32c5c95352c2966784050335cbb101146146618a715e1dc508f529221c5b88b2762ecc705646b95d2725553329654d012d231c27cac8c710e335490c594658454a0673812a5ac589a31aa819d310e22d0110314e5945196b19a41555336674c596316e14e5ec57933176534829ae52c7a84f873a66414668c715f176a584a96e23c414d716b5bccd996a7814f11e659462d4c589516e21c52cb11322a49da0267ca993917660caa90519a5a5470bb9962026797e10133c5d8f512a304b480d530c13ea298f202294408c11e4d48c9152186a48a29870966d4ae98b2aa5bcbea7213e25c7b32c1ed4b172838a74cca799b30620e6b95310e31d67058c6332c4381cccb11e2853b0c735d3702d50716e52c2d8b294658c20d8316516a6b86b95e2fc9999e5fc4dd671031fc5d8a129e51cdb))))))
(br 156
(br 149
(br 130
(k 9 28 0x458e72ee57c918a926e1ce81828aa49ad1a61f49b96f39a57d6b2466d4ce9a931a5c49d03e9ce1b52725e36c2a6604db04e9b650c4aa4e2fc838c914e17d0e24e9772e226e749962aa8186197233a6985b9aa0e714e0cb6649f1162fc619811a65559d2065341c57d0da254b896b5144dc9d1265bc6190728654c7397d1521424f84f94e13ad49030fab299f2aa534c0a9299854cd3192c58a288b0a9354a9a7608b35c61c7d2beb084584e9ce4ec5f9ab08b34c22cd513b13a5385c86d604b78ae95236c9bb0a28a56cb3828d2314e59c6b94d2924bc4bc919a6ae85255d36a274a98fa14e738ae82c85894d574c78710b71144e89909d15a63d4934c548539920b918eae8b113a5345149948c574575a5146d1a7626e2dcdb0c712331612648cbb13b2dc6154d0af286b283da92126a98499ce458638692ca4bc4bcbb15e2ae34d231ce53822c354a717e2c4bb2a42749909336d6b0668930ce6a45294d14634cdb16e999ee1720af31c4ccc90c21f4458459723541ecb717e7b87b96232c32d5f14539c2665b8c71522bc5f96730639cad8c914235ca720630d4f)
(br 153
(k 0 0 0x0)
(br 145
(k 9 28 0x6143445b98319a1fc5f9761770da3d4a18af2ec2ecd50fa738990bb1ce4ed5d097a063347a94b316604a705918e0e95ad4d2b6584368950b554c5f58b34216abb8a69535745f46aa7616a688659ea80881853aa21767394b30641cb91011b53447a8d510131d6f05d8e616a4e9b634a6a8a91166745b97715e1c45ad8110e0fcc7155344c78429922a25c8f507754c568b10a69aa0f66397e0d131c324a72741532bd7715d5844198115d5f46157129a276554a725e10615e688c72aa1aaaeada2863d439d672ee2846d0d18c4aba418fa5d8555770c76047a87f0f53242dd8717ec58ae8bf29a1dcaa8a73022ba688d50b92c25556d0730b921d8b06846f29cc734c3444e9b67b8a58458b70d3344638e717e0c75ac2c4d12ec22d5d17d36ca69ee2aa0d1674bb1ce40c5f8aaa5e32c6d8c21ee748584b8999296534ae8519623a4f70af2fc6586892a116548be9b640d8306b28634c99514296be8aaaa25344045c8955b4d28a69ea14e6a86da76514c3)
(k 9 24 0x1a21468084d9761b6418bf29a10683828cf757454cd73061ae1cc3b8a52a64047d0809b658831c68821c6b2dc6d9ee2742fcaf34c1f4f51ce09b9a639cc59765a85d8c18d3342624f729a2c4a9aa20ba10c4f94d28a24462c698c72ce16e62c639a235cbb20e2c47394e0b51a26395d40c16b51468a0218e28a738d51a62026d8a5aeeb28579511aa2c8b29511f45c8c929a169514a893f2ae54c2e8739ea2dc1ce62c81a02d08d51925c45c8a2a9ac39552ba35cc30b093a5bc6d86895e16e55c1dc36cd7206254838d12745255509d3d55105a8db35c3c8a325e34c838a796ea88990db3449d1515745709d2d65bc4f8c90ba13a618d11b63d4650748b12ec3a4931a62dcb904995ea286b9aa08b13e5d8a99451727487939c61c40c35ca316e53464aa21ea2e8e719608616a4e9d222cc70d30bb2de31c6497d2ba3d4dd99f29a1a66aaa2254a70af33420e6d86d89d28436cd30ee08b16a5cc54d5d2ca699d249c3448399620634ca703a49d32c819ce1a62747d0e735501041b122b42dd5d2d627c16ec59550930de638509a213ea18a195a5386a85c94e2344d8a61a224c5f0a29725544f8951dc5145b87d29e6684e8649a21f42dc68aa653c2dc8319a08e2742949b0b722c418a792628a3b92f31c31c3d8c91a619409d430c65847384293e5386489f11624c5acd31a25c834a538b916253c68b1663c1755529a24cd52ec2942a25c8a493a1ac4d85da9e29c568af0da292548d524c4a92f0c6324d7049a8a0e2285650de614aa9af1ae0ee4e8c706f12a3454f0d7184db3dd3b))))
(br 145
(br 131
(k 9 32 0x7227456ca714a59c17c7b31ca317e5ec2fcf50d655c574564404f50c4ab6274b08c712a7b9330992bab88b115b51422d7d344d306b1a6244528bf15a2d43484b1625ecab8b92ce1dc4a8bd916678a99262a62849b0f518e5494b05548289b14a1ecb89770eeae94516a6397b3462753b153047abaaa8b89a25b4be858ac219a30d450b7986ab84e96a3245f81cd5733c30c6513b31cdb1ce17d28a2c44cd551b66895d32c2e4be84bcaa979214575470ea2b65a86b33c58495147294c32fa744df9a71925e4da98f30626ca893b28e52cad8933365dcd69712ba5347386896a9984e9ea15e5e4978e92f636c3d94b28e24c618d318e5444daa61864786acc31592aa3d85389b31c2754b27614b2d44aab61a6428569b639c31c3e95914e2bc2d4d133c274cb14a2962bab08a93d50104d8cb172999a32ba5e432d4b1d236c63a8a13a5345c8c30b55f43a8a50c323c3e8e913330a5e4a595b2a22e5672c503)
(k 9 34 0x1ce046a862babc90316e30cd10fe32c0d129cbd96f2a6ac8b72f2294d693a24c2fc30d7120629ccf12a18635446a8e624da9a129a7a86595d1725c46390315223c344bf16e24c7387ba661a22dc3f95715e24c6788f196698f301d46593a354a19712f2534f511e5d8638cf312534b89051343d46128ead95106897e32ca88c74fc588db15d06895d32c5293310e39c7b8a1132334568b716a6855b34e6d4548aeade1cc59cae98e5ec4a8ae94e1a222cc794b19e39c5b8a718e5743f8c58b665895354ce8b510e5cc389791525ec7489b14abe8c096d2b22da7a8a916239d43054a86345531672b20479ee6c4b59592a254d8907aaba694b99275e4999613422555b14a3a45497e16d50d3f0ac95b614c097313a2c2b69c536a1d42c8e9142264999b61324bcce813aac95b5ad030d51ee39c3ba6668cbc868aba26c26da1103254548ac9b619e3dcdc94b1a24bcac853a0632c40ce70ba36c6198e31259d3f15d5bc3d4739031866ac6a8ac9a63dc9396754c684ae8d150c2062b24e8bb16e2d44c8b13024ecd105193a2964a96b1275742747f1ce1b631c8759c36cc7af611e4d8a928654d7d55454c54d5b14e4fcae8f553501))
(k 9 38 0x29231c554639861d206a9ae808a92ba3a5591763242e54928651c638b10578c393a62c649ab41c5694928667a0618666a7659c5f8a9901031c31c770ca39cbda022e4ad94e23c9f95359c4f98b28a5dcd195d2f24fcaf9832e66accd8d10de4eca4a0631c5289985ca065246499e5bc5b8a989b34c34d470c952c2c55b1ee838d50998af30654c6a95916a5446197634cd71492fd2f10705493240cc39671622bc292ad84eaa656449d0327668c30d4515357454cd29ee2de3787b8ca8389d87b93a26c52d452ce55c2c5030c933c579a22a651533057a6652c678b51a6544ad96f2fc2fc619760ca0cf1492dcd73766a41ccbf1629998b2ba23ce94bc41d7d09b0a2897aba4c94b30e294c190341cc28e912f2d4498c312f2ec5f98e0bca8a49cb696f17655c578a530e574b58e94bc638819275245a88b2964cd47107584db0c318e206a48d31223245284b35e51c4dad60fabd99b1594fc3b88192a27c4796f1aa18e2b2294478c740c9f94706b13326d6741c4cd5b09f3dc4ccbf1ae2a52f1262ecb08e72867a81d22753b18613a6da9259c819961d240c40ca712632c4589918636d0510526635c838d11b6a78698b983ba8e64ca897605aa02bd98e62c3f8b9ab61511a66d8f50d6518cb95b41c34cbf2d635c214b999e60c56c7a82bcdb20655cbd9472a22b21a26db0a0b534c808ad13241c749626d42ecc5b3a1ea3e95d3465256520a5e4a6aa6153344699792da5244d9ee2a233c5f96d1760e67b8f552c93840d471622fc7b96b16e33ca719653c16532c5f9b65345b95d29e65cb990716229c3ca6624c9f9434dc2fc1ee28cc18a74bc2b21b66989d2fa6894d1ea1734bd032ec2ecbf2a2292a58a8836d591ea52c4d9bf1a6554ad897b6268d6529a5f4bc9812eea98b74dc458c32d65842a6938618b116ec58d31161a26d8f72b6998cb15953c9d9431264fcf3)))
(k 9 29 0x14354467a5e51c1ee63a0e14931d5142d0310b59ca396b20e50d2f16e2366b8b119e24c4bce91969b8679520975444989ba169f95b13b16eb0868a9e0b9a1653cb09472ee5353720e64cc184cace34ca993f19e6d856cd11a142ca795328e938a49432c62fc539832f242cad95529e51c699672064fc8b10b2062dcc19632a639c8d8f72ba51c308a31aeb88a898613b24ca99770d739c8196f1aa14939ca91b611619530c5d8a7040a065cc6d84e99239c30d6529eb584e8a1946b885088153422ce90894ed61040c9d35c738c713e4bca993b2e422c610b92643a58108b2a436c638cd9a62ca6b8e71720d3594bb0d3152248538458db30c4f8b59762a4318e718e4e85d8bf14e32435d4f1524482fd6b2ba1bcb19966054942c2e45b836a762e2b2829c9d116408ad89db065bca791236c42c9509d91617e8589516b31c248db06353cc0a927b817634ca195317e1425b8a18c2604ada9216434d550359122845bcdb4ec284c5955172b89b51432c48d9ee59c6590318668a561073456717620c538cb1650bb2168d8a32fc4f8b91a62565b8c30274e932c619ce0a9594cf074a1627c30ce70bf3dd7709595236caa9672ea1d2d297d5c40c2d092a12e3dc73aa62ce2ca9baf20f71a633d65152838958a73443a551276a48544d0a9229c5889f2aa595810bb0d134d2f0cb40c93a660a196f21656c65a5631ca3951584344858af3021849794719e6485790736c6186da9e25450d3f266264171584938cb2663a5071b6bc95305aca711653c9d40c54a460818af2ba6745f8992ea31c858c11031331a2b39b69b88b1869399128e0cf4ccb095529634c9d8c728e8384ed0328626e6d93a3dca88678e721635c818db54c50d7127e52559)))),
(br 133
(br 148
(br 109
(br 122
(br 164
(k 9 33 0x1064e92b0de4dc27447a8613a4985390a1f49983da4e0b2518a794a0611bcc70611fcbb27e41c9789f03d93307611c2985f10e1dc3288509d1122142fa862824787f1465d89f0626782745395a1bccb05f49d2b4950cf0bb184d30254cf02d2b49d0d6202698972cc53c4dc379272962953307a1248384f0a316c29c7f1ee31a6985190a1f44b86b98e27e459020d711e11e5389f2ec184c70fa0c49793f12a14a59af217609233cad25a1544a8b30ad0ea31c3f92d0926582493a0c59904281201044783a309764cc9699905f4092ec192743e82d27a1d42c88112a27a18824cbb31c4cc9b0bb1142ec9f0ba5e4690bb0bb2664f5571364bc3f8478c729c29c5687341c428979a615a28c638732969f8af94f27e6ac4f92e0c225cb308f164c30529a64bc3e8d72fe58c9387f0ca0d2478c70620c24a89b18622c4f97e0ad09d2ec390cf27e50c62d3704949c690b31cc4d8184bb21c5285b4be88b2fe1a62495a4083596341c58d8105390241c3589b12e2fc3e87b0fe254290a506125483963136288348a50de22c4a8830b32045912f26250caf9374ac41c5698614e2fcc70cf17e2a27259311625c5d9a524e6049f0a892a20c0ee544cf12a27c9e93a58c1666794e18e4384f9362fc2b4c30832ec204a50c318e58c5f94d0ba26c4a951176294510c99512deb29332ae58c2884912a3e82a23d90230c5d8310c22b4528b2029a9e1fc812a22fc4a8ad22c1f45289f29a2b52d35cb514f0379ee146539572b43e85d94a1764dc7ba66146ad8528fe18e6b86397e1161884096630cc904194e2fca9897146514ab9430d75ac53d3709f17e9985fa5a2669f92f20e13f2d4b198e16a35d930c74ac28c6b89ba4e41c4fd4f32c24c328a32b65144a89727e4bc9388114f2fcb30bf13e35c838c717f29c4b49728a1ac9e84592d1374cc5947d10a41c6397d2042049984cd2729eb298515a17d3dd8128a4b461324a9)
(br 149
(k 8 24 0x6b2d44f89b26e55c4485f31ca285a93a20c16a2848529c568b316218e6484299612f2d49b98119232c568b113a3982d44d84da7e29cc70b51fc30d5710e2be2b65bd3f2a65349e84a94a16a399a613e5685bcc332410a519a50d6174c5993286a28b1063ace65a0e0a72c6638c92a40a62a23998e29c3189328a30c568b335c2d45049b831106cc8a71521fcbb0399ee57c9b8851769984982b46f3dcab87d14e214d6849a6e1769988112a0de5187f1520a930a50c999ee648b113330c6593f25e27d4f)
(br 189
(k 8 25 0x20e2ae5857d2a252cbc99d634595852a65049695a29e418c716526655ca592d4bc2d25057f5b4a2893a7a1522ce15a8384597e285271ee31c31c731a630cc0ac62620a333c634bf2b49e9662c634cb795f2964bc658730ad28c498b310e25c63ab618e15a678bf4dc0b24dd9928a704db9a931a5845f5310a7afec28a298e30c53d630c34f4538a78a98ad49c3989d2ae13c4796328a31ca92ec29c29cad06d4dc23c3595214e5f824ca731c28507053a9e1cc22c816144cc458c71f4284c332420e5f8678bf18e34ca716629e15a6989d2c6a08598e64cc34c6792d28a2ccc597630d01)
(br 179
(k 9 30 0xcb28c3f85a8514a30da55c9396525a124c08b695728a4b4a89025699e14630d011011864b8619312b64049993734c50c4d93714a638598a50ad16a308b12fc30c30cad2a222c9b87d14a2fcc90c909528a25c4788b26e324ad18e7b85f97628618c9995318623c508bb2c64b452c6786b22c4cd2f09549c4d85d95113e30cb311232c186204971ee49c0bb1bcc32a29987f0bb23c65853c3b89f33c3e8a10da2ec6196615a2d5412742d4a5052cc30d618cb50f623c368bb31c25cc9087166514969510ea1f46189b13e324528c72fcd71ae284479762c4ad8790fe48c5292f27e41c1924b8bb28c698284d730c30c4b93126e4e89b0b112e4a841cc332c35c6196612e4080b2a097654cb598e0a19162a25d96918e4c4d72fe58c7b839a0e12e9f840a5a26cb50cf05199230cad0c32ec9b8a7a66428998bb16632c96a4e162294428650d21fca89450da2543c8c319249cbf6647d16a564a69452a24b42e8870c32664a88f1122844584098e2149f9372462c422c5a95a25a404a30ad3245f8599ee2023dc9b92f34c49c9f176538a79ab3261fc5187ba960690fea78286a78f6a59933166795325a1cc9192725e14b50c398a34dc1cc18d43146324c703da9eb089bab616253cc3056966698a796327e1ac3b89b2b634c5392722c2de9f845a4e17ea286199234c91a0e26e53c618bf17631cad90740457c918b5a5a54c1ed4b12a0bb2854526e36b0a29e26235c29cbb49c19c871334dc5884396a1929f89b1272021a44384595a1165d96306535c5897e1963986b91e26655c3f89d0e64f8a308b29e4fc4293d146192598a791e4c448c691622d44a89b3dc2fc518a7a6697835cb520210cc71872461f431cb541ca9)
(k 8 23 0xcca4e55cc69732ca4f496853cbb2d62fca2a8631aa889395f2aea585f8cb4cc29e5a9334dc5ad85026c9f19e32d37159544479932c652cb78b304d96aa19312b653c3dc999312b6544a59162fc55d075fc1ae9994f20e808679463dc398a912e2d4ad14e17c838a197e17e458538ea32650c308b12de52c9795712e618a10ad20e694a692f326584d3093ac654cc18bfa8625cc708724ead82b44097f41c59b5211649d3d0a11651f44788b14f50c3dcb30ad1162c8458da4bc4dd3306d50429cbf0970d632c399571664b4ea88b0fe5145f96d27a6199217d33c698a8a961d43693d18625c6385f9529882fca90a9af26386593a15a698a2a6218ea18698ad284599334053f)))))
(br 178
(br 66
(k 9 30 0x14cc3861c770d62a42a48f3dc658d30bb31c5fc998cf12653828c5396926634d9d3ac5fc62d872ce5f85d8cf15234c574f71d63481a4a9afec08519330cf61d270c90c93dc5a8cb17e3ac4b85f98e34db30a1afe978a18bf56c614ae94910655cb08c90c729c31cd317332c4bc7b97616a568b397e2ae4fc9ba9e1ee29e9b95767433a5f8f7292a2853ca49ee64ca19452be4bcb1b1613634c5da669584dcad25e1924b8a18c29492fcbb0bf92b4dd872c617626e699430f220c1d89314623c4e94e14e4086994355c508cb3a433c8b029d4325621cad9672ba324c717e2ec14a2853f58c218730cf20c4fd5308f0e620c29d371f42ec2eccf2b426c9b88329e1dc3e8969765189b8cf0de21cd30a294e33ccb14f27e4bc698790c7164cd4040a7136638ad2c25a4a298b30253c498434ac6585f90e23c4b89d24e618b198134ca51fc5398b0ea18e508a313e0fcab88106b14e19c4d8bf30c31cf74ac28ccf0a7564a78a19d6142a28a191614e93849cbf13e30c459430da4184acbf106448959960e930cc907d1864b85a8a7136224518970ea5fc2845aaba584648813342921b4668a32ba614c7192205010cd1a657c30d2f0cd404a993719e1dc658c90b51eebf8539530ee2847ba561862f266a4e087334648cb19e57c4fd7b12b34c50d8b14260422d270e63dca32b431c504c90ad14311ed78a094265428d6112e1c4c30fe55c678a527507)
(br 50
(k 8 25 0x9b826e93a92bf93f19b5cc15a93959302268bfac62c649cb5ab612e17696a8663458c9f87d1022246687726e8087b84095a6484f56306966cbf89eb5a59c9f9812d20d2c686d1522924fc66a020d2c294353c0b355cb38e91dc9f8891869585ad672c630c52a7a969a928268cbc93329e4ac325ad0be5f43a8811d24042d9ae16a192334102ab96a3b85698216a5f8890cf295070b507f14a664bf1ee13a6483dc772ec1e5610813344aca188b2c225c479520c94cca596b28229c618a9b326b8bc94b3022ec548699ee13f5f4c0a6e1dd851411ee9689b9572661cc6198d2c63a48095b27ebd9260c31ae5cd3d20254ca192b26e13a5243fa0e15aab85497e68c49c534d74cc49c4dc970b668c529072044fc9395715a2c883881334cb)
(br 58
(k 9 23 0xb51ae674bc8cd11630c971ee22c3dcc911e334608da29cad8619792a61843e8c116a22cc713711414ecca022a6a585a88b2fc14a2d5994b4336cca4e3a41ae618c74f428c4b8cd17e8386399609d142b5847a9e30453cad2b29e98b2ce1f4d496d2b6304a796a0fa6182e6959ee4dcad8c350c74853a020c35bc324971822b4308cd41c4b44988b2022846180867b8a314e9596acc8c98cd4cc53ccb0b3a7a55cce94b11653ca993349c2ae9994333241ca796925e29e3b8afa7a52c4584f8a116a1dc6588f54c2ce9ba4e6b9020a71a69b86bad21ae55d7f05a94f3dc639d663435d010a7a6e959631372e658c9ea5e1ae5f854ca10a14f52715f2ae4bd930a7963284285954fc2b4518c714a14a5395103a6589ba66ae8d254ca19931275f43057b0af8d2b68a78d71764987b8bf4cc3a44d0aeaf6c589397d0b22945aab22ba13a93ac62f65f4304cb54454cbd95d0fe4bc1a53f04364cb1835a4e2d8cc9a51122ec93b220349826b89b1662fc478c72b229ca8a961122a26598b14b1a453d272fab080865a85a9ee31d5127a49ca113329e574978eb2c6b98508f717652cbc9a50a349c448bf08f1a4290204ad114a888b0ad304448a51ee31c189010b213449053aba57cb99532f230c49d330afaa249d9b12722c4dd991a62a63a58d2023264cd2b10715f4ad631dd49)
(k 9 27 0x1a435c838e932c525630cb2d29585f12b5444accd2ae1677052d04b95230c598d718e2ed010a91e427412e4998e53c664cd1460c2568498791a633c66866b323a48b0a7aa2116e089d2ae5e43993333212e338a4946102569410671422b4499120a135c678d314624c4189f17e124538b61c4bb08903b8fa25cad93f11641c810ad1844787496628c28c3398e34c544bf0188fa498508931c431c5188b1e55d0d303a35cb794f0e625c5189d0b6094938a788b05929cbb08b2b4678698c72fc274456146145f856a7a6a41f5010e227a459414b40c24986ba66548519532c65cc4f8831662569989397e14e55d010a3102334b18a753c2a663a0e14656996528508a50de1ecd486b1a62fe678c707b97631c6687b2b21e4a717f2a6ab9b32b630415a0f6299426b859cd74b41426b9361672b65054929e2e69793f17f2cc089910a48d245867af250c0d71a52d1642ec7149c3495b2964bca78c71364fc6088b30630c699432c6ab8cd0c70c71a427ca71ae50a7a0bb3dca7863ac64985d87b15a1c41c53d1265f84594b2c6284ab93f126748a484ea5e1243c95727ec684f5632b630429257d6f2b4338a48fa13e748b1af2142b984fad2142a898b0e955c54d370caaf210c3b9261632b4a4a8624e284a987735d070830711372846156f2864fc8104f902286638e924c4bc9bb460b2229b132a5043dc5095212f2be62cb793f284da95757458c3f8d7152173574f73164bd490a914935d330a90792cc4d94327e29c518c11261fc6689f186a78c08a92fd2b2d44b46d))))
(br 162
(k 9 25 0x52c27a59d5766c3b9ae1ae5397b0d24b46582be35c609954f467b3614e5993304fb3698a4e12766cbf12d54c91ae653c5095d0f2544988cd162304698c30d22e65f94129a9785ccd725e6386046b9273065cc588c12464cc6489e926cd9ee24e8385a4db92f19216cb79331822fc6789335c6595309eb6e674c78bf25e33c8395753d430cf14a4b4598bf4fc2fc538a4a664286b8aba0e4f4bd857cbc8bf2d283a7e2e69187725a12d59c6b88529e2fc83a5e31e5249fa6254c4bca493f574326ab8989675cca5a821ee998334a326627e919432ae35c50cc732d6314915718e6b863cb494125e538a31822d2a7853a927b86395730c146618d314a334ab98f14e14e30d2f41c5ccbf14f4cc1a64ccb68a4ad659cc89b131e53cca9415f4b49872469f8639070a72e6b39571ae65a5629e26c31cb397d3025cca594e2ae2ae2ec5098552cd71572544fcad05398e6689f96612d50cb113f2ce5f89682856717e524c71ae55c55d411663352f0ad12a5ccbe8bf2aeae8b38b39ae998114d730a5745689530c5ccaba5614331c3f97b2825bc50c29ccb4fc29d4915f5cc286638c33ac55cd319e27e5f89fa9e1415cd2f41d01)
(br 90
(br 202
(k 8 25 0x53c0c74c4a6942564a7aba35c228638b258c5f8cf06998e1dd37061a562cd3f266256a186095a24d6d1d61aeac94f07733c254a78bb2e6bc92755c2ba508932625483dc9b8c72562fc679632b2b9892157574e909316d14317d6447492a574608bfa6e5e55703e89355ca90f735c6a44941c152bcb020933624a82489794258cd48e91ae2a43a4615742545915d16355c548d23049fa7a12f2a652cc093d14b164a12a24fd8509f06935c418671262b43a8bb3024e83889b8d71652d)
(k 9 28 0x1533020d753d3d18e1375256d14d4ac4ad330c112622cbf13756452475b1629e6045cca4a56b18cf095b164bcc894b19e564ad97929e4f53f0a7a964dc3e89333225c5885914a1e44dc8514f58c4a93f0c3284e912b15f24614297aba62cb49811733029ba0e08b1812845fc9d2b63040ee9e8a158c2ec85524184952d254c9fa4e5cc599370e65d8c718606935ccf24634c4f55313626e49c6347b27cad8c12c612a30c699d229226e4fa0e0974dc930a49ae99826c93afe53cb190a18741caea7e13d2da574c89ee0f71dc6720e24c9f83b98e34c31cc31493043dc6bcc72144fce94ad5706b97f0ae8ee7b95931a34c35cc10a11eeb6a921ee49893893296b186094954c9f8c99893224bcb9a564f5310a10639273369b93e48c35c93a9e13ea184fa560d35cc7f17e33c41d2f04fa6e4bc678d717649d3327e13735ca19531362fe4f95b0fe1ae638e917f41c9389393d2864cc97ac633c41d3f10726e0cd41c3f8a198e49c9793e428498e91664bc6b8594ac0b4a7acdace2cc7599133226e4f57b28254c14235d6d29e5f4a994d28249c4dda9574498148fa14e2ece912b1ae4f45913d26e67883af23baae4c5b50191425e45f4a9256282c884a9d21829e95a0a95a46b856a6e9689b827c1a4bb4dca113d20c27cad13d58c26e4f94341c50cc318213e286379ae27a3f8bf19e15d534b4a5e29a57ca98e949c9f834ce927e54cd489395d4f49b89fa5627e64cb789718665cad9532f64bc938cf62c5bc49d5d35c274b993f6341a4549811825cc8b2860eb66c9faf21270c72a44997357ccc8aea560d26095328656d6304fc8b4f4d6937142564c489eb264bc4286b94a17b49d7d286a585fd892ba20e748d72964bca9943182a8a922f635c7b8cda9254c9f8c34b585))
(br 82
(k 9 27 0x1261844a8812fa1dc978a8a9228c53c250e65bc285270a712425d3f0930bb1247d0932742847915224e4ad9d0a11870f21ccaf96924d6d06394e2a2b696930229293830b0e4285d89585092316619c228612ec678d71921e4a717e2a44dc20449849544c39272ce284458f71f42a45f8a141c524ad57427a4fca729224e9b88f1ae28435c7d0a721454a5a2ba31c58c9394e6584dc4e8b14cc17c5f8499ee5d85f9a61666586485f202678678999962486799a0cf35c8b27a1632043988713e26c429371922543c93f11e34c658b12842666ba5a27e22d0705088b2965d8bf1a64b44998e10624e3dca125a4dc9f86711e1a6428a4a6633c4b5230a12cc574cd08525a3a49889b13e48c418c91125f85092a13a31ccb0285612fe2243085d2f64b43b98e4982496253b4a50429c5893f0fe03114eae97623c11eae83135c518d3127254255070cd27a678c28a116925419c7905d124188710c2638638bb0b2334450ab8a11d625c938830b22eca72660c4458cf1d2404850114bb15c6688b03990725624d5724e35c5916223c574988920a18d327eb69272625398e1765e44488518e58d4d1796042858566434cbf13a08f18eab86116633c988bf0d625ca902c8a5b0a9b95327e0c4a09272c61aead8c2a7a96849c9d30a254a882fd5b13e9f96b25615ab189f99a0a74dc29c4389725a9f84f9ae13e9398e0f26746b8a95e41922fd3724e998b193f19a2fd4f32d95)
(k 9 25 0x1822b4b19ee4bc2b50711e2c4458a312e29c41cd30d21434ac9f9862ae3b92713733c5f866866ae65bc4b8a929649c988499ae2fc6098e1ae2e663941246126a590717e33c58d270a74fd3d0c309315a14e4acc312e34c2b537142ab8a916149c31d8f2f23a4678a317e4286084994e2e6598c30c748c2746792e2c431cbf0a923c33c608a91cc58c6194606b41c1bccf0c135c49d231635cc5f95a12e23ca89232622fc9590665818eb198b12e33ca726235c1264fc4b93731ca929e4cc35cc31462c4598bf4041626589d1272922c4a70be95a4985695213e5082fcc3142418970a718e24e619532866b86593f0ad5249b87b8d74ac4ac5f0a92854f15d17e35c29cc74044bc9b8809431823a49e96331a1743ea92534aca961262845687722c32ea48f726e50cb582baa48de8382745fa925347d0a30c91f4cb08b17632ca587d13a17493055116324be94313a6384045683f976518204bb284b98274cb48c4389f0532fc2ec509a61522ec830ad24ca7047979524c3897ae6126748971761265f9230c7176a1893a966190ac28405371ee49c6487d18650d2d))))))
(br 99
(br 131
(br 128
(k 8 20 0x4f4a72ce548a189fabec98a32f21564bca28935042adb716516a5e4ac95f2d6b789f8b51ae27ed297e2562aeb398612e54cb38a93062fc5aae62ae146958bf1435257d14317ec08509794dc565230ab152584ac885196173275490a90f52742aa824dc102b1a7e48c5155349c27e54c5f9376644d85092a1f416ab2b5a1b455d670a52a4558a30a130c6599a19a21459c3596a618d30812ac4ad572842d4cf1aa63c2055324619a9b8890b52fc2d42fc8512a5486b8a924c58cb39794fcac8538853255d)
(br 107
(k 8 24 0x69a92504549274bc3c8cb2ae3dc499b712716a9d8aba865642ac978c3282304258b91492d4b08795cc49cbf14115f574b98d36745647bafa61c49c558ae9a6544459431363dc4f587173286ab83983c986be8458961523b8be87b2825fd3b0c330626d63196b38b18fe061a8abe93d31e1dc978cb0c632440893aba152498bf1a6b48ac94327a34cb1aa614a12a4e8a90f207e7b87b1822e45a9632d61fc1f49309315264c7b93e04a8c157d5d22c27c4f151604126309412fd2b)
(k 9 30 0x15f524136b18a2a76b397d2c22cea1859d6355c59d6b0852c62a4518be9412d2ae8d78ab1cc30d4312e9f8ae86ed650856144b986504b585194a1467a8b3ae6515270aeb3a9b8b196b54c58c5e4a19675ac59d3b14e1fc30d4111e2c6b9849d632921cc3f8535f44b8bf31e2943d89394322c4d8a1aa64dc59cab2d42fe1ee2dac611c519812a627eae8bf0359526dcc08bf2ba5cd7933a4dc4b92636618614e30cb193b2ee1bd872de10297855d8757d431772765255d04f54360450ccd1a632caead61932d4be8a191616a6693d6bc2d4ae8529510f25a43f8b55757319a26ca18b9146399531a628a5f4c309b94a9e861b5e06b30c3f8ae9166cc9e8cd1962c8ae87d16a3a84bcb514a1bc548cb1a6b58398a30735ac5d05152f29c9f89fad627c4d8a516a0675a53d1832e44b1630b50fe7b8a32ee1bcaf8c32de499422da57465850a766045bc665513d44bd451bf2fc9ea821812847b8ce97e9182a4a5182204458f52a650cb58b904f942342544a29022e4b59862fc2de4fcb1a826584f8a52a634c9e8bf13f5acb50a18c35f55709eaba55d2359d2b18727e10abc8b28a994925e16cb194a30ab392314630d5d061567186ae84a0fa4dc9f9795ac525af27a13a24c9d95750c18642b6a15226e42b2a0c2294618c12a64f4538ca8c3182ae9b50a555c54a820c325e2247b9530ba204ab13a24cb58b91524f4539420ab1262e47b8cd2145f96b27a1425387d1521a84bc1dca715d5e43f9490852c21dc8f093304d78a55940a7574810da5e5b506d10aca9530a159c1147d0a714a214bf1d41724283c94e2a84ac9f98627c3f87b1365ac5f8a52a62243e8bc88129c29d571512ac2245c8a517e0a330c5287f4fca987d214549273d4c9)))
(br 164
(br 160
(k 7 26 0x4f4528d331a4b44996b0bf3249f8a11520a316658c618b549d0116356c24e43aae27a758d6aa62e67b8c10a32ca3dccea6e27eae859a5e1653d53b0b3a7e4bc509732a64ec5d95d1ae58d6d14b2c655d4309f8c35946ba5609393adea621275f495)
(br 181
(k 8 26 0xd71acaba964b4c08a912e1d46198f15735cb30a62ce4d8ac95728aad84fb2e12a52cdb8c911656c358a5a5a25eae84a93e604a897f5cc1ae9797b2de544bf97658c35cbf167296a185aaa6326644c086055f34cb1a562022fcab9731927586b9670d75ccc894d19e988958f528633d7d04fd2b25a50cc094e25cb9953176658a18b7aee28667849b024bc26c5d0de2a64047d1835b41ad7f13f13a294770d71265983d4d732425e6ba5616a5d81acb520217c599990ee26c378a928654cbf86993a16a6789f1760ea9690e192574a312b0d335c35d2d2fc55c2955d2ee5bc5f895a7e6589f89d25a3042968092f2d4649d627e98a6e16d0d72bac0a6e26cc997716517f604bb8649ea33c5f8bbabaa599f0eb2eebd85aade296a98538b51663accf97755c4bd510609929f8bf84d9eaa182fcd713e55ca19162da574b28b99575dc6a8f52a29586052b51413d52d7f58cf7)
(k 9 28 0x4594530a0bea8a2fa5f9850a528ace89e9960bf2947d186aea5616758c69b1e5644ac4f4508ce538538c2304b789b8fa1a45f8770ea4c45f4c30952a44f4988a90fa4dc29ca12c630c294278ea5a8528c11271dca5ab2ae95335c0a135c64d7d0d75fc35c9b8863ac4ad4517d1dc61aba5b4b189bab2b284bc6196f30254cab92b35ca88b194a4fca58e73224dc969aa28a4fcf50326acb4a2c6c798528a3555d25a2babe8a54042e827cbe82a4f735c9f95f2b20c2808c313f58cad84f8bf202a585650129635cab13f2b23b85486116a30c9fa7aae92610a09e2a2528b6a6e514368a28aa4042948507d3ac214c35747a99216d256664e28c32b255c978498a133a7b89591659c2d5012622c60b558c458c2d285447d11630cc09921424ad4504926e6a8b199926e2ccbe893192404939450f74ac52952ae89d25a5d86ba8605d95266424d5d0ee5a8a518122c3785aa5e66c9385aa7e27e3a849d5d58ca282a4499592d53d09393f1165a92f28a5642e98140435cc106f27e60450c9330c22c4fcc332424e3d4d714b59c3dd3f13f136cc86497e3ac4fccb0d756c55d43167192978518c933617e80a6e0672945c8772c669801e499ae324c129d79)))
(br 175
(k 9 29 0x2d49eaf25149898710232c648648624bf9592d660c98b2e2aeb989897f112979ae2144f4cb17e26224ce70a5a628092314d0f70f729c8917e1aea98c29921ee9e86b8b32d43dd992461ae324bfaa227a698d28bf4c414e648ee19b2d4ce9972fe545410d32b280a6eae8b685aa7a7a8594b550cb089394156d43574c92d664ca894530671ca99232962cc2fce713721c29d7f13b28627a64aee14361d2f1961761454f52d49c49d5b068cbb28c5a93b2862cd311a60c164c49d3126e1f45749eae624e2189b97e56c3b96d16b4b452d3b12760c6355330e0f62ac5fa8625a142c9a5e6b81ee969450ea25467869a7628c478bf1929e8851ce4584b53d2762147a97d24650c5d8d330c5ec658c32a65145144b54130626222d9926e938a59ce48ca1987405670d72ba4b4679af2f649cb99231734bcabac60d359ca9845937324ab8585411a655c5bd6d28a24e9e99b31a29c5e5772cc63493b5e1ea988b2843a82658c195314649c5f93e16b33444896a963d4c996f50c9d8658f558c39c4c4cb2c6ae84f56330d3f1a51521a62d69eaae2daa08a09ce02d55735ca993f2ce5046aada624b2832cbda7a3253b167604a697f15367459ce70d760cb1873a620e614e2149f99d282534d30d355c608d52ca1ecd58a32fe2fc3b8c917697aba2ba2bab597d19213c5d92310a604c31430a5574d09411925ac6192f3352b)
(br 54
(k 9 24 0x5f873a7e28a5192f28625e61861ad617ec0a5649c5155725a08a49cca92d1ce11aab93f0c9204549ad0ba5053d0ea25a39cab9aa17d1122aca08950452754517e334309ad0e72ae6a8969521d5010f717e5ac8509f9574ac808a12824b455d951f412a2345089f192ae830ab6a56604ac859192ca9012fa4f4968754dc1aa8092b07315625c4e898a4e5b59908b2fc5149397613a9e861902282d68a58a59272c239c8b6147345d8c91ae2149b8bf4b430c959721f4549ea1415b4549811ce52c93895aba13f29650ca88cd1025aca08f5734648b9152284ca8fa27aab822c61a864f45f8c11722a49ba5a1164057d10abf9651592ae3252b2c66642155d24e55d412a652c2a8952620b7a76959732f256c2995724e33d450449925ac918450aa2aca98a919e9e8d50891922fc1bca13d45745f8d30c24ac9ba0212a1ce1ce5996d0b34ac4b8a15746998f19e5ac21cf727619eab9160de4dc3e93e25625e7b98f2ae3aca9a861462cca883790e564409452a62e42a87d0c1254c28d50bf3d45753116758c59d4323c22c5fd571ee5b4a893b1ea2769896f25612a9b92f2866b8a2897a8648c3f94b19a28ca097b1d627c98897aba2b6938cf30db7)
(k 9 34 0x55c9513b13b55d2b2a626ea5895ac63e8ce9925148093d0e72562b29d94b0a6505732fe2fc659975742d4ca93b54c5756512b27c4bcc90dba96bc8978cf0a665c4f8d75142a6db8a93d44ed610c91ea594bc8cf2a652ca2ab636ec28988b38a59ee3ac65b6e2a2b29792fa324a2a8634296835c658a359cad92b28654c2d54b12648c648959ce2ee4b44f8e714ca2a7a14b28a575674042544bc684e75744f859a863246594155c2cc1d44b5012d4ae8a32f22ba65a4e0b35744a867a0235c6dd2b28627c8b15c36e282938574ad9592da32db74041ae3dd670594c4a2a861a150d852f616f0f54bdb728a54c2f8bf1365dc4f9574ac5726ecc89782ed2f0fe2ae1a69793d4ac6488b14b25e5350113632ca194512f3d430ebfaa62b85f05489d2d4cf1b727cd1852a6e23c8108b2fe50c979372ce24e7a89ba56b5849d3d03dc1e4d312b214608a32c65455d0d353435c69ad6166a28c913e30ea1849c7b96b31227c9b94d286565734c4104f50f752c8086996a4b52f15d1273267a8d32c64b4cf15709b4bc7f04126e59cbf12f5e5a111e538bf8cf0509513545193b19a304498b9176324b687510a4b4b28826193f)))))
(br 149
(br 123
(br 89
(k 8 29 0x798508d321c5f8d72d46089d14651420c8b15d6841d46d2921822843249f2ec5f9266749b97331e604b79851462e4a48d30ba3046b8c9134284a90e606096a514f32e615615cbf18422c53c930fc1429b8d313e3cc4585dafe1424193f29c2fc3289d1021cc5c8a71a69986982d4cd15253c2d4d362c4bcd707320cd086d0b552453c8b0cd4fc5253113f2a615a6997325e5bd451b11ae998548a2949194bf1dc10e12ca793314e668c1146274528d308b1cc9505faee28c258830e621c538d32ae918508a2a5e4fca78a91361064a949266a085946498228a4f98504f945304a194129c152649162ba2a45d9492d42a49d34217e3052339c2b45582c94a26c3e88b12a2c44e89f85d204499230f628c5485d99239cf5)
(k 9 27 0x1672764bc799430d61f43f88713b35c3d8e72d42d45389f95612612cbf0ab1f4cd0691124d85a84994e6081313349328a234bf15c5bcf50be9a6508a50c13541565a93b182354a313f1824e86a89d2c414129cc1156294508850ee20c4d8a325e35c7308907529c508b915a14e3285393a176ca83aade14e7a839a6617e324850a713a64c950bf28c26649881334594214bb1463d47d0c59762ba5f9070fe2545c8d713a52829ca51422b45c8d70fe1cc4e8c1146c285f8b19261261dc1dd8f1671425382b97e2ba6b9a627434cab17217219a158bf14626cbb08541c1423b8f509e17e5386b2d241c5c8f31364ed3f0bf39c574c12d49f0298852ec348b91e616728654d652fc524214bf53429435cbb24c2d4a10bb2ba2ca614bf1722ace7123254324f5073a6635cb79a52ba24cc10c7a9e6a858c518b1282ae8c14bc14e648b397e354508b1a5e9e8294d71aa2c4508e7182254354b51ea2fd690559ce48cab893123354508a51ea4ec6489d1469f84f8a109329ccd2a404b0ecd32822c42d46f0e66bc35c4fc8507f334930a320c4ecab1361a620c9f15d3543cd73192192548648ad0a72d4e70d348c33464afe29e0d71b5872ae684bf8831ce2acb99232ec093194e70e735420c99aca12c21473a7e28c24d070932e43a44f931286355491490de214919361762a45a9ae0675fcb38771ce48cab2fc8b))
(br 115
(k 8 18 0x66818cbf14e0ba669870ae9822a4b322c2ac2e9e60932d45f95d35459c508a913a26c4a8e92045c87485496664864d41192659430932ca694ae84a88b59ca913e2857d1722745a8499aa1562545f8c10931fc6584aa8a684cd0bf32424c684b33a41fca28950f22cc748c914e2e48105f91632c398a713e6ba6612617e378b50ae3246a8811332be55d5d53c0b56dc8b1962fd2309d067196599371455cc9195109f58c5a83988313724cc38ae90229aa79530bf0fe4dd2315f2cda71671161f853053a8aa18378cb2344497e24c9b88b34e12631ea79d21eaa685fb422ba668749922861bd594e92053315d15d53c2bab187357c27d3715f2cca1afe13e5ec99b2611653c6684d93e5249e88094e3322e8a92463d43d4b113d2d459cd555cbb)
(k 9 27 0x6aa7e3044389f9450a322c989a650c17e12a558b915a2c4d31461464f824cb517264c4e89b0f528c9d86f2665083f8fa1a630487162324668b527626cc187d26628d3f1cc27ae08ad192304618bf09f254a719319a59c748a362ca1a0e03a4bf2ae6982c49f1d299a0ec083f82fc7492a1649f8cb0d62049d9332626987d2ca17720e5f86d0fe594c08a11ea4ec4088728d6f19d0a4a7e63c1f867302334d3286a7817e51ace3d4b28d527a274ab8a10e6674a195229228498a5e1a61f4979762cc5bc2cc5a8a74bc4bcab97624c45849812a2cd5715a654c29a6aea7a0b3126b7a8a2dec0834d2f10267c358b7a6e1e44bc5a92a61c65845a0e5f449b2606f5bd330699332deb3a9e0cb53c9789315f25eabac61864f465b0632453c2ca2d5573265bc22c8116f514c286d2c65d86987e1532ec3086d0ee515330a1abe1bc3d0d311614153c3e8890da2ac409763244f0a14bc2d46587d13616a6188b14a4a9d228a16612a998bb2a62e4e90e960c34c4f16a35422d3d25e6081844d91626e304b31565f84bcd312f1cc4993d0438e663cc08cb1d250c4987d30e53d5708722c0811ccb584f34c4998310e4bc3eaba166528b915d2fc6493e28253cb7937050a5e10eb7ace16b5bc458e65f416721cbb57c3f8930d61e44a8cb17e3244f9526b84dd670a4852833b424a8570c31b4a89330ee24cc08b934c3f9830d32fcd70d72a4668699465ec59cb2a7e07f4fcb313d22cf3)))
(br 89
(br 159
(k 9 35 0xad0f71cea193d0bf24e39c399571430e621cae9271525693b0fe5a85696f4cca095709e61c5595d1522969893d24e6787528a3041849e9231ee73ace296073a9219e7a84312c39c9b0561fc2a5332ae1ce9d9452b449a9e2ae102738a5126ad8678fa2922ca514c122c4c43a4b51ea4b85f99a1ce5c87394e2846a84f8cd13a6187a84e8ee1cc978c114225cd30328e724e4f4618a528a568a732c09d12a5699e24c5b4bf0932a45284f1722ae668668ce1ee334751420fe39ccb0738cb27d2707761c6aa6e0fa3a4159330fe30ceb0f502b64b94b13650cf528c278670e61f49995d39c3f9271496a44987a8a71d44f8ab06b3041ce519874dc574eb19a2ba9784088b28a574978a73dc4dc1f4f50a939c978cf1d65f824c611ea284658a71165283f8679ea2ad8d0a29ce2fc5286517233c668a10773ace918664856c5241627aa8224626ace3a42d55726e5741021e4b534c19c5194e2ae6699e27419e4ed452b621c918cd2ae34cae9960aeace3b8811ea1ea938ad1921b433ccd1362748b2660a51dceb0cb2844b8930a48678c25185a97e2c4508ad952152399572661466585492e24c7587a8b3a8a32c9b93332432c9d39c33c3ad330e72d543093ace1346a4bf2663346a94313a55c4b8a14bd010bf1821526dc2d4b29612da50ca29824f44b8369aa73880aae0b50814c49eb0624ca9aba0971aa17ce72e42fd6b06b06f27c568a312e938ac8814b43043056722c5283dca91dc1d44dc7725e2ac5c9010a95145292d3249d86494208725c569311024ec5c8d524e17ea789d3d41416dc6d334334c30c132cf3)
(br 164
(br 107
(k 9 29 0xd51a62943dd2f2a25dd57137594a987bb0a4049893b0d368c0812ec4b8ad1ee9b9ab32668c80b022de3dcab9a51822fc3795b06996a978d55741823dd572a25949d8fa13b34c5d9ea0f729d450b550c356b59162b229e515733262f2be93b08b39c2e64eaae3324ec5944a9eeae82849d4dcde8ac86b1d2324c105fa6e3e84a996938978508e949c3b89330c33c4e9523249796f1362fc5597915a2d42fc953dc53da31aa2a61167b8f351412e539262ae13a33ca716a4bdbd0a29eeae93b08125e5e4ae8c91266186a98217e29c2f89f19e54ce718104f574d78c35441d21d4a10952d4b795317e142458612b2134609a60a929e7a87a96b1849d8c31822a649821aba1ee3a41894518650aca13a3dc9b8933022b2278492ae39c6085d1aa3ea960a50f52d46a8678f722c4bcc35ac16ab5ade49d2d0cf17e2543dd6d0ee324ae8abb4a4041dce928a2a69385cc9d16a574a68751862a45f8a51a64045da5e16552d3b0932e44bc5690128428a548b696a66cc88ba28652ce70b506133cae87b8ee594648a792e4ec5c8a128a5bc5645fa4e12a2fce70bf4045d8339a6be82eca51922a4be8549ea658549aa2ca2fe5bcd0ae634cab89f25e5f4c10f50a93245a8a51aa96828449aca26c6a8f716a1824a8e713e14a5f8cf0f74b5374cc5bc3249680a46b274f531a5743e83a982174cc8a115225541)
(k 9 31 0x968a793e13a3d43a5510ad28c5383b9922964b44695d1aa5144d13d192548ab84aa666585da0209a50496a4e25a30cae89ea9e4cc8b33c4b814a9697e7586594226e4b4f317f12a3cc978eb16a354988bf30452c933045f8930be3d49e84b28a22c4e94b14e0bb12655cc10ad2d47a9450933544dc499273cd4f12723c2ed5f19e16553c98927302574558f528a1645093e0091d20fa4a945266608f519e40824d4b12e2fe9398d15d2ecab874a664c4a28499aae28998a897627a6a9271272de7997f68417e7a95f1453a43a55d1854dc574f36643547998d1d228a9e8f512a6845d09d1572ca2a49985a9aa1aa2a5312865145753d30449c9999633d5905fb36de8798538872fe24c5a93331a3544f87530450af226e2eca294b2b6266278970cf49cab83aa7a27a758b91422a43e9922fe3ccc699912aa0833c6a95316a29ca1b325049d9372968086a8649ea969ce12f3262e4a589f2b622c2795d10e2eccf26e284539a61ea1fc4987482f8510d61fc22cad3d4c90ad192ce8679061ea9787a9561ea4e84e93e1ea28cb92ba1524a855039c811934bc4a85d2d6678408c211e5c8ab1265a8568a89927984f8932ae1b44684d0ca4cc6494117612a3e8498aa4c4c10ad0c91653a44687d304988569ea4b42fc770c94bc5949d12a3a849a8a2843d45d87734cf7))
(k 9 28 0x15f199286254b51021842acdf95b2deae85da7632c9191e7396a19e668c117e0fe0f25f9262964a85a8d73543dd6507f1361cc9f056a965045287717651873a7656c2ec5f88b24616a49a862ae504b095b0d74f4f51960e757ceb0a50cf22cb29920592d448d850aba867a85aade204a58cb1d6584ada5abf8a292d19e55d270aba6e26e504bc9310d75744dd7b1514ec35c7b93b52d7f0bf3ac5cd270e71ae458a099256c7d03697e1fc4f98b26e1d65a9311a65bc938cb1275042fc8313d55d6b05fa6e4ecb79570a5162334519670f72843b89699e32c4a8989aa17e7585a9d24ed7f1ce3d53307b8bf1372846bafe51422d272861b32d6db93d286564b797b2d24ec919ea142738d353c16a59c3d52d19259448d6b3dcc98cb12d3ac28d7b13d5e46985dc5713e324ac9652de24caf96b25aa58af9430c262c83098b2aa093b0b52b23247488115f574b59230fa5955716b5849989e87a94d4cd4f09195915a988e749d8d14b17f1761f4648c13dcad96735e39c6594128a26e5f8f529e4ec63ca28c2a6e55ca69412764b5272de798748b085a9ce2ba2d55722c27cf328616ab7855cb53065852d0e7126286ab92d504116739576642c26ba6608f286739d633425a35cb512d4cc668d52829b89699630a23c4f87f2744dc2d4cf34d01)))
(br 84
(br 164
(br 122
(k 7 15 0x4f4cb1721ee7b8cb4cc5f54f1ae58c7b93e35c798ad11e9697e27e439ee29c5c87b24e5f88f0f65d95714a1ce438f322c15a6592625a5aca593d25e21c4587d20424c1ee234d729c9f8a79961ee2864585f25a5acad97e0f75ccbb0e717ea286ba5e6484c42357325a4ccbb35427c528852d63cc5188112655c5396a0bf3dc798931962246a8b91764ec4cd6313317e4585aa0e274ab)
(k 9 28 0xae8bb1ae939572764bca19070bf27a4cd0114358c79a8a28629d3f0b9a9ec68f7034845ac63124e832982294aca8a6344993f1ee2854b0bf1f40ba9e855c530ee404b790717e4bc799330fa6b96a15d204ac87388ad68ae93b153404a185ad4516ab992f13a15328658ccf52c33d8d1e63dc850cb1731c558c6b8e708b52c4e84998214a79a8a196c685f96a4a89f852a66a689985d8204f735c4c495042d28cb13a30432c609e633652d4319233228a5f89d19680afa13b2d479a6e28a60464d37202969411832c639c4dcf71633365f5bd2821ee998739374fc3dca097d33a59c3e92f266724a2899afe3289f95d214cc8b38f706b3ac6592f1ae4ecf331a0a333cb195f12664c324e70bf35c50858cbf5ccbe93b1a34dc27a5f96b3ac4fccb25e8084cd37116a181ad3d2fe3ccc68932ba35ca19333056505f8608bf1895e52712624ea98f31d6458254d74ec5e46b3265bc3ad2f0a7af29f84eca29aec8817d792ba9b86b89e9635e4f70ad93724ec989ba9e17d8b13727e56cc986b14e5ec6954b08b5144058b0f72d57d0d716a968458a589d29c254c125a54d9d13f0422ba799531f42142b527182254808939ae33a458b99262e6d795313f51464cb5ac61d629d3b41c05d2d4d717241ca28e71e628c9f8eb1965089f96b13729d4361429e7983783799924c558b535c1d69e93716429ca312f0a9ae64ec5aab226c1e6ac8b54dc22c931314cc9697613d26e4bc4987735cad87b1464fc798eb0beb58e28968b252855c279762669b8a30f629ccf06f0bb49c5a95327e52c49b1a27e4dd4317313d3dc6785927e3ac9b8a741c28c4a93f32cd5))
(k 8 31 0x14508382295aa298d1121f44a8672023cc509ce143262a28951e61f42557d11e25c3584a9ee5f9412c64cca792328626cc589528a41cbf31e6fcc992d1164c4409571262849d90a12a27c479230ee24c9696217d25a5f88112e53c5888b276528262458970d628cbf1e62665288711e27440879ad62c4ab8731267a8514a708d2c45586f1922a63d5071421f42c42fa8392d246a2a661923d5370ad214274950f50fe7984f91e12e528246b38fe194279270fa54c4c4cd13627c4a94307d25c57c8f0973ccbf32c41c4c4568972fcb904d8cd11658cbf073b0e4f95727624c558a115a5a8459aa26e1ce5188095a2ceb197d2660da4cd43056996354528ab14e14a4fa6228648c648be8be9ee248a363c4dccd0a294e5953b1434b432c21cc5a6eab85755f0cd28c55a7a266202af9632622e49d89b22ccf))
(k 9 29 0x67956b3855a6e5153126e504bc94f2ba284b58cd0668cf4cc3d4c31925e45093d2b45899610132c970c350c1d27397d2624dca99431465ac4b9820b933c8b05395649c33c8b18230cb5050ca332c6f0ab0a349c349450c33043791e14e32ca504099a304930e719230ca587111e19c5c9491963049b13d0c14dc678a52d625c33ca31367b8b394329e798558c33ac20231a7499e5f41866797d59c564a7ac62843789314a2ae558b1949101664a8931336c98968772c453ca3167304658f334c49c7ba5e1ee2dec596316521c608e71563cc4d8c59d628296829d5f32c59c3ac73b6ea58b38cb0c6938518b525c34c594cb1e63ac9698625a404429162de30c29c518f72547588b06b39c608cd2ba26e5756515d32496a6609e24c30cc912d6946984f56552c34c9708557422d0113d1265142b8c33342b4608ea2c439c951b4286a2869a5e254e48698d21240ca3794510e4b45389312a6086096aa497e17e274608a116218208122c204ab3344e8c290a182399010bf324e706494e498539725ac58c608648cd28c5889d32c32c5692e17d2ba5256310a2d4c38ab053ccd32a2d42b8935f57f1922743ad4117964c3989730c284a984b98622c378c796a51439a4e1867a85685f9823d43e89d1622e4409590bf32466842a7650c509573dc4dc28ccb29507))))))
(br 147
(br 152
(br 115
(br 129
(k 7 28 0x2b22ec999493364f44198258cad96b28e25caa88528a2945145895254c3985996a0f32ccb90ee0b35cc27c8f27a638478cf2ac1666087f1162ed2b14207f3a417cbb28a2841d49514f35a3053d0bb132829ae16a1569b89590231ccd)
(k 9 28 0x31e33cb354d791322d4b494522c3396315a4b4ba8cb1768083cb922027484cc404e92b6554b36d4a78ad8555731d21e6a7aa632c6bb1a1763a43c8ab12e304b1091aa62f2ac8ad0de3a4a78da2461bc6909686d2cc5a8ad2e418e11e5895909a15c9b8b91e60f2658d518235c668a12c627c3faa618e5d82ed531ae0fc6687b0ce58c6589f15a6795225a32d470b32b219e554748c718213e6b9631e6584d7aa618d54ccb0391d213c328ea51c810b78de6345290102943988d1ea3395b061534a918231cbb88105f88b2a5470a52e575019d41404ad97728e57ca688b1421663a9792a65a8ba8c711653c31d0158c1d4a59591eae487a82ad471e627c5d8b93924dcc78812a43a9ee354a28116b1aea968aa94529ad082188b1423dc3a8c11595e4a28ab1aa29456da12be2c65d4d0902aea923525653d05597e17e8088b0c758ca78cf0808fa6584c8b520222c4b8a11622b46a84c8ee3a82aca33ac32cf31371cc2fc31c991aa2b653cb099e0deaa82c8995645f44f1831e43284dcad3a42049f1720de204c10bc8b153cf314f32cb30658e90ca3d4a28b164cad8ad1722b6558b534620456d631e6a3a7e0429562c4998ce53ca98f303f89514254ca90f221ca799619a458b50bf12a6a86585f1cc22c5a8bf27c6b83f9720b30e6af9992e63dcb18690d50ab2fc8b0813a44f8b92a65d82a57d2925749e98227a56ca995d3666845c8cb2926382ecb91aa31c798811bc5fc6594d2b62e6999771532d463a8e0a931c6b8cb0fa6849994f17d4045a84faa61ead68990c72fc152c69a12e417e80b3207f31c6592a18e6684c8c119a32c328bf1d428a398cb2c4081264b30de5ccb18b517e32c998589723ccd55ad2b))
(br 129
(br 107
(k 8 25 0x2744c87730ca285f07527c28e4e95a4dca995d05241f5bcd2953149082ac92d3041664e89928a1029b8830cb25c2c9532ba3f84e89f01f2d4b589705a9864798e09d2b461832ab236836cc70992cca514901f2d45e50525a5c83c8db1822ccbc89514a2643783691e22c809520ea619491322d4608ad2a62944f8a79d22a49d1375e432d451591524787489f31a5c8748275732665aca9ab258cd79791ac30e4094f41423c8298e11e684a78c216631d0114c2b432cc720a2e4a10529492ba504548a728e14a2757f07e32c4b9533a43a48f16a15a2844b986332468a797f0a60fc4b9b65d851d451475849995b16b59c2a52b1455741524aab234ea6a7a2b216a4a8a719612a5996115225c2d45495a186a28b90c328a2e53d149081174bb095414cf)
(br 103
(k 8 22 0x2649d1592e4274ac85a97d29c9f98753c6d8a50872ec56cc58a511614e5a94616729c459520bb15256d8d132588548d60d220c9788b0b129ca995b0d64f4b98734049192f12aa788337a73c519a92022643c92d30e5ac5f19a075186aa98e11e2b4ab0a727c2aa9184a8991ea4e83c972524639a727a1062e56112d13a52545079149274918cd15214ebeb1618e29e4e97927a2d2b08f509a524751592e68082b29e979152919c30ca584a797356c13a23cbc8b520256c469492a4968b79325684ea7e25e5ccac90127c2743347b27e69c549565983c95917216714a4797d10261c5593a292638a913e3345856b176b18275550b10a9274be9450c25d85d93e2828084f0e613a5389709d0d2124a289713e618809561521524e8812b4cb)
(k 9 33 0x2c21615649187b10e2ec7515a1825889684d12e3c859564bc9692ba2c4568a103a9695fcc7901256164951320d2a498609d2549e8ca2e42c26188b1524289b89567c274959471728289b9ea0815841e49d1322c45485f1722844593e06753c4e95b2565249689f092a28524a29864ac51d6131612e5c8619a24dc5488b4fc2ecb508f0bb2742784792330c17cd10971fc2545487e1763d859b7e1025684785f304bb825cc34fc304a48bb15a438b11591024f84797f1cc27ca78b3a825dc27db50ba5e45893f2b69b99618613aa2a5e176284a513f09f32ca392f13230ccd05c84693aaa88714a2646182655527a2e45054928a30cbc9612d2574b318b53459ccb09d2de12c9b8fe202514790aaa02968b3b6e15d59c5bd4d282c6828a2aa3cace5bd2f5ac4dd5309791eb189bab614d4dc979af5fc18c688b92de21c5a8991861bca0a8e1326083d5371375cc6189925e58c9f1732925342d837afe9598e1821727989f25e214828a52b65146690609f1494ac5d8564a74bcbc8c131c5688b0c713e2cceb1461963387591e20c798a092f246564a996f152688409720b30774bc5dace5bc9f89f25632cc30638c133e2b49bace32c9f88b1524cca994713e4b95629e28c668a51d226430cad16a1cc25d4509616448cbb0ce36a2749fa6e2fe4184e88118e1f4bf95916a4fd2f1375bca982ec6388329c9f162304db)))
(br 122
(k 9 32 0x14e2d43a81246396329a308309162ac34831a8e66435cc1342a48b10591962c44e83499e2845293e29232cd10d10be8a717ea49470b2249ee1ee59c588b34ac202a08c128c274b516658c969552ba514a988b29a2fc639c9524da8309455e4ca93d3422d2c4834b3217e6886394617e388a11626c4db033cb531ca788f19616a68863ac24dca28688c727431c8d08f2841ec478539664ac4e9620955a4970aa9a27b823cb50cb294328db26e514bf09d1b435c27ccb304408f21ae38e2a65356709d2ac3b87bae65a4a78b59ae5fcb326e0652d49f97e5145386d92e31235c4b9aa1a2958b592b1622acb192328e4fcc126404eafe6da924f4588c119e2fc2926d98e292bc88f0610a52fe2c9a12cc36ca30b332c1a4508ab246684a6839146689760cb12eb58a9aba61ca78329012fc4c9330bb58c31c1d12d12e24832cc74fc418bc95a26e5a84dccb17e338a38d12ac1f4c107d18e2b4608831564e84ac6d9962944c8ab2a64bc4389717e27a808ad2cc29ca114522c13332c811aa2545d8599322941e46f156196b789f0db2fc28e5f91e17e5a85fa5e1aa32c468ab31cd707317e3545d9622a608748ca387b2fa5d8db1664fc9585f9561826b85f94a20427a5d8b10bb4acd525e7b9520bb1661e45294e5045685da922c4a389912e1694f4a48792962c44b8bb3041aa68947162978b3aa64fcf3)
(br 101
(k 9 34 0x608fa27e25636c4f8f315a51c17e95ac661c33d530bf15a2ea3ea7e13aa286785f8fa3385583e98e608678bf4b5411aa5488114d0c70c12fc568a110aa0a9209209729257479947504c68bf2a55933204f33c2b46905f8ce2ce4a9531424ac6388525a18e6a9521b62549d34418e33c5486789e6889728a2946087b1e417e27c3e95329a2b4a2a920aa1023389d167254d10672924f4691531e4524cc8794ac33c274a30ee1fca29472fe4acdb14213a4b8cd1829982b45087527a204d113a2ce4fc7d28a5742fc5e4a9524664a0b620bf1f56919a3042945f8c22a62ec9707b1e413a518588fe3346097f28e6d84789e4ad4f0274532ccb190112e4f43e8bf0b32a44f92b3a415f4fccf1562b4275491d2414958a11b63046a9861610b34acbf8d51424f5330cf097184db10a1664a81d236c7f0b62b4958774cd4f09d20c3044f0b31ec33cab0db27c1e4408951aa5743988515a5e42c8cf1423a4c311e182639ae26e0c72945f96326630c254a31621cc791762d23485ccd12460cc2f8c71ae3cc808ab176294568a12741a2638927542542e64e9a2334568a1162514308d5092164558bb71c27a668731554fc798d728a2943e8554c71ae1cdb109d104808bf312354508610922ac568b11760f22cb560ba6089f8688ada7eac92312e04130c599b626e518591562ec568acaba4084f55f4ac27495b3a0aa93ab09232e651c428c71622fc558bb1aa304a292b2822b450a5a2564057b2ba1cc5d8be1f4428ad19a254b18630bb1fc57cdb0b653ca382b9460fe9b895a6613c36ccf11e2664f8bf1e62ba918a38bf27e48c6d88519e4b4399a208d23cb12a42aa13a6b99d10e28c918b12ba5985710a1cc809472c623c528cd18227e618bb17e5cce90beaea1845488f14a26e5d8a32c631c958bf12b1521d4d50492ac59d4525a075274c1524a7)
(br 150
(k 8 27 0x13f2649b9025cc588bf2965841d47927a27e13f28e56d6b35acc8c1172ba86a94a102a28a2baa1022945cb822d64ada10c7256a686a87528a4f5950b5a7e3dc67b0e199162b48a71822e4690b11eea08e095929a16233c28cc736a4046db322c8b494129a5545c84059931a2b2408b5ad2304990faa9859d4114a3046d8b934a54c9b8d5256514d0a9229231c7b88f1ae16661859a822c4da93d0692fc5ad2b32a5a8809552825845396329a5fc5c8c11aa1665d8a128e20c6b85fa561ae4dc529b627a1944592b0cf0b336c418ad172a2895a7e1165284f8ee26e3059312b35435c85142b585a98b52429cf32a409f14e5d8812d41e4408993acad85895a58ca38bf0b515230885149684214c30bb2ce6a82698e17e958654b526e6d85ca7a0d52cc9f88f2ea214559373ccd1)
(k 9 29 0x13226e638bb28e7586393a2e4b195306a9662e49e863aba20c1dcc3176174d71552d22e46a94515651c5297d3dc1e47b15f0f727a5bcd74ac6344e8b5059ca71ee25e6b92b1472fc54d4b554a7895a8a4284cc30b1a6644b8b308f1d4678bf29e2e81eeaab326a86a9631415745fa0216a1d4db0a15e4515c90a11aa50457d455a46097513f1410c71d436c638a95f45043a8e65dd7526e28e9986daa62669585fb720c2429a11a15742a495933514182be9a12f2a682986109f2d4ae88f2b61d46193f0bf31c2fcd10754dc1727ba565a5550612f27989594f35435c22c6797e4fc95a023484e92b1aa2cc9f8f32825d46d94a2fa634ad9a529a31c102aa9a253c4a95d1a52945aab2099344459752aa574b387f2b622c9789517e539b62942ed452a61a25c822cbf146639012c62c69585f8bb2a42cc5fa7e0ad2fc508d11724acb18bb18e6185f874966116638db13327419c748db2ec2e4a28b993a97829a566b869cbe94f1a24dc5c9775d4a2ad21ae2fcd50b91aa30cf305a9b62aa0ea24861344bc89b90a4ac2ed451560c21d4bf0b52ea274328d12a45d4aa899172b48be8b513a36c950d1354f71dd49))))))
(br 158
(br 176
(br 104
(k 9 27 0xaa8ac96908f0fe204f532cc78b3154ba9790c72e4568b110e2a503169574244439472ea1ac4ea92196ad8b392d20655ceb0a910131d650ac8b913a6245095759c6594130c0d2b38a118e1ac284cb16218e4e86395256c3ccb30f26a863830ca757c548479371e49509505d8de6a8c912d1fd2b0491422cc4e84e8831165a4bc8a11e432cc919a19a568b11d432c0961ea4088331e5d45492d59ca392b0de538b32ca18ea481e49d18e3a8c927c2244e8a92b23ac969b60a309f2cca48ab116324564c3172123254eb19a2c628cc729c256539752ca6cc808db20648d371e69f8338a31724ec8188f27e8285646725a11e7a8d50f52a427ceb19a20aad8953dc29c3489118632408e518c9162658638ea22c568b91ee0cb31658c3245588eb388b35e60c5c93b2ec32c244bb18e4dd7312d081aaaac848a02524828d526e598d7880966ad83c8b318e3585d8b31b656c568c92025499e1221965589506591e5492b09211e2a4f70a92e4828588ea1966184a98e2ca668969d636cbf)
(br 69
(k 9 27 0xb598e2d69f96636c55d070955042cc959d513e3a59509f92b28e505c161c31d7915f4cc19eb58b119a3dc5d8f31b6654704b32824ccbc9d51923a4a70c12be1666789f1868186b4c71763cc7b8e7206478754952fc1924fcb198e5a427c9fa061926d86d97e27ebc94710527e2946a97f17e95aba10214e819722b20b636c3547a8b940dad19523c4a8f716b2f24b4c72822fc3545f860a0636d5d05d9b6679ae0599ce5341f8f728e28d2b2b60d63f86dace55c758cf2f216705d35cb312e1ac33ca72b605d99e5fcb3256d186b93e0cabc8329d2505030a2aca5f89696b16536c73a7e0b339d5d20e25635d3b0818bf0c49f94714a3341f85b0ee36c29c3b8ad1ac951421ae40cf5040a06479520d76357525641c6387a8922fc3d469504759a51722ea998c3142354a29770ae8a54ec99b4234aac94d12b282b28a286daea534e9059aea35cc88a7302744dc9890c96b4d08a125656cde9a528a354bba5a2969f86194557d49)
(br 97
(k 8 23 0xb940c5fc638d22845d8a317f40c5a5550b92b4a706a92329d0159ca38758b356c35a539493a436827cc724656c5250141c3acc90b33cc33c8305993a3a45245256509d5544a9051aa5393b2b63348399615d133204748ad17257d03141266a48cf0674145646a92a6b865875a925f857ca4902254488750fe334575b110714e35c669651e457c33a8e4042d2b3afe10e748969922fd2b07503254935a538a31061c45993a41c5f95d1621ae6090518e2925084099a254db)
(br 83
(k 9 35 0xb3055a06808d715a31e5ac439472ec4fd2b19213f574b590726620c6b93e192404771013cc4acf70ae9ad40c808b31ee41d890cb26e1943f969122334588b336c182335b111e274a39411b62ac448ad1624a8ae98e12a2d6d8af218e28ecf8b10aeafe3ccc12ca758ae93f2ea2c4c39331666b4489aa06db1248cd69a120660c5988f704bb93b362968b384a99e56cb985b35e4eccf8228e092a2c50312d2c65e481a7e23c20d7f5644b48197207a8e95ac6d92d1aa415ad2e6654ab8cd2ca1349d9410d2284c38acaf2af828cc70ab3d4418b92ca4b4bf0648693d4d28893662b4408b91424ec9590312a5dc625471aa684a69652b217227c5f9591aa13a6794b4cc565811755149fa9218732c819a1514a68570f657c5f89f1aa28c40c8712e228891061aa3b85d85988191a274438a31123dc450b319e6a83c8b606b5146920e1dc5f1892461bd5145f2b2e686a8114b332c4fd030cb6fc204819ae33c330ac996d8832aae27e09f59440cd71957903f99640c0f2658c72ae274cf17e4a8b5945574535490b3aae56c9195528a254a393f2ba5257515d2ea5948f031d2b2b2324809472c63dc6b9492ba2289faaa1961948d31a6b4da9750ee534478921aa1ee99a761b51654dc818ca4ec6444909a114a69551031745552b0951664795d50428ab294d0652cc638f733440c15d3f06788d0c45f92a35432ccd07b3523241a9572825e4ba86b92a2242e8c131c5048f069125951030ba7484686a98e50832c810db166328b910113a638830b32ec1b6af89f35c40c5991e1462eca11aa27e1e4950204673266b4a68951426bc8196317e6da661b67b8b2a924ec35d5d3d4a9)
(k 8 21 0x33d0332c3b86b142334488eb1e620c13e4e9ae35e6d83397e13a8385ccbf93e2925f9071d2608678f20e9324798d73dcb189b836cd72b213c5faf6af86489f15f39cb18a31ee36c6aa5625659c3d4819572563ac519a357c0a92ccb9883172324b1ace4dccf17e28a5949da922921825f9555fc4ecaf9491d233cbfa9a2e648d5d15541c52452436aea206d68b4a0a5647485fa56292528ac9495943255508918e4a83b84a8d740c838bf2565247b8aa8a54ec608c6a5a175525651d218e50952a08818cf18e58c478f72ba3ac5046d17e41d792b63793f)))))
(br 128
(k 9 34 0xa740c5d4cf30a4bc9989932a31633c68923132324ab29e2d25f881b5241c57d5916b2b22b2659a71a26b4d49894fc30c5d9ae28262467963116204d18c3081986d08baaba4fc4fcb50b512a6894729e2beaca921632946488128a4ecad95651cd4985342644e6969302c58a0b621549f87934e22cac8c3346292a786193a1454fcba88b2ae5655d23c206148812ba724d88689472ba41c6b9566a49fb6a0b35cc6595d15d6a42ccc910329c5f834e81966ad9071414ac5a5671072beac868865ab29f85a458d653120c2ae8bab922845044e95232c504490b3345a715d684b39812b2a488198127e504e19b52caaa8aa9650a516ab48c91026b45ad850d156c5ad811814ac5554528e18d07562541352694c29a1302a482a94157468caea7e1a25d49f9631e58b31c2ea32c50ad22d214eba8c31022cc468b53444a8618b531c40c9d0a1164575ab0c756440cac9652bab18afa562b241c6589131629cc48588951224489d0d29f85184e9026b4d49a716a3126892b12a4c82ec8128e5d4738c714f5cc4a8bf1462cce496914a56499a926a8a38c0ab2524e90c72920c71a2a493a1ce5255f09d2922844b8cd1ae798af8d115f5d4274274c71aec78af99a13a4fa0620635c66a9e2065252d16525a166b397e1d62fcae8cd1032ca41c4f95931c748f22d225a688e9246564a499e2d60f520627cd159c6b8b361c30eb29412ba25aafa562d239cae94f2be29c688af9595247a99324640c799954fd37)
(br 160
(k 9 23 0x15214a1961465f8cf0cf2ce4caea3d4508c15248188194e2c64f8a48da17e688a3aba2f2918344cf1ae2846695514e4acc920e25a1665d8b597e2aa65851a8e2542d6b18a317e4f85f8a39962ccc10b31965545d8c10a95ac16a3487b2aa2744a9b651c829ae13b6055d0a341c19236c529524b4a386897e95896a46558551921461ae6598263c5083497611e4e855a5a2d4294649661aeae8399162565543988b1665fcb59a233c3045aa0e1ae41cc310748da70c5afe55462cc920e51ceb31c749590f512a0c72742ec819b65485d8b257423c5489d18e6884e9322ea1eac39031ce31cbc8aa92a2cc550cb1762fce91670db61d691031bd3024eb521b641c1fc639731d241c9d17e39d2b0cb17615a2545a8c72742c95d35c2fc6f46729a53cb48529d62fe549653822ea336c094f1815ccaf9691d64e86bb661ea958b2b52565490db13a3d4aa92306717e688cda5631cc90c92d679857cae9ce1ae4acaea060ba658bf19217e7a9230bf36c40d4f17f3cc5d4598f52062a44a88d29a3ccaca926081d4a1165524828b512a1921bd8f0bf3d46b8668f51926d8a4ab2294738599332d65fcb99494ac345233dd37)
(br 164
(k 9 30 0xabad241c1070ec5d8c913255c9d95b166b498931c6586aa562b655c959ce2ba51c408f75cc6146a8cb1663dcbab4631e4ece09bf2ae57cd78db52c2fc51d7914a5c8830a12742aebca9a2ca35c83859abe5345fa9e3a457c7990353c5099737e6f4c08cb27e5dc9d95b624838abace64cba96915d20ed094b03cd735e4d393b1964fcaf95b02fd732be458db2cea7840993276694d08a15a4166b98d0abe65d2f20eb2857d890b32ba33c4e8bf18eb996920e5d5a30bb18e35c324c11426844e9864ad45066d595cc6a44bd4517eb292b1ce55cd694d1b6998958f728e688b28a51922d2b39930a558c30577081254154c71636842950315f6fc9593f0b92f26886485a4d130a515a12ead181c52058930a634bc9692ca60c1c84b28aaf8d10a13243253f2b6352ab9632e65d55d1a106a98557d5d2e69d8b489f9ab256684b194aa686b8d114e35453cf32564fc63a8e2ba58c5f94f1065d49794d3262cc689b625e4ed3362c3d46fc6597728a5a4ae9660db28da315f0d73050302d4c1625a11655cc40d590f5196838206af9833046dd7955c2f2acb2613e2f260a66182564c29813264ac688bc9652ced59335343425984fd5940cd58cb2564cc528c91a2284f305958336c36d33075324c098518362459d7316768c594f31671e63a49f96930a6257737e64cc7aea18509f5d4ac9a12e6ae90735e534bf853b7a33d3b079992684c08d49a1372694c098563cd18594b32ba2fed18f3624959073261b6a68a29a95643453b3dd3705fd6930ac597326e7043a9a5172294b39452ea6252d)
(k 8 26 0x4ac5149ba7e30a6594725e5cc9d9630baa8a35c9ba06152575a10a95342fc2fcb928e1d44e96a2ba334c29862562d4e28c96b415529c99a060c729cb29873025e46588192d33c2ed571eeb3840ca75744cc6d89992d30a5749d8e712a55d5f35e04e9768199e326979ae206a385990323c09d40cd714e32c6092d30c36cbf0a728e48cc18e72f22ca6195d4fc5cc2e4d73cc32c99a0e20a15b0b596696aceaa8b5aca1814b57f1452ec5ad8330a53c3245e57f39c14eb38bb48c32cd70d15cc29cb98f70d166d5d18332659cf30d130e4b53b059555345330999b664c7994f2fe60c9d8e755c1969f92d1b64cc5b1ae5a96912e4ecb98a31623ac5c860976182a78a7b0e56c35cdb19a3266586ba662ce1ae1b64f8a31d668c7398256cc3b3630e57d550c109d264c70b54b421c9694f18e6885397f4fd034dd59)))))
(br 164
(k 9 35 0x17f2c26749b99114252da10f54bcb39751551d4529590a31ee51cb08a910a284de84533a2de16a1a5751d25949582145a97e1ae9786399653c958e951c35c65aa602ea8e638cb19e2ecf504a9562d4489530f516a458a10b31464e8e95f410e3a46f13a3985d54729e29c31d071d63cc3ccbb0a933c2fccb05497d5d45d06f2cc5f4b19ea2aa15251c448b315a39c438ab19eba92f31658d030838de5544394b16632c5f9a218341d5d0638de9f91e28e17e5a9ad30659c50885296114c6a5a80816a518739662b4758b29962ec33d0305cc27aea5498e27e0e8b382798e51d630b30c71647527628431c508e299629c838e61ae206638aa0c7164548ab5f439c758d714253c568839522ec8b05a91e74a022ca9582a4c71462444c8eb29e4ac838b519e4e95d2942aa638bf01f9ce31c35c5520e3cc5f4eb0b31464e8ad5d45545fb6617d2fce913f5742acd499e345370618bb13a584d1244b32e63ccb18cb1ae30c5d4bb0892742658d35222d990a56f45683296a2aa2ea4fca796735258cde96a166459611245bd5d043092638164b35f50102b50119e5e4c685d13a488bb2aa3dc518cb12a26e54c4a955164639071a2189811822a474ab20598892a623431d0314e2b47592b1842843448913215531d2f0c72fc468ad66422c529560a511a3ac558c2554cc8a10c420c4787d2a41ae23c0c4a3116cc8acaa63129694b0c2428468a51eab0823d990c26b4a598906a6342c9530fa5f454ca51ea31c650f30bb39c678d713f31c2aa5186714254a6e030aaa518a914a4e82644e88f1d627c52aea2ece9404c08911ee304c95041d47ab4a12b684658b31221d47a947312294978d735430c4094b0b54bca999314a4ad850f50d49531162a4b18c11763245694733a6349d5049b8c31426943a98930a6d8a38c316635cba96726e504344678bf18e6d95953428545)
(br 150
(k 9 40 0x2ce40c40c9f94b0ea31c4f94e2066d87d0a72cc7996b2a61a22ce12b2ceb49aa694b28c3854aaa6d861ca761458855040a565ca9a2cadc86d9372be3cd3f1653241b632695aca5fc799772e658c508b12d61746a9526958735a325892461aaac8aaaea089204a50bf18357c6885722c5ec9594d4ec2563ccc28b312b31c4ac653446a8d714aa995713f2a66846da9613754cab9591e63682aa9594e52c349572a64ec7507b8959b6538599ae56463859a7e48c799035141ae29cab85497f35e36d4d2765bc9fa565644798b56d611890a90134b35843dd7359450875162634c09892d2cc97f1611995958b1616a4d68c59a251ca9a82045ad648ca9941584ba8b91035644ad5b1a21859d0b5a6e2aa594d4b0e1a22e94d39a194ea9ad1553545557514a1655159130a4c80b12b4c496520665d55564ba9ad0a9354555a91552d6b48a53222d63a8a136a2fe458da9911b4c2b2a2d22646d445aa63449d93f28e4bca594d12b2c45f9452ea634549a10589a2aa854b0a2041a25889d0c21d444947132538c497256cf5159312274c68b1132734e49b9013a688a9555376a4ea833116284da9ad0ea614c88f52d43441b6b0a7e514368bf16a3546b98517251cc313f2c20c914e458d713e204bf9913165bc9787d3726b4c49472962962ce53ac2b5881b4219655ca38e74ac28431c679524bca58458659525f8678c71922c4a712b63c325230bf6a4284691ae51c5d5891911654114b27e9b8c58bf0bf3d4a38ba9965cc52d9d0855545984e8c91543d52b13f102244569571624bc54d8127652d671696440c9584855042ce2ec43881594a58ca688a388127e6a42565883c97e1d45089fa5e32ab385f9ae505690b25a89592f17e59cab8a3b2a6b451d892822ce40c69296618e48514b3875306c0b322d4d685ad995946152b0a9aaac499127e20459da926501)
(br 192
(k 8 30 0x2aa1422c8bf3262aa689072a69b860ac620e638b297526436c819d22eab98b29ae634a381bc31cdb55436d9133e3a4a996f2fe294b5a5626e36ca984ea0e5cc2e8a52d617e4c95928e316b2883af22f26ba8a20e2de4ad656b42ca959371b54109d5f41d29597f2c66a569024b1a684b49c135232459d652f2ae84acb18c30da5e4ac88f2a6a09032d26b4be95d09d28a23c5893341c918d5172a7826e6d8b5b222565ac9d14a2a6bc895a065a54134248cbe8b92b226e23c6a989172594919792b2554be8d72baa79475342d6ac97956c26e7490212b3a49b90329e564bc8b914f55561414c28f5)
(br 130
(k 9 25 0x12a5645a52b0a75742aaaca6e26e4485ed3732474841cc34fca989f92b0c335c598aa9b64589b8acaaa1a45092b2642c2ae9792b281881a6604aa56eaa9e0ad32cb28aca0655c509521792f64acae92f182539691621845bcc311654cbb1612065cc54953266a38b982beb38448cf344a7554758599ee2fc608534db35c1525d8b32c2254a50a931c35c6093216631c998b39a2bf8548db29aa9844aba2069f82fcdb18eb28b299615536d372a62c43095230c164d728a1035355d014e65952cc912356c48a510358435c62d651662a63e94d5a44fd3b04faca5fca793f2c65bca99610d75a4c88b131ac784e86d89915635ca12767ba562ba2ae538539962fc3686599e30ce91550ea20c748892f2152c68b1aa61822e8b10c15ac284d713b2442c54f0cb17e344ad0bf294555370a12765847493729e62c60a7e29a14231cb48b10ba548990c713a32d651821529d8e94ad0750427e32d690962cc4ac6f2a41bc554c8a8a4c957312584b49750da0964dcb09cb2aa63c758d711eae85d5613225289596531a23ca396953c2245d504d097d0b5b22634b7975312584d097d28e2e4b4a9a1411dc608b0a9a1e4448832fe23ca78cf1ae2e474a062564084e9532feac837ab62061e433af273985)
(k 9 23 0x1ce2747a8991524ec508cb09d1d65745756318629c324b30f541c664549420a359c3698d2ba4284e99663865b0e59459c3cc6b8bf54c2d5070c929c31c9d0e91921ce5489f2cab08638da458670638ea32c2445f9ea3241327a84c89d324191990c45d43d4b15a45484e8a92c24a84a8cd1462fcbc96926e2ba7a8ad2144dcb516337a9d846b1a0c90ab22d6728e5a49baca6887486593e1bc4c8c909d2cc4a8cd16a20e638558c722c41ca70e930c1fcf34ac1963cd7510a5cc528b52ca2a47595714239cbe92f1ae2564a94553c30c2a4ab5845d54514a5ac9d8cb0bb58ccf0a71941662a98e54c1b47493a28a18d2ccd898e97832c66ae654cae88b27c2c216216aba8cb17528c9795933c7991e1964e84793e15275a9e62cc72d22b4a989512e63c4f82a8a728c588c91d214e669651e61d6a7a6e29e3ac618678e932c4595361c29c3356f29e958519590ce2c4a79870a322c418e90a3324e709518e274d740c594ba8b09ea07ab163f83a8c75d428d65061514cb0cf22c41d830f548c23c4e8a91562fc5a8a114a514959661750ab584a299e294a39653065ac4e95313e4ad0302a45899e6a44c8ad23c2b85496a4ac838a119a2754f0f54dc4ec819d60b540caa85b0ee5fc9b92b20e2fc2ccf51424a82fca90a33245943092b32c2b45492a192378639d625c4ac8b0458a60fc4e8ab1465a89b89bac26784f8bf53ce70cb3cd3f)))))))
(br 149
(br 152
(br 123
(k 9 32 0x16f05883a98e54c3c8a5092b492f2aa2a66d9235741824a8bb14a51d610ab1845bc6393a5345045a9490c71e4da88109d344d29ad15a584a68a54b41624fc9784ed5d53c69072534d504925a354a78bf15a2d48505aaba668978d54f410aaa816ab4ade9694d27a2d25d94f624524249612a648c529052fa2c49e94d58c1424f44a8c715a348a30f221466a8a0bf345a10e4b1a998aa85a93b28a52569266276ae8cd246535510498a99b6524a78969aa2944b54716f1ea309635a42de54ca794931e51c1cd2d0ca2044e9635a58d0c14cca885749d9475a496b4a4f427ab8a8a2e26692316f41451da129a2145c4b393f29e35c978db14634d5d25a134b78d16542d46092d35439d4d2920ea7a9a534213f5bc688a715a53cb193314a5346093a16a0f232aa893f25a28cd098e524688739aa6944e8f5214694cd16d414a2854d5d2de5344f84e9b651c66962cc81025a8a54b4b68950da3d482945292694a78d127ac49322a22ba0491d4991aa2c41cc54d5d304d29516644b4bb14d29236ab68b117653cbe955624544cd0c22a2575453924f43c8b216f25e33446955574408c10ca22c6883d4c7184a08b126663c31c28c6f20a294d092f0b12ac9f0b158451c979aa0b139ca4a9e0c727c4a96329e3048292f1aa4e8638aa9564b46a89d0de3446da7e34e554ad8d7182334688d52c64bc6a49daba534a99334f425a4cce71535744cd4910a5f9522de13d1aa6886d1525f9a52c65549d8530bb18220c5489927c355490214bf28c508b31ce14c4fa663cc39ca8a9e3461a69d99517e152738b32869f8d08d71522cca68a524653cb9a5e266525050a725e31c4c8a4b4aa287396f27e399722ba16a5445888329e274b09a63345c933155266b98a796663c6082cd492fc22ca4a8a0ab2fe668505452fc5c9ce17e39cb792f29e1144a8a9654e9)
(br 115
(k 9 24 0x16a4146a8b093e09eabe2fd5d17216a6855f2765dca6859b52ae86f61c608a195f5f4c714148c0eeb196717e67cd09230b1932d38f322c13d0cb58c2fd4331c6b8731625845cabe5dd6b0bf91653857587312524524bb1d2a88a995163c2046aa9e14118eb39a10c722ca489951467c5153d51c2b4748b117e22c3283290a2cca78b90b09d21024589f3522846597d2a62c4559761824c8608bf2d412a414a9199264d504f9622bed49771d2264730a90ab57c4f84b29e29c3999a0c167d494cc67c67c5890116a12c4d97e5447495b2d231e67c544b92da534c496959cbf8c7ac62465fd5d64c13257cb315d2d22be549a50dcad66698e584624ab1960b55aca729e17d2a53316b524166b59d21521cc658932923cc748c136e33432cb106558b6345f4f32ac62d610ab1823a5335045f4415452c25fca49690ab3a44cd8b1aa4f45aa8e1051cc5f8851a531cb916718e32c668e91723cd3b4fc4fcb096313f2a4428950fe5349689999a574a88669410ab2c5450a7976aa9950a19565a88289f31d03)
(k 9 33 0xc9830ade69a7e27eae973176334a98a91472ac4fcdb12d167196b784cb262ce548bb05da5a544db1415242f65fb76096c393b06d94e254458b51a230c698994f4514cd13d4141965ac930a61b6d7854a7a61c2fc9b25a214c19671161935ac5285256b574a089d28c60cc99662be61858ca18bbad2af8e63465246da8e292558b58db34c36cae86db4a4c8c1a762aa525050db3353f0db0d32aa2da554a8a7e41429d4529aa48359523345d8609360d25f8a48ee15d2953b4bc3469f81254954412d3b25a4f4b90598aa8a0a8a544618ee2d468a9a544b69550761ccbb93b2862e42654705e1f4548c58ae538a28e1aa2368a8a92292544294919510775aca69776643694527aaea5e152332408b494a5b43e94d28e154a899a32ccb85f15d28a24c438a319a5bc29d052fa48c58daf0a726c659970becf8409326c49d9692eeaa9a72e256c5454d2863d45293d152584a28a89995ac264b51552c25b4609ad2d6a08a196929a504a293d17630436aba17cbe99f59c5342655d5fc28ab79a12b6554a69494b50331c514e91471b62e6598b492d16f5ccc70c722c4b42ed494cc544730bf2de31c408b907e3f88285fa7ac384b56f30eaf8638c4ace36c3f9ea292176a8aba05ad514bd4936e25e7a98d0ce504d293d14518eae8bb17361c4f4b3a5a4ccd30c49eab18a898711634cb7a7627a4cc829671d21525d99616a29cafb1e1d22a24cc32d67172b793d40cd70b997e644a48b91822cc589831022745393d18f4bc4f88b19a1cc819e61a61321b428abe94d524a987499657c508f517d2be15c3a98d2a62e44cace09d3a5331515741bc998cb36c2ecd525e2a25f9ae25e9d8a31494fd4f)))
(br 150
(br 123
(k 9 20 0x16a4f9532761a66bade5146a8ab0688731bcb90db1842e45a97616a3f855916116538398699a22d45c8d51ce1726bb1e0a30fe6385f1e639c16a5c969176224d30995bc3445b49f5945284db0a3557f03993e998c284d85dad660cb285ab0a28eb8ada1929985b4aa9722aa2c94d1996145599119530a4486494530a2d461199112c4b025f82ed6b0e66042ec4110636c2e46d16517e1946a9a22d61aa5d9855a45dca18831b667cbf87f1376049fb461a21ce6486d8e6295331b518e48c698bb31254c4f0d4aca55ca193705fafe4fd3313367c0bf214a761439cd513f554a91372d6b784fa76b085c55510e27c2cc6b4d10ad29c548b90ba342bb84c8a90ca5f81bd6f3556b07ab42a686056b1fc5ac5d89e87527c624bf29a5a8b589eb129f84f9ad2d62aa9b8b5171534bb96116d4fd330214bf5ac5d8a7102274509571b62de4f93f5154907a90a5a43994d1931922fc5b569276225532c229459cb8a8a17e30836c9f1ae2fcbb14d192594b48b4ada58452afe16d2ca428518e6514db86d2c23f85a4f528a5853f16527a194b08b38390c22c49f96a5482256f52541)
(k 9 27 0x5481a6a28ca61c2ecd116a2d2ad8549822664d8b5a7e1663f8689469b9630a32ac1f54114530c2ccd50d522c0fc5197227e2d9b660cb386d83f13e6d8892a4a30db27621854ac628ebd85496a2cc152658e60539466d97316b54c598734dc458b385f952688538b555c524c096f18261867d472fe1cc6897b2c66443458313c33e30cb19b6db85f8b38991370ce28cdb13f2e49d90a32cb19571660be0d69f8e6644d306d95f29cdb97b2fe13c9d9631493445f88b16a504a88c31a69e8539471472a26d8a3af628eab8c911630c5c9632ecc70b4ace2643d4b6a825344f57f0f2554bb93b2a226ca29490a31965253714e1434f49f3228189b854a66554a08c332221c5394727a34ca19e60cfaae6ec9baa21769e85da8264c2ed7b1430ce1ccab987152b3827aa4abeb18a18bb29258cd89a32d6b08ca8a8abe1b6292cfaae51c275414cc654b494930e4f5911672664585055f2c2324c88a929214357ca893e8182d69eabe584b784f3226c4999a32826989e99111634c4f9670f2504b0b1e2865b42d95118127a459772f62cc3f8c30b334cb08598ce26e7987b2c65f9ae172354b110315f27e14357c9f94e9e89904f4bb1750115f08921cc71611f416559c5290ea0853881a7a3c89f8a0a7a278b48afa7a14e5c8d628a27e6a96214e10a9f8c711635c6488327c57c31c9f1724fc6b8d52d44fc514a3a0655cd19532c6a4827c5c8cb4f4d48c91a9192544c988513a3c82e9760fecca660598a931ca2b124cc524ad156266358c3a8e29232c0cc358b331d9f1670a92e422cab16a525930558c72a53f133132524d50c70ad2ed372fce7))
(br 158
(br 95
(k 8 27 0x34c1aea486b0932ccaa8a49b69b8bd95259c2aa69a0e0b4a8a308d52c227ca386912a0572929b8a49aa1aa45aba15324d511052ca549673dc5dcaf87babab192f0558a91863cc6aa929f85287513222cb19710ca1b45c54512a4fc6199a2a25242cc1566b8b313f22c35c350b31c441cb28f628c9307717c52551092ae8a89722a2d7824cd71725d8a8aaa59c4fd431613345498e161554998bb2a62249b8a90653240fe9b9d22926a8c3286658514bb05d9527b85492a282156b499a15215255ac613f4dca298534a3343a8952ba2d4538933042a460ad64fc538670d6334919695146b95529a57ca39412ba1568397f16a54c8b0890ce26c3c89927e58c7b8a512a6a84cc49a8a51c9f8550ea254a49052d2554af9410654dc5a95d27c286a08a0ad22cc808aeaee2c6a88598bb52450cbf9772d258cb0b021492654514332cc709f1d23525493f2e4e7)
(br 151
(k 8 31 0x2d4342c28b598925429d71286169614a2a7626eaeaa216ab985aaca06729cf50cd8f51a62e5a12463cc6d8c9344206639aa07aabaa896b1b6142b2a0e16928a324668bb2863cc7498f5446b8f530c5482486d8b304ec9b8e67b892b99ab15d5442ec830d72749f850b061ae798e0946145124d30829a636c9f8c49712a257c8293710628c9f94e1fc79b36326d78aeb4628a29d0315d1ea2a49f9692e24ecb51af2766880926b8d11423dc6a87ba8a5456b1462ac418f362c51cb587334c5d8a91563cc5294734e60cd713a354515bf3164145195b27e68c6d8d1206318d793741c30a699d22066194d52440c6d8d716630c5a8a31a62ba36cc793b1ae338bb2e650cb2869a92334294a90ca3124e829a548a131d631373a4414a8ad2a081c5342819492f651d8b1512d2ab9770db2a2a28a0a6e2d454466a0e638d18a3ad26a86398716648d3f1d23cd01)
(br 159
(k 8 21 0x5a45954531c48c18eaeaae192b28b499ab08c4aa20cd544990a698e5ac41d654dc3358f0638a716a3055d3d42ca6397216141c554cb31e2ca7a8b316a344999522c620a41c3d55f26eae9b735e20a41d930cb34499a923cc4dd93524b299b28a1455255d1615dc5a943054a92b48a4ae23162d4a2a8e3167a95519a28aa89233dc1ee2d44e8b919232c4f977284e920629220a20a7b9872ccaa8a120220227c4598e0a531cab0b318e4e856b2a2c45c8cb02a4c932c4c8b91aa5253316b19221c4d89f1ee22ce90c11d231c4c8b09926686a8598ab62c9b8a50d56cca38c12465a8aeaa229228a6a8991494cc549950ee26c29d6340ce7)
(br 47
(k 9 24 0x838a49513dc799731961ee738bb0aeb16345571576bc504e91861ee36d331571eea38a3a066ab4ea886ba923a430d872a22c55d62c544b9147274545532c220e54da310728c5b4d3053a769b83556d5ac1a62ed3b50413aab8f5362404c3874a0e22ca99616943d49d9a20f5282ae8aeaaeca8584a0a76548ab99a157524749712c2345770a91772f65747a9ce404a8a66af9450a98a341c458b31a234c7989b8b31d25a4f70bb1a630a598e91165cca18ab27651c65b660f762c4ed5f0993246386f39c41ca888b14624c4e8b9176604c30c735c29c55caf9ce51d031571e62a2738c31aed782e4f74cca2839d5728a50435d372ce286998525332be5d9071a228d8f1030c4ac229222d051d260ca98d10eaae8c329a152b586855d654b8852a0220a51cc395f36a39c55a8218e4147ba0e0f71ae41c518cb2822866394aa8882882a92998508a91ce18e358d70d35246190715350c264b32064cc5c9ea20255c9d973106106738b0a0e2e451c739d24dc3a49916754451d532924cd4567c9f)
(br 199
(k 8 19 0xf70f715f61ca896937e2beb593b55c5ad4528213e99ac2b9aa226c799692765146181cc9f35c5449d95f28c998cb206b381d2ab9452645acb530e282548cb1412ae5d84f93b34436d3314140d371033544cd77081ac2505470c28931cc2accd0a319c9989b95229235c619412f658c99976404a19070a351c265031aa538458bb1532d650caf90758c58c5d89e09b19a2d49f0bb08e3a4c1156398af92a0648e64f96635429c99899a8a658d716b163266af97f28e5146aa065dce7)
(br 39
(k 8 24 0x1330b357c65ada5447b9812c63ccaaac21dc81977246176bf8a19b628c698c31ae03f9ee698e718628c81a8e2aea28d504a9a62cc57cbb1362a26d93b0de32ccf8d70ab14e73cbf8b930e354658d340cbb8739491526046d9652ee5fd330a1344a28a34dc5a42be698f72a650d471ae1eeb1864d472fea087baa2554a28c389d95f2a61eea0aba2be808af8b3afe555470d0abe534bf8d554414cb517f36cbb9454dc9183b9ce6385047318136c14e27ca198e22c6a8f70c71b658c6a96a5849daba0a327c398f50ee21c7497b1aa2e4458d330c2849d9521b62e5490a12aa524cb06195d31c9b95316a32caa9491d220c45aae192999451ce35d071370ab8f731cb18ab2f640c1f8a35fccf88b0f734c798831ce1573dc8296628e6b8a398615736cb08d519222c588b91a6524738d715230d0706b9923dc6d8c320e355330c7515af)
(br 31
(k 9 25 0x52480850cc70f2282a396927cf71d2ae8c2aa22ec57c610f722c3787bac618e61855c414b935d030b9aae9981fd571eebb8a8aaa1d20b327cf72465045c8aead230c329632a22aeaaac2132a2855c9f07f5fc40cd11164cc65945186b386b9aa10551c57c344458f717220ab5a92152b2aae2caa197110551455d510f720a40d672462c2aa8af9472a22ec509551492a4d894330a1bcb29455a467d010a395f574829691524ecaa9332c6a086b9aa538a8867cd74cc588b90af8cb2663f9a213e9d87b99a6141ae999522aa5446aad218e196bf84f9ae34c809692a21521a2639ea20ac28e92aa18e6aaba2bebb84ca8a1e657c57cd30259eebf85b1462fe8187b8d32ee998d52aa514a74dc27c16357c69a8250c9d88093e1aea498e354568608ab15a6dc588b909f64d510c72fe4584995f116554a88d51622e4b1ad214e6685cb5e2ba2a44d87315a2c46089b99a3545588315f19a698af9aeab89ba8a1ae3a5330c11562e44e8d330d0704f9822e47b97f1aa31c2cc538d716213e998cd0a732d6b08109f4ccbf8f71aa5d8b58a190326e3dc65aba354a2a8e15231c5d9851412beb285d8ea554c915d48ce7)
(br 23
(k 8 26 0xaeabe58ce7276604bd86f11628c6999f18ea99652765345c89918e624539491535ac828d11615742d50115f5a4aaaae51433e604b29852764f8771461ce4157f18e266a08a29ea13e57d69202b38b595f2d24ec309511ce28dbf09f1ce818b09aa1872beb089916a13e53953202504ad9232ee39c5747bafe355470d72f660c9987b8bb1a6bf8a330e26c638b38638a91763665a9ae18e9d86b95f18e5385a8d65fc2d4e967c2f6afaee1aea286baaa9b861cc726e54c5c9451261bcb194937e594ab8e916712336c499371aa29d7f07f1422e4a28c314e6993319639c31cd72aa838bb8a994918e344bfaae5c480941163073aa24cd7f0c76d4808bf8eeb38b0a062027a82ec9f10e5dc31c5195233457d032f61ee3b8af9ce9b8abad22be9d8d516b514404b493b282a38c30d318e0a1334bb9b13464ecb5afe504998e741daf)
(br 15
(br 215
(k 6 16 0x10355d492863a4aa8548e92d4809711675046145253719a40c35d5520250d510f74ec1fd770d1354a28af89330c36cab86698e50ccf9331aa2a49d8d728a838ab9690c7344b894917650547)
(k 9 28 0x31d5730e404a98e919a2ac99abe54418e3dc1565aaae22ce6a9254ca89b132a4ccb890115f5049f0de2bebb955051d052824f95f176334a887ba6655454ac213355cd51472d2a281ae7b8cf9a63345d9cf27c418771532a25857f2460f7266bf9b628e65863a064046aace524ae9952ce405572e2504518d326615367cf72863a4544b91411473d58b0de48cb48b4a8a58455c3dc6b8b318b5fca9aba2a6998b0a8a1a674a0a2aeaa8ab9aadf85a4af8b136aae9632665445986f06babe5148287bafeab94315f1eeb38204a487519a36cb193b27cb58d1266594166c5afe6c4808a95845855502fec995b2461bd5d31caa951266a08ab9aa53856d4126640c6989995d16a5942ecf51aaa48b08166b08f367c2a8d31762c4b298515a2d4aa8d5575890d71764ecb909f3a42d62fe624589263a4549615746a95530ab483b8b319228c548db2be808d98639ea1ea6b94109319435c638ea3166490115f6149d9552463555115f5dc4cd451610b5574b39b12a2093544f50b52be126bf9675a424c57cd74cc6155514104993e7b9522068086b9aa514a74dc13e4eca1b0e1bc918d31a958c5fcf70f73a42d25855d30a18557161142a4831d8127632458d5529235c3d4cb286a884fa662e451cb5a8a1ee1463dcdb1cc22cd50c72be5fc518d519622ca941c61c51c67d611ee32c66aba28e3dd713622aaa88a3a82147574aa9515a45045d2c635427651ca19532ae41caf88727cb18cd1963542ccc71d22a231c5a8d526481153276a2818e4d95b166ae827cc11cca290713728a5eca71962beb1827cc1196ab9771aa1826bad612613e5c8e92ee9985384f9ee18e4c84fa6613ea08638ea554c904998e2be59860ac2126b185849f33418ed0956206a3863a8a16650cc918b35c6588b15f2c2514bba66355bf0b548ce7))
(br 215
(k 8 21 0x2662d62d257c9f2c25945ad052aa0c4abe6b9d22a6df89330227c2c9a91fc548e91ea614aab2a0c6aa2584d769c35c7a9aa4055708351412ab095f27640c55d7f2d23d46a90159c3dd4115706daae4f8a099528e1acaa9653d41426d8d30de2c26ba664ecbb9454dc57c6057f0af97f31c4188b10e28c6a8ab07f34cb5073504619772762be6b9450a94cd070cd2be31c58d7f2ee30e0fe27ca390718235cbbad6316d99371aa48cb515620609f58cc750457c2a5412023a4a48f730e354a29774cce7)
(br 7
(k 8 29 0x14954c9f2c23444597f17f1b67b84f93670419231c9f50c99827cc72665c87b95640c3dcbb28a3cc09f31c4c97f11c3f98620c344cb0ab18635851ca898eaa8a38bb1b674869837a0e2ec658ab28a40c8707aace5143b9662ee584d51072ce1a62be638c58d341c5d90328413e37a8611c59cb307f1a65dc458bb2662e5551aa53841c7b87bafe525513822a43dc04a5d8c117f2cc9f0de2a46d8cb2be15f20e4f96b2462ccc75742ba1b6688992845a9492d6ab85989f40c99827cf71ac2ee63aaa1762cce94dc0811375ac9f1d26094528e13e3344d99213e5fc8b0b354c40c7b9721334dc5596a0e66584f8b91665149995f2aa29cc59431372d4bb1aa2c655ca1850936639ce1632ec1fc379532ae22c294829653062ccb895330e13ebd90250d5d0ca1a6558a497213e748d50bb58434ab0a662ae0fe9b86f1aa22cb08b940cd7)
(br 115
(k 9 21 0x18b1ac9f0731c10e6c5ad659c5c8c92849198e0c75754504f9922e46a9774cc2be5086f26614253952192524cb06593327d430c7196aa8548b087b28a2e4999ee74815f4cc7328a608cb0c222c4d93b2ee6dc6a8a918e59841d5d1523a4d71724dc9f0862be338aea820de4e8998c22ac27d5306f3dc1bcc71aa2be1fc6b96a282a3853a8a19a57c27c7b2ee164584d718e24c7b9472aa3545991648cbb060a0a5545a9410ba1725284c98e1bc27db315d51c31ca38a54ec55d45060abe51c57c9d2fe5153715f59c918d540c2baaf83d93628e57cbb20e4dc608afaf613e598d513732c13e7b94e35c2d4b58459d259caa8bfa863cc838cb1812cc6b863932ab863a8a2be1fcb3863afe51c9b8d528a48d031611b95147494920e3549b8b8aee99b9e07b8a719651d9f0f7324638b927c27c264c714e50c4eafe19a2be27c5598e4cc918d52d4514638b3afe5546b8b31aa45858d5f18457c5a955163504458d714e354a292316654831d5f1ae3429b8c596a26ed996728a51c918d540dbf)
(br 131
(k 7 22 0x2ac9b96329230cbd89f1ee13736c4586f2c6584588c918632d7f06999a3289d28a3545c80fe30cb1b16a0859286584528d50f4a894903f8ab57c6a9572ee1bcb09ae48caaaba18622c4c9513344ed4517263857cf53aa524c28d52aa18e0fe5597b14620c918d71b60e962cd31aaae8ae94915f5ac6a96155c1326398626ea288b1cc5fc6ba6606f15527c5a98e5246a83f95510e274ab09f35c404f528a0cf9964fa6622ca9)
(br 155
(k 8 24 0xa484ca9257cbf8cb51cca9232a659409626cc70f715cada821e55d035d4967cbfa661954cc7a9721361826b87919a2ecc90b09ae748af8604d717632caa82e4d71b63345d8cb2f619d6d4cc2bea496517f13ea08bfb2a0fe448a92aa1e55d09f3a4730af9612b659cc38afad654c7492332a5945fc3049f5046aaba438ae8ab9ae61cbf8f74ec13ec0a022021ea2f667cd0b623243dca50afb621d96d0c58d73d44696509f6842d4e9102584930db404e2aba2da3d4b0901302d29851aa555690f309927caa94919657cd084f9a135c57ca497f4cc2d4aa9a21853dcdb246a8863aee266a28c096b292304cab3e5acad92339e6fcbb8cd2fe59c3c9015745858706b93e99857cbfaba2ee999010d7126c58772064ecb309f09f5747b97f50461c0b46396716b6d4b08b338a684d2965202ae9851aa5dd691575541ccaf87aafe524668bb093604c28648d74ec36cb52025546a92354432c7b8d7514a7)
(k 9 26 0x4157f0752c6af93b0b599555cae9d254d8b09f1ee654aa92354457c5ad571963a42d8832aa48da717f0d727c6d8a30a3abe63855d5154c770a89ee68857c9f4ccb88bf82be63a8e4fa821bc2e6638f72d2bb8c5a021ae6a8081a66af9ae31cb4aae48c35cb2a8e2ae6a84fad628ea0827cf7344aa93b15f544b1ac22ae6b8f72f66c4ca8d119a5c4c38e962c999010ee40cbf8abb4e554bb8d565c2ae5acc73626549195530e4cc6a8a3969302186828d52aa48cb59631a2b090128218e27d5111c51d450bb8b98f51923045188b1522ac9f15731c5d86f3dc6181eca10566b8a09e60f367d3b2be1ae818999964046aace1ea51c1a6cf93e292a286f15f2fe829550f750480835c638689a630cb285b27c31d5f17f1dc316bfaee2be9986baaa505611952c2b1835ca8901302ab95328a65c7bb4e28e6a87ba46e781ae63aae0a4aae6b95128620c51c66abe2aeb493e166bf8a30f74cc18e1bc51abe60477037abebb834c7b993574a19533723a49d9492ee2e4b19332d2c58d5030c7f3161bcd71d24cd030b4a8e2949988351418e2cc142cf9ae334238831b64f8770f51b65841fcc72ae30c4395f2761bd7f15732c818d5202b3b7e2d23dc55cd72064cc0f6614c72666c44e89317250c2d8a908e20c9f15151437977069b16808d501fc6998e2ec4e9012862e43994a40c549650f750455d4524618e147574d71462be5d9770675fc5ca0a5546aac228a15224cbfaae0f72a258d4936a554b39710d73163dcbb96732a48caa8ab5855d15f16127c27d470c328ea48ce28c67d03081a8e5fcaa95150427d43167316808d56fca7)))))))))))))))
(br 130
(k 9 32 0x27e2e2a79650c319308541c7b8811929f8a6ad225439ce90b92fc2fc5391217141d6f0d71ee274649812d23046688953c6249d90316630c748e71964dc6485f9ae36c838c7575611992ba4c8a79521ce40c6b8c24cc0664c8a71662ca34c249810632ecf71ce184284c70d34ec5483264cade4ecabac616b594b893b266458b587398e22c6497127641c979a30c72ee2ac4897125e4ec738493dc81840cb32aa69a7e2c617e9f9861772fc24cb309135cc08e753c39c6baa61ae34c6589f14e39c39d3320e0d35bca79861a640c5da5e2d62a4a98cb25e1165398e14e39c6bb261269d93aa48b69561a4549910ea69c2cc49292ae96b2ce534b884d2c65541632a467449182654b69693166394731e40d6514727e588112a3aba2145d8558e657caa875206595611b327e31c819492d636c3ab122c67482cac58b1574a39491eec084fd8f16527e554ce9731ce40c2a44c9266045296116659cbf9472d263863cab67c58cc795f39a704c58db14a5a59539215d99083ada58c4495f2765bd53011258b1228d5d1d26f4668a9302664639654dc2765553f31e2d6b78a51b63a4c093728e54db516307516d594c728e604a98ca09fa924996b176292528db1d25a4c08cb2a64dc6b9472742a6ae9a92922c61cd552de5941cc890e73a467ca718620e2fd8b05f912b6a660cb2754f0739966249f8cd25e2fc518c310734c8185d84a93a6b8819812de2fd6b09d1a66d87399d26e3328394f2ba5bc978cc9aeb285f8749ae39d610890a11cecc9ee3122842cc54aca6381526389797e3dca7b3a13a6b9812e2b482c489132194da8c71692556d51541)
(k 8 26 0x156a28b1832cdb51428cf50f562436c95165324575491762ca58ccd16a5cc67d0331c50c918ab146b1852aa230c3a8550a5274d48d10b32545154d103624c716a1b67a93f1e65252f029d5d2de2fcb698e09516222c4f9ea5587a93a27e4c8648f51324fc4596713e21c328ad122584b68b68e6b285f96a14218eb489d196a28a1a9214532c6498f116524a91674cc514e941c36cc998315224c9793312f1468186d99a344568b10498d65f86d90319a4cc568b117e3449b083aba3e881976206598699d22ca7994916a9b93b0a28caa78cc8748c708b2ac5994f27654951087284194ad05998e6485f5452769b8658e6065952b387329248874a062923586593a0e6588514c72542ecf516d2d4e7)))))
(br 152
(br 129
(k 8 34 0xa8a5e274be8f527a584a595b2a658d670a515205d4b34ccb5ace4f4a995d18634d5534e65c9794b1531d413a6792f19634cb589358c55459afe0cf196b3893266544668bb30e4bd0128aa7833c8316a2e4668db0fe3ac608d318632c155584cf1d45d94e29ebb89b0a08a093d1465acbd8d35545c8978bb12f405512e252c9696159ca994519663861c598ab16f202294c3aba624cb961172638cb152514cd97f26630469a6e0a53443f96d14a21cb0955156a894112630c5a8a337614a298691520a720a21cc3ac61e4cb0a92eccf85bd7351428265a5a52cc70c765c52c969452c2ad86397220c9997f0c153d4706994b2b621c538548b916661c404a706734ca895d53ccf0a75dc204cb0a751c4d9372b42cc58c8f1725fce9)
(k 9 32 0x8712d33c7b976574b995b2ee514a8879172264264ad17e304e70cf5ec3d55f0fe1ce176479261d25ad330f534c26673a9e1ee508a79961529b819e5bc598a5abe5d8ac97e2b4565b912d63c4b5a90eb1e49b86a95910a6649e88d10233c3caba176c48a1050c59aba2fcce8b92ec7595b26e34c678795e419b2e52d54434d330f51d44c9ee19ea7833cbb32cd10e70609ce7b873a9e30c2ccd31d64a85f8678cb20c5655f15a2e44392d58c1634b4a88b93161e439c99296176b886759caf97b0b382a58d25a3554314e6a4aa8ab2eca2839cbb52c2ed6305daaaaf98b2b64dc3c8993dcc70eb1ce2a45445c4d11d620c56ade30c61ca71735ec4b4d3050cb53462e4a8a5a56c9b98716f17e16ab897b14661caf9371a66897912a7b859cc758c054b2a20cc98c334656d2d59d4b0bf29668cbc9870de2ac438c328629c65afe1ee9989992d1061bcaf89d2e256c558c328632c539ea514a7a8e29616f0fe28ca994b06a9592fd671675c45c52d0d22ec5745d8baa6e24ca939c5bca131c698f514132c59d7f18601dce71ea1ceb796630d672f658c6599e28e5386392d57c7489ba6653d010c71a69785d8d318e544a58b7a5a142548538679661a22b6419ea5141ccd30ad4dca194718e3346085485486931e51c5395f3d4249630b5284679372a21dcce8c125e5d9ee01a4b54b5470b14dcbf13714731ccb0d31334dc5d92f1d62854f0a33a4db))
(br 158
(br 131
(k 6 16 0x14b10231c39865a8a614a886991e53d811ea18eb1953172508a28c218e668639ee1ea32c504f719e5486395925428a478bf24c998e7)
(br 115
(k 8 26 0x13619e17eae87b93f4dc5054b13f2a433c9d0ce192a28bbac22e46a9432ceae92d35e1ecd288f2c2504998e930219e5489d2b6809661892862e2ba85faaa2baa296132462c12aa59592c626c9928680837b0e2842b26488b0ea554b0a7e17e608b8972137152808690f258cac8b3a7e50c5c9792d4c70c70bf4fccb10117e61c63c51a821dc9f8b19965fc74a8e15a5147b8b505a9528084e9162e4758730c25442d475296354a71370bf28a1fc378952c6284b09410c9554c70e6204bf85499e15a998a733423c830448b531c30e1fca1aa65ec6596333c3794507f4dc4193314e5d85446a8cd1d658c809454fd4f0c71825b4a28b90554b32da5e4a98b959ccf0eb2b466867ac65cc2e453a8e2ec624809712b254c5c94153d03)
(k 9 32 0x689ea19629c5189bace22c6a89316a544598c315934c66a7e5ec5854b0559529687ab021ea5d9731723ac36d2f0bc8c0aa2509591662a625ea39972e25acb1862cb68a91d697880ac615929d472c2604cf95359c5555b0565514dd5f40c2ec6d9532c65c4c595b51456c56d8152c28ec48a91aa514ac85997654cb095b4b43ad430a92be4b45396330e6588092f2b254cbc9612a24dc6895d33e2cc4999214734c7584716650c2ed2f2fc11265808f14219459b16539965497915950c4c8b90e6324b38b8a969f98e26e2ba698aeac60795653f28a26654c53d3f5444dd2f296334564a90a09761fc669530e6b985383482025197b2ea4cd8b159604b19a71a72ecd52e21a61a4a70b31765c8ac952166a08a890e5e423d5359c53d452b68183a856551404c70aca8a2a26a97f2b654ca59814b45ec61c40c294ba8b329d672da574a29430c9186574f50cb63c29cbf10317236c619a61529b8b698e3353f3025cd6113f3a4cf0a291e1766d8b30b331c5d88f19b67cc78731363ac14d6335e1943f92656cc393728e1d6b38af9b62865557f15d5046792f5cc2fc6da662862ee3fa9618e4a8ae8979425493f0ca96a56cba99319e5accf9331364bca38bf2fe19e2fe5f95f10636c4794754c0bf2d4a92969f8528595045046d153614152c59b534e5845fcb8b7252c50985132504d10b91515c5434b417e9b93f10e22cad9431665c45a89d1361529695528e58c6a8549722ac418548a518229c9996317251c488ab07333c698538ac9a25dac22c667c2d4d125e304305332f22ad410db5143444fc649b6354af9772a6a582a561254f51733a4f7)))
(br 131
(k 6 18 0x699924788b5744e97316a31c5bc554c755c36ca90d353d410c750c36c688c915251cc29552a2a58f72664bcbd8e7)
(br 130
(k 5 17 0xdb575611525648194e2de57d4711630c998cb17e26ea78a7ae24bcb1953)
(br 162
(k 3 4 0xa12a65044e903)
(br 122
(k 7 19 0x16116a9f8a182a543584b88b514e6b5014fcac864986202a0a5a2e60acade5052d12a62ccf4bc4fca91025fca09811ee5cc3dcdb2f2685554ccbe89f961574192a190156c11eac8ab18629c658d320239d470a904c8ab2c2968d53121b632ca90bb2e473953554bc95d53433c5d8b50d32fd371571ce4dca98b7a7ea782822ad671065cc409531aa808a72c23245d98717256d03)
(k 9 31 0xa917e3448525e604bc9512661541688d29e5f49b87516650cac85589698e30c58c5995f40c4689689f8ab344a999e2664fca915125459d811420c74bd572fa0c333d4f1574dc4b4a790314f13f29e2c95929629c5453713a254588b3624c29ce2c64cc7394f2a6b9829d6d3422a4624852ee40aaa1632e62b4588bb196738b30cb2069f94326e7244dd592aeae84a8a08ab13a2069b8b78b6aba639570c95dcc094b5545bcc6a9ee2859862c7398e2542a54f26e3342a46993f1d653c5d93326e334bf16d2862ccb88bf4bcbe8759d223416732d3f36630cc59430f257c2c6a0a5e53c9b8cd33cbbaaa604c2b6a063a8e4fc604d15544fd6169432818e18ebe9590992cc950ca5b4968cb50433c0b2539922b45f8504c913a1e4739710b11644a966186408ea1711d41622fc55c9f9663a8652e253d41152168225410a0a064dc992a22acc28a91025642c4951742548188113a14e4bc9f8cb26e564bc8bf152544c736d750508cb1562742c65489531c17d31d9919e818206bab325992d08aa096d34a2c2c28812941dc4bc9b15a1ac4b4bf11620c408d11412a440d4f0a097e5fc6794b14217eb38bb1621aca188113a53c5193339c18e2a27389d25a52d4126630caf8a894b2862845f89d4bc55cd32cc39c6792d29c4dc33d4f19a4bc7589b14131c2a453ce72fca1a7e103152b88f23a4b50e90c594f26e4fcc89612942946b2aa254ae97128e549a501aca929e5e45f90a5c42a865102544ae8a795d254a3937067a9e2fc6d8cb16651c9b9ad0925444095d2b6ba9a5624c296d3025654d1aa808f7))))))))))
(br 145
(br 129
(br 103
(br 131
(br 156
(k 9 28 0x13d0559625f42ac4f4af54c468e70ab4bc6b30e324658c389227a2c4b908531c4eabe56c938f533a4d4a293b2fa5642d55d0a9ab6808c194b2b20d6afac23062a6a69a206b2c56d16139c56d570db4bc8f0bc95d56d7315b17d344470af83723cbc99f13a31c1acab24e5cc5853b25e32cab98615e56c1b647b6a51497a822b22c2a58db19228c58c1194d10e4e8c30db5f4658ab2760d657a8e2c252ca395d18717f584a38f51526145598d2daac863a9a4bc7d13515b16354c639992ae57cb99832fa584ce93b61c9794154419662c4599f186294a68fa2c25b5591534f533045ab6202a58549894f42755914b2b26ad3315f60c5e4e71792da57cb195d3524f43a8db4bc565412a21b64049995d55d550a90ab2a24f45495d5543a81552bd0115234c3e9562c4c392a21c2742d4ab22c2f235ab612a574a515b156684c686713a544d298703f4f4a385595a0b25285aaf216aae91e15b23c8093b2f667cb99472ba21cbc8c915a2bd9b1a52765c82ad5516a164cd88f2b663868979266584a095112a58d4b0c70c72ba3255536c12a558b12c621c4586f1866586189e92754ca38a8841a7a324c19472ac4f57917969c61c2aca5af2be830cab332324d392f14a39d5d15d28e325610a915e4ec4f4ab1625c84a8ad1a62a4a989d29a2025aaaac28274d1342634699872f22d45298512a1412d55d15a2e4b88808d110e2444a8610ea5e44eada0ab4054d3d567)
(k 9 38 0x8f2a4569b656c3593b122095152c593b24e558c31960ea588ac9ea1562a48b0ae96159cc694d2a25b4a393b11653cad9630b2578618b134c59c4bc58b3224452883012aaa97558c55b32574a8ab223c3e8cb2f255ca58890ab31cd50b115358c9393b2c23546386aa964bc2a8af2d42c42c25882a6b193b2bca795106e14c499612f65bc938b398623cd510215e668589524cd5913a2b2639af15d2ac354b50b515d3022c45a94b282545011066bc990cb0a511eacae212a334538a92e2274418ab16a5d4a595d2a2aa84795915e1aa2ad5d13a5d5471812822826954b2ea614409511851ea6a89d15136a2bc6aaaa1625044e9852e234880952296575611511e440426ab22de34eae95b2f657ca68695015844e8449066b4c28adb7a1e4aca4ec48c586056f2645192715e13254553152568588478a758c2666a95e30c164f50a95542a414eb18d352c939332ea2bc389852ba1e4b50b11612d4750a92741d4b898e2a25686d5e53d0ab18629e63ade5ecb585d0e25f4b08932a64ccad8d315e4ec324cb10e22c618951593347384c9aaaa8a516a2e60fabc94b33e54855819cc91f4579122c42aabc9591522766497f2962c46b0a8aaa18b2bc5488b30e5e46997f2ba545594f40ab545552a65fc9d95a2a61aabc8b21612c45689d18e1325a84913d2a44491e10230c4a86394a2b4588309562ba5a8569524ecb08a78a79522a62c55b27655464835a5e9386195919232c56aae2a223cae9af2969ea029a8bc8198548af22c2f84737e4ec668a313a488224910f423d5104895d5e4830c30911161cc5395e53ca895d2e23355526a31ccc82653d2b4ce94151413520c51d591162c4a891e2a22c835382674c587d12f324b9))
(br 128
(br 101
(k 7 24 0xab4e4af24445857141224469aa4b4989350b12cc1229397621432853c9a86b1b64c49ea825285290208914a2cca78bb28c1460f22ba9e14625869272504b18c30ea2ac249621948f01ad3d59c969352b62cea795510a36c4087d2622cca988f1dc02c9623b98b2721146892723c32935102548244b114a1a42486515e43823c791892249c8690ca2a4a714127252ca39312aa29ca88c30f2ab8a795a25a2acc9)
(k 9 29 0x1463344a95526231c618d316a16a2c4a896d25a584668bb22c9a8a08992c231cdb1811a44bc790a30db4b40ecbb2b654caa8a991627a07662cc70c736c9f8a5ade56d891a914b61d352a416a549312de3545542c4a34d4348c31a62b66392f3760f26d8b197659ca8af21aa5bc6993f26a4b53b1310b53322c449c8b264831310f20f2244a314a5b4688c595b4f4665412a2146544bb0bb36c146589121242625a8c59164c84c9a6ac810a638c92ac548554649610ea254c7152338af0852d46984394610a2945492716a4095705a8c323c40855a4e2bc98a760b22643c8d310e5344ed3115e55c23cc75f43163d45188715e1dcb98592c48b0811167384c86d90a2a436cb10695bc31da30c7194215730db20c568b515e1b66984792630c20c2d5894ec15a6d8b520428251c8f22c20c63ad6a782d8a785599a2d58b0a620414d2d0b14e453cc91862bcb9afe538164559622a44686908f334264c30ab4bc738b7902324578d616113d3552713927634ca51c495116ca93227e3b83f06769c2729d91e34c34d573541594ecab9aa34ca8af61aaa589c9763321dca0ab61a7176acadeb38294519aa9780d658567564978bb0d5164248d320423d2d09ea4e24e9c8774d44d4105391a25457d07914149c97af24c44bc968d32ac2545a840ac21025697d26a14c689520f20792944a8992ae7384f4ab4bc298978ee63853411e738ab1833553d1866642ec555394bc2ed5f0e74b4bc855a6256cabace272be9355fc0e42d628d272b6534a893f13f39c119aa5ec4896f25a25e0cd19c7aace0dc0b82f07e1dca897f2acb685194e25eab828c592ec25e5598e0ab4bd315cc5845592f324b3))
(br 122
(k 9 29 0x20c9d10a5841d49788d12654c6a94514a3c8c353c23cb90d114e254670b2172698ab0b513a5685a9220f2518564b92ec1465d85196214cc58592b62aca288315a448c915527a2c25a8c94e455c53c5894e49c649394d45141a8672bc14a2bc5895b59c5a8ab192514584a31ac1ac2829c84a93a5bd2714e27a9d893a8a2ce3c94b06aa72ad84e53d5844bcb9055ace1d5591412ec16255afe0ea3b8b795b2b252c8709e89c9aa4b48b26a4bc938b12fa5bca59452822b49da7e2aa56cbf959296ab8ac9333321aabc8aa96f58c5d8aa9722f22e5610872b54f0ab11a6496602b93a688c30d6a387128a4b4938852aa4d4d511e2044e49396608f0ae3a94e28e5286a95610246857953156488a39621064489895a27213c328ad1221229e9765c411e4489d146124be9992b651423d4f0bb2ba30c599631462c5591554fc98a82155564569792622c8a3851cd52723c93514e56c988570b6a8ea986aa4e12a468ac94753c29cab09d2ec568b1282b089893927e51c4885955c4f45d8d133255c5894f2621e469081324cb)
(br 100
(k 0 0 0x0)
(br 152
(k 9 27 0x5a96322c3495717231c4993b2962ae52d551471a21a44a8b930c10e5a8932b42b4a309936c36ca90ad34c1525a85912731c5f5ad31e2bcb58be95a2ae1acc314711a6684795750461dbf15739c15e16d470b2bf85a89d15e24c698db146504a59712feb795116128e5f53b15b16b22c6199b1a65ec334618a352c2d4a395624e4e82bc6736c30c5588f5fc53557047ade7385188f31c19cab96f4ed6705b14509da821a46193a132668a531c28cb10e72d46984e95e13a5686d85b2a430c810bc8f22a48b0418b64ec829471625ca9e26a1d4588b50b9a9e3c8294992ac31d390672a423c5b0d60aab1655cae94f28e4e5672b4cd8b909d5aca294b4bca70ad15217459c468ca2d44985c90e3342b4a310a1d4bb132b18ad2f25ccae84f4ab5ec2d482a726cc5bd9b33e21c579450a0a9a5049697915e1e4b09595bc51ace334be9ab49c45851a6616725e28aa08b396293853afe1dc4389798e2b258579056956a896f2c6b582ce93adeab94b2761ad73c5a99515a4d49697d28a554df96f08d28a5558956c25e9c8af2964ec668c730c20c63863ab61164e56116f55cbe9332a25fc3594b2763a8b38b5ac219c5857f13952c5558b05355c23cad06b5cc5e4549162ae2ed451674bce70ad0812a44d53b1335544ecb9167724555b92b26641645c91611618e4389d1462b46888f2aa2665a9610a95142a52f0ea334bb0a5aaa2a4699331623ca9e5983b8538a9079152588c326a4e8570a3204254564df94b0c359c3888b274a08590c2544349575542a6204579350775f4a91a2584349760d793aa993d28e9c819c19c9d2de15c9696254c2a4bb15e28e5385d90254461a8a0d2272248579272a4a89563122aca295d25a21c688b11865042c9512b4cb)
(br 101
(k 8 26 0x122194b088111a294588a30d66a8ab0ae29c2a45391e32ea285495a54c4183c83898f0be2b4ad8753445755511629c4086515d53d4714f0d629c688922aa16723caa8a758d410a931615e459331860ce2447929e504690af1454e48704a98617951d390ca15e538a8b12294244ab0a72cc2445655553c418ad16729e9985388f1a428eaa8a622c2725989228e2b4a9056952a093a0a395229c8f1062b45791211222c9c8af0a31ac568a508e1a22ce4788b2a4998b32ec1552456737e62cc982ec912ead4832af21221b86a8a31d42ec4508b282e285309129c2a5331062aa344791732f2574a7a8e3125682f24e9a711615eb199b159514ba9a91e46a8ab3022c45694130c5843543166aac2489454e527)
(k 9 32 0x1535649f97934e5749395b2ea1122c55129618969d711351715449395a326544b91931b656cb8ac62e25654d1475fca2862c4198e2d4938b12c62a45c8a8963326204b587313a5682d9ce29e5c5591552f2a388b18b1b6b08478d616149d391555fc558a386d98e64c36c9d36a52c5641a4db58431ca90c75e41acb906b5ac504b79565fc584a5ae214723c239752d656cc587328230c5c8b18d6d3863aa20db49c5a955146624d394b1869c84ed6f39c24e588ab102274438af29e45ace16a2bc738c33462e459d4b0a65ac4586d8ab19a1864785b2960d64584887a27222475139164575731ce5e42ac5caa2c5a7e11e4e453c9c8c35554529c2e413218e2c8d318621c398b50ab11c348791525ac9c8b916f1ad670b6539454bc4fcb585555b08b4e4ea9630b0ab66a4ac8baabe514b79553aa4fc8f0118a722c6708b1225545f37e186668b595631a9d82c58b3765ec2faf2132a08a095a938739d54bc4e57f16b1ce5ec559812964ecb18bb18e57c43aa22822ac8b22c772aa34c329332c623c4087524e274bd819c698a94e4ab155504c0b160a33559b13924420cc71b12b449cbb2f20c5ab249cd49791729798139e28c20d9b0f2b78ae98b56ca586356f4ec13f2aaac86b1523c8b1045a4e12255a721aa5c88315a0465d8ba8922c6a0ac22c2152978ae8d12f25ec5a93333e5b5392de31c2ac97961354624ad176186cd95b15152c2ad41302d386a8379765843c8b6a7208b2bca08c369c4ed630b0a724785da5e0755558b16f2b4e759c16c296c588b55469cbb36a1242e25d9521555e5630a92b41e4ada8a4bc2a2638bb2e45557f53cb3)))))))
(br 115
(br 128
(k 9 28 0x8115a10728c28c3da9e2ba2182c9324b4338730fe15941c4c87f0d65348b04c4992d48109b116368a5a724bc1b453c8b5fc4f49c96f2bc8f05791e24cb308391e5384c95314f564459392e67592b12f2b228c5388112a53c2ea8395712a194a696114e2d44092716651c9796d2ce4b4791354ac5bc9a85f2824acd79751161d4509552c29e9890c4a7a5049c9850ca4c93a29e2d52f17b23c4095d26ca596b316132ad86f2e60672a4528549425ac7f023c9e96a52c2796b53c1994d0a94d45287f24c10c2c8790fe5cc9798614f23d6704e91e5182caa20b526c5487f4b456c4d83b8fe5452b08f1792d4509732ce17c959272bc12a2bcb588753c9592f0e65645195d20c1ec59c5788726a49c47ab62ae4d897a566ac28d3732e2ae4996612f26c4986d26a56c27a3d8eb1424d4af2965ac4185a8af4ad3931c15a7493909b146204969512b22249c8749422ea2f9a11060b24995d18629e614528b54acc715e5d93f0c709d15a166638ea2942cc590ad54c1d53704c98e5785987d2a416620eb88a72954d2b220e4dc6d0ba8ea1b55d0a52a6c28ba86b2b214621c358529d25d93f0a52bc4bcc30a925e5983eab62ea4bc831591d23acb593311630c418fe1374bd2b0b7a9ea5855cbb54c30c3f8af2b217ca992f41d3507f186136528790e6204758c71352a49f8af2da59c650979762bcac9332ba2b42a4aea6e41c853242bc2647b28e53c4794b0fa1361f4479610fe1dd3926a15e0a34e43c8c1ab25e4a09611391144f5353320b69f9572964bcb306508a22ca387f2ae31ca589125e5042e8ad9620c49b1350ee4bca58aca7aa783c9991464096a15e4184e96f1394bcbb0b10f24bca79350af2ed2b09b1a42744d91241cd5)
(br 158
(k 9 34 0x4dcad86186383a98622c1acc10ad9862a52b12a16a3044a88128cb328e2722de2e44e4d520c4986b28e4784c9e61ad4e4c289526a2a4419372825683a8b528e4ac2ccd69822e45494514a22ce915915b12b1bc2f98e23ca3859ac25fc5c8a78964fc7982a95a4e4772742b430c30cad12a4e92b272294548831aa838798279473045481bcb320c2a52b0a927451c479862b2a28ad0c32a69c88f5c4d293309215cd68450c21a43886d142264499850e6514418b511a51c528a92567485994115a18251a6e10e18647972588358d52ce56c7988b1064cc5184ea6e3f85692b1613cc2488106731c3a8830398d52753926222c5480466a96a2e55d28207e7483547512a54ca69450ba20c5686d11a3a4549324d8478c7256284798ad2241e641ca28ad26e4acb13342b40c42763ac3c93712a58c752041694d1593cc4c84aaf21512c2054bc82d62498959574d68b88ca6084e9420c6254459620b193f296749825644a8af0fe22c588791429a8569526145844d4a913222cac99a29423c4e97326e4fc3a54f5141e65549b8790c31ad6f06e61c9f8af14222cc28a914a514b30751162543289d2f2294409592d431ec4a560ac9829a945152234228a52e45153929c2cc2a42ccd51bc2a49b2a60b33548b0d54b422c9b9022d6a286aaba1363f84d99a1aa95820c468d512622ca28de17c3487f19a28444a661613a42f8af08a194bc8a930a1fca28a114a5384589d25629cae96a09b3a4a29862562cd390958d5544b09372a656c3556f0c359c508a512b2d49d8af2e44dc5a83f25649ca2861aba1863a57312b3344ac4f16728c2cc9bab617c2a4508a5102234ae854a62106ac8b916aa793931cbb)
(k 9 26 0xac8e91864ac458334b11313a4aca9e18eb38938fe1351d25d89d0a78af4dcc111a294324e930a2144dd452ec6694e0bb4bc5149888d102564428952aa5d54f2a66186493122c55567132a881923a4ac8a8ade9a8b515935412caf2ea2a65497649cb3a8216206198e959972da28cac95326e978992b649d3912b1511622ce2bcd5a562e46a85f0fe54cbb24e67c97a5a17214f4c48113a3557f27e12a1069a91e1d64ac9b86d14a5d52f15e234b095b10222cbb1265bc9f88f29e20c619551d214624c6092f31e16ca70ce1fca58ae54c4584786b0ee618a2936146514a90cd2ec1946090612a368548e92042052b0bb0fe2c4418bcaea294549722560bea798e988115372b25845494f102254aa8c11864e88951c53c2cea392f4e464a0e1021769b89b8bb2bc15a408b92cc449390a728a224a58a918259c5c93741c0e661962141272514c91763a45993a29e51d2d13917c5bcb3a5e26e668519aa4fd33)))
(br 131
(br 128
(br 154
(k 9 29 0xc30a79864bd7935217928262c699511364ec8f296748a507729c1bcab34e1a656c998930fe3d49597f14e4ecae98330267c4e856a969c81b52f5cc2c2579550e212a3c8a99162a63b8591d2ac81ac9d1a62b481027ac595eac897af252c528b135455c568e908f4e4ae85f25e6d88905594f256584499531d21dcc332423c04caa261a9e2249d0e65fc5552f0a795919261aba2aa9c8a796229e998b795e4ec23cab2560f236ca088b1d22044a85796a57455939112b084ea961fca315f06953cab8a50b22243784095a2446993909d09d53c2c88b14a2c45694e0d24f4589610ca13a6195e1791e4d532c28c69a6e14e36c7487326e54c478b52965489794b0aa36c9e959047986538471921b6b98810952ac10224c4a8ab2965044c93a518578a72242bca512a539923554f11e54ccf98f2be4dc9797b27212c578932d626c36cab24e196ad8b514f52c28c97a564f4a1061ab20db29cab95d12a14e508c953ccf85549b88129cb597b2569794b1512565593904e94e478618db25656c3c94f29623d5f1392d47d093ae619cbd98714f5d44993d1021b6ab840a965483d830d5109619c9e953102a7851a4e0f2ad8d32562ac5a89ea962ee9c9593a4c7)
(br 156
(k 8 32 0x4a9d2534ae8a137e62c3386f2fa21c5849d33213b63cc588726656d6718b164ac98618c31656c4186f2c2b38933062d4a59a213359c730ee162d78558378498c32ba4796a27a58abe2822c537074b1e5381ea54d8f2aa479af33e4dc559b616a54c538db26e978a090a2a416a558951462a426c5198603f274af1894bc26e979612ae0f64792b2965384292f27a0be4a8a369455428d5d1d4c7053af22bc57cd31b628c469331623f859c565552b626c458652bc30c688592d4428619ea2342b8a925e57ca98db5fc57c2ac30d3d1465f4ae859142578ad08754c589960a70f663863afa4cca08f515a2c4a5)
(k 9 28 0x18e0a913a2bd4f30ec48b5b36584ae85704c8a931c692a62ac468639a614e6586b0af22c29cb11554cc0f512a4eab25d4668ad30c35a448cd14a30c548951ea1e4a108b1a64bc588a72da6e4ba89d26658c669610f25a854cb50285512c6ba88d1322c414e1c450ac628c3789910e5a85a88ab8861955204548ab1512a62b4439a31a65644596130e52c558b11326d93314a7483082641863c92a24c5287b10657ab21fc4d8810952ac5a8491421a4b08b111215e659aa14e254b896a124cc89114a2c45186d2b23443491e2de3f85aac219408a4a8d127426426495062214528490912d4ba9612bc274c9112055b327a9750d1324cb0c30e929c3a4ad0ca224428a50fe2ac224cb1926d874a6e0664c3264ba8d12bc4489d0991243f97919652cd504a88711e3a4ab1b649c27a359aa0af554b896758c4d84c96a53c95937296978aa8b116a27a579522aa5d42545492b2ce25e578b512654d631464f41d2a88aa0a42543a55130c3244e9631732a45a862192368478953442ea152aaac62d436971186b6852ab20da2482b26d8aa2a4324529871a2265732a62ac24cc30a92d599057b32184688492a62d45593d35436c23c9b0379b6a7959196ab8618550832ad2709514a2d45d43f52c3320da579321a46494b15510a254a30922d55d31d41)))
(k 9 27 0x25626e5842b2a29352826d9af2ce0b25a91e0955452f14a25e29a9b94534cb119255454a721d2b797f0b9332a783f0be10229e569391391d4204c90b22e44e45f19a51c68a660b53446684e8a38aa98559d3909ca665692b0aca6a23c4599115a334b397528ea885383ca6a648d530caf06911a2c434d352824cc518c91fc2663d45295b0fe22c3794714e514af1b652c2b82acbf95e15c5e46f2562043e8d52aa4dd350b113a4ac579555bc13a4d4aa9454e43e8590ca2046494f21c5ad5f32c3245891231c2bc514469ad0ea5d4264f52562b4132564af2545046d14d21cc30b54dc30cb90b515a3049d94b53c5c53513928a4d4db0731fc62c9a99a2a430ccb0cb0d63045a9aa05789a8da3c98630a4c84c982132568a908f2e4304e90fe0de30c2ac9931c25465afe2a230d2b02458728a51caf961172264bc9862b27a9551522953906da72254639411025a93a5742b4045274954e46a8cd1725c533034986204274274c335e204a7865af24bc7928213a4c88b179196608890572a41ccb114f1644dc56889334264c591e10224e9a9d2161204b916a2fe4bc5784bc2ac6f18cc6aa21dc5754112b4d40c44698911e575610ab30c30c4c92a1322e48119309228a6698b0c13a423c750955445c8aea7222ca7ab26988315b15d0fe4184995e0fc6249b1962945594b07b20461c979374e45bc9782f1564ecc318b2aa9585c589061aaabc89b1522e474a9e6383a9472ba5c4b08a30b21429c8518d33a44e4ad14a2725882756f2d44e57f1161424484c95d1866686388f2a41625488932cdb29d3d))
(br 99
(br 128
(br 151
(k 9 26 0x1120b32e2aa9470e95442a4891863ac44947176554b5ace504e484d5653d0a627a9a8225730966ad9907b156cc9472f22d4aba9a564b6af627a5989eb763acb5ace2cec28aaa5a14e615510a14d42646488730c5044a9123b836cc58bb4f48f0b79a72f63acc5ace5e4a385596a688aa9360f26a9530afa5a5e4545751992a22f2aa8bca6ab185db065344d461074aa2564d5a7a11ee18554a71791410a74f55136c29d3508f16c2598310ec586d96351c14a4c8a10992e2334428a129c215791d21b6548b517698814cb987913661c5494e51ca30832b225a4daa61766a820cbb14e938cc8eb0bb6ec9a825b0670c6aaae1862ec41ad6a7874861b16a58d4860d3d0a71dc30cdb2f25047594734eb384a8b53443165391e1664c4bb26a26ca98d54e45d4a795917954429e59c30aea544bd8b7a6a3129e94d50428ea89a22f251d3916360c01ca30b19b66842f0a3ac6136b787f1392ac9e96a17316ab7aae3525546645cd4158c6a4548e94f45a8c4a7209b4e58513d5ec2b29ca9a2f24c4a78bcaaa5cd3502e63e9366eca788136c39aae538b19552b255cc583b8fe5982e6a795958ca89bb11e2ea5993934257c274b5141344bb4dc1315449e9372e69a94b068aa25c4c6a9a4e430d8528e5dc6154f2da1565ac4c54f1355049e94a2724d4b51393552b)
(br 147
(k 8 27 0x2b659941154428d514f2945d52d0a12d4208369666849c95d06d3441f97651c2b83b8fe2b61d25d98604f54f23cbb2ae51cc9abe1762cc53d2d28e146a099b20c2ae264a78de1fc29e5d8c62ae1f85d9865dca394e62c68c299bb2ee54ca393925a69c4395f04395230c1bca72a64798b030c9ea9e5dc9c92d29d733ac0f630c9e96f29c9696705d54f2f23444c8ddaae605992c65758f04e354c595b34e54c9c99f083176af97707b21c1fad615f5ac519560a329c15c294a70fe4dcb3156166158518961865ad4f12a51caf0a715214e1e4db94a344af83495e2ac3f84e9aa14a66840942574cb)
(k 9 30 0x18314ac499f2ea3a4ae8a91aa10e2c6c98b314e1fc5195715d56455d4f051aeab984a8d12ba192578aa29e5cc58c55256df85a8d11521b4c58d509d411832042de2de36c8f504c295b2e655c5bd7d0a728cc087e2c6a982987f14f1755bcc996128cce8a916f58ca9aee2ce3267593d342614be8e9152584bc8bbade2cc67d57302c78ae868b02a682825556f14153d5735a574579ab2a2176bb8a895d2aedd8a898928c53d534c45e4518a784dade14f544b08ab28ca9ab21735458308729a9e830a5192b33e5549927a584b18791bc2f2b795b29e5dd8f0871a453cac9832c61a43d99227a548a88a8a9e748bb8509552c2a095308a1a4558a515258cdb0ac8a953cbbb761aa26253c438b3504a98748bb63d574d41514f48f2a65e453c772aeaf86d8bb9464f42bd9f1d2282ac99717760c5d9312e655c3f9bf15757ca9a7229e36caf17d30c689612a65184aa561866a828c4daa2528a927a3ac5a82bc51b12664ac9672de5e4a894d57453c7f0af0feb1829a722aca586d89b56c0fe2d45320c29c57b4e0a91b64e451b4e1b62ac529a71aa1a4af0a330c670578ee0618ce5e4ac99b272d396729c6f0af0a928c3f12d57c14c6195919a0ec4d84b0c32d4548a50db54c29d670de24c4b4ae8d1272334a308720c56ca986f09b1a45b03b1061984d8c33541524d8a318659c41ade2aaaf8ad84b52c8f0504a7146528ab0d21fc2ad5510e08a3a9392ba1121e44389d11e5795f1a20f26a99619630c9593955d47)))
(br 93
(k 9 23 0x56d6f1463246884d4a790e2a4db14f63c14520ab1ab62e5314dc4dc410a915c1bc8307e17c53c9896b186534a096731a5c4aaa5e1922a44dc9d2d62d44185f1364146192f3a44d4988db1373a4548fe12f30a2949a9612e656caa8db545391390e94c4a29411aa36e30caa94510624c468d553c5289aab61d2669054ac2ba28c958fa24e68868a8a0a34e4ae8ab1525c4611513346d89bade272ab8e92d630c26a95a5e2d4c3abe14f49ca29850da2246499b2ba0b566c648cd88929ca98d54d456cc3137554b89415d44c4518ad9d2968748979050a7a5e30c3f9d228c5c9870a34b436874aa23353105488317230d3123c504c90a8a5a0de749050fe67c979812c61b4ab95d28aac8a09051872da5046884391e3a461a5e20c6592d4e423c23d4f0be1fc8292d1066d813a748b90922c6274659529890530e2ce4dc3a8c92c2354659592a630cab9552b63a5792a2614aeaea272af8a0912a38225631bc5398f159344a6ade1125d4294a951c585890a728e748414a94c42825d4c7912a896b0a10a714266931166344225791aaae818ca714717cb9054a8e5a8a892b2c6354549ad2d65c55f1412b26185145ab1255498a5a1512c6af8a74e45045288135a28a294d6a62312ae8a09aa26e1524796a25a688c4972352336b394729e32c4ed9f19aac82a4b529eaf8afa721d261a4e19a189284548b193a688a51375e429c6f06f14e59858d3767c29d6b16349c4acacb5614a9697519f0a558c7586f61c2842c8aa95226a748d150418454887136136958a12d41b4af94519a23c6d9752f2504a68b52b2618ac8b1aa22a4a08d526e2c62e454531306dd96b1452cd4f4bd3d)
(br 100
(k 1 0 0x12b)
(br 68
(k 7 20 0x14614a20c50a8e23c6d95912a4d44bd630db49c20ca91725e420c3a9d20ea5284dd551262944087f1ec5594e0ea25ea38a92c221c478ab1963a46f15d1065e4a592d28a1945289d0a7179164a5a8e0cd08a274a294e58d5112f26c508b91563a4990978a1624748b94ad3d)
(br 83
(br 171
(k 4 7 0x619511729595b2ba50458d8f)
(k 9 29 0x1461a247a720eb2bc61c9c86d91e344b591a2727489caf22ac56c2bc3a9270b2a3a820b518163d3928a69c7b0af6b451c5bc585471d4c30c595e69c1d56f35a30dbf09b8ea574a2847ac61ec5996b32e62cad971564276478af0378db2d651cc4ade2bc2c6b793528a9d85b1d62ad270af6b43ad710af4e42cec7b2e15e3f8c7b164189b85647b49cae8e92e252ca29ad53d3d11a9c83c94a5acb698b2ee5845c9591d2214a593b2b618f4e4c596d2d652c9d9772b6829712ea53c5e411a4e53d1b62e5891d22ac409732eeaa94526a30c2b92d106a884dc265512d69e8a8a5a4e52b02c9b6504ba9712b22e4478831861b64ac4e49b0ae94a5d4a699130a4d44e5b510254563189172c58ac98626ea2a7a49c544ac85932a70cda94124e5d4a2875186bb8a39d216316726e335592da62c59c831d249cba89ba829e89b25641420d3514704d5649693510a5e4a295d534c68aeb06b98a08c2ab25d4b889bb5e51cd59c32da2ce939792eeaa80fe55b160dcae87515e58d6b02944a8b52e26ad4704daaa3a86da4e514598b3af6544b58aaa569e9055bc58ca395d0f649ca29052d6a794b4bc59c59ca698d1ec36d6315616369c5445cd635bca08b19395342f6a6952272ac89c9b616f59cb195d28aaa81b6c5ace938b182f0cea7a5e2de2ac6d9395842aab7ab632c5cc4d8a5b4624e3acd188527a5bc518930ce4ec968a6a8aa78528669d24f45599613b5c4b90468eae08ac896a9ead86595212f61d3916a0c3254e59590a60752549b2e253c498619d652c1d55b14f32d7916318665c298a934618932c254bb93b1d454a9e56c478b5172408b19450b8aea55442b1261c9d8af2f63ac2a55b1262ac5a9060eb53c228592f652c19ccb0eb6d432ca5b1a2c6ad95909d4dc19c3a9452e2bca8229e4bc6586f1564e4ad8658ea4eca589d91e25e2bd0516a688a58b792f514cc95116f2ad2b51d31))
(k 7 17 0x13712f0a089674a5629eac8b38a1186bc92f58cb08a314a5c4748a3ab66244bcb30d14ac75097a56614dc9351375e44a830d2f2e4555632b2a894b18313223c4bcb329626ead85f12b1fc26c978a11865796b0d12d46da721663a42547b0d14e5270a3ade6e4504e92d65e42f897abe2bc4789da9e25e624a09611d266ca3a4e36c4ad3920c1562344086a8ea6887f0d23a4cb))))))
(br 73
(k 0 0 0x0)
(br 147
(br 83
(br 128
(k 8 32 0x2044cca93162545982a43c92f23c4a98515a2829c92d0ca68875932132be9310d12ac2aca10eb1cc2bca51675bc9693910a64c798a53362849d8833163c88b15a26a2044590e0d25d8bc9d615a448b59322722729f9560cb5657d18910e3cca909c85311e3c8d12541e6b3a5e08a7493a15609123c68877116658a51661ccb99621522acb51592ce504318d12ba1644488d1423cc418573161cc458b31352bc558a91351945d92f1d23d4529922b22b29e86928222454973192668669a30a61ac9a8c90c92cd37)
(br 158
(k 9 37 0xb085fd5901ecc31325acba8f256cc493b5bc448b09d213ada88b1d45a82056f0a96245a8a50824cc32c548810de4e9761cc10e30cbb29ea28408b20af32cba93f11ab09bf30a574da8cd16a254189810c22642485928aaa82b9525989890516a295ad01bcaf0ae4eca2ab25e45a8c796616c348891d21869988b1332ec554ada9e2a4911611d25145795a2b256c61847922588659560af514254c33065344ca72087564a79331562c4bf85fd4d4e4df97515a9b82b93f1661fcb91390408c6468b11d24d4998ab0aec582bc891322cc32ce925a26a54a8229e59d2f1060f2344408579162cc568449762b29897f0b2264518b50b313153c57982196468589724e42ba4e4b326651ca294f4bcf30176438f35bca29370b90549d9af23cbf85489b9823cc588c3266378378fe2b453dbf18551c62d3f18b4e4eb1411592b65749d8d106553d370af294df8acb36264618810a91d2504688748a91a2b09471e613c224cb132b78578be1522649c8fe07f32ca78bb2ba2729ba8a1864e53f0a962c13a5d93f2d41945499a2c45bc5d8cd2ac4c46898b4bcdb)
(k 8 28 0x9984e93119a1390672ecaca669b8649022725a856d6f3125648292d2821e49c84dd5b2bc688871323785d8811fc559b62cc5c8c109ba6a274a698925a37e5dc439594e4a38568bb09511a4dc2b2bba663cc5695e1332745f4c44c49b9395045dc4f0c92accb0cb53cb38212f258c598951760bc9d2ba164398d11722b49c8c103c8d658c3493925a13a33967176304248590ca1ecae9352bc668ab30c15243868c3c8cd11663cbda6256c5c9bb1564e4c1a8e2b64c9052ce22453d3716662c4191e0348794c49b97732c4387b2b62649a9390fe20c5686f0e62e44e4c31b658832c47a6230c568b91471622ec619672d662c5ca9e224176988a917233464959514c29790bb4d44cd393a451499a5e14114f36c4681fc9d30c5887307f2e4558874c453cbface2669c88f26a7593f)))
(k 9 31 0x1fc3541642543d932194488d65e4be8d78913125e4a0ac22829888091e6181e4c322c4f545079334438c117607b27a2025d9611aa5142c4790a66198b2665ad4f1ea2a4648b926e2ac0b39aa5888d16662d3d2de54caa93115527415d3708f0ea6884e4b129e13a1dc2c8b319a194532aa5bcf304f4d14e4414a0a8e438a389127a5584e456425539244c09314f434547095664d7849075135244689af2c455432a9e5040e45915a6189b992554913453929e4fc9892d09d4d4428ad1422941aa3c9165040b1564c328c3442c90e116c4830c58ab2344458a115a5bc490531a2328249561165846909a93a59d7904e86510a295591a222ca0989156c8830d3527e5549693d3122b45283c91628455aea116548274873242a4cd404cb02c5012ba334529752f2414a693528a56c13a438a511a1953d0532a64153308f3cccb1321bc890c91370aa8bba729994f28228e4f4489623cc568689122a46493a2663288b32c1ecbb0e617cdb0998bb1621a2808809ea324328f314a2340cc3a84f02e1ac998771122ec5288d22ccb0771ec398b90de2d483))
(k 9 30 0x6b2ec9a8d319a3044d88936c5585145d9b6588a3a821761fceb0eb1823784cb0662cb789a96d4ac26e689475543acb515953c5bcc315141419c29c2ec4d4b116a27434a6e6d8c315262c19a34d375143045d98b0a621c5a87f186758ad055aa22752b2ba0eb256689730ee2a4568c12e42d46186d94e62cb898d2d654cae9554e4514834c45cc34d2b3cc58c5889ba727a84696628a968b394f4cc4ac1dceb0aeab259d470d60a39a22449a9452c414151ca787f2c4569d614236cbb0c12646685d8b134c2c58b0d127295a6e1b62a6a3a621a22562e4969792b214ca993734c8716702c52b624a28d52f25649930c3446a9060d31b62ec9b3cc0d634c9d28a5982c81525d9394dc284cd2a24c44dc6b28a5543349b05334cd1854a9e6d89b96a20c4dcb32d62de958358e60d626a4dc4490e5c856b163cc6086d92b2d66d42c94f1622ec5ec508b30f24793930ca7030d592a24e45595359c6a8b395353d334f45549e9352da4c4c58ab2e65ac13515a57cb994729a3b8d10a72ed3718614e9889a8c323cdb0225511a251c9eade958648649b64c49b0c29554dd3927e2f69689ea6626e5a8ba8ba9593254f05711e2a4b593f0b78ab23c4d8a510ec58bb16a4cc9599a16f4dc59d2b1cc4ac830bb3cc4acd50b3ad64ac9c88f0ae2ec668a910e3244d9372cd01)))))))
(br 121
(k 0 0 0x0)
(br 150
(k 0 0 0x0)
(br 115
(k 7 30 0x9986095220cab86a8a322ca2847ae2146a88ac899a8a61855c32873254af1722966493904ea96958a32a62b4a096d27a23cae8b50fe2fc678cd254608c9152634bf9471334e4164851aa614a2895aa2079254bf92b146355674a45742a4a315e1dc9b0a713932d630b8851a961844e8cd2ba2d4648b94d41925544ccc13324ac7486113a9a952514a89470c94a430d5713658c81)
(br 131
(br 109
(br 122
(k 9 24 0x4d4cf05899e0ad19ea5a022044e8a0a8a162948a29860aeac61fc4594e9c86490e252274b728c2725196a2c60a352c3c95d09d27a5a8c9252678c31cc2d55707f51c404bf1450a186b33c5b87508e1642d4ad17e9c8a10bf2c44a45f8f22529a84e8bf1624c8678b12244d42c5292a44e45a9a20ce27a54992938948ad0ab13a55c30c8f0d2204a28ad29e4ac3c9410bf0ce949550fa538591292242dc1169c94533e4bc5f97f2e2554ae9869a85697125e1a43c999312584a6844a7a16a16a568a71295044da72102aa82953913628c448ab2442dd4514b2721d49d11a6789b1464788107a1b4d788b0e65fc5644e86f10a9c8815bc1b8a32fe22cb70ad19c29d5715d67c272b7b1e2aea787f19e0b68d29c95b2aa2643c87f2c226cbf1892245753d296809a609908f0992855314649cb70a919e558548de0d11a649ca396e3e854a6e152234429411a64dca70b7152408698a91025685487d4a426a53aae2724a456a8a24e4589b0d12c40992dd790f24a4538951022a46893a053952648ad20248833d292d4f7)
(br 101
(k 8 23 0x671622042c8a10fa22c1e4b70cf2020fe19d3d13d28ca905899e9b85b8448cf2762745089b2a458ca72a294893850494a4e3e8939a2544bb89b1421dc5b95611629614e4eaaa2845b8ab0bc2ac948a33340ab2a4aa99e4043b95155c1a2679670c21ac6690125255c2987916e1f42dc8b21c1921d46889127a2843b8ad12928258ca710e0fe66a4e51c3d9010fc34527504cf2ac2485728e2149e8cd14e26c5b94f0f222c49c810a74a45f0325272ba5142c90128e1e49c8b10ce5187716e55cc313d1160cab19550ae51c8097e16228c4e9822523785d5012aa252ae858d412aa5dd2b26e4ec9394b28a234256539292ce9e84e93d12a4a4234a14e429e808bf22cc7)
(br 157
(k 8 30 0x46aba539ee224c713a26c4590129e344324ad0692ac2b8c10f72c45a84e4a314e6185f63cac831d8f1929493516e27aa59270c32aa09d4a44e46908f324aa98e65c4a56312755ca583121dc4e8c12346f3dc29c558710ce1cc6488f1862746b28e1ee6885ba0211630c51ca306f3dcb114b53d5f04dca732e1cc80abe58c689472aebf85756130e304c593715d2944e92928a2dc5a94b0c72b661ccf8b714a62c5a94b252b39272565fd41063a825f4b19472a25645548515d5844f45291a5ec4e5ad34a1a261d85069404504d68854dca28505b528a5fc80947192695290a72aa1dcac94d2a2514bd82d4692aa9c94f26e28c689624d4cf)
(br 80
(k 9 31 0x668a713914618632a638c914a22cc7ac62c4698751572d461d8b4a4a58bb8548c70e6478b70a357c4387f16f2d44d98b3dc3dc2de94a8a62d35064a5251c5bafe16f28c948be16e28a639532fe5c4aa89128e52d4f0c728a55c5b8ad1a230d050ab139152264409531361ee5b8ab15730c1fca98c32c6c58ab94f57cc71221ee31ccd16322c3354b13518e69a024f408f30c4e823d6329c2987d1322ac1d4b716a17ca29460b529c30c5a94510c40454d291542149491215d29ca5a820be23c8b0c30fe2d4b18ab12a1a49583fa964e45493a6389c9a20d126a5194514a2d49489516e5884895d0da1ac3487b092274c30550fe5b8731352b4a58ab404404850a722c52823ca308f29c408872ba52c4c88914a2ad4319a3440bea196a0ea2543485aa6a52ca08592ba17c6888914422c39857156588808fa6984a4a71562d43d8ad08f30ca397f10e202a5853962ab880820220c5a98618d6f29e574218cd1522645598e32aaf84e8d21463986b04b1fc31c8b0f6224bf8d11292c46f0202afaba514a898f2c65bd5327a4e4a086f0c713d324af8ab0de538479a210a294538f61563b8ad0b72c454c56939162344cd0c72be334b53dd810a0971554ae8c294a6545a94f2ea5349aa5e18e13ab18ad0732c4ae88b1121862523789916a2b45b93916222d3d0a33dc2d4d109c98653c6496355c57c948be4bd27)
(k 8 25 0x155325012f24a44a8a52ce23c3984d4c92ac264379ee4aca394511634419e7b9292c42b4c30d324431c504f73041a6749471a230c398cf2d41ee9aa0a0a72d451ce90f72c451d7710e1d26485395a162688589869c8638a2a82204152639452aa51c409320b24382fcc71ec31c679012341529c91618e4a89115a14e5dccd0cd53c4e4d110113908f3dd4132428251c5688b2f6548ab13929c958d12744a44a5530f6554b50a387d2aa4147494e6190a15b4e4324a082c6beb2ab395d26a13a61a5211aaa9751822c527)))))
(br 104
(br 154
(k 9 27 0x1560af19c39a662723a85890617e4886981eccb4cc9786f1124e8578a30910ee4dcd30a12724594310653856cb895e0eab394326e5689c89d29e5483e8b12e415e9ca5613a6488f18e0244350c7255550d32c42bc6b2e214e408438fa2dc7907d2d4568568a70d60f4309370e62dc5f84e926648588cb1222044589d2ac2741acaf0c229c639120d359c638b729e2245389218e3484e4d32ae204569730bf1ac354ab8911bc11cc92761a62793217e4dc590c7159322324c30c22725655d2a64eca5a8607b2bc498bb95756c4e4ab1922c49d94b23c31c32d4b17e5485481b4bd010489ab1322dc568c928c439371024bca893b1723543d4c31262de39832455926638498a955c544978911dc24cb51370ce0714e48095611232820cab2444e48099616425432cab94526649c7909a1242e8a91626a85596a18e1cc750518e6568b90ab324af0cb15930c1965e43baaa3c8ac87716c55cc716a2b2538aa95a1244ec991122a45c8659924bc14665a961061f4be9336f4c3995302184a597915a15e1f49959c0e8930774ec639372b60faa88490952a44bcc92ac2a48b0f523c4e4ac89ca96a193a678504cf2760de28cb1069aa65b8cd0a315e638bb8af4ac28d2f0f50af28cbf09d324f7)
(k 9 28 0x14e5f8548d332cc297b1510a916a5654113a67834d412ba2c855ae20a95046906595e3c8a28cb30c274569ee1a61a65594529a2844987930a5c49d94b24e2144597b0d354c554a913a334990a92e430cc90679370cf63c47a8219e458578648d35049d89d2aca585587d192274cb0af5ec509460a3504bd96724e14633c28d670f63dcbd9532bcc084a9a6282a58aa8ea156a68519960855052f1424ecc71410a959c618790f71ea4c8a713a2c4a19b919255c509551729581ee6390a1143297b0ea55ca58ab049a022849d8752f65c4950a11722b4c089d276a282fc45ab623c4e93b3d45a83e86b076146a98638f716c2a4638af22c23c359675bc2ce49d410a330cbe8c728a5584382acaf0fa3dc951dc15ea98c72765157b13b1522ac5c8c71ee468558aaab64ec56d7131e67c5a92618e18e1ea9396f59cd29852b21e4438f72f6c1828d631ee5f859caf0ee0d654ca2af62149b96311e1d47b95118e978b397b11654463a960ab31c16caf2963dc2ac3b55ccf0c5ade5ec668b50ea24c5393b0f72a622d632ae1ee5f94b142a384ec2542a95629c459371721d44795e2fc4987b296284b10518459532accf0f668c5b94b14b5ec3b93b1593063dc5c93b2bc54cac815e5595133cad96f17e276ab8f5296aa87b25eb38b09675c4358a14cc504588f528a2748095f2ae30d2b06b15a2542bc5883b95d11a0fc2d8f624c6688b256564a595340431c850773dc5c455d4712b3dca714715d3dca115729651d5f0589eea28578a9aaa2844594b4cc29ca3a5e0b72b2558abaa62cea592f2e24dc30c53a6616e7b826a8a0b25c86193a2ce2bca2a567a9a60870a3275671421d42665494655ace60ccf296614a89791a6405552ba1a6498698de3341d44a9621624cc43ae20af54cae9795145b88097e15633537055a02328679162ba538af86f3066942acf54ac214c732d39))
(br 99
(br 128
(k 9 25 0x20c750cd22c5748913a0a094667a4e156c185b55d3dc53830c5f9562b8c312b1d43f88911e5096329e14215e6191615d30cd50c31d2a982d4539794e44489e85906d4a55d2b23a45f86134c08f284c315414e5793549c1bc958af15622ca36044a41926055d0aa28caf2142c6c78a9116159574ab0af4ac34cf724c408418749422744d4578afaee49c6696d2b25585595f116564b18cf25e53ca712715e14e4a92f1d25644090a2fc33c3f8bf0af3dc959261415dcca9352de256b68bbb020932ad8b12f29c30d7b12f282b189aa9e15d56d270af19e3345f8a522c142958662de4bc2f8a519e2fc5712f54ca35cc4bc4187f1263dcb987d1022725f88912a2941322555b28c14e518b51022748511612659d2b1522aca98f615e0856045f88b07523c308a70fa5bd5d2a630c30cae9461429592f1024d849d7714f6254b024ce930cba9831ee186564af12b29c4ac5797e256448498c310249c9d13921412aad89a869286224b89532b229cd350423c45861a565081265f94f2d47b95914e33c9b0af3246685a93952c528a955c2ee4d4a12a6214ac83794a27aa58579162a2a097909315628237946167294bf0a3274cb)
(br 123
(k 8 24 0x13a15b17526e9da824a4192578f622d5d0bf14328a554af1026552b1554142fc428ae272978398264af2be4bd7354c15e2387d1d22a464a6a13229c4e5410fa26c33af225e2341985f3160b69d88505615c5b8830b18af25ea088d0ae4ed2b15226ca10ab8c490661cb88e94e433cc92aa9d9ab2d6294ca9752b252ca298d2ee5c4a9a824f4554a997712657d3512927252c9a84b3164f4bf0428672fc259412769592f047192116304548c920caf039a5e2bc4bca70831bc4d833a765095619e2bcb501d42c94b55cc58b71569c96b16a1631bc8293909667cc38b72829592f16f4f4d3)
(k 9 30 0xc357428c2355d1ecaf0ae51b16c399f24e354549591d22aaa099718f60cb185728a186afa760af4ed6713b52c30e2bca726c20c8b0a128aa983a92f28a54c578a52244ec14e5793b25e3a4a32969589d859caf2764bd272965c45f9560748892b2c0aaa698579410ea3f82a43a94e658ae89b0f64ec3089dac622c5054b0a154ca28a90a7186958af95615e4acd30b08832b2aa996498538958a7414574cb0bd9632de24d8f2be534ac92b2ceaa8334af85f126c792b5142eeae92f2beea86195d6e415ec78bf2f26bc7494b25e57d7106594e30c8b020c9d2bcb50a71fd390c1aba13b574a089b29cb58b50a753c9e8538b526a5783d90633424c9d8d4a9e5acbd89c9452bc9e98d0304c91d55d19a1af6056330c1921d25c8b515e2a45289c93a13ac889519a355352c6634c198f2a6ab828c4f4a72823a5392ac15d2f2ad9272f69c8498c91362aca32fc09555c9d9865aca094f59c1266994f0ab29c7f028ca119a27a4d5792ce5053932c336648cb31a354698a52242fca994129a644b181469a8c96043c97717e1c4b197d0a1574a695759c2ceaea7a14ea289e96d28215ea894550c15650853a862d45756733428ab78a085596a30c409267485153d19a59d3b4ad290af0b959c0832bd5b2c23a44a86913b24c504b68e922c1d25193616a3b9450af414a58a955413657a521514ecab12928a428515290c34d55704495e6982d4af05596a29454822c952bc478c39354eca58b913526c2bcd359c30c4ec61a823b89d94e19a2a43a8a527a468578c35e42150515b27660ca5883156498234a899a1a41c529145564829412f20f2528418ee4f42d49313b1565484193620a5c84f55b34d5d1554bc2ac22ca316755c9e83a9a652d534e453c5053b09a87911c4685914e3341a9292bc2b9570d21f48292f324cf)))
(br 64
(k 8 22 0xc11922b4cb0931cc33cc32f622c32d711d20a75dccd9712b24bc6a8b51868086189995a6986594219e3d54b0c92d62d45389b1166743b98f1a64ec6a9ee2ac508b52540ee304954cc4784f09b54ca587f0f71ec66927116186658d51723255709909d56497aa215f0cd55cbf94b27a404254f50c33a4d32e64ec146459961962645a9571aa54850a5e95833c54d770d24bc95a6a34cab94714212a7b8e92a282822c29c3f9a6958a911e2feac83594333d45)
(br 149
(k 9 37 0x1770ab06197e1fc1bc5f90e2e42c90a504d302029c97e17ea289cade51c32ac885f9d21427b93936261caea522728293d2826986993a28c1cc55ae64982be15d29c8b6047b8d52aa5bc57c554bf050a523a461d3920ac0926272b685f8de17ea289485692a4dca59451464145c89d0fe4284588a1169e94134c5f034c24c7f2858113c2c47b8d513a2e4619391561563044e84298628ca59412724a93d1b422c0952fc6089110e2746a89b1927b92631869860ae65b82d417c4486920a33480851ace5742b13229cd30a19a659c6196363c2d89b1820de6a84c86183534cab09d2dc17e5595d14a2b4538b51362e4a1916034c6916294945254329552a22443184911216230c991823245f8d617e30cae93720a3046a89d16e514358c91724e46d02c853b0e68cae8891160b24c989254b58a3aaa3245caae0316549a94527a10ac79a62baa08438b218134d8909ca521a6a88910844188b254e08699461a63c87b0c61b4168491aa1bc302698a72ae0b42493226c448c91725082c8b7192285732bc1392545b97d26e1b4cc8aea7a514234f734c4f4c10f718251d7109516e304a388931e57caa94e3541a64f4950c65f49a86d0d35146547f4a4588b91927a82521d24e55f20a4dca39452ceab93d0f71fca085a8f7186514c58b92aa7a8618328be4143996e6981561462d456a021d43f9a61565b8c10792741cc890d355434c350ce4a8591725782bc5b9051ee2d45c9a66a9731923b93b18309495e45822c4495eb384aa9618630eb3abe1624a47d0578a3aae9494b0da1ddaf0b3a521e4c39472ae5ac668612ba29c2c4d311252d6f06aace514bf05392aaa8c932c16261c608992bc1425b94615e6a8658be16332c5c99f5ac2ba7b8a72c628c575293161f4749431725f857af616732d570af252a285fa962d4af9521511554e4af0b6334a595d0d221434cf72025cc748559521dd2f)
(k 9 26 0x7a9462765f8ab1622d43f87252c4584e49d0a42d4528f229615e559221562c44594b29e276c0aaa0f24d853955224224808ad0d623c7733c116578ab1126a8690c3334608a115902747d1869998f0af28228d6f2be2fcd180e4af1bc1bc6504f2525381fc9d22d39129574564891822fe1e415e28ccf1674a539155644ba8c127a9382753952c0ae5399a6582ac5887b91e9c85916a1a460ae2022cc31263dcab94b2a66784eccf2d50110526e5887510628a5689b11e1f44e4cd0f72fc508c126474827422c4db025645eca5aae1425585b8ee09b30c1d4cf0b27a82ca8a9c88908f08f1572c499b0263c558651752744e47915d53c4a46129622455ccf95d56428c5b94b19e2fc309ea8084794f28a4dca197f1122722bab39293d44049c95e28ab88949396a43d4ab159554ad0af2ce564c08733221865094b0b21567a86119a224911390ad274b895d156244669961591dc9b89ba8a53cad86194252c669d20399324a5011ea2023c8bf14a224588c116e3362786114232cd534c559565f9922c46785f95e2d45c8cd0f23544a4c113a112ab8478d216c2bcab8d519c2ac679261925089d8cd1822bc6a91615e0de3593b126b98ad1390ad1ac13a35a022029e8808fa13a13a80ace16e5083389d2ac24da91015c40f2678ad0b2aa849a6e1412ac9103ea664145089332433c558bf28c22cd532c2442bc6788b1aa2c4cb17e28c6086b03b95e7b9360a34dc64849d3d2742bc9b17223c489452ae2d44c8d510e24c978328af2fc99b3611e334608b10ab2fc1165595e142448b915935432c9b33e4144149d1261844c8b515a28c5392f20ca9))))))
(br 123
(br 152
(k 8 22 0x334db0678b736c3d8ab11e2ec4195e56ca188517e61c56cc7a561392fc4ac514db15a2be4ad972c22fca7266555570b0aae9a85792626a4ac9ba7617955c8110e134468771624bc9e97224c3c8990a93345c4a31672cc9a82e25d95236cac8990f2578093184978b127a734b1976b89351b62cc6715926a5c4cc8691d455c5987531a6746d8a12766e4d4899296958694ad2c62fc2c57128e2cc978791574acd33442a22de2ed7324e2a4d127252c3d8d308f17e204c389526e2a4a694b1d62ac9c8678bb2c2624b193929a6d92b26aab855d374cd53)
(br 149
(k 9 33 0x8254869172324ce9730d61f4508932864ec2c9991021b4c19972b65c44c97b22c2bc1555dcab95e2e43085da7a58c22cd504c95e50cc597e4dd39050aee1f52f11251cc0aba02656310ab9aba06b5753b17e2cc6d94328e63d3f16709da72b585915d61cbf95326e324599d9392624cc98128e55cc8855aaa5c4a192f10aa68aeada52c2c40bf5744287733255c50ac256ca389930e2748b0c236c40a8a1734f46a88933a63ca9937352664a395b31a5fcb796329655d950b7aaa6445ad5b3323acbd9810b2204b88831325b43246ec599372b65fc9e8bf4e4c0887574575950c72762c44598f0db15e4a9990b220436c7f10626436d3f51456cc7a5e52c0b12aa4ed5d1729c9b52ce2642c85fda11726d44e8fa25e4199514561ca19912da2d6c0aae155634429973562cc5f93730e514c094b2b655cb89912865b44492f13b4f54d29c624508624af16654cc9162166c7857ac62e663ca195336259ca3aaa1d4c682bc896642849da7e28ea695735252cd10b58aa9535bd392b62d6ab8459122a4a596332a28a2b69d953152644d49815746053d15734535)
(k 9 23 0x9a89a8ee5ec127325350b22044a8b91526b4468d56044d58f2a64fc2b24d55714d63d5d0d1142b98b18579454d46155936e5b4d489a83095314e59cb695510a6a4c4992c093f06495eae973544585470a11530a7514514bcaae1d43acaf2b26385393a17932419a4694e5843d8cf36c588a68ac8adaa6c2961162514aab022ba9fa720ad36c5f9452e66746a8d1151564b6a662a2564638b09b69d89b97f1530d11422da5985994e3984888b15f25e509761223084695249c22c4fc12ceb1b653a7227e998a98cab9859a6a2ce28a6d8b3ab21775744aac20d236d7b0c73549784e533181344156b395d1b63daa61591ec93899aee5fc97a6a1929b89bac61cc990a61bc4188b1761a25149107b29c6a95f25ea8854cac86a95929c54d391329b8b7116d585388b153544af94725e584ae945356b89431710d118e17eb6aee0bb574d508323459c6508d2cc2fc46a664bc1a2ac86a96f5444a8a92723ac558c71516243297954d732bc29c2ec8f1a24d497ab60d12b2b3831ca70ab3245dcdb1a622c6dd5b15257c324995742ec6da862b615e9b9ad2869a9334ed3d)))
(k 7 23 0xc332c9b87d17e050aba9baa22640ca579512a43c9450aea6e9c94f1d24c49a8ab14736cc70932a25b94b0bca6eab8c313d29e2baaf98d17e63cbf845a7227a6d8852ae9397129c26e5f88112a53c49c5094e17ea98831362a67485fa8e22c4dd312e24ec498cb4cc59c4e5371d22149d92731e55ca3a7e1472fc65a8626a26ea89622ae9784fd370b951ca18e926a4bc9887d29e30d2b)))))))
(br 148
(br 109
(k 9 27 0x60acaa78ce8f55a49a94514f2b414cc90cb1629c8b1b223364e45f8c12de3d4648656046656b16360c748b39612c629a7a88512e324c68c108b284aea821422c4b38a2a822fcc30832ba1fcac9a53225bccd9632d614c619652be4d5571812d23d47489c99e2d6ab8852ba26a7b8a68f5504b50f70a92742956515a2ca35c4a9671ea2fc549811845e4751413241dcc10a09ae44855c9d4d4a2a920cd1f4274b196a9b84b8cc87b1ecb71466b97f0cb4fc32c4bca112ecc8851066193a2fc3f8cf11227230ca70d730e4fc589ea15a2ac5487f10a3d41963e94e294c90c31927489c84599d5a432cb1165574c094916aa984d4c9272ab8a9a6e050a7e1f46baca6ac3988329a3a4bd9572ce5256302545a9652843247d1563047a93a2fcae85093f1ea5245657f17e1f43a4c929c12e508cd2c428c6193f2ba6bb06ad85a9490e62aea993f06ba9234e9e957272674c59672b6af97f0c64dc304ae8679d2518a9a5e306588d1833ac63169f957052b62595671672a45fd3728a36aa9a820b4a7a419672b6b583a4b594e22cd59b12ae6bca98afb4657429d410cb304c185a85b0c92853f1392c4c34ec5e4186ad8c730e1fc449931ee274a49425ac13f56d3960c2ac529920c33247d0299922fc358b105aa7250aa617e30466b167584282d4c314e9c8bf16533c14ecd8b793f2849785497eb18509121864fc4f9ae282282c6a920ea5882f2524ad5f4a09ee304524a2b0e2ca58c14cb50fa504b58c116254ca68752ae9b8214a7aca30c5387527a6485a587167504a28c32923249ba760552d4a48a913a2d6cf86b15a21c9b87512e1529c8a793f3245f8b13d543)
(k 9 34 0x2dd3329e3541d25793359cad8c937e1f44eccf2de564664bf1595e4cb1333046acd70af61c5bc4eccb5ac4eda713b196cd8b58b9acec7830d3915b5fd6927a53d3526e5046ac3b8679965055f061996524648b12821ae4f9ab1d29f92f09d84f9463053560c19222cad8d730c5793916a04a9869caba304324ab3564dc28a354c35041cc8919e6386382ba61861ae6324c19334ed352f2063a7632ccc96519261ab65aca094f26e5344cca954c1561f4ad95711e3245387b1163049f8a490a2f69c93b16f27e53cab95935cc7162a18f70c91414e4c195715353c27cbf98609f5fc1fd392b24bcaf9832f25949a99b57414e5b8c356c27c750649964184f94f4cc4d53713b4f4a18618cd1925943a8bf17932c9eb1a0a7afe4f8549921969a89caba0f2418b591650c6098e17f61c5954129e5e4ae8a0912112ad94309f4cc4aa920cb19a4f49795228c378831412ac57454d411d24bcab97e1962744094e0ee5a8a992a13d274c30a788b4d53313f50c56ca19531995942d47916b2a61d2508a1a5e4f53f09d55c5248315b4d41f4cb31d013ac32c5489d8cf11220c5398331e5fcd78aea92654a997929e5ac3a55f31cb787f0c325e5fcb798332a5e4a7ab661c9b8bf2663dd63))
(br 154
(br 128
(br 117
(k 8 26 0x1671ee4f43c84f9d252c1949597e2942dcb99521a25886894616e08f2a4691334ec1d4c332411e5d49e9590721643c98616c5d4e927e664548619622665f92a2765d43b9992a6ab8a489527a594a595f14e1e49f92b31c15b1a49994f3325bc5a8c713a1e43b986418618c92f256c4387f0a72dcb794f27e2fc639535ac0f22244f99b31e5dcb729657c9d92b1a213e4184f88e1061ec7d14b2049e83f9465bc4385194f15a2fc5898631ccb0688254ba93a2a67b8c70b71549ca921e4691464fd8303b93a52cba8f74bcb56648f0b127c9e88108b5244189d1321d2ac87f0b52ea978890b52a49b8afa76186558c905529430c670749164f4588891060d6b99371521fc4b95a10e15c9d87f2b65184e96f13232428cad1562940c64788b2c42f861a762a49bb0e0de524bc8a30b24e4748891324ac9b8a515222c5a93b1625385893d2de31ccb0b14fd03)
(k 9 33 0x9c93d167514a48e917f13e998b7ab213eab8bfaaa0acae6658a72de5242e84f10e2665197d2ae3a44b86f306c781d533162614b58b52e625474aa613e6b85cc5fc302c7aaa575332b6146be996254749ab0de9d863b3e13d32c4f88714635c7f0a909d28cada9e3064782ac554c32bc5a93d1d22a4648f533c5052f04ea5616a6b9793325cc524c725e564baabe5acc318356cb0897b5e25ea98adb0e2a441861a8257c66c87063a5e54c5495b5541335ac6b2a621c528ad1922a45193e019c7d124509865f430cb095e28c28cc92ac2744bc4e9592fa5843c96b2b615ca786130cd50a14ac45813aac8ab54caf84b95e658508c32929e814e61af2224ac8972c21fc5484e93e13a2a47d27a0af5e5c11aa588ad8af1495d4b5863aaa4f46a88b1622a4b50ab0b11566589916a56c6ab162924bc9c93d112564aa8ad9320d6438a514e5046a85b1562a430caf1061564f98b23c047aea5a92f30c5688916215f22c358ad25c4387f0ce18656caf14e18eb598b06f4ac2d63c88b27c408a50a32c2648a909f15e4ac833a413d1533a45099956cb589f30cac8c914a10c658a90ce2bcd704eaaa5f4749871620ab564d51529d8ba8549162642c58118e5041ad830a31549d8c92722b62c55908614f28c671794bc4bd491595545053d1551aa30cbc8a713b20ca28c91ae12a2c8ad2bccf40c05aabe819569b82a4df8a52aa27c5b95332c4b8871ea60caf92f26e2544786594631c6797e0524cf54caf8ab2662fe57d3b0b1354cb153306638b525ea5856cd58c92ce344cb93d32c21cad26e23cb78a708152c6a8af0de1625b8bf18e2d4c192f4fc2fcf7))
(br 123
(k 8 22 0x27d3b2de0eb31eae89ca922f2a084fa5653d5315a4ec9595d0fa294458a91622dc5a9b65182822a4db324a105a8a336caa8951161dca701dcab29e0ea608b50b61bc569b623c459ae12b25e5b8d713d4ed330ab2566a8828832bc0549d6a4aa622c298d511e20ccd95f1465acbf02ac730ab2a6548a70ca244db28a23c4e8951162c46a8c117e7a82dcbf84e8f50ca2443ba7213a5a8cd1531466484ea8a6d8bf14517e2d48b14e2046a8af26623cd11551ea2764e8b51622a4cf)
(br 103
(k 9 34 0x6d8a92b64f4668239462e46398325e0891926ecbc9692b64f4828db0419730f6244568a71162fd3319936cbcab21a2a599616236cb98cd16a31cb7b562de5f42ac5249d07d204ae89916a19645aa662c296acae60a927cd50cb292b48205335858715b12a2ac31eaca7655ccc8ccafa4f44cd6118e5a4c30ab1b6274579ea067047274578830e21aa2c965192574619962d49e93718ea0aaa23c1f4638ab15a28c578a08cb2e654c3581bcc311e1ac6395f0cb2a46aab262c2bc5486715a324ab95627a4597d1594ec61d69065adea48264ab29e54c5248b2661e4ab8c73341aaacab62ca5bcda9a11332ac569793162ca1984a99a1aa5e55b2facc81d4af19a0eab085491656c659816ac154274c715a54ca093d1166daaa06abaa0618674853cdb27615e818ad1b757440c9917560ca0865ade1aa9e84a86595e2dcbe9412ea60c7492f2962b53317e2e45d45c8d5156274b50b92066185a89d0a3306998b717e4bc354c329627a2acdb06d93a324f50a32bc40cb96a4d70c31ea2f2564648b91792c42ad2f1b62a46384195e2e653a060b636cd12ae09f28a62c3f8a92f222c3db0e29cbe8689b62fc829960c7332ad903574564b99572ba6ac668e925e4154f1835040e4b0b0e35cae965106618733165e4c19ab33213a4c87f14a2b42acc925e3a42750504f93a40c32c9530226432d9928a164748a72c45b97d11617332c378a71465742d8991222b4459521564bcb517e0a332cf519a15932c344c32ae53cad87b11629c2f6a998b0ab6c4548a72fa22d550b23a4af0aca065ca661b605896125533133344b999623c5c8c75bd39)
(br 153
(k 9 33 0x9ca7252cbe96527a284668ad1822925482c44a8cd1166657f5ac9f1414ac3a827c9d8ab274b704f93adf82987d1ec27c548b729c3545898628aac854979162d78be9925bc2ce27c95853116b587937e12c649490ae4e43d9af1fc4ec3059f2b652cab8e9282524df977105324959af3ac2ac61946272c1832cab1862d47a95b1720b784fa82524cb27613e619af16aaa80c8af4e49d1d209ab0815e6e58f09e2045094937e1fcb789119aaa8e92c228c9733652d5313b2a609f0a75656131e354a99452fa5d416dbf35e15e508cd30c748659620a327c890cb1465dc5c92b2722f8cf97f1fc2e62acaf5bd030eb142564828990ee09531e818a51322d43d8d51465384e92e2f25688b1521d65885899a16140cc909f2e44484e96e1fc6f075a0613a1624f8c91aa524d790532d4f052573142534a995d27a2b25bcb98d53366c4a78831465fcae93919a1fc4498b555034bc32c5584b855b060fcb59861963f84f95e15655cc18c34ec29e65a962e6979ae0c31752dc4f85baa66fccb1aa3a4648a333660c978d72922e4bf)
(k 9 28 0xc740cb498719a2bc9d95d36a5ac6181863595b2ca2764596940cd88b59b65756134613ac586ba8217230cad0a311e6482e49d0c328c275372ba9582c24acc316230430c211222a431873274d509715e2ac979550f22566488f3722e4749792b22a414223c588e930c6a8b918e1866b8cd40d6f0ab116284668d50a91ae2e43198e324ad8af2764485bcc31491ea6d86a9ae68cb70c715e244568c909f35c7f09d52c31c57c819792ea559872ba53c9788b10e2d631ca095d25668cb78ad306324db12b2bc668b909d4ec2b69d986156a58b720c5f82566197929e22c749411123495515b1dc554ac94f15a504668e91725a4a4a062063f9d61492743ac554a0a064ec2bd2b17e618b091213a3f94b2ba6585647488b196aa89f27e5245ad6116160c62caaab63161520cb5acaf96561c648af584a4a5619618e5795f4ec2c88191e2565c85692b1874ecaa9a332657c3996b4dc32cb712b2fc4dd4b103155206619832924eceb12b354a7)))))
(br 130
(k 8 26 0x1929d9791966189115a35c68d412721fcb18890a0ae660c9c9ee4cca185942ad3b0b72849e94d3dcb19432d635c638c30c332c35c584a18ad27e29cad9571723256b6b4c28a51412a475a7a2049d0668c34e43acf72fa2042a56b14b60c5c8bb99299835cd99861dc4088b0fe2a4449a32c6af8e94ac1164ecd798f2be9592f10e30c4e4cb2f231d5306b8ad5044f54514a5e4b794d2721326687f0fa2825394f0308a74e4a290a13d324a90d72725b84e96130c6ac618c128a1cc3f9632ba4dd570a32c61cc618690aa304ae93f31c27c5394f0be658bf36c11611627565196196a08658fa196a593d36c998c333c284958509964e432cc30f75f4a989e94a33cb1028ccf0ba2045bcdb32ca185c9862deb08b1ad24ecad93f2fe4ac2dcf719231cd1)
(br 160
(br 128
(k 9 32 0x5ac519a253c3192b1425f43d85187213e5285598e16b4fcbf17357ccb0d118e2e84eca32f21f4479921bc1969f96e16eb189985fa565245545d29657432ca30961bc8b0638ea61830cc70b223c998a49525553d1d22560feb58b70d62bcb790e2d430c74a863dc1465b85ba924f458828d5332c2dc6f2561732dd45054a925589f8cb21c2a4b5027d6b4fd6514555c5253b09d08b13a639860e61624e8a297e23c9b8b518e192559a275868850cc331c7b9632964fc9da5e16b14631c4388d196618b12a63d47b8852fa3245294b0d12a45a99e2d60b39ea1fca98e94acac895946514aa97531c5493f29655c3553b1ee2fc9992a18e4fcd716b06b2acbe9590ba18e5195d19261c568870a5146564be98f29e5bc5684326631ccb0cb2c427c638991220c43d85912a574b488f16a6a8558559d628cb79371aa5f45488f19c5245509102d65646b3069795d2ac9598f19213c749af26e53c3a899196638a32bc4bc6594e1466b96305a9564585aa7606d030aea4e47527427d530752be60c8f0a49422e8a48ca0d61d463aca28a5889789d2ac2bc958ab13a13aa48579322765ad592545ac35e254478d65a44395e6a83a46b1324e458c6113a5a9860214d10ea5744a8961bcbe8ad10e524af06f22c2c4a908b2d65a82c4ab16a5858b0ab292528c591e27623cb08aa58c32c5aaa60c31960cc9793b156524b48872bcd504c95e64828c5e4528a359cc58a729e578c319b58cc733d03)
(k 9 32 0x1922744ba0650cb096326eb28870d12c4748ce92a266255672ae53caf9770a362cb1a0621c589432ba5e474aaa2aa34553068aaa5486597e15e6b85d0cb2dc214db0a91332ba66cbb95f2fa6a49b9732c2594cb5bc60c81a560cf514a51671b607159c6d87d1ae284438970c21d49d88f324c195317e2dc959ea0b2aba1d4b1979324689450a12c4578a997e50c999ee2ca36cc7031e6792f16281a663445b8275651526d96a0c93dc8187b9a275818e2753b36c3863d4db296a49a711e2966a836ca75ac62d4309d5bc284a19550db64cb787f15529c36dab1822bcab0b0a7636cd38284c75246598629214b26e35549274eb0a19b626eb19ee09d29c254831922b46585a94635c32c8915f186c384e91613a5247a9823545246a9d61d6524528c732a22c6a8f519620cb70cb2fc13a6195e12a28c528b71922641b4c10db19c458a48fe2fc31caf196554ae8a92ac149304db3dd2b0cb095a76164478d513252cac943254b10a91423244c9432aa35c9d86aad630c7497925e565330b50a9534468390a92bcb29ad26e304a48cb09b8c109f31cdb0a757431caf11eb18eb06f29231cc30c71d4555331610cf5544b155174254329a713aac84786d98e5285bc6093a2b45788f0c74ec458cb186574999ae0af22c6384c9862ba5585d1d66a8b08a926e5881524ead621c5a4c31ae3a4a48eb4ad034f45949d89d8a126e65cbf9791ea54c6b92f5553f))
(br 157
(k 9 29 0x958db2fe18e15e509631b619e6b95714504acb38cb1d64f98d67d611ee5d4c28dea0258d55053aaabf8819b54bc614e95ac355af1a766c535490c315b584ba8b1ad22c6a48a30e92d653853a56356808f72caaf8a18b0a065a46b4648cb304d38b19ee356af881aca1eeacaba1035545846789d30ab48a31ee66c65881a02c58b1853a065fc658cf185202aa98b11e64cc1a6e3061d2d199f2fe23c8099352c3acaa8d711e19eb196715612b36c7490130c3ac61b0628aa18404d517f36d0312b2ba40db508199ec5b0e29215eb0a661651a26795d12e27cb1861d0330eaaaca6894d1725f53313329cae98556426681a5e2ca528b7067ab26b8e919a30e13a689b61a230c5189d50c5f4344cb2a440c558db31c2ce31d651032b2704da9a91622a4d3b0e3d4bf9432e6c192b13305a9b65ccc199f2562c4ab0514d118640c578b161c549612564e8af972206478c72c64bc2bd7f56c345a327e0c914e2dc5884e955344a29b64cc6b8b911e2bcf705b95628c5c8cb18e2d4618750c9344eb0d195d16a61cc31966b458d6529230e2d46b8cd1d63dcafaa62a4555891032c29f98b0518aa95714e61861ab22a5031d254c30e618ba3ac7b8b71963357d0cb1671bd2b0ab26640ca540539)
(k 8 26 0x33253cae97b30e2ac6198315e9c93f2d619e57436caeaf268ca7833d8b2c65acb785a9d20c329eb4a021012b2b5aaa1a3404a79393ad3d0db060af65bd3d5250329e25c5f8e92b21dc5097536cca8639865acae854d3912a3c8c11014fc448b115ead8ac8d096740543187186324316b28c95ed7310314f5646d9a20cd820cc719a2ad551b6818b4a7e2b2b1880b164e53d10a3d45f95f2920e94e55b051ab6cc8a2ae6354a70689b668c679a93365fc6b9932f629cb59631d256413e6d8ab554c18162ad8b94e42d98f0c91a22b4478b954ca32022bcb99ee0b9a7228abd98b2ea644555011828195b1ee2dc5f8eb1ae9994b))))))))⟩

theorem closed0 : ClosedState 0 238 (0x20010040014000200000000000000000000000, 0x8008671b5028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x8040014000000000000000000000000000, 0x1458f50b1028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x40014000000000000000000000000000, 0x5afd0b1028000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, false), (93, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, false), (150, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, false), (138, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3.result
