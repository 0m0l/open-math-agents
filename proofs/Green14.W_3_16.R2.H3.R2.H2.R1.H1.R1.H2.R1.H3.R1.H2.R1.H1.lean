import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 2 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1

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
    ClosedState 0 238 (0x5040014000000000000000000000000000, 0xb10a8000000000000000000000000000) ∧
    ClosedState 0 238 (0x1040014000000000000000000000000000, 0x10040b1028100000000000000000000000000) :=
  ⟨(br 117
(br 139
(k 9 30 0x3f8932ea31ccd95912e54c4d94b17f53cb593725657c4a99330c2bcbfa4655c29d3b2d616ea98a9ab658c29c6f12e2ae4d891a6e5cc8391312b25a4dc839532261fc4e97324c2d65d896a8a5cca9a9ea386084393a284468a90d64784dc6d94b27630cbb5249f91b0db0db28a294598d126e32c608d50bb2145495e05d8de6d96e52c176a494510646c2084f0ba10a359070b724c2ecaf35612c29c612a63f8790a70752bc950c30752565b8d11822823896326e2555f0bb0951063f9072ea16e2ecab8b326e2644e8a91a24ec608cb1aa254a70f2bf8afa26166256618c114a2dc3988915b2ec3c8a0a260fea5a5a1229fa660a752c8986988997612b5046a95527e658c114e316a284e92a5d452d4914b41d332b23a44393e28e2e252cad91b2eaa48a4aca23ca79812be0c2b99571494fc53d232c228aacaf21953446a95512b1862a43a8a512e32a234af2b24a8a2aca27e2969590e1e41a2a592b1aa5cc488410ea53cb58952cc0529665659552c6a88b0bb2141e4910d1174244d329253c344892ea2844c8514a72462644988b30421c5d95e9684dd5925a4fcc70a10a11d44a8a914a7486554b27e3051347c166528359632b623cb58bb5944b94705b94f594bf8af058d652ecad8c3504ab89519551cdb0c35644ac4e93731c27452d5f0de23c9b94115e6349f9961965484f895304254598a514f2dc4787535529)
(br 145
(k 9 34 0x51c2541fcaa86b30252cba861146808578d2304a285788b0852ba4a49985528e245371465389490132cbf1014ec404930a534c5744a52b35429c405572e632cc294534434c7518620c2524cc8082c94a1d4af1a254c294cb0af354408932ec574b78a924a514a38bb252508518bf12236c4a4d32021844dccb0a52eca58c3125345510bb2742e6ab96327e5dd370fe15c22b124acb696129e50c6188d2b229a202a094a4ec575212a22023a89d9aa27e9289faaa514b88ba89d2ec4189d8a11aa2865bc5483f2ae538ab92603a95eae9132762a58f0fe1524e8ab9410a94a5010ba929242514a95cc5cc2dd4f2ed4712b2a25c4aa90132cc70a2a7e9685d8a595926620c3d94514b2741dd2b3065d4a788b29c498e92261864a84493212a2ec4c94f1124a44597515e50829cbb2a43448989534c5285bc3092220c60895116294508a9176658608c32ac0ae3b89292266c6982e8a19552ceac9332da0f6a692b12a112a29521b44048b0950cc1dc4288a0c22e29298d35a4b444929304294184bb1222643188b28e52c36b2a0871525344948d244a29a21795148092d31228e3f899252254448d229a6197e2b229cd513714d2be3d8c7a7628a2b89b8ea342958c4b3e50c9f8a1a8e09f92a664d0945534448750ab1844fd791a44fca28d1182618ab98d0bb514a393f256df826e4fd01535ad0a10bb2952916f1766a8a2a5a63851c9984395e2969597532e5cc458e930c29cc114a1866a8635fd1f)
(br 148
(k 9 25 0x2be165304af97e51ca91a61d4498951aa2cc3053b13a2842aeb497f2ee1d44188732d1f2a61731474ac6a87717e8f90124a284c30c32dc28e5fa9e11216e698c112e2bcad96b0d554ca1830444a562844e8cb11e6dc52897336498a5b5a67cb18ab2b230a80a6e0d52b2a38c296d17e64cc09252ca55c47ca94ac51d0108329e4ac5f94713a5756305fa3e60834d5f15e1b4929592865ac559014dc5098e2ba6d82acc112b23e614d1993484304638db5cc31d4309f564294438851aa2a427d5958c58c58d531634eccb0a716e2bc5595934c10a29cc295d4846594127614eb284788528492857ab26188f8a71b623e608d312a2dc658c32fd071210a72ac6a8a195e25c4d829c831025298316623e4988f93e15e4e84e98613e2fc929832962754f2a629e2bcb714236cbb1950ab2ca30cbf1073544e8a11b652d33029cc316e1b62dc9d2862a4559371a608d494c1106839592961565f82dd3753c4b84ecc125aa3901176354a3)
(k 9 35 0x1251471251124f8d510a28e328c113a5493704fac6514bb17d29c2ed5114211a2a89113734c618850ea294659d214e10227c9d1121d4c694f1aa4a8534952a2aa86888d2e65544a90729e4944487514f20eb28b9aa21e54b47ca08a310e36c1a12b271451db50c253463971112274528528c3151354af8c72eac28a692a694685251828fa762e62bd5548430c60aa62a246c928bb2dc3a48f8a3a8a584a795d2aa4dc2e6a389f5040932ed371865b93f2ae18e838a38c34cc29c7911f2544388394628ea58a08bb36c282574a597351c99abe35a4cc4a95f24a55c3a507296a9a560b2a8e14a998db186959732ae46cbf058cc751c9fa261a232c274c31454cc2bc9514b57ca79570c351c9f88fa5636c51828a53c2dcbf36e64cbeaee16ea3a562ac698db2d630c5d831a5f94a9993b2aa52d412a6808050a0e618aa9aa4dc3088915530465883a962cca79a947d3b09d94b41c5b8b326e23e3b9474cc494a32d2236a988f8e95343a4bb10e36c31c618c10c7152aa8951aa53451c5bb425e4a8a422fd4906a93b15621c5f93f202184d29632a628c5799326e4cc4b88551d2d))))
(br 131
(br 103
(k 9 34 0x2bcaa92110e22c2746589994124224a6392725e47cc92a21212bc51a8e24a5556f48c18e529552ca5444596f10a51d7102a4cb324590a70a932c449472ca5248f91725e2756302a4518771929d9965d4b38e910e51c979250a317e999492a6878918c72ea3a4a492723e1e49091725e3a86389d83a88511656c4794621c246acaaa2ac555212745f98614e594408b729e51c64937112294b58a90c926c51caa9561869499a2763249b951051a8e31e9292360c335750f2514514528ab11e748870c919a5f89da4e0ea325411510a5505210e945d1b0a319628a8d9ae0b7a1e4a4a99692bab297528a66cb894f2f260c4595528e54490a9221e8d91709d48ca089198e5b95714e58c6882742aca54ec3a94f2f25bca399213b46c930b71461d487996179324b79531ae46ca290f28e1cc4291a2fcdb036c8da1e528c715e698102518652423a4358772ba26c1c986196578cd0cb29c4996b19224e6d836d6523e4a4c71aa15e528891332a44cd370a32fc9f)
(br 143
(k 8 32 0x5644589d0c324c5292b0ab152909670f21867494529a52cbe97136a5d4255a1159594a8a76296928cd24221cb48a593f45c29c4f8c34a42549714b2426549592611613a4b8af2423355332c2766688524e5ec4088b122274335292d654c9192510e4ac9089194a52c750c709d9962ce958a2a463a4908c111e4e87715629c2a69da4e5b812b32c35a46a293f29a4a4a19491865f8276539862b69189f4bc484a59ae3025244ec9531a5e4a884f24a2fc918791232bc958c316559c7492f0ea33490a6609d32c55a3625227c6b9120cb17ea288724e354a588d2ca53c4f93f12e5248d8d722e4bc7f09794b2f2a2863cd0a56b497d12f52424559159484a8848a4a122a68958344bf186634638b712ab88c10ea335231171235155512b0c34cca194d292878d734c4ad47)
(br 148
(k 9 33 0x142204528a32862344589b18e304d312e5fc32a5b9b61b65584293e21e548958a90c9152545230e6194b793310a24625499827cab28c4384aa422826d84f8db2c2d299612a6093a15232c6dac60c71565797e0b5a7e58cb7a564ec878c922e54c998870af34c0592952b21e5f8a10879466084ed591a6324b709597e2acdb0a30a5484ac8db2862bc9f24c1969085bace5645f92f0ca1466994f1334944acdb30a6b89d82949f8853262dc549652769589da1e304930b727c24c7535432c6d86510e4ccb78972425644588515e15e302b292713f2664ec9396e10f1d56f1265b84d2c6564a18a304b8ea388c92a20ea30b1a67436c850c7234254478852de25c41869114558b2a9a2862ca65b0a18d32c550db30ad2865274698d517e1263549292f156194c119a618594a319a34c5581d53b4bc30c9f0d363c30d211512ca30cbf069a6e4ed57095986998b70929654ec9b866aa232448c4aab2654b4810261aca254a329a1234854112b2ae304549512b249ca693321e324bf32c4cc6193b2462ac830af0a530a638639aa1a63344589f2662fd6506710655a86276143594c32ae53c2a850a4a25450ca51962ac5b8bf0952faa8858d435344952305098ea08a092f195294d336ca70d52de4946d92319a50c53855aae4ed47)
(k 8 29 0x9094625cab8c09410a32bc2de53492851a96539530fe21e4e93f12360c28d412361469599609d534518f251c24c5bd4b35ca992648c48cca96e544274751aa5e4d09a524a5d42957d2e209f30ca729e34c2757709d27eb58aba8e90832448cb7182234d699d0de52ca2965504879a127649c8d87928eb382bc9d15222c6087f1a624c5bd4b1924fd170919a62a43a89d10a156538a52767488b93b335330608308c1146344d319a2dc52899152324b589f1561a66b9474ccbf0428a730c669251921ec5f94b24636c9593b4bc22e14e5f96b29a54c9f9471522ac24229c91a8245cb714253c8792f0ab2bc2acd119a27d33276448c7))))
(br 109
(br 135
(br 148
(k 8 31 0x224b294d13e1d43593312e2bc4d88910e5b90a1944983508a33c4ec55c5b9512a624e55cc92ce52ca783b91729e56cbb106b293a16e6989598e2fa32c5528e19251ca895712e26c678cb1a628e63a4a0af5941d4bb6542842ec853345f85f94f1262742a88112e2849d989106574a995707715e0a69d8bf0ce32c499632ba45cab8870b752c63a56196b4959097534969470ab8bf4ad2f09717e3346591e1272ae5794d2a21ec9788729651c41ab60b74bc9b2942dc5783a94225c9696d2ce4cc478831765346692528e2fcc30af1360d44194b1262fc3e96d2d25345b99525a32c2a8a313a608ad8a699623c5f84991253ca893b25417653c2554d2a24e84e8bb52cda8a5b0a2ca448c917e099aca544a693a52cb70aa494d7)
(br 96
(k 6 17 0x28a1ae0ca5789f0d723c898ada561ae32aca5242e9ad2266545f97515e55448a5a2764997615e24ca584fa662dc6589b13292825c9d17e2bc95)
(br 128
(k 8 31 0xb29554b4448c912229ab788d24629a999692ec2eca55343a97932a57cb19332ea28caba5e25eac94713613b534918872ae59c4c947146554cf186574a589505da9a6b8d1057ae6192b88cf1a24ecb085d9061a233caa8a114a4d9790c9534ad88f2b251ca7a8a1aea485dcaba5a5bcae92b12d2dc46c99a9a35cb394b165524ac99614f0952dc959452e2564338cf29226d3b34c4bca292d2ba24c6598e1760a51ac44981122584ae95929e254af25a524498d316e554bf15f13352432d5b2966d4c095728e25e9d98d2ea614419ad29e266be98912b5942155d1335ccb18a49a614a639592aa48d1712f2666682ed3b18515e48cba94553551)
(br 103
(k 8 32 0x8d82042947d07b26c9d13b20c276898ea5d42bd454bcaa88b09b45c46d511a61769184093e1365183a84ec91951274d29812ba49c6989707326d130b21ac4196e13a12e15e999130e249d3b2ae58c4189313e28c3d92332c35c2289999628c9388125a1542bca53240b75e4b19752b697889a8e574499812aa5849d9591135449192722422e4ec7714608d95b5cca995d1469787513649c919472a25545295e20c991ae514bb88d2ce25c978a34ccac8832be55c9395312658caa93b2a256c4f8991a613a1125344d93b594aa95725a604ae9270d6164a895e51cbaa9226651c65a4a22629a24ca88d315e28ca49454ecc70214324bb4cc3c843a3644ca52ae1a46589312e134bc9551165444c97e03d92f56c4f95e1d4a892511a2dc5f9a22922dccd)
(k 9 38 0x15e18e2dcd697708a5da76704ca9892d25d8a52762644a88d13658c698a32de21c32cb710623ca7835cbb16e28c438614ac2ed9b31227c63a8a176a595d24e55c12745c9d17658c6988718e23c4f95f032c755942a8a52fa5d4aa8a31a63344a89913e5dcb752453d59292234d78c925ab295f0e26544d94b12a5d4508d113e2945255b30a58c698cd18e2269d9592ba55c95a5e14f2ec978fe08f4ec6baa610a0fa46c5652f10649cb394529210a6b9792ec2dcac95e24c6985b93616e658998c21763f8c753411e4bca595d2b2534bb08f44cbc95712a26c514cb48c0a9a9e45c8f2ca27c9393311a4bc5297626c2948d8af146584aa8c70baa269d96712a514ad9272aea68cd0bb5254709d8b72fe6587f24654c4f94725e44c142a38d1296524a29764acc31650855142e65792b02ec2145c19d4d0d221c4089f2aab29ad276154b4959274ab82dd3352423cd30ea0aa498564bb2d25244d94a2924a8991a23348905249794a99883296574a795922614aa688b13327cbc84d10e23c29493246254aa8d116e264bf029e5da4657c6891b2b2594a68cb12ea288717e59cab9471ae2364ccba89544ca4aa20bf2bc4489312f4b4688cd2ae5246b8cb14f28a524b294227c5b95113626525)))))
(br 137
(k 9 38 0xb319216ea39692f658cb79571161929392f2829797351cc296125648c8b9532b223cb70ca234388611a23243a96f126484ad893a5a16e089504968ee1345988f0ad83ba9e56420d7b2c625e8daca25ac293a6544b55510e06527666cac8c9595470a3a764b43d8870ea4985bd4f28e918b78b712d4bcbc852a66234a3a2e0cca9ab293b23668896a4e14a9097533cbb11732c49c9105ba8209313e25ca525e1f4a188f156614ba87524e554bb14266808933d652ec2ec46d4f2b654d3b2aa5649197b28622cab927494033c892ec8515625c5094a1422dcae9731a248c458871368b92b2b657ca19571666985089b1322cc49985242494c309681ec4bc8924a4b44396122e428931922665988d09a23c329551a2b29232ecbf05a52f2ae4ac9d25a15725e634a98512d24843496e324618cb1265742665d8cb1224b85b93216e4f8b332aa087517e614ba92535c24e2ec478bf25aaa892926608a384999e4ec689592a632ca69431425d43a98524a2fc91aa21254ec14c30e9d91b51c2ba564a51594952f2ec4ed170d227645d8109d9434bd2d1ae12d2ed2719655cc712d27616e0a12f65d95b2b25bcb189f294a18154a131d2f0c755cae95f0b49b729491a2e0c7295471614cc32c59825d2f38a48c5989f2ba5d9332ae2dccd0c725a17699aaa282a885053335c3a88b9a625abaa022ae2dc669552465742752b10a6049d8cb2b254424c809ae49c95)
(br 74
(k 7 21 0x9d1966b8a518e574515491472e64eaba608a392e52c8d9230914bd950b7256245570c74ec4cd490a08734cd5510a0b327463a0214a4c82bacaa8203d296caa522146542ea8a234a10ab897853a821c42c95e52c508cb6549d9492aa66a2e202186304659aea68117405715246b94d5d41752aaa3a2e93951)
(br 139
(br 148
(k 8 24 0x61a6622c214a1166184399731362fc57a56699272fe126638cf12e0a129c9697f12b5043895908523c5a4a59412cc5f97612b0a12ec2848517eb2823cbb26657cb99572bc1a4cb50c19f2fca52ae5cc34c4acbb2dc5057f04997eb18cf0a531c891692b207558ca78a0aae25d6534a6146195d12f11ea586593a1763285b9a64cd01019a6620cb598716e564b183fa9622c938c735c504a18af191654c90a599504f31aa18538af16e2cc4b8515044cc978ea528c90215b450c5d8ca6685d9821424b547)
(br 150
(k 8 23 0x14225ca11ec6b8912d61742848f56c4397614e5b8cb17e28e14729c4d8732e62dc4baca688186ba97628e2699225e2cc594ba94e524ab8cb1362fc610a12645ac154a38c356c9d877132498b289194712ead8cb2e6528428554af16e30c9d1422940c327565157554ba99130215452b2a053ab64ac770a71846b9761ae2bc930bb0bb344bf0af1424c897b569985286494934a614ca92f28a5044782153309e6b8a513351c6396314720c9d0c214f23c6b8b715e25c999761921852317e678958bf0a12ec5998b29e20cd305d96651c5b8bf15e24cc1)
(br 160
(k 9 32 0x63a022665289112e52c57851ca52ec175c52b611a0293b19e2646084d13314a4e825c468cd17633c5f83894a0e4550c24ec658af1327141509599a1a85089d09409d2bc4d8611961343686919a30595114b682950106592310653cb188a564a58c4a7655c498a12743043515b29e2aa8a14508a808529812964e851d452ec2fc9314228a2a895ade5249da362ae2aea293b4bc2e62849daaa2fc234892d228a5285745504a309ad0555f4b68c48a535ac685286ada8808610b3264488a5112304c88ca0bb15e4688f2ae32c5b88905bb8a228bf1a611e26c4189127614a448679a630c6b8bf196a29ad0b393ab695d2fa1846690a29c6b89b16e9996329653c8d88f10617658c348b74bc2bcb318e55c6594512204ea665d9732c651c3f87113623c438c311625ca11a6176668578b314e334930851864c899a7609995e6b84cca393a4294f166514ab8c7276164418d333c166388610d42bc6686132a5fc5b8251ae33c638c31660d446a0219e58c08e4e89b11a1a48510621c6586118e34c5982244d8490c21a465959674cc8b351438859202228bf0b715e2966682fd774cc1fc9d276176679af2b619eae82758d25c4ec9595b29625c6989d5cc17e5dab212f4048d9061a617e5d9220bb28a26d33133335472941662bc65112608ad92b55565)
(k 8 25 0xa12aa5c4478d729e51c638b717e0993344e986754b1850a36304e294308a194d092f14a101234b189997d66c228d728e3046197569446c6695b0cd33c938a1852a36508978a124e4189dac65546b89394351c24c5d8adafa554678d74cc554a38214d72aa184938914cc224bb091294af94b2744ccb996318e50c478a39360ee598a10ca294418bf12240499133305650a485751b1265794b1a680955246624684b294b25e9d82eca599b14a35ca793a594af9012d25e44ba8e25e678538a515f14232c9d19e2ec234551bd5549d9234cc2dc0de30c99880a5eb297632c4589595e55c35c688a112220c4996309d30d5f13334c4cd551476246793b04e97633c998bf13234c488893429190aa28938a1927274286a28bf2fa53c5b88b1a6334c28cb28e5549da0224d59))))
(k 8 29 0x1422fcb1976634598d70a12752f32a26629e51c59d332de17eaf85daa697899ac2578c730a6045155702fc6b976a3aba0a52825d8404e29412de51d2f274b695d1730d74cc508b308f51429447ace266a9963594a597d2be55d490a7899ada524ca8998998ca0bb2fcb194ab2842a8e32a16ea2aae20250a5e20263a9a14f4ac80aa232ca18525334842029785d97e584599432a29184052f4ec51c688cd0bf2462ca4e8d12de5442944ca7648499a9e15e6480b7133515732ae9785516522cca93a5f4a892135c6599e1922644bca15d44bc50d4749c12f1ae40565142294cd9635cca597d2ce57c35d472ae49ca19211964ac750a3a76176638d7494504558bf2ae2bc3388718e4ac93)))))
(br 160
(k 9 35 0xad9472fe264668c92e64dc508cf2924ec5294312e55c9fa2e0bf96eab98113f28e1fc30897594a584eb2a234be82a99213e608235651c951caa9261825f824ca31526a88098634c51cbb1424ec16e1d252c3886115222446aca2445f8bb3662266a8d314730437a5baaa1aa2c654afa6b98f14232466a2e2ca2fd4502ed1351c44c8519629ca48af0b61144d9ae22c7486d16620c4b8550ea5b98f1375ac594c92ae5146699e1632ec9b9572953306a8a932c498bf19294815f2dc850d6a6656c94a2e1742ed4704fcb728e1a44b8af196b288a564a595332a0bb16e8b8a312e2fc5792935432c5d9822ce2a96b19222e5645d9471465ac6a8971122bc7516555ca78d335c9d8a108b2952d155126192ab93b14a1aaa394f4844cc16e2ad3327e56cb596309d1d44f84e92e226598c91825bd65136514a792b15e192a595712a34ca19490d54ec5082d94a978899450898898832965b97d27e10a5f89112e5ac1eca315609d44c991a630c5986795e304ab9ae405650679212ae404d732c668594cb2ae64889830d1351c2e88996e19eb59212ae254659aa4ec528a11268d867a460c89ae32d3312655c5992126e65c4d92327653c5f8a5142a882ed130ee5148d95f14a524578cb2864ec5392319e284c7)
(br 168
(k 8 31 0x2764ac594808bf2be5d54d05b9d228c11f2523c949266204d30772ec19e429462843086990e5282ec5088713659cab88d2ea27ca18c726ea6a2609328cc311325c1846797e52d0f05d94a44c518ab17e4882fc899671462dc9994b242534639a64dc5353b3442ea5150f0ac91343cba9552029d99312e52c9086aa664a891a7e1aa4c8619ae0999d244cbb30648c538794ecb19672be55ca793f1235bc438b2a52146c699e64cc08752962ce958952aa5249093a2a629a8994313b2265d492a364845f8d125264c5592b2962444a8a151c33ccd)
(br 163
(k 8 32 0x21e35ccf2f66ac3c8e912a0d733d1b0bb4bc4998f29e9997308552c2e267a5a19e638a2a462929382bcbb12a3a4b9a5655c2fc53ab20f29d82ed231ae8f91309b17e0a94ec9795b06526c529571168989115e254a58c108509da6661cbd9632ea53cb99452ce2bcac89f23e5a4bc88724e2fc44c57a5e679492965da9a02ed13214968c913224c8f99e2bcab89118222c618a72964ac8d93b49490830d0f24655ca589525694825e08c25e27a5a879291134ecc18af11e0c90ea4a4928cd56c978bf266594a493729ccf11b11a54c538c115e2fc619d252c4892b28c2e6a69572ac50943)
(br 135
(br 107
(k 9 43 0x978552ae21c498a70872920b2a8a1d4bb0d258c9b93f3125a4c795b32a6146086d18e979292ae2bc3c93a292518748a5a5255ccb0935d44bcd32ba13a2c299aaa252ac860861a5e63cba8bf10e112698c72b29684088d0112b2976a49812c263cbe9530f255ca78bf27e4dcc29272aa624ae92d23e25e9595f0d25648510e58c49899946654a90811492a4658c314933c3a91f2b29284ad6d045cc3514c6a6649c468892ba554ba90123e4a8a587723e2bc254cb2ae2444b5172fa1bca78812b2554d50c126407530c4daca154ae89130a2a430c6519e1dc5792d2b21e4ad95726e54ca79750af5145f92f3245cc698bb0204ada66b29532b2978c92ae27e4cccb23ea6859464a6613a4d87b0ba2444b88711e20cb198f146428550d2574ad92b0ca1d428caf0b7264638bf05ba926089532a614ba8d51929794f0b9854d7332e52cbb2d210a51aca0f628caf1323542bcc117e31c64a9a0a4a0297a6e0a3594c330216e325571a632c8f92546c176429332d64ac4a8d326e55d13)
(br 103
(k 9 30 0x2ed1309b2665a4418bf4b4ae99d05297ea48a4a8a13616e898c318e8d8898c734c44c46cbaa929b8ac8c955c26c9995e29c2264fc65d6f28a2bd4d04496e2668996f2be56ce92c62eeae85355b31c47d91097584698a72ae14d2ba55c3a8d56253716eb99453064bcc88d11162e64d9871a6226638af3165fcab85355d4dd1b1135d42ec65854cb1a8a604ba95d2aec296156447c5cd2f52418e26e97a2629ca32aa1d2524b99831464bd2702dce913e6583cab626ea989b94631c5396305794a6485ba662c209d2dc4faca2b66385b8c7554274d10c73249ba2614e4dcd32ea1464ca5a18e49c9798617646c1dd1f3353b0a517b11a54c8f92f2c632434cbb0d33353b0d355c9296714615356d3329a2669f85198621c24cbf4a4594102294ac98932a5749b82aaaa27ccb3a46a97511a2fc6392f0bf2765d86999a3244c89998655c0552fd3327e55c358c912656c6189951430d63054aca1a697957276274ad93746c0d79764d94556d530bb2ae94a2e2b611a16e29cd524e21d4d2ae59c4fd1f0939aa28c5389b1922ec9689d0d29484398654c9984e9d23343557525e0cb4cd250cb19a4b46997e1a62ea4692f18623e5f8cb51523)
(k 8 22 0x16528654c4ed4512a0c145c4aa9211229c6194917e4dd4d12528abc826c2ed6729d2f0950bb29a48c9b8772ee53c9d953304528c22922944a9532be4bcb094f2766686089305790e1a2979765dc4bd3719a55c63ab62ca53c2baa994f306176aca6e26ea696318e30c53445d372fc658295534b418e57ab626e5384b54f48c6ac508770c223412a294b709b56c958cb5746685088d2c25d8518cd0f255cac963594618669829da5212a4a44b4e9182344494cd13e5245942545954518e5284d12232c309551823546884999a2ca94a761a2618b28a544c30c5b87b14a524b289f2fd1f13b0a72aaa6842aca9d9692844d96710e256618a698e27655d2903792a5785091a252ac8bf09545c3549128a22e564d11655242ea47d4933501)))
(k 9 32 0xb2822447ca952c5d9370991966aa5a226648c12368b8950c1574518af2ae53411f27454937182a685babe1d46495912a156ab96b2ba226ad8a71362bc9494b4bca785489d1765f4ac9630d54dc2a89514e25e618c12aa24c9691f5242149b92d23ea29210a995b12d52c979bb27e7494b11a49d731124e8a497630c5f8c15942a89536a2ca11232e5b8cb2c2a595f26ea284a8a4912244468c317e27c4c971095304579aa13a58437aa4ad65155505d9aa3044e93f2aad985f9372c2604b996d0ea12aaab2a1524b43a9920bf13e2bc8087719e29c1a89b2e62cc499523057d0b29965cc5f95b2da3249b85fa7e9485cc6a895176a489fafa32c618c92a68da2e4842beb2a9a53d3313f49423e16e64cd9843b1e28a548bf182a58af23631c23e2bcbb4bc52cd51694dc5c4c097331a4a86aaba2d65848faaa0aa1d4c945c519272ae4fc909254ac25e6791718e284ab89283f88908126e2fc5997652a3e33413e449822542965d8a315631cab94d1845644dc979764945095d2c24885b8912e25ac4a9591aa5355511f484266a292d2fa55c9092529a6b829a8f97d2d6584ac98d26e35cb18c112a1dc6594b2aa485135e435c33cbb56ca985d8b748c15945c6ba2657c658a32962dc919572a650c6395505d94227c67933286554919530914ed1f0a123447d2115e3546689514e5247509524c2668991f4ac2ca35cb093744cad95f2ba54c9189319e5251b0ab93b13e5954d1ae50c8d8cf2a64ac6694928a8084a92d4a4d3)))))))),
(br 109
(br 131
(br 123
(br 145
(k 7 22 0x419552a4a10ca1d4c921e4bcba97d29a22c379250ee2829d83b853a721521cc2b8a32849595316a2ac58c7f13943c9789793950c4ed4d31c23cab93616a494d317b2baa289294517f5049394b2ce50ca992f1522d4c113918e4ec4ed732821846692710f304bf92f29a5b81a4a085493a2d4489854ec3b855929146649533364bccf)
(k 9 31 0x5240b62dd494bc28a9dac660c13a959452de56cb394f1ae52c679654e431ca4945304c193914e284548b519a184a58cf1732ac584690895153b49412259c678b54ecb785a94253c9c8ee4f44944955b12f58d5f0b725e5144e85b94635c851630c724a58caaa76ac820c4e4a34ecbc99913b62c508d72de939430c70c728a5650f34c494328a712e244d784195616a1d58b2a24f4495390b52744794324c2ac6b8cf504146b699519a34c5b8731d658cc595d256292a294f2860a518257427cb74ac335670ca514479434ec4eca4a821794bd5127aa984ec678d749c2725b90a23cb98d328a31ca18935342824ed2710224e5287518e24c479733240bea4ab18ab28a9d9533125cc69943192535570678b52ca6652509d906558a11ae34c9c92b286274b78c928254d4709b1060808752041d4592844589f2f214a25c3094113e22c8f1361f4b7146282678450da17b19eb293b12b29c4d89715333459c4509f5743690a142514890a50812d4ab12f19a4a89d051a7654854d7924c03ea5653d8b14543cb1a762a424cb516559cbc9821472f25a86694229cae88f1561733352528aab86985a98229c304b98a312f34d2b29a51454901272a185485b08a4bc348b535c50c6096516e2d4669810934ac2d4a912b6749289fa9e59c2d50f25e16e5bc8792f14154c9f9451612824bcb38b19534ad7316b674282a991e0ab4fd570a950c5e4b19462724e8ae9251c4a114f04789f4fd5307626c9299d2ce43d8f1671691262a4a114550c5154116757c674ab0bdb3a87850d6321e5aa7663821ca92da1ec3f94119e5945949d2ae0a1294cd0b09564b8548a524c32a5486a1523283b98230a2a8c70a529c29c7532529))
(br 128
(k 9 35 0x518879860c72dc4695b28630c9d8cb2962951728e654648bf10f0c331d450a9a9a0bca1e2354928e3ac67963514a58bf32a5441392843e88d0ca51c9fa5650c678cd12256c7594b17eb28b2a262929e82b95b14e9d8c94bc4ecab0638cb4ac2544995d44c9e897a922ca9c95329622c594eb14655c9da822ca1ec468cf28234c6b9430a3324152648d31ae1553d0b7514152a297e22e514c70a130c2921d4b718e2fc95145165196a0b2a8d87594b11715252ca1226ba9550ab2822ba0c75542489d4e4a593b2365f4a119e16e2944e95712233c554a710246c55053cc72ae21cce9932964bca15d4554c90771945048517e69446c284c72da274229a509d5543695d0aa4ac9d8811866582856f0b263cbf8cf17e2a44684512222c428a31a6ca8508ea9180665498531c5b84ba8a674678712b624c2a4bf2944e88713627c538529561342dc550fa65827ca91a428a504ab9ad32d3b2ba1022e629c31ccb1164e45535a574558a92842ac3d92f27615233c3d90f25e27cae8bf2dc5389728642849850b3229ca18ab06a6b4ae84d0fab280f6a295313e53c4d9521f4478a728655c9d96519410250c5298e3a80ea6392622c2a4a115617e1f4b387725e39854a1e46c4b8cf96e4ec4292a02290f29e1e43f87d0a623c4095227cc09a525e1ec3a98e5941d4b717e6b82e65498e27c3a8a72ca33c528850b394a659461264ac5b94f25e51ca18970a12a4428a3276758ad8950aa214369a60cb0b75949c94a4f4b695d33429a29a5292f2824f43e95214a6395d0ee10e27c4b942154194a73244ec0f2ae81e8792543685530a50865196324228bf30d29)
(br 103
(k 9 30 0xb50d32362a69390f24a3344f89286487d54ca396128a46d6513945c85126246554c19672b6494518b715227c879132ca45c9392f31c9e812f53d7933a4291b09b51c9e94511b24c8b856d5759c505230bf14146c8b869a8e2244f84998e4788d9ae9482a631cb71ae34c518a911e2444f8a7087aa65a95d27a56c5fa5e28293887a8e58c5951b1265548ba9208f3253d2525c4ac94d292504ce95b2a47496728a1d4aa93910626c5389f1252364e49496a4bc58c1f45b8e92ba3248323622491a4e1524bc919732aa244ad89f16a87823d1b25e8988788d9392262ac4196e504478a71223b84957d24e45c5294512323c9791b15b54c1ccab84314ec5839a7a11e948c5a260eeb384d9412dc1a4aa93d2a4594e931c24a649532921d423caa98b2365348b98e2aa4590f1d24985542aaa9a924e5652a248ca293d25228a31d410c746c554ab08532411c9317b1413248f11b2442dce928d3b11b0ab504b194513b4a43a89d93e26c5388b13b43c295252262fc9186bd532ee274c18912e253413a94a72654a48ada82236ba88991b4f448d7906b5146b892945554a911b45ccb)
(br 101
(k 9 31 0x1ac2fd6318654c3f8c5a26256498a09ae4e49281ccab0732dc458c729e18e4ac2ac5b945274b292509d29464aa627e6684311b18c5bc3191b054ade2746696eb18b197e13a2acc107316320d3b1411530b717e39a7e53c9d89718531c274a512514f4ed0f60c31c1f4ab1023242c8a528c4fc5194530c5d12a15ca793b2366743598b0ce1648789f0f6324b28558ca2146147d09f2946183e97e17e8b92609f94649c54c9510ad695d2ae4ece0939095294305251d42ac608bf0ea6949289ca8a62c648c348c27a4ac518c3284c594e9483f8a755429e54c1aea9852aca182618bf93e2beb1a7e1ae8b8afa722e6b581ad4548c28ca74a4aa9130da5c4a59495e41520c7504930f64e43a8a09925944386b83f8874acab0549265389f98b2fc1ec6488715654cd5a4628254c3f85728c27e518a730d291531852ca6b9231922449590f2ee5d49294949caa94b0c745d5b03aab692a948310da44c919252ba164538528fa5e4aa812930d3f29e1ec4f8a524c428511855bca59132466c43e9422444a4c901d44aa524e8c914e4e48989f8a74949194b2ea24452b5a0ab29ccd15d0da5d4b2955226a08bf2e252551)
(br 148
(k 9 30 0xb514612a5b84f8ee2ac23d5b4ecc11422949c8508a5050a564485088f20c20c7708f2f21f4929832de608c28812d414a5096d2ce1ec6089516a8798e11e15b204534950425098613a13a9d8a509d55d470b504a94d13d2049d0b22a4ae965284329250c21acd7013a4ad6524a51c4b94213a6096d2dcad8509861421f4b512a3a83a83aa1e50c2c86710626c4b8c134c2d42549289f11626c518a096a5945595719a1c4699423f84f53b3241562045099213649ca90621b42c95d12a5144584f90f0421b4ae87d1061644b8a51521fca30ea34c594b724a2d46690a15227cbf05a9650d21244e89f11e1d42a4812849d811e28d6305d4e44e8ab2844f8409921d61f4648ee1ec295790952a4c709514a5e43496506a1acc587d0a54ec558d357434c4a8a91562048515f08f58c9187b25e534318830fa2745489f14649c9f96e0b21a6528a92fc18513e4294213d2847524a324c329cad94f2364ec339430c14ac3a88328e4e5732de26cab84e95625c075304814942acd30771642724a94e0d70f250c9c94514e518ab0a7285650ca13e4285384a98531c31c810fe1464f869a1e0a121e26cc70a62153f0591f460429d735e4254c12d40ee5a8870fe23c2249f1462ac4190f28e52843cb50d3184558c11ae5f82ac4a9820790ee6185307e174b794f11e13c3f88307a5084093e12e698304c31d4328bf10a3682562844a95754c4d98e05954cb527a2f23d83dafa0b554d3b0a128623ca388b50415d30a4a93d2ae5f4c713615331c9e94313aa288b12e27cd713f0ce5586510a548428a518e1b49d9412ca1f46b8550ea2842945492510255828d5d30c5f8c132493)
(k 8 20 0x32e9d8d2284afa4e56c3f89322654cb788f27e51c8b94518f2ae57cb789304f0e68b94b15b28ca283fa3612627cc094b1521fc4a9a114aa49530b28fea393f4ac555390a7a460c923c618eb16a9d8a493a2924ec9298e246a28b512e3aca593f16e34c4794510aa0ade286bc8aa92528eb289d8cd12324e618c72dead84093d24c30c6389729e4ec9f88f292246a2a2e19248cbf29c18e24e4ad4927628c928d31565153d13b44c4292321e52ca99734bc28a959391264fc668bf24a5948794925e46d51))))))
(br 137
(br 103
(br 136
(k 7 32 0x554e093a45c9e8872ecb393f1ae27c4884524e16a1d4af95538249c9195127a4fc3296d5846589b00ee4e9025d96e2e24c8d315516a6384e92d2e235c9799d3225e48db322a26693905a9610b54f48161454413e4eaca5bc3591b1ae614ba8851b446c8f1922365f85a89d0ae20a3685ab0a5584091219a2c95d)
(br 150
(k 8 24 0x21e21e1ac92883202214b70b0a4e598a98ca0ca4784d8528b721e548911061dc9704ba4e15442ade0d21023a9530ba1063242f86b11e6d48090a1942ca2e5846b9392822cc9e85d32a5544e9732a423c4989f2e214ca08830ee25d75127494214b7042a5e2dc2d89327a14c2759d294bb03f897166549322164ec49d2f33a5044bd170b7ac20ca93897a1e5056727e0f6153135272cc204a92d422ec98a516e5f89392325e1dcce82ed651921545a9252aa6b95613f09d4ecaf89f13f42d6129a43c5b8b09ae2c2a78ab054a7e4f45d8b32eaa084d8b54bc5fa660812d4d304089916e478aa96a1649e99d1af4042644e89711e4185d99213e24c6487716e358329362aa558b38b722e4fc939391524f4d785b09d8b64794a31a2464e9172025045b8833a4c7)
(k 9 30 0x27a31253d1b2c231c9fa76166be95513f41449497aa225ea68af96920a5c4aa8ee21c4ed671ae27aae8c913e2d4b993f4ecbc89dab2664b396f13a58ca9849a0a5a44ed552a2535470b2a7e8780c9166b2ae28d95529a5ec495612de274b38d74cc28ea993f49c85814f46cbb13ab89332fa4fc5a826618846d2f2a43266b88f2a24ec748cd4fc6742ed613165a55f11b53d65097aca2ec829555ecbe90a14f29a8d98e25e2156713307712e214449512fa6b42a8b74ec6d042a5eae8bda7a2ba46d2705542a561594b68712ce26c8516a2cc5f90b0ee6348095b2e623c9e8c763c4ed812a603b8c71129d93d2a65751b24d4105d8c930a2cc9d20a5a4b18d3316574be8812aa2826392745c51ca093f48c43c156274ad8a95941dd0f1a6b99552fa6042ec299554eca09231662ca4ec928d716a9f8a092f16a14cc7125093415610549812aa5045a923214bf27a1a6554a0a9e2de51d170749362ac598b50b29984ea4e9c84e4a915654c9f91b0b39522f659d273061928594f2fa5749e9532a240449d3911ea089c93349413a999012de4f53b06748c0d72dd331661bcae8bf2462051704fc9daca554be9511274cd4129e45c9113943ccb)))
(br 128
(k 9 23 0x117594cc863aae2a4be9a530a18e4986399608b942614b0a7a694498d30b98453022349da56ae92a1965f4ac93b29a30c6504798e4bcb68bb48c2363356512a57485059a824ac4bc851265f855832aca6b90f55c508d3186254a7947166256574bf34a604614cb12614d43caea7614a8b852afa15631d410558ca2cc619a518e4f43b9ae9c85f42ac5092acaa6614a1664a9992e243c45d5d2a248cbe8ea16e0bdaae594a08bb4bc559512ba508b9a461944984997e0ea6b98119643d7505f85b93aa098127a30c5987509ea66b786595634c5d8cd14262cb293b21e2c2be95314f17651cc28812862a45598eaa84ecbb16e5a45349d26626463842aa653ca08612a45093d16e978ab0cb65443c5b8c91229f85d8aa5d41411dc1024b88718e879432ec478930a11269f89b0c711e4f44d8a1324316979561522765b996528918ea34c618b30b78c7294bf0548bf0f61dcb48c34bc598b732a324a085589726650cb090b2145085535c2fc6549d1a632c154c7122264618c92162cc558d75552d)
(br 156
(k 9 25 0x2d454854a0a25445ccb0aa95b5949f95654c2551127a4bca110a2d45284f52725e4ecb7aca32423c5f8672ce5bc214d716e5486393a27a4954f12d6b44451704d12d2744b93d20a14a8b93b0853a58504d1c1275712ec1245b8c72e654c324548a51662fc2685fa225d85d8c71fc3903f8bb45c45c952a62fca790f332494c295d2e225a9193b282b08d686688b8b9a5e5096735a614b89112ec4bd5719648d79053c9793a4b53d10a264b885917e49425a4953d2a4ae85b8bb29431c7f1841424bc9d8c727a5d8bf156504c0971196444a795727e255510828954f4a790f24c4f42ae8b9431364fca7a0a4bcb992d27648c9289321e11e31c4c89b27e1b44aab618e5a8ea5f42c293973336534bd95920a4ecc796f29e17b4ec9392b1ae2d50f07f45c9786b9761765fa661730a993b594a926649ce09612da2fc17e9795329e31cbe9235c4bb1712865044e9260772144d88a2668b86d27e4f44f49512514aae84f49d55d47)
(br 133
(k 8 20 0x93a82548b51662ec49d7f27413e25ca9ac2408afa2e6b85854d0ee29aa9ade23c274479532a2534b7a8e2668892329e14d4b52f09d032a5a478cd29e2d53f05aa82be89697e05da4e4cc598cb16124e26459a7a4b45f9ae544a194f25e928978d384bd2b62caa8d71115ec285272a69e97d28608a2a6664b50da5c4284a91822fd4109f96f2a2958bf32c2a42d4a11769184ac978d31552c254d272841dcd718227a49891a862fc65a4a25e2563f88f2de5645f89345c2ec4786b13f4ac2ecd712622c5082aaaa1d44f4c30a130a2e6b786711626c9596a054a7ecd9810652ec938472a61964b89b27c6089f92f12f494bf4b4c7)
(br 146
(k 6 20 0x35c56c639429e9672e2142a39552fa5848d9810a1414604d7063942a185089796e4f85497e43c41450a6621e49856cc74ecbb)
(k 9 35 0x8ba7a5043794d28e53d6123627c0a39529995733227e8d9ae23ca78a513314a604852b261cbd95b2ae20c488eb18eb2863ade1025a8b7b0a2564388f28653c4ba2e54c11b35d3d2e2504558a50a11854b4c70b29ae3989e96e694294a910a27aa3a5e0b4a5e55d3d236244a3a765f40d722e6393f2e25f4a78854ad05117096899ab25951716e23c54a7a2ac4f84fc4687735c8b93b2ca53cc095b316a095316f266a397d03f98e22c4b88f10a4fd055543245c46549e952204c29ae51ca99052cea684f86592a14a0fe8b8a11161ae56ca395628e4b85596e0951965b95b12e69cc288badeaf8b2a9e9e95308baca51d3f0b713d25a6b9172ce51ca98854bd272740eeb0a1e0c92824149da7a2143f97130251c6695d21ea8923045c9d91b26657c4794f2c627d3d13d4bcad8c93325c4a693a49c488d74441ae012ca935d4128e3042a9052dc9d0b22049d94f2a246c9796f05b8508ab1826b94f2de54c46cc72224ec9d11e18e9786594a1d4aea7a48c698cd21e4488d94d14149c4988f2de25e63825ca1ab62ce1dc93875266504299974bc958b74b431ca09672e654cbe91b2e2574aa91153c2d496831d7f13b24e4ad6f45c2dc93a9e46ca985b82dc812844b82856950c282388b757425c54af20671d48f18b49c3166388f282575174bc53c9307f2c25982048b9532ba1023a94223cc28c112622e4bd2d35d3d13d20a19b31ca08ab1a659c2f87d1661dc4295f4bc9f0b295f1715052f30a59cc0973126a882aab294270447895ae62be23cb38b513a142638b708518f10e23c919732dcb395213e49c6b88f54c11e1dc609aeb88a787f45d412765354703b8a54bc4392712f4ccb695524653c9585316e8797623625e2a443c99a5a122478294499271664f54146c45d11111304bb2ae32cbf))))))
(br 128
(br 139
(br 148
(k 9 31 0x454f5652860cb2242d0ae0d4478578da58c4e87d06f2c6678cd18e2cc2ca4293d21c32c8108f2dc0a733c6689706a20d6513a31c658b305a498a1b5a51c31c5d2a4714950418b2ac626c4794715e35c5984292610a9189d2a4999812b25a42bc4299a28aa18b0b1a2825753d1435b45145d2faca8a28aa13a3b84a88517658c9f94b14e2dc498812fa4bc369736140ee34c65aca2bc498d70da2749e8c70a21524a8c29451742eccd0952cc254c30216945057d05a5084fccf32a5e42a9450b38975f45f54f2e612b1cc498831665ec57aca51c9c85059550c655810b983c96667ca79435942e893584a92d215e3b819654aca196be8bb2040812a5652b24fca196936ac68335652f26042b97f2825a4a112f25652cb090b0aa2749c849a8ac283d8cb27248c4998331a4fcac895a16604a3973195505c1141254654409812c2564b4857b0a1dc2fc669262164a8225655042a52f1429e94a2b228a4aca18a0ada51cc69525849e9c105d1b44095d35a614504c2ae614ac08c332432a2bd3d2fa35c6596518112a1a48910a0aea7e4bca1aca1649c8d30348b75953d12a1544e94235ab68578da32475)
(br 145
(k 6 19 0xb79972762fd41504c49710ee2cc9d1865f4504cd5544c85f92a694ba8baa3619450c47877142254ac9a51412344e885276114c294a1431424ac528bb112ca86134a6146798e2ba3a881)
(br 141
(k 9 34 0x85196254e09611262bcb1aca224c0979306584be835ab1aca28a97ad66bc478d712a59c5c42fd7d2c6998beaea126a58cb5242d2b28b3a8a9d84ec4189718e59c8594a15e979632ea14a998d712a2757314935a4bcb98952e2644c097d2965dcd79792eaaf8c392f28a28a95aae2fa23c5856551c5a45159335e5ccba85c4834bd4f3122c24cc978959671a64ccaf88f1aeb897965451495a862e65e4b49b3306624a199517e4cd3f0979632762bca195727e42ca50a55d44e855266c682a42fcbb5fc598753225d42a499b56184679812d22864e854ac2624caada28a296548bba76324c497d0aa65435c7535e4fcbaaba05a55f4acb796129651c284d3186b29af12a5d4ab8528bf36a25cae96d19655cb31732fa524b196d4cc17e9594b12e57c6793315ea28a28cb53c478ca8b4aca6b82bd752caa1897a7e19a152284cb26658c698c32862745d89511253d3b5041660cd5945f8c34ac32a9259cbd9812ae23c65847a9617e9f8659614ecba85f92a2caae8a49aec282056914b2765a4bd95d27e51cab98329e1495cd2f18634c23ccd5946b94332a2ba50ca38a12765a4950c8aca575410c492a5045505cc95655331772ca524c496929e574a394b5d46845fd492ce35ca79432ea644ab8d312a4ccca9615153d)
(k 9 29 0x27e18e15eb48a4976a18bd98643c2fd5706bab6214b59455bc514b309d2aa32cc399b37625d4914e30c648b310f56caa8979362cec78d35142354316157c275a91555cc2aab9a7a28a55c9794332634c6693d1762946749794327a294af2ea13ab0a8213609732c7314967ca38b318635cbf08109b27a2e6b08bf1765485519a2843a85792a14aab865af206192a4eb1a5b41cd750956045157d6553304eaaa514c98d319a31cc294f11e28ab29572ba605630978b097d514ac852a825cd3318e6b4c495d29e614b288f4e4584b98a794313655cb995b4bc678478732fc698cd19228aa08cb0bf4f49f897966a5859cad961514d684eaaa634478ab9454f4c295d29e50cb2a760850a129661c878871262cab39764cc4d85d966a287512a55c6589918617e2ecc913b17e2644d8a116632c398c32444cc618c91962548793a13a1762fc5b8cb5142dc732ba28aa08755f413b2eca712f2dc284770fa5943f8b312a26cf718527a166266b38a1286a287512a0e6b295e1662dcd319a1022ca14e2e652a7a5089d16550c5959d0a515d654950a185d14acd9575140d6286b295eda81784eb365254109216e0e6529961612947d06113a4f4e931d2b))))
(br 135
(br 148
(k 9 28 0xaf2f208e5d8d58cb15e31cbd95d0c754cbf95218e3e821ca935c698548549572765948f0e213614ca50ee1765f8c71232bc54d7b35a28aae99234a6685290b2a62ca548cb10631c348d728417e5492332c5793359c12e5fb16126175791a60bf2a4bb05d35c1ac152b28ca0f23883b8ba2ecc90529523e81523295e368549460da28a5493a16728e55cd29852a459c7712e42812e54aca6686b86bb0a2ec31ca535228c810ab9525155d0bb15e15265942ad86b8aa1126bc4d8a994a1524e8d72dc27e48c5d98b614669472a628cae8d71362a629411e5f90a20c5e57316d1964cc5188113a24c6b86a548578bb2842ab2a1652dce08450da3341ecc913a3a8518a11532dc9d89b32a2bc951862d217328460ccb33a24ca595f29e4ed85312634c08ca85f8b715e674591a626c668ce9521b42dc8112630d6503695e2dc750638bf186c292a18e32c9d98116e2e815eb28bf59c4e8b2b16d682a64ed85284579571855a4c493931a604d68757040af59c6594a2742a875126be8508af19a3244d9a51522aeca8a5b3a62c498c30ea2744ab5e025284594ca8612a4665450da176218290a11dc449ad19d27252ccd0aa0b4be8755742ec594a92da2744a8c71f52b09d32a26c618a316e2fc2fc5798312632c9d95b2943683106a334bc87d0cf25655cb68a6b5e5e462c9d95729e4acc1aca19e1a88f1655fc2b69594606b136b295b54c5cc4195731e604b799d1964cd952a43a95d0caaba4a8648bb16e28cae9950ea2044e93335d61)
(k 9 31 0x5288b12e28c1cc9d0528e623c6695e15e26c65992254514b095b34c67857aaa25a0eea29512fa5c43e85b90628a2dc54d4f296544a4aca53414695ab65544b97612b12a5b89b1461944789730c2dc5cca78a916e65a361735bc54ca132a13a4286b95232a22a8a2d2a685191e5d8958ca5d43a8951322e62562a43aa926389593629a968224bb11a26c4c92b12aad831e1c4a8aca4e4bb2ce55c4b97529a4b44794a09f2845499a16e67813696952544c90b88950c6a286b8cf1763354925a54412accab62924795e0955bc3f96712e2564188f25a5d4a698602bd65057952a2a9256c639750e23242eea291b1dc35c7486318652ca2a9a4b5732fc28ab295129ab1a5e272145524d75642b214a5f95131a5d4ad93925a4ed2f2be534da96129e25a659552fa654959534cc5249695326618eb9967186584aa94551c1529789b2ba21c639532ae0bf1a64bd452ee2ce639510fa28a5085f98655c59d334acac88d813aa289919e26c63ae630d2f12a654ba8752ae6b8968548c313a97a9a292a38549452fa54cb09592ba544658d3050952958cd296ad8958bf0a15354f05f976aa82a4498a358c2a53319e554ac95129a52c5252f0a946ca98cd4fd0b14f09586495e564ae8830c923d851122444c8d319a2565d88d2142bc652fa46c6381fd4d1615c44d8bb2566d4ac895afa654a516f176ba8c30852725d4d0959192654668ea2564a8968772ea5744a96115e5646997d18e5f8508a554523))
(br 141
(k 9 29 0x57c918114a52f259c4e83b95e106a794d27655c4c8752ea254b72960fa15e598599066694707725c28ea786523c1930cca506a20c1b8770de264a789ea6625455c6959c248535cc4781765295e598abac62aca39231860d2294b72fc19455cbf2561f44ac832766485f8b714a6cc458eb08d4cc3a5411565f8950a6b987d0c623c5052329e11e49953021c3509e25caf2ee5b4c39532463aca58b7196598a114627425ccd2769f94314f25624c0a932c3d94a25cce95d12a604b9869aae32a3b88317e948918ca2ec4ac5147715e978ae850d29594be9512ea3a85052b29ea498e0b7214a493b3826bcb987514616323c518c72945585157935e658af33a2767485cd3f1ac32c77066aae21c659662ae0cb53c5795d25e5b459a829182dc4b91e28c3b8d318e2ac57a8e6789499513d1832bcaba8a29e9984aaea15eb699d302594266548ca15e194c90a0a52a18508772f25b4c394328e52cb897d2162444c93313a544ba8ea0a698530e5a4a58af2aea295d2864fd4f2145cc15e4aa8261ca990b10a5a4a59855842521a42b9a530a42c4e952654438c71862cc5b8ab850cb18830de53ca95945988718642c5b88a244518a10aa5d4429960855a40a111a5948516e18467a5e05b8a32a459a5e9f8990fa31d7308552c08aa293a4f429a9792a50ca39872fa12aba82dca128e574c39712fa25475524d7)
(br 107
(k 5 11 0x1450c325a229522fc284bb42c42d330654fca38638bf27e694c08b72545795d)
(br 103
(k 6 20 0xa7a161525f8b714e2eca79521d45b8ab2729188916629e2cc770bf2343dc910f726415742d2933448caf12629e9d891996246a3949)
(k 9 33 0x20d0b4bc9e95130627ca5961102334619472a634c518ab4ad6504fca912e5f8d31862644e8a12569689495e6042fd5705b8a72a652d2924659855ceb5544994919650c2ec14e1452a45d35a5f4b28498a7294284bb08a9588f12332c4bc6997e8589f9490ee20c6592d11e56cac95316e2bc978ea2862ae9782a44b92f29429cbb2ba14a3a8d31861864a85392627e5fa162869182dd9528a4bcbc94351d2912d0b39432a44b8bf12361461854a5e2ecbca163284b50b5d44fc75aaa24624ca49452ae51d3931c28631c479673029497325a155504a985fa8e142574518af2dc5da464f49c9491a633465a9e0b0a1653cad93d1264bc578a31425cc6692313a9f9492fa54c409751565553315f15e9d85f41424a9576545d96d020c51ace6bca159421457b1627e176528952dc1925796617355c9994727e32a4a8a5a820f6da84a8b208eb399a0852a4528fa9595f11e15b504294b32566944e4bb1554ec08a958b32f25644e8bb2fa4ecb6a520bb18e5788f2be4fc9db0a28264859aea918584a99296544f9811264fcb68a0a724ecb2859595102274a88a52ba958b2a7a5d54305287f28e4cd2b27e3344a8c72a650cbc94111ea784ac20cbb6649e9851854ecae8950af2cc4d88f514085085204b4855112194228215854ec2049d2ec594a915e254ab8124a12ae2a4cd98e10a3ea565e44782bca7a861929d9331562dcabaf61422bc9b0af075284b3033242942b28a912a29ed296d3349185a4a294b2a2958b2a86534b68854fcb897515356d2f09595e23c176205231924e84daaa286af891a7e1a46249c932256a3891a76514b289f175504a7814aa18771665d93f1360bb50cc72ea264b88ab17556d2f2660b2488215230c26d4ca9412b650c4d8af2662cc6396527a5d4aa9522dd2d29228612a948c72ca27ca294729e29e2fa4f94912626c518c730a5fc2286512a1bd2b0a12ac4889934cf7))))))
(br 116
(br 133
(k 9 44 0x4bc4d8928284bf8870e620cc796f2ecb988925e27487842a5649c4794d2044884948510e5481c4a129a504328a92cc4a85096a2344c89b13e6b93f0651332565bca09532cc1669393e23c4d88721e2849193f14a29c46ca332c698939250c15149193f30c4cc594a19690c24298b2fa56cb796127e48c9395529a5049593d14e5f85f8878b313a6599e21e0ce0bb5cca78cb2ea5750f2b650c9e8872963ac5189713222d450e634c618a516a0879826baae28a4794117e46ca68a724c19629495885584ae95b33262ca785844e996938bf11e4bcbea2e08794526622ca388335c09d4ac4f11625ca686310658ca59411ecd72843f88718219cbb12b2a4b397f12a264ab95b09d2cc528a313e2ea5385186b966659431274f40a12fe8794b2e61acad95711a50c518a51362cd5313232d250ca13a24e50c9e93324a6b96a4fc2664ad0f24e3044689912a2943587f13629d2f06909d32c4295514a4bd171a614510a4149d33c45cc294530c294bf0bf1662a24bd25196584a085da7a478938eb0de22c5485992e43c2ed4f11a1844087512a2745082741341d49d2044892714f4f4a08bf2ec4c8a90d6254469ae16a6086b89d32c4cc9314626617e979a625e34c5287322e18cab93f12628c598cb23c494598d721c5bc65c2996a1ae598d312628c658c130c2fc2a52712e264ab8d3077294518cb33c4fd4346d49)
(br 117
(k 6 20 0x4ad1b25a0f42795d0e6638b327234c2de59a6618e61863a5e544a1853a464944f863897a4629c599332ec29cbf)
(br 135
(k 8 30 0x35c958c12c245c52c9c9761022664e565274828a924a28c5a8c135c958d313317d26646cb092716a2a4d72ec4a86b92609d4acb198ea4821c4991b2b219e929764185d89999e5f85bc518832c649549182254328c73762ca5f95330a6d4b095b11217e4cc5b8c713e55d2b51456c999452ca9685243888d132254ab8d31821dd2b1362dc5791714933c9683997eaa8514bf51c09b4bc34d2b17e5f4ba8a32c62665aa925ccb08892b228a4ad2512a24ca39555441ae9785f936a689784192d12617c274774ad3b0d723c11b52428a5ba0a24cad8a324e5449694d2762fd3311249463882925304cd89f3126584ed1b24e4b48b899a56a785089da5655d23)
(k 9 31 0x13d1822b64ecc72822bc5a82aa1361ae3a8cf5cd6105351d6515565d3313358c5855b165414a18b0a7653c4198531631d49099a921b45a98512e20c9d8c714951c52a7a4e88f14731234c5f96112e30c9d875102704509ad31a154539491492d4154a4aaa9682a49385495e1cca581fc594d74cccc98b28e18c5296318e5b863afe21432caf89e4e85f18634ca78bf4ac33d7d04e85aa6662c6195d12a29ca59ae58ca792b28697831c5bd2f0cb49d3d1332bc4ac4294928aa19510af10e1bcb98970f623c598a52ea27a1523281c4bf2942bd470ea292409631862925a8448c12c652cae8d228a2d4529421422d4c7040aca4f4bb9952c651ca99792a257d334bc828578a39492be614a149c29ea08af14149d432ec1665da760cb12e5984b98e8b80c29997e5bcab97d10e2843a897296574a89452a623ca788ba764982e28b88724e59828a525734bcae987149504be94b14649cba90535c0ee4889310a2bc2987d11225ca088724e5289793351c6385284d2a214a9e8d32fc35c1f54132ccf46c27a5244595714e5644b94b27e4e825c4595e2444a8871061d49f8930de52ccb06596e2cc5488514a5fc418d733c16632c9d62c698c313358c0b0ae6414c292b594ae9555253b1331ae25cac9412c61fc9d94b1a630c6517e19ea7899a8e09d4f543057a924797d4e42ec35c638cf51d2529a2ce45d23))))
(br 149
(br 123
(br 99
(br 107
(k 7 23 0x2845cc4fc750954f4155454a4be86524a12a43c24a7213a5cd4913d6045a54716a554b7aca66cb389912a26c4396328e2ac3387f2ae27c9e93f14e305050bb2e617649a8621e1c4548c12525445a8b7a8629ca38a1a5e4f43fa1615e067286859455bcbb93f1562522994f1531ec5252f0a928d4117314943d2d)
(k 9 27 0x6716a48c2588d0ea27cbf92f28628c5282a4933042d4b71a625e5581bc9308611c2989d2fe70c978b98b9a82a192d15506f50d9b12d59c5584b53f48c1a55b06712627c3f96729427c5a87f14659c349a65381d4979463242485389e264bf87f0be15c8588721e10e5b8730b727c2ac712a6508aa88baca0b2a52a1a76272c58a7a4a1fcb98a789f4b49184ed3922e514cb9230b528ace9252526bca8a1e27a152a98a311a27cad8a3a4a4b4a0a920b488650c4f85d21e9da5e10f1a5671435fc5242044a5652e65a855096ad2aa93914349450d950812524955d0552ba1ccb392d0fe25e5b9532825553d0bb28c155451bb1b42dc9509f4145044e9050921748d0a3282264a705509d2545fd252ac0feb19052a4a120c11c275230f64f4378ab13e1642d8c92fe0b61ed4309b28ca98872bc4bc9192d0ab8de15620c494494bc21c5307d21e518448a72645bc5f1732465788789195e2ae298a3604a107d16a25e578931fc0b56bc97942a783e85cd2f4a43498111a1ec43d4925a28e2850b1295049c9456740bb43d3b2de5444a8b514e2243f88795e2a691851a165049eaaa0de0f65790f0fe15e324a98735ac3396307e42cbf9a759c7716316708316c20d2f2c6174a087f4f4048cd28414241b3a13a2687b0a615610caf2fa949492aa1631cd0502a5432850b0af1dc42d2d07b2ee1dc5790b13e51c9316f2921dcaa85f2ce4b49c83fafe2ce929a60fe27434c5245d0de5085f12f4ec498d795e4b51716f1064ec978471264b4a48d31565dcc595554c2dc17c16c7308a3243890b0834ed8b2b60e220d9d2aa0e69289da5a16e11c3b89f1369c84188616a6984e56b2c6d7850a7e27e2aab587d24c20d6743c6b))
(br 148
(k 9 27 0x1945947528a6084996a2ba529850b3254324a911228c4fca394150c3345916521413e599433122a4a38a359c3345595d0b22a4538891a43344289328e4bc449a606f24c878d627e166978c590a43c1fc6b0b234c2a5670de216a1ae618206d274409266442c9391122a4348a735c0de4bca398f2ce43c4f90a224598b29ae5d8a08ee106b29432e60f62e8a18832465383493a14e5497613e3982e92616a27cb310e1fcab89504f96a2543b8852e625e53cbb15d29c6499a26c4fc10ab1a5e51cab89d24a2544d8b32ac10213e5988309f1bc8794f1691acbb2ae1b44a89b10e388a78a70f217c17cb512f1cc368a90fe1731dcb327e21c4d89528c1662b92f07e24c2e8bb19a16a14c2ed0f0da254770bb29c2cc4f92f0fe0ba528a71241fd730b528c27cab34c16613d2a65d85d1ec519024fc4d95d11221c559450f21fcab8a913e1b44a9ae5082847109b2a4694c10b2176a18930c116c112a190e176334b30852742e65d8b329c2ecd71460770de428c28a628c6089d1521e42286514e2cc499920ba514950852d4af0a51120e61024181ad5d0a62ba419761022f86d09f2cc53d5706b0bb1d4eb0b1afe2c86987f63c1a49516f21c2eca3284594a90a11471ac9d09533457842936304b70a719a1631065d98f09f1c44989b24616e27c4986f1cc3c8b194613e28c5b85e14e4e9420de5cc9193f59c284178518a70812d45b03b9421bc528931c45589b34c27c4508114ea186d0a52542ac5085093e5483994124624c539572ca26c508a312a2d45b95e0c28712d4b394106a6744d95d156b285494a1142a86509d0e24292512a3e8214419472ae1e4668af0fa24c6149d2ce3b8a7324282359531461d420d651650ee3e8930712bc4a8b53053b)
(br 85
(k 7 18 0x1424f9732465d95e1fc9f8b514e0ee29cc912a07f5fc830448c5a4a50a5e0d65549b0668ee264b30c09125bc1a8aaa7a594bf8aa9362cc5bd491254bcc10c596516141444a4a276968c91f4152284af146176bf8bf8c127c9f89512729c4d8609660af49c9f89f2a266850a5ea089192f142246599a628267c5392d2de2ecd7)
(br 78
(k 8 27 0xa129251c24c2a42d637a924f4bb42c284b30491fcb9849aae2929c85da762769f83895e4bc0ee4cca18de55ca78a733652cb997f0fe0ee97a2e1522160eea98b50ca4bca78c12c64ec4a8851362c2548af266a491732a8789132a684cc94725e55cb28a72048b9710b78922de3185db4a1fc4f9c928635c99a9229443caf0a4a1e29cb8a7226c4bcb32821b4cd89511752d450bb09e9ae4bcb88a52aa114af102142a28c10bb45c5947d0a929cc90bb14e176548c12ae2544d87d16a2cd230a7840a1e1c433976332a285dae231e43c9f0a935c3f93f16626c29c508711462d4af04552436a5a2c649c999170da14e9189b12a2ccb7)
(br 43
(k 7 19 0x2dc28cc91ae0ee20a1924f4772044386716e16a9783b93e5d8214d70ba21c3b8b7514204950bb1944d84bc7707127c548a928c9285b2924b43e8911d63f8950712d4338b99ae2dcb311208d28a27c43925284448930892a44a8b733e26c488b52bc4bc508b50ce4ec4888513d1662844f97608a514af12f18454ca90871f454c950a131e254b70af2244d94a10f27c20cb71360968585190e1fc1c442c8128a45c339661bcd3)
(k 9 32 0x24654473296704a48890b482e8852ca4f48104a509b50b3024902148469060b2308a7294594b89a129222465061085224518d7292229762542dc6489f0f60e68597734e52c9797f2ce4e42383b8be2a45b85b92f20c3288743ca094318f49cbb09f1fc1428793924e66ca59052ae4bcd704c8c912666c528499ae514968951cc5b94330e2d4a39412bc2e63350b2cc30a509633424bca595728a5441cd2d1452046dc6696e2d52317f2e69eaa61662044e49e8a90b342c5b852a4a504cd28a21e6b8eb04086f1265443c93b0e227c3b8af3245294615e1025492216e494891232d4538ca896a9e27c938a7a4a35e27d3b09f52cb98af07b48c9c9410af296a9828a3b94220a6b97108345cce89daaa59c1cca98d628a9292308352c0ee398d74e50f09f14a142a2853875204648910ce2d449041a7631e859172829e976b082e8a503b8b3292224a12044a89914608a1a44f8b319a5b94308319a3285085296e27c284770b3264378a30b419a4f82850b2cc499431462a645c5198f28e5bb1616e254498a51461d85081dca125e1bcbb0a51125b85292228a4c89214254c54cb30c224ca186f5bc1025b8b319a54c378931ac4d827a8ba8a504a70598a32862dc2f86b0fea992f2d42dd2504496e2049d86f16a919a612621e1668592f1175bc4d8551175145b869152408548b31949181d4690ee16649aae13d1cd411710fa28c4a96a117514515232bc13e4089b1661f45a8a92162644692f10b296a48af494c10284ab8a72ceb782c902694a59992baa28408c20ca608a90a89429c89cb6a704d482854516e55c40905224668529656343a831e9c90f29ea989b0de29c608895845a85bd0b1462dc35cc116651c10aa28af16e634aa8cd45c54c991052a445cb5055553204429c911254581282a48c686d34222442c752462944c8b51a6234578614957d))))))
(br 133
(br 99
(k 9 31 0x4987b04f9263e8c586b4b41f45fa7e126888c58c34bc4bd5712f2925cc4fd2327a6041ad5f282292a385fa2e4b49295750c32627e669512ae4954332c5dc26d8b0bb4bc7712d01a58b14aa489520a6247d22254c9494543c0e64b47d2a69384fca19524443989b0ee54cb984459148c24c9197e34c29cc30a719630ca316f2ec29c29cc319654c5fa4e12d2a46689d60c29c5f9451a650c6685f45c13a5d815c9d5145243b92525a60cb519a87aaa14e274609812de2d4528ab952196348438fa392694c0a5a14e3b8ab94149c32c9390f2fc49cbb16f51c58c399731ac4b4d359c30c358a18a626c97861ade16a25e548e60c35245247343c2ec770a916c29ccb08782554967cc097d2ca57caa9bb2a4b48772224b4a98c327a29ca19510a955c3894128e1d43f9261265f9ae12f254a18570b651c2f88d03f4fc6988919a24ca728c388d72de13a17c9fa1e1b44bc730d71fc1dca50921462463f86d21e5bc399321ac4384fc4ca1e2ec21cd714e4bc4e96a18607e3993e26c0d64d89394e35c29cbb2ca2244e87f13e5488b8430e628c3a92313a49c27c5189b2045288732ca1)
(k 9 32 0xce55c978cb16710287887017e548caa29820b397e2cc2fd6f2a2554498a121ea29112ec186409a63345a8438772d22ce21e4cc9e93f0eeb28d32fc10634c851863244a95729c1f49307d0a759c2c8c94441a64286b08530c4993f1363246693d0bb1ec2e8cb28422e3f966186a1a5208359d5304dace514648e617621c33893196524a300a74ccb18ee409762cc9f829cbb2b64fc5994621c29ccb0a330c30d1719a304a08bf49c2ec2ec1874fd2d0675f4a70da2541d9a72d69386115212a5a94331654c59cc128a186b7861a8e061ac2539921860de5da2e1763984fa5e4e8998204499366095d0b649c1ec3e9431864cc0f62ca1d485204618675a743d492c64a4999bb27a5048b99307b326298e610a4e8938560bea19421942d48787f1c4214509522e63383e90e29e30ca70a71111cc928771525252f065304bb0509864f84f4a908e16c428750f621c5089f32c4cc274a784ea4e1945492d14e2444397624e39825a5d8935bc99a2e2e63399b06f24e4f4a292f55cb301428788511a574138a7086a293d28251c2393649c2d84d8470d629c9f0f64bca18c305147f304b3324304548b52fcd7))
(br 117
(k 9 29 0x1232fc4e97710e59c48ca72b6544ce95522e2845bc1ed5d2c61c4438bf16e30416c9e95254c1ec2a5231061d429850aba0ee308508fe94894a721ccc70af0c72c621c4094e13e60829d1708a15c3f89f2a21f4608bf25e5b8912aa264d312f12f4a4b305289d31c6988116e28c6087323654c9796a04a94e4bc948a145c638831321dc698b512228c4bcaf17e618579920530a52247f18e30c4689d1171ec48858c6f2469788d1921c4a106f274274af0af62c488ee13aaa97306f28ca586388e13a0714bca120c09e4186f50c08116cb717c50c5793e0a5a8e91ace22e2bc8701ed231868b85292329e21d7f09d1865b8530be27ca18a315e538609662fc29e638b713e2144392d27258ca58bf14629c59a4a5d829ca791731c3e8c90b51523244286715e948b315530429cd307b2ec1ec9f146498aa89d28659c5d87310207f06f1dc2fa2e2644a89b1021ec5999b09689b45c3d92516a264578953042b84e9865dcb729e27c4a40bc812a24f4a492d12944430c9d166554c99431172bc45d5709f494a794e54d33)
(br 135
(br 93
(k 9 27 0x29246c3051106ba923583e90e2941ad5524e59c444c70b49272ba304d74143287109d1421ae4141159d3161941f4c723620ab78ada5e18ec9a922a2698ee29231c5f0932729283ba4618e5f81155b17e21c6198b2aa2a2a989f12f0c6a48a98652bd450ada22a7888a5a20a5446485b1265dc389552ce21c4f9452464454b1050ce839a0a5b8ee2bc524a907759c514bf2a235d330af1712eea498f3225c56b16e6fc5954b16720aad95f1495553318e13ad685bade15e69981177296554d6a222929698924630c97a2e15e155544388650b78fa0948b9272724b44f93a3b85f4ec142388c112211a1ec9d0be30cb788724e45cb387f17e10a5490602d90a3e86b53b2ba67c3d99d1261c45943a98f332224a29852726b83882d9ae2c82d4d745c2dc3890605e35cc309d2a431c4187f1ac6494214513a2d4228c135c9c8a527616e4484490a45c41b1630a494274b71860e24295e0ee4f86b98b2fc35c870a988913e3b87d26628c4e8a910230c28ac79ae20c27cc711752c2bc8759d29)
(k 9 33 0x35caf16e27ca990517e1f4c888930213a3041dc578bf04389d1364e46495e358529020d56704510e20421c6535c13a294518af594750af077204b50ab87335cb394b14a13ab49812764a8304584a919ab286510a2fc188448da09e5a8951f454995254339c12fa1dc668c910e5948b88335e26c3595715e194428bf14a27c5a9262ce2ca548b39a6126b69ad1022545b9950ea3246b8cd1862d49c8b29482dcd714a4145f8af13e54d490548fa15eb38c596e6543a8d719230d5d0ae8ea15e1fca5122334889272963249c8c312a2a442830c8b8930ee53c9c8a915e215290856142a94511a444ad9270af3246393a0b707335c3f82b07a34c668850624e52912a4444d8af3022a44f96a16e2bd490d7967594b6a0a50831c5087f10a324698a28b298f59c6b95e30c24c359453045a8ce96e16a3a866b16949052e25252509f15329e204529492745fa5a23616f2dc698af18e574c29b514b494a2833a4494b272c28452ae1fca509d2546484a9261672ba5297e18624c52cd72d5295442741aeb2a92514af9532a22fd55))
(br 79
(k 0 0 0x0)
(br 139
(br 93
(k 9 28 0x428a4883112548a709224c6493b1871ae29c1ecbf28634caf29e2842ce549492bc198471ec1bc670fa2665386bac621c57d471825fc4192329e1c4a593a28e13a57d332dc1331665f8a15944f4b705297e4689d14157ca78a0899aca17e282d7a7a6141a699a8a578284b362449861d652961925fa2213d2bc198471261fcbf94f29657ca2aee8d829cc18f6304c98872c620c9194b0e20d70bf1cc918f64ec5bd6b09d2ca4ecaf51427439afead81fc3798728ac18d72c62945f8a728648cc713d0a48a4ab6444d7276bb89e90e2b6df91b17731c5dca7a5a0fc1fd470692dc5bc5bcc728e34c498938a74cc5982cc16d335bc3795f14f6bc50d0535c66aca40829caf30c5141ac598af1ae5044f4c70fa225692224e4a794310a52cb1a5e1812963058916706f15e3b88316329c5985290e29658c599432d25f85393a3046545095229e6381c48135d6503a9ae2fc93042a5e2bcc303348116a154a10a190ac28c14442bab289e95227433493165514b486150529)
(k 9 27 0xa916a0fe2bc2cc5387f18624e5b9454f49d0d72243249318227a5f8cd093a8615e57c9796f4f460d5b0fe30c61c61c7f6ac16b0f657d6f28a32c5fa7a499230e66389ea9658c2aa35c3587716a6189b09e5fc2d87314214e1ae30c598afafe2847f09e64cb707f3243048914a32c2f83f9260b335c1fcc91962d4a919a0992741224e99625466cb71662d4668c118624caf0a92fd330b725e2bc5f8cd0e62d46085a94731cd305ccb7524d714a214b38cb19224c9d09d50c4cd4518e11c618d329651c438832fe57c2bcbf29e5751b0a92220de498850a534ca59330a93042824bc3d8c70ca32c5486f0cb114608639ae21438912578c90832d419612a6b96e2722845286116e638c92740ea5b8a519a324698b52cc2bc2bc2bcb71424e97f0be1dc6b9860851ae578b709195e548b31863245a97e04908716a408570b52bcd308119c3e85b9661ec58cc714b35c166579961a66184a93a28230c2056534264d3314b3242542bcc7142214664b52964cc6499a1262ca21caf10a5fca929d29))
(k 9 32 0x2deab93f0b30a112a32a5149d0f64bc5a9ae12f274575451dd291415249284fcd741407755d2951c2741969485ba5e18c829ae51c698c3106348a08639423584e827aca30c3692f0e2d6865b2a2444c99916a51cb8949050a525195d35c698a519a494284c71d455ca08b52925fd271432fc2fc850559960cb20a3998116a57c4293a50c4bc5319a0a34fc97967302414a498e53c0d694a8e143584ab94949c32c6312f34c618b306994a5f9252bc6142ce31c50d4722430ca987b2821bc9787715e2ac228c917e31cda9850aa51ca29252ba2d4d74a4b894954427a4ea2212951c4295d29617cb798b0ee2525099d1664149309f8595411963049d1862d4a49af0de2fcd72ce58ca986baae494af94f27a444828cd4cc31e5244e8852dc59c572ee2cea383383b8e630caf06b49c23834d6524e604b99671f42854324a10a30a57a0a20a43851ca10a94bca29671635cc06eb9a5263852462cb54bc9e8bf1225dc439052868885f94910e58ca194b29e544b3052ca115228d650ca27a5a94317e29627a5aa9261c63d7d1492142d5470a58a88c3215652e6525411293044f461d4f4449284ea0a165414a5822a8e939ae17e498379654ccbb)))))))
(br 158
(br 123
(k 9 31 0x2869f95d15b15d50c1662be4bca716750c399763024f95b04caca5cca089535d0b0d7286a986ba7e2a65b80f4750da64905122508a58a92ec6696131626c638a32a65dd0b27e56caf9412de4144989163c57c12a94ae65785a5292ce414489411292bc49a8e0bb1a6a592f2de53c5945956d29659d5312f56c5a4b699535a5d4b28d728e5dcd795b2be5bca59812c259d4310b2a69f9414b464c52d732ce34cd1897ac6296af850a862bcb7864d2f54c5cd3f1655a418e8595b28a2dcb79531a69684a9b514a5fca3a8225e5fd8520aab89794720a4fc63a922b231a504c79892ca26c4b95d352948912b65253b14f0d35cd392aa0bb1ae318cd1822dc29c50d2f2be2868290614c398af29225e2acb094b2cc2de20c9d31e1dcda86d2ba2cd410cd1920ee96a1609f1422aca6947584a08af2864eca314353c42c52cb325a28c448b294719aa182a4b519a2dc691674eca084b54319414e5d8ee2546086b93b2f657a52938a48b390b1ae33ca197327e4b5612a699852c648bb25e51c9d8cda8a29c514d308f31d2d0eb5fc63452cb29732ccbf95712a26c52c5cc969669c8af28e948598b79761769797f27626ca294718ead8949472ea52c2a5392ba4fc4885794532469d3b2aaa189f9292ce53c3989699e5bc6094916e4ed2715b1524e4704c94cd17)
(br 133
(br 139
(k 7 19 0x5d966a194e325290a55fc398cf196192524c697f0da4e864aea19e324910c941432c5992f2ca2d4509432fe1dd1b1272664b49497e1924b4c712a2ce5fc639432be62c4c8cd1522d4ad8bf29e23d5515717e34ca59650c94b45d9491554cd450969521dc1d4bb0bb2842a905165126a28ba98517e53c9790552414293b1619e1cccb14b2d449cc714911e186978cb26611e6786b0692fd1b35c31c23dc124e2fd47)
(k 9 34 0x2ce0c925c57d672b627c549792ba5386b584cda4e34c30d730e623c4d89397e24c1025352752c2cebf8bf4cca184fa220bb19256cc71661424b4ab96b0e624c658b32969293369c2ecae8cb20ca7827cc316634c478971820a314a639922ca1525289335a574369112fc49c2fc4b52729653d672ec2225f853a4e5cc950a1495290b313f4b4ae90514250c910509921cc698508bf2ec499492b632c4193329e2cca589151429231e57c9797f0a498eb994e2cea195729649d250a74fc4e858d672b623c69893286b094f51c1761962d45d98f2e651d6318e34c9997e2cc5189d0ea4fc6489322255c50863a868d89292954c29c638b30a946c494bf12919231d2d09156ca58a49634fc1763493329e2cd2715f29e1ac5f99667828496a4e0c31669399656cb99431272ba6794726653ca99455544945155f12d2e625a6584babe24cb49852ba9488dac62fc192db9c535258cbf8a7166254ae8b398230c5fa96102624499762ae3b8b288daa6a48a69412a657d3314329e2b6a5aee2ae46c4a89131627463af615353ca495d2c231cafa22222564a48b99662b2619512b66dc14454aae2baa084e8a95ec18e94abe12925d2d0c32c692888a860ab8a91425ed7346d334bc2be498969862d42d49f10654ca797f1252fc46d4313a25446d2f2e6a395502d4af8c31a5490aface13cd39972f617ccd9852b662ca785999e6588db06236ae84bc22d4f46ca115716932caea520ea5852d03d96a29c548bb31660c6589f0a62fcc749cd7))
(br 146
(k 6 18 0xc58c933ca894920aa78a12ce1434152712935c9c89f0bb29e56c4994327626cb9a8e2369995925a57c5392f)
(br 139
(br 148
(k 8 22 0x29e0812a4aea9624cb983429c8812a54309ca865094a9c88f11232c4ea96272a28c16144e4304b33ac0e654b5a3122944992a10252c438a911e8d856d9b286978c092d272c68a19695fc5a43045d8a596a46d6514b70456c952ba08a595ad06509d114b315d2b69780dd6550c2545512d296a285994332a22c538c716e24c508556144093a304704b50a12547b35c296594d71a63aca189315d6342a8ae94a1b5410498548675045d8cf0aa1765292d0da16a40852845574ac979654d28a7a8a34d470d728e1dc5f88f0622bc9c830881114a286b8da16451c9c92629c6684a8b511e4e4a1055574169ad30c16f2ba2ba8daca5ac29d5b34a0c42285935c528ca8d7704c6836a7251c1ae618af106564a792f2fe2249c9912d257c951d40e25287530a2a4c9)
(k 9 37 0x57c5290512a5942922a4c2b1a55cbc8a12d616616699b365944a9732744d84799608f3254b04bc9d654524b519e2eca792d2ca5746249fa962b6ba90535c56c4cca4975504b296b29e095274ad8cb29e5cd3b5fc6985d88f3ac34252c64cb5b52a5a66644c0a92564c49b728610633ca92ae5a42e88d0a11b4a08358b54b40da6bb6a102165204d724e176bf84092232854b1a25460454819630cd72742a5652229984a9272b633c548da55d950b323cae86b852d272e64b4abaca634e08952ba5057509d4ec1fca50a51026482549d4156105ad5b11a564b294115e57cbf93a12a204618b0aca9989f97731e34cc096517657d43111754a7852d2762c758592ba15e9d98517e27647aaa1332ce6544d8cb27e2fc56cb388d20a654c19aecd9790bb5fcaa96912d56414e999d6316c4864aae1525954f0bb266978998932ae5a4aaa862aa9da8a1454b46b94f0c356ca195d1d634d470a48a515f5145a84e8cd952564e0a0a55424c468b52aa6d49505fa8a57cc325e998584bca8a36882a4e6b457d2d29e296c5835e64c9f927274bfaca5e4af94725e5dcb598b29eb798906d1612a48289528a47852c9d614ae8999d69c8274a29a35a44d8b48a78bb49c9f9612ae51d4313b61c28697abe4141ae4ea5a176b582b6418a516a254338bf29ca189b1272746b96f196c186492628632451c9d5cc142a186b95e2ae96973276575550e625a4ec9399e25a758d32726384cc4cc9d35c524a2922334ae865aae21c6389718653c6994310652c1661aea594914a4ea4e1ae4784ea7624e524a5839a6631c609833125dc49cc932a5d4528950c95749d8891d4504a78d328655cae8164af29441b1a2fc17f2cd69152324cd8831ae1a4c18c313b50c50c29259a76828b79494cc50d4b2225d8478d713b30d4715d352176a794724d1b))
(k 9 30 0x1dc4b95714721c998bf53c3585cd6d1a64cc6196559c4085f8b3574a985f94f644244448a94ec888a114961cbb09733c2fd410cf55c5dd6312a0d32fd474bc1765f97b33664cc196312a52cab93b146244a38cf13a9386796e0a51022a52f2ce2548294b2f654c9d8a10ea55c4e84991241853c2fcbb4bc508b512a08f53c699531022d44a86b0bf4a54720a49cc704e95e44499893a9e15e59a8612e19e19294a4e65811a49c97992196478bf33c5a89514231ca196714f2745b8894fc2521432eca10eab99272ae6d413a3a8da654a8894aba1542bc2d2979572d43f8892ba545850a90752857501129795209428654aca0d4b18a15cc2aa8a1731dc9501769786515655d7317e2643583b99e5a84e897254194a916549d4d1532ca55d87169604605470c31822d4b2a822a65749f8c9176a58a0895102604a79874cc694c393313a282a68c111a2a4e28a0aca54cc281422745b47531a9796714f2825d58b2ae4fcb50fe604b1ae6224614952965154903286916e28ca29610c292a58553186604b496324e504aea522449997b2922dab38a094530e5a4a698555cba97732c32c2842ccaf5942c93f13f254a39410a15745f86599e8282aca98a15cc9497b09755c3693f075224b38c90ca2551135d1b)))))
(br 123
(k 8 21 0x1425da8a27c3a8a2a7259450d471474cc2054927e2728290f0a2a166b8919561561566ba4e05d91255ca392d5143b853ab626c3a90f13e166514d74bc2e2a28cf4ec2eca28c116e2d45793f2760ee2044da460bb5149387321e4485ba8eb38a28cf19a4e4968af16e4fc9d92716a4bd4f1630a11652ba142a59762bcab98f4bcbe8a1a461364f8b3a660d599a5745d98529eb38cf3129c84fa8e28e878608a12166b89790f10f24c9da7e9489785d84694e27cc29422f2bf87b0ca0f6b383a92f2bc27c29caf2762d8b1b52176cb84785094e56d0b0a7106b089d896a5e23c9c8ee25e1dcd706b9474bccb9612aa59c9193920a57c9493f43c50c3b8a71762bcc493b2aa4e47590527ea7826d4324cc7)
(br 157
(k 5 16 0x2a632ca29493061ac59a3611e5d9272864cc53ca713e26cad92f)
(br 133
(k 9 27 0x51427d2f23625e9497e179214c913355433cb398b2465f4a994556c63863a5a04d2b60ca54a5a18ea29532fe4ccbe91b2c2214a7a8e0c315b4b4c726653cab8732a6938648a319a54c52d2d2cc5fc2a6a78bb1926792d28e1a66392716c51c978a4ae648cbe93329653ca89450e646c9495314726ca10bf24c05f91a564cf92f246a39672fe4b424ca30c2614c72521268d95329ea18aa8b311e544b18772ba224439491061025252732c53c0fe53ca1a662669394525e5d8a993e07b284b3126152968a7aae16154cc70c726431c9b04f2ae24c51c4d96a6185d8b52361dc618c713324c50c8d28a32849c4f88519e549960b0aae184949524b4a795111b11e31cbd8a72a24a4ae9850a950c06a5488d10a4b92f0eab28c312d18e4c87732427c9794707f26cbf94f2861c4a484d91a4a453c3e89f24c53c9914f13629e499660532ccbf95f28651c9788f32e3a84096a6088d83096313627d7d16331c69d2f16660ca29292fcd758c4d9772b2554a78a32be1cc50853cc119a554cb2fe21cad8ad98e62c53d232ba55c0652fd670ee30ca895518e28c5d8a128e62c59ca4ab62e2a7a8a0c116a4d8b39332fd4b14529e30c508bb28e3345a90629253c99aa632e1523044795329653c5095b0c155d6716761459d8709b21c48cc709f5ed2906399651ca7a4e0754b434832a8a25a429574bc09e25d3328a4bc5152d07555c2d4cf1321424b4c90c129e1dcae95b25a49c3a9552a2214cb0a116a618a492d2fc4bcc735d0f)
(k 9 26 0x9f854831c54a5e55c5aab651c8d0c21f45a88925e0e69994b2ca5d88112d53c8d8a143c498b2831d0f12f316a29235ccc08a98892461646196313eab8ae8bf13e53d4726608926c46d6538227cd78c303093631c618cf17e27cc592631691a7e0aea8e17eb28a7aa630d0f28a4cc55d2f13e1765b8a395b25e4fcc708948d7b0af05fa1ea793313e19eab93f1862b69789f8a3136284439bb27230c5b8c72a64bc2fd5b595674a415324d0f186302ad9232ca28a9685fa5e093176878772242fd4920c0b9a7e5143b97b43cb3846ccf62443d3309f8a143cb718e1674cc6395727c6195310f48d292aa658ce8a39512be574ac957296554a78a113654d0f31620c638b0ab61269c88f4144a54309f99e27e919660cf27e82a4e27e12615233c608c316e2fc5a87759455d2f3022525d84999619e8da1e2a6a495515b4b410254ca788514232d0f12657cc18ab2ae99861a8e50c8285d92f49cd714e057a525542c87510628523055c5f99508a2a42a4570c226d2325254d470f627c9798e524b28b32b624ceb))))))))))
(br 139
(br 117
(br 143
(br 148
(k 8 28 0xb495931229610b0a2a43b9072be1026157f514cc98d35267cd696b1871929f8a58a92fe6045a98d0ee664b497355c52c5d1592e66a52d0a5b0a4a96d1692b241d4716928a4fcc68972da2bc608bb1aa3254f1592be2bd3717930a4b4b296d4e4614ac94515228a5d83a8c112aa58958c15cc2566396a12ad682ccbb42c08a5ac858a1614c916929e42cb28af8b54e43d95935a698a394b27e11ab49652b242c649869e86483305d081294a110a13e4a8a916a32a284204b55b4514c112d354124528a11822a565064a9e52c325796a4324608be0bb53c6a8a7aae4e4a58c91d411a6493d30c2ecb1ab2256182a79572b2224d34bc4f458c9eaca6649695916f5145157f12b2142cd390529662d4590a29823689c95e25c5f4285452ec2d4a913928a6a8204a12d2564b689d0da55c2bd9911a6b4608a90ea648648c74fcf7)
(br 162
(k 9 23 0x27214aa482c88508712b4bc9f94f1ee2154915215246854b6ab282657f0c2b685a52b254aa8428bb312c285295a324388619420be17d17c468ca28eca859cc11cc2fa568a613e3048f18e0f259d0705f35408c3094a1922a4528c11aa184cb8c716714a5d863a0e0e8184c10730ca184468bb2b46a86628e4fd4f1391ee4582950729eb2841c6389a50af228e234e484b98e18e3084a8a90d6214458993922845297d12e258cd92b32c31c5d8c159434c770c72921524b9aa449951e4c35644988d0ad5f4b28acac666c2b4b30c351c528d518e2ce5d94f17d0ad6544ed6911a41ca7a9619515c3896511a354638bb09563c528790eeb88b497129241c3c8af18e95838856b1e4ac2eca54bc18431cbb14212a5385d9aa176a58af10a4cc4b9ee1861ac368a91426493a1262a4625552b2152bf8a4b361429c85494b2565b4b499b272754c28aca925686854912634c618a113ab289f97b18e4acb298351c1c4329922b24ec5990b1494aca38599391694acc713b216c28bfb2a1526494f2953d)
(k 9 26 0xaf8aaad623c9d9875bc5d85e49d52ca38c29022765dcb3955604254a916f222b283257368414aba9474dc31d590aaab22aa5d452af2594594a94cc30c57c6155931c569752aa16ae08aaa6e12aa38529920bb2b2e0b42b486192f2ae4acc30814bc5786d14a25e598a91ee3a424c950951964fd8b28e1dc9d08709d30c5494f28e4acbb0b48bb2aa445651694bc99895256608b585fc9d4453d0599964bca39334dc42cd31572c65a57517d09eaca664c789512625642cad96b2ae2185d2da12b5957d0bb25c4ec9794a25e4ed755a4a39632aa1769b84fa7e63830c59a9609d52d331ee2fad596328e2fa9d8be8ee2c69b93f355490a395f0a51592a57d29e2269e850ada25e9b9230a5254c717615414931ca1554428614a593f25653cc69572e223cda96f294c496d0a159424c5daaa658444c727a254d58772d414a9b88725e2644f8b511a5689e8638ea142b28610fe6185d93718e152aa992256554a78aaa96222b2853095aca9784a92f1dc51c5da2617625431ca73dcd54e42ca2cca494a51cb69892b20b34f4b296d31240831ca523cda8c31821375a4a59892b22444dcc12922b4b29855d4648c2aaa189554c69a12cacc89b9490a52049d06149712f2044f4bb31c699930c74e418e9ea9218e1a94b12b296608772d432c6490a15e2929b8da28eb88898c5a963dc9c88914a6b4c8844a924bc4e54f3552d)))
(br 131
(k 8 25 0x26e64cac9652f253c64d5b27627c419732c63549f8c311e09f1422a4ab8831ce16e568b50de23c4ad1b15531c538aa95e13e61897056ade978294a93253d2c64e85b85b94e31c8d93f1ce4bc9c8fe13d2fe59cc7a5628e9b97525e186699635145644dcaf186aaa7a5ccbe965155504ce97115527aa48aaaf216e30c790fa0fa11c4bace27e7485ba2652c978a494b25e152a084a8ea6a85789f12216e3b8539ce26c568a512e214508fe16a2953915510a204529922a6234aa94111630c5a98f15e3549791b34d3312f18612b294c797331a674bf9632b2638508452745482953d2b6658274a130a29cbe96d2d427a4dca11ce32cac89cae62b2ce8892546a8c113927a478529921f529)
(br 137
(k 8 28 0x99a6699a8264899a7e27a5988716a3042749f0fe13e16e648c14ac285471aa26e32cb597331c4cc5bcb993311e9b8d56ac1aa5f49b8770fe998a16744cc9fb1e17d4cc599530fe23c5a9471aab286a89b95254cbe86d2ba23c8508307f4cd390959412fa5546a8c7274ae94f11e4e5570bb56c2cc5d88112652c2dca7aae4cc4ccd531e13631d730ee12627cc111e7b8ab8a119b31cd31372e65bc9f9651aa8584f4c72ba4e45b95f266354609591a64dc3ba5e13332c2cc8f16a564aa97d04155d4f4c71aa34cada2210a2ec2ae9f98e354a59812564dc6994f2be32cb791148c4bcad88594f31c3246a8a10d52ec554ad16a2cab085ab0a2824e94b14b204f70c918e36885982272354d31960da4fc6984f9aa36a5d84f93f3dc56a660bb42d370594812d432c6995a324204a5045754595ad0da176509614f52d)
(br 149
(br 123
(k 8 21 0x3b25e48c5287315713a554968851264389514e608bb0762244a87b10a2a4378a727c4585993618213e48c50ade2ec24c9b14a2149796e2e624c10a3596e3f8568ae145324650b732614a9492f0ae1ec4d8e91665782796a1061644d95704f8f626cb50a619cd3826caf2dcbf8b1a9e29e23820c7d4bcd504f1261264f84fac62c6358a50fe0fc5b8ab95e1065385f0aa8f6192978e914a51c458b18d60fc3385f16e378978a60c920c7318754c21ccd850a5e598499af10667cd39930a71bcbfae60352bc9487d1d212c9695348cc70b70a125e4b4b30de15c4b4b518b077554cf96735428a97b1e0de2dd4f0b194e182b78979660de5b8b531c1d44a8a513224c2dcc110a3f85085096e2d46a9731821ad2912d27210227cb71572e64eca394b09f5bcaaa7a15c5a94f2b4d3)
(br 93
(k 8 18 0xc15249f0b730c284a729e1bc59d2312620c26e3b9232bc4bca91650d65984a54b15e59cd5059a5e59caa94b56c0de4f8d54cc1929e85b90e222948ba10615e27c50a7a65830c41a7a1bc27c9b08329c4996316627a4394f1961f44bc6a85356c9198e16e1865546493e0cb27d3d15521c4dc7f165276b392f0418ee1bc9195e19630ca10c115e3242987f25e598a592f16e54c1f42c88315a57c50a9251c4387f2044ec60d5f26e28ea99232c62ccc70870fe4bc5996756d05)
(k 9 41 0x29261865861444c29652825a49d9452925fc3b88b06a1cc9d0b2284548b52364dc528c913622427413a53986164528a994226c4489b8c646cb71d29e827cc33545249b84fa8a504b19a60e648c749631921f46f0c34bc3066589d8c30c232c2b88d2aa5045497326e16eb794e0c288860a5e324b313d56c34c29c2952f05293ab788d8fe3240feb7a229e98e0e657c1824f94514255457ca752c4dc850de28e7483fab631d2d15d292a780ac9f18e1dc5495f09f32c4386f06f184182a2827d3d31c3989babe5398f24c2be9b8b7a8a9c89e84e94755420c538d6674118539420cb4e4b30cb3a455cd510a4bcaf01849d30c3b83993e05b9529e99213e07b2bc2a49f0c21cc9d32c32c4f89e2925143096d25a584379aa15e0d64f9122aa6983f8c317413a4a9052fa164e0955102157274a92e24b4448f213d10506b1544a93a4f84f07b1fc3043a80e042b283b2e60d6448d331e4dd4b0c306196e21464a0a28a4a87925a1844dafe26e26e5141bd55414594af2c21e49e8a115f10220c3f86f0ee2d46093a2ce1f44a87327c0ee654a098b11a2d457ade4f44597f1422d96306089d30c6984f9aa28a57937282598444d52964f458cd31aca70af8af2dc13c579264e4698c33a5330a715729e4f4c69730ee324b331e12a214608d516a22c528b7b1e5b85d2fe2e6af84e89eabe67cae97f09e22c0e22cc9f34c2845d14a2a4514c929e35460b160fe14e4f97f21c2dc6f0932ba13c19cb32bc28414269a7a448ae9851f427a888b318232469a5e0a51265087f044a7a53caf14e32c3e99d31d29)))
(br 155
(k 9 33 0x13f54c54d551222b6a596f10a4e9390638ad51c3588f1121cccd8cb272324a9b2627a06f25a4e4c913a0871bca49a766caa837afe53c5ac7f2cc5bd4b05b5851969e88d182414bc941057a0a4bcbf9592722155d1a1524b494b54c54c2a54f15ea384787f29663cb7847abe11e3789c92629c732ec304638c910a574399395cc0c721c828ad9825d88f58c0d253a461452aa54cb192d27248cbb2926a89193b29653c504930af15cd30910bb32c1f9ce46cdf9ad2ee66c5288111a5cc5a837ac62726a97f13651c1bc5d96eb787495a19c24c5b9922aa4fc5f0d518239c5693f25a3255f1a6064a0a264499522d43a94911229c1b4c11d225469823495354af29604e9965785797615e5b8610be196448b51a64b85d860a0a2145284092613c648790b71ac2bc95141284304e70bb25c29cd31fd33029e5d94a9e97d2da27a9693f12d5fc99963296192428529a63044f4b505d94a29c3e8639422a431cb54e42ec294c94bc39c969aa9485d993063aaaa99b3266264b986389b08f2822829d8e7252598a7aa61052cd730b9a7a1dc4889925e4b494885266bf9922544cc31cb32d42ec499822fe554a712f2fe2ecad1552be4bc609a614e31c1fcd351d0b)
(k 9 26 0x9d2a6598cb09d29ca393929e18247865a5a1ee6397d13917625252c8595b0a11825d936252c993b03a5530a64d8b721664d2f0bb1ac26c770bb20a03aa52478ad2f25d54f15b4bc5b95532453c418a5976b3831cbb1cc998c30c109d29e5852d12a182948a517924cb981ce608bb2822d45799b4cc9f8e912623c5294729e5684aaaa4e4a7051d0b29c949a615e099ab65da5e2ca2d450a5a4a48894b14b53c53c930934e4504ab94a0ae3043789d102b982296e2b642c52c9d30c4cc9112f21621c55d2d0da204608b686512e304bb1222a4d68932662ba03a5286d1d427697a0a648418a0a662dcb5873a5a08d324970c952ca7899a724a49f0858a75fc9c95d2224ecb78af2e652c52d332526982ec7313a3245ccc318eaa96628a5fc608870ba1543245794a2845747512a16e19254a722722a4ad8c92cc4e4911674ec3252d12922420c504b3282284caa0a57c285ad0a94e439a6657494859a962ce4385d05d23c4a44e8c767c4a54f2ec13a9985d8872e6bf8998a910e24496a72538205330ea2663983585f28a1cca599b30a21c9d09d2ec9c94f2b47482b22bd052742e88f0951543a8490ae5849c8c729e5755532d3d0ad0a799634c2d24e865af257459861a1613aa28828ea504ba992142a3a7a0af18e9e94f22451d712c68d923))))))
(br 123
(br 105
(br 106
(k 8 29 0x891492ae979390b550cb98a2aaa2e2998a197e17691852a5a2760812d44c8aa9820965fa9216aab93918e10a5b85f4b51825543892347c5c44494a16a18e4c88112a2dc6905b887099214a71841062dc35ae20811a4a7122294308870b5674448534b4724264a710e2ca3584f8ae2445d8b2982555454ac16e4285b0992fcbc87509a2443487707d2d41dcc10b55544e49544c24612aa5a3e1b4b993313650cc09412d2584ae8428b512eb288f9824b4a3a524eca4873254ca8352d254c3c86d0fe5aca587b0ee10a2fc9f2ca25c4d88d1222768f8872861432d651cb487f524215332465a8cf09931c0f4bb15d4a501)
(br 99
(k 8 26 0x1d43989584a89c8b24c98b13e5d44e55f21e51ca50a16642dc1d53952415c4516f1b432647cb30ba1ec4c86912626c294b729e194810be8958ea62cbd9552464ec1ad0b1164f4b09292c644cb32464eca395f2941ad0f08750ca108327c15c9b1261390c650837926538898c2ae84ac5383e82f21e3985d284890a12340b6539792262cc2b14323e0ac2586b27a5fc299130979430a6538714ac4d87b13c24c8f97e27a05b27c5f9450b75042287110e9587b21626c43c29c9f4bc29d2311f4a4599821a725e2dd2b22642cb5)
(br 148
(k 8 25 0x29427cb5112404124b72ae256568cf0ad33427aab97d20227ab994f33227a1dca295f26658480aca4085d8a119a4d82842dcad4ac126b297657cbc85d8ae3055d0ab8470f2224c289b1269593d12b294a18c12fc1122fd2b0b52b4450850a1514808da2860bf50c5a8a555c358a10a72dc6092a4bcb75ccc29532f258c9996d31650c3b9612ce48ca79421844b8bb0a113d4bcce8973024ccb393e13e808bf13d33cb30ad1651b4609c116a29416aa984505da8a5685b8da166509390c216a3b8c1614294498c119a2dc5a92a28616562d4b2be07757cbb4f45f431ec2ad2624cc9812b26a430aa2a021452b4809b52e66045a90a1420caa5901594634bd92a296919028f86cd53216604a096d2d6112c69592ca26c5f8a5a722da9196135a1b49990f28e6652d)
(k 9 29 0x10b13e614be90510a166998770d233c2fe5752b304266a596a28e42cb2aaa1ecac8a58a591f4cc438284524c12041ccad14a2d45f4b711f102a58bf95727a52d334ac29240a5e2fea38409692fa624959574ec2668fab21a1204a388fab2a18cf8772de564bc8cf2beae88796f2be15c4ad7d2765642929da3eaa89e8b4a3ea7aa623e2942ed3b08750c9994b20233c5f88f926166ab850d3b4bc5e48513e2dd2b1221bc348871821dc8087f2be5fca78808b795a554b3a920c649880aae0bb4f43b85d89e29c599652e217680a3e2925948088f9424b85b90a33c404524609669990214253cb29af32e62c4d8ad18250cda99b2ce14f4acb319eae82cab093b0a15a4c494913d1665685b8da2544c84987125e6082dd3b2ca80a5657c27c17cb70811825253d0da1ac2dc8b1672544ec7702aa565989585995a2544ba028f8cf056a3e21ea194912e5f8e6a285986152b176529432be23e2964ac5d89331215c9d95316e568630ee0b74aca10bb4bc5f45b8be94259a8a1615253319e16e2cccd4e455c4cc9c8bb0724ec958812c2625452269185b92f1455fc8994317e48d410b70b725e0f68f8a512226c8129244c2dc3496a0bb0692dc810811244b84191612f2dc7331e176858a722656854c979761fc8f8ae1b414e55c418991129585096e16a568e917f44c4393e13667813668475204cc9850ca5c4d687d31a244b28164b0a7a528528b70942b4514a526447cb50752924e4a087d0ca2645a9651342b4a4881184b30a52fd2d))))
(br 133
(k 9 34 0x29e17e5999311e15528ab588f24c64d632b257c4acb9a8e0b3a1e958b354c4a4a9a9618e1764a4b98b98a12aa514c709343d2b09497e59975296a185fca12aa1bcb798f12657d571434fc13e5952912924ca996b14a2fe6395b28a28a29432992554e70c70bb43c58c7729620caa98f2e659cad89711e4fca78e74ec143304a984194325a5f4a987312a2a4d52aa2cc5084d89313e3045d843d7329c2a4bf2a62ccc74acb389711e4fc73a9230229c10a9497e334a9a662c643c0b58a54ad69187574af9752c6a194b2ecc78a59662c6ab89d90635e4289da9e18e649590ee4b4ad9334bc2e63241ce59ac229cb28a12562753d2fa2149d9493265bcc18d52c63349995349c24e22c4d955276334e73a449c548a985483995a25aaa92f326334b317717e514b9a6629653cbb4f44296333c54c3249d15a2a4c98b5342294bb2d656cae96333cc585dade29645848a7e5f4a78aa94226ca38cd25625661cc714b27e49895ae630431c2b4248c725657cb5a5a5f8204bb35432659cd39412ba53c4f97622cdda761669994313d55d13)
(br 137
(k 9 24 0xa9976504554b09414ecb2a564ecb788f2ea27aaa9572e658cc710a27a2565d9921766a854ab218e2ed230932966789ea861264ecaaa7e19e334204c11929984f4c71aa5f8a9854cb74f452d6f08b2825f8cf17f17e564b794f19eb094327e23c9196611e0a94ac5d94130a256919470b75ccc71222b414a2a4c72fc20cd503093d2fe48cc71422dc5693625c2cc4a8a08ca16e6a8a528e1544b8ad2745545558532431c6755533c2cd334e42ca2fc6a8b31025da4e0aa9025982a4cf2d4c584797e2840ea9c8a517e20c3494131256c554d516a2fe53d2b03f27c2a8528a92042fc4d86b13cc705a99e1d4428933823a433d910ba1cc47ca511262c6a87110e2844592207514a678b79532d4ad0bf25c2d29e8638a516e244228ea274429921024ec5b97f2be47c2a48f2720b754c478971ac274a7b6a09ac486a9852d45084e475152684ca8a53241d49d9c532a568bf13b14f2dcc706796a47c4f97729e6b432863aca0f652845b0a2fcaf8c94f40b233c9e8d65944b8551655c5412ed2d)
(br 93
(br 149
(k 9 23 0x16513928ab197e49c9683327654c9788f87714c27d0f16e59c3422b5451361d44b4d509d4145a8a78bf21e1bd6506f192508a79455744b5550c73162d4ad9472aa584a9a7a13618724c7714e6bc91a762094107d07331c3247729e26cc1863a4624c5684997e13e2fcb315c31c20453d3b13649c6f2a618c4586a88516e16e2d82e9421bc3896743c53d7f063a5a4388787e2766081ed4f12619cbf8a11dc13ca19924f4594938731925fc4583f2fc5986a8a90a111a6392914a21c598774bc145614c914a2a46a863aca2b4205051a755460894843aa69e8aa9c13522b4549015c4354a7a5a246294638e634e5fa3e4185ad5d21e614505430cd0d554d391391aa82835539554938134d54b430a948bf4f421447cd524e5a41d9ad1124f4c293a17e12f1dcc11162844e8c9166a295e1c320c21d0f684a39410c7414e186710a1147d0836bc20d830931bc21c669551cca582791f0ee27c469aa0fa354c11851051f44f89d1aa51c578a750c24cbf28a1451aa31c57b42554a08a7a8e2c6b58aaafa12216e41aa61828788791f0a123e418af2d64e8b197e1064588f8b514221e6694135e2fca38ee63c491450813341ecc72cc5f4b094518e1026a840a1e2fc2041ac5093d1bc3b8b35ac2cd8f16e29e4bc8f94321e2bc2e8a19822cc5f90617847c47c830e64bc578d0aa66a89328616a29c9f07d43c4584d97e284668b318d49)
(k 8 26 0x52c31c27a6844eb0a59c50a762fc4d96529ea28a92c228a2b49ea5a15e5994723e418532862b44d8cf17e246638572be2466a98b28e53cb092f2a69c831d1f286514978bf16656c9ea0214547c458a185fa8a358cf98e0d547ca920a6a44d96128ecc82c6aa96527a8096128651ca59692a653c969452bea08272a292d145142bf967614188a91826a44d9472825852908f864a865553b33a5f46a9992e258c22c159614b8a86284be96b4ec96989123163564be92d21e33ccb96b56cbf9992ca53d452c212f5150105a51f4ec47d3d0ae57cc998328e50d6713d26c598615454a4810aaa0256ca197520a1d4528a2a5e354b294f5740d60f6a9a3e284e095527262c4f49d2b66bc13ac2a863524bd0128e2c6c79672c25044d9835242bc4f53b2ca56ccf95319e69cb595f13e4bcc58808d550cbf8bf25a53d27))
(k 9 31 0x3253904689b5cd3d177524ad8b9aca2842957f2c6514438b716316ea098e63d2b0b754c15e3989314a2d46693e28a6783d89332e26c4389f5bc2dc678a28ee19e7381365499e31c4b9454b4b79021454f4a9a7e0cf0cf5245489b0c25144b8b72fa2d48092b4cc22cc7274149312c698e2caa088128aa78324ac8732fc11a5944c88729e27c3d849ad60e4a984b15d2943993328a9595e5fc9fa8602857330e58c3189f16c608431229587719e25c73a5e27a19e738b725a50c5fa4e15313d2a625e594a9a92149594978a54e44b59534e63a561024bd5b0b705531d4512e39d1f16725a1ce4f8a10b73345f93f29e36654c7396f29e8f873a860bf4cd0152c0f60af0f6514bf10222c7110e26c11ca10612745494b15a0f62fca585692610c4399a27c254528a11925ba5617e2bcb512b0f63b84a8b528a2b4649793047392d19e9488f0aa85b0abb5e654a18992bcc71392de47c931221dc73831d1f17e9688116105797e958530ee3247391f25a94895982252678555012ba54ca588126649c95ab611f1531543f9610ee4b4c79411222bd2b51523)))))
(br 115
(br 133
(br 128
(k 8 22 0x5485999658c7488712a53c22cbf19e10e2964ccbf2de58cbb11e12663825d3d17e22d3f0549964fca788f17633c4aa7629218e6588f2662b4b188329e16a35c8b1921ae5d85f4c72fc4ecd549c2ec5f89328653c658a29554fcb988347c1fcb789e98e4d82ed591021eca59572869e97d26624c4d9412d431c3322293a33c5fa8a0d6648a2aba13a368438ae97e624c693d3025844995236e63c5d88d2fa2fc508930bb195650ea17e5745492a35529)
(k 9 29 0x5a93a13aaa9852f22247317e2b421ca19051930ee504ae8875bc1cc6ba66334bb0aa98e9f8a18b7976bf81dd6b2be5fcb797314e4fc6388f0f63f83d8d71268d8cb8aa8cb2be1aebb86bb5e2d42ec7331e2becba660f235c8288712a5995b1451450e699a7e31ab986b97e17e47835cbf46c22d7f0c11662fcc709f1ae60c31ccf1923345a8999762665f86ba36938d98a9a3635d431530bf4cc13ccf27e28a63859afe23c2ec678bf18e3f864ae62668da6e9e82542d46395712a5753d2cc4b4ad8a0aaa5c4a28d72de525530b525ca18a489346c27a24d1b08f50c4b9552aeb988321e58c9b02cd3d28a4ecaf97629cab89711620ca1859926a78205450bb2d4d688d13e2e62fe59d851aeac82a5433245148d906176504b495d1925fc9f8c74dc2d4750419b756435c9f59432c6b8c924c27eca95d29631c999433362ec6488130ab0846ca59ae324a18c712ead84195328666cd4893192a797d143266428d521e58d2909d52c8297f06735ccc8b52525543c86b2fa59825c64905304a70b30972d44e90515a678608d758c305870479522d4b98932fc524c599617e29ccd16314e23cb9af61666a8b58cb5bc18c498fe20c5bc54d4b33e61cc597b29e2ca4a44b88114254c33a8a2a69e83a8a150c9d8a493d4144a4cd2ec29621cb309e16c9e95336619cc19732869b827ea98b34f4c984397e28a4a5632de17e5bc9ea9213b2ec35912176554a48ea5ccc747c20a49c7330a2945696324e27c2a4d714259ca995f5853d10e29c1cd3f21e13c2d95b0999962946792e1fc1054ccb328258cad97f27e2844f89e95a5f4529162fc2664eca946c4fc9ea9e1ae5a85fa860cb19e3987f4dc49ccd065a1e1fc598cd17e46c4789f29e49865a3e26ce9))
(br 101
(br 128
(k 7 18 0x2ec528791522762eca5145704d6a665953d14b0852da548892ca9484e86797623d3905d93a2a51f186195122194428a5276a29752b42ec2454b2aa174b28a521c24e529d21922665486313621cad89318623cbf064aaa2b4948a548c30c748ea14b2665d92727e48c3785d0ee26cae9552522fcd509ea863a4c7)
(br 143
(k 9 30 0x7494527a5aca99162523243590507e1d48b11e68c1adb302b29e17ca70f621cb306089524cba8a52764dc549052b45149ca461268381ae49982182274b354c2745b0a910e244478c616627a4b8e60c92cc2e8e933c304bf0d702795a57c478910ad2845393a1cc178918c91d4298cf17e61830494aa644a961664ec49b0e073634e49993025d4c39930a94e49da862721169f99a0c152c27467aa633424d2911e1cc5faf609d2a45384b966294514c908393acb9a90c6a0a254274652ea29c9c89114a33c24c6796f1224b49c9ad2a4ad0b31ae29ccb88514a244328533325c44e4a91cc116568a908b4157d155102448598a114a2453717e272668d54cc12d276a294313a444af98b52c26ea592635435243a5213b52c96897332a98cd13b61c4b54f0508cd50c3d9a333e5ac52d5326e9e89d89e9669c84153b2a65ecad92d14b3541599305d20c9489331657c9bade08121c4ea4615248cbf1452aa27c4f50519213ac69ad332149415710a53549c83997e26e66a665d84f89d9765c42ec6517b4e421d3f2b64b42eca7a4627a254750a6094ad25d91212a21cc106b2fcc7)
(k 9 32 0x2de19e54cc127e13c6498b17e1ae1b8ad33e2922ed770f60ee33c5fa729b833c7319c4189f0c10cf2ec4b14917c61a662924b88f0cf22c2250f18e26e30cab94b2a62248894146c2cc9ba762aa93893a9e102324418951122663242547530450854ca90d7204498e6065515390cf23c585270d746c2a433c6489f91657c1ac9f4cc4fd430705572045288295293852b5a192515850d746c2b4409392fe25ac291b1922949709708149c4148b2363246d11b09f4cc4591115223c9527420453879152284a795f2fe23c4d8a51922b44995b2a64ec4fa6e26646ccd0678c5a8a9996913b3044ccd70cf6cc33da30d76144cd5b1552826349c88754c19e40867b0a5252d13763c1cca29392d226696839b1e6b4c28de25a60d7f2be0baa795d13349c24c41a362665f89991b50cbb06b2de0de5d8bf23663a7a09513765431c9311b1bc9c959075081194a989f59435d1104532a64a7a354429334a42824a53713346c4592d48c304af94f292244aa89f2ea5645393917e52c3045f89f09f254508538972b44e86b09514261a662aa1d49d89b14227c5697f4dc2fd2312933507)))
(br 97
(k 9 32 0x4584e9530a72b69e86721e2bcbb19e55c47cb32824e4b08409394f54527a9788b16a8f8399665042729eb5213d515971ad5cc12e97b260bb4bd991455f42056111f11f1dd530b312aab8879ae1052cc674cc4d8bf15327e334ab93929618552c3a8cd2c62d456a3e2fc5790f50c54ce913d1d224c3f95715e4789e95514513223c609712ca254c990f50cab9630fe24c3293f16a23ea491128223e9c8af2c26384bc7495935a5942e8791ae998a491f2ae4bc479ad1ae1b4bf93930a9e91117e31c5546399928a5c4c28853252d0aa8cf15935c3f8bb4f42e9992a63248897d0ee2fd270b28b52661dcae90510a254bb97135ca1847a8a504be93b15e4445f89e9268d8a296513d2c229c4696550c27ac2ab23423a8c933228aae88512a5f499a52077296284aa93f35211e2547493f2b499a3e272b985317e5744d96128291822d33236214488971d24bcac8c90952fc2b4c113b12e5384099a1262664e97d2ca23c6493925e4a46795e8384a82cc3909d27a4084091e1028f9071365a840a8a13a508a284b2c2c785999211f204c708129c5f8228878af514d68b7b2a4e4ae9851335d4ad13329626c508a72762e85a84e94314e3596514263c1c4c90a117426d5512f31c26c9e91f21c20c538ad1ae2a9762660f226635a962fc638875f44a4538ad17e2bcae8a5a722ec4d9262ea5c45f8451921b4ae8ad14e18e5789d13b2aac284aa522ec2d48148d01)
(br 93
(k 9 34 0x9b815f58d37414b1a6e284b386b0fe57c8789f1923544dcb197d2fd6b13d29c2a457c8135c35c2fd9b64cb8a6619b4dc2995d2b25c44f4d728256d4b02a4d74ccb18cf19c0de9987712e18c5094b2a65bc26e9e9ae20c458c71364ed1b15b27626e9999a16626c6b95d5941612fca9a6627a5485f99e19c1acd731a27a4e854aca1452fc4e9532c2564b6b32354b89852ba31c96a72266266b5a4e24e19c2990f23658d7f0538b487b35c1ae548774cc54c275052cc9ba7a2365f859b2615b6856313d31ca5a5e1bb2a4b59610ba5bc4d9690d64449c8cd10527219d992a64b4c28305331023242997b2be3344cca713631ca98998ce2fd3d24e2d66b8c795b0a649c9c90f17e5d54b2ba5c4414bca925fd551450b49794bc5f9534f4a0949137334a592713d46c87a8610650d4f0a4b2e0ee9e93928a3524189e966137174d71491ae35860b5a112cc81ed492b257ca59552220e69e8b1b0e4b49c8bbb9667c6b97e17e1662a4a9a926a85dcc98498e650cbf5c45148296306b19e1829790226e669552221ae969390d72fcad02795a2844488331627a3994314e354444c116365c5aca59ae4e8b2813a359532c6c28a115228a56a5e30abe83b8ba2864cc892aa182354508a5112828a999a53c564c496b31653c62c9d29618eb79372a69ea768f828a4194b1269e89ea8627c538b32b22146a94f0b54dd2902668faf26344494115e2ea4b4a5ab626e94863b2626c5151b24e5fca197e33441896a9e91815e58c6d47324e2a4bf12e999531534f44cc810ac94b5153b1232c624c4ec4686f13e22c9391f0a619cb329e2fccf0228d64e82053d152a1835849a7a2fcd70b5266948978b3027cbf2944499910299840a464a4ae9aa14a63a020932fca09b33461fcc98772c622c87897aa608250ca29372365d4a0841a520bf404570d0a3e2054b19a9182cc45a465795f04087d11668d8332650ca9a9227c87)
(k 8 29 0x33ca920a5243a87718e2545146b96712a2fd3d1aa00ca9e941324a933c33875106528a11052b42fcb51570bf2b6a09672762b67489da72202b58baa962524e54309553c60911045a728f8ba94b51431d2d0732e256c9793a25cb192d2921dc24c4113d29c2924e94b2827498212a4bcd713d49c4f4b0a862c69b86495e1025a9292021ac2a47911f35456c3a48b2fc13ab0835c649169e8ad15e27aa28b51aa2fc9481ec734dc4f4aa97d16a354a291f4eccf4ccb306795a2945f87d14259c8294316a594cd)))))
(br 107
(br 105
(br 96
(k 8 22 0x2962641fc3086106e49959186222458492b44dcbf09b87f27c4f47c2b46518e5042961943a96f25e5693310e444be92d2ca1852904a8e65a82543a926ae91b13626e4ac22c4152b10e4f86912b5048890f25e58c5152d11f09f32c8797d2224b4205652c64dc254b54a45049492f28a9994e14b32c32d1f2221dc2d96322654c4593311a5ac3d89b236598254ae96627cb2865a0a514498a49452fc27d8115f0de23e598c313e1669788fa261a4b292d0ba21c7308f9664c83f8950b60ea4c96a09f2d44f04f4a28ce8f9470a62ba6592d21e145252574ac9611269e9371964ac5752f21ec994e858439052e21643494b14547c3e9332822dca492f0ea10e47ca487d16e4bc619410b61a44cd1129c968829112cc4147714525a15a8297e0ea2049308144cbb)
(k 9 30 0x13e08b23473149204168a988a16ea381cccb186858858398330af4dc88a3e5742788513732c2ea9b94e3a86508faa68285390b0858a5916a48bc9592e22c93910a5f51f0a732c09a499051c41cd2d51452c196409371222342dcbf47c888852824bc4dd2d2c2574a38414cb29c2053322427a47caf9474aca988f9534bca093915e1dc414429451964b44483a8ee2bc538658c32a6458b71ac194bf0a29021a43b8409122fc4f09b12622442844aaa9b9132ec12b41442889524618af16e32c4aa360610d2204951122dc47cbb09532c1142d2fa1963a9110894b4204654a42041b48589115a27c4488d081214ba83696622c5508532c578a2a3614529cc70b70cb0ba214a49024a82e8c71662b83e84a90f1d22e88d15a49844cc297d332574a487f2042052f2ec52c5545bd9515a46ca792926616e4fa7a51c1ccaf09e07a0e631d5d2364a49984a95ec097d06392aa08a595315a2bc54dd51221b4af94f2c65f51f04aaea5adad17544415347d3d0fe57c4894f21e2bca091b35a5d8bab3203d2964445daeaa484090a2921b52d1d408329c790ee51c0c85998e50c8da7a16680aba47c998e909790ea49552824b459c74b3221647c1384b0ae31ca092d28e4443b89e2444283c8b728e3a4af27215ea28bb0c744d6528454c4b463a164444dc29c88a562d62043f9871370f42044f0ee5650b2869e86394358442c53a8e23e102524978a9a3ea5a6611331cb58772a69c8508338b72d2539430ee41c3591115e16d1ac458c9a168f84388a0a10b61dc85902594228af25a6b4750a74e44da522924f51b11f2522922dc5bc8112a5084d95e26e8d8be89e90214ea49612365654b4042029b9390ee0e647c618af25ea98951651945051b21407e2843d9532aa4088892927252c4dd1f0f60bc378c335a4b443a7a24453c772361c4598ad11144cb88bf14926c1bc452ecb5))
(br 133
(br 150
(k 8 26 0x1592a44f5551a15d45086089d584a3953194428c3142555650aa1d4305ad0514b0916a5b0a16152d71099a7aa48a3839a6e5a816654a4e36ea58c93329483a8b514719466d4547c029a3e69c479165854b266b18b094519324e2d65fa7a95852d1324e6a8a58b32da30c5a95b2a64aca087b2924bca388f10e47d6f0450ea2d45649d14e10ea48499822966a853b6a2564f5470499166184994210e2d4a38cf0b544c21c851aa284a92ec5648f8a9a2618549cbda7a1663689397e19224c5f95263828acf97e256439ad0ee17ec89751424bd0f)
(br 164
(k 9 32 0xb30b350c5a45a8614b08bf1525d856996a187f28e17e8d89f05bd0525e26ca18d52ea5a4a79762d45f94b0a131cb31051a150c6914b16b174b084eaee122468468cb17e3055928e5a4934dc414b295550446c609413a417633d0128643c5f95d18241860d4b54c57cb98ad17e214c30a192f09d2cd4b28e53c5fa3e58c06f2865d88d4150531c9d08a13ca99ad0b26443186b0fe58c3687743c2ec911633540de5d9662644a89f1862a4608b51632fc11a2ecd189f0ee4098f0c343c30d433269785da8e95858cbb34e30c8f94f13227cc18d51663045a8a93262fc8b12f12f5cc619530b2a8a54d1f282302498658d627c639472b24ad3d0950bf2a4b28771421263a8bb0bb214214a28953526cc9d23627a286ac96a2b22cadeaaa0852ec4e85d96a2da4a86b17eb583051b17654c4fa8e17e46d7d09525e33cd54cc594aa8a91762d45951b18e154594808d2236378a094209531c51d1b2b232ca99612bad08404b52142052b0bf04e96a74afa05aaca8097d35527)
(k 9 34 0xa1152879b32e660cb395332caa87f0a94cc32c8795a0e65985690a1025d85d90e182c08e917e52d370ee22cb292705fa6649c49d653021655858f1555f45cd5317331d1329e21e2cc30450432c9d15a62cbb3028286b0f244c4a89f1654cc44ca92e61929383054521e27c538951922a4a39432e657cc71d228a2b4bf4ac192a09331aa28a4e8bb3028085dc809965cc5f87729654c9396b28e24eb2a362c609d5c5052965e4aca3e10125633c3789d1322544f8ad1824dc598bf11f31c2150f266a2973366324515594bc1422028daca5a8c394b0549853428f991282564bb24e12a574678bf1825d4b2ac224e5952b0c595f4ac9388b35a286d388f1754dc4dc27457ca131cbb0baa3e49d4b5a414b54c419872ee30ca7a3e165204bb2b651cac94326e5844796b2ce575450b2942514a98ee24e18e3f94f46c2d28d99b17e1744d8c92b25049b89395d5cd2f165142142c0a6618e5a4478912ea20c4d86d12a1dc4f84f94e30c598a29520e61526789f4cc33cc918b18611e648cf2d62cca789f49c4cc47a3665a7a29e4f45a45e4b48bb35a2a54b2ee5fcb585db0e5bd1f31a504b095d2662664f497a562d252cae8a92662757315d1d447cb512f13d2ecac96f2ce2fcaeada10e1ac3498f0ea1dcb68bf2b2504498439964ccb095d5f45a5810a288732c5a8204c747c5057d0d62fc17631d1f56430493266b28a994127a52c5d9432be4cd3716b35529)))
(br 101
(br 93
(k 8 24 0x3785951b2d657c498b2a569e9590af4cc4cc9b9520874f55516721410220c870872cca085711f29cae89b0b72a43064389e102878a999ea580b69e98916e2bc4492d28221448a8a11e358ba0811062cd4b1526a81a4811162a4a108b1020691ac5692b27a204a904f304204244552851310229ca18b72fe58549049902274a9a7a28a524b091613a6395d11f2e21d4ae8833044d8a191e43c578599531062bc4789b116678b49133545a5110ad5044dd1b0ee27a33d270874e505)
(br 99
(k 6 14 0x9b47c652a4828750932cc3d86f04e99b09f4dd3d29c50c56459a4e8088712b3548d89f91b16f4ac6a8874a4354af)
(br 96
(k 7 28 0xafa660dea283246510e1a41f0ea29c379165bd1f2ba4444cd4113d56ca789593e0dcc381ccafa669f83784593a9688f05f0a93244f9532fa93824c548b31bc64a6e0aa194be8750de27cb793f2ca4cd290a2865204418a714b49cb793730e1bc4f13f02b24e91656a9623c5986f08729c2546730e4dc5b04093a8d8998a72bc5250f)
(k 9 34 0x8084b5333364ac8f96f31226c4193f14b54d450d249cba9521543a87b20a3544388913f11f11f2748d94f52c4088fa561162396f0a94a48098712b57c3793704593a1ac27a6608a4183c8cf26c2144e9871dc4cc548679161ec3192b29e20c808b62964a45491308b4cc274c925653c41a4e1025cc5488719266c6194f0de18c9b94e5b84281ac4f2dca792b20a26c419430651e4448711d230c439110de4f84987d1270794f4a093925a5149487104a4dc7333c328938fa404a794325647c414a48832664fc358679d2458a58a91d24985b87e1d211667a364e82b9921bc4389f2cc2664e8a72b611b2dd2904f1cc9b95f29e10522c1f96659c46c8f11b1bc16e4e90a27c9503a8812a626c4196e1743186f10a47c4384e9161023d85484098646c3785d2222b83a9262244f94206489510a22c49a964dca711220cb591b29e093a564e9371aa23c8d87711620cb704a986b397520a2ca7484acc350c24d5b43c14e14e4091f0e241c368831166196b0c623e3d84aa8a54c9b91b0ca3548885d11e26c378c910a27c508872444fc4a84a8b727a8f86f2265d40e69e95b13f2a427847c5f54527250432aa294f27e1ecd69412269e89527447ca752cb986f22c30d0f19e0c91534f4389612824e52b30e5bc9b8cf41427c998a9ade214ad94f09d33c87a4e2da41cb095d2ce6d443d8525a28a9e9274a427a6549d2ce444379050b7224baa360816542757d244ad09d0ca414599430a28d66246795d27c3a83a94216e7489990a1552243a827c15d9f0e299985274c495d20a23d5914509d4f49108916e4a46795a14310a10a5b93a2a49591b16622c379110c623c3985d14229c9512b1ec0b725567354af))))
(br 137
(k 9 22 0x1bc2d91f2748085098e57447c80a7225a678585330aa8814cd3d2824b42b8651fc80a9656c4cccf11e2a69b8bf15b31c9312d13a31c3044fd3d08b31c5095d2cc405410ad33c4b48f96a1d8638639262c224cb719e23c6b027d330b72cc9d31e4bc5fa5613d24c7b02699e1dc5f8d52664052706aa3e56c9692b1261ed1116126613a3096f11e284678852fa13a49c5f88526648893a8213a6a9110b0a7a33c4292d2d447c9698e57447c93a0213f52c5a91f0f661c958bf14b33caea7261847c9d11e4f451c8f8932a411e26e2148719e194a90f615ac28b31261d456499ae208b11e5b9aa27a618c74b41691068f93327447ca92041124995b11a4f5110a18b72fe23c3d8c0a0a4bc88a7a152b295f35a0ea9694210250ca588f10a5d49396526e5646a8c11520fa49aba0a933621c3d8c35945f97527a1526252d12631c9b8b32fa0d513a5a433d612fab28a1202cc854c6394256448aba3044f4ad504bb)
(br 97
(k 9 37 0x5b96325a51cba9592ce66c4199308b05706e1022795f0baa187f22cc989485635453a3e14e13cb70a15bc2994752c4ac3f98e27a3381dd1f0fc4f4286a5a3e24c598b714e5bc5f11f3a48385dafe18e80822c94a865bc3f93e222478bf0a4a564042385b2725049e895ae6564649110c659c418bf25a9780a1126458730ee214ae9612b65bd5f30e15f47cbb20e17697a560feb9901106a982fd4b5ec1292ca9e95922c8294529223e3088f8ea214bd89b22229c748bf25e5753f08f25e27a808bf1821fc5d92d09d296a49591433a43b91149c594ac95525a3045d911292878cf04591f09d254878bb1425b8ad88f9769789e8bb2224bc6705b8fe43cb792722260858495182a182549e91f2864e96512d59ca283f0ce29c4884f1113045da5614212ab189b09529c204710a15e4648ba2564452912b25a25e8f9aa1022544e57110a1dc8091114b2568f88b1e426cbf0b51027482fa3993925226cb519b2745092b12619d074cc25eb284a88f15b4bca193f5248383fa560b35053305b214878bf13d15a2cccf0b5176948c913d4451b)
(br 141
(k 8 26 0x1e49b27a5a85b97e224468429522842d48112715e6382ccb518e21ca588522c514c901eca10e69e849cb710e23cad8c10a6504770771829986a906292a284c8731aa5782cd4922c4cc851453249d064966136548855742669b98f27e594959052964f5470750e95242bc828c92a64bc4087493a184b329623c5f89b90a1372a5010af1ec3a44e91620a9390716a6784a8a910e2fc6385d28e50ca58c910215e33c6497d2962dc439662ca8382bc951aa21ca5b0216533c6a8891822d45f8ee9482dcc11372cd110889669797729e61ca5843a6e2dd3d36633ca39a32c61664dd4110550c21d2908d194524d512f2142ca4dca3a7a26e57a8a282a98a28d52ca998b292f17e59ca5840a522a68882bc888de22cb39810fe594a994b17e9e8508c7a924449bac62964dcb713d50c52d4709ba7a99a56020d2f21434a92504598af2861529389e8854cc1745797e152948a493d6041744097d302594a1404bb)
(k 9 28 0x274c70c263c6088f90215e5385399244429d631872fc0f63256f11f58c9316e52c2dc182a584a96e16c5497711a15d1f08e2225f86f15e4585056f49c2e63c8b72aa1dc2823f83c94933c9d0ae27c0aa5b8752b42dd2f077234204b50cf4442dc9504c8de27cbf07917e4b49108b16e49854a4e2844b4c905ac9e92b47c4d89ba225045492a4a4b29270ee4b4354bf304192358951823a4568bf2560a63f95306524c4e89b8e933caf4cc21ea982dd490459424995326e142888409825049ca0a0e6948498af87b092a583daa615c870b5252285910a490254c630c3a3e13cd797b24e5744d8af272504a38a4a1e3b843905174306b78a9a3e1bc1dd5f24e9e85b9931aa24ca901bd3d0fa339531121ac5a8828ba1c46a8a715263814294aca2528883995347ca493d4bc4b49e98f28eb381dc931524bcbf05f9655149e92918e2c64155f16128a3541028f8bf6854b21ea189693d01ed935bc5bc4995560c47d6328623e50c4992d52c93a9228a9489b85659c142b789315c52d4f3161362a44997e24e1ac548911265796625e16e20c3f89b1ac678b2a5ed28ba0d6b298d2ea58d492fa16ac08ac961142aa89ea224a48111f13a4a4b285aa7a3b8a28b518c1ac43d2f2fa328538a4a5e2a84085719e2342052f1d416a54b5a2024b4a4b3216e14b47d2f5c40a2952228c11422753d2864a4b191616e4bc3f9672222bc4d9aa1524994700de549492342ea8a1166789b16a354bf1550ea12ca097d25a4bca58a119e24cb34ccbb)))))))
(br 105
(br 131
(k 9 26 0xf43f8b2948608c306510a264bf1120b280a8a252678a18da06d4a54105aa52a3848d4510eaa814aa2b0a28a22a7a0dab085152b22650ca593d1821d4b095312e19a679470fe53d5d0a50bf19e25c7352428a5f8c32ae5ccca9412aa5946696114254c608b716a33d331012520bf52c4b94f0fe539aa0fe0d24988d10e1844b8a71011743a88905f2942869494928a1844490a186508525372a627a5b529334282539821262525399614b1cc4b85f0d60eca987f0ea06f1cccd03f3045085f96a15748caf057aa65156f0931ec1cccb47c694c787d2dc29c234538cb2a650c3a95e294978a194b47c1bc8f8752d629446a9216e618959826a92a234af3355526e538951373a44d8a990e958948de56412a554a2a56918578578c310e9594f2a6bd8918f61226585b9291452bc6588d5ac4a4750114b71cc8911f11f4ac9315528a29c5a99e28a33c66449a5232c5b8a14cc3349492b16a48c4387f15c32c2bd67354405130970cf0cd5d4ad1422d4bf82bcb713210a334b512625c6585798627a67867a4680a363b84cc4bc99a8ab18a488a16a2b45152f33c2565b94f19a33d010b725c388a290e159524678932ee624978cb4dc21d231332ae524b28c114a28a5392f12b26652c38a3e26e47c97ab29e84dc9996e25647ca19a92669799b13d2ae53c8096a26c658c109790eb384399a15a6785b92e2a65649e88d186a3a52408272a28b5a869594f26e3a4ba95929250457cb597f12b4dd3d08fa56aa8a29392ba504ac87548c4ac5bcaf28a224ae85a89315e5b8524e947c3089714e1d2918bf153354aca021262a65299e0fe8982549eaba3a46097f2e233c5a89746cc7)
(br 133
(br 148
(k 8 25 0xa98a08aea7a63c5fa562365054f16a14e9793314f43c6a85f933514a582beae96d32259d2b12b514b996121e5f4515332a6634ac94b594594b9ac65ccaf8c32fa958610d224cc096f12e33cb18850c343cbc895a9e15f4accb2b24cca094b55c19b2ed3d05da7ac2a5a29e1022958535214ab29ad2fa6ecd38932b232cab8c9aa6634958ca98529e5a42ed452ca29ec79592969e8d096f2fa54cb492d6649ba3e23e514a788719e2245d84a9422145f8cb0ba142be9a50a15946381ad450ba2242c9a52ca3285389510a4dc7514f09529c638bf0952cc8f96a35501)
(br 150
(k 7 21 0x16559c8717eaaad2a49590726d44284d0ea13e44a6e1741cc8b2e226e14a1acb28c14f4569022ce2fe9e90f15a1acaf8cf54c2565f9910fe60cba88119e1b4d509731c2cd6f0c714e978a39552ca6b4b197152c5c4958b8a925541cd4b14556427d4714525e5fc4995930c564a48772feb18c714b5bc4f5570a50d6a9a3e0c7614ac8b0a961b4b88d533250513)
(k 9 26 0xbb4bc52947196664c59552fa11f1731665fb2643c31d6f2aa5f431cb50a558d2b1051121fc678bb0d621ca3aa617e4acb7a6618e5085a9d22964ccad0e91012ca12a6a9531829589719e31d610bf12e31c97a361a52565fc74aba304b49331795d4a59011a12cc508d09332d4aa831d79202224508690bf614aa8d50d5304404b796a16a30421a96bea6e2562ecb789728e624b497116328e43c95856ac25a4b8ace1ac6385d4b195947cb484ac6b594a50ad134618ce9592ba52c4b92f095a92449852364cc9b96130423e6096616630c409852c22b44b8cb26646c9b89518e508959653121648f8c8ae2255b52aa0878c15ad372b258c47d2f2a65c4a39572cabc84a8c70358b314e214a7a6e5f8c309517e9984f996594ab887a76296508a78f226e43a02a291316917319654cb38736d4a493b20a2d2b28c9ac6554404b2a8a52c9995706f0952fc639652768d8b4945296594ab93333c31c3e955266c681da9e0c74ac4dd452b246ca7a5ea08514bb12b0afa3e5e4b4901514bf8872c2c9975040976999b70565492058105a9766784ccbb2fc2ecb294f4bc28a5a45999733e63ca49732be54d1f2c24045f98725e51cc706052b0de5049d9012aa4bcc72d230857c8133455c3d96b202a58514a13161dc3786b5a4828e92a61423fa56334569732aa63c4ad5f17e25c6794f296ae82cc5fae63269d852a3e23e5e54515f17e554a791f32c624a0a5e05098e4a85855d294a591f6b45a45d92f0c21acaf94f17e33c4eca7169342bd98f0e65cc51d1f0febf85e4d694b2d25b45ab266a4c0941193614608752eaa485d8972be6b427c8119e99a6e19e16632cb38a11065689b97e4bca38c746d3d)))
(k 9 25 0x1490fa29cafa6614210e6ecb795d0d6694b096359cb89491264154514550caa8c7276053ace94850aae584594cd12f54c499050fa50caa82944cace4bcd529231d391674b42ee5e5493061342b2ba8b52ded299536a6145255513314922463989514102a485d34260cae86b23651c9d94533c2aabc8bba925f8538bb15333c611a14b44ed2f0ca8b530aa98a9a7229c6052b1595f46594f4a5370cf137286555332a648c9589b99a12a8d95d12b4e4399d207354c9c97626c54d5532a614ae8871674aca18a74dc6582bd2b2864dd1b13726630c4689910e3688b0f211b5d4aa92a2fa594aa97e2fa292b2955306174998794ec0d65f8a15142d4594ac8bf524c72462662ec918538b7176958cb2766a82565956713651cc1a725a4b086b11b1961ad452b24cc285374a50113313d33cc796916e58ca795d2ae21ca389ea5648ca18225850614bb564a59952ea0ea6545b96b2b261c4695f55495a7a27abc84fa8e4cc4b456555664604a78cf25e1fc429735744f46d0812553705a84a8654ec1fc732ae50cb2a7a808bc95d0ca234d0afa16609933cb512a2849583485aa7a808bf089304c716319619627a9d98327258ccc9474dca59572664b44046d2e2a082645f92b2c21b56505287f1764b56527c4588f91a0c24885cc4096a3a8ae8cf68422d790cf16a638870872dc17e4c936136184504428bf33c4683f9222ec2986918e32c5b8814045748904fa5a608a088f9665b49515d0a533d1135513)))
(br 150
(k 9 34 0x2ecbf04e96615526ca921e5c423cbb1530b31e51f2c626614a5d8d523e5f84e90623e58cad0ad03ab6e4e86d13231c5485d1592ea26565137296224b99aa176674ad96312e324568c768424eb3ad61663243b89913e41814c4f2942ecbf44c176548a528254c638810ea274aaa9214a2b44c94924e52cc990f23e214192549162444dcbf0f620c6b06793a57d3327e2aab89412ca2cc5648f1aa31d1328a56c2b45da3e1664cd1333c4995f2ae5044795b153354a291f18e1ad7505333a9388f8529452a4c282049d2cc638a291e0d6568648da9e84798226631caa8c11765c4a70c752425c25cb30bb31c8711f22659d2b0c114e2cc10e5545096544cbb0d613b31c25d3d176284a90bb2142ca899751130f29ea4e4f8528c997624c4197e0bf2ce554b9a6e2850f32d0b02fc4e97630e8f83da6e2b4ab88f14e67422d710408fe2a6b88a52cc116aa8c721e58cb894923eada1653cb08932d4578b72460b52b213a898991821026399935a2844f49306593a594d094b2be55ca08c15c431cac8c11422ed1f0cf17431d4909d324a3a162fc9588730c2f64ec3255b2ae354a297127e43d0b10b58c47d4b2662bca994f4bc4dce9)
(br 131
(br 101
(k 9 26 0x10e9598712b2bc33c4ec8b4e420d7b0c73544e56f1534fc4e49f98614552c9c8af1864ba3e4dc09d2bc952ca116a59711922942b2654952e2294ad04a94b2744e46114b24ca909f15e354a70af31a5557506195e678224af1922e8a28af2fc13a654c692a60a6607d604bf92b2745097d2ea7246497131a2a42fc9308933d33296594638875042a49f96509f04a52c2d8672ee304398a12de33c9d44c27667a361861029984cd132a4578a597e354a488998e15a2665fa3622652c9f90e28246c63a46808a48bc91b2664fc9baa656c4049198e66857c4f8a5a7e55c618a714a4e8a9a0212a2bc5f9670ca1143694b13e0de409ad14a15213e13cbb8732de2945093a2396509d525331550a94dd791010ea24c5fa36075554cf0af0b791b0dea088114e13f2bd372962aa5fa66236678cd1ac13e25655d5518229c9d20263824d450731554ecab8a590ea98bf09731c4ed872ee2ae4ccaf13330cc58a5abe8fa7a2f259c28a4aa661772362bca5246254bf0af4ac2747d09d2025083e98225627cc713f2024cc9c96933425495861ace54c9b95f4f45151f0af2024dc8f92335529)
(k 9 26 0x18e12a5b85b2f648c9f895a3619e9d8ad0cf3344888510e1dc19a50c4b8b555c509490a094946d3f1234e44dd4b25e27cad31cb70ee2549192f0ce4e44f93f2b625c5aa764ac9b1491222b4958fe13f2d25ad3d13d56c30d6f2c6202918c093b4e45055709f13b4bc37a561dc428ad0f652d1304da46594a499b26e1fc5aa8e0730815cd131869988d9552c6324399233044e4958610cf3346089110a25c48d6f2ae2b29f8870ee2b51f04b833d551d426d0125623e6498e4cc4888515f27c3b94e10119e14e324504979393a447d3d2b215729d3b064a7a5649d12f33c24d130a12924ec3096e6189d9521d25d51b31c27a5a8c916e24d332964182544199b236276b98ba9925ac5298e1865b87703bb0e1224199b1269988d8c914a22466a562a4255370de19a46c9d95b28a53c9b9472661ac549832825d4b388748c4b95e18e4ac2c8b714a324488ad2aa4bca393912e4fca594314e4cc4291f13e44cbf12b2861844989d27e16e4d8d50c33048988f85a99e24c60a4619e5294b1522b44a48997e0c32fd3310e29c8b))
(br 97
(k 7 27 0x5692aaa9852961fc9d1162fc9792916a9e84b9825f4a28bb2e258c6385f84f87719a12e9e84e97627ab98bf15a678930fe5bd1f1613a449c5984092e5d4b288b0ee33446cb51aa2342049918e1aa3483a94224c4aa0227a6484c8bf27a234648c1126254a08488a110a5044787f176538ba266959470ac93a33c479112722ec5a8c118e878af)
(br 145
(k 1 0 0x139)
(br 69
(k 6 22 0x67d4b47cb988308549c20c428c92fc3268f89f93d52cb314f46d0b0b31064d82cd4b11f4f44194113a53c4d91b19a9d89ea6615342ce915b2bc889391260a91d2355732666599e50c95913)
(br 99
(k 8 29 0x2924040e687843c934ac669592a62d256c649b713257cc696561c2baa4882ad29d9132020cb17f6acb9aba63c608b52ca44d3d04f94113d2ecad9962be958c9202594879595ec50ca9849a929f8aa9532b65c4b7943202324b992b47c1a45751314e978292959965d4a189b17e4bc9e89fb0e5994e47c3f89312e23cb797112b27cac93f22626caa93b1924bca08b555c21e17e4ad4320a5648f89eaaa286b889eaa66584ad6f23e26c9f95717e598c92024bd452c627624cb1a362a65cc3f86f21e27a538c915327a1fc4aa0218cad889a7e4bc9d8b506f2cc5f96349c24e286afa7a4dc8f92b0bb21c57c4f5a133e27c8f85f24e21ccd25e2865f8a297d25e4dc4a9360cb15cb31aa58c368b54a4a3a1644441939)
(br 156
(k 5 15 0x4cc15e4e87d32c554bf4ccb98a5a5226ca39852ba9b8a4aa620c8093b)
(br 133
(k 9 30 0x488610ea64c809af08ea48598ad1015cc538e63b86b2ca44c1925491b133514b189111e27c5986724e43ca4a7619a4284dc9e8975245997e19a2fc7b23e1d241812c27e808750710f24f8ad2cc9709733c47c419271cc27c5b06b32433c9b040aaa51427d0510a3244a92624e4782549724e4050f11f126438af92704a9024b88f0c63248789f0b621ca705550125c479270da16c428872844dca50c946c2782cd3715f29c8089510619217e999572ba5d4b78409661ec898931011011f432881294194ad1d226e5149d96f16653c4795d23e828951aa4b92b0a527a2fc4290512a35527033ca520a9e97f10a26650cbf0bf3a4414932ca5c46a89546c29ea18648954cc09b4cd372fc4182b54514a5849f88f12a398255374ecb28e91aa26e8d9271374a451474a028795209992925cad2fe5c4958bf24e1412b51b26e2aeaa84f9022668799a19e24e4b8950bf2b49b8752aa4ac5089f13d1665389e8bf0d2284b886d10229c5994523e4acaa8550f21d4c90651921e44a95515a878d510e4888d93708d875324439654f4bf92b067102414aca4e28a276549332c228aac87d2ca46c3a8cd24e0ea74a1e12a47c95a5227e4a4498c926e49c25c8f2fe4ac73304cb13319a52c3f9272d420a2fcbe94f47c52d3d12f1770e654c1dc4d97f414aa96f29620c97a660e68f9635244f52702ea3e9d8c99652ba54d130b333444c99899a6e2cd4104e89f12e4dd1f1669485fab2204cfa6e554b095f0cf17e27c9b05ad3743c5f97750c594acad20e64997b04fa6624cafa8253c5a53b12b5bc4195313328a598a2a021372cc8713313a8984993b0c62cc999652a68d88989d20a46cb58812769382664094213e548bf153266aa9852925a48d89988e22625c8f1332cc61c89a4e9e88d94113e5bc2c9710e649c878bf3342dea293747c16125c5990e27c5493710a3065f893a6628487829453334304750873552932cbb)
(k 7 25 0x29413a17e5bd774ccada92354c186aa8a46cab9962929792712912f28e5255b26e5644f8a72ce49d011062d4258cb2969b89b30a2746a8af2e2584b495d2362964995b2ca4bc4a54728a49c359760e926e4daa609d236a492f18b2a629265a6e4453b0525374ccb188322249d55))))))))))))))
(br 99
(br 149
(br 123
(br 133
(br 164
(k 8 20 0x16f31a4b48795d2a255443d2511231a2deb289e94629c308bb0c11cc285ad1662242f0a13022fc348a928a254604b78510b62643697107a1850509f24c4e8d56844144fc8293b0bcb1a82b78b31420ea5cd5d0aa06a9290f26e4b4aa83aa823424a8d0a0a6045bc9d1652d40f613a51a0a1942e8311652d46a8b317e224468592ec2ac4d90f1664dc4a89d1122fc274379424b4a91f42fc4956f34a4157d17d0a12fe12c3b85d4943d9530731943a84d84f2d48285a9aa09e102399321842d25d93a1022d4608bf2cc49)
(k 9 29 0x1dd2d0a329c258b312f55c5f87f053a6e5dc4f53f25a5bc2047d09f4949309517e34834c9f28428462505246324468752a2509714bce69b72863169d82853d1bc276ab97d34a6146a9692a622d2912f1344a43f8d224caa8b78d536a22c5189d18224cb38bb0dea28508be28e514829ab2465f4b88a30be9f89f96f342968a28539262344a86f1655749285daa221c6093f07b276aa8b52528789289516a5f88250428c5a93714e2043986ba1e4fca987f1732cc25eb793f2fe50d570791f424ccd0518fa2d96713e0810ba558b50fa24c87855ade0f2224a8a8a508ab89d13e5c42d4a11a45944995313e1f45195227a312152a389e8e6b28b7a6e67c5bd6d16f5cc225454b4126b297325a0d2414a92e228e5a8b88b55b43345492aa08538a325a17ccf93f09b44ca385911654c294d313f24ca185aa1e9d9320648aba464c8d706e9792d0991ae3783e8be1562d4aa94527e132548fe27e1dc9313e17628ae295527e48c554a943c2461328995616c2f86b0a928c204b88a334c498bb51c16628cb095527e96835c9950c9497e17e2857d0a893b4bc4bd571264b428c9f0d325e11d7f0be1523f89da1e0bb4bc3f90f286a2887ace04b2643387b126598a884512a1dcbf6841734bd5728e54c918d30f628cc0855a5a1468789793d2ec17d3b05195634c9f09f24c1ecbf62c5705084bca12645f8234bf24c55c7b10e5989d0b61a4968891aa4ec24cab8b30810de174498531ae27a648a88925092d11213e4e85f8c25583994624a25e1bc8793f07d2645faca2242289515d28255d290969ae6a95214626e0fa66ca9ade43c50d3b24c4a43787f2fe4bc6995b28a2ad573046d))
(br 145
(k 9 26 0x28e1066247d2aa5f8572862cc4daae66c29d771735042ac5b08d1764384b0fe2dc518928e915d20a1ec5ccb32fc234a11293545455516f28ea182d4b7ae6674a396350422d4505fad617e2ccaaa6e50c2785faaecd92654c2baa28a993709d2ac44aaa2a694855a4a1422c854d6b0aea4a2d4b689caaa544dfaae514b99661bf16e26d3928eb381f8468de24d4305b8ab574274a128a59c514b35041e4369671371cc6094528e6aca32bc6245ac5dca39263163a45982f17e51ca31391bcb394306a9265b8a29434a4ab81dd8d252295251932862dc5989b07f17c5f8aeb9a7e2722bc24c89850a7e2dc5dcaf2ce35aa1ae6142438d30f68789c89d2c20cd942878e951451551113554554d514550413262c9294655ca28eb16e26d3f1a10a120c6a8c116a50c5b90711628c4d8ae9772fa87a5208314e5185728e4dc3b8b3aae26c5b850ade578338468d52aa132538890ae26d3f0a32bcab4ec2cc234a10ea404449471455445c5250d22a2749ab0a2942a098b2869785c45d881142224e78e95145bc549390bb4bc54425b9e1ecb5b0a1243e98131a59c55c1aae0a8a5f44a8b7b5650ca88355452faa987532ab68b50c68954e4b89515542750547c604354a935a324ab8a111223eb8985153584408a305c595504a51a14ec55d3f1411aa398b0b4a4942fc3556f2764fc44aaa19b36ab7a8a152264d68a509d5c4a09014e52d)
(br 148
(k 9 28 0x10605d12558c4f86f14a508bf27e558418b31aa2fc2f8a529e21c7707d1ec5996e2346488713e2de3d855ad64fc5f90f14a53cbea3e1731070fc2b8528952c6224a110716c3244a8da23e4947d0b9ade55d9d0c908d4bcb596616e354692ac730b319b0a52aca126c0ab2844d88729e9798121e2fc4f96528c54c4187b023966528c90de27cd789b2bc14616e254448e621ca994f0be1bc174a727643c1c49f16a5087b0251664ec4489f12a29caf17ebb828ca9942a383b8408a912a3545a95616abe84dcab28c6045719727c2ccb98b51aa5948398134e27c9b0a11bca39ae15e2842ad1f03f2fc3788313f4ec2249f08351c5194f21e26c8b08359c53d430578b59073065f84f0fe558a110220e9f94f0af166a984fca14ec8785595328a2d69da3e2c2a185784f29e43c9d93611f54c590a11ae5189f24c1a42869d9531ae499af0508b65b8870832ac53d7f2d61af20c514c92d651c59a5e25e43c52b424dc2a6142d0a5e17f2dd0f28a25ea196716617d7317e27c4ec9e97d08a1063a89f14a5ac20d4547cbb0b704914a22c1599333e20cb385f3021744bc5ba3e24ca790f08321c20c9f146508a38c292a11a9298214a142504b72fa1dcb58a34e41425293b1561b4468a31122fc5714309547ca395d10e6a8409072d42769788f94726e498d716621c59c77184d30c194351c13aa29926443d8978d329420d7d26e28a1762a59d14f47cd787f15e4986996e13f23e9d97f17e50cbbae616e504b31431664bc9d8d506b27cb287b54ceb)
(k 9 32 0x2d21695bd451634e49f94f2a25742cab48b496e644b586f2baa489f9361425180f654c40aca1dc5aa924942ed432c64fc66d450772950f1390bb5146b94f2ba1cc51992189192b995355c2aeb99532bc525371692922dceb12509f58d2515d604c88892c2be84503aa72624e09432c2b98ae8e232425e92845322604b08892a44e9530c493aa28b2aa225418b574a7afa2eca884528654c3889d6b4544e28cd2c22a4ab95d4f456cbe92568459c4e57d11f514aaae227a2fa545855a4684684c3aca6cc758a9afa494ae8b1ae6a48529bb4b416b4f4b9aba13eb09554dc0a516cbb28625aaa88912d2743893f2c62caae84996313aa2896992302be82d4d33763255102f13a2d29697d19264cc089915e30454895336518294bb13a3344c8ae8bb05e538af1520e220c4514308264a728784b50f09f17626d6f1654fc4fd5b09ca7e2ca87aaa0c96254f1a52246942ac7112d27d250c95449b86496f3826853d44d3b09f027c5b4ec4987715e55c9696512f2ac2e29d8e2276a495110e92a8e13d08fae615ca5684524b4ad66cc5145cca12dc594b99922bc9b9660b5aae66cb09552ce6cca793f13a3256507594259c578b1a7a53c2ad8b07d34c4fd554ecb69690a15144bc5d94547c2ca9d8d09572769796121e0929e8950a32742d6b188b47c2dc2b9261464f83a9aa1267584eb0234d4905ad3d594ae955161515950ab276654c689b146584ae8bb11f5158304ec7b4949b98313a1a6a48a4a8a15659afa27613b2d692887a5e5094512a34cab8a70731a45faee25e55c4bd1f2aa24d710878fa4e4418b316f2d62946495634c2ed8d0c94f475aa629e34c24c9bb26114978499575c4b98c99734fd4741467c648b72f659cce9632d634cc39530fe126c097f0994b4295b7106156d78c08b2afea385094725aa785443546d0ab1c4ae96326e9fae6176126354ab2fd41))))
(br 117
(br 128
(k 7 25 0x51cb2a522d4d293914e58c5989f2869f9670f632c5750717e1654a4c313d55c2e6a0aa60a14a55f12928219c3d89912955c3685530a5443486528a5c48d8b7a6e978b2b02282a492d027ca513a264ca8a928e6149c8b54bd1f16d28e6546554125257523050b2a6145991f061a3e979132462d495)
(k 9 30 0x326828a127660ca196728a50416644ca98b713e5545f88da7e54882ade30caf95d24a4ec51c4e87f1928886589e9e82da464b42bc5ccaf97d51cb194f28a1fc4995d26e0a90532dc539472242247f24630c5a8950a924c4e9422869f89786495230c2794f2cc29c1ed432fd2903fa5e29c888c918648c4989ea7e4b4aa9712920c34943822245a95f4f4a28d54a4979132ce3a54714335a5743e8b394e2d46a9052e24b4a495560c25e24d2956c25e54c892b644c418b32e2524c08c3342324499475943d0578bf4a410629d291842753d13213a648b55444bc4994317e29c7309f90525e12661a7a9c80552f20a25e9d95514e2ba82a5e1c43a8651aa2fcc28ae8a10624ec62c810b62cca50a12d4538c29112745a4be941316275c112429e49482961282248afa723a4ad95528acc81115a49489b13e979026649293912f48ca0955151272afb9e0948e2ae8b510e5458102cc5fb52a8ae22ca51ca9057d3b24a1a52f22621c5f8fa24657d670a51362fc918a95cc54c9786f0f627691a6e13e57c44d4f24c51c5f9114b448c949960872ba51ca28a90fa978b309ca222753d29e3a4659632824dcada925d85a40bcb72866049b8c94a420c6996f2864dc9c95b1865252f3162fcaa8e92ce44d0702d48896557ccd93f30652427d574f4b88548bb51c6a88896d59c594e90529492b630d3b34e324438bf32a5c4b394751427a9d8d51815c4a296f33252464aaa1522765a8a52aa4a45fafa4b42720c2c497e2d45388108713a4a8930bb3a4df9ad167112b685388d4a4264b39863552305f8861762bc830fe1065482ed431cc698b328e30a5b52314712a304598471a648c57986163595394bd1f))
(br 131
(k 9 30 0x8906babe4e4549712e62dd1f2ce5ac4f87b15230d454bcab97d13943cb08b8aaa6049391b22626c518cb2ba4fc9b925039a7a27ac49610e94e42a52f2fa1866695d146064b125a4a1a7a2949f8d52fa595270715c48789ba4a26c89a762da51413e9e83d99a28c919962d459c8f93d13a1f43596e13e2dc6b9362465f92f14312a20c3884083092a4e9b316e5f4918358fe0832245d0d728c47ca18a317e4944f8d74e42865399a23e6495627e50c9ea360a14bc224538b61c42ad370b71d45197d17e48cd30c904b2725f46492314e1924093a1423982547528cae8cd30c1d4528b48b524a614579451964ec4ec6114a16457cd70951ae4dcc08c115eaea7a14a5151f1430a52acb18c913e2d4bf0ce94626ca924d2902d8cb2aa3345f8c347cb995d13634c9b91b5240c24f430c5a9810931bc5fac64e42fca995f2a458c7f1432c622838a5e2ca5389ea6e674294c9036a722a49e93a949552261ab255272e25254115115d1961aa579b92da15e2fcb7acaa08bfaa64fc3a54516515e5452f1692468f849d4157c2bab2a7a2daab9810a104196e29c114af2fa324c31121fc3e8618c92d65f49fa3e2ba2bccd11f1ec5746693d22c30c8fa361864d86193d55c14a669962829185151f2fc11f58cb70831c4d29371362acd31392ba4dc4e98133a1f4549260b3aba4a9451260eab28cb28d2911b52501)
(br 141
(k 5 15 0x50cbb2924f4658af35c5b893302404a08ab95247c938cd)
(br 158
(k 9 27 0x2d605a59b51c59850ad616c8895542c37aba50c9689309357c5f8af1132d44451f051d7f23e2d50b25228ed08a39261bc47cbf10b44457895604b793915715d3523049389f05d85d2843d8c1286b58284991822ed4702e889284a90339423f8409851492a43f9531a66c47703f9426485ac5dabe9688285a942c08b989f1662ec3d92628631254c4fad620a608a4b42194a892928a24e24c9512732451cb505f12a54a3e858979575bc0e6554b09772ce4dd0b0aea162d4a1a5e2ae58c2486516aaf92d302142b78c92724151113e34c8888911a47c30ad657cb79390e61eca18a91564bc2a4bb25255c5197e2bcd702e819d5d2cc4398b28e22c2f8508fe2ac47d8114614e4f8539264b447cbf42c66d5f2862bcb79392944bd3f15316b05492735d5f2aa2cc2ec52459952604938cd13a55494a3e2d6414599430b6504cd9872e634d7f0559891a6544a9a3e51447c5f30e56cb597329449cbf1651bc57d3f03353f57d1142c15f35c1e9510c1abeb38750952d6e284fa4a2a2889451674fc4fcb342cb78e917e55457a6e658b7)
(br 163
(k 7 34 0x5250515d4bcd32a65cca18c316928424c6106128c54c773761a6aa835d5d44c5a4bb0bf2a42fc698bb33ea2850913544574a2ace85901082b028f8af04fa169d8979131362bc9d90148c28c2de6ba5e44c28dbb12f29c294898b559c66c3d0a126e2d52317627482a224fc44d27013d2f1c9524af8a318167ca8869a262922d4bf09b59c524bb42c44d011522269392327e2bd410d309e969830d73a466929)
(br 159
(k 6 26 0xae85195249d5f28a4949c891a825949da1627caf941156554929112e649cc8a9212342d1f32c42d130ae30c2ce8596528624cc993919a55c5a8ab1365cc5993b0ae30c8fa523a48292f16e62c4c8af)
(br 160
(k 6 24 0x26e529652aa1741c86f0cb24c2d4992d2654a10ee32cc387f28654c4bd6717e6b8b2abe58c32caaa4e1554dc6b9495f46485aa5a8586995f19a2fcbe8cb4a45b81bd3748c5794f)
(k 9 35 0xa185bc30ca726e2fd291055249688fa2269830ca125e5d84dd290c34145792d2744bca919a44d0f14525250c598870fe4bc9ba4613b16e1ec4dc9f43c3f89d2ba33454953176658a2a0255c938a488fa925cc3fa0a26cc39772ae2ac60926126335371371e4574952a2322949111372fc17e26c389612e21bcbb859414949732d628545052a8ab3847cafa0a4dc889292a22984a8ab136335831632aea98a991f48c1fc5a5052cc968668668b197e879232a621e2f97f0571cc47d490de33eaf8b32ae5dd431631661660ea82a462be6689f0a60cd5bc7325a50c8706d015ca72042046f0fa3045f8a513e24d0f1375244dc5dabe26e58cc19230a1514a98b341457ccd28c1b51304ca8a5acaf87f2222243e9252525443c8a514221c5a81115bc730e0942ae95720aa4850a4a1fcb38358a751411a9da5214e4ec894bc968af89d9452de2cc444874bc448b39820e6558934dc2a69196b16a2a252852946554a49051264a84c8b3982c08b181e84443d43d5d16a5f81ad372de24cb29530952cc5587d12f146a483b93225e8f8a4a0a554610b5a5a899a62d614e888b31765942220fab2a92092d08aeab659c595630c355c5a46aa6e0ca2d46aaa251421d254bc14e2251124a22ca28951e4156342b9a5e17cc38d324a54c2ed0f2aa1fc770a7152222878bb32c1aaa497e1654bc25eb29735445490f2b6174ab95528a54d1f1570aba5e22cb389d514c91112ae5248fafa1811768f93724c2b61495bd1f2a659cabaca0c2c0961057d630cb43ca283d17e29c4da92164ae88d0ba5d839b6a28a9b8b7957156264b194536627c4a87317e57464aaa1429298d4142fc3989d2922ec6489323e968a9a266b82249d8bf494c189522630c28d4949d0b030d292224b4579ae47c648990f627c558cb16e1d45ad012462943f86994e53c9d95724e41539)))))))))
(br 179
(br 117
(br 143
(k 9 30 0x564358bf11e32cc188b2aa5f46484709f1169d95558c408bf2d239c204bb29e25c58d1b2ae5444bd472b62f6b58bea724942c697a5a4185ad2f14546d5f050830a7a5d84bcbb2743f8c115e27a5389da8e46c4e50732e61825cb595726e27c5a49bac656c9ca5e55492b260a74ec2ec53986398a513908130c5d8c914a51c60ce73265ac8d99917e55c9b92d5cc58cbe92d0fe2fc4b8c32ae56c8091b28e5cc9b95f0a51ecd305d90e09e976979ce60c1d5010cca8a648a52fa5545ed572e634c5396612d2ae5658529e61ca395124a898355391631fc0655cca8a723048d0b6a7236839c774ec544810772024a8348d38fec289d08d2242ed9528e1854e4b195f2ae274ba88128e9783a8254611aa12aaa8c309a2d45cc7524a202ac9474e44e8897043244e4a5182312509a513a22451d814b44fd4f48c2943a88d93b20ca789e9122b2318bf22621c2cce70a50a71d53f0832729781fd652aa6649d86d3240f6918ce27a7248989d30e4fc7394712e62cbd96b17e4fa221b31921ec338bd976294b193b14e27c58ce7614404952be60ca383b9a629a889490a92242ae4a8c92224b45dae62d6324338891161acc18a90f618c60cb30a9554608950c351c4f89783993e69a7a24a4b5230a914e2346481f9662644a89f28e46c48d730a534c4583492e5f82ec6154d2e63052d44d0b)
(k 9 33 0x12f17eb796644ca1a4a24a2697d2e655caa95305fa86738a383d9ce4f94d42c2854112f3a44bd4f2be20c4b5010bb25a58cad87316620c5b95711e57ca69412a653cf710b4fc216aba76064a4a39ca38bf0f64fcd4a165345b9411255544e9012be525370c2a5e2ec7ba722162ec5b901161504a38d21ee1dc2b94f1864fca394e2bc4bc2ba5d92d2c623ce72be53c54873a72254a69411d24fc4b4a7a2628e42ca70bb18439c9d1374ec29d5715e11a11a1431ecc917651c4aa6e2864189d8af29c19c5718b2aaa6857aa657c284e91714b44b51316e7b85d42fd552c2614770772d454c5fa5a11ea18b78a9186204af9592c251cae951286ca84e8c20ee25ac2995102574b0a9a28e5749512d53d0148c282808e725a65892a0e0b58af29a59a6e53c8289b17e57c18cc927e5cc525431a630c42ce71960af4f53b20e44c28e809072fa574830c349491a3615f17e2544196925cc994f2ba46c9f96f29248ca693915554511))
(br 133
(br 128
(k 8 30 0x16ab99531dcbf88f2be4dc5490f14e2244f9470b333c09e5089d0a54b4bb0bb58c2cd4303b96608b1e4508a919ab985dac6166a189a17633cb695b2ba564cb9432ae51c9f95116689855cb348c26421c8996627c294bb0f68f85289513ab086785d9230cf2a52d2920c44f8a714a0fc4a8ca176514539432461d46a89912a2746912f25a614a894d27a2828994530e25261d5f2860ee8d897a8e1ae3489688e16a8f90f246584c30b31165f85089b96a30c539471295741883c8ca27c2244d2c24f48d85092e184348bf34c2fc9694627a56c66951146504879431435144f49492d35c2a53f1292926a88f90e0ee4fc529661aa204939752ca3342a46510428c4486d4a518c6697307a1b4b88690fe34cbf32c27e4a43f8ee1464a4bf0a50d6448b512922c4b85f8a32ec225430bf194a394514343c32d4916b29a4dcac8b5a7e5cca38a394d2b29184592a8f8b295f4f4e7)
(br 137
(k 7 19 0x24e091a829396f584a18f727e5cc678595414bc36ea0ab233a9d85049f65cc281d4991734bcab83a8db9767b8d309b27c65cb98d326e6bac235c3788b10e28cc28a51110a51dcb093a33c9f856102322b297329a615750ba9764484f8d71aa3686497512e09a9798b0ea2aeb0832a4e2862093f6352d05d8d32e69695519222c9d94747c30a9b8f719635c44aa21a651c6595114750d25)
(br 143
(k 7 28 0xa294e4497f2e256caa89527e1d49794927660c9e8a48bb58c4dd730d614e2948b0bb2d42ecc587b1dc608329860c62ecc90bb067976264528c94dccb864a46292c68cfafe192b885d92e254b308f10f32ca993e0c65f82248728a5249f86b12d65c9d879185414334c90c12a69e859b0625422c5d85da4687859ae62c65f831839aa64f9ce236a3830a538cb3024f97321e21e448612de2de3b8bf17f2364bc4a87716a27c50a8e2ccd3)
(br 146
(k 8 25 0x1431ee4d9230c622c358bb35e30c50ca71460a7594c69491432a69ea5a0bb2853b050a5a69834c528539765085093654c358c122414e34c618c924e54ca15cc34c3906b85398634c5994228c64971276305610bb1ae34cbf1491023047b1491a60e6548ca2ca324cf0d79932c60ce5987b35cb98a32460e430cd30d34dc30c7b94e1529d848ca913626453896a1e6789b89d99e51ca50d71372d5571373340825cd3721e57c618bf1162849392314651cc91dc05928c5d94a1d49182fd0f0f49e93b24e2cc3f89f2a610f204d70b30a327cc10a32a66684092358c26e5290e2c669840ae216634cb592319a29444aae05d2a466aaa6588d85d8a5514ae95b15d6345a8d993e30ebf8a2a5a554544545452a61ed370a197687814a4d977142a18c152450c3da7a0bf2ec45a8e30a9d86495555ce7)
(k 9 27 0x1662ec5548796d132615b528a50c21c4a8cd2de889471590632746a8a51664d860c679894b4a38e7282444a30b31466989397e196308da89d1115243b8b3282978518b6905524a28c95e424ea48d30d239c5084d2ae754ce96d16a354da9952fa5d4c289d1272ea615a928ad085084d19e1dd51088a1e2925d8a291135c50ce70b51d435d730889ae4ec9f8bf2cc39cc946c6a4cc826db51965dc9398b5545d88115224eb086d13a57cd097929a6152308d1aa28c5450f25a25a368a52fa08957c3a89b1764f85f96a3252902846d55c968c911e8899f2925986baa62fca195f15f3dc26c9f12917eb1855c8f22c2be2d5292b61d4e712932c31e67c678954a4bf894a5e56c318cb1294dd3b12f06d4a53f0691965fcb18c112a2fc23c5f92d15932c2fcc91326b89f49c25c7398719e4b49b8ad8c11d49784aa2251859529292142b098b28a252a193b27e11cc302b95f4a4968a52fe4ec3b9a651c18330cb19ae2aeb995317e1cea18a327624e65832cb32e69b9470c316a6993f46c564518b319e30c4b53b30658c699a71ce54cc38f71274fca29475553d)))))
(br 115
(k 9 28 0x30c2e6292d98e928e27c4189d2eca384e8c64a41963d9121d25249491665d630b1976a984189c93e53d830c90ea3a4c305d8c92d6ed99e1969f8f747ca189b1469d9112ae5049687f15b13924a3dc4e47b13922cb309b50c164bf0cf51c33d291062544485f8a194a26c9d9832c65b4a692d2823541029b93b28258ca6aea082549760a12ed0f0409ee494679d21761829b8ab99e3a42643d30a1a41d571152255550baa6e504c38fe2865f4aa9852745bca885d96658cbc91129a274a0a9e16650cc309294a28c4e9872ae20c8788f15b3a43f93f182254cb0614b31941aa4e8a52ec4b48916b65c30e97a9e62c9d84a8a93a4275830bb2fc2dc528a115253ca99968fa461493a4659112ae4ec51d432c65345793f11e15b0be2d4828c32eca197727e2bc50c9d1a358c56c7527613a4789d9969e891945222534d49732c21dc9f92f1968789d89e883276152be9023042765d96e5ac8893f05f51cc182ec830a216a32986176648bf14a8f82749b1952fa5dca699b30651ca30be50c5793f2be4945f8cb0fe4449185da3e9ba360a52fa9c966154ae8af1922c25194f07517e1b52d0995544087f08122422ca10a30ad8ee599521942cc5492a14f28d2902f1ee5a85999e2c20ee599861525745d4a51aa4e4d0976919470d64f501)
(br 136
(k 5 21 0x1129d8b32a226cab8bf0f629c8d93f29254ca188da5232ca792712a2749e8d7)
(br 123
(k 8 29 0x2ec2a44d5546a8b511a30452895192898a74ec34d410548a54b46f11356c44d252ba0bb14e15c37a76276898ee2821f85d92928c24a8994219e4a4b305b8a71369da0a26e9f94720e43c5783d89c8898bbae25d87b1d229c3489b27e9694726e1522945a83496e20c4593f07728c539a12be9d84a89baae94834c7741c56c5dc4d4940c64687f09b1a48095720e2542ecb70bb54ca10398f64ecb198b1062724ed5f07b15c8990716e4fd1f01ed012ccaa9731394944189b99228256d2d2762dc4ed0715d43c8289ca3e51caf48c1421421a8d52ba4ec2cc8d2ae0f628caf07b34c30a46594a4a8604f4449a68f9134ecbf993306584a09572d65dc6789b1131a6968bb913494a38bf11317e5249ea8627644d5307e4fc878a320e2bc9f)
(k 9 34 0x1390ae90143cd32921a64a45299e0d234d130838509a630c578bf4bc6b030c50a724a4a491f41c9d0c91aa4a45788d4e44e94f14a9189b146284608bf0d6224b292d2925148b054ca7a029490f25e8d8898a99232262bcae89734c5094913aa381924e89c94d14a2a5012de0d54a47b13e26c2d294a8a55c1ad4941c41ce926e494a392d226a184bc968d329e4949b8a92ae9489f28e44cd710726e24611269a5221c6b996302594ab94923e33cb595524a9e82e65949f92705727a1accb4044d830d012da57cd593d2fa324b58b516e4bcb29450d69482bd0134d0726e15e6786ba5a51ca4a8219e82860c6a94d292619652b60868f88faaa12aab92517b037b06b19272ae11f60c7b24a56c47d2332cb88619920b51021aca086f2b22345198623c6487d16e27c528a9112678e90830d32d4548a111628c65a2646ca3a7624647c4bc678838a115e20e65a4627cd31864dca38839364fc938949ae2468d897a7a4147f11f06a99e35c7723626c4e9661454044f95529e4dc12f5350f0a38de46c9b92d2851325247c9e93b1965d84c84d99e47ca196528a5249b89f17630ca7))))))
(br 159
(br 117
(k 9 37 0x13e4bca3888a4612520e7b90b29209944d2f1aa4dc42c8394f26e1cd295744a51b17f1495551f13a17e47cb69430ca51c9b92313242caa94116f23e5049da8a1268d84093a41441d2f11f4441cd1324a648528858a515d594d28410ae2745a92325e2fc739430da948b31962bc2651f2265242851b40412c509472b22fc748b2b52414aa82fd0148c4049196e16e50c5f93e13e47d7d14144c4f4949494bc23e839532364bc59a761ee1928fa4a5492d2da538c316e57ca88b32c22bc739a914232c80823e285233dc618e7196c298329e50c48cb52aa56c11a529552fcb283ba761433dc9d88fab2555072922462a4ad8e716a3244f8c32a62b694a4a20247c41ca13a43dcac96517e2a694a5a12941c8f96b1ce264c59491d2bf891a8215748cb09491d2a387b8b71a523e808cb25a12ae6862cd551c5a86d08d4943589f1231aa4948f8ea41cb2a2626e73454d07316524aa9134f424a7ba0a2e62d69e95328653c9d92d12344caf90544430a899234bd39)
(br 133
(k 9 26 0x44888a6e8f8792222a4968608ea584ae89b15748c40451992ac864a3623e23ea4a0a3064a8aca860a0b166599a23e20269cb69552864dd8b1825f8595270c947c8d8b2a925353d0c59961435649e9b324e4144b4a496f58d1f0e624e51843865a4e17c398b514e24d3714922c6189b0ae2649f0b34a45e52f1510a12ca4bcaa8c94f491864a5a55ca0824696b166cc649372ae47cc78410ae4bc4a8b52ca2650144c50c32e594cb404aa9372fa44424eaa8b51d445880ab64144052314326e8d891ae22ae64866a1e4ec978c357c4f42ae9499262c2a513276554a48c5a464bcf70294bf1661a4608cd8a12521dd450ea1662fd652c226eaf9922d4449491532c64a45fd371421cc9f06d17e57c5a8a91322849d9292c623e2f95613e4a44f4c92764d858d1f25a554ad94104fa4e9b8b32ae4a48d92332c17e4f9632462cc64ae218b49caa93729a2ca948a128647c26d450a94b424e518932a658cab8a12869ea0211f2924b5591ee6a4828a32c2879ce23e24cbf95528a19cab92d14646ca093b25e48c6188f14e44d47)
(k 9 30 0x54d0121e33c9ea365645f85599609304aa3e574c594d2a2c1a0e26c92a763a49b874a8220e9794720a4449689486193d46c9688722224c9287f20a51cd710715715541d4111f24cbb8c312f5449690524a0a9055d2f1264e95641cad9ae404528a313632cae8b74f48784999e1329da2612d54c978c9196444b306d27229ea495f2363243a96d20a19a6194714626c32c56c47cc946d3d12955c2fc7f09d16674941074a366784a5432824f5370ada7a50d2f2027385554125a8096b3225844055925e3345ed292de3a44045fa9e1d2928c5a861fc61850a3e1469d90f15514a4dc9292919a4e4cb39c4951311351c51d1b15657d2312f27602da7618666a0e6ec449a929e5ccbd88b1564f45fa3e5dc9b92d20a5048890128e33c5992329c1574e4a898328217c478c116a1569286f4ec4b4cf1a551c2769692516a2d9af21e4f45f9371661663168f8a310124a26e29c5988924ac59560b99894e4ab2de514a1ad60a1192c595516a514a39254b4514469410933549b2ae1564dcab86aa3e26ea08b520a51455cbba4a166a193224a17ea184ca6e47c4948091f26e368cd39c24a1aa9b85f2a628573286af8aa91f252514929572be29d3b48c55d0725e524f7)))
(br 169
(br 131
(k 8 31 0x49c106a48d528a26c3e8891525ac5b8a51926785cd490812d43b84b1922945b93915280851a362c66595715f4f43f8405271862ad4110f11269820d1f3dc4e5371d62263a4272aa94f28450433cab1a6154409ee202a1867a5e1ee5049794f2a258c4ea8a32c8fa4614646c48d1f1db4ed250a88c915e43cb18b533c4595f37263cd69bb1a664cb19451ee1ecc5a7255c55c9b08b2b62aca124a918cb12546c8f8971d6594a493d030d6347c648a4a1e0f6928eb26e3dd3b24c146a293911f246a191b11b11b28c8795d29e4dd8313732ca08615434f4504b59ee27a3068d8af26e4e4919590c143c43cd519e21e528399392d4d311f0d734c9c8af21e4dc3ba5e0a3284978f719e494478ab0f655ca1a762ae4f4a189b8933dc15ecc8d33061ecb69374bc6591b064a865fd3b3ad29)
(br 123
(k 9 30 0xd3176a49d22543a5450bb22c529831822bc62c3a4831a608c4f46b3065ba764146492d2d68f830aa488925a2946493d252574ab9394ed432c250412f2ec9e85da3e55c4aa7630457a6e16a6b89786b1710bb4bcaa8c930665cb995b2826ecc996127255c96a76558530548949493165da6e51cad8c1156858a2869a5250c6b92f1562dc5794611f4a435d2f1d24e4b308f0ea27a1ec5b8ab2ca514a096127650d3911227c5d8572be7586a8eb23e1d659a0217114f5d4caa822046696f21e087aca969550c25bc669393a41fd0b0a95b45d4d08990da53c878cd27228d370bba825953d2c616f4b5572a2254ae94744c29a554ba96d17639c409bb1575053710650ca289b8ca0ee286c29d20a51661dd85316142558af2c6112948559a62a29793747c202969553225e4a896d26e50450a2626e2bd05073a6e564a88d32da604a1929574a382bac793913955cdf9634dc63d1310627287896a86272afac20ab2aa8f85da8624c5188f2b65dc334af03b9572ac5da6e31e7590b0a0a5a11e5e4749574e5135cd23)
(br 115
(k 9 35 0x4bcbb09d20208e5d94f3a43c8a799a254514929464d8518a665ca087f15e1864784049b17c4952948c335491251ac2ec5791655c8893d06b05da7a282a392356c41474a4a8d826c2ece9252918ee1362bcab15b4ec28a918a7a5e5fc3595f29227c8293b27256ceb0e914317680a4e17615d504968a94049e99604e8a52ae23cc5a462bc9b27a19a618b515649c9d99e07499e929292ca544a686b13a254a0897891ab65044a9292fe515012922c69d9052223ac9e96615d2721b32cccf15b50456d4f09b2bc1d6368af4a465a4625e8894915627c9693d2769b85052724a12555c4f52919a48c51a862ae4953b14322249d470aca4e5d4969110b54944a492a7a32e4f4c289b306aa8ac9d62b29184f99a2f65d9474dc26c26d2543c4f4ab8c12b6634a489ba8e4ecc196d29a504549712c651487a0a27a55c6592746d0b10b2de46ca68a1a4e51c50d73137414a28c2a524b45ec2ed1b4f40a489e8db0a9786146513758cc597b16e4b420d2f1515ac619472b65cc45a460ca3349493d25ea7849c892c65a4a6892a52444a394525a0a92ed4f08d12a5988894725a5142cc951ac28a4dca38b729eac8cd1dc50cc30515632ed2f1854145149499724a8d8524cd2b24dc9694720a166978460c34949492f14548c889555cd9927618613a4ec8321e3245cc9319e40443c404cb42c4b4b98fa2c65089789e996598b193b23651c8791253d830b5a164b4978b712e2a442cbb02ed3d2865c45f46c4f480996246554b492d2e66198b1290bb4f4969371522cd6314927aac83050b25e1cc9188d90612ac283a9aa404aa8c5ae6448a1897a6e4a59312925a8789692f1164149493d12e2deada9eb682a4bb04e9063b8751264b4449bb26e1429289f0931634dd3d08324a8782accb0a6634b8840b1e43cb58934144f547050a8a4944a94711eb9858ccb53c48d013a51f)
(br 117
(k 7 30 0x2fe26e929692ba534a89452725044dd572025bca78b79392aa50ca289bb024b5232be27a51c4f42b29e976534a197115b6146a9474b4ae9454bd2f1765f4b495535663cb099715216cae951302414499252e653ca29412de598494c294f2e626485a26514afaca2162cc9ea5211257949276038a5e9e86b52f2e24e97530a24cb989ea9e55448d391662645796129a57c9d949252888a3897a7a4a4afa360bb48ccb)
(br 167
(k 6 27 0x4b4928b7564ba9432460f68f91b0ae1844b8a943c246879d233443d050b728c3f89d24e2ec8894125e4f4598cb)
(br 133
(k 9 28 0xcb49444c40561504af97925203b87533d2d2ba544a095f13d4a414d9f1264441464a4cf13224cc58a129a5048899f2a25758717f12a698ae92d24e55d2517319691a6e1965bd6309f50cb885d4cb1523044dd050f2264226558c12be48c6a85594a10e5d88b132448b507d5cc2226599a32e5086692a2ae559964443888f11624c398b1976304258973261528d89516a1653d13d1d4614c903f9372ec4c8918ea284558c912a5985a84f8ca294d308f07b58c898730cf404d38cd2d646c4b8404cf316ab8950d364cb79271dd1f09295d222bf867a5248ca495526c15d34c808b5a3eac98317624a828cd2c2284a1a1e2baa382ac55cc19513266bc312ababe58c59a7a16a69851557176604949692a21aca6ae68f9012ba2c22a25d44487f2025743255f2aa2aa889294f44d9874dc1254b53d2524789e8cb16624cc892d2d24dcc3a8624ab794108f8a94f425d5928e504a188f159574b792a10e154a396f0a92de8f8750a12d423e5aa221124a84a8873049f0930d21e43b8a130612a2ed1f43c1124a94149c0dba3eb99a53221ac6990130e21cbba7a8d85653d1a661cb99772ae5844d95d2be3044946098713a9b88f13e5bc3052721e5050509b8548952025953d30a584c7aae2ecbb85854d49cbe89eac60572ea9eaa20564789ea8e5744f52512d5bc27a96a862eaa098744cd7)
(k 8 38 0x24e13d204369992e22544f547192594659932de50c938d529229466a3e1129d95b28a4e49289d13d17625cbd98709d55cb99692ba56c4790f146898c117f2cc55cc308fa7aa396135c8d8a51522bcaf9492765149c92741480855a822829682ac518b325a514928d335c9394915b1ec2025150f24a55c9b8b323e2958515e2dc20a9e87723e2263a925166514a4986226176c287b24e404a28af29232835d852e6a187f276978b58d715924c4e91f0a62ec6693b4a424c5796b25e46ca392948c2764bc51849897a5a25a9d8c30bb194b6a261123d88b0b534c44c56d2358444d1b43ccb93d11e2cccf0494cf17644d5b08da92494b093935cb792d31655452457a6e44425a34c6188f14287a762cc2026ba8650414533d2d0fe62c5093715e4a48d89d2822cc8894348ccb93d2ae32c9b)))))))
(br 174
(br 141
(k 9 34 0x202515232524dcad95111a23c524990aa284b28750af2be519451d22029e8c15050724a5c4282948d73248291127627aa392f12543c598a5051c978ada8217ed19934dc9d90f39c4bc831862ea91852a4e5945982fd372bea192911e2be43c33529246284658a927692828505276114a093d28a748508ab1868990129e5d82dd0728653c529470bf2529197f1d244ca497120a35c889252764bc609a610728c2a44792609b4dce70ea404458a4826d3739c8093d2225d8739d208d26caf15b20e55864a9e30c41d1305794a698b333c4f44f48393b11e2ccafa524bcb89d612f4f45cc9199e2fc4145cd3d3064ece70c958c26e5f92f2ca444bf9a324e4ec6195751c6997121e09196d1465ed9b1563045997f2ae34d3732c34c5f94d28e2ac6a98328a26e2ed2f18623cb191121e6b82e6a09870f65b4b19575d4d095b30a5a4919112e2534b28d528a644c195f50c4dc3ad4319e35c65929123514a893b10f34c5086b8bb1929e8af94755c33c264bf21e32ccd4942845489eb2260c669234050b)
(br 136
(k 5 21 0x67973166414539a7332176949692fa62caf85cc89a5e6b8e72c232ca794d2aa5249390f)
(br 145
(br 146
(k 8 22 0x15921e58c5093914f26e2248799a2cca38eb4a4ba9432b63343f94553c5f8ab11e43c4d8519422a4af8a72ecc889ba0a28e43cd31472a253ca296321e2bcab8d320e97913065a861769b8c92c63ac165471425cc5bcacaae5445395f0a134c2fd292264bd0b16f15e1392bc539550f63a85787a2723385094757c23c7395f07a4184da5e2fc1d4579290ce28c3b98214a2cc20d435c414a468b316e2fc4c8c108a1ec97ac61425cc1bc892c226c5f88f2ec39c498a12a22bc4a5393344dc0d5392864ecb898d1125540a8bb0590948284688a548a18519af16e44c119775cc50ce743cf71571370534e4f725e2aea394f14e43c2bcaba0e44c9d89d9a630ccf)
(k 9 28 0x32439d470eb51ce712a6b45395950451cd315144d371062e629d2f24e57c5785da7214139c5b8ab1a64e4898af33c51417673873a8a6796124e29c41966113504a288324e5555b13702ad414dd551375e45e5452ee57c42c554a391e63451d7955c326bca5e0d2604a2ab628a51d3b0c9176134578a8a726342729baf220d9d0585375d48295f0bb6542694530a28a554af89916e448c9053a5e2bc6994620ca10a894520a9c9810952c2514ada825c42ea4e537554c68832cc554a295f2c220cbb93b11260439c3e98151d8b3dc8785549ca6e55c4190f32c3dc584a28890f71465ac9d95b2f62fc5d9735053721e49d4315b02346497d19a295393dca3a6e50487961286a681e9730da50c938cf35a3ac659591730e70952853728656c44d5519d18434a821ced287b8616545558507158417e6a8921423c84a912204504508a08d25482261145f9555045d88130a224679ee32ccd09515433c2a9928082023ac2fd393542a87b947294294bb1661ee3a8c10af3253710127622c5d8571062244d95f284404b699a1aa8598304aa022ec6493927633c698a556c879454a42023a9992fa2ea28c28c559ee44c5bc5797e15e2e67b9b9544324354af4ec5cd2f0f72ea67a826142a2504a18151426d5392940d2285413525c4b190f1921349d97930aa6856c9c9ee30c9da8a0cd23cbc8751421a6ca8d50f750424d454a420c14aa09925e4255010d557c879436044e45295f1aa43caa93b182504a2996838255011a643c39d4724e4ec5099119a312978b33165d4aa90528644d4f))
(br 128
(k 6 24 0x2522cccb16e50c7512939cad8bb1a1524a39421146689495220e4a4d529e1292ea9e8d5292216a08bb20e58ca39434dc42d0f2a2126a6883a7212a698f71371ee75945)
(br 147
(k 7 25 0x2ed3d2ca4e46a9550ea2542f8892be2bc4f88f1969d94721e2fc3f92914e13e1961d467a7a56c4ecc921e0a114e55d3d2b65a4598bf35c1ce6490f1425fcb58cb08794eb98599ae6645cd574dc27a6ba5e1aea383b8539611829e9860c59372e6aba7a898878d75345a45953d2c651c73895165674a49752aaa0a1653c0a74f4b298b21e324948894ec33cab3065e4b787f41c39c51d3d12a354ca94d20e5542554126e44d43)
(k 9 27 0x5093b1574ecd755c829af4f44dc42d5b1652269e96d50444d511795352f0d729c0d74a53d1134dc7589b106699450d74e4b08bf05f89f1764ed37192594a28a331a58c6692615f0a142c368509ae9b8b719eb98b9b022feb2852a7626ea38571069498b2b67b89b95e13919257c4ed372e22764dd6312f6bceb1461926184bd2934c6798b1ae8381a69488598b2ea584a6b0a41d3b2ca30c9c91343c34c8797f0ae2bc4193928260c565070ea55cb294517e3accb0d31d62fc3a9472a24f54307b92f33a33ca6ac632c8790f19228c978b713e55c668cb07d41d292ca1d4ba99129a4f53b31635c8294353c216529512f2634a396519a56c61a9205da6e7b89ba8e60cad8c321e7384a85da2674955014289976829811574dc4bd732922bc538c313941caa95f19e17d29c678892aa3a4b793728e2ec75814eb197113651d9d1d255c29cd30bb44c1148327227258d07089b1aaa8294bb1d26689b95e7b8b34ec4dccb0eb25e5e4a498f2ae2fca79712ca4f4af89b9a65445595518632d43082a26878829ae12f50c9d8c1166324659ce1ee28a57cb992628cbf8279ce5444153d25220a9d86b93d2cc3b89e9792a2624bb873a86286a38a31472849495f21e14355c9e8bf1762ccd72769b89da262920d66b9431572c67b8c117e28d2f0b304d8739666490f1162ec9e9631dccf1630d72aaab9960f72fc325570b312632c449434dc28c5fa1e1761ce4ecb2957324b190f1dc43d2f0b3304234d71ec3dc4dc751663246b89f13743c35d631862be43cbf92f0c628c5f93751c3ad4329c0fe0b251c75a6e554a709335c5cd131661ae6584997e1dcd342d25))))))
(br 141
(k 8 24 0x80a7a758aba5e3a4c19472c69b8c31065c42d25f53b21641442d370548b33ad2f47c42c9791f43c4dccd0af9471763a487a5ead87585153c1325997e26ea183ad0549458d2710f26e504c38cd24e26e4ec8092757c57cab30655ca788316e6589391113a24c65c2944b8a94f42ad2715e33c5196111e26c26d5b1632fc2fd4351c19e8f8672ae504b899a196878a193d17e5ccc1a1616351cce83e86b57c5e573142126749650cf49c9789790617ead893a4a30c514af92750c4bc92a1e2763a4618b290b07751cb59bd4f45284f43724c35844a86093294bf25e8f97673851c618c142c4150f10b33c978b534c49c18643d0126e27a93a5e136c189e8fe32c4f51113d26e1acad9760b34dd0514624e4445197e28251d431d22bca784493d32e61cbd9812ae4dc4196313d1845f94528626e5489ba4e5f4a7a3e21e929ae10f33ca195f29a5c466874aca5e4ad8878cd3068f8bf24a35d07)
(br 117
(k 8 27 0x5142fe565432fa4149e93b1254bcafa1641ca793912a3a4a689d2024dc5942ecc32fe534928950bb5145285707b9767385ac52a7a12c9f0e767c27a73a6e2e24b83b9aa1eeaa93912d26e354ab9252e2594a7a8e2fc4385ac5f97667cb694f2f65149d89f0bfa861695956b2ae13eb894f204544b4b1e286ac86a966151202a1a6e306a389ba7234c2cab4ab6978204a39ab0aa5fcc28951aa2d6d0a5e494549572b25149c963126cc8358b29d2564ab94d2d62945988717ebe816f081595634f55f186354b49750894bc4e59917e5545a5432765f5110632fc5497622c4e8a10be1accb95714e1dc809a90bb2cc4a8808e612a2ec9301945d24d3d16360c27c4b9a627a2fc9d9830d64bcaa8951a63385453d166284b787709527a4b44c93b28eb494524a354aa97d30c21c4a89bb523aa168f941)
(br 133
(k 9 29 0x2d51120226e12a554b349ca88a097e51449d2d08f21c202b999e25e9d821e554c599f4dc9d96549c43d2f28a5185997d2a2514a095713622d5b04f8bf2be68cada4e5cccb0889752ee4ecaf9412aa564aba6ea18d098f12f564be9ee21e29ca08d7276444b992f51c51c96ac62ea50c9306b96326e176aca4e5041ae23d275ec731ce5b4c197933e68cb486bac6af8b193e544b585841d55c9d8f712751c31655cba89f14a51c5f8a349d2f1265153d0730b7a5e878cb30265cc19453165acaf86112e4ecb19412ae2fe9e95b34c16b2852f0ad91e9e8670d73544bd4316624c888c127628c35cd330c545050cb011a7ba86b98cb0d49e9591472fc5bcb0ab627a6b8878938d32d44bcc1166146a18a191a1a65289e86a1969d8618ce12e1cd7314712f43c610a515950cb98a12eda10938362eab28ea24ebe82b2969963dca293d17e2ec2c65d4bb94728c3dc5191aa18cf0a15fc698a18d34bc618b30a1a5e3424f5472ca5f4d713c1464f4a117e4ed0549435c9d93713a354d28a916a554a289308916f50c4ed93254b18b31864145152512f4b40c31dd2f1a65f4aa8ac92f2545a50f0771a682843ac60c219634c4fa0a6ac5d51125e60c27ccf4ec35d2d6144b459a4e20a564b58e725a5a4308670ea4dc35c9312e2ae2a54716b0a50ea644928b510eab97560435c62d9326e5d835a4e19630da70d72cd3d09314d67c4590f25a51c35cd312d58c126a2a0a28a64c9ba7a4bc67d272fd1f)
(k 9 33 0xc302ca9da1e514529392ec93a5e55cbc95129e60c26d0117335c0a150c67a1e1ac618d70ee6045289734c9e887a0a24c5f80f67b8604d367c64cd519a3569786b27219a49c9f1934147389707730c34d834ecab8748a52b256c978bb20a4e473a9e0449ee294669762844a95920a544d79990a65b4ab9830eeb5873a7a06b24ccf1ae2fd1f08f89312719e9795f05655520235d1f2f6ad9571a6618bf12f28c4d867a4a3dc9e93741c13b10141c4fa3e4e43384b0de1fc41ccf1394948298634c4d8bf0c335c4e44d9073dcab9560579ce6193b11e2dc4387726e4f4498ab19e414ad833d3b1ce8f95717e35d470e9276a0850ca3a4e43c5d9451564dc1128295f28a63cd09930ea3044aa7a55450d370d49025388b14a0ca499831a64e4106514f71dca383b88943d3b0c333c83a3e2fca78d758c494b987d152284538891ee22c498d717e294559414b4306286738c289f5bc34d512722ecb980c14f4449ce0fa5589eb861d43589314e8f9072725dca08d51365ccd396158c10273a6e1dc51a7613d1d29d99f14664cc79072fa5cc3f8a749c808d725a65819673a3e4ed1101c527a8297314224e979611d223e6797613a6189b29e5449ca76276b88b711f5547b95712673941127404968d71a6444b3)))))))))
(br 149
(br 123
(br 89
(k 9 37 0x1fc9554d1f0c25b8c10815f4258a729e26c439250735ac2047734cc185b93a16e498559162a4518b50ad32454c648c135c25432aa996b1568f92516a1023b8a133453c4f9760952ac8f84513e2d4418548ae5f85289528a2d4324eb2bd292920304c91462d4284d305b1a6c7877594b6a522caa483ad1f13a16c3b9490f611f2945689d2ec324c127e28d450c91ae5780da62d87336949495ac4a5250a11023253709eaba6d43696b07227425a825cc33408c4f8d747ca089d1521dc6495612a14e5287d0c22642ad251653345154928226c54ceb1523245189d17312a6096e979550698a4a5e8f8af14a1ae4e89311f5acae89795633424cbf08f94513ab28752ba62cbe8a12dcb0937272505050c91562fc284b749c2fd2d15514a595130398a311f1ec24a52181126579611222d4aa8772b652c9f98f23e2645712911f08a2bd452ec514aa93f2a2504ab0c111f334b71292025445192f1269b8685452042965f91f2a24dc5544a4cd4e49f8b502b926578b6a5eab8514aa8671525d8514bb0da2ac5a8955448094217e5152d0929425f4b69710ca1569690512a204aa9291772aa8f8948a891a28c528995145f94307f504d3157275230d30569a63b84f9765cc918524968ca5f84f8bf2ac2accd05fade53c558714a44b4a2a7e4bc26e668a90f22544888b1462d42799b09f61c4c94f10621c20414c2ec4aad64f8949734bc2642f12f13c519a6176294b992d32434cab06695d34c338ab1221ec519271523f85d92648c9f94227453c4e982026e9794a25eb996507a55422d7d2841444d0814b4a79a62446086107712c29cb507248c2793f13a324498a955d0b)
(br 84
(br 117
(k 6 19 0xb0850853614a0957325414bcbe893266192c595359460a522544fc5cca1a526a89ca3e1414a44a4a54f41066a9371025a85f8c15544ed4905baca4f4409370fe55cb78bf44c8285788d17e4dd25)
(br 93
(k 9 23 0x7d2ca28c4d98f11491855a6e5f92f16324c4f8b708329451c2b13715c2ac5b85e17e4b494a1621c4155306513d414ae90b32a40420ca52462ba52c4185387e4e42085d15d53c53d7d05d4f4575474a45b52d04d26ea099210b2fc5ad2528621c5b8932a6a48928e91424b4285050572145290220a0f614242929102b28a727a292604ce96d2e25842683508a53c499413041159525a10a5293a1561565784299253c62c9d1414f42150b10524a15827c8554c2bc5f93925a4f44e51f21e15ca790620a42c9d8871262dc9b89d52440aaa25a5a85ac9795610f24ea49952aa51ca595d2045cd1f085234525251254a41944295e0aea1e4950b296292a398b15647c57892a52499ae10611f20c9190b2522aaa989da8251cae9376d497817a8627c2725049395d28e4dc94b6a5785182f26c6d44d8931026b8409122862a68fa9227214e4e8a986f5244488713b29e858d71654bc35c91a82083594d0a522162b8a79291164d8c60aaa76968c8a52c5829e9d8af20cc58858ae2dc47c8913627cd08d759cd5)
(k 8 30 0x204524d5252284ad8d701a43688520c20caf1121bc9f9131d25b8c90fe1941292148299254c9286f0622444489514a28c468fa27c59449caf0af50474844a3e28c4191306111f2bd23057a4a4dd4912324a9685194723e5542bd4127a4b4c92fc1925f90511a2044a9371061fc325231572241795310e4ec6a89d1dc0b715c2146b0d227c2192d27a648cd13a5089496a5580b74a491992654c68af19a2d4448b2aba4f4a49250ee55a5e26e0deb2a4e1ec458e92e2504b19130a3294918d71924a4979562046a95716a2b45093b10e3350b03e95527621c5189f1253a4ab23e2746a913216134568951ae6082244fcd52dc8f84a99a16e2f94f0fe1bc5789f16a23e418559921942dcad26e1928585b9421dc930858850bf2bcab09a156968b519a50c62c85a462165188725e24c4bcd50d52044f51313a2b43b8a12764d89286a96e4ec4a9050bf1944e8b519a2bca7)))
(br 79
(k 9 31 0xab815cab9565f8d503992629c6a9552ee2acc105fa16275490ab10b2fd2d0a48a342c5596a47c508b71490c925a5044a9492a2284448a32ad5305a95697828d0f12620d3b050992578204c128a4e4a895d2e29d9630e6054489651362d4a5821416cc1204cd15628e5f8b725ac58668504979126a9050c143c305251222ca354b516326c5f860a16a48518571712fc4894a06b0572fd8b09d1023b9921431434ed4929c0c151c3b8b710a27452912578a092d44c19ac594926e1cc378b71562bc1ac1ac14914c850c64145287b1dccd16ea9866b060671dc9314144ca12ec62c2526498313a578bea4a1dcb193309554c198a9a9618212c5295525a4f4a09251025a8648949825b8649461aa8989494e2525f9053ac4f43b852ad24043285f5490814f4ca8aea5226e9287d12914ab2840a0a668428a51c41021dc3897644c8f9052a61b49985f10612c5291a14a4889e86d0d24e4951ae149204a70832642024a45d91f334ab28228c6144dd2d1462faa89432da554146c7a7a30ab594726666454525045254a08409325c423ea989ba1652c9e925282a4894894a8e554cc92512a5c4a0ac210b524b58952acb510116929432a8a0b547c2d5292265ac518a48fa2ac828951126a84ccab1763542d52920a2344a85d94a5743993928a378a38338ca414a195723e5dc668d52525f8398399024dc3b9332ba52c9e9672aa2de6b94108144c1cd2516509335d290593544f4ab14509527a414b289488a409b305e1c49994b14324caaa3e6084bc9d8b6316949332a627a4194b2ce2243e82049490619a29d3b05263c299392c223ebbac61aa5f96b25a2baa094724a0fa2b8b490f31e4b4ca8a32fe4ccb394b12954c9288f87d4bc63c2f2d651c5fb4a31e4ed132dcd3)
(br 74
(k 8 33 0x4a44990f24e252758591069fa7eaa95328e4bcce89fa825fc29d8f10259ca786f24e51854d2324e544a082c9d65789195521ea280fa30b228f89499a23ea48654ab25e9e8668a32944f49913d2d4b70fe1dc27648cb719a49c3287322624ea094930425244cb72464e45298928a414468a32b4508558554d50d62da8f8a995a264668528f214e554418931161e4690fe2524bc8112f4f4b712921c4a477056a8a574aa93d3025c4c109e81e5086a8b896e555490451574bc6a971292a381f50f23e304528694142da94849b2a48cb512f1425254106f234d315315e28c559ae16a4f4a08d729227434cd528a26c51a16014655ad62dc6694b2c6294428594a4aa90524eb99670d355ca18eb0348fa2d4828a1aae55450d45137504554450ab2865782bc80a724a45b86959d231291ec3050b14324e1a4538911a61945787b16a3343994516e5ac87a9228a52c469553065c43553920a5248093d47cbf)
(k 9 28 0x833343e8b524626c378a2a1e47c3f9770731ac6a9410d553c2947d0ad24c348569561aa115132dc3345f17f21e2347713615a0b65a94e16a3885a92921cd30569569f89f84ed4f34ceb09c86b1365c4539492dc9d0eb2bc15a7583f8fa47c3885f14a1dc328ab14e284c9023e509925ac3089d09e5243387d15a1bcab10217ca58a70fe21c9f94f21e26c699ae12d2d453ccd24e274399451364fc6aa1611a1ec324a395624c408672960ad47cb70de0e26b85790e106a788f8b711f114a08571ae21cd30a796e2a66b93a1a68584184d9a652cb98ab2466a821c5716e0eec58449aa2a6224568911235144995e15e419252922866b859ca496154c9194302b1bc50ca716a2944d83f10e4ecbf85256b34c6a88342d0f2ec0af2e26a95127a4e4929492825f4899322b42165186d2824a46b87d1aa07128c992ac5389b0921cc11a42ca18590e2568234a72fe22455a8a26c6a97608d23e524b29410c626d4512328cd316e28a758b2855316414228790b23164c8ad0ab3245b89b2c2224cd09309942c939492c21aa5b93d2d4bf)))))
(br 117
(br 131
(k 7 21 0x28227a14228c4198632c529914a46496711f2029785b89f3a44a4d30b503ea52458c926e5f8979aa554a584f92f4944a45793b16e54c499551495044e8539aa2524f4a099623e5a8658bf23e4f459d1b24a554c92a4b725e63c2dd3914a574295472ae23e9d9b50ea234b885092f654a489d96f2522744bd952722a452a8a2da304698bf29259d730c3354a59552542caa08d514651c4095712a4945a8c11a62fd13)
(k 9 28 0xa9094a5e13a9e96e1d4a88889862444d8a30b73540a59235bcae96e2a52f2544bcb506b2244149316729c29d3708a2d4a98d528a70cc783d24a27625e59a522643492d15e5b8c30e256cc104f49192f25a525372dcd315514b4a4cb0d504bd291ac9293d15a5b8670d521c48c5b8813044983fa261825392d29210e888cb1865d88b14305ba6e21ca188319294835a022ca4a51b1671574a4919112869789b9252265cc6597605b925296254a89374a52f23655c969661666197e0578338d61f4888888d32249d9574bcbea5259c59c730a927420cd510214606b28d8b2ce2fc54c330e63a4aa8a118632c598c58851961f5011a65b897a2629c4993e05499327e52c96a824e4d6881116524c197112a27cb724a234b28a722227e949531869986595f0f61a60cb182948a515a9e859a9612a4ec4f4a593e4b4a28a9274be85154b63c1454f53b1742d94e1a61ad2f12925e59ca58831161ec4989d9965f467094a96524cc9831834bcbe84f9523254714308893a2d4568bb31e5f42e86f30c459931921066586094725e2d452b061864984f9522522ecbe8930de444bb966438c19291295449688b48c2aa9d95f14559c88860894992978a2a8e2529185d9aa19230c4bca92e64b44590a5f4af069a5e13c9ea3614730c5d8a914a57c5a92323632ce9021ca51921dc949234bc5a9a914529c3124fabe5f4514a9053a8a654969710922d4b494927a554b291122c152a29512ca5c4a4a8e59c20c1a64a9470fe4052f46c1fc9188525229cc32fd1f))
(br 107
(br 133
(br 105
(k 8 19 0xb31164a49284fa262ae19c9525e25e5584a94e224584930614142ac4f89325a214a494524a2924f4c09252821850532c24c8297647cb794f2cca092f1254a4a28318ba24ca38c31452b430c5995607927c8506194e1025992a5082cd371492524f4b297d2263a49f18614e558459762aea996a25e2e24a44a8995acbf094a3e5741ccb31964b42cd6f222166a984a8b30ac32c4f16a2645153712d20a524a39412ca29c6108709e2545685396a4145f93e19347c408cb2664dcbe859976174a3911194c1)
(k 9 28 0xde4e97d2a64dc1e4c916a1cc6086b2522ac2d84589395a1332a42e95629c22c6b14759c4f49f12912727c7928609f32c6092aaf84cd2d252504a295128e524a1ade266a7849ccb29e54ca29470b62b44589e94516a57c4f9827491f10e2c25045588529e30c92a0a02b24e4a47f1451262ac8b2fc2825247494329e29d5f10e0815a449d3330a64c499af2865149493e2fc8fac64bc15a6196524e2fc2fca90952d459d552ba16aa8854a4a0a92fd2d04095213c6a9830f2152539960952d5110ad16a5082a4bf25e64a1e17318c4f443c871bc938e90f64dc22caf9564cc28a748514a915547d3d15513c59c5490e1713a5332043a447d635f41ec49c2e91f18cbf0e924e24e5f874a3e24e9e887a66138684b4a1e3046a92527a504ae92741449cca87207310a32c4ccb19d2548430815f46a8bf20a21c3d818d2f20a298ee1333a4b492712767c8291f27a4bcbda8e50cb596131a5085716a59d6928e4595d24a4a4a093730e544968ab27a58c5ad6f26623e59d93196a98568c114254d110a91021fc6587b44c142379290ee26c5586730c544828a4aba21e2a54514958c4954f0a921c3b8a99a14cc8892d25250461cb78d551c5a4188650fe61c929333129e8328d50ba9b89ba262fc9310525e2925ccb08a92ba32ca088d06e4a4c39532aa26c49a6e4b43f8470979455ccbe9552823543f953126494a892910e5ac6858729e10512632c6f29e49494a6e62c4bc4f25a44d6f09bad69988f8609262a4bf2ccbb))
(k 9 28 0x544952ce14b2ba5b84991f09d16a4a8c285092512a3545a89b22d4b0a329c5bcb29453045f9862bc2dcd34a4136a58bf2ec24c771d20a496eb285daa6324684c114e16522d551531dc5f91115e236698d541428c5dab616e2e6619114bc4941425d8ca9962bc4296e3a45f88d90e2aead91f2aa2a6a492d2a4181274b093d0ee30cb588b1473555f0934fc2a25b96b64c6049b97e998d316a30e1fc9b97d18654c599762beae92f5044bd392ae0b08952de164d488924c66ca10a1324e08509662fc27c5199657469a7a82882a4a152968a393f2ba4bc6144f93f12a9e957445130b7941414cb84fa6620ac195b2fa51c4295d13d4e4548b52a614727aaf88129e56ca99392865acbb15b44457889a5a21e928b7a3647ca4a4e09f0c30afaca9e9474fc5a56f09d59c28d3308934c5a822c4aa7aab86188b43c2dc498c924a2d46a95e08b12a304932fc2bd2f4a44294909497e3046487513e354112b3996284428b52aa52c186b9a2632ac0823628e9495f17e4ab2a164e2969181554aea7a0c94a565061a7a939711275254116b09d30caf95328e2a434d2f0fe32c749552968f84588799634c5589989f116184548b528c4a5472ae494898e90932be2be459871529e8302398a92e65f487a528f92710a52caa94920507))
(br 89
(k 6 26 0x13710120a5397d34c4eca195533453d6f25a54c4e8699aa2a44384f94149c49cc912f2225f896951132514ae8b5a9227a9796f152274398a127655d370bf4cc1923f98606729c8b0bf0fe27ca31274fd0b16e24c8d8af)
(br 105
(k 9 24 0x316a4a6e5142522169d971286539770934dc4a48715f524a989496e878328a2a1610a6a866a8e20c5b8948c219aa99812964e51f0539374a46088d16714542cc08cd2962d51f10b21c4189b1054e4a98e624651429d2f276414a48b72bc2ae879492763a4a79470b747ca58b540418b4a4aa9472c2539374f4a082bc63cc092659c65840942949550cf9aa16e9e94b29c1262d45194117e949232a62dc514d54042e657a5e52425e48c9c94b36a51c3a894b2a2246a9495b430c528a8a46214659710852dca9947296a295547d070b52162dc41c5288d3343688f92228c2dc8715e20e4482d5074047494b20a5585d96719a8fa524b41f53707d67c9984c93764c2a24a4bf6042044448f8ca55449ade19a2ec9d8c30bf4bc570b3a8a39833b2e10a2529eaae1294dd5d0ad5842d55308fa924e4968d51655141dc6aa7619a539510a74bc444870a72763353712f0c30872ec3992f514a991116a1969689b8a2ad65f89b95349466a16081594b68b2a5a254ca99128a28ab38bf1aa808a28af8619422fa41ace1365784dccd1763047718167c4989c9674444bd912661426583f8cb28c14e978754ec2a666a3e0bb59c9b9572ee2dc1b52f2fd2943c3a4278b78de5588f84b10e1762b8cd2c24ccab89798654c5595d51c9f14516751c30d3d1455049b94b29214151c8f94926e1f4bf25e28a82a3609e9769b90f0d614107d43cb887f2163a49f404559072368988286190b06724650c21d6b196b38b592a0c129ca30b513e1cd970bf28a48c408575dc27c91abe14e47d3b43c2ed530d5129644b70514b710216e3043f93e4cc85a1e0bf47d672827482d5574f42aea2a8e2526694b05ba5214a8f87110e29c5cca295f2c254d470bf354bf90f1d252c514252a8a3e28ca5880aa6204a08a11aa91a0e2464a425442d3d16e8f8e92ac3545050744c8b)
(k 9 25 0x21e2a45fa1e584c096f19a54c55a8612a0ad2a50f10f3342a5572a617e3b8c10931fc5913a0a743cbb12a9b95529224c4e95319a354558539461561d4498fe55c7d09513a22255a4e2920bb525052521aa2c8ab27a4085385f9aa244a996f18249c4e8498fe1dc9b88e0892a43a9290c92749e89314a2aca10bb1567485384f4d5a8a24c9495214e9f96f1aa54c558bea4e8f8938c31263543b90624e354a18931b43422952721c47c2d84cd271d22853707f20a60c748cd2264094311f5142ed530bb4a44185f89d89fa2266891105274749690a73045d8a4a4e34241466899a529ba1e10517e325272ac26649ca18e9276524a2a1e17e4ed3715654c439464f84cca488e2842c86a851aa61fc55a0224cad84eaa251487857a3e1aa0b749c8f9b932a5bcb8aaa5249c8a72ba5148792a282554a49531f492809d21d4b1868f8772c24ecb38d519a28cae93724a5052311f27a52c4387f266246a290218623e9e8b292527a7044fc9994a2a4cd0cd1f44989e9820b758ca988718248caf90f186b388f8579232e657c878a959c9d10f30664ca983fa7e24c9197b1562a69994694a0e16e47c6187d12616e43894aca2fcb8822d2957d1b))))))
(br 89
(br 169
(br 123
(k 9 31 0x5550b39c648af2ca55c499511d650c9e8aa81cc2950b33c4fcb298510e2a44f94d077294a799214a2d8a11561ae45a264cc73a5a2dc504cd1334e4a28d323e1cc6b8970ad2845b84d0b612c2f97b14b4ccb584f976176a188715e8f8e70a61dc47d4f0d3334b98e92024e4678c94bc2ec27e55d0b15c5b89305739c5b52f0648498ae528c13ac1ae608d325434c6d0e7104296dbaca3426dcc694329e2ed1f16d0ad47d4507b2165843f8e710b27c678b715624c8314f12a578698a123e594418e71922dc5293f25e24ca1a0249c12ab692d25e53cb28b728a99a520d34f41569ea9662cb39732c256c758aca9253c438a927e2846689d17650c9b94127233c4990b0c139d05073992080a729b89baea192aa9050ab2d4770b544c26e648ca156949451050e28f8828f614209147c6534c5ccc295b25a44c4a94514214ce9141226414a29821851223295716a34cae8a127ea186994133433cb70af06796a294e712a156aa87f16e2024e4608af55c698a114d11e9683b85e0cf63d5b0533a44b4aa9334fc1d267a261024a465286b085753725a44cba894a3e324548b692f2b65549f91324e5f4b50bb50c40489aa22aa6686992a41466c509432b65549f93325a184498871ce5cc9c95d146274578cf5144a4c12b523)
(br 105
(k 7 24 0x1011426149d8d528a634265252464b41aea79b729613ca093b11e4951b096294565552b2184278408d69e94f1012b29496f28a12a9d89bafa0d6928bb0c79024950504fa7a25ccd1731761ad1125a28a9186794a8fa162bc5b92f)
(br 87
(k 6 31 0x5452f33c3aa462deb39431825942845489b28a9489394623c4e8919aa534759ce24e5454112a2a2829490bb4ec6b89d98d3a4494c30c94446687f1964f48f91b)
(br 117
(k 6 23 0x14b27a4dc49849a9e7399b2c65542d877092a161aca289293753cb790510e6489493a31a88894a7e28a809390bb4cc6a8cb0fe46c978c3)
(br 115
(k 9 24 0x1511964f4478b7306254b18c305687e5ec4784a49d276192404a9176156888274a4a7648888a7e65861ae676d4b05d92253d2f3320c1065a0a4e8b525c648d708b33c33d3b2021aa4152f0ad20a32c104c11aa53cbb06b93a404b713b0ee16abb84e9ae0e4528c91aa30c4985696e4046b4cc43a7e296929972ee24ca285f12a56c21c2a4cf47c6089d1252dc9788fa9e27e2c699a6e27eab96f065a8a24a9789b9464e428d330be52ca08659d225e6a9011551455d413d1f2660dca793733c19eb394f1d22746ab0e5d84d91f25e4dc9291e91853c871d22de658a327a4e4808d711e30caba860a4aaa9b8c911e4fc53d392f24449698d13347c2ed43141272b79650cb2ba9492f11f2763a54b0a693a524c313348c968b51aa0e69c94112227c4789d5845244dd412b456c770cf0f4558d712a1ae9991f1494bc5844e8cf30c5945d8cb0ee4cd2940426651833c4394f634bb16e3049c88f15635ca59430bb2e653c5a94947c61a4a9386093d2ba2969492517f09e6b8830548a63044e86527e1dc56a4e53cb784f4cf29e405331331166a8bf93e11e2ba3048b324296968952224f4a092931a31ea194f1b74fc999550c149c49ca19d225a6a82a48f9964cc968954041acc925c27ead89489293708b4055b27e13c9e892a6667805353d272049b93e2aa4047491e26e32c731335145549513f5c433c92a961d25c4c104a8b54a461d255fc202939aa5188f94927a52ca090130e14b4f4809465cc146b8a9e23e5150518749c0fc25ccb30e5042791126649cd7080a4e298cf8a79ae9b88f94f50c30e928a79822b4a28a7a4e2845a89d26e35ce92ed0b)
(k 9 32 0x4f52f20224ea091b24a04ea0a55c3f88b4f480a3e12f47cbb16f13a4fc5b95d0c22a49c95725a498498499768884b94f11b12d25264c8288da7a2745a97b0ee29a93a3e23ec786584451b3044997b53c182a788e1294f4c98b52f644ca192d2aec389e90512621cab06595515655c2fa4e405370970aba3e5c4bf89b12653cc11565ec6493e2aa4a44f52509d404558acade2d474a6623e13e13d2e6db849a5a4a49b92747cb797d2ce608a152c52cac97d2a25bca29492865fcb391b26616a8088b20a44cd535c5c40870f69e91b2fa5a421d450d54b452c4b16b5cc1c8a5a6e8f94125213ca78a7ace2829389392d444d72464cc749762f666815a7e28c6a9271325ccc691f2b6574b79570d5404a097128a0ea9f89ba9223e6b94f2361024589396a3341c89a04e91f204194a919a3a4a0933134134391925d8102404b9a4e5744d2f6324b79332365c49f94515653caba762942ac3353f26661c59c4710627e20a9993b4dc770bb24e594a79450ea48c4f87f20a1e4204529292e20fe9193a20c2b4a789f09393a3f93d2e2514a312346c2ec8d84f47c0da9ba7e0f2ab85bcbb13711c244830f246c6a95727e4399667a1611f27e296ab89fa6e26e5188f8cb0a69399e444498c112e4789e852d3d27e3243b9112c25749293925e82897a0233cc3))))))
(br 164
(br 160
(k 7 27 0x328d715533c26e5295d12e2bc6b8c11864ec5d89baaa594e717526e2d45d8ba99e334608c31ae9ea161dc6b92f12a29c579650b60e72749e9752fa40452a662846687397e1ae61899ac62ac6f0bb50c1bc4053707735c5089546c2ca6bad619e35d05099a7a5b8930c310b2fceb0cb0ab42d2d0cf34c27a405592c635cb787719a2bc508953dc404d5)
(br 133
(br 143
(k 8 25 0x30441477143296184508c11d634c6153b2ec414750e7244b381763b99e25c698a14bc1824f8cf2363589f88da5e4154f0a2a9e4a8ac96b3425344bd0522224cbe94326e25e969ae26e0a24088746cd72b220c4b9a30bb32cc193f24e4ec32c938cf27c4148d8b512255ca588122269882937296304a292a19634cab09bad6514bb8bb9a6564b393b27e49c6b11b30c758939ce29ac6a7a10e46c6ba022e219e2226090e22c1ad1b0889ce7588da760229cea588d2545bc8da0a1d633c9e91b1164143b98619e9785ad052a20772ed2f12e4f452c6b22222246c950ab22c1d52d17d49cd712f09527c8d84d0ee2945084ba226995a15624abd93f1455949787f22235c4b9272d606f35cad9432ce8d833823ca516a27c5589528a7596b18253c618d706f1fc4bade0de2946091134c35c594c13544dc9f8d724cbf)
(k 9 31 0x296be95b1862aa332244bd8752babf96f1371dc5284e9aa55cb0975564c6a4e284a29050554cb1822b2738d518633d2710666c14246cbaa6e5f4ad95535cc6a9a17f2b29b95530a2b233c65a7e31a2b2aa9771562853317516a3ac6994f2a25553b336414a29d20d749d650b51ae5d4b28951aa304ad94517e30ca793f1d6b589f8d75c435c6790517f4dccd96f1051051d62acbb93728a5347718666c609d229c4f97127634c259591ee9786a95527a969430c6899aca52ca88bf1ae24e9eac25541025e49e95b39c549512aaa294313d55c1849394b2862fc2966091e2c2548b53dc1027394318232c5293b2ac2c2939454b41ae19e7b8ab1dc82a5e17630c685452842fa6b92746d255aca89692e2594ad8bf2fa35c458550ea2744b9271461ae6a95513e4cc5cc748cf27a2b44a8b297e55c4e9ce19e21c3f0d730c53821cd728435cd31653ac055a76be8a910e14ab28d549c37893ae6514a197129a5acab9964b50113716b1374bd7f2ae25c0e6114b69591426153735c1828d92a2ea938c312f59449ccb0d73547598d1a139caa9432e288855d4326628aa78e91565346189d1aa4049d93f26e46c93))
(k 9 34 0x31656c5bd4b16e53d2f08116e4ccc69392c6554eb1765f44982ec304eb2724145bc9f0eb3552f14a24c4146a93f2ce55ca7ad6266d389695e2dc658a592515914aa29550c125e4684e8ea12ad382ed3d1452b43ba0a20a2dc618cb151194d50d524d3b19a099976a284b8fe5f858cbb9712d699845a7621ccf0eb10528a5a46797527a9d89d8eb58c5f8cd15e4e42bc7f0ab25cc195727e2dc99a6e1330ad0ad414679752ce564354774ece710e53cbc98d19a2fd7d1690bb414c69a74ec928ab2864fc6189e9d656c999ce21c414cf2aa4e42769e9a92e2244619972d256ca18eb2962bc5b8b493e9785c52f20aa78cd0e72fc63482b3220a5fcc68872723349994f5f5650bb09d4cc6a88b2fa58c9f9ae2720ad16a304e74cc4a89fb322fc2b5371ae30a9e899a5e13aa186a8e730c6693b4444dcd30ac93326e2ec3187b0998ab2f2569a653c2b4b727a978bf1655ac5bc9b9392aa58c5d9ce5f4499ee8f96106a84e4e726e9d9552c61768286596e16f3acc310e25aa18cd12f2fc3f8d30c13dc67899afa25e6b89ba228f8e92c2a689789d46c2a45f8872c64fc9b81cc6b03aa5e6197d17632ceb12f33c7b8d71692e68d8cd1aa34caaa0219e4042b233d7336628caa8b712f3043057d31614a5f4aa8ab12a5d4929961874f51f17f4dc4bcd54ec4cc678c116e47c32d632aa53cad8bf1aea585696150c2b610232e17ca599eb093709d47c97a7608133c410298774048f8a93544bd4317e21cbb0d51594dd111ee46d27)))
(br 87
(k 6 24 0x93a4a678a6254b894525e19e4e8b392f2864dca739c6090512930c8896526656c7491b27a27223c8d93b13a4dd1f12e334658d7)
(br 123
(k 8 27 0xc992508584e8cd4cccf161504a2aae2462d8919d22dc61492a5a4bc4cd4f0948c92c65cc8294d4dc97a7a12325a55d412d662c2548d13e4bc4e45b12359c9e945404ad89ba4e09a48c80a962164156509b92331625d2d17e2aea083ba7a3344cc950cf49c2d92511a216b2a26126a189782694616a5f9d61290c948c9322642c9392f3041ccbb93308d44c4395b1d627c2fd0547c48c91a6e2acc997d2e659cb89632ca56caa9433049989ba8a13e8f9390e94bc48d010ab2dc758918810ea53c9e9391564bc50ca599249c9b86497f42c5a9334a4304948eb25e415250a2a5248cb89252664bccf39c4a43a91f22648c9289513a2d4a113727a44c5094319247cd7)
(k 9 33 0x13a2ae47cb09110d560c4bd0135c27ca70932fc64d292d64ec919250a588992f24e26e514b793223eab94114b4a447c6a8e65742646a8da858c38a34ec9289a1272646a822628c572fa2acb8a164e4ae8d50d51b49d9616dc2648b444444544ad1524a444c45992404a28b72da3a49194124a5cc9d95746c216246ab952116d292508b47cb991110b23ec996f2764e47711116c5042b464a22414b786d3344f4a29232725044592532c49842d1327a23648c669274443354f07f55c7484dc89a16514aa90517e3a432d2325e4e47711b16ca593b1451aa264668b52ae8097311649449b166784b59b156234a789b2ce61c42c7f19a8994520a2fe9488b33c4a83997e3a4918b28a51aa22ca793d28a4a4829521964b93b1421ae499432021565b89e9052822849493b1268d8a723e495331430252db92e19ca7a865ac5488b09f15a27a88a662fd1f3162222a4cf0cb12e12a9390526662cb092d1d29d86794650425293a0236660ca582fd0125432d431370f42057128a102748514a32e29282998722250c9694f28a494992de30e25533143304514931452521b4999392de8fa462b629d2f04aa0220215a0daa58a12fa2a4a34a45f4972e2252246a29921529d8b2867b161822b87729e25c554c90c90da594a6955122504b090119c6a8bf15932d2704aa6e3045f9452e24ec6a93205aa6e404ad97d17e939453a448c64a6612228c4e97d2c24cc918d52e28884b95929e50cb296f28a324809551b72fe6784597e27ab58d51451263049b8d510e65a3e859ce25e2fc7394b25a10b404618c10ae9ce52cc92664ec46d2f2c694852d3d2aa26499a22494538738ad09e9ce29d6f14b35430830d0b222aa9132021ce64853b4a32c4445a97e2224888b073992244b58a71961969d8d52a44453347c27629c6a8a947c24ce72025ac4c8a33162dc23d2f4e4eb)))))
(br 105
(k 0 0 0x0)
(br 84
(br 164
(br 141
(br 115
(k 9 29 0x8588595f09b0eb13c1d8cf13aa385d8a3a1657d4307b14c51c58ca31dc26c5acd70ee58c730bb1634146309989d4146697d14a2d4b1882a7aa0a6e0d74dd3f1751794dc6b94349c879710d72ce51c65aca1aea983525d8a10bb35c678cd4f47597121e978a38a128623c4595327e5c48795b24c51c2b4879963546693313733d3b133097aa64cc5d10e2540ee2dd3b28a5c49b844a662449e8a112a43c5693f12e23d0513330e56ca596f3264bc9b97d10e0a51ae9995f1cc9393f16e5f85f89d9161563f94713a28e608ad60c66813d58c8911e828972e235c5689519a2fc54c5693d19a2545f49d0fe4182b4832dccb0891052ec5fa8613327a5f9d620a354668274bb2de334cb24d1f1029e94a1ec8b1322345183fa16176a096b2a64bc32c9128e2844789710b26c26e4893325e26c9d956176568af0b28bb1944e9822e26b86092a10b13d2ecbf2d422c2f89b15a5c4578b521e498cd08b08b13a43ccb0f62644688712625c5195b0bb26c4783992f15a51c4d8a30be5f8b89ae3345799e748b18af85299ea390f15a2741a55e547282354b530a51507)
(k 9 33 0x5d84e99e28444a5e58c468a3087a5e9b86b85dae619e2eca394d2665ec4a86f28c1ed1f06f2b4509754044dc932862ac5d5411014f4928c119649c2c69e93708524a6b94b27e27a458ad20a2544390f25e59cb59470772be47ca984f4b5171514438c1a4a6b89b9335bc999a129e614c095d31e2d44694b35c9b95f29a47ca3a1e06f0ab11e4094b10e51cd74bc26667a0a5da4a49c348770de17c9b89989e53c3192f27e59c5090f1162b4b59471064b86b8b994105b13c828a521e9993f23e25c9b9270cb12c3d89790e1375accf2fc26e8796336655ca98d70bf1aec794750c33c0a549ccb2fc43d371424bc4388106599e5d8b52d651ca30c7aca5349393d2824bc4188734224a5d8bf09b5aca38653042641dc41a0268c258ad23e14a57c8f8f621cc197324a50cb19d624d0b04f51f10b4dc49842cbb3a4cf20a4ccd398712a1769788328659ca38eb1829d8528cb1ae51c4c94312621c5589527a504504bf24e1d66095e1d63429b9aa15e6682a66ba024949e92705da0a8f8ab1aa196a096e12647c6a88f2f25ac9e8ba9ae3a44387b2b651c928cd11a14a3a44d87489ea3ea992511a3546b97933c4ecc10cb2fd07))
(br 131
(k 7 29 0x1014949387f14e2dc9f97d12aa588f99a24ea688f9d6106739961566a8af2f25bc2a68f93f15a5bc809394f42b45798d43c9b8aa84f51f19a5843e9550cd494498a110a3545146a92a9d8e91460a3494cf0cd43c4da660b747c2e88d1aa39cc11253dc5a860a5e23e5f860a8e0ba6b943)
(br 133
(k 9 32 0xa58cf2d6294c594f2764cc5bcab12654c6642ec8796119e15699aca6b82fcab276be8bca8a0f74cc4190f28624c538ca1d24f4678e655c2ca06a349ae094329451462ac96889305250d70d7564b585f8815144492d14a2ce24a9999e21e5185fa7a3052f0d71376148295314a5945ab42026c539024dd2f2ecbea0225e0873a4d712e51c5694f2b61ac4589520a4e8b293715a5c4aa963159684c69792a635c7493b1674044053f2ae2ac8289d12a29e9e99639c6a84f47492f0f72ac2786b13227cd71462545281eeb2899afa28cab34262c2c6928875844a873a022d423ca51d2146295372fc1ae9b92510e254358a512e28cad8e62c22d43588313221c3d95512a2fc5186529c3049d0e954c26e558a98449ae21c979762b44dca305a91e3785594a15658c08c4f0d24dcbf0b529ccf05d93a6a8c5887a4a3162eca515a554be96f16f3a43a4b29a154c4948501657517e518be9d22b4aaa0214a4e85185594a9b85292a2aa6a9969380ec4786b9024dd531822b49394733e52c3f86f1aa298a990e10ea183e90627c978bf2ecc193f2ae29c4b8a18b19d226e5f9830d593e4b8b7afe0e66797d0e954c4a8d513f2ac2ac4a94f27a939962a64f454c3b8ad33c6a89514e50c5f93f2d44f43595714f0d74f4a299e176a1983106081494c127e4586b93d0ee51c2786b12a4149d95713e1aa4b93f1322d45388b24c11e1564187711229c6508d2543048728e176569550cb12e1fc4788b12652c4389529421c6b8e912650cb51672fa4eca38cb35443c9b8a71261fc6a93d29660ca78971164fd051632fce747c2ac4bc8f97e182c58a70ab4cc3b8a31255f424d6116a4dc29cd520254ceb)
(k 9 37 0x2dcbb2d667c2fc27ccb1ecad8e908922c4996f1bb54c4b85d965204b9a661ac538b529e5846a88f27e4e4809471462accf25e2ca14335428635e30a1123b9651ecb584493e2ac5b94f354594b53dc978ad28e2ea74a3e23e528b1a0a5146597611f33c6a9052bc2eca30cb4cc66a764f40bb0951f4bc8a12aa17eb28d532ca792f49c7b90514e0e616332c4895b11a4dc04a4f4449964cca78a28ba9d8a113b1dc2249d9565d8a711e044883414a797629c8095527243c9f9272dc2ec115453047b8871051564a829ca998331a1dc8930a0a510554c2e96b26e9dac62666794f28a3049393f27223c4a8873544147488096e4b820c8933429cb50ab159514bf13b13327654c9c85fa7a1026692727e254488408950ae20c488c66595a13a0ecad8532a62fc828a14bd1f1330658894cccf15629c5b9370e657cad94f11e3546688727e4989390f30a2a623e608a112e5144a8ab26e23cb38a74ec35493a5e0baa764cd1f25e56865926156668af16a20a5fa860bb0cf4ec509551ee23c4aa4e354a313317ea39ce19e39cb793623e33c5f93f28e54c9992f28a50d2502866097617629657ca29024dca68a510a254578bf8773544dc41855a7acf8c3a9e5f53b0c12aea38970cb15e568979332fc4ec9796a8f8b714654c829413ac14a25e35443963296534a09272ecaa9ce3dd2d054d4517e5f4b093730a5d4bb2aa5345a88b1362644f88711e2ac6a91f12a1769e89328e3dcd7))))
(br 117
(k 8 21 0x4f92941ccb2be1968d88714b48c2dc48ccb2027384fa8223e6a90522615a1968fa6e1829790b06a9ce7b89485ba464bd3908f93e5a844cc128647c498af2b62543e8a126e4e45b956196488164b1a5251c23694a662fa8f8b1a4a21c4052f28641428e8da161ee0a72357928e10a5590108f26e4ccaf137504978a09ce23e4489291f286a291b11f42c11a47d014a4294cb48c252514d497d1162529c89f39c42c94a362b46594625e4948d88daae47d132fc26e404bf1960c68f88f1424ec50c9f13a1ce5789b96e29a252202234a78a32163f941214aa839d1f5152313d4bc14a9491f27a4e5071412aa4e51309d4144a4b5a4a25227c8091b1ce47c47caf20a2848592611e14a839672b653c48d1f28617c35815d572fc5692f12339caa9053dcc9)
(br 101
(k 9 29 0x56caa8bf2462fd1f24e28a919530e624c49ca3282654615650972946695508557c0fe25c87a3e74a160e943caa8cf246564a991f2ae9988f92a17911f43caf9270ad14253c93ac215d2c2c2a5233474895123554d48aaa8285a6e26e9c88f9372dc28aac848d8b2365f836946294294b695b23e998cd14f24646c93852a027493916550424c74abe0ab4a4b694d1221b49994123e246a29390c946d3707490a1923989d5544a42dcad254e70939632a639c668e90da47cc391b26e25450a16554a59332722dd3d04ec2156730a63c9e99e24c24e5194a2ca8f9570c925d0b12a2dc9ca2612a0e72dd1f11e50c8990b35457c17e948d29286aabe574c794b30658c9c9b559444d5512a4dcbe96b2de53cad85650f4a4a2899a4a1ce8f894aa64f4a18b29452ce3a4a793d24a50c8f9532fa8d86d35c276159354b7236294558c94a49c9551834942724aa3e11266842a022365f88fa962728993d41c514a99390c65cc969431ae49c8d8a70733a4a08bf27a48caf)
(k 9 31 0x2d52d2ad132165f4c59452521ee5149496716e1563167b9134b4bf15315623c8586528a4a53b04b4bf33ce9059ccf42d3d0a310b3dd4f0af9332fca29010e654c89a6e274099a4a62c9e9372acad93b3dc85aae057d0142c4b5132fc9d89d22c2824492611311259c9e92926e5b90b1362fc5199a12942d4309ba164f4a389310f26c89a361131164ec4f51b272678b70cf414a193312a03b9012fcab26651487a4651d1f15b0caa5a4151328a55c8f88b2864f4a088d09f0b54ed0b2b425a6797d28e2044793b28610b33cad9430ee23c9b94624c4e91f29c5088588995627629e26cb289baae4bc9e8aba3e2f24f51342c5545e4ab94f42cf712d2761048786b136276a293d26e5199e27a2168f93b352828b2a4a1413dc930899013dcb714210528a4b50b23e4eca73244dc0932548f9ee59c9485b1561dc539372365b9aa0b70522b46485a82c255a8216e8d93911616e4e8f75945688121410a99aae1012aca10b715a49a2653c32496a7a5144b52509d50c8f89b2526b89d92321e4b43293d20a594a294325246c4d88991629c1dc8297e42cc10b29290d72243e8a12ce8d8a9a3e2749693921e554a79431ee4044f84a89b96a53880a7626e6a89d98214e2ac93051a6e19a2044a8ae97e19232a5214e878a29d249c4f49ba3627429c730a39012fc2451b2ac146568c921e608d51230ab54d1f09b95a2446490124d0b0b9956514a08932465b9ce0cf0cf26e6b87716e2fc8089327653c4791f46caf0948c950428c488c939c4f88d92652c878a3a7a3dc39d3b26e2e644d2727249435d1f25e29d07))))
(br 117
(k 7 24 0x25e17d27a6159b2d261cbe8a9a9eae8b095f21417e42ad62ba3989caf62d692a0e1ee4bd3b4a4a194b12f44c35497a5a5bc39c694b395d2924ec979ee85844c96842a52205a527a99889a220cb18c2d44797e29c498af14b304222608e621630e27a8892915e438bb9960beb5855a762de4ed672ae2aea387716b1bc29ce90e92728383597e618be8bf2aa998888d544d1f)
(k 9 32 0x5fa0e4ec5585349297731e30d8b04088396b5b4a9979095644a09014a4aa840a4a15e679712de99883abe4e43694924e2c628c54c47cb18c194694a0e23ea496f06329c274c30c32aa20eb0a1e2964982bd1f4942ace910f33d3b11f4f4a1850c275333162942956b0a5334a98438b71b4478d547c618d72be28c9d8af10f4a51132c0a543c608b51ae9494320a1cc8893613b252879431ae51ca49414b441d2f1ee04da5a554f728e544ae89529e3046185584eaca354528b50b2ae24b89b27652c6686d15549c24c950cb27630ca59392a624d07165574a7a8220e9b86646a99e8885aa7a2ca828192828b717e2953d25a4e4668b527632c67a3e0cf3dd2512525a8784b4ab2ae444528751122fc5087f19a3045b97b20e26d2f44c659825597e334a993328e1272fd1319255c9d8a12222d42b85f92626c514c30cb3a4808810ea2743f844c8115a4443789325a12a9b8910ea292b289baaa122648bf0ad10a668a114a8f85f82ad1f28aa48cd32652caf89b0ae2648093726650c5a94e24e45847c5f99613a8089b1862d4458e92a652d0f0e616a4ec568648cb2de1cc538b508f30c45901156969511373165554128a43c2be29d671674dc3ea520ee32c4a5115e4748568f720a5143b8a70e64445a9635243342ac8796a14e458cb0c31b425c4b1922945f482a9219689a3e26e0ab44d2d2ae29c2ad3d2e2514458c329216a94a660d64d99e0850c5b2a4dc954a4828a52aa2c2a094527624e968558c593a808a196a17e748808bea6ea485f93226c4a50f06308929a559a7326196305432d61bca38a514922c334930c132422cbf47c4a42d55314b4f4529612aa57ca49932ae156a192d07f4dc4d8c919e2fc4dca344417e65a667385389ea26284609434bd0b)))))))))⟩

theorem closed0 : ClosedState 0 238 (0x5040014000000000000000000000000000, 0xb10a8000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x1040014000000000000000000000000000, 0x10040b1028100000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, true), (115, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, true), (134, false), (104, false), (144, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1.result
