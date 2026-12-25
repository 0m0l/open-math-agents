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

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1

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
    ClosedState 0 238 (0x880140014000000000000000000000000000, 0x50550b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x800040014000000000000000000000000000, 0x50950b1028000000000000000000000000000) :=
  ⟨(br 148
(br 162
(k 9 28 0x2cc508ad15260cb289717e17c6b8cf27e31c4ac812ec598bf2162f6678d708132ca3851d9d2724ac509a608134c310f717e2cc858a536e56c950a39a62b85d8d333412f60d8528e35caf1532b2a19a10b395934c9795b2865bc66a0e25622cb39592b630a4b8b12161762ceac9a651c678458b12fc1622299a0b36141149d28e408a395a1e634d650a12546d08399a5fc50cf32de2547ba7e2b20573346589d204a38d706225419750cf70f74aca3965216698a1a7e09754c958e72b60b134ccb2ca838a392b2bdc10bb0bb564204f71962fc664cd28e638798cb21610e4089730619e9f94718e126838d72a5690ad29e3245b92b19651c5f907147143564d30bb3223cc5f8cb39c3cc6995e524ab9860b705b2ae2d8b32ca6999a19a5089d09d32454a56166b1867c359e62b4274349a62564f97606b102274a19e63d86998e04e9432ecc918e738a792e0971762044e857b2239cf316e50c63ab651c13e2744a8791a7334f30f360ca18a118e618b19431ea65cbd9792726155905d9e625c334d31524d4638bf32c67811a30cb2a565ecbc87b34c7386699621c4b89d1262945495941c564d70bb0d33342cc9519632434c7918520e638668cb2a45fa16be80bac8a164bcb39af30609542c648a916ec58b38c2216564d72fe1dc34c6baa616665885ade20e54d5715e1352ecf70c9a165657b0d756ca3abe18e12f324bb2ca29467dcb0409761126389542c6a8b117e2b431c274d730c22ccf0f712a668638bb25c5a462c7b36614c6196329e64c284d70539ee53d4316555cd30d719e20c59885b9231c359af15a5ec4e9521a630c24c618b315a2c4a98d30871a64093a594bd99651d4b)
(k 9 24 0x79b0a0f320eab8cb1ae549ad0469e6a793f0d750c5fc7516719e4a87ba961b410b25659cf552c59d4719d54ca793725e059a56549430b53cd391392a651c450b528ecc8858d31969f829e7ba7235cad8cb13919656d6d14b39c8389fa163d4c095361453ca590b2a62a4ab94311a1d4cc869a7e36ad209f96ab68c911a08b2ecc096f2965acd293728e4bcf51a632c79a725a47390719635c9b95b12e52c859812a64bd850f51a555cb592f28640851ca51ea5ac97953286ce82469f96925e55d6d2a63d4a188d2966b44a963635590458cb33261c7b8d316d41c3dcf30f76149f8e70654dc429636954917f12b5ec0f54325e1fcad8d72161ae9b9530d353cb18cf97b20e53cb19770fe9f8979860bf4fc3cd3918624c678e710641c409372a642c7714f29620e2bca1856a72ac8b107ba9620e9f94a27eb18acaae18620465afa30a52d6b13f2dc61419652a961dca18cd159204ab8b21483dd4f1865dc3b96d2c6a4aae564a795b19a54c9f8a19964acaf88129231c679072161764ac6687f12e61d4b0c7a965642ec9327e31ce70afaae4fca594325e7b850850a9654cab8498499425a8b734c435940c30da2dc5ad4715f53c52ada615390cb4fc2954b16d5244a9aa0b5157204b599d3225a5592f22945a5851aa10b1169f88331632c6dce71862ed6512a1ce9192b25e4dd9507393f2ae3cca78a948c4e46199132a5ec6fd572d6a18cb2fa2aeb2859a6e27ea3853d6556c41cb5a9214935a32caf95b32260cb394f32a39d7d4ad35))
(br 169
(k 0 0 0x0)
(br 156
(br 106
(k 9 25 0x17616b2ee3b89196b5fc5fc68b022565b8b5a9e0b2468c2af211a4a8618b74ecd687ba7e2062ce3ba9252c1dd476245289583bafea29932fc618cb16e2ec5089d18562caf979342342a48959475141889d94b2d64ac9514b6b413a5d87b95e368819a20da2d4a79ced58aa8598b7176898659ce294a285fa92344d68d733c44c9d8c31962ecaf94f33252c979772de296c296d16a294d68aaa92c68196b58b24ec9597f11334c5acf72960ca2fc9709931c5d8678f7344344b592214a1864c95f1a62444b8c20f22ec689472342945d8910d35246886228e166b58da20634c7b8f32c5650a585f92a274539a66642cd6b2924cc958971ce17e6586d0cb31c33cd107f16a798818950bf4ac638d32864ec6795e03f2544c8a112e2746897f18e7b86888f12e34c1dc689ee35ca58cf13e2d4cc8bf0b202e84b1a61bd492265b5c9244bb5f41ee9d8918489e62dc5a8799a22aa898630da2be4f8972ec34cb30f31766b83b8d330c6386ac5d8c75f52b0418c213a524a795f14223c4f87f2e625c798ee4fce712312b39c9d8959a651c61afe22625e5da062fe344cb0d31764ec2d4d718e25c579571554bcb38d117e48c738cb33d35)
(br 99
(k 7 22 0x1852d651c508b31a244ca712e25483824cb1ad26889913a126bf8a10871a441c9f107665030d13dc5641ecb312622c7bae60933dcb18b325e5f84f89d33617459935226284bf8b71326985384a96a3444c9352fe1a25d8b719a284838af30c40c5f54353c50ce713548c17d28eb190752cbd8e919a44c5d88b27e39c6999e052aca50c5a94f1ce2cabe9455a49a8a2afe2fa595731652fa30ca78e769d2b)
(br 155
(k 7 24 0xbf126aca2664c548cd1625549794728aa58a53362dc919330d72aa5d82ecd30d72d4254cd9665fc978a540c17ea59990ee2ec548d129251ca293f2466788f05da667382fcd730a51ca18ad1a248c9f96519eb5806d1ac3445558ca48a12de2c6668589a650c34c970d1274bb0a49a2819472e64fcf3)
(k 9 31 0x4aa6a2aa4e8cb2d2308a531a684b68e0ab21963dc63c30cd72265b8b51d2264438bb1134d48b15e5dc2ec9aa061ae598598da2a412ab493527c35c5d9133cc166d59ee09926a6186f13e24c5a9a226a658798f71962b87b9ce1ae2ec7b9352949d5f41e49ab321ee0c0a6aac82551315540c6b9072d639c95889996be8aaada21420eaab121765293abf8b48cb2feb283440b31e4428bb344578b1275551161b42292b15a2a4d69651651944a94714a62c5f854b4a4685f48987491335c3dcb10bb48c9585aa0e40c2ecf30d31674ac5d96e4e8979ce594618cd17e3b8cf053c588578f2356b49962a4598b19768182c50334c22c950819769785d99a0652ecbf08f17ec3817e79afa13aac9a14cc3cca785799a23d43065116564d70d12fa59456a960ee9d89989d4ac21c32cc32ca2a4668bf16e13a9593b052ab26b8ac89d52c478959034d497a0e2066789d8a59962846184394b2b4274570a517432cb10c32cc3c85497e23c679ce15a27434ccd33e25ca18af2be2c434c2b4af94e2b20eebe93a2845948315f2fcbb1ce176aa84989d1624ac978e752c2fc194f315c2ec3354323c2745fa662662c6699667b82869aabe2d2c593b1ce4ac498a917f6142945d8c352c1dd991a15e4b68ac95f5945dc50d5927639c5493538ae08618b4ab22fc33ce769c52cb495a1a117e595691264ac2ccad26a378678d314b40c79b660c24d43cc81ad22346789d1a630d9b097ad24ecb7030c679622e8d119f1bc564bf1520ba5ecb755415e799a7157564a18cf03c996818b319f2ec9d94b0439522744c8c339c2fc4e89596634c7394b3dc21c5f8cf12a26a598cb296294818c32b256afa30a2a4d71cd45))))
(k 9 28 0x58a061a67b91317e2a5712ee30cc59852ea32c5d8e7246644568bf33ccab320aaaaeb888998e648c08c91125d44b9471712a45556717e2557d1990a925e1dc3556f40cbfaca3023029594f19659c7992f2c6555492764dc55c9b89134e59c5b8f722634cbd8cb12e53c4596f1e650c9dab20c950c548b3ac656c10740c8b1966bce08f306a694b78adace2dc67ab22b65eca1a6e1ee9d850c3445bab64a84f9ee2ca698cb17d2fc3dd6319e1672ec5f8f739c34d3b0f34dc2852f5241432ec598b19a66d4cd8c93dc5f56725e302c88b14ad45058cc31ae6446993740ca492b1164ec659d20a92b22bd631375bcc88798aa9592ec6b9870c21dcc089b9735d50320e175152284bb39c286be9ee1626991302c55b58c688bf2ce2dcb7af615531d6b081afa17c548b72ce25cb59371ce678a78bb48c59ccb10322d7915912e2de56cf30f744c32d0313751469848cc722c9d8664993553f1671ce3dcd48b1192664ac8aa8f22aa978be9432b65d51315b4fc5f43dd4962c59c6981a6be8ee5f99919260cc89591813dc7052f1620ccb3aadabe2e25257f51430c5b8cb1224ac254af1622fc7b8a496a196448bb3526a8a28a28bf20e5acd393f1ceac8aaa465ccc59571135f4d48e965533)))),
(br 104
(br 156
(br 121
(br 128
(k 9 27 0x16911a24c3c85d8d60f61745d88b0b234cd309649c4b89d2de1642e9322344292303c93a594a38952569789329c21ca909f135274514be8550fa1b45dab25984e8cf89d21ca38931a65a84c862ca74bc499471a61e4ad93f12a9b82a49d32c1cc29cab13a4fcb10931335649d99a24e16221c8194910a758950952d45644f9a62925d84d4a74bc4eccd16f4fc3691e06134c5389312e1f44293f16915c438bb16a59419aa2895176548479622469b821d652acb71372de0fa2358b44c28a7593713748c898588eb56cc383ad67166ab96b14d28a5d97b0b388d2ecab0fe2e65648992e2ce1d6ac8ad92e5eca387f25a978aca660c313e25cc396b38219c969510ea1cc774d45149aa561d648c9aa7e5f8ac8be96a2742ec9f2565248189d88749c5884e8bf0da4ac8193f0f22589a932254469aa02155f274369762344c8eb126166478a2a9226a5f8244bb07a1fcaa9692b66984892a25e2eccd0a2a9a5644f89325e9b854a7e12a5143a9622b6086a296e19a2dc3992f15267cc4a5605d9224f87511a1765887912a2649f92b354f7)
(k 9 32 0x2fc5d86d0cd11617e7585f9762d4ab2ce1422e4b70b8b161526a9ee18b5342ecf74dc1ee5995b2f655c3988b2c61969392f056104a392319213e5c856cf72ec4ec6d16a4e8a39692a25bca28588aca8a4e9452f625c5716e2e415865b4a5bcab8a392357c51491af22764c95b0d55442ed8d16a3d444cc195f1ee5bd65051d7d274d897934a56c6599917e48c5b98d1323d436abeadeceae24b457d5505b8bf29ca88b51453dc6a8b913a19a3264e9691722d4548bcb9a1d45b8a111e5d832cb597d1222846a8b929c8988b16e21c5f8cd1132ecc34d4274615671ea2844a8cb16e33427656d471ee3342dd2351451cbf25a3682e4c31aa32d3f1454dd0f0a791e30cb587b0ee21c5d8ac8b317228a254698b51562e4468ae16a32d8b0b528a588bb16b2fa564aa90f0de2e462d2321c16a5594517226448ccb0de69c598bb0f630c5645728e9e8104bb2aa48c5986f28e53c548d30f69794e19628e5d8da14f51caa8c357d030c308748c5a97d1d632d2b13b19a26aa294717e2542ca87af21d4c192f1034dca68979561fc9e8931aaa4848c3dd512b68787513a13a4d55910f6345653b13b1eeb289d9624dc2ed4d0992ac6693d1554bd33))
(br 145
(br 129
(k 9 26 0x9d1720c35145c8ab23c3a9151aa19c498770b934c514bb26e4bc9e8b316a3ac1965dc3986f20e1dc9d09514723cb5847956588c911620e1aaad87b27a32c458a29622b63a92b22a6186a88095618c3d8c90ce15c3a9374bc30c4f4d32cc34c9312f1aa4f4bb13d25e13a589721862ec2e8651664044987526e12c870b11862aca38214712ec51c9911615680851d3d24c5149517721ceb2bc29656cc32ce5ecb586995660c1e53d0d327a5988b26e1865f44786195e18c5599628a22c6596225a24c2e8ab1664cc578b12e46185b0e62bc9d35a3d4c19150c61744a8b11161844dd3d2f61dc7b0c91625485896a1372bc5c8b529611655891133234619d612b30cb598b0ea2a45a9374bc3ac56cc32eca70ab196166a28af04793a618931452ec13a4a9450faaa8559ea2aa3a8a697d1922ec5490a29a147274878c195e15c2cafa13caa8f514e2142e87517d2ec8b0b10872e47a8ab12a5148d0a5afa2ac3585d29a214978bb1ea2a49118b09d2c4b50118da2c6c78a3abe4cc1962ad672bc32d570bb162ad82bcab15c25eaba8a0ce32c5c8c362c2ac5d96a6a99e12a25e1564a85c89523c2909507b0ea354808523c8514478522ec6308d14e2bc698cb11e1d45146351c3549307711a3125144a98b34661c2916a438124ab1262b23c8cb14729c598808bb21c698468b525a398a285f0a28da4395f20e3d87e0acad6a683c95512ab98b90ea1892b2aab32674c086aa7a1429697915b2f2a28a684e9aa255ad14d27a62d7115145459c3cafa28a5f41095908f62d4b30c0a72643a8610aec498d2e25e45c93d10e0995accf13d62c1d4b517d1b45d9ad4c4c7)
(br 117
(k 8 20 0x1761852f2185c114d5fccc97d4041b45349a9131dc5097d2f64fcc7023d35404968b794ed58634beb1216f5e49da6a50ca3a2a4f56b3464ec9797714b18ebc97f28e18e89a965448998d29a2c4969ab1474f58b332186be933262b88404bf18e4682ac9ea2a5c86382ed012fa57893047ace538979ee2fe398b78ae202bd82eda34dc2c53f17d3026649b97b29a6257910157c59d330452e5551351351eebca8a17659c9f89e9132acd50d1a8a2e29e88d29a3552b)
(k 9 29 0x6989d8cb2c417c659861623d83c96e13a30c8f07716a2dc658274b15146a8d618ecf92b08b0c70912ac5b92a32cc18a91595dc2024a8f62d431c31c5b4bc32c6b0c75ec5552b0ab9562dc478cb2c57930a6a45658b302634c48b8a9a664b1858afa22c2ac3d8c311a22c75c5c91eb386755951429c5c8b528a25e4e98e2fa5552b34d070b59555647a92b09d32cbb8d54fc4d4588f516a0f538255455ab24a92b24c2ce1dc4588d2f62a4478931722d497a0e43823429cb12ce18e3c8b90ea14e4e8958d623c438638cb33d070f52aa8092f27e35461a961722ce69a2a022cd316e559632a231d0722a6ac3a88f26e4fc4999a18e0b941c5b8b50960c31649318e244d30ea19647854a024dc6a86395633c3b96b2fc9e8b30b913a186638d51261b443a2626623c4e8d518e4dc9e8ab25e5d8312638ee5f4d597f2ee22a2fa22cb13121145148f2b65bc56d012ce2be6397628a9e85d82a4bb5c48d0c744c14e5d9131ea5c98b12a0b14548085ca26498ad8899769b86396b4fc0f65f84598e62c570f50b88da8a85d95e4044c98b20e9585d895a2a176b893129a62cac9074bc62c2cc8f05c545234b914227a668469760f62e4538952dc24c2fc5b89325a398154ad2e4b10bb4dc11ab898e2c6978234b913a31d130afa8a3d53134c2f2604c698929a5fc5387510a2e457c8d56c299450bb63c978a112a15cc58b7266264db89e98e27a9593f354f7)))
(br 151
(br 103
(k 8 25 0x2a25585f20e55cbb1758b1226cc138571dc2ec8709129c31c9d06b19931caa8721564785d94951c18e2cec58492ac3ab4e3365ec615590ba21cd6ad608c9994f2f65e45954735acc94914d176b895115957c0465da5a6a85358b52c11a5586b176274354391225985594d32628e3888510e2cc46879092a28a596b1760ea534393a22d65c8388ba0bada8f614b614a287915a1f4ac92d11a122598a2aaa53425cf51c32143a9928193716e4d4ad93b)
(k 9 40 0x1922d60ce244ab0af2e41565790762c54834d45038a8aac86198b2e46a98f2ec5a82acaf4dc3552b0b913a1ec959070e21d4c90ab2d6354b30a8ab214e11a5d81dc6489655ac6132578578ea3162b8370ab06d2eca485dabe14e5783ea562b2a8829d635a43252d30c5ac174bb256a785389711a2e661a8e2b228e4f4958ab08c5a8af08d1c44c8119662842b87506d63c298275590b64790e2566998e81881853483ae65bc6aab22cccd95f2925ed330d32b228a2e57729e62d352b22ecdc9512926749695f2d264cbc9ad2ca63cc185d1595ac8384a98e6249b82e8c762c1dc53b3613230cb316b28a31e378f60de95a065bc1ecb4af61aa9993540434c9b8d52565242b28191519a1d4808630ab20223c5389628aa3843af60f6698a7a926396b176a586393556c28e1d4c78952f6156b583c92e1566484b88e34d030a62d65984e9324d4ada2613231c9f0ad92b2aa57c4f92d11e52cd31665acc58d526e2ecb7064a0e5c4a29632964cc6a8b31765bd3b0d50b30b7b1e6985d30a31cd9a2a5342565ba0e324ac94926a4cc9b9ee10709627c4547b34c489471921d44794b316404b58bb26e3545597e18e5543b9571226141fcab12e51c378b509a98e17958d4518628ec58f7266838838b32aa34c5a94552c1625797618e968968c2aa24c4bca261512ca0f6578630de15d0329256c6996b1ee2c53705789716a81a7a1372bc698f717e4d44f90713723c7515f2f263caa94b1925ac9eade0a10c328e579af0b12acaba0652c9593513e6a8b29072ce6cc2e433ab2a8a5bcc91895547b8648ea2a234cc718b17725657cb595b5a5351aa0c33254b1672d62fd3714b51d15056d6755456d6539a6fcd897926657ca58a5af64b426eb398b5ac155491450af40c6f18b2c612c8994f266564a295f4d409653c99ace5bc7b86f2d64692b404eb))
(br 129
(k 0 0 0x0)
(br 155
(k 0 0 0x0)
(br 157
(k 9 28 0x2dc22a4fa8a27ca18a2ae2234368d3ace5d827c3b93a5ad1319a2025b86997115e2dc8f17216e639ee18e61863af609f50c09f274f718e1ee5b9a60f22c4c31595eccf86999a52c2743165d9ee8989a9451ea554b90b92e66aa1e0699135cc989432aa404538af3dc9305b85ba262264f823db13dcdf89334cd1847b0e14c5796b0da3553f0b70933dc5c87b8b744c44d7b18664cb58731aa9985d84d4568b92626193f24e51d592f61dc588b726613325c5b8c744ccf0ac92e34c5885150f51c5b88998e3348096724e6587b96329a34ca389912a2d4b38b719221e998b930631c498c3196a48274a28c70ad50c34cb706f1ec34c9305d2e4f730630c65a5618e59865cbb86f2ce2ec5dc5328632c48b6261c5b95619a2543c8af0f626a7b89aa8a5543a96f0ba1bc50cc9147172266a296219a52cc315117d5246988b27e15c4c8530da16268caf37e09a2ad3324e13e7b94f28e12ab5a0222a22a31cf712e1dca3857a6a2ac46895972564a493f24c2fa589a93821dc5c9aa7582348084e93e184cb0559966d4930ba13a6487516a09e2bc3d8c30ba588658af29e1d643c93986378a28ee11618665855a962d4514af29c5f452d6769c5152b0b12e42bc22dab27e544df94f23c162a296e28a7b8b28be9261155f4c328a36230d3507527430cc916e0a727cab1966385650f35664c30d3f2ce196558b12f649c808bea664ac7b8b91593d431d4b62c43c5f41e5450ba2b459c5892a51cc316e13a5486391e13a5c84ccc32865442e86b2e231cab29228ea58b533d07)
(k 8 28 0x14556458a1e6597311e266564ab1721864399e2d4668a8a561964989597e266ad822c4cd7721e618cb2f62ce959a6156cf8458cd0cd4ac5f8871aa32cc70cf10e31c958bf2ec266172c195934c678959563545d92d27e31ccf96e58c3d4a198532e49caa8a8b6a31c9f95734eb58b3062cab12650c4595b2de2757703b8b762c4386998e49cb78d530cb586799689832c618be9565a4d3869b0e13a5c94f1768996b2b65244984c9aa41ca2a8e0b31a65b9133dc13e51c5ad132ac51d691012c444c6f09f24c3461dcab2665e4ce8573828a84fade55444c13e89a8e5c86b5ab2ee594658932d22e55f03f901226558f71ec14957c9f1563344a97951459cb995923c2ce6992b28e3dc57d8326683813e4a87f1dcac8cd316454264bf0fa11e59cc1ade1326484a8cd2ac5d8559220ea404b10b10ab28a5bd67126308a2a4e1792c4b930c2ac6149f92d2be52547354eb)))))))
(br 128
(br 70
(k 0 0 0x0)
(br 138
(k 9 26 0x46ca59771aa54cb28893323345f9913520cd1533dd3b37e3aca39872d6c4855ace156ca84caf216632d430c91d653cd597f10e654a38bf29659d2b0668b31aa55cbea6e52d032ea05ab0a1345d0f25a41888533a0623adad1aa132dc86389b9d62a6b48cd16ab282a8b31562fc2fd3710a256488a719a1d65d95309d44c7b87596a2dc57d0765440c5d9132d22d4cf4bc31c30a9d9a632c6797520e9f891857cb48698ae7b96b2eaa98cf20e246998c319625e81848d031264eceb13f276a382d2b3a5e20ea99561671712ed2f2964fca993724e624c7179081af29797b2d2266b894f24e4fd6f099a465ac3c9912ea55ca594318140c838c913b5c4a39515f55504bc438bf19e2c44a9570c2b8b8a14b08dafa7b85f4eb19eb8a7640ca7ad2206bc8c793b1a64cd070cf26634cb71071ee4982646389d8ee49cc91262dc4eccf19652c668d31623dc48aca16e2fa5e4f754c2d24e8cf12219abcb2a1670ca88a9794b5a4648c3aca34d470c92a630c228a930e33ce28992a24cd0f12f3549fa8a1470c910e558bf25e758b12a61925b875a762769992b15f2c65fca193324e55c9f8b725654c9d9732cc2be54c5baf21544b881162124a89761d6658b98bea764fc979572a2d481ec5f8b33acd087316229cb595313e2ac9d8549762dd370c91762a41d653d792b622c4993f2fc544a798e1d6348b71512cc59ccb0f744cbf9531aa2c52309384c99225ea2857b16192be9a90ba759131762c45f4cb30c5e50f03993230ca197515b0bf16e5fc8384f9ee4c943194638b30a21f44e8611962ec53ccf96a0ca2c8919332864dc4f8cb18e2bc5d8eb1a413a3ca262acd30c309d1d641c5b8ca24875186648324eb5cc658550a234c2e8310f71843887d0bf2443487592a2d458b0218e2eccf027c2ac9d20e54d510f243c65992302a289112a2c4ba8d322535)
(br 196
(k 0 0 0x0)
(br 154
(br 100
(k 8 30 0x25c4e86384bc9d3ac5fd2310254c5b8259663c84b8921d6308a9875932c08359760b741c7d0af0bb13e4ac3ad2f28622c3a95324e13c9d14e2dc5984c97e4387596328a4ec9f85fa6650c598932a458c9388b2661125f84cd591024fc9b9531163c8991661f45b9e613e2fca887b07b24e5d8b32a61d4618cb0652dd130f31f4bb2ca4ec4b8330c6226378a99161fc2ec930ae1a4a88791661e631c9907d27c23c5995e1c425c48caf8972ec799132242e24e90212f2eca183d0fe22c3c897276264579651262cc939330d227ca705d8fa2a4b712726e5f8a284e8c21f44f9511164fc9991313214e274f319f49c4989f93324e548ca7b80ee328750c27587996e44c4089d1562e6838a718130c1d64383d1526595a0ca1764e849152176478670e21e45f8751322b465a1e0af2eccf)
(br 188
(k 9 27 0x3026390f26612625c56462d1321e4584bade6ac2b44e99613e32c918c313c1cc7708b1842d49991309e4fc2fd450c24dca4ab603d264ab34c48ca916f11308b34c6b0d31541ac9f15a13a1455ecd325c12e6994527ead92f3dc56428aac8ad2467b93315631c4e8a92ec44caa90749c56c9995526e5ac1e52f2be48c5594904c8f22cc5a8a72e6b786185e5ac558ee51c4983b93e0e6a489789124625aa21511dc2698b28e6543e875022c082d4caa6e62c588a88964cc590d28f224c998c230228a998ad93325c69149132704af8c70c2514b994713ab18bb0b79451dca90a92469f8af94716f5ccc594526e939d63024fc2c87111e22612e5f9221323f848916226398310c228a49cbb0990c349cbe87f27e4a8b5145093a2625cc196e2a67b89311628a4383992a2a6998458f62c6be92f2a40b419551065264264c30aa524a281e95a255590a918629c5d8950a234c5a8cb2742d42ec6935454c3d8eb08f0aa598549960993dc9d04b16b49cc30c316e184d309316e2d5331b512e5d49b83f0ea5442a87b07b34c6589115b30c4e8b51cc2ccd51e4f3065a1e544ad95334a4fc498b516644c4b8bb24e4dccf)
(br 164
(k 8 21 0xc330d7d1a657c5b86984bceb2fa61b5624c2ea30a861453ad3b16b25e5983ba5a2ec95855aa632c57c96a4e266bf8308beaea50c59875a5e2dc30cbf25624ca797f2a643813e4884f8b54bc5f97624c4c89695219cc188b1571334bc9712a3ae1326189f2ca62ceb069039aa65f9a612a5d52709905fa6e48ab27984ecd31965645a8bf1764ad0f12f16e2fc1a65baa65ac2dd3325609216e4aa8a1a64e85f95e35434c7598e15e24c34ca993e4bc5b8a72b20f4b28a908112e3287b09a488b304a6b4978b729e17e2e9e612227c49ca89022a4ac8932d4bb0489e64bc958b52a62545489f04922c4982a9664cc69c9913a1665784f9d6564ad3dc50ccf)
(k 9 30 0x1e6bf8bfafa53c13a4cd7d1dc93849cf34dc55d2f0eb27e3dd6502fc9392a2c465a0e162758f3025cbf3ac2545f9862c44bcb312744c5b8898618e62fc9b89f2a63d4b286b162094d316f09d604f326425c18e25c991661458115a204f703cd510a227c7b93a49c998c717e12e659130f734c2e976123112b797326e2ec390d50fa2c8198bf0bb54c4b87d13a2042b87b15a1d66183983d2cc14e4087232c2ec2e9aa3544782b17e49c338cb20e3289707a264579550ba3acca99d09a2cc590af24e25caf9372a62fca69550be0f4599952ea6742686a1a64a9222a60ca2043cc24621ca994f12e5d9ee6a87513a4884084f9223dc578c3544544c700ee5d8c7225513ac598b70d31d64a8b10c08872746586f1862cc5f8b71620e41915a2a89b8579375bc2a64096f24e2bc3dc798eb27c910e22c4204d52d41aa5d9071d63967b85d1261cc5b875162188ad82785992e798c32d61869d8890a72542a659a2641c25cb716f1ee5885891628a3dcaf0732d43dcb594331c5bc5bc772aa0ee9b96505a12e3283bb4e34a2fd8b18e12ceb1452aa20e9d9130a29d65ad7317354c2fd370a722c5b8af0eb31d271e55913b28664caa97d16a54cba99e04f2261a63986996221c2d45acbb15761ccf03f9964ec638f220e938998bb25d5925613715e5fca7955286514b88ad0d25d87904f2649992b3dd0f))))
(k 9 28 0x428b29490af1eceb214b5a0610aa595b08554c40d430854cc91859cc71d648c5f8b498629ea48ca04c986214a4a8a28e6783ad7129a5aca794931cd497517e8d8b89530be7b8368f72cc5c4ca864aaa1e4a486510a6a4489751551745505f90a898b74bc033d651952f1ee2ed9913a1746499512f554a6913296206429495441d6aab021323dcf50a932c554d30f543c2d6122978ad5944e8c934a0932fd4918325eaa863b620cf264548428ba4386a452571214aaa961371a6b28c8a862745953f34a685130458b3acad4949163554d895153410a2ac5c4bb362b28c31d634c5985d1025445689d0d41222e8aa0eb264648ad654588548c0ad65257516919218e679ea8585a52f28e2dc2a42a4b7214dc89fb522e253426545352654648ab2fc1ec8594719634c978970a72ec4f8ad28a1142a4408ad28ab88aa86a244d282d524534228229321283dc23cbf0e6428ab122b2822d532e28982a4bb17e054aca2ad5328e1f44088924621cb71d630c698b2932274488b4aa20a690a58c9394f15630c56b0aa48a4b4a3282b489ae20f73244f8796545f8912922a81b5452c40595692dca913a2442e899194a4955332ba82fcb719217cd48b31021e44c8c325e5444889d1a67a9e610252422ca91562ca37837b2a2922fd470eb24c69851c1e4b754c30927226654c89710a90bf1e5690be28ed49e60495243905bc795a451ca90a95c45ba5e0f31e5510f72e22c840d8148cb5)))))
(br 152
(br 121
(k 9 31 0x2fc3dc4a8992dcca8a11725ac1eea98bf1729a8549561267589a89aaa65d854cf71d412aa69622a65c4588a11522542053517e9782dc969ee534850bf0f72c4d50b89531025f4b39764e8152a6953172544759ee9d85b9861530ad9eebc92f1862ac3dc7b4d44d49305fa365d83d9726595333a4f4c58b92e21ecab9992362345d93a2c4c682545892e1724e88b16eca85a49719a2ed7d0a9054aae46cbb17e6a84f85d9eea884f8b709533454c8b1862c44d49d0812ec6a8ea2b2968ab92d215130b726a2fcca92f10a3544ea561531325f88114216e4a88517325c2687926a4bc6198d0ea5449e93b13a7a84c8bf12a4bc4e84b9626995514e27a0379521aaaca4eb3827c429130d62c44c887086b389d2e43f8b5a925f49686aae2102a984e8b317d3ad3f0a888d2ecbf0b11760ca3d4a734c54c29cb922c24e54d371762accd0b11aa4f43a8ab18624c758cd46d0b1452464dc25e5d88b13a32c671d61d6a38a29525acbe92d12610aac8a396b2462ec5694927a22c978ea1a6588a692f2462c44994926e2a49517d10b28a618549762c4f50d312f2ec2e523065274a69590993d4ab40c51c32d030ea3dc4e85c8baa8a5d89f2a21969f85f5475ec5f56b1452ea2ecb49572a2c595f0ba8f515262d472aa27d5905cae276ce49512263353b1991969b91b1711526a8aa8a295b155624a885887d1aabaa8e2aa3d8abad6091afac496b2aeac91b1ee27d671471754dd4919526e13aac9ad2263dc8da5a1554dca488b172214328588a113234cf51272546a83c8aa94e5484a89f9525f8588bb4b423d1b19a858508ac8ac9722ec9d15217632c8d8c312a264bf0bf176698750bb152274f71131863dca896e17630ccd4d50f)
(br 117
(k 9 30 0x1a704fa8e2ecc1a6a4f4c68d52ae5c49992d29628e2be51d692a24993a4f8ab27a69c57d6f0f254424d2b4ec28e624a5b524f4959aa1451e4c30572260af27caa8f2dc827c790f41269a8b227628a715692aa5fc6e48f10a51cb9059d475a4a28d519c1e4a2af26642145492b0a90ba3549584a1623c88113a2d22c45f8a90fc11e9a9722565a42e51317e34c3c8a90f6b3854861af252c50840a562ca5e3122de51c4d4adafa4dcc5ad26642c9791352de58cad97313b5f4c58d49aa6e4bc8a7b321e5711952fa5e4c487326630d4505393ec68b8aaa4c81864c94b27a32cbc93a2fc2752f18931c1e4390b226a4ac6918925eaa89ab160decc8bb0c7132a389aa6e2f26a8ea8a85453556459c7b97148c5ac51d2f2465684fa7e12f2bc4087f2d222c5f41bcc788711a0de97aaa22c7519b2d41bcb30af1665686192e2a423c21ca914e5f44997612f2ec5891511614e618b32e409929c5489795e2c45d8cb3726a45aa465a52b05385d98e918b30979522cc4086534a6545aa561269b8538b5162d48a28b316a24d792d614e6188f12ea68568b996b162a38af10e23c4b8b315255a0615e55ca2a9213e0ea4e8811a62844988b15613e5c83aa8e2a41024e88f10e48c49856a8e4dcb50b52146a82cc478ea30c1a4bb1552645486995a0f2b89630bf16a5c8214439271324e8bf27c4f44e9470691323a9aa17227a5d8d513a5594e0ca0ab0671a5471662e4548590a727c699260fa4782645f89d5543c8539662a4328b912c27c7b03aa8e6a8be8a12b2624a48591862cc5c88d1323548104c8ea1c8508aa92f51d2309f152274508cd07229cbb31c0f26383f97e30c40c1323383a8931e41c834d6727cc716213e4f4a695907a23cab07516aa494e132568a90753549542c60c9d98d0de25e7b96b15642d1b)
(br 123
(k 9 21 0x2e45f85dc46cc389331c635234acac95f0991525689f15b44cb321e2a22e429c4b5131a12a6ab90f0b754443d2b0a94d419caba8a9184f53545415e91a5e2a6256548b931a43ccd9752b257d6908b12e2344083789a9532dd6906f24d1b0979a346d492ec48d330c4849a2a1bca913744cd78a75a4918499725ec3128a90f3b2674e49b92d2d89511535642be549b92f64bcaa9512d25658717d2de54c46d692aa545350b91232a52b0b1a36a4846c2d92b13a49a9e5d9334ec57c2d25249f15a31c898d3ab221e2ec898b12925b9334eca28aa8bb54c5fca987b0ce5549310f2e4ab843cad92b5bcdb88b19a64ca58b30b92ec4995348c2e2554a8a462468796929228a9a895aa614e2c44acb31452dc9f0690b12e4bb12331c5449994b2ea6744f4392922e55915b13e2ecc985312e564638a74ed0512b1624dca997913a2d4aa9231761765c85da6a5254d0692a64d427c454b72645dd791c5554264ad0b72e4264bca92176919594bcd3)
(br 129
(br 130
(k 8 19 0x5883d9a62a43288d0af23ca9810ea395e3a92f1022e42acbb16642c0fe578b11232ec23cb92561f4559861621cc9309f95930c55a5e51ca683c96232c859a628a458811452cc4b8b497612315a4ac53d4725e698699661ecb58872e430c5c8cb2bc3a8aca6e11a5494e1760565d4579725243e88b2b213d1a41c87d09e8d24543e8af2ec2e42ae349764546106f2142e50f2a443c792a215e15e5692a11e0fa2a4bb2c427a5d8b114e5d42487912e534665471665442b8b21d4cf12317d29627a918a49025a43aa5663c12d152b212b2a23a8d31722a45594d2e2156b1a161a61569792b15e5643aa8e0ea678548498ce10e2487510233419ca110a1542aca712e30ca89760750f653891996184578a910e14e678bb22a8785489954cc7)
(k 9 28 0x2aa1022a4a482a84c8c312d555aca68aaab22b29b867a961762e82ce679024dc5789d29a2a4ac8652ac26e409a629214e4c8cd1722c45a8a90ba2742acaf4ac15e2c45499e115664a68b997504621c548c7514a485d067554ab0af1a69b94b25618e564c32a61864dc7551c33c2e65d8ce2a4438b32de3426195a0d32bc6788115c18e3a8639872eccd9370875ec8d8639564ac56b1e1322bc558b495907a1f4c312e2a49b98f2363782bd4502c49e8a11169587b0eea295326e23c4e90f34c6647510f2964ccc688b0622cca9937156ac8538d31622749500c32749998b116ac88111a3c8d326e538b319a2c42492b156658478af2a421e234791662a4668870538ce9784c84c95930c438cb1d44ac30c7524c51421c852e41e5ad2a66382e4a70c3274668b325a6a4b88a9196568548639725d82e52b15a4cc3a96a4bca387d1422c44993a2cc438610921644788b2ae1dc4acd32a61a45a9371562a4338bb3d412a2bc6715a13a4bc5c95215a558b52a60a71664e88d15a60c348b13164bc9e88f16a3a85985b31c2aa5c97615619622c9e8b525e3a8ad176278c494d2a6544b387531a2ecac8b526628aaaaae67a460c32de54c870852e4469590b22841d4991560bb43c5389e1764f4508ad2362ac8b08d1322e811e62ca99370ee1f4a68870f62d5592745088b1e44983c8672964ac9e9a60b394e19c568bb27a4e8a12d22ac6999612d1724dc69a1e29cb10458654c31e4a71324a85d93d28e4ac558f513224c438d695a5485599a25651c4399f31665462cb524e25652c4399f2cc58cd301026588f292ac96b2e22a467923296538b543c564544564a73421a4a48d35549e8870ca4b4a68951ea2b2879860b22a4499721491ea959561523d45c8b515624c538a12a6334bb31d0b))
(br 133
(k 9 25 0x1e419c3a98e13e20455916214548332a896629239897a26102a98a9ae22bea597d2ec29623c3a97621c9387910a4fc538951325ac5d05d893966b388b12a29c4c97d0bb5249f8de29a2bea894b30615cc589514e265230baa4e4f4be92d2e252c9f95a13a12a29cc709d214558b125a2b412a5389589331c678a3a7e2b44f95217931c5694d3425649689d0932a482a9212b31c9f8930e62c45d8812a62accd0ad30e19a9f9631564acaa83c93a3555132c4f45889519a1665fa36b19472a252cba831d6324e538ad2922641ccb916a19631c9f06318e5f8b199a29e5d8b18660d6176658860bf15a21ca888f0f652c6aac62985f96f0e64b48d8d51622ec9b93b64c4ed831234ac32d3f16b2ceb9a1e1620a59326388b0852e44bcbb2366785d95a095274b59791764bc5fa9209917d25a6392f196678ad0fe132458611993543b98b0ad46cc996f5c4958cd28e6184dc9f13a2c45bc9909f5242c4cb09f30c2d44784c94e5689f99a2961324293f51c564539492ec21e4b45889330e52d6f5c49583d88b54c1764f96f0f64ac6585706919cac93d19a4b4ab2362964fc5998b0e61e42e97b2ce43c2d48290f3324bc3c82f0ee4792b2a61ec8d96f26e5c86696f1722d45393d16246cbf032653932a882696a14b29c610612ac598b904fa961c849ade17e4149692f4ac52d3d07910a2e49d31cd3)
(k 8 24 0x9514717622c5a83f92a28e255710f25b93f2de2745643c93b13a27652c992664149f0b731c52c919aa658639165d49b9510922665c9691332c648d3b1231024dc7903dae69a8b893507b2e496a2626a9f8998bb52426a5da362641ac898b594e2ec9990528a48cab8ac93532c4d51b17e6185a4639965ecab85ca561dc5788d0f6564478a716f1054ad5f2b6169254275592262ec6683d9625fc3d4b74ec2765ba6617e1322c45f8852dc63a3609d234618c995e2dc14eb796211e274bb09931c66a4669a1e14b06927c7f0692c4468b518e48c5c89516f2749684f8bb34a2d5592ac49953))))))
(br 168
(br 138
(br 100
(k 9 27 0xc599ea2850a9e29cb18891ee156b786f4bc9f93d0c624c458bf02844c96629cc716315e4bcbb13a4fc558cf10362c5154f0a15dd230af0bb4acb70b92a69d824663aa61bc8294725e2745584e99e2dd130852264f84089d84795e12415976132638a14d425e5b8a98a995e498632e650c5c8899431322e497a7625e3790328e1326789d0892ad1b06393b2ad0710327e50c8d96513e52c9e91327614250c8d93519e4f49d89f2268299607b54cb896716e40c4143326a2fc4f85719626483a1e14b18e51d0310551452d2b26a20a9d8bb10324ccd94322643c9e8bf30c18e17e9190712e21d351762aca28931ee44ca584cb120992fcc4a562e230d6b0c3284a187b92b18e2648394b1569d89a966186a38b391318626a9e94b2864f857d1317e5ecc28c32e21d4b488726e50c959952fe554a586d5944ad0303c93a27c2ec8f0aa06b2bc8984f1025c84388f1fc7b81e47b22627c8908f1031dc7514201b47b2748711313cab0751125f85081d8ea3dc4f8552cc2242243f8bb4d40c744d350ea1e448caf0fe30c9d0672444d43791e28ac488988740c4ada11942cc5088f1ee2245d4bceb)
(br 92
(k 8 33 0x1a913e759892ca20453a5e5acaf8c318e5fc9e94529650c9d95310a5d8b72360a748c9d8872ca2dcf712327687887a7e2a6274cf13541c2d6352919765950316b1232969793b15625e818c8abe2641b53d13d54c655454acbe85d88f10324c5887d12e2569a91320e33c2c69a8f727c48c990d31768784d49f21e32a6188727e594be847aa624c4c86f5fc4bc4c99d35a1a643c83aa64d53b16444c2648d95f13e514cc8c33ac6a97d2a633c8180507a52c3d57f12f6d4879432464ec9b93f256a3850d99296276639372e65ec9f97d0d310a878b527a5d555)
(br 76
(k 9 30 0x75840d891ab20628e638ee979431054fc4f84bc772965f449a0e2dc312979652864fcd30819a74bccf12343c4bd2b0aaae24ad3b1ee2364149d89db3a145624ba97d30a758c78a3a063ac8792b6a44acf719e20ab5afe1454ac51d7f0d31d69b891b322964f881a0a1a740ccf2862e29f90f6542462c97109d92226e978a2a562764dcb8afec489da1e13ed4848a0ae48ce8a3833d23654d8b124ec8d91312343c48d6b54c26e979051554ecca891a56dc85547514e56ca593b286684b8b3a62cda85d2d654c54cb703ab4e63a5e0ea1e8654c59772c697b5228ac28555034dc515050eb46c4dd1315333c2fc599ee2c62e23dd3b20e1cc829770eb30c3ad6f04b50c58c770c354c5f5130f74dc6793e1134ec95a1eb482ac618bf2ee44c69a463548297f2aa26eb184899e2568d889a769e864c9d97b2fe284cfb0a55ca289b94558c8398b2a65acad8cf2360f49590f4d43ac4f8c72aa52c9f9431712fa604b1a065dc4bc2c65acaf10a22d2313a29e638ab1dc25eaa93534c5b827cab2c68987594b2864fcbea0e26ab48919632aa31ccf0af13e31ca1aa61a63ad7f0a598640cada1e0eb1ee9aa3613e40cb195541579)
(k 9 22 0x274d314509f4d4be82e96f12e5ad3b2fe6a4eb12b54c54c959964dc5ad1b14323654c9b875a6aa384f86993a46d1313755450ccf1351ee59c5f9132861ee95a1e19a214aaa0a2564dc9e89794e33cbe8cb126818818b3853a0650ca289723644c4dc571233dc912fe2068790715534c1869191b26e67850cc34145d4899071ee5b8878f73541eea98899d650ca593e0eb27c2cd352463dc5a84897e1866984fb1e2d6aa8b74bd7906397d4ac28a46ca14d4aa8759561911629a97d44c24cc2aa618e2bc8d95310a43c838812742269786d2fc26a899432a62ce759961428180756753b5f48792a25e82afa354538bf19a5ac4e88b0b74d44884f9262ac27cb38c72fe29c58cbf3ac4d51b09f4fc3accb20e176819550950bb3dd055e468cb597927a46c2752b20e2446593f1561962bc9e9d617643c5f96b1d6af9132ce176818698bb16e4dc638bf2e624c9f9131223546590f51c59c7582c4eb2a61dd0315343c254d31aa2042445d95631c2c4b70eb1964e848a269188d91309a2ac41ccb1222150562489))))
(br 154
(br 131
(k 8 26 0x16221ca48c22e4878a127e2d430caf2fe1866397314f2dc30d531ab0d32e5231552ad6f0d30eb184559122de2243d1691220f27593218667891ab22e23ac43c618af36e8d88713a22c34da91562a6bf96b11b33c43d3b13b31c6055513b27c3ac30caf4cc48cc08b14ac554578b736e5fca9861a7634c9191b0872e434d2b64c7303989914e698b112323c5a8a998e3543ad2f12313c4389f2762bc8d9ee17f1cc95875ad62fe998cf1934eca3953246658659592663dc1e8559d664851ca99a61265689f2d656443d3310e554a78d79731222e4589334ec30cc916a13a224d487312236aaa8c9126564b79d616e7b92e25613e204478c763c46cad8eb5e430d55091102558bfa9a16930c448f72f24389dab248ccd)
(br 135
(k 8 23 0x1962dc43ade14e5f8890524b746c9d8a493a13a958b789f2c61ac5f9572465e4a39331e6538478bf2265c83cc9dade5fc5b996698448b922c578179674959552ae2f2b791b0bf524730920ee3c861352698c92d23543d08907a2445a99e18632c489051626045b8bf06b2bc6392e2464ecbc9692fe0c2458c92d617e4b91b15e7b82fd8722652499953236a993715a274bb9730f744c9988299e298999730a6538649131fc324c30cf32c6392b0ad2b2274589791e630cd30a9abe2b2159bd14e4ec578a12d64cc9591b11b26e44c4387f1864acc91643546389d187325231052920b2acae21a63cc8992b18e2e21fc112e43dc8982491313a698cf11354c95ad210e12212b2449d9ee31c659051a61921e839092328d51722c45089d514bb)
(k 9 38 0x17611e488bf26631cab9925fc4a8b107b26458c7589d12a2b42b9922843b8952ee23c4e8b53924dcd48d524c978649023342ed7916217e4c93f0bb256379472e617e66c6a9732562647584b96a274f30bb31c122798a115a2745a8cd1625dc9d89715e4acab08f1e655c6396e8d8498b105b8c746cc930c25e30c9d93d2e62c4eb10e48c3dc759e61865b89f18e3c82fc30c2de6195e58ceb28e1ee5da36236639b719ab482ecc929c56c2ee3d9532fe5d4bb56417e7592328e4ac2927bb025fc224bb0bb5643dc9192b1cc58c2b4bb2aa51c9b8ab3342fcf334c3cc979b70b35bc5d8b70f334c31d2b0ad2c4b90eb32c24c0ad1425d8f61d62b84519a5dc448b13dc4a8ab28e27408156444922284598491623241eceb27e4cc6685715a1225593e16616f0e6599ee274669321d616a5fad213e26658c5695b1163b8b31ea54cb90a38b90f67591b36e3344e97f26e54daf15335e5b84f9532362ac648b732c334c305a57727c2dcb1a6e132b787904fa6e3a85bafa13e3384492212ea384e97613e2c85d8b709f3343996f18626e979235e451cb4a3626e5f8338ad2e47b9a619217e32c9f0e65bc6692318654c5d98e898cf)))
(br 150
(k 9 30 0x61430c34caf0b18aa6398b4bc2145d89114e4385ca7a44c588638bb4bc1a8b90aa644498c96549ea8a30ad68b499133a6e42e94b19429c5c9ea18e6a82fecaa8a5c4d69a931a176b29370d54f4648f55646442c4d30c72ec7a89754c24431cc93221123d4899332ec95a9a8185a96e18e4f8c295943c51ca297e06a9729195929a324244b32ca59c4f8930b944cf70ac8244ab10a21c2ec891869788f16632a568a28d52c42446aa7a27ad78a740ca5858d2f17650ca591b2ae27c9e98e44c1e43252f15622ca593d1032c4a9897a264dc4f84294d226594b92365a49d16a678a58819455649e91332c2aa488555952ca1742bcd5165194ce9ad155645990c895e3f89327a0554bca28656bc224b123627a958a294e1aaa58f717e27c8984f96a758b58819aa53d4908da5e6b4af8599ee6044f96b2ca43c3d54d2b232267c588cc8ad1226b4b8a1e58c4e92f18544c30ab48ca10f6559d3721927a93d19533a51c7a93727a1755904e899186879aa21e5a89ea92a982c55940c156316104bb2b622cb58cb40c3244cade1e42154d1a62c4758bf2923dc5a8d529c33a4f497a8a2d46a91348c40c2dd534acf31912d258c1e4f516944cce95527a15431c851693aca58a6ab20bb1264e8cb0c730c3c8b317e2c4958a13540129664c8bf1622ec7ab3246c5919303c9eaac96a16a534354ca9b51594dca6abe5942095515f51c428c59a626e8784f8ae1b434c990992b43729ea565c85382e9422444989f15a6e4ac96513a2c6aa85da7a10a65863932142d68af9d6648a58bf28e69c9b9572ce4bc2d45bd551aabb9b95250b)
(br 163
(k 4 13 0x4bc699593162fc4988b196bc93f20e61ca793b)
(br 158
(k 9 31 0x324a49732ae2cca997659d1b1a67b88713e276af8a991b0b913e5645b96a3d469846a8a354f3097a363245d89311652c4a97e5545382ec508ad25e3244393705daa69d8698bb2cc34d333dc6aa0a29a54d5316e6444596b2365cc999872d2264c293f44c668952aa52c9d90514e5582a66489f1723d4bb1aa59c5f9332bc2645c9432b2324aa91331c2dc6684f8f312654cd315e354aa89114e6189d90532c5c444d2f192564af8bb2965549f9d602bc978d32f259c5b8731425d8a711a26e568950f21a64c8d53dc5146aaaa1669f8ab18632d0519a3cd2319e06e4b931c4890225e53c0bb69ca73422446595f2c634c63a8a25e4a855589355231b909948c3c94b236224cf0d524c246aa848989354ba91b5ac5145696b5a4a489b85986a976978c756448c678c754c244f506795e2cc468992ae63c618d31624dc539710c32b434c590bb31d0512329e50cb99b71265ac7a95726e7984889d09d2ecb48b497918e7a89519aa6a0614e0994bcaa95734224cb58f50f557c6ab125a4a489f17e2dc7b8b51924ec4bc9da9a54d2b0d516a316558b331e1e627c4eceb4dc52c79a7e07334d530b92965f88b19e17e1cd1b13b0d314b3ac9f25625630827d4b19c9198e1ea414c9137564112539811051248d8ad19e27cac8c932c5249b8448c962cca9b31495ac684c72364ec49897a465342246aab219e34c759a72f246c5906d4f5324aaae208762c155670893546387f0d53aca48539a62b4204aa995226354568bf2d4369721571dc324c70c91fc1dcd31e6a9869a565d82743d4b91225d8791322841767a94e61431d050b3302958b192a3ac605550992b41eac59e62a64587a90529a4bcaa91b2a669a061b51862cc8d8bf1d49588d08a2d431c9b9852b2b49793350b)
(k 8 25 0x19224c569232ae56c5890f0c930c2b4338b115934cb78d512625e29d432ec48ccd0558c340caaa7e1764f8568cd1122c48789713e4fc8da0e1a643c9f96e16321e4bcd31765f82c667a1e15e48d032ae266698cd236624b49960fe27c5d98e0ad48cac94d1225ecb289f1262fc5b9432363349793f2929b85bd0f2b23249fa761896c4b49cd3322ccca97954c9188d1622b42c9b52ec4ed5512f0c92ed7117e4cc4ecaa92333448cb70bb4dc4cd6715b4fcf7))))))
(br 138
(k 0 0 0x0)
(br 164
(br 154
(k 9 30 0x5e461c7584487516a2b4458931aa2ccf328e1aa54c979562a693858ca99ee9d8b48af9ee7246a92f2dc4ec7584931d1b12f27c5e5770eb15e31c4989d30c2cd590b72a64cc5d9471861d63a8a9af22767985793a6984f454cbf0893545784acf32dc54c9d0af17e758759860bb30cd346c4b459cf32b2555332ee29c1669e93e30e2f22ac618d346cc760419b0be49c9d9e617e4ed530f312a2acb196e31c4e83d93b12f2aceb04b9d661a361863acd30bb5dc538c228e1527995319a11b3dcb495f4f4a1875a661ee96817e7590546c63986186978a713e564bbad62c6a784e9965946790532c6199b2f655cb589914229c61d372be5bc5a8b90d623c32d1b12a2744384398e2c65b88da8e3341872beb497f2de5648d8b918e51cc785d20a54ca78b726630cbb1969d8a98b74ac46c4dc8d9121124f8c3a7613c27c7b0b51025d8b48950941c85685b93229c4d0cd18e5643597f2a62dc5a8bf266b282545faa62bc9105b97622c3e8911123085c84799a2844a8c72b2264c307b26618463895274d30732362042fd53132594568a10872a65a8d30bf2dc5aca98515531532b42d49f36653cbb0b72fc8d9ee1522fc9509532c5942049f0d32dc23cbf09f32c2b91b33413e284cd2b23245c8bf30cf343c46c2f222533116514b78578e65d4e496921e46ca38c315724c6488732c2bc4d16a12a4e849d1b31c27431cc319aa18a986689530c61099996b28a682dc89066b42a989332c9789d4ac7b85dca995f604ba96925e5144cc750a2a561856512b2742bc6199f46c5a57915355430d4715556430c30c7343c4cd4f34c5543dcc92562369d94f2ea5649389589d514979473ad07)
(br 150
(k 8 24 0x959aa85969063c854bd851d568442c6b4d54f42d61766aa16ba82d44f4d542c458819d661c9594f51c274cb022a16698cf092354498b31563ac658d3296859b91220925a8555542aa758c32de34c5bca9a5e308b7057cd54f4d68ad0c2554698c912e2a44595329a214ac8b73cc7145649d14222ca594f18ea2879a1e147147534559a12d630d0b13d354ac94512e5f829d2f0c7214498b91961aa678a6aea4f468435453a8e296b5868da12fc13aaa90228eba93d42c5b842a1e1aaa29121814f44e94b29a34cc28b715e43c5a8eb0c74bc54d2729e1d653c4994b21ea2a3625e2cc0ba46c5693d3cd5312627cf7)
(k 9 32 0x612365d95917e22c9f92f1262cc619c968c30c66d3f112334b190f2a62ed0308941c126d09962062ca9789323654c8793b34c68c17ea98a99ee76cdf8c90579a697aca2a4638611962ccc18538c740cc087ba767352b0559532ca55c1857115a52c6a96f19a5d461a5e56ca18bf13e58c838931a62dcac8cb21ebc8b585b8d546c3a8bc8aba061aa938bf11619616a7984397624e5f9471929b8c297b6440b5694bb91b0eab598531e236a39a72f23241d49bacab4851d6953d0b08da6eb784dd0b54c29e2a51b25654cb28a3a065646aa5e0af46c668b719e3ccaf9592ca9d8b494d3dc354c49712a640caf8f751419e8d95f0a954c6a96519615a81858ccf2ec958c928a2dc7ba962c62166585d22cc98753062549f86a91b2444393718e236a385731e678568bb52c31cc916b1969586383499e618578c1a8a5385796f2362a6a292f34c5e49f2ee4ec40c3556b2b227c32d4719231d4f16e1a65f82ed531a659cb496513e57c97869aee56476c69a9e2d69d9ee82a7a27614e1722c6a290f4ec4bc9d9a6614a69767b8d526e13b3dd1b20e32c154c727e28634cb310e5ac558b1a062fc24cc3414204b59d61a64f45595727e60cb594d20e5dc9399925e3aca1ab22b258ca58cb3325f4939372b650c9d90f33c40cc09633164ed4731a3cd8704289515a564308bf3dc879371792dc638ab18633c59897a0654c9faaa10721e5c44595b2c64ac6a8bb2fa20e3dc2dd773062a6d799b30e1a6a597d166b28839964dc64a8a40c9f82bc0a7324b3a8a4bcc39752aa55c40a0641d0516a67832d0325e34c9e9071026181761968790716e60c9ea8a2cc6688797e27a488a99a655c7b98119d28633c8398682ab22a64bd4d0d52fe4ac6489f16e63c5f8b52ca5dcb197526eb589ea3627427c698d52e2554488b519230c5d87529a2cc4e8cf4ec2fcf331a3ad33)))
(br 154
(k 9 34 0x939765eca187527e56c558c90a932c9d88b065854b5e938baa7e1ed530bb61c56cb90cb2fc1724e98625a6a4eb0eb24e63a262bc1e6324f762c2269fae20ab4fc799a62ea4b4ceade0caa7e26e93a2627a5d86998e27ea98798f725e5ac9195b16e31d6f15e29d7f2aa22627e5d44594d3161ec5f9733ccbc8f525e674aa87aa5a50c9dac624e6682e45596744c6a8b71ee554578a71e69989995355c2254519e0e648c61977065a862a4d69652ee59cbd96b2d24dc9f9b762c59cf71432d25acc18b71724fc9b97318730ca7a76152b18b493f2d622c6384b996898a28c30532f24fcb198b2f6918c712a1768987f54c514bc95527e53c9b8cb69432d270b13344ed6f025c61b3a57ce5923226679733366ecbd96b27655414d5329e50c6696f4cc0c42249109e254604b118e5a44e8b784dd6f4ec489321625c8bd99d1e420461d3b28a668408b71622b4cb34c1cc4ec5148b1922b4439523344893708f1ec2ea328a985657c4cc732ec2ec811530812ecb90f717e1e42ec971722044c89535412e4f84499a2ec6a87b32c13e6686696e1cc3d4811726986581c9762e4c302ce3c9272ae50cb58b929c6a93f2a6618a934a1dc458ad16a186898af976176324f710e4e9e68782de699810a64ec6799510e48cb488f28667cc384fccb355551ee5d4638b92ae12e4fd7f35228648c99b1609730c5c95319e246548399a61fd0f0c3055902aa844996668b788796b1ee55cb9aa693848ccb06991687845a662465bcb99261eead8638a99969d833cc350c2b469956a2864899ade25ec59d613331643c4fcb7a8abc9572d22c45a4f50a960430cd55c507)
(br 157
(k 5 22 0x1651a64f4e4887a7e3d4bd93730aa290b31a1d44e8b116633cb594f1d63ccb8913)
(br 150
(k 9 26 0x1330588bb6746388b19d52c52d6b31a1169e84f48b16243a0611e5b8ca94b2f621eb596f18e9f89f8b13dc6455708b5342eca690f27e34d1318d1ead4822d032aa75840cc39a72b653cab94b26e554cd96328e2a4568cf6fc4f83d47593a594699a726ed48bf18e3dd2f17f29e13a35a7a979aa6b432a489c52d4b4897b2210e429a913367437a9ea8a25e648a2b920994f58d054a5e5889fa1e8195715326e898a993f27a25cb498d15231c4f9133d413a264215552ee8185d9aa1aad495f1036344f8f55344bc5dd9d19d56ca2963087156514eb1234f49b98b10325e5a55351c5556514d3dd6702ea8e0b2a8a324568a92ae1323244f89113aca87b9ad2ca3d4c8a6611661aa628e23d030f75ac5d4b5a6e2b6658d6a46322bd8a397f4fc4fc619656a50f0a9a7e898818b7116a687a9034f453ca3a5e798c88a39711554fc9d0ca0bb4dc799ea6746458b09f1e6b787a9622069e865aa62963d49e94d33c5d56505a95634c9b8659aa21461813a59497b325ccb194e13edbaaa1a67a8cc85a9aa1865d99e24ea98618cb5bc28e27c991ea0bb5349babe1b43d44eb160f22e65db226385d8eb316ceace19e27ce18938a94fc6189e97629c569470bb40c698f322c33c9e937196296b593f29a3d42ccd51475d47997e08132c6195317634c5f95717551c62d9d43d0b)
(k 9 32 0x28610f19b2bc32cab49c49d7f05599ea383c98e819871a658c83849c69d0f33c5f8cb2c62dc69887a0e5ed3315f2467b8649632b69f8b3a6e24e5e49197b13e324598bf16e31c838f713359c9b8251860549f98115a0c5550a983c99b2a65cc9face2fc59ccf007152b185d8660c30e6b3ad21763a854c7531615a408ab33434c8b42c4b96f25e4cc594b18b7891ac61d6978ab2d642d67059cd5156b199e2de99854d3325c5acc702d1224cccd13f5a45c853853ac6a386389baceab8c58910da414ab98b2d657c6380e2d4274330ea24c53ac614ec78698be19a5557b0b1972b483d5632a4d38b48af5bc54c48957336999760a9a0a42c51c912aa29ccf1d634c8b40c32c2ed0315f3acb18c328e22cb7a4e0b7855d0b62cb59232aa16f40c9914d2165aca79232aa7584ca4e2c645ace57ca719a4fcd38aaaa61568989b92e14e6a93317e7980d31223595e1a6539a70bb1bc2ec7b10e55c264c30ab0744bcb30a932c19eab91620a34d890cb17651c4593331630c5f16716451ceb1671766384bc453cd0313e324568638bb1963cccd0cf18e3d4c0a86a28b59432fe4fc9394d2ae3347595f0fe3cc979ee1e62a67b96e9e831c62cd397713e2fc618c70cf4fd052d25bc206829a651c59ceb16f3cc48c6050513a2b44a8f7514898b18f33d405a96930e48d672de54d6340c2f8b3a66254699551ea3dd2f06b0cf40ca98bb13e5a4af9550be8588296e9e9a92fa55c8794b10a67571))))))))))
(br 129
(br 130
(br 152
(br 97
(k 9 23 0x5bc2bcad155524932de5cc558508baa9897b0609654c7d1497142d631d531724aca296f156c78a988a362d081663689d5ac5ac63a921146588f1565150b14f15e54d7712f2ae4fc9e94f35a5f4498dea888b10e5d4a594f1625b4a293d15633c4e8ad2f22ec748af48c664c69511d25e45897327aa68a98b11165a4578d313e27a2654d0b213e749c514d68424d8f018a9a274cd98228abb82acc72de978508ba16643ca28650c14ac9e89d173132bc8ab15a9192a2e613a0eecc92a27e5c8af1762ac3693d29253d5906d1a73045c8b11764cc579262ad6b153174d097706d63c53d2f12f1bc2e4958ad0b329cd498910e3a457a46332a683e843cb915a2bd231ae27c3046f06f5a42e45d11424c0c4d721e2c46782b9a613a5d87495e1622b4308da1264b83a05d2e4428bb18e234508698fa2c835235dbd34a0eaba8771823c89ead22ac5d8593323a559018e4ea1625c3b8ab15e5e56b34a724b694516b54c2e94d2b2285495c435c6642649f13d2e45ccd71962ed592fa2ae8792b28a1325545092b25e2c46b8ee53c5683b8cb04e8ea95829cc117234c5acab8a131cd70c11644ac9795927c15eb595725635c748b913e32cad0ad27a478ac8bcaa64bcb583b2ac2b4b104393a2b43f976b78b593d0ea1ac4f98b1760b6514699832461ec6789f2b41726ba5615a3785d8ad23c9305e5512aab98a8ad23a4a484e85319656c4a8bb56413eb9a7e13a58d4f09d1bc1dc970959562c4cd1f535)
(br 153
(k 6 19 0x14f14d2a2d697716255cc5a9e1525597f1531729e945332524cf15548ccb8d48a499e56853d5724c33c5699a159274588bba4649c669452de65c4b8c11268792b)
(br 167
(k 8 19 0xbe94e2b42754709911e1dcaca462e44389192611e60814e8599655d8b0975ac23c458b92f64acbb96b126304af042d7d2e4a29351826b8a299a032cdfa1e58c5552b624a3a465f4a49352b227cc72e49d27c4289716b20c22caf0af62c698ad28a51c2a4a3962316ab825c9d1162bca38b132c55ccd15b31c27ca38b12aa3e99e15769cc588f12e5cc588cf054a8a2aa58cc752cb5867a16166378698c71452f0c71521fc4b95912633420cc111532c2b65c88b34c20d2727e1d456834c990ea284298c71966b822d6b2bd53)
(k 9 40 0x878d303d9524bc3c8710b614ca493a2845c89710e15c0ae9e87b24c8795b31c43c554ab1422e44b9a724ed885ad3d28e66da307f2aaca83f99a2948590614725e42cc727c43d870d61d45885e4ab2bc27c24d5510e5dcad86b16242cb30338214b920ca4879152678aa8ea0835cc57a1e1fc4f48719a5146088f13e4581564e83d09a2142c86d102524388951722a24995b21634c528cb96b51c43d871164c88599a1d4588bb17310e25c4199e3083349915e56843841a7a1821729e8670a64c9a912a2bc534b305ac932e4a385112a1b4d396f15e204598c126e56865cb921e52c2c9a91022545299e13a2ec679870ae51c578d328a4dc6396f5cc4f9ae0cd0aa9662acc709f2e4438972645d85585312a2946690b0ab5cc588b3352678fa10e24c859270d72cc8a97d116152668aa8fa2168793f1622ed2b06b84e98223c3e8a9176bc8cf26e378a999617222c6090b0cf15a216a397715eb98a597348c598639765fc2aeb994735c5a4cb0af29626ad398b4f41722bccf18e18e5d8871261ae95857a463125584e94b246454a69572a21f4ac88d18e658d38cb1ae9e85592b5bc58ad62e60ce0ce6995a15a57857aaa15e5d83da5621c9ba5e15631c6b8b119a2ee2bc6b95734cad85691625e4f4bb0a92cc33c43d8b19a296638d72deb98cc97d14c152be89e95655c6390b32c2bc4393f1820dc4c8cd24e2a41f4b798e1726b8b5b169588592f0b335d3761ca7))))
(br 164
(br 154
(k 8 27 0x67aae2ec22b0ebb9372de62cac849aee58c5c9973524ac9e99b1ec22c691663345442a66791665867b165bc2ad1b5ac61c3d8ae28662c9b93e514af84f8579262cc8d89126446c5d87b1562cc5dccf34c0ea27d5326e56c5ad4730e57c6798e3165e4a2a5e2c631c698af94532c35d5309f43c43d6b1714bc544b1ab625e95865a8ea7853827c979722faa7856a8a2ac9e95333c95997336998554544bb13e3b82647732427da109233cb486115619453cb90a12b2324559221aee482ba7a27a1d52b0a72542e41bc2e4d714e5dd6f2b42cc5385c8991666b85caaa18e35c4b10f23c4ac9f07b12b27a219452b203cbb1960962be5c9532b6514bb95929e64834895992264aa95614255c6b8a724470456c9308a2ccd488b12a5dcad274c3)
(k 9 32 0x153058d6b33c514a7216236a395f4f44cd2f0a295a698599aa1531aa13e51c5699e55c5396f0cf13e5ca7a27a3097d2b24cc87a9e09f19e9999225e2cc99029ccf4bc438932be564cd0b18b1a8e0f4a88a521617c3a8a394e34e29c611962cd3d2aa43c6498e6796312661cdb9a92fe5c4b285328e46c3786113e34cb78d528a57c5152f0ab99e19ec38a74ccbb833c8d9812de5146aa7acb8c72ec3e82c6b58b909f22c118570b95645c4394f42e42456353c1bc5788f13e56ca995a2b2be8b18ba25e6495521e618514b398622446d9705799e998c915228a43d4f14f61c6697728e9f82e45ad0b2a2244408b329a1a68d8aca8a1a65ad531aa1261726188314227cc7035972a38618de29e30ccb14517218651cc72a2538859531aa5bca295f1a63166197613a366564bd926294a386f0c325c6988b09d46c5db0e0599165d8ad17229ccf0658d318e2e54f14e22c5155313e57a7a1f4d19ae0b59866b86198e296538b2ade354a289f14d4cc30d771454bc4bc658d353c5ad474ac26653a86051d3d13d604a998e21431cd53321665497515a224378bb26632c6687d5e537))
(br 168
(br 138
(k 8 19 0x52cd313551c2f2be99e15f22d1b0cf54c6a8a798e0c953c3c8b49a697835d4f27ea28558cb2a62ecb5a8625e48ca388b2b652c4896329e43caa8a3a864fc990bb1163046a8b309f1e46989918e244aa8af8a735d3d19713f3a44fc8d9925a4bc84bcc92c65546596f236a78b8a8a2362b2d196b2b658caf979664748871dc5084faf231c4e8489322b25cc6389d2b61794f14f43c0ee749ae5a41563b94f3243245e49915625c4787d0522f28789f176244c88e9194264414d41aebc8a593e3a422cbb1820c1264590912c4114d52d29e9862ee6a4b193516d51cb292f2be54d37)
(br 154
(k 8 21 0x17924c3e8c715623c6586f16661caf1662b4439870fa1bc5097717632c558f60cb1763d94e2462acab91b1962ec264891d268c3e88b34c32cb596208b3240c47915a224cf05fd472acc998b2be22c6b8b31962ec51ccf2ae4f85985ed7729d2f0459452eabc88910214eb78a29d26a463863a5e5654f0cb0bbaa651455af2554cd9593523a44ca661551aebc95905e47b1164c9530932b42cad63322084c88b284ec8569792ac1e4aa99613e2ada91910821dc2c8a115a2c4490d746c5d82b66388712e27d792a613a5088b0a7514194bb04c98e3b829c30af22bc509560c72ac2647b6a429ca799618e8d8593241922e635d792649e8490821ae4a8971822ec264b15a414235c770e616430879082194ac94f15e29e5386b9321ae1ccad0ab81e698bc98215a4f4b13a4c3)
(k 9 25 0xb34cc25ebc95e1925d8749961646687557934c638af969246a795915915921654cabae2a18d70e915530d3f12314f4bcd094d2ca56454d7304a91299969644254569652b257c979bb0da9b87482c95919e2acc494526e538748da1595aca794522c29ce928a1765091b1562be6388d5c46a8a693a156589861842c4ac88a6446b9ae4a883274618930c4790b32945584f9622ec14a3c8a122c1664e8ab1762c46d08b1422c45d8b21ae568511593045c4588ad14a1b4615e424854cd70d730c9195513e4c829c930de2be53ca992f09115a919d20c73a4ab93715e29874b1218ed083c92311435c5386f312644610a715e6848b04e8f24dc6a88b2a6ac8284aa8f24a82aeac94f25e539892be54c309812941bc4918f10b15629d5909318e74861b4253c978a50c748c9961430c7495526e2b44c84f9969982c4308ad0dab88c11325656909929e46ca99a114a3546789192a44a7a1533a40c4918e95c45085d8d30d71622b4c326636858ad21ae124c10d70c2284b494a1633522245088f26e25c558c715334c6d25e534c68a52642d658c35cb58b1a162c45389f2642c489246bc92ad68275a91126d4ea8ad2aa6445087d29e5a44c895010499182d48896b481)))
(br 172
(k 9 27 0xc2a4e2d6b195710b29430cbb0b1986b88b94f4615470fa1a755cc59452ea5bcd49772b65c4a71790558a755c5c8af2fe9e8a2aaa30a5d861ad65c5730bca1649c598859765a4af853ad656c3e95252c2c622d3d48c2a431c55cdf9630c4c088b4f4b8a9a28a1824ca8653c0b930c6a83c86197212474881274a3a7a33454a7e0af21e53c4f94d5c533147316514bb95f2a65ac9189e89f4cc5ac4f52726e21499a9a1f40725553d30c13e999370f251c858750fa30c490b2324cb0ab9452ee57c3e96f32c9996b14f54ca68d51262ac648cd1724484a8a919a684638cb32acc85a4a294e54c27aa28ab0f62ecc3157204d39772be56c515470fa1635e54313f53ca599934c0a96dcc595f1061043b84d5cc5d430d9d2aa999a10775944cc6d17720459cc29571162ae999a9099976c58a98c358c58c6f14734c17c2e5670ea6aa7a53c0d728ac588f22c5981d49d30c4f54d2fa33464a7e133645990fa6782ac1561aea2aeeb995533cc28752de4dc6383da4665c9e8246638d71ecbb93212632cbbad62ee5bd4f09915553c2e4d304f932bd860ab61d434c4e95e18e55d3d0af2ec22ccb15633433d3354c21ea993d2aa16629c5318556ca78cb09d2ac27453c9e9992e48b09d1663a8328ee13a2e5c916b3625fc9e94f24e5d4a69875e4172a7ade0218910da1c4578b31561e49d2662557351414da119a61a6a13330ca18d714e2662d6b794311a594a98d553c48dc12ce1532ee35c5d56f4d4bf963286354be9672aebc96d1430b7aea58cbf85ca869a84d4c3644b986b923224b6b2e266a581dcc315553d3f28e1575cc50c99af26254505d54f4d5a90d30de264a28459861726b8a398e18e30ca796913e51da90c313eb78afb1212e19e459b734e2d6b38871a62646fcc709253c4894754c3a46a56f1126245c4d518e264754f515)
(k 7 15 0x31cccaf214ab885e4992a4b6a8a29e2de6597918f30c30d6b236b589915e51cb79c129a5e4c29ae172234c708b14e54a7a21615e61a7e1862bc29c459a61866589f04995a2fa5c93218635cc90cb0d709f2b4c330449c97152073264548a731d35)))))
(br 121
(br 107
(k 8 23 0xd328eac8c925662cb791b1aa514565152924cca992d26a2b44c41511e4652624b48a93528aac8ad256658a982e55b1660da2e50b1925ac6a96f3165249992d0ee4d4a9ab261853cb90c925c968911664ac378d515a32c6190e17226a5e53725a12a4c553159454564969aa46cc109c85c90eac845a5a42c555152362b49596a1592bca889d15921621c4b94511651c4a95315a28a988592361a4c30d352430d6942cba93f2de4cc5d56b2f64ac3086a8ea46cc097103fa922bc3c8b34b48a8ac94e5ccaa861ad25a82d4d54e40d6a893128e4e4b49371025246984f3365ec3d92b0ba46c1024c8ac8ba22c2484095a3550b04516a4dc871352bcb913709909d5ac8d94d0da234b311654c618b98359aa154ca8a709e4dcb915116b525690870aa568af13508b0a75246b2d4354b288d1120b2c29531e442c8d8b953c2a6359354cc5a414ea496624c3688d15e2923b88b1745249b92a0ad54d313053d)
(br 135
(k 8 23 0x10e2e44b969292172988812660ad21d6701b44c8b15f53126654c565451312ecc291510b25454d8b0875245645c9452e62844788b0a70a6284478f22b53530c4c40b527d7528a5d85da2a6683425d90b1262a466ab259cc90618a494e438b12464dc54a7213516a514619332ecb383e8c34e44a8791066a83246194e1125889508f3345645f1aa20caf09d26213a4d4af28e22ca184b4d52decaa9e324bf96928aac85791213c5d8c108f127224b10a911235814c6186509d6144b88b1331624fcb48811164d4a91823c9496a42a4ad03291e6682b53537665cb385396326251cb386f61c9c88f1763353732c2e42e4b127e1fc2625399614e9c82e4a730c5d85d96a0cb1e4a98952468a842c9517212a6191e26e9685883792a1ecaf0bca8a54c9196f16a50c4dd35334d3)
(br 87
(k 9 31 0x23609191666976274398b905c97624cc126a1768da9e28a9a82f9564043a9530e62744a8b149c22c8311e2362ac9c95910a4c4568b910e23c4704e8de2b86491b19c304514cd4cc16226a668331665d88365c0ee459d60ee6a84f5271233545599625a4f44793926a56432c9d1aa2bea98b9b2e0f64192325e3ac530cb11224c514bb16223c5c8c910e2365992f25c2ec2c437996224498ab116324668b909513a24c5c8cd12e5988f61c2ac8d8d51352e44a8b111e54c669320953546688b2ee4bcc38c116254c54c669561924e86591e2642c4b915b2be8da8e1622245c8930772acc392b0be20c2987b17632c4f89734c12622c4689915a6489a9152b60f64388b12e4b4568d332aa284393a4ccb5853c5693128e97a565d42e53d02a8f2608eb04e90e27a22c4396f0b21bc792922a4cb0652924d4ac97d13224c6085725434c731621964f44a8eb09e996bc88b1264bc5c91e5386085993a2acb487f15a2c4318952463348d9471a654c354b90d329cb512d07f0992e6588790ea27e6989d12d0955649754c568559962cc292bb82545d5340793d34e595bf0515671271754d36e69cbb8992fa4541cabe27c6485d8c90972ac8da5e2a63242e8b321c2de478d52fa3243a89793ac3813a9396622c558bb0ee2b4658c91bc13a3257d25e292b794e22a22c1224793929246cbb30e2b6b583fa560d35647512f2ce5649ca022e6095142b988730646da311b5e40ec4730e202b584aa563242ec5f0b14b4ab0953ac1d49c8bb35415c8d8c913209c5684c91e4e855843895274a487515154c554d515a18ccb021a8a2561d84f0b21dc5d94929d4709d079544b492b15a284be9451594c48d8ab09d4f434848959142a4893a7217525432d2740434c5a53d51c524608ad2ec514c91690fe29c21cbb26612ea987b15f46d2f0bb1562841d91b0bb51ccd4d4c3)
(br 83
(br 105
(k 8 24 0x12a0f29e93926a48c458ad1821352e4b51761862e44c8571063045aa5e1512b2ca94f5bc2b4cb0a78f225c6081dcb92ec3a89114210b2e48f14a5f45a8952b622c658ba0691724e43b85692a0ac2b98612aa4889116558ad87f51c9592d2e66dcc300e07c9e9b119527ab38970ce32ab78d3b162926549893914a24ca19235dc1fc5c8cb11650c9194d0dc6b07710b53c918a513e1d42b94d12a3046592d16a588ac93d4dc2fa4dc4495728666ca789f2f62a2858cb2462ed590572c4a484a8959865585d92b13e58c4dcab12a97856535286524b39015bd870358b79354ac8592d30c9193711632c7312f26a2ecc289b9672ae5bc305851752ed3d1963161a43a89d15659c8b18b2464dc2b8752ea2d4b10b10f2404ba91526acc85ed2f5241cc51cc31374bc918752f626a658618aca7a8588b08f53c4bc5297b2464d45f0cb3044e49d25579)
(k 9 30 0x4090e1ea256116b99721229e84bc4f9934d43ad3d4dc42cad8ea25e96827d6f5ac5bc3ca9e25e53c5493a5984f53562cc12664e447945027cc114a2b4ba90e27a48c2b5872e53d15a1a4b38a510a284809152624e418587246104ab1020ca316649730a12ac4f8a510a2eaaa8564c16849181b8c5982156438ad2eac3a5e0ea1854bc9e87515a214468a10ac20b2a1654f4ac89a9472725cad630e5254f06709a94f27a3d43aaa222c938a9304b38692624549c848cc12e4db93a09f2924549688b26260a6610e246a7a8a23cbb13926abe85654514524e59c3f8750b89855153d1273057308e09d1acab1352ec26aacade52424e51d3d0f669ccc96f1922644f4c10fe1d45685d8d62156909d182c382a8a398227450899122438a38a2885a7a4ea5a0972744f4b989711a2e43b8a2aaa5585588522a4c43b94727220896a9253c5d4104ba87f62ca796f15a524bb16f1bc1bc55a662a25bc6098519260c5084f90a5244c8795a40ba2749997623c4c8870c62cc7b0b795130e13c5086f0e62e49d4ac1f44f89125a23a5e0b989f0f62ec26a62534a29712664e4b48ab0ee2e5592924d57d30c3ac9b9451522e42c9620a10eb16b0535f43090b25623c6f1e4208150412049d08e142558c12d2294a48ad0b226491898a6e1d65888915222c9508726a4b4a48b38a9224568c32d64cc4dcac9392624a861d392f260cca96b1024c4299912664d4baafa2ce5654f16209d15c859471422c4ca94f1864782246495125a2c4a4b0a12a569561b72752b15927266c254ab29213e6089111625c4d5550c115626a4f8451391664e8bb10b18c40a6e9e99627a26a1ec9188b0b9204b325a10ec589a8d2254998b122a274b5))
(k 9 24 0x1451aaa48cd0973544e97d2562ac8a9012d4b30d22a4998891162c4a9853d330b12d42c5270ee08f1876ec9b86b49c4dc770358b25a8671275ac5599a26e22c8708126a3481ac2fa6653c498b110e4c4c10d52a4bb1371d627a5d88d2662553912f0bb25e5a4be8a12d40be5d9161e45890b2e42be9984e42055957c9885b15366d2714d5dcd781f49d61c49cab0ab1bc54c3c89525c4f53704593a5146a88f1564dc8721665827a4d4c105f1d69786f06e1e43e8871625148096622cbe8ad152334a993212b19a514c39310f62ac60aae2c44dcbb1531323b8cb12e698275750c290e26249c5ca160d6a697d08f54c274cb07725445ab20791bc5346b32e69cbb98b0ea2ec43953172b58a984a93a21621c6b10b1242647f17612754c858b21422754d1451a42ec9e97227a2541ad2f08753cc397d202a490228a2ae8a82b47f20223cc385097642c8116f53424ea28de6680cc4393a2ae2d95f0de13a3f8d306e0d65d8c388e10e2545c8bb1161dc4f4791424b8478ad33414c0cc7712edb86693d1535643793911e61c7515913a2b45d8a108f3342ed3d09d4ad274d4c3)))))
(br 133
(br 150
(br 181
(k 9 25 0x49c1d4d72aa1ed3d19e0d74f4730989768d9991921bc3e85384b96a324aa9a73322144898623659851d1b22c2d4638a952cb785a89ea926a9232925386f0fe3249789907f16f52c9e8d530c448a913d1aa16aa594218e126538f629235cb79531aac98274b359c8785a8c71122945399e0f652c970c1166614368a921e2b26792f20c19e61c878c12be1bc6186735cc192b2ee29c9399922c6b02e94e6584c4a4a7a758aa8b52ca704549751ea664b489f854a7a52c368ccae25bc4f4c5b2eac833c8b2242a261a5e1ea808aaa562e2c28f212e458b90b2354549ae2249186087520c22d6719924c2d46b822cd72e4bb0608b525c5088914c24c5996f3725a4959831aa2ecb38c22b23e85c8a4ace878564b52ca2244f85c97643c3585f2a2638cc889404564a1863a92284a38c12a29785a86a99e378b282e5712a29e8f51835a41ae9eab20ca16a4c8ee1ea31d9914927ac28a492227a5252b30c4ac304c329c354cb0ac88931c599d6438cc93115a404d391b2d22a45998b2de2e495947126614608c319629cb1)
(k 9 26 0x6642c427a62ccc8f521ebf92f5c45347b0d7125591596444c5b912f5a44381d57160413248d991ae808ccb0a18515921e6089f0fa9b8692e22a45c8772de46c51c4dccc98b5644391b2860a75648085f2a26154b0eb14e9798e13732c610c73541893048789f4dc8d8d51523786399205f29c29ceb25e324358b110e27c6a9320bf8c752d4728630aa69772be17366472d8b29621c338cc996ac9ae34e4fc6a93d0c750ca895933d870b38d327a24611ea38a5126a98812d4a29511923ac8b0da5242e43044514b27a5fccc88713d64c5bd2f1aa5448d96526457c6f14b2b2498264451a4062a898b324565750b9ab22aa51d3d13d2ca5c9d523632c565ad0d225e648a289952c3d5c112b5a413e4c94b2ee60c1e55935a2e48da62246176acaea408988a29653825d4438cf16a1327aae25a495a020c91454045a88a5a58504387923c2a2479722962989ea3632c2e46925e4046042e5512d2648648992b49584bcc96146d09313d51cac95b1920ea684ad29a4ad490ad0aaae62b52f28e4ac9f853a7a3163d4b912f2aaa8824d7125e6a8a596727a62d85159192624530811734bc5c8ad34e4049f98366451c6ab2616f31666443ae251c40a6220251d1b196c382e5594f49785ca8a4fcc99752b652cd39652de2b2a88558b93d45692b03d46a92f114996242e51b196b88d49991a41b56916961452cc9056a5e53464a02ca823c67a8a0d22a8cab0a5d4c38cb0ea2d4b791b2c4c3))
(br 152
(br 97
(k 9 23 0x17515a28458832a22932a282b5751d44bc3c95955429e2b8ac93d2ea25cb31562149d28a1562e8cd15a4c850afa408608ad0ea5f4acaf21452c45682293a1d427555169704304571423489788794523c5c51b2fa075304c70428ae3c86916459c2049d14d03ea8eac8b4a964ac0eeb8af24f4c70992ac264bc85746c256a690f27ec596a33256428ecc9022f2a29b11451844597d14b46ca8850b12d085a84bc7510a35cb594f29a2b4992de32c2d6b4a362d2264b78c73d41326383f0a63d4be91b05a98e334851963042c8f2208228b110a13e5a9d21ea5f4588a106393240b5a0ad0d21e57514227a31ca28ad3d4748a290a2c46d0959320ee2642e89716635cb534a246a2851cad27a1dc8f1792fa2745895111a5157512f1712146d0ba9ae8d9ad2e42749781dc871ae5a86b2aa25e56829e29d755ac97a962ea748b78ac96abc8c712f4aca2a9216a1fc4990f1423a44f94709329c4b8b129214e2d4d30b528a478479d62de608568a792b5f49d0be9952aa4f44293aac8cc8b496a2021f44b87511a3c89f16b0e25983c93d0ea2cca8ab22028d89e93a14d1e429d59166274c10d20eea498e16a5bc4bcc712f3344b8b11162746591b2ac95)
(br 167
(k 8 22 0x5a861c9d28a59854976cc94b1550a92edc52922d6335af0b360c19cd333c498528a919a58ca39013162ec3e8b52b224ca70b512a284598a72d62a45689328e4bc970a299e18333d010832ec498a719a1b4959472c42750f0a394d13aa28571552545684e99e14e438a8ab21f4588cd14d54c8d9962a66096f12f0b89062ec1947d162679472de2b44992b18243cb909d2a65342ea106aa97254d6b27a5142a4cc8e92a640460a360cf2d4530b32b22d4a58c128e29c499a62d6274670a68b515258c3388519546ca99a528a74821d1b2a65653d0ba8de22c6114913c5f4a72ec0950ae53afa46ccb35c2e4eb)
(br 90
(k 8 23 0x28e18e29c34d471dc4dcd719552c5ccac8ca1695cca90770ca678bca9a0a69a64c96926e35cb394729a2ad9502cb2a478a598e2ecb192f5644bd550c70f2549ea29a9583b9d632a0e6748d71d63345495a17952cb198b246554749694f4408a9833d4b46c54d6327e2024a849ccf27c878a73321535649d1993042e56f0bb334498eb0d709924c8784397621e2ecf5256638758cf62d6b18e5389916b21c5f46393e2de608970d34dc4589e966132b493f15949c132639d618e34c4f95615631d2f04389931c9f8ad10622c748d333458cb49272ec52d1b19927e52c21cc715a6781e5712aa5a49392b26e56c22d4733221c8d92f15527a228a52e433cad9692de554ac92f13e2e4264c728e1768086ba6e2d69f86399a2c429ceb2a58717d0bc88124e3ac74afa5695929a4ad49)
(k 9 29 0x1ae2e49f9472a61b4a48851825542c41a632a638cd2d6564d698d5e4aaae60ee2c4b90c71045cd873526d4608639551452a4698a530e9e82cca91821720625998e3aa2cc5c95935a294d31991a62e6b58c76745a5495d49913d15554cbb054899304b79470ee62caa97d26e23c5294515634c508c71767a854ccf1263045d8524bb1823d44a8d319e514599ae5689793d18222cc58cd1765f52b14510a2549e88f1061bc5c8c11622ec569d632c19aa28a91d612a608ab17612a6b87590a053179194952e208f51c97a8a638639022ea2f24c8831d22e45d94a17d52c410a10ae3044798b19e22c4189913a4dc698ab1622ecf52da32c35c698eb182274558cb16b254408f52b49585d4c71723344c9b50c74ac65959554342115630b8ad6a594d316544d69590c72942e481175274294ab145654da9554f42b2b99ae5dd372ce33cb88a59d60be558b4b6a1dccc88724e58c41867b164fc5b4ad05729621c4a88313233c598cd1475cd551965e4b494727e20cbb8ad1a6274f52c649cc58eb10e2ec658cd162164558e95f4554b90d31ae2e4b49474ac294638c592a554a5a7ac3832c63ad6a494e1ea2a4a48b5831ca73d4548bb2e23ac3a8b5b2e525751756942e4b8ada19554c8b0b314eaa8b5a5632c7d))))
(k 9 33 0x5c8bb0a92d46988f1654dc6689b99651429ceb0b52e22d68d9862f2368c589b97630a6b8950d76fca98bdace27e379b115722c6a9472aa10e2a66b98b2be634b38deaf628eb49b12aa4c9a30bb5ac4fcc32e205a8f514a20c9f196354a98b90cf11eb3848a4618f106b38cd1ea1d4a762c31c5389d29a354a19552e66b94758c2c61a666af212445833c618b912e2cc658bb1ae644d09815e4afaae14e31d430cd2042ce97ae232a4ea8a08b5ccb58b4afe93ab209f09f172548b894e2ca5a8752b2534595ad5a46a9232aa254a98cf53c5e43d4aa85c9aa6184993e1622987a94518eac8e912a0c34ac5d8c22ce3554f16722c59c6f059af22745d8a28d52e45b4379791a62ec450753a4ac96935c6bd5726e0919b9514d99431ae684c39692d652d7112f564a68ac9ea5549b94e2e23d4564c32461d254cac8ea1455c46f26e36857c658c70d718e29cc363ceb85c8d49325556b2a60ba554c696d26e235230619726a4298610de2d6538cd15a0e4a9899092625a129a1eaac991112408a50990a52f2564418eb1a62c4558b90d733c188bb3549b84494e12a4586d2d23a5ad159246294624892a64dc2a66b8acb1a29eb18acae228aaa85d9aa316abaf2312d082b26bb5a644c69b12fe58cd097129e4ac458ad36a5558715914e284378930a1294564316a41b4b8ad214a14a229d2c2aa229630c594a68a585cadab591664c5b583186544b897b3226fc9396316953c4a86f19b534d746c75846d4b24c97817234c638c335c3a88f37624c338cb46d4716b57c2ce6395f0c752c7594f68c61430cb88812ce6394f14e11b14d55cb527e6143a8b8aea2c6b2967196b58b893a6cd8b0afb1615a8d95605a8c297569c7593f5acb296352ca39aa29657c64d632ae4ac2952f5141d55916d0cf5acc88a5ac6514638bb19651cc595929ea98534d72f62b43a9670cb54caf94525e564a89474dd49)))
(br 145
(br 128
(br 138
(k 8 25 0x1a69f94718e32c61851d4b68cd096b2fa18e274458bb1aa12a4e98615e6a8831422c4b58b32e62b25acb698ec28478638eecb8a905798e7585499617d2ac638bb19662c4394b33d390cd18e3ad371591522c42bca39374bcf50c927eca85393f2245b431d392ee354c08af342654a3a561862bcaa8cb0c751c698cf2de4fcc097d162a78618eb4cc2bc6783b97665c33cd515932cad8d31122b64bc748951422a44498e1962a2639d612a32c2046a986bb875a6e18e1dc698bb07d4bc1dcd52fa33c2a55353c18eb88b14ad35)
(br 154
(k 9 27 0x1164cc9f8cf19e29c9baea274308912642c4d51793ac4dd511962ec2d45095b2c653cab90731c4dc1e4c72aedc8275750a433c26683977306bc88126e3ac5d8b21862486ab520cb2c4691125546482f2cd8f62a21862ccaa93253cbf8b52ae6a9370c93ac354cb1761aa23cab0c30793556f0a78f2a983a9621865dc30d53162438a88bb14e17654cc319235431ccf0c734c5458b07929e65a1e1a63ad3f0abaa645853a66ac82a667962548274bf8a51625dc31cbb9aaac93310e554bc8b1afa6d456a721d62ad991765345bd591520f2648aab821855544b25a2d42953916f2a23098e0ab1858b08f14e2b431cb512232a4e8b99562f2308b1a720a731d8b30cbf82acc733c5e4a88ad186a985d8890c7564d515565c2c66a9a92f62ec9c97525a224d38a92ae53cc5861192bb85a9794dc15930ca9aa253c548b518e8381bd0717699a5e12f29c1764b54f1122e615661aa22ea9883ba7216aac98e0ab29d770ac94f2a2638c93ac30d7f0a732ce9)
(k 9 29 0x7498e14aa88d59511d22e22944a8cd16235654ade18932a63aaa2a2be8aa91a29aa9a9e18eb68478772962cc578a72da2aca899e2c62ea758b532a5acbd8274c355c5993326e22c30ccd2a618e678748528f2a8863976b98ba8e919a2ec6588538a6945a8690a75b45495a15262474a5629a332aa8a926e2ecf503ad5751c58d3729e29ec694b29a72431ca506a1dc458bb3822ccaa8cb14a66c312ee2c44c97f09d3d455d3728e2ac6796329605d665c91995ed7514f296d6814f1e4beaead694d545590cf1470f623c254589a616756cbd96b2da0ee5a99e166bb94b0cf55cd505792a4e833cd319c255070ab21c1864e94e1865d814d30c9511a4fc428a52da29a2fa4a99e55859332354adb1630a65841ccf2a4758382d198660cbd96309930a33d6b1555e4c582c66a84ab82a68c219eb686aafa187264be9521734bcd689d0b20ee2644a97d316ac96a6389782d4952e62a5872aa2b5370c716212a2cc9d3822a45d8eb0fa32c429371b41732bcab1ea4dd334e458c204545892aaa685ed2f51c9f8b7a6625ec18b50c760460575063a5e548538c729e30c7a8d316a5554b0a92c45445d93327e2045494d3a414ec48c49751864396d37254434cb10b53a53105547707761cc74e52d)))
(br 152
(br 103
(k 8 17 0x264ad2ac999352a21563b89995153c2ed4716abe86689a962538438a730c1390f24e88f352be99615a1529ca5e55c30c578bb19a0ab9323b94b2d45ad4f15a2a41e53313315d530a5a8e4bc4bd51106a39352aa54c5791629e66cc5b2e15a669b11796541a50f0ad30c2a4bb266a285784e84595e4193515228a16a9e95135a30d3917343c1dc408a92b451443d3515a5884197d28a4f414a9a9622bcbb2e42961522e4bb0bb5554f1a728a2345da7a0bb3357312a0af16a3352f18612a5495614cc7)
(k 9 30 0x6b13921c4c8a28ca0eacc89ca561ec5589c9764d4c30c620c15b1766191e4e4498ab10e4584a96a2cc5486592b15a2645a8a916f304eb17205730c5a9a61ea9b93308f05790e334a58b7aae5cc959865fcb588305732d0f06f1822742648f16621c5d8cd0fa22c6702b45d8a2a726189d0ce2e4af26e2cc758e915224cab8ee1964697f0c23d49aafa4ac4f4a51422c4a293907a2b4558771162ec2ac298792e61dc589d20bb3a4c10c113d0c25e4748872720845788d0ee4e97b0c619c990a50c31322c5451645d4151204c114a2843c8b14d45788b1665c8568cb4dc4acb504e8a510a234b88529324bcd689529e22cad15519c598569393d456d0f04132c30c878ae1322e45989d15619c65a5625623c1bccb186578978af19655cbe93712f4e4748748825d9a62b21d45d92b0c30a62349e9d2664329ad26e668468cd1624dc9789910e164498b51720ca5d95213a204c49065383d89514a19621e194418f630e9c84e9d20f65c83d8ee0853a4ab0418f20f254a5653805c338239373aca70560fc3d92605729449af219527a3d9470c613c24ce919a2986649d31643841aa60835acc99bb34e51cad9572e61761062ec8714e1069c84e956256a5a5e43cb51471591e4968cd28a2845f4b91d216a4f44a874a8a9c895a1e28a28a9c9792b2a58ab1391d25d98606762419cab2f251c3188f07b164a983d92b24c4f453955042ad611e53a5e418558932d4272bc8baad62d4a9ae610a25420d4514a3343aca592b15e34ca3a5e54d4f0539d612a3349314a12c2b829d2f2cc166b88c114254c4a91a3a8a58cd2561dc528e943c27428e4e8a70fa11e1fc4f0e625a608a11d41824a8b212a2cc930cca8e668b5a1e0a7254770ab3a4c30af10a08a2d45488515e32e7593a1cc3f8c314a2cc87264c7))
(br 156
(br 153
(k 7 15 0x32c538b6992ac8658ab1443e85595236a3384eaae2d45c854832c9d2964f4c30772d45dace5145a8a9176186ab9a906e29cb10b3ab257caa9512ae52d2f0b112f4d43c94b27a514b933c5ccab9aa13d1dceb0cb1aa2d537)
(br 195
(k 9 22 0x5794b33c454418f6548af0e22e47488f1422445695662c9f8950f22bc5999e43c569372d411a598cf0d63a85a88d13212c5686397915a3552f08d2e4234e90d64e8558ad2b63542585395e588c481f8b5354234a71d22c4930ab0ee11ead837a0e2542bccf0cf2cc1071557d52c2bc5a8f62c62bc4b163312638af8d517cd3063ac6294698e92be56c4dc678465f45890f0961b45797617616a418a726e1ec498ab162438a392b15a4d43098b11abb8558930ab10e1ec5089129c29caf0b91ac748bb2ee648c582c4b916615c1b84b3126781bb3e21c2e57708f2d4172b595e0cf5f4bb1921ec8b09e8ac97d2345596d1595dc5898918931ca70a74d46a99615a3243a90f15e2444e85d846915352ac9790e92cec08b8ada1729e98e20e2bc8b031d6d1325e44d5633022e45aae2be829ccf27a31c42887176142c2841d595f4488af16418e9a97d27a3165c8274c71d22c443cb94546d05593a2b4bb87522a6242b2c28a11625e4a58c70ab3a45e5b55f4565350b51f42cc538b115a4992a13f62cc294712a2bca694b3d40ea3c86f13d2bc9a92f0d60f61ad671965dc1d54715615623c911722ec5650f354c3)
(k 9 22 0x9ea8e2be8395b0ab59ca59570af29c41ce9069ab24bca58eb1645654527e62caf2565b4a895b1d259ca59571d636827447a0e52c9e95f3164fcb91660615ccad98b27a2e2af8c59452b24697d1712e412aaaace6381962c8f51425782bc951d45d8b93541aa4a8b118e8784c8af0579991522ae5a8a52e64d4569722aa55d7d05d9725f46716331630c5794e31a1d44e887704cf1d61d610a2548a9a91152e42e535296618a51891a91726192f26a52caa8522da5ccc293d2c625ec594b2d410e5c9631672cca5867155544545a90931e43ac4c963352538388a61f82f89d12620ca886194e7485c9633065cc74afa6381fc57986bb8be8c798e22ccb0af3521bc878cf0be3ac5d8831621543582bcc319e55c378578ce2c45d8419d60da3eace0ee30cb90955dc659aab593702a53d354978699620d66783ad672ac31d3515517256c4f4b11061626797d03b2faa58498d362c52c58d6728a284ab04a98e2c4eb2642963169e98e1995b5675ac4bc554b55dc19e418b31621bcbb8ab21c5dc31d632ec2641a64c9623a43d9771d64581ec3d4af2ce3ac991261a4d68e917625ebb9921721ea4d4d529a2be9e84aaee604569070c762c2acb10a6a8e5dc639552b6a284aafa15a514c5a961762ace90d52fa62c5894543cc309e8e930ccb04a9622a4598af1962ec6489e98e52c15e3ad850ad514aa8c5a7a2aab6b121a67a8b184ca9662cc30b1186bb9350d3186324548cb1762b4e90d59562b4588b51063246798b29a30ccd8a90c35ac5154b07b2bc5da5e16222c5a8851575dc4888706b2bc3d867b3228a658c913a2a455cc726a30d0729d79)))
(br 172
(br 138
(k 8 22 0x8f31254430d530cb5f4408489562a2a58bba6a13f51cd31473545c82aca38d52a62e4c34bc30c5599215e4d4978c29921726a97d2967584bcaf20c25e30cb911e32c30d531aa5d8b7aae0a75aca58770a732ca3a1e0b12bc4c829d792746a8b932e14ea38bca1e34c5485397625e75a8a19243c5d8cb2fa354a995528a59d330312a9a7ab39472aa13317697b3214f544d515355c4fcabafa0cb55d4515728a5e49ea6a15611e2549d1732e44585308b53c2accb0b915251d3d29ccf02ed750572eaa88de8b916a2a5a9102355352fa5b4a598d2aa25ea28aab12352514b798d4f4544b38a7aaa514ad8cb51cc7)
(br 154
(k 9 26 0xb58b5ac656cb899e2bd8b2de54cbf937172274df87516a9785398210e75854d6325e668b9aaa06b33c668e92b624cab93732453c438451a65d82ad2f31c31d9b0649d62ec558910be43c458b11ec684305bf19a2c410e5d99e3244bd790af34c324aaa9e2f218ed48fa15e378ab91641c1765d4d69a930a514c597931d0f055a0e99b3e1a91dc5c95121e334a98b35dc2d45545f07b2e68784c9771ac999aa14e6581dcbb156324cd85d87d09614cc71321925acbf95537e66c3587529e1bc452b643c5ac5452f15617c3986f16a3d8ad8ae22c54ccb0bb27a4dc838b511e6a89e8c93ac2aca9a661723ad7720441c29c2ec9319634c4788393a096488cc99e354a989517958d5110733441d7f01eae22545f05f19aaa8ab90722c2dec38ab1073246383aaaa1871aca719a11e5d95e1622ec298cf0e25e4d08cb27a2cc578d519a2d4e181512acc916a2c46ab164c9556a40af2c50719e23c6584e94e34c32ccd16a65c5fd571772ec2bcc743cc3)
(k 9 20 0x7918643cb38651730f23b8e90c31d6998872043826649996acb8af1971b4b5815315ec68cf664b50813242c4d51721d22aa538af16a1e4588b9274a88a553c68c106978c88f23a45890f53ca28579534cca91552a64bcc696f27e52c58861a8a5d4d48875c46442ccc3172324d485919119ec688906734c5d86194f2c4549ea2ce544458cb17354c529a716214ea285c94519631c5899e2aa7a8a2a8e059244c30b195328a6790708331cd68599ea35422c598ea266758638f61862ac6a8b332c810b8a8e3682745ec97ac67246a945048a662f841932e08b18b1ad65bc750314fc7a98d2fe544950b11564888332c598991d614ac593718e25e544a71455ecc38479a52d4b5820eb592251c3393718e12aa68b314729ca2ac6c282d453ac64fc1accf116116a38488ce53c29c459963d419e45a8a19633d332a459c4396328e1d4e1899854ace578554b531c2bd530da614668b18bcb0a68c589890da54d3706f14ea88a8a8a2a632c8b2ed3d)))
(k 9 32 0x13d53c27ab9a8a4fcab95b2c65ec9b96f1855e4a98c9ad661c5ac294b92f25396f26e2b4748eb13d34c4c8bca8a1f466533182978b5aa616732d77189172468528cc98e3a89688505910a749331724fcd698612d614a396d2f254c3a96b17225e4090f20ea58c399aca8c48648d3196764bb81d662d3d30acab1254cdc8dcaf2528c0aaa2c40a769c658eb17614a53cc732e9e8c92aea2999053a8a31ce95c44f4c298708552cc88cd2ce3a49b9ad684be84f459b0a514cc9792d6a685143789315657c459332a61166789d1822c45781d4c318241c34cb9196569555c4d08791124dcbc94d5d41e43e9990bb614d50b398726e31d79342724a692b2544f44ac57cb58aba565897113d4cc9b95560421e618d519e31caaa9e14e5e44acc72a64dca6ac62562ed45057a1ebb8618af12b31c2aa63912186568a7a0e09d58ca799e0b931cd39972ae2b4c29370d65d8264ab20ebb86a8c711275a5e0af43c31c9510f30c7588125e18b4f5710cb1623c9775d466831cc307590e2444c88904498e4dc279021d63585d86b33c4ccad1ab3352f13754c6599205d89330cc705520c4497714a25429c9115a22c1720ee6194e31cd30b10bb29c8703b98631c528c93ac304699632a64dc758d618e5aca7a5614e659d29a852cb18eb12f514aa8a7a564c8408ab2961acb98fa29e3a4bcaae5dc20d4707d18e5d84ca1e4fc2e4598c91761ec6097728e458c488134c2f2a79961962bc8794b18e132a383a9d21d22ccb18cb4ac5e57709a85331c5984c99a166a593f21e649861aa625370c91021726789926e32cbc8e90c2a8ac48658c73ac3244694f5cc2346b0c751c4fd770eb2c451cc49a619e4ac5d84e99614f18cc715613d6d47b12f2e62f8648caac6c48c58cf24c624b790e14f32c9aaee15e28e639d6c38be84c92226a8788128e12495887b3218e43cb917618e142669921927485d8c91dcc329d15)))))
(br 154
(br 97
(br 172
(br 169
(k 7 18 0x34c6fc972fe2c4ba86754f2ea9692f15541cab87a82fad2c58aa92d2ac5e49e94f20e668ca97927a615511ec4e89f2a2304264ab16215664858a0e0d70f2cd9722bc25c8f25e176aa85d9553342ae5d8d70ea4b4bb855aa26dcb7afeb9813e2bd8b10717c8b18e49c6691317f1acd585306520e27c6389996f172cc8358a62d27a8cd1760d6588354912bc2c4654b94556b0b10beab8ab8c724e47a1e14f554cb)
(br 197
(k 9 27 0x55c978b296327e5bca88d74f42e49c98f2ee6c46493f25ed297528a1eaca8baa6227a5895730e24430e479769e99917f5c4bb89e89e91632cd730267464901035aa27a84556312f65c669812ee3d5790b1aa232e3b969322454bb8d72ae404ce8f55bc2ec3bab62fe1d683a722fea28aba92af84f83556b302324b897719a2c4ca9152a22eebc95b13d5a41dd4516934c7aabe1ae83b0a4cc2e49797153c41c13e9c8c919e2c4489132ea4045dc6b544172a89131625d8b59ae4bcb18124488813a48987916229c1ac9920e2bc2e4589d6d484f8ab1d660cbc9712a2478a29632be698ab90709c99e5c88393e28a6b8838d62bcb19165bc03f5acbc93312214d5128a4f48394f335730cd1921f44988716a23c998d727e33cbb89108f57c4b8d309611e31c4b9761eaad8479622a26588b1d42d6bb9a116234c3a96f33657c7a88f27e71cb185dd9d322c385dafe11e458899ae27235ca7ab632ca4a5a10e0b9264589071821748b19a2443e96f15e3541aa438cd2fe44cbb113176478a70a714c354355072de658578bb31d0f)
(k 9 29 0x3d8b904ea4e55cb903e3d44a951182c389112e32417c4584893a6bad60b95ad9b19541c2746494e25e2544390712e578b10b90d741cd311e0994042e441c99102d48e916229c6488b2ac0a70aa5c8b5204748558a702496a4f85c93a08a458c11f429cc90772c42ea5c8b11c43045330a2447a8af2ec09d27c790d61ec558e916221c4a88f09f6fc458410a61725c4808912aa838af3ac2742f9960bb16229d5719e6ac23d5b17f20e1622744f85ca0e35d731ea4584aa922a241d791636c49f835d074cc0ab5cc838d768c998be192658b98c8a4e968a8a5e322b4a8a17f5cc9995b0912ecb199a1d42be4b56b29e5a46999b0f556cb185a8ab9632e65547a85f2fe4e9b12261ae968bf99b0995ac3b8b90be2ec748eb4e45d4ab96359449d696a42e63521d5552759516368458cb990733419aa7a2a306a286a483abe4b44f99726255ca796322612d0ba614669132fecc86b29e58d731572ac2e4cf1992ec29acc97f66c176bfa5ea897907f0be5446089f15e12a558ccb625e4a78eb1766a98e3760439ea5c86ba9e14c488bb19a0d64a9071732bc5886394eb588f09532c60cb1a8a8793d074a7a334db86b9975fc989491a632eaa90f07b2a22cc4799532e61cd1829d0f32d4f1510af99a674bf90f196cbac606b43cf5053a1e35d3316b44c20ea895556c21ea7a5a1562ecab99b1ea1329e9830f63ac5c8d713a2aea894f5cd6f)))
(br 128
(k 9 26 0xf607714c479623d4328a9a5e0950ca43c438775d4c707b1745144bcb335423c6389744c20ea991620e6586045f4878762beba863a262aa54ca295621e56af255ca7af2254a694f2c655cdc87b11620e2f2534a7ad6554ab8898f615edcb022443082556b1e42c5a90bc956978589d6b986a89d0af31cab88f08f41c2c5a956c2ca58cad8955cd2b02ea3ca8a2569796f156b9858aa628aa69b115b18e54cabbb62e630858b5221c898bcb0e25edc8b1aaa9885ac2b5130f655d7325e4ad510971166a4a28f510e41c539ae4c86386aab62ec578eb2be4acc58a71962b4b19070e628e534ab2ae0c2b16a69c333a1775e475aaa2e6b28551a91bd2f12f18e32cab96515a33c33d8b2b6a88758cb2aa31cad9c1226478c18b1af253c998cb2b622c8799b515390a135215c9395b12622cc08b31ae1c45cc898538d624c4bc870fe6044b8eb2b622c6b93232c104a295a64811815eba932284348ba93a2449525a1974bddb08f0d202357cc3a5e3246a8cb1545f4979511d62ec488ba2ee9595552465ca784987311e3ac5d85b0fe1766b8971162929689c93e5a8b890218ea286f1070de5581ac5528a53c458cb12e1bc558bb12657832d4f29c2ec368af3240da2d4af26215e4b8a729e54c2e2af8aa588be8210c255c9385089261c4b4732a615653829c838aa34cc59c12ae5f44f94715644ca991e204ad0af0730ee5a85aaa65142845797628a15e5596218e2aca708b3242ae27d452b40d6a28c70b512a4f85592e2ec650c714e2ecd71451561849392d2de54cb297512a2b4815cce9)
(br 156
(k 8 24 0xc29790aa9775ac5acb197630a3552b29270c534544b5af25258b0d50554550f2354698fa4acb953c1622a9d636a316c2a5a15e37a5e25e5256907720e3d55f33a5fc5e54929a31c539c12ae9799f21e614b4b5a1735e431d551621d4a496911643c4992a29ebe8a3b02156938ad8b593a28e8787f2e60b92facc92e1ae45863b3623c4f8638a11621ec488ad2ac1ed4f03d91e4bcb49a6116342be976266658bb8a8ad619ead92f33ac5a261721831d6bc99d4bc4990f2be66c6a8c29ea5254505d8fa4fc6588f0aa35c6987589329c3697d28a14e1723e94214e3c85392a176568698699222ecb110731635cc28932d4164bb8650e62d4af0ea07d29cc3853ac619429c7530a34c27c951562bc27c5d91329a53c938af2d4c70b5b0a594ce94f4b4e9)
(br 152
(k 8 23 0xb925665c35d3d0e92bc2bcb121e21e4f4f505d8775f427c748c117227466a561569f837a7a1766989e8bb3d47049f8ab1765244fccd0de44d5515b19b2ecb192b5cc2d6ba91343d6f05ca7a5e45ad751833a48988f36e65ca98c183fad632c5d9ae256b98749b732e9795a1ae25cc70872e4479452a656d6909f1e4a4835c56b0e4f45783b3a44f4d313d1bc58cf529e13d6d52b0e95344f55511343c53ce086f27a2b4cd16908f43c5c95310f4fcb124c2ac6389f92b2a65bc4fb2e2563788986b0ba2542c8c70f2176544e92aa14c2084f8bb316958b107908b2e43d95b0826782d9531d444d0f0b1a5e2f2a9adeb9815d733d431d1b1f40cd5cca48cb51cdd857b2e1645c81dd5727c2e63a96f13ac3851ccd6a40975cce92ec51d4f322182b88b10c593e51cc1a7a132aa8b499715a53d2f1734aceb)
(br 168
(k 9 29 0x2c4a10ea0b15d48986393e554ad8eb23635466875a8ebc9630a14ac554608ad142a4843d796b42c662c7913a33ced93f14e5cc58d8f2aa2c4da8bb1560f2a991b15a9e85889218e51cba9131aa2ada9060a92274668950b229c5257531e1552d23348da92d48b116f0765082ccd52ea2c4b487511e514a9848a362ac5d8ad5e45241da5a97853851d7d2d66a446d6917f64444d554fc5550713f6b45152b0cd5244acafa7a1422f2569ad32220e87866a5624413a898ca18b5d4898ea18eaa8d51534f57315f0ea979320931663044a9325146a8c7196124cc8a113d29c5d9ae14e12b174bb08b33c154ad0eb27c4bca38c7162358b987d162554a384a1d62c59b0588aa27d2d09f1e44ac3287924c23c958731161e4498cf1621d86790e2f2352c8a1e10e2aac08c5b366b84b90f1d69f82de27c99953274d70d72ec4fcd30770f6c984ba3613e978cda8e2b6598a38cf236478a985d11e63a261a63045d9aa5c85392b1ea3aca794523654c3f8bb0a61e4898264a733444ca10c72cc4fcb909d15713a3f95a20e2ec4591b1d62bc29cc72b65cc7b0c118e6b8569966488d85d87f5dc5a48d97f2bc58d6f30e1ae2ecb91072ac2ec8f0bf8fe1725d8cb11e1d46b93e20e0bfb221eca78b1b52b985cab61225daee23cb78cb0ea538c396329e304c727a0eb09f2ecb906b13e5d4775ccab1776ac4994d1735fc9e89eae221cca8b993d32e5fd6917751c2ad6f0e64ac6ec9e88b58c3acbb963116be8c596f2e25fc9e94f10e9f8c5a3618e2666ba262363acb78deb585688711e2644f8af27e65cb585e58520e4b8ab0bb28ab98b5a5a2c49e93354c14eb492b03d2bc41dc335e31c62c255632260858716f27d2f087156163514772de4f42de2a94f28ec38b9aae28e1d857aa60eb2c5070bb10e5c8b78ea15e25d1b0af1722ec4b4499426382e4ad132284d716b1ae2e51357ce9)
(k 9 28 0x2b65d9831454ac58d3d0c73325f4ca89e9a320e25cc8b16ab8ad95f324898a2aee14e22a63850a8a0a75e4ad0be32c2ec1fc509ae2c51b14533414ec29975f45dd071774ac35d3d51c31cd597718235c968615470de57d4532216b126c5a7a2f2304a2a9a4f813eb190714ea38eb25e55cbe8b10975dcaf849b165bc750b985c8ee23c608ad1025d8515852ea46ca69570c1192839262c5530610499321d461c9509334c24ad2354aa92d21e33c668ab8e912a4f4156b5a562363a86687541c554cf1a94bc5553325a43c3b0fe0462c69e93a53c6743a848a7a2853d07324c60881172324254939d2b48bc8e95dca784085d8934f5810b518429e11a5e4cc192bc8755f4605071792fa15cad96b12253c9793329c185451810ea58c6652737a2e55525a18e878ab9552e258c939793025144597d21e4e8aa08f24c514a709514222caf92b15e51cb597d2ac29ebb96b25651cab9a11fc3a85da36274274d4a5e069176b4a7a19a6790f1aa3785ac559b72fe6fc93ac6664a295321e51c5a432c49c665472a621d69075ad26698715443c3b3225348384aa9e59451d3d5e4bb8b48751bc10e37afa10f0ea4f45592a0849d1454bc5c52d5d457c838b1aca2be1fc679bf1265e46589126651ca7a7a1ac5a5531695145bd7d13d15a2049511b13d61cce9a31965dca293368453c4a83b0fa4e89e9aa4b4aa90f35d490a714d5fca2869a0e32c5bd3d09746c304b10ea54d3f))))))
(br 103
(br 153
(k 8 22 0xdf95517c2e2c59162f6a98490eaac83c9552924f4594249752e225cc993d34e2c4bc9aa60466b525fc568588839aa254a98cb14e2b466a1e6d418322c839535649795f2f61763d8ab19a5fca78cb2b635d4505d5f5732e21d45f4791065d4a994921e6d44085c95a29a648b884e9569782e49792e5d8be95f55c57d3d0be8b315abb92f05dc7b0c25f4772e51316b226aa8a28c93342744a9aea88bc8a282f9729797d2a250cad85497d1ea898bc9aa0b944d0f0d50bb53c7a98114e41cab95f1162bd5519d0558c649c3d9512be6ecad96b2f60826aae61aa44c3a88b28a254f50adb3aa7ab252539)
(br 167
(k 9 24 0x2c46993a2a463869a26334bb869aa624c25cb5820c2ccd3354b115b16b57d1307917c3a89744cc1975152172988d729229d7d1391aa35d2d0be93a3545f4af1524382c49d2549e8ac84b93e6382e4834bc2bcb193951440424c578975ad53058abe2b25cc6b8a72ae5ac4b841c2fabe64caba5e17258b32166bb8638bbab235cb1a5a0552c4ac92d292162a289727a6a84e8b51d45cc58cd32b235d53033226498c89131132a2ba8c710e5246b8a75f57b1ecc585a8c596308f4e4a18912a656cc89012c4438a899a324578651512045d58725a1a95ac9c89c97162c2e89519a40559153153286b99874f48b09c8b9ad6ac9932e25dcda97d2c65949f9512ae1069793d19aaa8418b9a725c45cd0108f4c421d490d51b4c581587d2c42ea5c8931223d46491318e5255115e25a44c6f0d32f24c4a88af29221c378d72e2c88a8a8a2264e57d0665752e431658ab25243288122c5653d0c933421c1f43ba5e2b44b858a5a4546b9472264f4544b998b25aac85cd5949ca28a495927a3784f47b11e45822cdaa02a18979471ae49d6b04f92e2b53957c14d4bd991aa4c42a4b5057cb28beccab222c2453d1a62b420d7d19a2bcabaaa5d81b88f13e4c4aa85d9532745648b1870de5484492e2fa648ad09e9492b2324548892622b46f2a65782554529ccb)
(br 90
(k 9 29 0x2d2cb98517f15f4f5592b62d2404c08554879633523d8b9116534adab2202beae62d24f49f95516924e0a6adae616954c4057362c21ea983c93e4bc8a98b31c5ecd516313d2e4699761629c8329395f44c454d472ee25c8794d34e2b69f96927219a978eebc858cd507b172565990824f460d8b13d22da313d02f17d27c2faf2244a397b1760e45c92f1793342e4988924e4ab0bc9324e4204b92b42a4a493941c564be9712d225c202898791ec6a88b25a1f4aa8a75645493f1592cc5d84c956b984b90e2faa485a4abae6978354418ca1d44a88b08a208665592269c843d592e422c5d96218e668a3841962254979c32b61d4458ab1972ae58ca48ab54c5c49cafa1915658b27e0e625e5d85f2b60f645889b4e2ac4e57d61424c458ab3345cc5555721e62c63a6210e1aa44c559322a42c9490f21aa5c88998e335a91dc2c62d2ab8a712225c93b1635c6a84f8d55c4a387b2aa54d3d17525e5e44a8cd27a1568095a0f249c9ea0eb585dca9a6265422a98afa1e45889125a57d1b1552be30a31c3b8b90a665c25ccb88f31e4fcd3b52ac8950772c4c192f058ad6c983b8991d4194ab9473062ec898be0c714725ecc8920d62f93f16c64c29d0f6ac3544b875162208355592d2524498952ca092c9ab6162558a490f2b42eccd0b941c4585ad3915a5d46685ca62be93d143015abe49cab2b61560a72ac9f0d656c1f4b29722b66385d0b114c5f46b8159066aad623c5648a8c9aae18e66a5e2ee6986a92620283b1607b5945cd2f46d87)
(k 9 27 0x578830b612a6987d0d327c8a8651260f634c51c8b07d27c578358da5c84799a2e622cc90a292a2746694a0951cc589522ea1623d9812b42c42e51327a34c9796619a2e625c7b31c1ec8793915b15b2c6afaa25dc9793f31651c5157d3545444b87b2e25f49c9551aa4bc3b6af9132febb94518760c1f4a8ac627ea18a8aa620e3344a89722c34e939071bc5ccc728e5584b8d315151c19aaf86f1621cc3d90e5c45dd7316949c63897b0e24e83864b222a244d7d1632cc2a53117d35d1b0af112978d6166898951a931c1bc8704f551172174af0744f4afb2626246c792a61512ac9d08917231c4e93e15a57c93057956488cc91b0f251c568c913e2443258b0ab54c274b91651aa638be15617221c3c9133263592e2362747505c8b309d2ad135f413e2d82263e8712744886b1121724b83d15a55895152404c98752c42e44aa1e0732ac638950452b45786f21e56c438893342743992d2fa2b42e83d9720f64385c92613a528439661666a87912203a588568c70562cc2187312a3349f0d641854c339621cc578c91662eabe8a98f61944088705f15728619cdd9621e4cf8a903b9623d9720b92c46b19960c17627d8b2e241c6b87b24e2cca39554f40b92ecb146c156588af2365243c86525462c4f5512925dc4a9992021ec5e4b4aa64e44505d8599625588113e66916b58a999628663ca38b315a1e45c89115e2a48793f095064b161acc712224c5489395710e3d92d0c743d6b0ab5dc698334ab07331c9792d69c2a48f0950f221c9d06329a25cc192732643c9f94751458c5596b22c3357d14518e62c4397d19aad84e94532c2c65594717228a2e48b2d621c9384595e23c3d845952172878cb25a5886392f0c725e2ac938d312acc81acc73341565c98b19a4fc578ae6ac544c5ab617245866afa172588cb61ca7))))
(br 151
(br 117
(k 8 30 0x578c10ba448a50891ac318731222a413e3b95a254588832564c94f16f15e5d86a8a61845bc354bb1f45a499aae1aa69c309451926541764f89d2e4b496618243813127c43979274568bb202c996a15e4782bc488a913a554c986b324df8b128a2a260a0e0b3274750992aa23ca38890b52eca799a1922e45884a9126549886327a2ec6aa6e155147544599312645d85985e4a4b0a5a951112c98a4a7a2ae58ca39391926a4448950fa2ec750752d29581e4831762a4578af96a2be9e8610ee2cd4f0448bb27ccd074b523345d93d2acc7)
(k 9 31 0xad3345095128e58c58c4493e2f213e3349c8b316ab18a10ce67c990961328984c95e27241c5a8b30de55caa8530c21f47b06f0bd95658c418af29e2de378b329c8994304e8c62e59506f72c55c4b03766ca98538ab2a65a87b2ec41c2d4a728a9585d8ab46c4c423c4190e1fc2cc5712a2a42383d92e0a92ec370a55cc838cd1421724ac9f131080ac62aa5a5311549c8988a507b4049cae610e668a792d69c335590aa90e53d1320e5a81764196a10258cac87d2a23d90722612c578a518c20c0ca2743a92b1ec278cd27c5793712e106524bb07e15cc594e0754ac1d51b1920caac644c4f93d2f2285930b51d4958892ecc1821c7b2cc4e4ac90117629c448a50a610e599075ac25c5391b28a4e4a48c91841ec4ac8720e2247d0236a427d510963584049c94919a0edaf20c83898b861f4a899b2beb58470c223c4483f09615c528970c61ec9b8e610e2d65390728a041ad64f4da95134e4e4958f6a78cd14210e8a8418b516b21d011732bc8981db161fc4ac5c9121064dc3f8e614f20c1f8af0fe2257905e48921d1b26427c9c9152fe51caa8a10fe4ac6cca70d644cd30a12d614e226b589d2642942311312c5d8a903393222a2947333414ea884b184264b50334555132645aad624814eb186b34e4ac308cd544248a92d62ec5a8971a92a289866b3e08329c55142c38509072bc4395663933))
(br 85
(k 9 29 0x18714e2a616a4f83f84a89e93230429c9d08997d274b512b4042744b05e3d49f09927a5555304386649844da92a644820d530ce3349c8a71856b113286524c386b324548c111b2d4aa8544a49551264c8b5236294cd25ab582f90e0b55ac5398f3066c43d9530da2957d2beb28b583087d6a450951354c70a72c461c6f1472bebb88b05098716f5ac3583b8fa6389f0de13e20c4893928e21c37a0e0b59321a48386b31c4a8a105f1bc9d1ea12e5684e9122c4458a18b2a8e34c9f89110e5dc5894e11e29c548ad15e5ac5a98215a29cb902249f264aa82f19a1dc265070f61ac7a8873257909c98e25440487182334378971922ca538b12ee2e44788b2cc334292b5a7a19aac8668ad30619cbbaf24046493913d3a4334b132c11e2245c84f8470d624c5c96a12a2d45295e2264b8610b522cd319221c5fcbb95732225c6097325a4dcca8698875a4204730c132432d8709e2cc458610ee2e45a94ed18588cd1d256457d3d28a44c4e489a4e54d3315913d29ccd898a8e544be88914254c1c4cd15f34c898a3b4616a3788b1622bc9997609e93e24c3f99a2de08b19ab19a91220eebe94e4b56b0f62b2af8bb94541c2de60aaa2623a5710cd1622a4b311e2bc8093912e0419272656505f1124f849c9f2ca538b284f94e6698e10e5f4bb93728644c2b4cd0cd1823e95f11e2bc5897614e5c828e4f8935ac9f9373461bcc38ad2be0ad27ccd10707727ce916b2bc27887324264498610fe224588950fa322a89aa077324ab9551aa10683874a7a2ec2c4a729225429c589433345bd014cceb)
(br 79
(k 9 30 0x1ec56444d8b22c304e909d5bc6a94526e2542e44c98e116578b109910e2c48993d0d67584c8eb1925984c88b1d69586088b1624dc598a61d622ca79451bc22ccd1731164acd30a790e25c508b316244cb48f526e4f43b86b0a61bc699761025243045cc25d3d26e18e5dab23283049725a74831ce94e420c75a020d75ac4797f28669c9b8af0bc66c3d99926e298a490141c1ecd305c93d35c8b0c5a7a9589c8d32b434c40893162334b99370934ac772d42f24e4d533660c2586b2fe15c478ad32a31c12d452de4dcb499608727a62cb91aa0a6524a782c8f655cc107f13c3a89114a284304cb0549827485545248b25ca893127a55cb485b26e5d8458f225422ccd176564b1a9e1cc499311ea41c3c8a51725cc669692a24f46083e8cb09a15c808930fe14c74889226334509062543598e08998335c8b292404649571d220c2a4cd12a5ecad1372c422c31c9934c5ac4c95e27a18e4096920e1dc568c1ae60f25c81c90e0750f23a4b998e608b995e35489821c9d35c8a8b10fe08707b49cb198e4c45ad3d19a14cdd87715a35887b160e212e748d319a2922448f2622e4bb08997234c3c8930d62c4668af1764596aa98a70cd27a3043b8c92d62e42d6ba8c93061e44885310223c9b89d37616c6693d2643e8be8cd22c0893a49b9872ca53875a7a18c548b913d60c258870938a52242594532a544cd1aa54c3e8af1ea63812754ca185b0de66caa95f1aa31d6b35d130c71d64989ea5606a4ac459a618e19a5e4649390b13a48988b08354ccb0ee2e454463a564f54f13d19a514a995f0a713d334c7116116368af08f13a378d50d52c454429ce934c29d3915144cbb01f898a7a2641948f0bb2a62998e3369b875a5660c3045792622c20c5c9ae2c42e6a99a624e808a4939354b551c15935454d512561dd5f1320d557cc1113324226759721d65d86a96215957cb996f4f45f5490cb1929c86599a29d33)
(k 9 27 0x5a9ae4e4524989690ce3246095114a23ce953c2c91b1ea4ac9e8e91822b4448c920cc185da1e27a2548b0bb1d2bb874a0e256578cd1532aa5a4c391327a46c594c726e6585c8b50b925c5708098e2b45253d2562027490f11e2bcbb87f19a4c80aeba9964acb58b91064f4a70cb1923344e84e98e4f4899833ac2ec6594f0cb44cd508f116354b10c91d668c5391309ba0244ca493156c5dd7b0694ac1d21c460901594568a91022756b0d360c4582d86b1166b85792a2266a86a9762923553d0c728a5dc569812a253cca88b1762048793133412e0813a4bb14a1163d89d1aa05522cb926e15e6985d8c21d24c8459926b87908b2545ad1319a1d229e5498b226334508af31c09931cb91762a4569330c743c5b07493d22611e66af221c6384c88b07e32466ad63582545d53d0bb1dcc711e15c5ac5d9a72ee44c7b13d2bc43c8a9632be292a38873162bcbba9e2d2ad82a95a21e1d863a0e0d69f9331165a8de8b507a324988569a63d42d50727a22d1b54c19a29c2bd3717621cb589d1aa44d4721e4cc47962498b3))))))
(br 117
(k 9 23 0x19228a4e84e96628e358751422144884eade1324c4c11522945883b84398653c25cb32ec2ac30d2d2b22b2b79312965a4b512d1552924e452854a2a1fc5d92b35430d4504e9791674554516621cb79920c9274558ae0973249888719c0bb4b4d52f2a380ee58c4387f30cab1122b42b8b315253d690619aa6095e0994b48a8748bb30c5296f2ae12e2bc25cc33545482ec9f3043081544e8c10ae5649f2d432e55ace5c83b87f28e5dc3a889166668ee27c9c8b928a55ca58610ce12c5643b93214c4487d15a15630c810ba53c5289723c264a394f29a4e42545c89eade6189993e22a66830d5f266a28a489eab26a84b9451aaa5a0e1392a25d4a294d2924c8ad2b24b4ca93127a2945d8a19aa9b85489e87b6144c89c8ae176b589e99a454a88a102953d2622e4b527413a9e93e13ad48454b51f428a4e51541c11e749072624e4309010fa16a8a86d3526644a8ea2629582a88f14a5645a9070bb13e234ac8c90b911e4c8a51ec4b54907b15c2ed3909f4f42d4d508362c20d450bb18459a9e15e13e4e88398540440496a724ac27d4719230423cb908f12e5d9860c92b25ac5c8bb13e16c6154b28e618a115229423c990ee0f68399b12b20c9b8fe0f60c24c8c11524f4891390b50fe3249b83f88126e524ac85712a274991dc5ac8908e0809323b8b5a0e3e88a92d5149885aa7a14a264b32acc7)
(br 105
(k 9 26 0x26eb18672ac5dd6f33e31cd983715e51c3e8539723042b4b318e1b4ab3661d429c9f0de2a2ac8bbb1e224aa858cab2728aaf21735dccd88328a58c579761562e52b2361761064adb313929c47833a6233c25cb918e15727c4b8a752c52d1b14954cc1a9e0639531f57b05c98e2725ecb1ab24c8a78c21744c4aa90215a8d8579763d866c53ae60a75cc244af0c267c8995654441d5f292059c6f2925d9972aea28cf20ea78c496514f5ecab94d336272d09595a429e3d98e14ec384894f35408f14e558bb2da2cc89af29b85ccaf16933d1b2569e8a59a72ce51c5399905992e29c5c97619e8da5a15e2622b4a194715e3a4a493929c2b94f09f0fe2ccb38ab08e2bc7b1590ea29ca68a12aa51cc70a78f6a586396f4ac1bc67a3629646cac8ab17612a9b9794542f66384a94e5d4a591b63c20463a0e081564a785dae24e4a591b4b4b50bb156163544989390ab27a28a5d94f56452d490b65384b95e1ec0eaac98e053a6227c9eb426146a94f2722bd2b2360655649c9512d25244c54b1ab61c1ad530a731c29c3b06b14c2ad132f253c0fe4548f2962ed1b07d4ad470d5a7a1643a93941cc3)
(br 99
(br 97
(k 9 20 0xb890113d1554e4710715944e52d14e272182ab85d25a52cb78a7aa60ea12d3d03b5942c87a27aa88156598fe1325389f63c12d0729214f4c4a593d30a5240ba8089d4b57508d8e913a2e44111b26421d2b0a12ea5d86145cae64b4608da3265784e497262a481f4508ee1ac29c651ea4ac368c112a55a8e14e4f8b92e614c598608b254ca287552c4e4808f62bc1acb509d2a25d84c8c128a5245c8ba13a2d4608990bb0cc3dace202092388a70ba2ccab0a717666ab2b187522621caf8772ae25ca7853c972c612e89896ae63a4bb16625a8083b8b328a524a89561722344e9472624051b08f0a62cd4b0ab296404f516b41c4f44049529e3d4b294506b51caf8d50aa9584c8b90753045452b28a0fa2651b13a1a4404e94548104e47f29c328538531ea62d8f2260f6838850b91ac2ac770a72846149684b4aaa96ac8c112d3a44b5016a429e119a93325ac9591b51c4e4202b29321e84687f202388a892b18f4544e94b5141027a8852f21954d12d524c9)
(br 90
(k 8 21 0x32ac6ad24dcaf90725627ab69552ca5341769894b15e2969c9372944e4408721d2634808ba2c62eca58b4a7a46c9ba8e13d2f25356f0b4a9ea49011d22a8a6850a72272b887507b204a4a5a16b09f2ec2ec834c49c825ca517429e9687b296534a189ca7a2626699e25a0ea2eca56cc1311ec810c633489b1e0cf20ca5a8e2da58ca793129a74ae62724b44c8b32922ce254a6949614204f520e2bc9e8b494927229c8313e5585c53127255454c6a9a726e52cb293d27246d474540f613a29c549562cea390120c5285b0ea59d3d22a4b429d390cd51c1ec590b60d63a8a508e23ca78ca12e1ec438ab1521024e8a72ec0f62644a87330a25c9bb7e2985c8c10f22544c8592021063a82ad6709d2ec3a9023b84193e29a12ea78cca721025594316f4f49b96614f1d54b16b3d559)
(k 9 33 0x3d9792d611ca3827a2bd6b2ae5ec9c9371ec4a8cf0835144f50716b0ec95ac619ec5857064883272565731316bcb29492becc8a51eca69470c90c921d2b1591af52c5798314251c5296b4b422408ca727251c4b844abe0d89883da561482a83d94e3189c9aa12aa9867b1612e10e41a360dc15e2a47b10e298b587516629c9c94929a3126483e94a51c610b90a51ec1dc490fe2b24785296613a1ed1508720c4e48d05d1d46a8b2992106318cd14e19229caf86308359ca9066284bb167176a2813cb592b0cd52ca71d21062589508321c838af2264f84198738641c2b8af19e62cb5a7aa785ed0725a51c0a93731660c528412565ac598cf15e3586087512a284c78a530618c2bc7b1cc0f510a4e4a2ac6118952d62846681ed63294565490cd67c6495613a0ee3a8c92362e68091312e0b58f651c2e8cd22a13c2e54b53c3f88914207553cb309f29c21c5cc3fa620f65388958c4b51320c6142f664880b4e54d4f0b91663246534230e2985cb162944051b28e17353c8d94b226b585c9126785ad731121dc5aca51cc4e50704084b94f5648333646c898a528e2bc399372aa9e89885481f9662245cad629420ca715e5152b0a885d5a332a1256315161c2cddb3524f47708e71cc589f09f0cf1dc40840a7a124831634ac5ac1cc8322420c44b3e28e5acaf0951064e5070c91872942486520e4ac6096b22a67ca70a71132d63f90728420410a418c91dc4550725646ccd2ac99)))
(br 97
(br 131
(k 6 17 0x99ad635aaa514d58b5ad2164958b90ab3a53d1334046489ea8e28e564af99331a61cb19752665a57329e2d6a494d0dfab22e4998b528e53d39)
(k 9 26 0xfa2847709e10209e2149717c4c8ab91e2cc568950f22de25a5d8a12d444c5993a2261532745a8d623c4705d8ee3a83b9450e92ed2b0a88551823b9010ea1e4cd03b97223c3a9450e6354278cd0f22b44a82b08e1b84c46b2565bc13a32b1651466a9615616c8085c88f15a4082d8ea1763b8630e614c598668fe0b510c2e4bb153274108551ac15a4e90132430e3581256b16c2705c8be2ec9721c2654915a5584cab22549c8590ba31e508b109d25a6488f28e13a63c4289c93d5544cd151ea5c81952ac9d70c2e62acd5b1e9996325652d450a115a1e8568e60b5a929697310152c2755914709d204588b94c413a40a2a2021d4a58e62542caea1922049e94d27251ca28f21552ec9c9452b23249594b065264a382c88112ac79220ea0fa1dc3a9850ca23c5d0b21ec5989916252c3c89525c4545ac2665593e52c27d8506b2ec9589ea2a2562c89eae629264ade25c2caac8488ea29e8a9990815242045930a3258b14922a3b8953045ac2c83792a2ea5d8c9145524cd29c8d8b484388f0ea28ec394216451c9509d6442d255ab215613a439010b21fc5daaa13d26653c8d9675ad5f09d32451cad07b5cc1aa4388f2e627421c6f2cc4549894502856b4e4a2a0228e5896f3161ec4051b080a8e6c43a823cab25cc59871875bd690c38deaf85585d8961ec4f8750de2cd590b5abe2ac7f0b58a12ec27075176292509390ab0f44a8ba156648ee28a4ac2396b11e5395e2362cc5c8a4848a025446689d2049c84b8b315e2744b0bb2a617254c8705d972264488b316c2e47b153274d38cd0775155909716655d4b18715e25c565570774e41dc5d17224407109225ca4ab25ac8d9722d4668ad0d62442f976274ab04f4472ac15e4f96309e16a5d8ee0772ac9681704e0dc5d88f1ac4b45b14916a4051b05aa5a4387aa961572ac5251b2b4226332dd9763543c91b2961ac59cb52e54708114b51cb58b929ccf))
(k 9 28 0x278f6524529475ec6a852c9f1662549d0da5142d49117b4cc4cd8b07b28a54d4f153296b582b4b52d68d83704c9661492e47b28e14c438ce2663185a57b29662c4894e1665ac6b03ba3612c4795f2965544a95914a2eea28872ce2d66a9521724283b91b2d609c07ca88ce16a4388307b59c838a294e3984f8428f645452863162354a38ad12a2045ac54d5927251c528d5316272a596a29ca292e28a15a5993d3341664e88a819c9d4e456ace28a4084eaa616a15a4e8b1202c591b0b10d6d49470893242642651b2666684c8a922a4b49c8b396a275630491665148d84a8ad11216c2789f10623c23ac63169984c8be51c5c84c9313344b05a8a70be4e84f88613a968a4b8e2f22b84c92207ca391b0aab52bb8a38c9334838b392e118488568e618b29c2b4b1274248891774cc42897172a889c8a68b5a621529c9324f462c254c28ee2a48d96a8995628e4c4264a3a7228e8083585c8ba4185a9662929983714e0ba3d94505dd6b13362cd39452a62445393221c2e4970ea2d6418cd0ab0792e44e8d519a5a84c8a70ab455790b58d520c0e4448b92ac4eb0e2f2a3837564138558b314e264a5008cab22a1e4439072e4548ad13a1724186529a0dcc905c9065154f07b28a298a388714a2d51b2bc5cc4b428e3e83e92e55d9913962c25d3153c568cc95612e4ccb384f15e55d5304ba724b4d50974f420c20cb902f9aa10e5c8b62ce5586a86e46c266a48752624549c92e1725649c93a2926696a0a92362cc5889f19a1d452899b163e853151614a681f441a9e6a8ad0612ac20d3127a338b398b514bb))))))))))
(br 99
(br 97
(br 117
(br 154
(k 8 25 0xaf24c22ce925621c9793d1662bc408ea8a84b13e2ac334a709591b2c65c49e9d2204b392f2e44e5592aa16622a5c9670763343589f1561f4c90b92ec24c8a89515421c21d472b21725d9b72e258caa89393d4ac4bc790479064a8baae653c9d05395f4ac525552b213a8a85c9790e21acb38950ee9c83c9924bc254ab15e838598791562bc132438950f21c14bc612d45386549d2521a88a92f1762584e85aab21dc2a84f1163243592b095b0a4392d49c2044c8698c21e45d05581dd5111e50c3192d264248550e21ac3e84592e5a8af13e204538bb3a5011552724ec438e724658c4e9474fc4ac545551924fcb188725e51c4e8958e749cc1)
(k 9 27 0x6142c65249f4049f8c915f58c3a9d28388da8e2ec96a52194564e72ea2fea58969450ca52d2f2aa24e52c5781aaab97542c5654527e1929698728e2d26051b09d39c3254b5244a4e90d530aa8a7a12d20e46c515812866d4a59a72aa5bd3d5c42d297b1e24e55cad94b2be2929d92f4c424c80a720e9524a298f25e2ecb893127258c949833165bc9389f2725954920e2ecb5b1a69ca183348532441d591491922ecb89395f4254e72965554f12948c2de3b92f17627cbe94529642c2ae52c918710b54c448d5512a2463a8d529246d0b10639d3d10b51c5bc98a7e56c46c8094b49c2a285901163171614a8a5e172919311452367485cab2968a386b0fe29c3097f24e9c88d94729e48c9c85553d5153b0b915e2ac309011061ad0759c1310c5ab23253d20e858acad21eca793903ba7207b32a4a92d2fa5a493945296988c94049face4ec262858d60aba46b39d2276949471ceb99151151151325a9491814a41264f4b525e32a8aa0e48c2744f9152e41072d4934e422a578fe1726089d88aa5e5987393b2ce4bc454552724fd4f04553b684ca94f13a6ccb394b28e48c9894e0e910a649764b40b328551147264538979234c4a494d25a2469c8748be96a28a6549d19a29d294052b))
(br 115
(br 141
(k 9 36 0x32424c4b447264b72861f42dcf50e204f4828310721649a84916e1042386917487976418979ea4c4428290861e44e85710e22ca10a493125a5b8e919a3289589912b25e104329431265d4938472964e823c49ad24bc9d953102106a18b70fe10296987132302d38d394932420d8d2969e8cf2e49f83a89789ea924fc4a95b10e534128192e2176a88430720f41f4492621c4428bc8b74a4454990f210656c7a92f0a24c4438792e42b94222a608958bb184478958fe33c7707f1421769487b13d22c9689722a0924e89da6a25620ce909d2644a8cf27e5580329a9051561248a90f0d24bc2887d20c3183f08e0ee4d43e92e5d98d2623d43c8952842d8570c233c3d88727e1fc4c81dcbb2146088f14c0e924c2b93111e1c42ec8b0c6454a128609a85b22a4c4773a4968f51f4a589590e1e422aa39322ac4e89521e5a81d2b395f2d20ec2844a90e2a69e84ea7e948648a19761fd351515c40ec5d9431725ac28a9214b4f4750f514b6047496b2e262c3297527e4ec7d0b513227a4e8a390a9689a99a2921f50504c875545150971562848789927a988c290f33c5f)
(k 9 23 0x13a26a9d8a10cd2ecc189929606b50d3f0359652da5c4b194f31657ca189952d2b0970830be23c3d9324ac1ec499312565989e92b1265092f0a112b24c1753b52c2844988511a1ecba8cd1825644789596a3589a8b333c4ac478971fc2563d58729625cac8b52ec4bc3e9590a1324418359662549d4542ec2ec418f62841589928e23c988cd12e33d671392ce4b4ac92912b53d491752a25c46095b2965e4ac8990a65bc9f9532ac2745ac4c96a1065d89703f16e17c478750f221c4a9432845986b07911525416a264a9a461ace95cc54d4b15625a7a94913515621c58cb50fe1ec5b86b0f2264968a7963274156a592a1632ec419922cc454978b525a176358790fe1165583893a24c4bc9512f1262645fcb352c2964e92d2a2a1b0e0d62ec5ba1e26a93a56809721d49e94b12e14c3b8b327e13a5b8992622144a89309917249c4284f2e245452599284264cd1821263c979097083284e90b19d2a88218bb56505))
(br 131
(br 154
(k 9 21 0x1152a2514669392464f46795724e5bc5448093934c9789e93b2d2524a995b0a74ac30295ade159605011812744b89e93b4545bd430ada529389db2612e43c9397f1ae1dc559432a64f53f10f16725c255151d256c59d2719a33d1b5ac2e657d0115948caa8cd27e35c648649822725389f123182274ab1232b2b5848d0543c414a49452b62ac748d746c5bc9f90f27a5a86ba4ebc82d66693d20ac093f0ab5642ad8f0ab5145cabe33cab95127e5bcb390538660d5b08b64ca784a8932722d424ca11152e433c751594f44ac7908b19e7485a8ab3344e410c6115e60c3a9590f25cca74ec5ac5583a4b913929c415810ee27c6785a5154f44a4cd0cf2bc27c6495631e35c24c9f0f61dc974ec53c35cac8af56c56c7713a27c3587b35e5bcab89e2d84a867ab24f49f94f2ce414d30a1a8a9789e92f09db02279570b99d259cbe9712f24bd390a73352304ba0a2d49f87919a3a51b61c604b48a1ab22b6b8855992334aa8a9a7e22ab58c0a4620248c8a8cd1926a4c995513e4fd5108b43c60474a562562dc4f9431233a456c9719a4f52924e19213d2752946d95)
(br 148
(k 8 21 0x27655c5349d8a2aa649c49c9c95129ea197d3065ad732160962a24087529e54c274c916e25e808959a6b38978b1a7654c93b5a15154c4054516b5649794d272cc91b0b930a2d44e96719e56485a924f4b9534b510a1144ecb705ba02b38748523424ad3d13927a358d1b5e236bc8274b74bc1ea9788d9d26484088d96e6689d8a4a8a3249c9272ac10cb18d31394ed5913d15b524c296f24e50d6b57c2544b93914e0b711e4fab219a648d72a619258ce927a9f8958a484aace2199535e19a8d8931a6878668b72d650c4fc35c64aa62e45bab21569c83889f96728a30438ab22e450a7616e8d83345392a9589f830a5625c4ad391ae5e45c8c919a9e854c9513e25cca8811561dc3e88507130466842af213a808648b72845c8da25654ca193d2f20e2335452d697ad22c64ec4e86154d11a1d4ca8d52b23a56729e54c538c2a7a1d258cbc95921e57ca78cf51523)
(k 9 27 0x2e461d7d346b396f14e4a89f99a12a4985cb3230e9e891ae25e53908127e7492f2d613f5450b0b892314eaca8a21e42cd323650c57ca684e55f4f493991306214aa891ace2722de0f4a71d22dd2f0afadeca8ca92f334302a88cd5ac2e50b4ac22c2756f3566948d9573263355308d92b2725bcc3a7a2dc748cd29e56cbe85953916e4fcb194523627a25c932d63553b1a62c6a189dab2192aa95321ea482744b8b7524af84995121658c6a9b132a53d45093214bc84ad0b5c44ad6f1514bc918a88ab0595149f86b0a15c4b487554c5444f44b87554d5912b33451527085a92594559b132a53c6496b24654c4f55955454c0c28db0242c9192f09549ccc97110a3342755153446c8590f0ee174698af17248c95ace30e54c4f52b2362ac4b9232ce4bc9393f3a44bccf41419243c4993d2dea88b5aaa55c13a304399532de654b69574ac9394f57c1514ecc92aaad91b0648d721e514aa8cf2d257cb892f11b4f55141425ea893f204544409a620abc8a99833822e49c8aaab64f4a296924e5e4b79572e657ccc96b2e24bd5913b2564e5434542569c95529e54ca2895a865ac8d97129242d01)))
(br 133
(k 8 26 0x7aab205643c4f93f1593d48d92f4c4172aca8a614355010a62ce2ec808538ee9489892d25ea485ac4b41405e4c8b911a3344a8ba0b912c59c5644f9321a48108f4a4565490ba2ed3d14b1761948094328a43d2309f05653159c8994b3d43a94914907327ca2a7a2922969e9590d6c28428ee2aa43cc2a0a292948539732264b50104aaae14c2553f0ba48c8d9562e4d313d13141497a56324c594b09746c96840976554524d51936fc52c8294d2e2554b2b0244c939592866d53d2761054ad310aca0a2743c8812861029892d28ea28988ca2a2d88f512f5cc565011816543049587912f5a4d997321e2d6a597d2b29482ed3d61cd7)
(k 9 30 0xd595b5acaa983362654ac99127a3045bc4f5514bc5cd3f12f0fd3532655c49c4f5571052628d8b5a5a27a9785d95725eb9aa627a1314f56b2b249d4b09faa6594b894d2024b49c94768c2fe9a9552da2d68a95b27a2149c98f2de69cc992d29660cab83f61c2724f5353160c11ea4bd5b236a390506b13522cb71395bc4f86b95605bb26ad96f404ab94b34c51c80a9e0d613aa782848f2362a20ea1f91b2aa27cd716e9a80fd7f68c1266b8b930a2ac770b53d4a989a9769d85a91b2e2214a59051566789a817d5ad7332634c4794516e30aaf9493625e45e55317946d3518549ca5835d3b2362bc5ba7e13b4d42dd7351c52427e6ba764b5a319446c13a0ca6b8f64e49f8a113e51c8983296e46d3b14e276b58d3a9608f2364fc2588b34c2f8970ae58cb594b0bc4390117614c66a9e22a54c9c85c867a269a8bb19227ea592d23621cf543c5e4061254254f50f20cf564530f544d3515953c5654d13951c5653f43c9392d1354f4669511854bc2ece90b513529e898a115e316a98a71262aca394529a4b453d0127a3a4a892f34c4d54929627a8da8613b1a6a7a5213114e498d31760a71ecb89152924e4afa962d45789f286334bf8b710695806b4e42745b91643caba2652cb19530f646c2dd0134c578ab25212a958b314e2ec9e96b59c0b744c1dcad98522ca98a725e12c2994b34c1957304b4f4958b31562ed23)))))
(br 90
(br 181
(br 117
(k 8 23 0x6a89f14930e9e976126a389513e4a4ad853893404202598e61264f44f8734fc2cd8342c4188595541c28e9fae612941d3b1294e4565151392524c48a8a491b4f47b89f0b327420d4f20e58d2f05fa1627e80a8621645432a2622a4c49e8812c65548985f17610e418c295622a348a71aa24c4f45da164a52312308b0973a41849caa2156ac97113935466d230974bc51c8117d4c51512d58c5f89da0e15141d550870994bc2647b12f2745384e92a22c57d2709527c578934042cc9c8809525245c94339c1aa4a5472e24fc8397317e39c978f746d35)
(k 9 31 0x44c2644d4770d2254a68a90af27669c454a8a0250c6a94b2aa13a6ba0e13a54ca88e912a704d18a9332a38a724613b41d2f1150ca599561f95917e4fca794b22618cb293d2e61ac48c7508708091354d230ce63c932925349488a93526e8d8691553544055f048c871494a497899404348a715e55855913135454948a70fe22caf94335c21c8996e1ae9d9ee0a9a6a49ca3835c1544c22a958d724e9d9562fca58b927c4ac989591264d4d08b9abe12b13a4c9751264d49394f3161acaf897a928089ca961669d89723627ca694712350c3f9ce1ce4fc8d90133c4d46793127227c41a1e13b50c2994b07714e54ca7a462fcb19270e607b404b30439ee58ca38531ea2fda110f26e4549e8330872cc3f89d9262ac4b8599422fc9393146c1152cca196325a51ca695917359d5f12f54c49c0a674b1650cac8562e45f94b2460932a5a113126a14c5996927a2a57508792d2da554b48b927a5349d9654ac4b94b28e565490a392f27662c1dac617d1b39c14c878ab35c594832ec0d659d5114e2a4544b325651c899691ae49c664e091b0992be5a4cf15251c8796319915295859ccf49c898a984e93257cd71530825a4ba91b5c41dc67b1698895a0e0598bf0a627c9b86baa6a5a7a554319012b662cac9471261264f55109f55c4f52f0bb1666786ba0e43c4f52b286a4822d3d13d17e3294714e43cc59572562c6839234fc58c6b8a497b21e61cc18294d71ed810871ae95835d3d1cc1cc6054972421c2cc9588535d6f27e316b389e8bb33c35cb7a5e1ce3c8809510b3264524753922e45096752c2de2ca2610227eaca4e0f6126879132d2284a94b417e838bb07725e29c4f8952b625c6788d93d2cc18d832864ac98907524918809264fc565274a50b))
(br 195
(br 154
(k 9 24 0x5f8210b2a76838a496653c4ad150b9a2a4bca192d10e46c335633acac93f1071832e695875a364b4bf93f27234cb18ce2c61265d8d344c2264ac5d8a9272524a194f2e6979071268084e48395658c8091b35c5950f1149792d2721acbd92b30634c2a93f2765cc2ca759561ae5246908750c9490f0e946d4702ed014bc498570d24ac2a29792d2264a4349313dc83869a1e4e49f97348c34c9e8cd2b253c9785720e6788a896a3658caa894a0e48c4a50127e4e44e45db821634ec899ae22a4ac8d92f2924a4508bf2a2a38e097f43c20c958878418ae4052312e4e435855abe1d63c87b82aa1e2ac9c8f62fc12e75a5e1d6a38554eb21c4ec8994735c3ac919663b820c3ca26679aa1491dc3c8fa2fc4a8948ce12917e8d84a304144ab1725bc93272126918338d617c478809665542ad431434ec2ec4e50156448c3ba1e1d651d3f39c2e6286a3a2a18c2a9590a6554bf92d27233c7b8e721e4fc808d72c634c9f)
(k 9 31 0xeb13b13e0eb2b656443a523b90112933c4a54714721e4ecaa9752965648085f3067387397e2cd492262a28a894a4642c5649d89d9ea2bc8d8e725255c2fcaa95921e27ca58815244a54f2e648d3104fd474c46b8f70f657cb18bb10b4ec4c51b2ca5448a9075c448c1ae4ca262fc4a87b20e4a5390634bb20e083524eb14964d1b1665ccaf8d32625449c94322627c858a1ab228e919154f4152264ac8aca0258cc592920e34d0b27220c63c948d30e74c44f8aca2a1a6529394ec5fc8a93911e64c8d94f44c64c55d0b12921e3388f20e4e43ac5d9ce91ace155326b398310158c39d2313b5cc48d3913e14c53c8a90652c1d696a2629220d1b1013dca184192341c59c9c91528652c8d92334c46d474bc5f48d95f2b6604db864cb352ca78bea8659cb495139c8797315e35c58d0b15f41c41ca50eb20c69a522be9c97122a2a20935451529a4e43dd0f16639c52866a169d84f9012864e52f0bf4b49e8a18c1a361433ad150934ec4bcd325a2ac858d751c50c8a8cc9aa2029792921e09921d0b13b41c2ed3948d2b))
(br 167
(k 8 32 0x4043a854c4789d14e2ccbb0810aa2845395563c23d7312a2644ec8b13b2947393527e564f709a92912e2fcbc95922a5c55343c2025c4b997643c4b88b236a189da260d20c5a3650d3b26a2fc29834a261fcad85450f4acbb2724fc39cb312e49814d2b2c624c5c93e22a21c4f887a366b94702f94b2ec9593f3169189199e41c1264a8879d24b49c8b98c60c22a94719e3549e8bf2961aa16c45a2625243d1b06329254d2f0934ac9889a8ad89354c4591310f2be4bca585ca2a9d820c9796e959ee27a59c3f9011264c4159490f64aca992927c43ca990123641ca392f35cd312f264b997d2be4ed5113e39c264612b21e4349752ca1025c8a90bea62b488a8a51265a44faae52c93891a7a1326a89d9432e24ac9ea722729694d1351ce4bd29024c9f4d497a0e16327c97a9227241d3f0a3a6a4b4be897a468986989346ceb)
(br 157
(k 0 0 0x0)
(br 202
(k 9 27 0xb8887ab296a462464fc8a9d622abc839d2d1aea69072364ac2b296ad22c652c46d2d28e50c878a393d44c39d2b08a8ee2fc405430e75349b9791154f483a4612b1ce2ad154fd511510a3aa62a62b2a58a58f22ac4392f286b881655924c5c53f4b42fdb905d972bc8a8a9a2940b21e55921e2ecccb0a09328eb8ad224e13251cc0b328089393d4acbe86942c46c9510b12639c7b90f2362cc75873885880aa64a97129625a9e847a1e918a39231713dcaa94d21e2de859271ae9589e94a1a60b951d2b1234dc1854d147226d4848d4722a5459727a3d48119922625434d474fd3110154c8314a42c4b85f24e1ccb389f2b248c6794709539c2545589f25651cb19161064986a48091b15c4c50f28e69825e6989f20246cab94315ca38e724e2c848d5324e4bc9ea0e1b735c8089792b20c678e72cc21ea992328620e9595925e3dc599271ae578408a99263dc9e88716e2cca38cf2b252c739234fc2a68d90f19e51cbb11b25e6848390b3ad2908a92b1ec132918e913e7596931e46c5b94707934e5645395507595926225d5128e4dc969434046989e8bb44c0796644c9d65f855ae69787588993e5c88989f2fa5cc4595f12f2acd71712a28392904c51b4bcb198128648cd699b20e4a46909f43c0f66991b21e6781322751335c5987f2ae4543d8b71261ae9592312325658c748692525a435d0f0e944c3351b055a524047489f226554bb06910f264aa8791ae34c949167b85988b5cc2eccf055a565449189323683aa6236176a985da02564a185ca4643c5a5291752be5984139d35)
(k 9 27 0x1370e74f4a390f2e254448d391272ec2727396624642c6990f4c44f4f717525e42d131512b28a814a24d0b16e9882e66b98d1062bcb79631ce9eab20baa69430e748c4f4be891a9a7b846ce71433dc614d712a2bcac9472469483f86793e2a28097531617c4c5230ea20c5b91b15e50c979a61234a493a0e1ae4bcb19b530a3a4a19512ae20cc58a5a022bcb2907246b890f2aa226246aca2aa989b89c94a48ceb11b2aa62ca38b32020991715f50b2ae98887a723dc4f491a2607e8a8d7094a168386baea9f8758ba94d1aa56c5f92652ca98a38eb2ec2eccf1a656451c4f4bf0933ac22cb311b4a46798312a2525d4aca0228e4a4d342c51c8095124e58cbe852a624f8ac90614742c98a5e1765b83b88db2e334ba94b0ca51d0f0528afa7a544ab89513d52c55d5942c4f54713e0ee5652f35c22c75a860b692f33e35cbda3643cc09591a694875a627b88d97d2c65449f852a965a4878b741c9c95552457d6314e1ccbb29a2364195527e454a18971155cca388aab228e6789f272246878b9b022e622c4c445aa656c5792f28e2ac8d9a62369e8318ab49c46c5d90f35c156418508ab34c8d82ac9d2ec2ac8b19f48c35d0f1261232d259c9f95b4c44f46b33e7ba260f7156c0a0e0a51dc1dd2f1ce2a44e43ba2650c35630a2a57c545691474fc4f85d9722c69e889a4e15245493a3628646d073ad35))))))
(br 83
(br 195
(k 9 28 0x4ad3d20a5e4ac97b24c32d232964a445a1614911a2928289a8f24ac3ba761ac4eccf0b4a56224c29b73064a4c0a162fc17e87ac62767493d29626e32cc193f25214c4786b31617ca18c0a1652c3189767c4acab25e6989d891821a7634c82a5627a948498461834ec9793f4d42169d99619648c3710509d94b4ac80a4627c5f2725c5ad1aa42c808791d22fcac92f2960dc118d312e2969fa8628664c69a9225e13e42d3d10633c4ad3958d070919392e656c8096326a26aa18bf27a6994b1052be9589aa8e13e4198f09315c3d8cf25ea784d53b1965248392b25e1acb588b0f65780168599324cb790128e2acba90512e4544acd32724d47494b0c620c9f9ae12b4ec2acd72ea5982524c458c6593e6996b1922a42964a53b2cc918678a59a6808658bf4b50b12f3164ec9c8c926a5ac1f87b33e958918862bca494f106b384acaf9012964bc5f9732864a4c585342c419492ec4bc2ed3b0b358c2ec2783f04622ccd90f18b1aa20c4b01f97631957095956b188f0be2cc4bcaf48c2cc9da921234d44d50f2e25cc9794925241c80a8621e5349492f2e641c8094b20a35cc193e26a1ec6b94315e53c22d3b13e1a4af9261aa11616c9f29e58cad86b15612cc79291632769192f13518c23d6734cf708315656c2b84f8a912a274cd94529e564af92b1768a92d29659c9f89a85954724cd1a0228e52cd311a2c63d8b88a884ea2a95894a9211c4b88ab262566994b0bf96b27d6726e0d54d4cf94b2b232d4717620e5593f4ec19a9a92b28a4b44b94b2b627e9db0620216551d3514c6b4a894925a2949f89aa0214ca3a860b94ec809662a2354a18692565349896325a4a49fa461662aa9e8ab2c634ca18988bf2868089693e51c9487b42ceb)
(br 188
(k 8 23 0x67883abe1d482815e3da6a53cb190126213f3dc44859152414989aa1d446a462964f891a1e51c224bb03dcaf48cb1ace49c52cd716728e6583999934e5accf8f5246988bf59cc2839a7a1474f58b1762a44fc9e99657c56507034d9f59d290b32e6324aa94d28e26483a4e35c0ee948bf20e62c32457c69814c6b52c8295135c59d7118b68c35cbb0cb58d3d15f51c2cc2cd2949c2a458cd34c54942c24615cb18c29156247b2ca0aec189304e27c83850c4e94d27cb295b2c648c594971014c44558957c2469a9312b658cc194b12a6a94928e24651c55d5f4a44e48d10114b4a45785727a2346aa7e20e2fc5253d2e61a6b389e96751c59894a4627a5d95542ceb)
(k 9 38 0x28e5d48aa760c592a878832ae5c4adb4e4b4af9732c62769a89aa862fc9e9a652cb384fa562463d98f0ae08089ea862e649ccaa0e4fa6a04b4ecd3049a0294849ac62022984c4948e926a4f47b48ceb09588392657c4b89d93a63ca59a63250504335c0958f675abe14ca48cd28e18cbb1433dc59891a5e20267867cba8d533e2a4b28792866b9712d251cca95527e9e97305f93d296949992e251d630cb6cc17e949ea15127ec98cd3062eca197362c4fc4fd292025c4aa973296ac92742c4188384f52919aa4a7625650cab01fa7a9189e90b4bc18342d4927e82818b2fcac89732c9e92742c3b93712b3d4a79732ae52c978bda7620c559234c41634f45f8b1b0650cb9a1652c8092f10648c748ab4b432c599234549c85cd07286414c994725e2ccb19234d42de5fcab83d4545cc4f8558e6292599714e44594f29a4b4ac89190f4a45ed070ab24c319052be63c2c6918bb0d627c12c3995641c50c9c99f32660cb189319f4ad3b19b4153502ac3f48ca189f4fc2cd4b3dd3d2466144a86717e604649012964dcab93f2e2544c198b22a43c9c935056264b99b313e2aca48af29e51c9784310614b48d3b59c18f1890ee809311674e5232763d827041a6a4f89ab0651c2a52912314c27c9313552448d632862cc22a9a8a19ee52c3c94d25a4f4948bf292b28a499b33e5bcbd92728625cb297f31258c4d5292968389d89d26e4689a89aae259cd509d9bf0ea234cd8bf2c68398b15e2ccba8d527a4c4a3880a6a9f8d3898a024a424c9f13f296a38398cd2ec2921997e859d619f2622249f92313262d0b2864149794912f4f45794f10624c9a93b20e51c8a93933d6b)))
(br 167
(br 62
(k 9 34 0x16954cb595f192252a496f0b28a52625cca58bf46cba9152ec2948b2aa43cf72e221e7389f12950c9395927e094a1e5bc54d1b12b544a68a6849a1e988b32ec4f93f4ec17695a721530a996e544bb21e4acb3a36968b783dd811d2334979513066144f9392e24ec5f91517221e6b89caaa9597312e9a887a8e09d21c9788b14223c498cd0bb58c3c8bf12a252a58993164fd2313122a82824c4c4b291529a1529a9d22b641820ca94142a4cd13535448c8708a976468418532544044990529429295966738c10a92fc8d9962521829a93f2964e50709d96f564c49792a21a44693920289848c599ce679352462848096f44c9f8692d216e9888d0b724ca592b2ae50caf87b0952b6a989d99e26251c9a96730244cc11352028381850f534564b310f2942965ba7222a4e52f10f27225c9889f19e2cca592f52451d1b11325e96843ca52622564f97e13b43cd715f0993129d840aca3542550511a0f624ca517e2cc3545c9534bc4d4499427b9a622613e4e52f3125bc6a88d2d239ca58d5a622fc608b32761ce5a42e4931a74ec8994b2862d2958548b948c6a96503db3248d551431529ca2a35626a89a9a2022029193926251d2d1354a424c97a924fc292419350a63045085ca8624c528d327e8389793f46ceb)
(k 9 34 0x26a34e9f95328a8792d27a4e4b189aa8621e448a9a5e4043f84d50f48c4b897a9621e8d8236b396e0d2a59352023544685b44c2bc6093e10614c82a5612646c9197e13a599a60879a65b91311b414b589cabe50c31e43cd34ec54cd511a20a46c7b3dc41c2e4408a18f697897a8e52c93893a564ec9f86aa4617248c3a9012e2274274a90d32bc49a2a2724052d08a8b9276419632462465793f1823553112f46c599d61664ac87057d0f286499270fe25c54d0729618cc78572d621c43d1b152404a389f35c26a12e9d9a61ec5791b19a3244f93115267848c7589d19e2464997312e27ca3a2a2241dc4992740496859a9250c879ce2461ec8085b8528f654c9c8a992a14c659652862045285f2750f15f52c4182e4418774ecaa94320257cf70b713a1e4419822762948d15325cd305b9a64f80ee7485d0be60cb59430f2324b392711a52c4aa1e2946685728e1ed2b08d284017aa65c94713e699ae0932e4bf1532bc4384389d9ee2dcbb05f9ee2dc4190528e10683a3612613e594a389520215c968932d654cb72468988d8af90517664cad9751ae5a49897127e564a18871a6a99132724ec659232cc2264f8f719a1dc5096727e5244a9bf336624419631a62fc1ed2304ea2a3dc8d0772264ac7b8cd12a32c4f9262266088a966758aa89933c15b0cb126509d22344197621c2ccf70f20f2828cf14a2dc4784e85f14a4f84e92a10e4ac9905f13e48c4c94911e254cd04ca2a608658c92fc454eb39c8b))
(br 181
(br 76
(br 117
(k 8 22 0x748fe25a808f72fc498a3a2650c525851492629f83ba2a4ec12f1dc525852b22549889f24e80897077454a693b4e413148c5993915620c8a93f1ce27c4c53b59ca183b92614c42d475cc51caa9512c624ca19792765a44a8b4a92449070892ad010ab2942a4bf27246c4b820c9789396f224aa9561122a44187f12e5f99228666d5f0971012a4691073043a8af0cd51c20d3b0e92765c8328750b944c1944b15e4f8b793b2aa5985f92328e2242a49f21c2ac6089515e2945985324c21c5595520e24c4a8890772cc7b8a515e49c4e46735535)
(br 89
(k 8 31 0x10222a44cf7204ab9792b650caaa6a624a58d511a49c44d2f15142c9f839ace25e3dc2912f1814d51b13d33c48c89880a2ac2821d0b25c16542c6a8371725bca6a7a5648086513a33ca188315e58caa93552426a1f88d27e524aa98516e24c6a8cf113625391012da13d2de092a59ae49cc186542cb393f2c655c8a93924698810b544d72625a4d195f2de60cac8af4f4b38a924e4d48a8ab09326a898832c62dc1d52341407e6b93736649c499711562dc979152860e69193927e4d457ae6115102918bf26a59c5b880b1215eb99631154bc8d9052aa2de989274ac3553b09693910e9194913142c4e54b01cd6d26295a2a2165bd3d09fa5682880a860f642d5913f2724dca4a7610b4c4678972869389593958ce7)
(k 9 37 0x4ec4ec5a5814d45f89313b624b190528e9590531e21caf93f2965bc578a919a4986b8c65cc41d4312b2865ccaf96915e58cc59165544f8b709351c8a93525e4ec54cf71812c6749274f435d59054c970a6216b79271521cc22c7f25e6b8754b425e9a90127e52c4d51510e4ec2ac404f710e4152b14b5541dd2d0ea918838302a9a7a6b86ba1615341d3531649c80883a2a4ed1b08b151414ad98529a664b49371523349390116e50c918e9236554a392f049b1e0fc1532ac2fb4e7b87f37e25c27655a8e48c438b72aa0ca4f92f4d44d56703ba6a4f44042f2ae52ca18b90be27d1544c1aa3282751512644cb28d52924d45c9433dd3910b17e2de5542a450a164990126a64c2551b0bf5249f8b7a564e49da622364d4cf0d71732624544553527e4ac8d93928e48c679262dc5789f20e87822648c959272be4e89510a24c555151051fc4d5012ac09d310cd27c9693912e0bea3883a5e21c1266b9492961ec4389f25648cbf19e2e42fd0f20c42cc08c90ea27c4b96f26e56c938831164044151525e1129d94b0419471125589322a25c3a90f1922dc5c88746c54c5ca5a50c24d230648a648c338a913e50c4197e4e4e7)))
(br 133
(k 8 23 0x448828f52e42e94710a4042265c905274166678d72ec1ecc919a0f24a85d8a4a6212d5244a92754ca514928444c9895148c49d830a5ae251c1dd4955c54d4304a97e2e475a7e25a2fd2b20e1a735c4f97e17e5d9570bf3045c84a95556466aa62a6678cf8e72b2b395f0b941c54db51d650c2e5131692b22e53124e2a646c1949f2469f8a4b062a22ec739272c695a7a0bb07b604a52621ae7a9990c158c254bf16360cbd86ba564fcb38cd16333c292b69812b246c408c13326d4bd8cd17e4c46796757c58caba4e19e428524a53ad29)
(k 9 31 0x9e80f644c5289c91a9194d2361ae829651595d4b33dc9886b93e1ee9d8a9a9220c2355f20e0a9a7aa495f3063a4a595527e50c4ad6d050c9fa2a4d52b1922ccc1a764e4939632b24b4988b19432ae52c428cd1822944a93111a0e94d4988c119a50c8aaa64ec3fa261312e68995540408a8a9051011a44f51305fa0296880a6a58c988a59069195620e12326a8097f286cf8605010ce438592761666487510652c2968d9ae64c4b92727258c3349f4a426a4e4ab3122e5470b724614a5785791a50c498a127221ca38c11666589a8cb17e2bc9590743c24c54cb298b2921dc29873166246528348d70ce2cc9305e2fc246294668531cc498bf2ac2929d8bf27cf724e58c5b88328e32cbb12320e2ce9d8af1662aa6699e1455110a4b43395528e4c48095919a1ec9c87910e27c4547315323410e2990f272a48294599766493f13b2dc5242c65354934664c4f91524e4ecc49732ec598a4a624044d4b1a721e42ac298b720a7484f8f72722344393b1012ccc90e92752b10108946c3f90f13e1cc359261052ec3996352c1cc748468be21c4193d16e4c43c98b19a2952308908333452923254414bf09da360ab544a492d21e48d2b2b26082565da0a176919151054ec3f89f0932dc4548921e62c4a88a99a3045f9967385c8af2722fc5988722a0933245f8c119a2145084d5014a4d1963166254ab04f90640459ace13527c8aae226a24e80a7e22aa38a483da6a4fcb895f28e8d84e49328e2be4b4832e2554ac8b322a59d89083033956b2a261672024ed8948c2ce558870fe19959cd6a4641c8d1011062728a9932462cc46cbf39ceb)))
(br 154
(k 8 29 0x57c3f143123145302b9a0e4c454d1324e808698ab14a224938b325c8288395b1d42ac8399220e8d8af93e07b34c604ac96313e2cc3996f16f44c989872ac3f8839264fc938a995221cd714c3b8750ce2542dca114a3541b9432a649c4f85f11e16ccb8c19162fc668a91724f441887126a3855858cb7a5ecf89f16328644cb2ae62542ca6488746c27d3109f0bf4bc46c8951c50c4f9231d41ec299070751a49311b38248cd53ac1ec59848d0720220cab11649c8d99e01cc8b62c5791b2265bcd315235d0f)
(k 9 35 0xd31230a910e246c58891232bcbf9631ae534a488aa7a27cf754c4b86982b21928d9ee1563f8aca922a53d2d23a41ee49a624dd5313e1d4aaa0a49c49d4721e15151c55c58c4c56d2eaa9a0a2242d24dcad99d31243d4968427aa8b2a27ac1887abe27a938a89954042a449d3d30aac8aca862029189ea5e29617e939573022a466aca0cb9a154cd71754044f959286a6955052c64aa64dcac9732aa614a194d28e254979ae3345483f9ce43c65501514236988a921e404b28878c9524aa9435c454c2aca18d3564cf42c15658c6ecb192f2365bcc38a92d26b9232aa27c41a7a2a693869a2a4050727ad699936a3545496537220a9b9733365c4ba98511e46c2ad2f202334b49272fa2dca19471d245429680a4655449ccf21e898808bf28a46cbe9d61ae2cd391130cf454655010d534c544752fe5f43541faaa2b24f8ac92e594b196929256c5653114b51c42d0f0d51ce4f4a196f0d35c4a4887aaa5a4ab9ad2b6595391ae0b948c7b931192224ac9d61132aa226b6a7243cb497532a564b292712e50ca994928a13e85a9a296838a3a369f84555b30e5a43989d1513022fa1892fcbeada9c8c2ab22626554d48c3ac8912e524a291b0f74141ce246599ee9e89f0979d6a38b988b16651c4bc7b99712e51c772361d44f88916e54cb290544c3ad0708933c4c430a9194b30258cbe9652be33d3928e524a297327a41c828979061d64f91b34c2bd0f03a85f8fe2cd3113e49cc293d20e1162cc5c99e1564485450148c34d0f0ba27a33cc942d67)))))))
(br 149
(br 69
(br 153
(k 9 36 0x105073a0a09354ca914e2ec878b51ae2043a8d31d62743dd011712d69a8a99122028db32594b2a0a9a93f29e5b4c18b516669c839ce16e2eca9aee30446c8392715e67ccb10734c1a727e73aca618408e71ee878c0ad619a11b724c1912a688d8ea21e3dc739ae16e54d4b083a0a236608b710730c1071868da0a658c1a8a34c39d9b1ae52d3d31a09e9522ccc190f13252c5b9ce55c9387715616e34ca5a0e2d4608d71ee4e8619d61ce5ac658c34045f4f311b2a69889a9632ae2145a89d32256cb698d14a5549ea5aa4834c5785f97b0f660c5991b2ca27c55a6a3ad491e64b48a972292302186a295b1761ac2a67b977176a496521e4f4668794d4aa85ba0a52c8a99222a1ae98abe2c62ca05fa921dcb9b1e3254532a63454c5c9655344f58126a59c939574146b8af14b41c7b92d22a3acaf9013a45248082ec74a361d2618be99653c4e8af0e72e6668c09ae554698a998141c184990b1a92878618ad0f65944f8f52aa1e4c987327a3a4b908093d604eb08da924f4f34d4428a4a6252d510b3a0e3cc878d733e29a7493d29619a41cf70748cd2922b6809554d47b858a1e60cb595f24e234a593d39d39)
(br 167
(k 9 30 0x28e16679a2a69ca1989112604b69651ae43ca690b2924b411279873a8e13f39c598af1a6b28bb13142c6b8ce9ee5c4ab9430b2a0a74885aa20ca7585954926255d0f13153496898a462c54518104c8892a64c4bf1a65242a630cbb246748f30a197615e798b30bb34cf70af1d62cc658ae262668b120aa2a6a14d39c98a721051d211a6b95324e24e798a89cebe94b079a62324f72da5941154c59931239c448c955455d4d15326aa48698f715339c3dd491d620aa696516951ca58739d254445523514196798c0a6a2cc759231d24c46b94b2a29689d8939e61ee698e91921ee6b94b4e42622ecd71a68593a1872ae50c8584a986808b310148c51caf0bf34caf8a496552c19664d011a63249f8b314a5dca39432ae2bc2fceb2d6b485d96e06d2ec2ed5f35c30c2141dcb70952fc53865b3e186b393934c5494b15e1962dd830b515c10ab193909520c9a8658b730c5a8bb39d0f19921655ca38871ce2025494926a2dc5794b3342d243d3b1ce7b8514b71ae4d4b396b1453dc5495f31a404b18b319a32ca199354c12a618cb21621c7b8b319235c6083b8af1ee32c75935166668759ce0be2dc2b8b31ae30d3f0cd54464d530eb48cf34a50f1a64fc3394316e2bc4a44f8b72fc35d3b2aa0a48b7514854146b527326262549832ce2c430d4b1051534a4b59653dca3887a4635a1a67ba2a1d2cc8829662ae758454a89a62be759431522ec59a6a2929685897110e52c548bf332554a28b326a9c8588f72724a4a49e65c8334f7063d2934e5ac832ee2facd8932dc30d2d13157c7484a4f33ac51515094acea398706f22a6b8af97e2ec6590f20a52d1b)
(br 181
(br 115
(k 8 37 0x1632acb696754454cf713241c859470c5a0a224c28f72c61ae7486513a56c2054727642d271151634149d9075542c6a89691992d25594720ea68a8893aa6878a89272d258ca690113a9f843d3520e3cca390b3063349f89aa0aa48544b4956524658f316648c334f719242cbd9074f443cb388098b3dc7997b15349ca393d27e968a48618bf1ee75c5a9535242899b3225ece491519a2c4ca9671e65cd3d05f8b12ecb491519a2cec99731e6a88298d72e63cc5f8711622dc61a9a176359070bb1927a95b2ee17693a6a06453520d530ab544b694d342264a4a620605491dc3e95b1621e4548f70cd1623dc388791925f85d9d29a9d70ab534d0855a0e6244286b132498649491773a4a6aca22a0e958d5157c9f8c08b10618bf2ec5b8f73122c460a7a5ecad93f2ee49c4291519a828bd89e98b162334bd9673062a296b023cc429151ea5dc93a8e8d8878e919a4049a9232922fd39)
(k 9 36 0x5d88a85a5052ec9c9831522d45f88d5f4a98b12ce27d0f1532bc32d470bb1961ac439692c661c808792f64fc428951522fca19932ce60c2bd3d4a454c9f9562724c49696527a51c80a4e0892ac4292732667c9f91525a4c4c185328e4f40ab17e83885604938bb30d1b15748c2469499a2cc2aca919a2344c8930ea2dc6058b2fc5a88527e50caa92d1022e4649390cf8cd16a2dcbf0ca46ca18814042f85590e3d44e90f13e1562dd7705aa46544c595506d15e1bcaa98717748d35091a1ea189c91b3345442cc55a6a61caaa921569e9760bf15e324548b54d43794313e5ccc193f3262149c9ae2729389386ba722a29493d4ec22429ccd0bb2e44c8649661566b8558d762c3169c9012748da2a0bb2ac42999342724d786f30e5ec878cd2ca4ec5b93f30617ec9943414f711510a2365992908a8c15a42bc54ae62363f8672f657ca392325a60caa94d2760af4a53f2dc33549115059a36669ee2622e53902ac8a8c12a6b489a9151843e94725a2145497d46cd711527a535270649ee5385c8d71864f85787b96e18649ca989ca2a4c4cd0f723422a8d8732764fcb10c32743349f09d29d010832aa1bca495f2e261ccf8d714e304c189527a24e4e996798b18414bb24e5c4549692ee5253128e50c49d2d0e955c538b12ce2a69e93f19a41d0b))
(br 97
(br 195
(k 9 28 0x4a44a4a2a0e2c41068389f2e44a47f246101514af1293cc28a809152462cc8d87f1e6409051010fe55883a1e10e3cc6993a25251c79a162ec2cc20e6993927a49c9d9432b4c19470429a64c50b13e2844888a96a02e15a8797627e43c4a93a0172ecab10f2621e4438c9272544409291823a49e8f621e6591b1e66b94b037891162be84b29a264c78c11420ca5a85d89232c0eb4a57d2022d4a886b10632c4c93a1745596329a2740f86e236559ab33662c56dc32ce29a4a48a9010749e9510d65549c85a51b15f3ad072e69a8b88379772be174aa97122a49ca2afa28ac78ab69c3345082b45090e32c9d32469c9f8932e252c49d5f2c65cc55afe16259c9e8cd1762c6bf85999268441c771632acc58838ba32d3b14b0fe1e4418b32764042746f14b17605c6b95506e214939152021ac5990e264810bf27a346938852965fc669312a25cc8aa8e10112a2c49e87b0a15149d21e16283a4619a1ae8d9493cce7)
(k 9 30 0x1693a51b1d26a4c48b913e2bc75969544b68a8a7a09d4c5730e935c4c52d1a62a2859550e950c4556527e27a6254d29630639c8d94b51c1d239c5589d1a68a8b91ea5b4b294d2aa4f44296324e4fcc490b41c2cea890b1ce87832d1525a4fcab8bf13d34c5c8eb15e2ac85a462ce26a7498917613ab48578f2392648bf0f320449cab0b146c8587999a8089182fd0f2369a8912da4fca18af19a5949e8b4a166050504d51b39cbb96734e18160d4727a302a995128655cb99231a627c2865ccd59652c63a5810bf34ca893f14733455d2327a8386988543c23628e48cb197d1563f8bf166684e752c334af04ea962fcb69772e634c15a49aae30a644d28a12ee5b50f35c43c588c916e1ac668e927a21e9189f1a655ca394315e5d8878d09a68585b8af13a39ca888516746c588d727a79a5210623624c3347f4d49494d0c226a3585b93a2ac17e7588d9e65885f8930a291b41caa8f33ac4f8ab21c2fcaf97325a4c49398322aa3830258a0e2aca98b715e748839391264a4b98e909d3acc199f1561dd3b02c53555c4a53f1293ac2f86b13a1fc559a613e2fc34d530fe24e798af0f346c4e8ab28e1d62dd834041a683a4602e4b14d42c5296442f87f13e4ec9693127221cc1a1e12616a5f9ae04d4c441c8530a244cf8a4b022928d8af13149c66a0a1571821f4d727648c948831052dcbb0a4a8a4c48a98f2a22fc9c95f19650d4b10527a4b44f53909d28e13a948d70ca2045f90552c4e52710516a4889488113a6089495332221c9e9051025d84c9071ec4a4cd12919a2049e9d62724a4439493162b4969e61d6284408c913d2b41d25093d2ec4892d1472624c8438a89624e8c0a1e0da594a69312da454b889925aa585f8b74151b0bb1851352ec51cbe8ad1fc4b4810f31451b20241c5f95673841c668870fe5fc93ac64fc878f342da3))
(k 9 31 0x8aae24f52325a4c43d89f2e44a8a919a324a490127e49c438af17d274598839ce2fc2acd71961312e4438cd1ce7582e491afa8788aa8e2fa48c7392728e82879a1615250c194cb08320e6987b97227abb89da922acc1883a0a11539c6996626a5f850cf72966b839d351ee9888a8cd17e7585f8cb1a62c455a022963ad47073a6249c448c9202858698d708732c608b128e79a8a0589262ecd31824ecbf8532962a4438a585339c39cbf123156a18af0f72cc2029d9d62163d8918832ae24ca18af2ee42c5f99212316642c194c1092204d317243cb398327e2fc4e9391762a4a58ce192a38204bb30a324a58f735c79a5225217e35c5595f46c9d89d17250c50c49a162bc878a1a0e20c7b8b48e73cc4f523091a0e27a3350b1d6274378949ae3dc5a48593e1722ac6b9e6698858989a64f41d28d90711534caa9810e73ac87a6a10e52c74a4610b54c408ab3343a49aa02037052a16398b713e6988321e17c439472362cc2cceb11b39c578b90bf35c20c9894324651c8597652d290a39354a48a96925a27e808949ae49cf30b71ae3dca59011d62bc938e70749566688a9e646c42c7b8e71663acbf265950e91992e4a5929304b5)))))
(br 84
(br 153
(k 8 33 0x358d522a2e45a8d719a5591b5f42fca48b51923342dc6b8cd4d4608b90ab3545f4cb1452628a8589671aa5dd393cc598bb1393ac7493d0a6a0213d24e58d4920e4b43c94519a2c467d391d2064a8a8095359c405154d44048aada29a40531115634e713516d5ad550809ceb994b13529a4c55f14943c15e0ee738f754c4d4bf0cb1769887b96d28a648a99d20bf39c19ca99965cc608d52fa55454c98ae26c4c68b1058a62cc88399217e7494553452d5f1152be4d439d3d2cc5148a93543d05082b3ab188963d4534e5fcb78b330e554878a713a4fca68c12962bc324f729e49cc68eb272a487396b2ee3ccaa9272729a89a9ae5ccaf92d30245565)
(br 167
(k 9 35 0x5ad630bb50d0b28e54c918830d72cc9793926a4545b8b525a28a4e43398733e64c5f92f07d20d1517e4a43089f0f63a4858b514e57c96ac632c43c6592625a4e42589316a42da709d25a2fc5a92952443c829492e45984146f49c106878659694b4a2aa616612d24d0f15c2ec4c5352525143c92d246c59ce12942d5717d0c595f39c498b32ec4192d25e49d4b0659262d45c98b0b349d3f066931102658e914941449953246454969392964d4a392f16a3f88097d2de2e46a8a9a1e1fc58c5993b0fe2e45696e2d4668d717e06f4ec6b8b730654ca693f2ae58ca592d2024d49320a7b87b92f16e2b45f92328e4146595e0f739c1fd0b2640bb4bcf746c0c94bc5789f2762c4a3a024c4748ad1012c614e949962024a52308124c404988812645a88099a2cc608b913b28e6a8b1a36758408988cd0eb4a5450bf3dc9f8b302cabe830ace4bc2fcaf16a379534a44a497a622c45089319a3dc3ea361d64e8949722622dcc11aa1664a4d71530f716a354b28cd46d49098965454949ce29aaf894a4627eaa87b8eb17220293a6a11b1661ecbd8e7306c48811ae3545a89f14e24c0f624d0114e60d4d2be48c9aa5a0b926a8a8cd29a49c94a7209f86495e2948a97e1849aa022046a95319a6582cd2742cf3)
(k 9 34 0x2faa1a1e6643c8952962c443969083304668c909dac650ca593f5144f8bf09ca8a9794720a0a2b42739432ae19c3f93f24e5989cabe0c620c5992742c4c8570e762c4ec930cb1ee51d4909341c2ec91ade292274524d5172594a69231027586594b35c55cb78b113a2cc609271ae13a6584e9921d64094d25a524f30bf25e0af2fc4388124e3dcf312a24c588cd404334738bb21e0f67b8932160872fc759e615e334b328e35d290d49aa50c409652aa3cc9f8cd0770fa10616cbf05f9ce5d8559668d93924608da523dc9389f1ce4d4bf1562ed010f714e8385da161ee39c7f0e743c2165d95f0fe4ec8a93f0f243c5f9071422644a9832961ac524b31ee3cc4f9ae5a85d82c6a493127e8d8b30bb26a939ce1ae2ecf727604ca6246cab1768a9231152364d4b295529a4b47b9e61ae3dd290c94e42ec5b93e19a2461bcf712d39d010f31ae5788d93924e18ca187d27a35c46cb31121cc9788d97627e948b90b942caa97e1564c459a0a1763dd0f09a929202558bd9ee2fc9190f2c649caa88341c658a487385ccd0a6255c9194742cc59433541ce43c319232ce5d9722644b49305c9ce9c93f0e71fc5f8af011cd50af48c938c94e45f88120a2cc498993dc5946b92f1ee9486a8b3a1e24c3f9062462fc49929196b783dd2327651cc187f17e534969692924a4f30b299251c9890f27e334858b78b132c7391525a49d0106a8934a50729d6b)))
(br 89
(br 133
(k 7 20 0x2521a69494929c53ce72ec809050d31aa9e891ade1aac98990b92d2525271291f427a6b8cd28632c4f971132525570d513a9689793110e2fc7385fa9248c499012861aeab92d0b91265253d1e65a85392314924e2d455d5f0da6b8830861872ecc99ce334798995ac6aca498613e2fc2fcd324e24e4ca7e0a534c9e86d28632c738bb0a724eb59450e74fc73)
(k 9 28 0x14939c5b9151922e44c8790e73042a65acd50738ce54cb78bf30491891192828414bb6543f85d95e20a2eccd082aa648cd302ed054cccb0e72d23245c8d32a611539d0553c4cca783096e8d85c9012d25349c8d52d4354808ab2723244c4b931aaf829e5ba2a404ab9872961bc6a8404a496b03ec38414a72e4a99761ee5a88a94526a61c4887314a1dc578ab1928d8bb94f34c1a62d4f720a55c808af236ca85a97e9785d90522a9d89a880a66414c30bb1ce354304538d50de27c9d87f20c3dc8d97e1ccb59a10b534c368c32be2bc65a5212f65430c15e8da5e60c809775a4264e708162406719633458a2ab48d54ec46cc915f23630e618e72965452909a93e2a29d972099405330c305aa36978f715e29c9d8b92663549ea924e44d4648af1223348d8b91322d446d2f27649c9c8d553427657c978c92368a98906f236b488db1a4fc9694929a4a54f3ac0b51767ba9e4fc578d32be49c3f8ab13e2dc9d9870de1ce539390af2361aa5aa2a4cc619ae29e5acc393f28a5345782bc369352e44e42de579724eca98d55145887f0992045593f0b91f43dc9d0b913ab486092215e758a9a360c15449e87b8c12e43f9692d5150a2b02a4814a5a8af13ab7a520949ee5a99a04c4570d521caf12f3ac9d8b94543ad832ce1153ac6119a17e9f8758d622a5889794e618a28a7a6a534649552ca6045ad3d2762d49ca4e2d4af15a2944694513a5ac3b87f2a6244408ab16215e8d87599a1f430c4e8d517e4f82ad6919c55ca99491aa9386a87f29c2d44e9ce2dc39c538af0de6585249f9352d4539ee14e334c9404f3))
(br 74
(br 97
(br 117
(k 8 20 0xd309499a8089798217e2c4b512215a29c59d070fe4f49d09c88568caf2aa1ad1424e97d09a93a264588e62fc74a2a302454428732964c493949202244e709d27a52c668af1454544c89115d0127e274978b78f21854a46931249c2bce9101204544992e24c4aa93d296ca8274378b116a1fc738bf1224e45785689d0ba2646509d45491a024fd4f20e2d4a896234c6089110a10e568590f22624c85697d1dc21ca10bf1fc654e9135085654af0b124e2b45089313a59c40a9e8d813a80a6a41c4f51b4cc29cd5)
(k 9 30 0x22a07f39d0f24e4cc5882c49392939c2c8711ae4ec4f8e6236a48b7a1611b39d071aa079a521512d2a58438b1126878fe252278498f245446c9939cb7849ce70ee265010b12ac8596a1262965a8bf14e218caaa21ec3487909e1dcb898139cb491510627c838d72164cc939552922ac850d71ce1944f91514e65839c8a8b716a3c8432ae5549e8f305a85a8fe94a7e54443c9913f126a494b10f4cc5591b2026688d93d29642c8290f2442c6a28ab4e424e27e798912963990f094a9629c5b883195214828911560fe9a90122a49ce71054cc24e7990f10c1cc4a47f15651d0b04bd013cd3908710513d5247310a6248a9451e64fc9d92928e2dca887f09328ea59332724bcd727416f404978de2643349e9294d4588558ba49c08680a8e2dc2dc454751623542fc3b1560575a4489272751b16f17e5ccb89551324e49da7e2029989186f17e2444a4b11291643c92722a61c9995541c4a453a1e1552527993d13aa49050d624caf0e724e2142d47f0e75144c8a11562bc1fccd16e4e48089f2167486a94525205921449b2294894a7a5c48a8cc8d526412f514732521953915b52463c488ad2ac29c4e5670ba808b9a6627a6444990f10a14d48c9eace3347112f26a7488341c214279152cea380ad24c9e8b114e9492f26a28a2e89916f35499a0e1dcbf09e8e922a398c10f2244428b514e4bcd70fe27c5141845390221e498418362c43f8408d612c6a88393a13a3553909d21e9994710727a6b96e2861620acb753c4a53b13d22a2c454d0f14935441c853128285dd6734a534c48ab202264a488390a32a988e927a51c669150fe35c8292f46c46c25239a8a4c49f88525e164998990b4a028a84bca711a2d46686a8ee68c9993f4e46b88da7a27aa48b7aaa7984f8a7156274a3894a5e28a8290f16f5fc29d0716209327d011aa16f1943f9452fc9ea1652cd3))
(br 153
(k 7 24 0x1392dcb594d404a98890bd8bf34ccfa9210f524cd1824f45ad510f361c43cd7083aa6aa89cae617d5251b4d4132bea620f346c8794b1aa3048087922a544989ce14934d0510513920a9a8e70e746c6b94b135272879152621e4cb09a9e646ceb1391e6af88a8eb28a534e9)
(br 167
(k 8 23 0x1492d25bd690c694a36799392764d491857a525a93f2fcf30a650ca59230fa8089493e202738334f720411b5a42d57d246264739552725149a9e649824d0129c46cd713a20235cd520a43c3cc6ba160ca16943d3b10f274c795f1aa1623dc2042fca2a1ebb94b20a48cc48879aa5b8525352624a48292354c3dc1fd5335ca38524b74bc4a4514ab93f1314e458afa6242fd4d246354b689cabe554335493cc2dc2d298842a525bcf319a35c5a52f2923a48294b2a21f51b0a719a12625e8a96a0fe588c11aa7584c8ad0a699a408c12aa414588d513a54d0b34c10a4f8a524651c9f88716e29242ca294b29c7389493f1f4304f313149c43d35085a526689113b4e4a983ea2a22a2c4539532bc274eb10f46ccb)
(k 9 26 0x26a0f2a890f2e25549889f10f264a589796719a51ca5a36236808c293526246c809d220e9e9a60eb4a4e70eb2362da7999d2aa4f4a3971132236989012165f84f84f8ee48ca392f13241c5f88709315c20cb10f339c2c47b0d613e1c43b93a49c2448089d27e2c49390b1e61ec839231061bc9c87b93e558798f717e6b827d2917e48cc113a6094703e5f4738d71021d621e6992332c2150b1473344c4f30bf40413a568f34e43045f94703e39ca58814a43cc6b0f319642c668bf24c43c21eb798b0d24d4808b7a526649c885196699aa15a42c938ae10a32c34d071e639c448bf1325586096f1d61ec318f324e604659152d24e42b9621ae2ac859390fe41ca5894a5e2c44387b0f339c938bf1290b134ceb10f15cb529c16a41c798a511a699270b5334608a49962643acd520a1968784e90612f41c419271ee5595ec38545351d2284a59272aa5c49e9010d34c43d96e0e717e8d88111b15613d2a24551b39c5896a4141ee5aa0e0ce2fc730bf2441352ac9c8af3dc9793d262454358e720a1fca707335c6a8949821ec4a4cb0af43c3cc65a1610732c858c12ce4bc8d8b71ce43c18cf71623a4418932756b))))
(br 153
(k 7 23 0x182a99ee829011865445d98319610f32ca591541c524eb1074e42656b13d35c4c8674145a8cd1124fc588f70bb43c429272624b43c87ba724547590139c35c0fa4c44ea0a3ac5b8d739cb90e71d6af85f87b87724e9a94d19a4f45c9e62724548094b1563dcc9)
(br 97
(k 8 31 0x3e8ad21e69a622846a95324e8290730a454a38812a2404948c916a4e45dc2fa65464aae50cbb9474a4a997f16e1a65592720e6684d482a0ec184fc829693022ae5a96f2a258c24c730f2304a190724e859d21ac4d48705b9a614e9a93d11a21c3b86f1921aca38ab24e41cbf0c394e978b910512f34c9893522a4e4d70d710742d6b09cade55c9485b8fe2e4a486b13d49c0d666a0227a4384c93927a59c948b94d434d3f13f2165f9e652c2521d50116a49c2d466a6a55449c9d046b0e49d4b1434b42444ea7a14e2fc5a8810bf4d5150b526a32c9d8aaa5e4fc52c9d53c2b44e92927a7985d8939825c8a5929354eb)
(k 9 30 0xbf19a41c5b8d72c643c85843c7b9ce59cb79572964a45252f16949c3387f30658c57c828cb2ac2ad0728e4fc2ed0b0cb24c304f30b917e2ec809293ac3ccd71491353349e94b0bb4bcbb8204be9434ec499ee19a524a50ae149414cb18b2fc43c7b96727a52c018bf2c61b9470f73cc52cd70ad3acd300aca4976a1963216292658609e620c43c931aeb594e19a2620ee7b94b272699491722fc39d0f0ab41c274a590715e2145d8cd3ac454698b90b93cca685fa1e41cd50a49ce1a6878ab9ee41c34ca89d635c404f318f4f455d472969485a479a6a22a7592712f51cb28418b952c9f874a7a1ce839551355349690f0a51ae2a29e8cd42c30a85977157404a389f9e63ac838669ce35ca5a52ca8798bf04a4cd43c968879aa7b8739564f45c90b1822642ed1520e2c66b84995e20d6b2d449c8a90121e42c6d0a187d13a17657c9f8cd42ce715f1765387f0af88594e334a5a522525b947037a1e5f49a98f514ca8d38da1f4d3094827577524539a6b786689d90b2e23a4b397743c5889d19252c39c8597621eb785d8f61fd8b10b0a48c125e3b9b532a16934c8128e9487b2d46249c869a526a850cbb2e443c176879cea9842c1f485aa6738a72729382de15a0224c57ccb2ae0b534d0b0b625ea48b90f62929f9e62162b81a9351021dc3f9e63d42598f20a4ec43d5325e0ee8594734c42c4493a10b29c5b07716eb18c90d332c5c8378b916e739272964187483b96a21e6687b17621c978b92bc20a3a4c788d19a2923a482aa62fc6a92f34c3d9630f34fca390b19252c5c9271ce4c8508811222d4b792715a22a4e87499213a4547d18209494e8099a1025c8af9aa182354668c9264eb0949a610e658af35d4f)))))))
(br 154
(br 89
(br 137
(k 9 31 0x4cc7599e5bd672861793ad371375ec3589302653727c678f62ee91869ab617e43827ceb2b64b84cccf4ec15a9996e126648a90cf2e434c61cb525a4cc5b8a93541565f8b913a24d6b1711922d467a360cf1ea3549d93913e2e4d315b27619e8d8ee24c3387f10e2364b86797e48d3f15f13a4dc8d8d512e16c9ca4e0999d633c588c1126ac89d2362e46492710e2a4bb1331722365f91616e27cb393f19a2a464963033d7d59cbb99f4e4cb83bb0e15c2dcbf20a1724b88724e5bd4f027d4f1bc558cf2d629e3e99654c6182726a8b92ec5589c93a4c4808930c20c12749914f61c2a4939794dc27c27c974fc53c9b8ab1fc1fc0d6608cb12a1fc9d12753ca98935ac25d1b0ab05f9321e4afb2e3544393911e59c648b930e6188b01fcc32722e45f8c90c33049b8ca11653ca985cafa24c91a2a12e4f82b84b93e3396e7986083b89b9760ee294558a113e25c3f9721165496a324614c30ba9722a49b9394fc4fc3553d054cf316e9392f27630c7714212e498cf2643023042d49b9722ec2caa22a4ad9872863251b04eade6948a8bb1164e44ecb90822dc3f9a62d657c9e93f25a46c8096528656caa8d54cc604548b2a4e132698931764cc2745f5334e424cc92b434c458bb0bb3548d8ab2fcd705649f1065a4ad841a465dc2045ac7954cb51522c42b8b70e6274558ad8bd93d34c548971ae21c4993f0971ae2fcab13707b2b6bc9e62a645861cf33ac5bc5fad62a627cb72642a457c9b94d2b61ae358b52d64c88b19a2eca198706b93255a362be2021d62a46088a15c48c8f15346c46c798f64c83593e2ecc90ab0ad0c95457d27e2a4a193d4cc2a6aca9e132324698bb29e48c478b74e4f7)
(br 121
(k 9 26 0x59c8b27a2fc329275acd783255719a2fc2beb5b326bc3e88a1751632d5572f2ca84f0b5244525871c5010a9235c439731ea2d44a93d54cc38b92644980438c2b797e49cb517613a5445d9823247b09d2521522745d95e6a8604604a2a92144668f55e49495715c1266a866aae988a293119a2ed2f0af13a07f4f4d70af13d2757509559c97875b0e25e2755f0bf4b4669863b21ee5f41ad230b52be14ea28cb1aa2747909928457d8112f2be4185cc7913d30d4f15f5d43023bafebc8608920ab28a5fcca93d19a605790990a41d4a11911b45154f3245cc5d85d98157cbe97532e24c4e972246d484f49796558cc28bf132b48a78cd1729d822c2e453b226c420a8a15b1dcb4841061ae6c8b3665c5a96b35a5acc319a23cbf9671966042ad730954ec30c412461ed3d13f1ad544ba98132248c5153b10e6a8758bb1564fca297e1512de5d4b19a35ccc2aca16f3ac5793f1ee22d4f0bb01e4eb27eb793a3dca28ab1167385484e852d489e97b17622c2ece716e4fcb18f754c1c461449d7316a6c45f8d5644d486a56b1325d46aa9e6559956428a9784bc5d9572ce5cabe28ab49972762e618233559196a983b956156738ac93b2d624c4e86b35469c57d534f439da90991862dc7ba362f22e4a88f73726a4b4afa13246c3f9591765a46a8c32fd31053973324658bf0a7354cb8cd13f2d44bc1d4bf30c6156b1732e49d859dc156430c674b953c4bc6a8bb10e2ac7b8cd17e1ee3093b2d2d4a728a859c7b9525ccac8ad27615a478579d612f2b22b5791ce27c4393b25c488950a90a93ac5789f2fc2c6758af2d61acb516b1d62445a90227416a5f9aa24e2724a4eb19211e14caf0ee5142d4ab0b53540971e5592745acf506489d0ee75a5e6184789d0d52d4bb09732d01)
(br 123
(k 8 28 0x2dc4e8a9292998299ce4546b85589e8e61e44e99322a8297127e27c99882af64e57934c34c5f8c20e74cc698aaaa635c8a91628a49c4cb0e2f22b28aa86115614a71232d45bca29761922d4eb0c12662665f8a9a9250c4f96927222a5d8eb13a35d6b0792b250ca48b193234d372520e75f4ab89f25e5bc4b864a6e1ec2fd5315e23c5a92909907b2d4458ab48c2fc9996e2742d44cc7f15b1dc4b8bf0ab1cc9485f13e22c759a60ee2a6698fa0bf2d4bb0699ea538919331eaa1854c22cc916a5592926e21c5d9ae8082645f8eb38a6a4979c124e6481d8a48aab19292621520fe5f96a5fc544988bf1162d44e87f0ea654a19330ae18cc38264c117e3d9ae0872d4bb46c4bc34d530c939d4f)
(k 9 29 0x5aa7622ca29763243c8b90b530c9495309d1165d4a995f12e32ca48c3404515950daa7654d4f04e9531828296f0a966c559c52aa2ee5c4b78b597545433c658b71822de539491262c44146596f2eccc8f558c24458c48952544ad0a91625584e8915555935216e6b8b39591425bd390911161f4538950ae2844989d12e1e4408b715a0ee618cb40425e274c094d5cccb955162254a894924e3d4544bf29e6a8938a28ca6485cccf12e4f4274c11625ca662462e62fc459513524f53309d30c649272622e44cc5f8ad152829692524e53f13f1011922b5332464ec9e94f272a185f8b513e22c9994f1d4b58d51722a42a4b113a2c64e4930c31dc2fc4e95609f57c4397612a4f455a760bb2c44f8950c3274e7454bb92726e2720b115250cab8cd454cc9395bc5653717649ca49221323544789115650c548b90b10c22fc9795f2d22e53926e46c4dc8da7a4b82fd49093264ad2364b95930caf0ee53c6086b0de1f4a28a92ee39c2449315a2945c93b1020ea9b92911b2ac6689f176649550948ad1322c4c328a2445587f0531924b8a9030c8f25212a55a4e1563389707e58c998738ee1ac4a49f8ae27c0ea3ba5e5f8568c909f2d45487f6ac07723c4a986578578972741565f85890e2d6739431261f49da6e0b130c5489d1924a49b86a17e5acab92f18625c1ce60cb99332d650cab89727eb796a17e9b8812524ec4989d18427c5f9a60731ce5f97632d010d516234c2ac9c9011aa9d8bb1721766697730616f4f46a86524e2e4578cb57c6085645ca2a2c46694f16f4f49c93f30c1dd5529ceb))))
(br 79
(br 137
(br 153
(k 8 24 0x4fc9d8932aa2fcab1d6334488c35446092e2ec2e5430ab1ec338559962b2d38b88d72b26985446b8732aa334648a92ac5f8b90cd25e758ee0eb62d670cb1ae6a8398a912e32cb71811ae9389dade13a17650c69ab2878be8cd1aa49cf70b90c319232c4587316e16e5c8bf35c274d51ea53c2f2a78833825fc6b94315a22c6593b2b2142355551ea1645f9a62aa3d4ac90f3dc4bceb4e42ec2b46a96e5bc5496b12616e6b8264d32d45f8259962aa938938649562fceb1514bc35c35cab30d01)
(k 9 26 0x938b585d9922ce6088f0c11764e893ade24e6a9d621c498334608371dc9e86f5dc1bc759960992de53ceb17220c498b118232ca992e193194559162f28a87997633480893ade758570e61d4658932a6354bf26e1560ab3ac6a881126b59ee0be932196458bf276799371aa2a65d96e15602e49d0993049c9e63dc3f8be9963a44a8bf49c8a9512deb5845af624cd702aceb1262dc65af20eb2ac6b89306d32cf32769f81726093911e5bcf31322d65f87319a1bc6485d9aa4dc3dc9343c6780b156426539354758cb32aa78609565fc748508c15a41563bade0ee5cd3709922c1aabc8ab4f4d30eb156ac96728e4c480866a4e3555f27e24e878e905f8ca7b85f95a4ec15675ad64e43ac990a999a2fcb705dabe3549f90f2725dca393b25e5ac5b8ee0b95643b8e91324e4a88c10eb2fd4f045ab2404a89953164fc9d86a9562fcd70bb0a957cb489d25e2543c93927e264a799e09e9761763babe51c1a4bc956176748790ab4e44f4eb1164ec2746aa9e2de0ee5d8a8a7a4eca38cd0735a434aea6982e49384596e7992f28e1dc558eb29e33c33cd31394ec832d43542de5d84b25a24c9f8ee25c2b88713b33c0cd5dc33c970be244ed99710e6ac5fa7e23cb392f1764ecab0975ac3582ecd32dc20c699161e62ce51c6b1162ac9fa4e059d2711e62c9da1e4bc9e9435646693f0b92ac5bd552fe5dca381649696a2750126232474aa6097274558cd32c28632c1964b9569f96b08b196938d535cc3))
(br 121
(k 9 29 0x6d5633555f32235c9f9a711251579053cbb2fc5786b13d3ac9f8cd2aeb993b08119119abc98717e60c9797b0f64cc9d9812eab79850a650c49d4557cb28a88b3b0e1c4a18951aa5e4224cd1512865a8ab9633765fca18bb2a24ed3d17b1d6a785c9165ad7312f30a4cce094310e5c4738b71aaccab206655953c9dae6d48225450715ac2de10972654d48b1af2b48668f75f413a978d696310e24cb92d62549d8a799a25e2e5c130627e7b9430b2af255d69059565390ac979544b58334bb1562fc9f8af1a64ed731961865e569266a98a78dd97e22cb39a90af97222cd4967059564ab85f9aab98cb173332b496b2760ab2645a45f9862d25e55954c5e42a2b9aa69e84c9451aa2e44e99517959c2fcf70d56a57d4c41722d89d88a98609126e2643fad6254731aa266668b51ac1dcd30f612e34c5a891152274d58cd2d62dd7b13b1722fca7967186a989d95e0773dce70811b516b5d45089d29c5a95f2a625c29c531a61bcb981a8608ee6693b15e17254cc315317e998c28bf1127b9762f60d62ec3e8e716e2255915a14c478d31ee45858cbf1692b4cb0569865cc7a8771124a4a786194e59cc58e715e2520d24a4b394e2bc5487d19a4cca29961293346eca712930c7a9332ec21c21c6b1ea2248b0cd0bb11619a948af5ccdf9b11726a4b494d1ea68caf84f2a64cc5ad554ec25454cc32661ec3353b52430c5646592a2a45c8d510e3347a8439769c8608c32cec1a4e87849cc305a94f354bb2f65cc998439ae4ec2749527e16a4bcaf09d3ac1aa938f532a39ca98f20a730c254b534c2d4569ee25e44811e2da760ec358939165b8a912927210e61cafab2658998b529e35c2b88912632c378a71a63ac6197e0892fc998f712e21c3e86d1a6264508ab1ae1fc248791d630c5685f9521aa4e93b15e0d34ecb71dd01)
(br 117
(k 9 25 0xa28a28a197330c5157901dabea789795f70d6324e32630ca1a7604c8ca618d312a32cda9710ee2ac9d93a2865e5a70c32d429ce70a2b3a172afa6625e1d2618bb5ac30cb58a70aa1d42fc951621765a8409791522d4b90bcaa2448bca66648c32ca5d4488991125443f87516234c658cd2e22864789553c30c9d13b15693afa19653c16a3b8f20f25c9271513dc979aa0478ee5653908f4c44ed6b25e32cab85f93913b5cc738cb12f276b8985544b48b1a862ae93ade0f24a4648b58a71621862bcc9122116548bb0e60c31964e88f0fa25439b2a15a224ab12934c4b3161763256f16a1295ac4a45d89111e51cc31dc2ec4b8a916a22c6988f28e2acbf1431a64cc3c8950c32d4588cb29e9d8224cb17e2fa27264c989654a49f9555ac2fc64cc91864b4bd9575141566191e93a020c29792e63255f3025d45c531196b78b59ce2ec3545db4e6a4a196911651d3d1291492b24f420c2d4c328e94ad60302258e6618975ad5103f89720c3d8432ea1ac2ae618e6186938ee0c35f5690938735ac305511865c824e4e8d530c630c319a9f86687362c55c4b8a927e1aa578e724c16b51d512d22a2bc96727a69c3988f1965c4808ac9aa8a86d4c34e459c4e47b96768d450771454ec1ccc12d62fc28a9384b182618515016541863b87b9924e58b0a70c11e4589724f41525c88119627a619151ee66c939aa4bd3302ad6b22a5cc8317e18c6598b28abd86193f2021e412c9d122294548539ce5c412c4fd392fc454af129324655550a92aa608b50ab4f4554b89aa1d24a45653327e4549c8c3192224b950d07)
(br 153
(k 9 28 0x52420a8387d27441d591aa34c8a9962d41aaaca72276b786588b2fe2648a96319233ca28b554c20a838b5a4e6a46a89915332415a254cb33cb78b522a408731551822b4b88a71925643f9392ac34cb10a2a0e2dc4c9792a258c6496f2722bc538730ee33ccd1594f49785a9af122554c587d32c4c8c91155f4978a116a0e62bcab0939964bcd541cb787f03c8af126659731ea4f43f92f1422645a92e156608838ab0ee5445b93d2de1fc4999a34cc30538892743986b2a65d86184e8b132c5a8bb15232497a020cb49cdd9573365acb185729e5bc34cb72be4bc9e8c31565f861845a0e1ecb90bf13a2bc458b91534f4979ae12e20a5d8d70b2324398b903e9454143045f9565ac4a8b109d1e46b8c919a41c2a49e9262aa2ecb58b725a4f5531051cc32c839a945422a4b90735441417c7d14a544648d52d62c45f8712e5590554488c125aa98a995629ccb0bb2fc39882a7a49c414b91aaa485d8cd4e443cb502c4ba9765f43c98b2f22a5271266ac3b9532923244e8d736a2044aa027384053b2ae50c9790f1564e4f7)
(k 9 33 0x17911654cd9a862aec58a996a21ca796b0a997621c398b717e1164c8b50ee808b919e30c938af2e61470b250cab87309e3dc2490556422c7905d916948a7a925a45788a9323355330e306538259860a712ccb34c938b90c31ea2b4498531625ec6996717e1dc44833ae61a64c82ed531ec6699e11650ca7931252534c98a92de335631470c98cd316698af16e1dc9b8348712625a8b12ec4380b35e26445865ac62a69f89714316e19c4b93710e1bc2998706a29c7b0d649c5c97766c0d530c5d86593a54c9b99eb586694927273a1e0b534c8a8cb35c0c135cdb8a714264c6690f62d070404bb1aa3044f4b509ba2a5456b24e7b94f19e54c568b927e2bc29c16c2244b15a14e3b87d19e22c4e47b34c398af3462e67392717254c25254ca384b34d4f06094e22c5a8770f654c8343c6ec335830f75ac5c9452dc83824d0710f20e5fc9e9ce54c5bcd324e658ac9691ee33c15c8a99a1cc4b9320f728a3249e9a3162176738830e649c5c94e58ca993715e2dc83a0a28a2d6659ae13a64c3c84a8c38b4857ab24aa1e59c9f99e15e6089395a13219e8399a24e828f50ee12e6b845a7a19e6986b9d22522e49ea9e19eb196f17661a760e639ca390112a414568c91722bc418cf1432e6304578b91062b4b52a641cca8579860808ee69af213f30c829572f65bc8a84d0ae58c548b919e224538af1ee6b8bf0af32cab)))))
(br 74
(br 97
(br 117
(k 8 19 0x2bc4b8e70c62d42c43989e46c9485791615a334278cb104252d58af1940b5404652ce32c9c8ad49c5c53d06915eb48565270b1184b4845a521e45448d96a2529e8a719a5f85f85f95a15a3983b19a2045588d9ce29c7703b91e2ac18cb115e1ce4f48b08f19440874a36275151aa308b10f212e2c4e918f29c0c2478b21628a82b56f27a4549304795a408b893d2d25458b0a8ade488a2a8e15a2c4dba3614e6a880a522ce4ec99b56564a89622bc319c10b51dc358c792729c499694e420c29c56a024e824cad0af27423c949390ba46c488e92c41dca71d5071392e2544c897925215ea39311392aa2c9630af3cd3f)
(br 121
(k 8 31 0xa285b0e62b44396b1ce15a3f84cd532ce4547f28e1d40f84f30e284439670e6ad8a70834ec6b2ae16e9f8a99ae2fc274d51270b65e49e87f27e54c3a95e27e59c2bd530d627e3f88717e15814e8aab625873893ad26585ccd34a42844e8c12922a65a96b0d24a46992e0af13a6593b2d216c9891513208a94f2744b94529215e6a85906b1fd85132ac82d8aca762849c9832ceb989d99a2d627e20430a524c4488692b4274f50572fd0f09da0231e59d0f0ee21e608bf1ec2844049995915e4e8bf19a1dc9f9561421ea25cb70b516c568bf1aa2ad13094ad662cbe8990e65d48a94519a32c554af1ea4f45084e95a316898809564580763aa524543b9852921f45f8398e71222bcad1290741674a49d4ed1b)
(br 115
(k 8 26 0x2a62c833cd714d43c80a5223c0ba2cb320b25886b95627a16e3c853a022d46b9550e220c1c4ad1622ac9d03b94712e3c8291628a835eac96a25253894a022c4404ab0ba1dc9887215a0b5564792444fc20931564aa9472864f49494e49c45891aa62dc8d8830a71d446c9305914f244b103927424e8791b266569820c25e45a9430ea51c4791b04996aa88ab11b4a450855a027489d850c7943c8a87f0b115a2fc5585696a45487a3613b4a5592aab483053319650ca28750fe0751fc3985a92e2ac50a3629c59c9d20a0b22a6b3a1e0e911b544b528a2ac5387513a48a9208d8cb16e49c4cd4f0632ce24cad524918b1856ace9493a2ce9f9152623a46903994e2dc999510ee22c489632aa16a4791b17e21e21e9491b2b432ca10832accd)
(br 131
(k 9 26 0x9391b2721d2399622644cc8b0ea24c3c8399332765a4a488111e5a83c9222466a8ac8c60b143d1b33c6945a8794542bc3544a45653915a3999e6042bc438d25bc43d1b12319e459471594548093a0f259c4888b10e3d4538e918433c26608b5d527524389912024bca8915274ac9390c66b84cc8d99e3b867832c6a99e5792930e19629d0f0cf22c15e9d89da4e1dccc98b10e55c4ec9989d22cb518124eca853ade15a8d82b49d35c4cc4195f16224c4388f14e48d4f13c4a49c9150c62bc2753309d54c5f90124629c4987716c1d450871156354554d707a1e441891153454308591392d4318771d22c48092e28a2fc8796f24e1ac2d8a116e0cb1cca710e23c4b9472362b22aca292914e23caf33416aab8bf2762b4498cf2b65ac669930cd5d454caf0f218c334578d54cc5c42754946c04f1a49c93ab7a860c9a1e35ccb0b3959275852862a6aa8c8a662d446d3d1ea26474a7e15a16435c931d22dc5a8b1132608c581d88095635c3a89354c2988308b1ac1ad8713f60c53454d3f50c322404578d72aca4883376998c78c7a0233c190ab292ba8558559621d47b0b115e33c2f12953c15ad19872665f82bcab16c2843a8c11267a92e16c678b1156354308bf8e633266899a2a4a42e2998cf4e46949996755cb48c7a7e64c2465153919e5a49f97f1ae5558707b10248d4f0c3a7264c2ad3322c20248c4b939514a7ba217122c54c5b2ae4fca3a861222a2244aca025245653919a51c6ba9a1011cc509eaad8ad92912f4e422d8108b2a6b4894ab21568099106b0f63c853c695d49d13d2a231ea49870753a42c49127e2926b8a49434cc4a4f546cd3)
(k 8 27 0x14e54ca48ac9ae1aabc9270bf5a45142d5131622fc4ec8f4e418223d3b0fe4c8730b514e2756b13f1a6948898a3a922443c89f8b52fc43cb124e8d887849a365549c8910e625c3595b0fe6689d9472bc46c87ace08d9260e615a278d61730fc538f62c42365a97e0f63184e9ea878899a615e1ed672b66784549911e1e4678b11dc2740a4809450ae568b5122284b58b10e633c514af0b515e49cb58f256c8d8cd22c569490d34e49396725e4f4a296e1dc4384f0e613a4b8899aa26448844cd715a4f48d8990a620c3b96a4a422cbf0c296e588a499a18f4ec4b967266538ba95e348699d203f35c274970ae21c9391b19a3d42024c44c8e935c691425588d89c98f0c60ca6788f1aa878a10a62b22c8af0f22c49e8e917e334cb)))))
(br 153
(k 9 25 0x16e10709143c9d34c1dc879e61d443cb3b421a6a8887a0a1e634d6310f20eaa8334f32ee49ceb1634f54922a44c14943d8117d2ac225130899a64b9932de49c548a49ce14d43c398d53cc415230b124629c559553ac8aaf217e16e6987315215e6087399e6fcbb8a49aa43c9185e51b3cc589130eb6648aae21a624c668f22925e4759911ae39ce91050204cf5149e8ab10f46c43d7f2aa2aa0fa83aa6a48838af35443c791492a669887814afa21ecc95f3065549f9ae3a48a91313b3ac3a4879623cccb09121e304528d319a2bc34c32d5331629457873a1e8392f162162398a98919961d4aa8b125e5f85eca299613a7392f33c1552a4679451d2454a899b41cab0e72a633c559731322fc5a92f35c15a53ce70ea09d2b5531ea4f40c52f3cc2de8a88128a2b4ce9492aa75835caf9552ad130aa96e2fc608f52c65e4898879ae3cc43ce72922de698799d66aab20d35e4389492748a8b129a54448ce90899a6bc8f719a19e398f50d32fd7736a55427489b7e1155f42750f2be3d4a495520e49cb584ea462bc2b87317ecd85f89d8b9a26524d335433a5b9b529e3d4a495f2aa514838e91ee2fc679ae2e213a354d31ee97841cab22a514eb0ab3cd390559d61d6798ad2761d44986a9a61541d65f9622742ac6b0bf35c5f51310222cd314f54cb393f0ee6ec2b881034c6927445a2664c44d152de2bccb8a79ae3cc34cbf1531565a92714915b4e48a88b17e35c9796b27649d070d72a4514e72dc3542aceb21e1d68985513224c6b8af2761ac4089d1cd01)
(br 167
(k 8 28 0x27216f6ac0965b8f658ca294720e23cb50fe2945f94534e59c5788b1ae41c5141ec45a1e2025651517b554b18d72dc45547080a8a4fd5b54c4045e50f48c1ec5e4b744c4e4879132b22441c8832c421e9c91317e6a83da5e699271ce1672b24f4b795b1023dc5f96e2d447822d1521e2525e46114a116548870b739c938d754c1947b27210f54ca49133341ec9e94e1ce4985f95e4bc6a9e61aa544ab93f24e29c9186b9162a63546694939c4b9075ac13a8987b2b63345696b3164a4a294324658c538bf15249c578d71ce55ccf039c668891d21fc57b2a129655071aa45523356346ad8d712e51c9c8cf0d344c9d84a4e72263548a9e62fa4588a8aca7ea98454e7226939961454549789312939c1eca28e71624bc4e893102808d509d2aa9e9270bf44ceb)
(br 90
(k 9 25 0x6b92f16210115a798b11d21ec8aaa648c298f72dc35c58939089a72454b712f54c1167b92621e5388994928e8d8af15316e24c539e669816e799432463dc93af22c5971131273cc55879a522c454a7a1292024f4a392f1d269a0e1072c48a9271e64bc4b87b3ac14e6b90f39c2dc34c8b0f724c34d1b10115c3ad470eb4bc2c4e7080a52838d703190e184ac87392629c9e96713f3ac5b9e65f8bdb2a58d810f64e49b95b22a4fc438a912e1561ed131ae49c35c83a3620e57857113272978a49ce6788d951073aa21e68a9231133ac678a76644547721e0115450727a2f243d29079a361567395527248c898bca1e41d7d050a524099a4ec202758b7093202334f327217e5893b2861d69188d8f72722dc79a260832ac5b8c145448c7994e08daa679a1e1ee2fd070c10af1fc9d97725e1ec539ae13935c9493a08da265594927e39ccf5ac2fc978454ab12e2c4e70d61fc9d8758c129c4a52321e1568389d15e2262627399e20e2fcd710715e3dc3087f10725e538bf11b17e41c9e87ba464988a91325224c8791b0fe6684bceb1ae2bcf311322a3345799e15e33c7b93d2362fcb134d87)
(k 9 30 0xd306997e7b9270a91a68d86995a50c438698ad48c334cf0e61421a6bba1e1a63d8899aa0c98c26985ba725bc939621532362c4399a66083550f11648caf0770c61568987b1a62029187322a24c6a849947334eb15f11332c8392314725e4dc9d89d126334eb09d3dc22caf143126678a99ce2046a8a385fa4619a48c404669ee2e66b93b126046c1858ac61ec8b2861ae1ee5ba262364e86792e08391b2024583d8c61063e89cace58839aa21dc22d9b25e39c6691512625c4e9d615e6a8cb2ad6b04f4ac91335c7b8cd0e65544886986987921e2a48a96b2b24dc4088a9565b9012641ac570f6a985b92e1bc2bd2f1d624c21e548b70a98fe4551b15e0c2558932fc2bc609aa0668af5e46a93b1164c9010fa43c6b8979824a45089d12ec385b8ab2021e4399ce1ce659e609ba464888b19a4a4838972fc3595b27651c578931aa50ceb16e27439c839961aa6086599e4bc32d050eb20a244578cb19e698d7066d852f2116a192715e34c2b4b132c32d950d32fc7b9070ee3d4b9a1e22a30439d0f073a1e658d724e5acab8d515e34c979e612343c3042bcd534c4b86999a21c9386a9e64bc6b80b660a1e2765488b19e2c46689739c34c558d53dc32c3350f2fc0ee8a89d1aa304b395527e404eb61ca7)))))
(br 153
(k 9 33 0x20a0bf28a448af12e20446c4895a53c2250713267839c891165c93b0612f24988285f92725a25c6096520e7395620a358738ab3346a92f0bf2c6284459a724e4eca78beace236669e610716e3240ee679768286b0e71bc9d096a3643c2fcf335c20e2c65db0e6ac9394f2ee5fca9833ce7414e91632762a68783cd5339c6a90725e5dca79273dc236be8e73ac39c33c34e829072a673b02724b28d71d65c4baa7a05597e2c46089710243d150879e6738b516e22a2ac9e97621e939550bf14a24c409552e443c73aa609d43ca793d14e25ccf0bb2b4514aa98b27a33c5595332c2a65d9150670bb2744589721e13aa285c926196a98ba8a29768a8b89812a69e85c853adeaa89139c91a0a0cb10f2ece719e3acd50b58f32de2e44e86b21e8a9a315a4fca98cb35c3acf70aa9aa4146492712319ab78ad06946b93f554cb54c35d450ab1dc2c50f1728389d8b710f172678c58bb19e3545f8b10f63d4a19671965586592e2b44ed6f1d6415135646b987162324a194d29e8996f2fa514534aa95659cd594919629c22cbf19a29a7492f08648c7a85d8659d25f4498cd17e3d45c8ad39c22c32c6725e838658f220e48caf0cb24e2fc738b92267587a8bca5e0ee5f9e61e61730d6bc8b12fe3b9270bb33cac9a91d22e461cbe9ae32c5686baaa2e66a9491eab185f97d3dd390cb05f8e65b93b2e616e2ecb99ae554838c921e48c2dc9d14527629ceb12f26454c9319f15e29c259712fe1dc498972c47b9130d70d61231acb706b3245781dce75cc758758b725c5886ba0e20e5a88990732cab03ac6ba5e62c5a8b7a2617674ae232c939552a640841cbf16e54c54cf31ae24cbf8759621e63ac9d16a48c25ccb5f501)
(br 167
(k 8 30 0x5645643787704394343ce72ea58c749450f7454bb27e25c668a988b32cab89895e10139cbf13b35c4c53d15349c5c85c85c90f304898ee2ea5bd532fa2941f43797e10e5a8a12ec1ee5d97525e44c631322b23055b0e72dc1ec830879829d84b5592ae15921c479763dc8b10f15e6681bc871ee1762e43387f11e2445a94e1e42e513142264d51531ce1fd3f13b35c2bccb0870d239cc58af28a5bc5c8b51aa0e7564aa90f0d544cb997616c43ccb173226668d749c39c933cc28648ce733c21e65a0a21e56d0705d04f324948b516f2fc608cd066a2a538b912f41c498cb15f2c6554919492529e86a88b4fc32c53a4e44ceb)
(br 181
(k 9 29 0x12e0fe4c82fcc19325b8c91023f8d20849d84b9ee1ae4e8eb3cc9197717720218208a5f8913dc5a8898c91064e88d86935c509561ae5785f8f715a1aca98b720e44c50a5e1566a85f9620668fa559ce17e097264ab1ec5c82fc911ae284bb1122260be5d879906224648c115e2266b9260d71768d84c8f659c8386328648c448af27e678cb06a9ee43c5f8d70e71aa659731320f22fc15a3d4338732ea194c10fe0de4e891185324b98bf1425d85fa0224e659e61ce828a48772c632cb98f620a17e879061622bc7b9261ce2744544096924e274bb126304668b93ac43c6a89ea2a56c158b920a2647ba7e3061ce3b92341ca705c95311530448a265f49491b0a759c454bb27a5dc748a99ee0f720250cab2fc828a9a460ad2fceb1130812923491b0ab2fc565770bf4e4be8a71234a460ca505faca454eb0690843ccad32410e5f85696e668228938d71762bcab89354ccb0eb06932d070559922ec8291516a29c878970ab2dc29d3b0bb24c2ad07172304658f617e156758a721e1244e8c11965885f494882a36264838b943c6b99e0e92a613b58c8797128e1ec4882b10f2622897657cad93f0bb5cd1b2b213b0a25db1615a498372aa19a2dc6b9e62e68385a8bf3ac3aca715332c2ed2339c8b)
(k 9 30 0x1011162724f4e7226284569070f33543f8799ae24c5c90f11312667855a461430ee20c67a361ae7b86b8cf0d24bd1310f23c3dc9307b8ee39c9ea460f65f858d153ac43c7b9e6284bb09db0a8a9432ec9e8f515a4042b8791d2594979832e651c4046590f12e2e4e719a2fc498204bb045843976608a124e8786095e0ad43c508af35264835a5e1e4324a192f20c355731ea1853dd010879765c8c296a24c564d718532c43cbf3cc5886a99e10e2467b92f3065cc49a0a11548cad93b126202799433ac4ec39ceb41ca709196a3cc19e559552ae6b82b08132c62d0f19341c3686595e9f84586a8c117e7b83acb521e7990113a24c648cf15e4c88d8b905f9765bcaa8b92867380d2328911aa4bc46ca52725f4bb35c2dc97025cbf0f22ac5d96e79820cbb2b26049193913f45493913156b388d8bb24e116294eb28616e898b90be2b4244ab23c35ca10bf1ae8789f91b41c3dc58d1b1424549e87f21e2b47987997e66843c5b97651c809072725a445879142156758b99e62b4930ab1592dc1ee5f50154c54cc128635ca389b85585b1ea17d532f60ab2dc8b2de2b6608eb0eb2de5fa261563ac3b8ad13f35d770eb2aa978608478b2a027995e1562fcaa99b15e2b43997d28a20c9788b2623cd23057a2a24c938b51153025ecac88b2864f4899272fc7b20a24e0fe5f8a99e629251c898652e24f4b992f2dc9f97714935c74a361ee49c9f9531ae5a43ad1b20283859cbf16e2d43accd2c42262f9aa06515a334f317e35d0f26407d39c488b913a25c668b70d644d1b12648c46d07083a36478ad1122bccf19608aa4643c4488795a5ccad9272ca5d93f1261760bb50d0f12e60cba83d93917e7b92712615f3248b0bf404659e6123405771322c45148085f24e7582b99a196a388a8438a11aa264f34bc22a9194525e5249b9472d24f45c9272b64fcb713d10f2fc51c8933c2dcd71234143ad0729d79)))))))
(br 159
(br 89
(br 133
(k 9 24 0x1fc618eb0558bf3acc991b2ae23655ccf2464dc1dc6187f11e0ae379231cdb70a19d6404a70eb0564a29296dc52cc91ea4c42990115c5f99e4580adb725c16a14e6691b2e223c29d4b20a13e988a5a5adb96f17e25c5c8a2a9e6981640c42c99e25c698f32d42754f14e17e33ca920a53453d450a70b2514c30aca62a889b9d55e43ac799722a22e53d5d427a48caaaa21645692d15212e5d5592024a4cb09896b54c2b53717e2ac6a8cb17253c2e46d192202a28baa0a0da49c2e5754f427adb8f515a0ac208cb17e27c648a1a9e949ce0cf192a79af15655c324e71224dcaa92d0e64044b85f89e957236a79e618653825cbf0fe27a758cf2e24c42ee5fa021372365f99227a6aad62d646c5acf31564dc4b8e71ac1924b8c126e46ccb0cf2fc658c313e2d4c6afa5c45955929a5d4a88911824f42d4608f34dc3ccd50a9514325692aabc88d8c34141014a49520a69a9213d1ce2fca925a5ac5c8d526e30c39d6f13e262798a70e71595944c4d50cf554a69450b5ab29e89e99217e6184dd3d2aa4b54949c5acb294d1723d46493d2a650c4788b0bc916679872de53c538c352c14a5a4cf46c1820e45cae22b42c43584b2261ea5f94527630ca485f88b276498a13cc53854992404970a5a6e25c52d8f2ae5145bd2d3266982a4bf41499)
(k 9 31 0x8a814c5b9864cc16e6989c99619cc48a919e1cd13069a266aa763244e48f13920a5c889b322669b9431590e7414b587f2f232c64aa62962d6998cf1922a53d0f539ca98c92865bc6a9371568a8ad0a94f4ab8670fe23c5f8a719641499a4629e39d4d05f8b1172304538e719a4152305b8e713a4dd5915a5445aad62a6998d708d2a64cc829a65a4ad9310c953cf709913916a534f727629c988cb1ae2629993740435c15a98a768d82b2829271ee2e4c489d90530c6253d39c66845a9e0a69882a57b5e4b48ad9a632c8091b51417e4f4e72f22d49c94b23630d490b8ade23ca78c3172354ac98718251465a5a2027582d4eb0da39ca78c34a4578a988d932183172a9a9e0995f45f87f30c3dcc9098899454a78a89eebc89dad229e59c59cc34a40af4a466a9e56c8a8bf13e544b88991bc13e988fa0949621fc4a5451ae6949da3660c9e8e2ad25c47b9755945cc2c48b0fe514b88c32faa68b69290992526cc938f713e5953d1524ecb50d724e1d4b393b19aa4853c5896e27a3345884997e3689ead212e2745c9712ce5786696a0a919218657a521fc5c9692e2a6858a765d428a1d4278911aa594499624c81fd295248a8f76445f453cf713a29e9e96532249ce70992763255513b1960b6bc81b53b22ca787b9561329e8a98fa15e5f8a78de2762ac9e8bf2d4625912d6ac81fd292e25a4aa88b1ce27cba8af132544ac82f6beab25bc5654519a3245a94d2d252494a76c38618c91ea5cc1e4d519a9c93714f08b5ac3f8ab0993dc39cb517e9192d08b0b62ac648a908a986254548acaaa4c8aa9754f49b84ca4661ca784b98716a9d8c38f71ea2fca787f4e44ecbaa9a8983dccd1232fcba8ba8fa1b4a485a8bf2b42fcd70ee4c4a285a9320cd5d45f96e292a6854c99252648cb404f3))
(br 84
(br 153
(k 6 22 0x39c4dc54d4529ea98d521eaa94d3cc4097315a59439ce915335ca48658be9e63545c9652d633d3b2361962e4b59371565cc5f90f1532f28d8b597940467a621771aa799313dc352aca0e4f439d05082a62898eb)
(br 167
(k 8 29 0x252514648eb2625248784a50b24c325071a72865ac668a10be1dc9387f1d664c6a91b21e41c6322a4b49c93b1e60eb46c8395e04a51b2625a45688f1dc8b24e2e4ad8479922fcb7079a768988794b27633c204a505b886b2849a0e276aa852a625d4252534b89752aab18949e6858949aa216378a720e948eb16e64cba8e914d404bb9652aa5c4938cf5148d8ba845a0ea988090f2ca554baa860bf3cca5a5a21e404799552ea5c52309f286554ac8b7296236498eb2a648d3d1392ea25c9da2615e25ca29532368a99608b2a6799ee21e274a58d510f2544c94516a4f45c91b1d22fc7b9ae0cf2862fc9191342d05)
(k 9 35 0x3ad470738a397e5dcb18e713e49d491325c45254d5e4a98b91ae5642096a554a282c51b4c43697525a2b22fc5a8b91aa46c9886d1ae4e449a2a7985a915182324aa94b27a4e4839ee08b5645888da8e578a399e2624e45aa2628e53854c988b928e46cbe85707341c7594d09164cc59135e42fc488bc8911125f43b8a533c649562b24a425ccf12243d43029ccd1aa3244c95339c4892616a5d4aa94d28e3250112714e9682fcab3cd0b058ca4a52859652aa354a697527a51c2184b9264049c98711649c1fd0716e35c5249890127a49d4b1073ac8a8af32c2b24e4a722a2dc7b8f327a2ac8986d05f9ee534588c127a0461f9471022b45794521e182498eb16a3346a8e719e4b4990cb28a1b52908b1d62ac4a4bf04132c36a169189893925233c8988d9ae9d849a0a0a724c9c865a623cc8085f96a07f3ccab1ae1392924ec6ba027b84e4f31968a89d90b29a75832d0b29235c75a7a10b29d070bf1ae1a52ca3550b29635ca72e654c918f70561967586595e3d4368ab4a44c5050b522a4c48788a9293cc8290b46c19e858f312a3acbe8ab2622e68d93b06bb0a20e759592964b454c839ee0d746d6519e15932c5b8b12e646c6b90717e52c7ba1e2463ccb514317e85a5216e4a4f50f34543dd0506b95e17e2b43b9d61564c8cf1ce5253922d6b)))
(br 133
(k 9 30 0x14b4f415933ca496a29cab22641c498f312d32c5bc51400e3f8b92d66fc67a5a1d49d88b21eac9071d25f4a894b30c525010a718654c5f96f41428a4b9792d25645593725a5bc4b4b513734e51cbe90552c809a6145276ac94b0a2a5a50d492a25f4b79013ac2fc658d624cc586f27651c6587910a14c7990f1421dc5f93d30c458b914751432c9720a3d41cca2953196738a50358932d6758bf14e5a8938cb15322c4b99e08f0ad2ac528b5214399372de1864b95329e12e798a3a7614e659a69886155933213d2ae5d5592ca186a89315144094f2765ac3cc5f8cb54c54454d9919641cc2afa2d6d68a79455bc5654d159262192bc8cb13d3a4349560b28099a0973266186196709bb0a5fcabab2a48c989761c2247d14522c5647515159429ca48619d6648539ea0cf5f49b92d2d46658f151294254564c31e65244b98f06f2fc5c8524c3304a78799d614e648ae0ad32cc19532861bcb49371262e4589872de52c5f88b1823cc759275ac1249e8439023162fc2ac5a8bf564a78931922b869b1e294b599a11634c2046686f2862fc4285c8bf0ae758cf07f1dc4b84b9a624c6498617e7a8e71b42d2318be864a4e22c5698614c32ce70c3202a19531261cec989741d29)
(k 9 29 0x54c52c98a26524c38a716a41c9996b08b16e11ac9953304949452ee2c4b38b7057a0eb496f11554cb192732c5c8619ae21e9989c89c9a68983b96f2fe25ca9894a9e2666ba6211335c9893317252494847a1e5a82b2619bb16a3a4b39872e6215071314556b0e69d88997e0d314e4ccb5a7650c828c913b35ccf0659131024043b86f2744c9772a6514998cf1334c45387f11208941c53a2a4b49e8bf01864cab21bc448b11722fd131928295613b4cc5c86b1ae324a194b2d627655ca190727a4543596b2d4f705fa520a1ad6564a49452ac4e449c4e9451aa5d4b898739e24c4894e6cca198f30ca5a0e34c33449a7a44caa89da624b4999d60c3126758d321e0a8ad6839152aa2e49886199e44c22632c57b466b883a8a1d6c38d34ec1d661b2a414a9a8e2523ac609070de4549d98709d19a2fc3796f26eb58524cb4cc5c8759562645a849ae61cc41c608f712e24d4320a7386681a9962529d830d694e44cc8d16a1623dc8b0af17e5c86988b1964e57b145276a9893830c30ccb5647b8cd0d643c5a88b189142408a8ad6a98618cb23c5f89d9aa2b24989d8c32e422c9d8c35142e5390935cd150ba8c35f42fce71965589489485bace13c358934ecb78b926e35473830ab4a5224c359752664c49c88f1425bc6a93732c968879ee2fc558de0b64cc4cd31272528a98cd16a4e42dcbd8a54a4968699620ee35caf15939c4a4568949166586593b5149b87b9aa2fc334658bf112264ab0a9a5a455334042e53d05b09d4ec6b8cb17e2c44486f14a24cbd8a8a9e0cb30d2d13b404454570cb262bc94d14f2f630c3686f126294b2a7a0d74ec65a72898524bf1561dcba94d15e4cc568c11724f44c8c33acf3))))
(br 89
(br 164
(br 133
(br 105
(k 6 19 0x13153cbda9e294a5882902534af95306f2fc758829aa9e8829795f44f55915955c2d43b9454dcaa9010bf1ae52c5c8810ee1ae359372029492d)
(k 9 34 0x569d62849389496a0d64e8931225f4989a70949d6b78479161d63b8a59ae17e8d88d99616a6784a559236174c09672ee56c4a97b29a55ca9846c52d514a44e8d529a55cac98317254d7d15732c52d712ea1ae9d83b9922367584e8a586b8e7196604539572b260d7d4a52712929654c35cb2a3639c759272eaa2857da72362e4949272ce1cedd88d9d632cbb94d2b254caba7a12952d2f13d2b235c5a8910c9304739753cc4ec9895724e5bca984eafa5956953c53c54861a368286957d29a0ba84ca362e8910ee5eca89ae324a997f1969e850a364a46959f2ca5ec4e86b0ee2fca89753066b99919617ebeada2da978be94b5bc4f5591293ac25cf32ee29618135c5d435d1b2d41ac9d17532c6788d87f3acaca7a17eb79774dca18a884eaea988a89a52b2294c99992ca534a196f13a5d4be9ce29e664a996f2aeb48a8aaa1752d260c4f9771ce29ca69372aa988948499aea5a020eb294608c28538f325c35c7f2de2e4b505faeacf95915b5dc4f46b9aa1d6aa86a9752025bcaa8eb55c46c9d12f1ae24c678e72b213e5f85aa622b4bb0cf08b2ec508cb1861aa46c949822ea5a83baaa08a294ad0b8b2617e1dc739165bcaa8a129ac290e96853856867a3655497845aa6a59372de50c658c34156b06ba361ae2d61aea29672fe2952913d60454d6d1ab49ca18b2ab2326978758a54c43049352c2fcf3196060a52ab86ba965dc4f5271226043054d11b5955f18528a4c4a68a5aa65acd396f39c594594498bb1651d4648b9304a69851654a4be8a14dc14f514499811865bcab8b52fe6343a8a2992285296641ae609310a70ea5d97d1426a88d85a8a92fc4c94514e2d69b8914042deb58a2aca54cc697f0a94044054d13d49c4dd595d42e25b53d2eaa8846ca79772be534b5a7a544c690111b28abead255432c29cbb41579))
(k 9 30 0xb5a5e54ca595125a5a93929a1f46b8c928a2dc6a94f3046493d25e252c38b299a0bf4f43e987294ba8799ae4046a8b28a52ce55c53d2716e57cc0afa25e1f493a961674a47ba8a2d69b817e17697a9e2dc3e8f73ccd09710f757c2ec7b8294499e65fad696835d4f0938f706f17e5d87d19a55d4f3cd311290b50de2e4319451e6978379aa2b4eb46c28a969312f22a64b4ad9390f75ac35d4f29620264a5e3544989d2b2534990f32523541dc798c91aa54c9939c3cd4316b32c2dcd319e2022d49c93d1d649ca585a93e39c5accb1a633c6b9454ec2b625a8d93b0e715e94894ad650ca589791b25a16a9485fa9a1aceb4044983f8ca1e69e8758c953c3cccb097a366b8164f33044e49d19e6189793b29c0eb1ae544669a930e1d4d6ada5d43ad711aa9791b1393dca797d1014c4679652b24dd331451454f45acf719a4dc5792f28614e6986f04ec4ba8a2aca895a2444a8f71512943a89d1723540cf2a41bc9d156b594f2762dc5c96f1aa5146bda709f4bcc98914f42fccd12f34c34d7f0bf324578554e729c2fd1b4cc28429cbb15e324a191b35c39c5f8fa13330e22cb594f2367b84091b35c5f8a915e24caa8d52764c84b93d30d05))
(br 123
(k 8 24 0xa8a7a52c9385449894b1ea4dd150af0c946c548e729657d3d29a0b88a95645c96b26e2bd1526291825e79873286bc8914049917d2b244c9e9451265346744a9432e239c6b916a7828a5b57314557ca18c6a624f51b1564dca894b2ae60d290a78529e6204498b70f32fc48a365c4989550529522ec97a02564738549291762e5234b456448c5594b1ce25c98891544aa8cd2e25a45d8918bf22d050559235e45c9710ea554489431021f48091525227c5d92d34cd31e657c4a8a917e35cc895b2fa554a590108a9a62bc6b94b1e69b85f891a025545c9154c448d4d24e202968979955a43cd4f13119a454798bca7a8d85f93d28621c9694b13e4dcaf8419760ae499590bf48c2acd34a450ca79ce5a825c418e713e5f9931593243092729a20aa28b519a5fcab8d325e52c5b8d725a17e53466a022e533)
(br 121
(k 8 24 0x4b4b50b9aa24b9bf4f44a9990bf604226aca6e27abc89ea9a2a430d4516b5c4beaae2864dc5c97928ab4896a021765143c89931e5f4529634c49d8b18b553c35c8097b27658c528b728a53d290609622524c55927628a8a88f0d75d4b38cd07f0a293b45498ab25e45d8a51ea53c4052d27c6148093b1564dc9692929a5ba4e07f116454af98230c6bc5449885892e6083f9ae2fcb70bf6844557d16b2e42550112229435cc912f14f2d62fd31276354a90bf17d4c42dd7327a6682e825d3d25e49cbe9ae404b51752ed1b06595724e1869d95b13d46c548479513251514a4b45c92915f2ecaf)
(k 9 37 0x15125a2749b92909f1572b29e85c4c28ad1426b8ab8b9a5ab8867d714c54b09732439d7719a2ae3b91613a2ec738a919a308b393129a3e83d8fe5bc35c2e49919a3251b073a629382452755425c9f1312fc0370fe459a732e5e54b2366ccb382645c91633cb790e5dc6687713ebf937286b5856448ad62746693712e50d010c12b249c91a8a145145554b293d19a4594d3025d4b78c924650c3ea9e1760831824586d09e116db9832de2acaf9ae2364793708b25c7397f13e948b898d3263345d91b2fe554a5969262184a68a52fa1329190125a4a4d319913d1a65bc5f9270fe50d592025a4a68d99271a6948b58caa6e98826e5d99ebb8970b59165349b95113120452ca51594f41995ad3127a4a4afb26252508acafa6b85456f18312240454a9624e9494339c23614a4c5b72ca1d4295512ea5a4cc9ae2b42b4e715927ab885293d5fc34d2317f2625dd3714b059544c29752ca55d010c1a6293843926252a19555e43069893d2aaa796a858b5a5e1ae9d88285aa766182a49e8974c43a9513264045a89d35e1e45c9451224b42dd231921763247a8bf29e2e4aca5e9982962b424c830ea27c4f4bb414d783caa248c489ce18439c7d1055a46492d2024a43f9571a646ccb05d99e13203f0f62b2abad65fc6594309e92ebc81ecb91fd0b16b1f48092f13146c164bb0a8a9646c979866b92316e4eca7a2613b2d62d6bc8a28274c30e20b720cc112633c64aaa27d590c34142a4cb26e0753329992f2029889d859d335645656b08b4045a9762664c52739c5c8a59572865ad690e72763243f8b92ae5ad512368a8af))))
(br 153
(k 9 33 0xb19160c66bcbb31e25ce72fe3244887f14e27cac98d61ca98af16e4dd3d2aa694c39c326e52ce488393d29e2254512e1ce4f9ab14554c41c9b8b71aa2255503e9ce559961dc5c86a4bb15a10caa94f16e6785bafe072488679652a61dca7a1e2ee28a4f90f0ae3549b8b90cb2ac97965132578a99451066485699a0bb39c9d89f15698a0a0b293d14e1cc4494f39c6956b0cf54c668c91792a62e507276828739a12769882ec53ccf1128298d2ea594668912aa3254d1322d4578c124c2e219622c5295318433c0bb235a916e4bc459450bb2ac4c89f14e738914f439d551922f298833d4543ca78af414c697e14b32d3913914e1268d9d60cd19246c75a7680898839c6497515a9e92f2fe5f48790146cf713d09e89530652ca7a7641c3f8a713e24ca99ce404988f726e6b846cbb4b42544c42ed371312ac2a652a360c2468b92fcb388d880aea6688da765142fcb38b94e4324a2a5e28aac8ad1aa594f3)
(br 167
(k 8 31 0x8720c75a7a39ca299913d34e5ad5f16352c32d7d3661694c4236a2afaa990f42c7b9931630bf43c32c738d752cc998713a2dc5794705fa1657c3da3621c2167397628a46d53107236678ab94b5f460cf74a4978988b49063ad3b0739069c852d0b1d20a142d3d1ee2d442c65a76264ac8cd13b3ac4ed8316951c4ec57a72498878d528e39d2d0469923dd1b31a4047597e0a4568c10bf254658cd10f2a6b287b90251cc1894ab22368586b97259c21e59cbb97b2b654c96a5229c35d0b306404148992e257d450852362945c90b12a514afa4e2364052f1672f69d9690a55d42fa2fa8da8a6b45f57510b534ac9570bf43c968d2b1a3dd3104b5531ae94893276204694b92d44b4be9aa28a9c9e621622ca397d1aa41c8d99317233424d3b2a62bc46cbf25e3dd05)
(br 181
(k 9 28 0x4a4be9693024dc6792d26225e738af12f2ed1b0eb1764988d86b92910a254809311aa33caa92d58c4e8c918225cc189342c42d430b719e4043ac738cf20e24cb52869d8558af1762e46a9432761d69485b86a96726e4ecb546cb28893cc0d72ed0b08da523dcb2893192304739432aa1dc4496715e4ec989e68782d54729a4ed390d54146582520e65d97e2bc9d8c93cc408d719e25a52cab8e72ea554cb13a6a42b2252a59692aec29a52ea5549795a17632d3910b2e416a5fa6230a6a8c9a7a2ae4049c9d61061d69cace1d68385da0a53820c73ac62452d35c4a96554c4f55914e66454c58cd74a412d43d535dc2a68794b0e629c418c612a304932fa2c6c1a162ac2fc39c294b3a5a2bc4290146c6692951c58d3b042a5a7b8a59960cb4a49d8e72fa7588d85aa5a7983cd2d50c3cc3b9794c454c9689d96aaa85593b1969c820ce72962c6838a73162e465983126324bb8af1ee5549d8cd3325f4a190f4148b)
(k 9 28 0x79a1e09ca76658c58af2865ec739010c94ec4a8d719651cba9e6354a713b52c39c3ccbf19a33c8093146c46c4a8cd2b252c6582fca72363346b8cb43c8311b60c14e3a50f2364984588f14252cab96717e2953d0f71ce5590709496a35439d0714523649863286758558c11d64c8a188d9e697867a0a14713d0f65d85d926274449ce1162a6679591754c4be9010afab259cbea524dc3249342c54d2f129176879550978932ac5f8c93dc2c65a8cd26249c4b88915a304578b197d0834a49b9550e65f8c93267586ba7a1cc4996f2ee56cab9012aa4dc97a1625e2f8af19a3ac8797d16e5654512f4e40fea38b52522026151b08d96aa989492616a858405315142365f8c918235c3b9312023e82b51b2ec2d48b112798cb08307398f2ea3ac988d552c498cb16757caa97d26e858b710b2ea798b1a8e2aea6858c56cf326ea298d2025b4a69712be51c5a8b199317659caf8cd5944e95520e878418f34e417685a5e53842c529810ba51c6a97b4a4c696d20219ea295329a2644a4f325e554baa860af32c2ace741579)))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x880140014000000000000000000000000000, 0x50550b1028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x800040014000000000000000000000000000, 0x50950b1028000000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, true), (128, true), (138, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, true), (139, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1.result
