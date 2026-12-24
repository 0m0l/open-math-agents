import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 3, false)
on 4 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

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
    ClosedState 0 238 (0x802200c000000000000000000000000000, 0x40d50b0000000000000000000000000000) ∧
    ClosedState 0 238 (0x202000c000400000000000000000000000, 0x4d20b0490000000000000000000000000) ∧
    ClosedState 0 238 (0x202000c000000000000000000000000000, 0x4d20b0490410000000000000000000000) ∧
    ClosedState 0 238 (0x2000c000000000000000000000000000, 0x24d20b0490000000000000000000000000) :=
  ⟨(br 136
(br 102
(k 8 21 0x5ba362949d8632fa55c3d967122284398970678d32045c84da369094f137274478968408b9484a3099936a984098223e16e989251574f44c48e828a3619c9b1474b45253711d1821223046ca3e4949685b93a2e4c512514947c28d3759ccb84f45288f524988a113a2e4ae8d922a14296ada27a4ec989ad19e454276a385a84eaca9b88d88e47c204cf36446c9b942122be84947723423d1d13925c51d5316e0d25ca6a27a1fc468bba3e16ec38429824548ea425986989d2be14616a2363a84e9466988f13d2ccb12da05b94a3fa6a304214b90a996e1625c85b9368582949d0ca23c5c88108647c38897364d1)
(br 142
(k 8 23 0x1a22f4bb1a65445294b34e4e45aaa6112264a708155c6785898a1de5b8234bd3044c49c8ef23e598538810ce24c518cf166b381e469aa6174528d12721ac5b92d1469a82c4aba761643489d9a22dc608bb2b24e49a9552ce4b467a4216e3bc1ccd11532ec195330d123c2b89e8b12f433c9991216a628a993914e2cc34d2126648854ca48688fa5a93b47c344c10d123e40a6e1622ea4e4d11a62a69086991e52c2951f19e438538971363045d94b14a18a599752d233c272604c52ea9b858a5a1224dc5e85899e9093105a9320fea8a6a14f2beb79a20792f459cd14cd1b13b26a2ccac9312e22ec9293718a52c34d390b32b2224cf11f0b533cd10bd214564778bd12e29853cbd0a633c59935244344c11151a6115524ac96733c60937484b9)
(br 92
(k 9 29 0x29e1394c4d12a220426cd916a2624f829c6296227c469663041624c54f454b69710949474c4858892c22dcaf88d16a314b795129aa58588d125227d490b354c10e9486759c5245a8d92a2614b39531534a5370ae8a729a584d299522a19c628b52de614a89de182a49832a613eb3ac61494c4b7867306194b99852da54c449672f453c689154cc146252a5a9e12959c98b1254c28ca59315d43599b4d4908988d10890ef2922d48a8890d2304298fa23e2889b0bd5c453c51ade1b2b0aea21651d4b0b754c9b8a3a6661435e58444a9694935151224ba96b1426449c9a9166c39770a62b62dc56c87534195790655b429abb92e1152c45dc53ab6ae8679a20d357460b4e1023bc2d444ae657468a3e16e34444aae26c5b433d75584345351854dd21045a422ccb087b1a63144853534626ca788714f3bc674ec574a4a4a1752c62648a97329e6644495712211551cb88972ae52c60af66144c54d129574ef0b11121745295729a53ca5a92544344b50ada8eb386882c4d122a53d391668f8948bda7255ca896d2e2664a59492fa5d4aeaa61de28e8f97a079262aa8a31a2664a888faea525370bd292928aa869a6e23e5b90b2be55ca8825a761a2ce8b32e6276a696114952c5255d15349454c9492526d2105e9621e4225154cd59)
(k 9 27 0x1292a24b46084490a5d442c9f12627413a6095d04e9829694e2429a8b309309f29cd909d10a5d4cf1211a21a2a992a25223ca693513a64854d2d314252689390f224c538a307526e5e8b307914e6c8ae99e2169a83da9607742c5b8a71de254b11290d14e46c89a99e8f89b92927233d4904094e1a233cd31362346c86c9de4d42096d16d2cc47c54d0b2f42145b5293424b45e96e9089a8ef19e6481753d2de1a64793557c5d49698a5284b9771364a46894736e1a25885e947564a5a6636e5dcb78b32b251cab862a7a26a4e95545416a14e47cd319e9095113d30459939090a3e53ca394b4d46289d08f454275332442441dd7705297633c9f0e615ca38c92169a9b2126b489714609d2ec1d8812c43384aab2192428364b12b22b2529a21a24dc4dcc94e44cc9c93734c2ba26cb12ae204b889126a254be91b14e4381de9e8a32962646989f2746896e04a976274599a228c3448731229c588d34b44a45987793a8a851d151a2a48689150ba93a46c9494b3bcc10c117126a9b97a98967))))
(br 138
(br 108
(k 8 24 0x999470ae22c9c95312e29c4393519e9484d860ab255cb595f21650c9a91312a54c33cb52e24089498a24220494992149242948c912a2eea996313247833c732f4604b097131647c929331824885c494a4249c4c87d16a252598c511e2f455d134ec50c8990b25a47c99949132314b088f29e2f4a38ef5bc1762c4ad93b1169492d2c6264678c12ea2449093d12a2f443a621665d4871e4998671d4a489114e25c584908438a629c3142a8d24ccd99022524d89a84d90e1c8348de2249f13b0f42051328e29214e272349de30e908a3b3a2b41c97d2c414c8d0a793e16253ab60e22429a97d16244cbd0ad304b92e233cb792d1122844ba8e19c2b8772ee42c418990ac90249867aa624eb286792a21c9087311a324cd)
(br 144
(k 8 25 0x9d84d4899275849d858a3a4089293d2f4a493654c899672b25c4b69a92c22b4aa8cd2b6164bc93d2624e54534254c4398f1625acae95924e2ecb3a9265c284ad2c22769c93503b98269cbc9592d2499552b69485e8b147c49c254276a99025889397a4d45092217a25c538d324e47824c2522b2a493d2dc678458e64d95b11328c47a7630255cbb23e05da26a98e524423cbd056494936a493527a19ca197d0f623458a4e05ba9244caf9a31264598f2f62f48f88f2ceb787299a2169899216e5ac9a8ad2da55c3a85694e334679132ce584aa92511d26a187514b7a7627c2b49a97a2b25095309b0b134c4fae60cd28498ac2a184284fa766082dd3b0cd42c6488d272ad85691313b30456c712d64e45093532e554b09674a42f6a48c92ea2b24ecbea8644c9296113b286508aca622269aa4e0ad4ec339972ae654b59311824e43293547cb9)
(k 9 31 0x790c50a498a938a12ca4eca99832b24949889d99e9487312e2d449c5997656c315130491de9c87293a2445a4be99a2c2478bd0ae97a224399133545642b4bd0d63344388d2ee1365896b2660a7962ac89d3941465e8589ca4ccc29672c249ca2a3a17a428988a71462dcad89ca3e47423a348a12622354910a2ec5e9de176ae8ac94942c53c2269a96626c574ad15d394c296f28a2253b08b0d528459d4954c4ec508b399e2dc588a30a72f44e8e527c34c314a116a274469350a32645d8ac99e18a4f8aca7660c315131122b45246990a04ca76699ca14609f6054f0da214328ad1126aa525c85ea7a2543bc2054926658c6054711a9483bd2759caf90b2fa55ca196f27254c498a4a762764e936058a924d97315a6248f957474475450ef3541aa779221de1d43bd132e42dc5999a02043c8a4a62584569471262155926c899830ae948910aca525c9ca1aa9e8950d52f4c104ec5b93612926c09ead94629cb913a4f4be9ca0a73949488f28aa9849856ab25e83c8bd33c274bb093a8a4a5130a14e4c9)))
(br 108
(k 0 0 0x0)
(br 142
(br 104
(br 143
(k 8 24 0x2dc9b8a928cb92b24d46a8bd05b9125a82d4a31fc3a8c10b52b4234548b12ec4a8458bd1121ec6995316a2b44a8c10ea1fc9103baa22c44a9371324785b8b51623044897b2a61d44f48b25c3541f4b12cc4b42443d8b327a172398b516ea899e0950b128c5a9aa23c468b913225c608b313734c5b8b38ef5142a4cf0599aa2e57b16b524544478d54d5390b929234c478d51ca4f44890b2ea2b45e8cf1492d43a94a2c64b4a98549de524bd84cb223944dc28ce559c42c2c4b360c1aacc913272a885ba7a1392242dc972d42e4d307d305290b8aae58c6093d11e5f4b29332aa53ca89351ca4a4a4a621662dc1665ba6e30a25a395491a663c4e53528c524588d654c15a518e642ccd)
(k 9 30 0xa28cf0a78529361f4b12b294894a1609b394c114515c4d4529aa1ca398cd0b70e51aa28c9a9451524a48daa2254678aba5e1aa938b095342c49cb30b730466834c870a88a4a4214d0b25a4e4b2869a52254a296e10e4485250b49c2dd3d0b71526786a8e52442c4cd05713e608679669d85b8258b71022aecb9622542dc7f0b92cc3693d19a2446092e19e3381762252d19e49ca494b4a44b4938e52923044a8cd2dca29893024d4a189daae3bc9ea6e2d9671612be63cac96505a89905d3949085d9825854912f44c296359454ed292ea276c0997087242515832e60a4a9659c388c11a65c44095915a33cb6a522545d92d2c23546697542c42c26e57d214ed430a49751494b4cf55c9a8859214c4162614a195912a244909ca19e46d4515a15a609751aa4c42dd5719a9e8d216f2ee53c4a55330a5b854d594dc29e6152d1a49a9272725ecb3a6619e14a5988b0aa1ac6510e42ca90ae10e518810ea0fe7285993e19e4a93d26634c4786793614a568970e627632e9992f12a5ecaf94b29e2669c96727a12d42d491491e4b98a4aca13d1ccb2aae1d4408d50d527654ca48d32ca152328755445841fc85a924ec4a92f2ea55c5251b394b10cf10e08da5a2e8692ca254b39372425141f494a7212433d890e255ca9102242568750a9aa24f4949aa2525143988127a4851309f139524254b108f2a43a9365d8ac93513d19ea88e50962044c8a52664ec9109eab24c49999a1364a44f8ad1663943a93b0f63544689930477179262514589351025c4968992ca4cc4c55912f27a53caa913236124a29310b212c4c8b71021aa5182d47d2c44d45b88942c244858a32e55105a8911248595906a6744a8b125aa485c90b29228c9994a15927c4b899304bd))
(br 144
(k 9 26 0x1122ec3b88722626c988932c225e50d2d12f4ec51415750d3b09b9161ec9a97a2cc5653115519cb08d32e4c082953b2c4514930ee2a28d85d8b70922f45a8871372c52d33c0ba588438aa8852e4254b113b5349c8b6a6e236c493133c2a45e8eea4817d452d2564428e52621e49d8b50a4a5e8d8b930454c1829d85a56d54c9ca6e59c0aa9b89f2149b08911b26cb70e621c3286253b296a285c94a1125a8bb8b51ca294b11de2aa5649b94d34c33c5a87297259c394c158429629cc127693a922b25ac54d3b1494bcbc8979535b43056716749c5acd3060a921265a88313b2a43e8b95849cb1e1612721f44288f2a4728b316ac085aca994b4dc5c95a15554c5453b28a59c58a2625ecba5217a17a9892d2a626c9d8115451625ec9d8b5172608a193b24c4b51b0a94d42c4875cc1821722a2a284098226d3b0e65542f48f17633cb5a924d4c3997127276ab89394959c968678c3972524db89304fa76608bb32e59c47a8624e4ecb089d99e2923b89b12759ccb8ad4a433ca18972f6564b594b12a5545d87725a24c478a597a3053142c24e4ec98a16244398a326e2cc4b51b11e34ccd0498b89623bd370cf14aa986f09b8ca21cb98bd2dc34d29129236a286691e4d53d)
(k 9 37 0xab94947c4d92d0ee2544f8932ca294514cf27a0cd2c42764b4b12966644ba662f4c3860a6e55c3bd1f17633c46d490b942c6aa620c52a42f4e51822d45696111e2ee8d9b31aa515510c11de2e4a484daa25bc6a9455640b0ae29d9722968d84c4b923e42c9e9615243bc3bcb75bc3bc730729725e8a89aac78305496142e4a893354c4b452c26d7d0935dc9b9a129e29424c972d6a498333e644292548b55642cc3c96e0074c126ca7ab26993d16f44c398a590e0992a2a4972182102a4a3e12634ca30c50a918a604988b72d649cb19371634b4a783ea9625cc893d524398b927c26c408b495925a67c498810a752c9798244c25a4090e16e2b88f14925e52c5248719426c7311360c4b49d92f2961bc4988d11644c7b0b725c5c49e94928c26cb31af1023043d8a726260cb913d29a524608b726225c2dcb947c528c288da924ec1952f3062929e91f34ce5054858d3d26cda91b2625ec8f89254c4689333e60c2b835a964bcc10be1cc092629a625c53c9e97126226c4b90e44c5288f39446c609662b5650979370b752c968b532228c9ea9247c398ad17225a528699625d88d9513541aa9b94f2662b2a493b25a18a8985896e1ca9e85c90a7786dd510a895252d490e2514b493d12d4e49899e9481ca16a4098219e31414638e8d8b131a5844b8b8b024dd491ca4cc9b2a4898584a78e50ca25d4921c528498e62a25c9692729489c9de03054526cb08a52daa48cf1de5a42e5391a46a8778729492a2126a2893a7225c354bb4a44dca494515a4f4c115333c9989547c2e48f8771aab98608ef55c2e4cd17ab385d8cd2c233c9890b1ca9a8a886991b152778ad2724dca28b519a17a998b33061aa2f42987728a2b49ba3e61429d3506f0cd4d4c509c9726787797930a5844d98312a27c5287712633c9993559c1528fade18223ca4a7a54c91)))
(k 8 29 0x24ccd28a1c4428a1302544698751022f44b8ad16a2cc4f8568534d326e5b44695926a14e2dcc90c95153b16614e23c519592365e83e8c942cac9291de284a710e1c429cd31452ee25cb707113b34c9496227629c9b1662164f8d111f2b2aa85ad0b1353244795526e56468ada5c827d0b14e2c45096d09b5345e89323e554c113723e23e2dc34ca52e42c4d1053a9247d290bd21427c5e84796248844853a524d84f8fe09b2c4b315913b4a4c10b71724bc9488511e244609929384ed1f24a23ca49372862769e85ba8a49c6089d9490fe34c9b1712cccd4841668f89f11b24c94899152344484c90b15644853525e5951302d485ae22dd212da1a14a5592865345448310b2a250c9e995344a29651294d444cbd29251c9989915249d2d29e1a658499858a8e3446085c99224aa49352ae1728f8649215145293b08f4f4534908b746c4dca391b4b43252929e595310899922c46993a11f4a4c5))))),
(br 132
(br 92
(br 105
(k 9 25 0x2f8f704e1848786290e0be3a8a488f1ee5294705d28e2a4e5013a8e23c70c3f242154408308be14498a9e2b451c0632245d0e69789292910a7b88d30a0ba408a2ad60be2a42587e1025ad1313129a2049296b48410a4ca222d2528209212221cc5088b22a474294791220c62261d932214222319210ae1f88d314584a491324254c7b05d2564944183f23a29e2986baa622c870a50a5314479460f7102958b5ac2174494890d71243dd1d153444568628ad1ae9087b95b2952d12b0d60ae4391110259c184651162423941b94a0ca3d8629460f74ac489123e92e12e0f67292b1ac3e85315a094a785111a204bd825c6b2a43c9061522784494b22c4bc2d9324541e4a5035952394a588511614c870508f2474a89410d64843688d2de1f4968851d435c35a261162a4428590970ec2f86b05321c2796705b54c3a9ee0a7a5612b14c2687b03e15c8b1d4a494508e1ac279465b85b9151153dc3a87311a244d1)
(br 81
(br 104
(k 6 21 0x106a389f0c61ecc38ab3642b8811e21b47b88a8f222a56850cf728e5943e8b725a428438c214a9782dcab30e9588a92225ab890f12b25249d1d)
(br 149
(k 9 30 0xa086c8f115a26452a8a23ab2830aa24443090648cc793b16e51c0f8309562b46394921e28a2c8a112223a788baa8228a728a49654bc1567285a27c4a57f50c2c23088114328a57d292fa244a383714a484889274941d4494a28418be0dcb712228a4f83da2205f51d1d09f116264c704f9569382049910622c9394e288106a79630ea22cc592710e5b8b28751291847b88524a07cc586b14c6c85b94e1cc1229294524e1e42a88727c0d42444fb0e1d43092718c888488a713e2ae1cc2f94724e1784b88753c5c4751ec29c4b80590e3269d827d6553c4ec73165276d18b2a8697821cf70612ea22c398911d49381c92e1ee3189d8aa1251d4432ac27c6296505914a31c6121e2ea3a85f097364314e51450f721ca71947d06ca86144594a74c427eb084fd6551447cba9b21b2a48204908ca285571a3246a3855a220c2788106a2aca4c89d8918b7184b1843882144a38a11713c4889273152d01a997252514989561565b96b15a264292ba9064fc59494a862c28892d14e16eb3a2a0d617caf93f2ae51c1acf736e2ca1ec9705362c60c8709f49c48c2e92f2caa79310c512720c62cf715a3082dc5d21e51c8e8f710248c568830650dcdb92729ca9)
(k 9 23 0x3151112d24a20c7523a24e918919ca14a3083bc751ca4081f49f1e23bcf72c6a29150c64fd4148c8791129a49c778a6965302514b88a14a41d272aa222a9883c545194314778c225250c7797b0fa23c938612228e8f705127e4ec56d271454bc479315240f62448e92911620d45061594508f71022dc9395126223ca953c18a394972221d44093129a90827d4531a0740797f0ea0caa18a29222c6208a792714427d1519b0faa392525a6c84ec4ece520488894a3a53890851d234fc1396927649c948909132ae5248a8a939420d2525a0e633a489690ea3063c8991068e85b9691232448889927c5143a82718a51c8e850947394484729561ca4782f88f3dc244ef53c5245586b0a215c3d9210a512551c8893e13e8e8a38ea11127cc712d3bc4848e929394650a095b2ae5b4e52fa5d4cd93128e2caa69492262e2919272221ca51c90a4a0ca96a5e1472c64c4c7a7e5f43654d2764a451d252223bc4547509f4b40ea494638ef58c4954729451c9d92518e4a43aa3a18e5b85c49f17124488a4208153cbe8972da56c9f92f040a52b287d152144a49450d60ea89840a2a494a39ca29ac21de123194b58d90ea10252890b0629a31d7522a3bc8e8779e29695112227e9888aa9e11d2044590f2ce2444a45d26264491891ae24949d89f1250b6a8a3296121e13e8e941484246358d914e3bc3113f13e22a6c90f27659c8e8610c6a7a862ce27e9692724653c98a8e1232d651d43394214728812a4ad)))
(br 85
(k 9 23 0xac95b061451ca0f82e8870f627c371a21cc1acb714a12242a460c62b8b48b71064b47508729c1cc4f06324649cb28a528e6c8398a750c10221d732a22dca39a330627c9f92e2221549693124610e2b4a50872229285ba8a2ae6c89f08739411e104630c21b2c08b70e54a4d707d49c10e365532fa60c4782e8fa2dc5289288950c97246208610aa17c468b707e1ec478459060ec50c4f14318c4b4970851741062e8fa538428a524a5484882a4871ca29c9391d25a9185ba8613c48c409731cc5cc971a235a4258c4ac88875123504b6892aa20eaa68e508b47436445aca12e1cc6b0750753646108b2dc0ea5688f90a204988370a21f49294e12e549d20d954c11c428811cc2e8a991e27c11ea984094722a27c3588511a319290872944853f25e4b8a292b22a0c69292224a54ca90752dc2dc529252921645083b05e08722ca713e14e318d71520a74ac3a8d90c62844f8d615118c9114923d230ba94d14aa9840a2a3025b88a9453025349392f14ac18a953cf7)
(br 61
(k 8 22 0x6292125e4b46c8a908e314833260f2c193b06b09a4b89111609121c3c8a9a423a41ac9718c242628870871d4c98e609c3143a84391218a548d129418c41a4e4bc244b78a90a93a445a464f9730529110971f454a42614358be91128e54c87ac61ae1cc4190e0e625a5286325252c2889f28e2a52f12b1162565486b2c6918a29d25388884f8ca5cc3a94f10a2246884491623cc7923152294938810ae89824a9596129e4184190a2944f8791453a42a42a5234bc2a5131de13c4585484e10a6b82f8550b216c268570da1ac1f47508327c508a60f21ac7484d2e64b4438285532de5dc979472e620c1b43b14c5484ac2994f58c4121e4b8299a25b82f83c87312e23c1cc1cc7929c3189112d0e64f9270c52a52111158c1cc6bb0a1acc7)
(br 69
(k 9 32 0x444468832264843dd431521ee07691873222246b88938c610e27e939130f7262d08bfa8605ea29bb0ae25c6b03f03b48c830bf91d02f07ea99252567b8d110652cb193b34e15c2390f29e2945306b06b52cad82724649ca7a8e28e20c9091335c9f044d674446b89e1522f82990212748c3a8a106615c3dca52222048f0811771ccad2762928e85b2da49c4685f07e7b8448ad18c2b4948ea14a48c1fa563948781cd4315c1044ed431ac278a095724e494c4855c93a46d097d23e544789491424ac4743f1ca43cb3931072a424090e2ce246908f209f1cd1112303192548cb695a2464799f27615a9f8a9a3e24ab381fa2243d7115351c2864099d24e2954b0238631eea184913e08ca594735c0811cccd87d15218c1f90e07eb481321e224a1ac6177246259271ae51c529062e229a3a8c52fa34272965075294889253a4a71431210a748cad1423424f84493208d18a9190e0a64ac7291d23e5142f99d11e0f221c4095a29c56c89294284359232922e644c872ce45444d752562257d13f0890f46b93113114c4fcb8a564551128e6387b82ea529252ca5a48a94512ed987d1212266289f14c5484087a1112944f91259c4c84488d0f222628a4c45328e49c3c93e2646d07528a728a7072a8a35835913246e48b192713221cc71630f728a1d2b29150760cc3c93153c6cd3b2ce49d2b0f7344a48918728c72c651c8788324aa1863a264c45154911329468b3a06398a3c81847913e2648917513e3a844ac61524382b8568c226462a261432b44c8e515220c4f94710e358a712d07529a899812522ae9294718e52472a463457108711244c28a4fa420825392b35cb7)
(k 8 28 0x3287eb093f04c8d6428a10be065252a293e06129cad22608d10213c5b9130be5486e0fa4391514a1322dcc508543c2994f1a210a18c1449f2241f4329570aa214728611025342985d22215c29ca518a4547901b8948918ca4aca708121c2994f09f24a4485098a0ca309524442e8da18a04c430ad1cc13e4482e8d60a61747d10f256888888f22145086285b2642c6358530fa4542c81746d3141ac5f12144c27c791322520dc5b2dc1744307d03b1ac6b95b27e308959020da3148f84496b1021ad2118c2dca502d93e0ca1f48a8a1356a785f23e55c3986115c0895dc1b8a9484978909ae5392e0398855449494e47825e5b94a14c2585b95a1843188f1d40f21e521296ad92311e14f1e57533a10eb883a9ae242398530fa2ea368929d2504444c52ca24aa293e3448a86110244c4688536422491))))))
(br 107
(br 99
(k 8 23 0x332ce3d84397660c21ca115212c2ec631470c62245383321e4a49898f222204c19161230e65d95614c089182264b996951c256508ad132c4a5a28e5495b3260ec2ac5089907212c6730616327d431475ad3d05d0991cc4c5230962052711112a12cc18a910e51c6b0a995f0f6959312522465d8988c64f4c197f2ee56cb3891a86ba93111661ca095725a4f4508a90c65bc40840a4a514949566cc4b457d4363c2fa40a1e12350527055d232e69593d2fe4a4bb90f2ce2043194d4452109718a15c458991022a459c4593e50c778bb2225bd13)
(br 148
(k 8 27 0x22a296b28f727aa1913167664594205434ac5b8af96729644cc494d154b89231311523426093d2e2ae8329320e61b55305b32c34c778b74b5450449022a4a09ca1311821ca4ad9d08957ca78f7246a297f2c21e4370c11d4264c500f69594b116ce8e52fa1cc8995d2c6256918cb27a0a13dd53514490b0887454629412a24c49e9272965c43155d2ca18ac483698218aa994d04f9823283c82498a4c840889395690e509248ca68a69024b4c48ad06859d50c97a8a1562b4a90a594d674be93d2564bcc14844bd110b094225ea28979234ac9e88d15a2a52514b2421ca4953d2222ca9892d098ad6484a592b09e20c2dc5393d60d2f43c13e264930ad234559210fa314d9)
(br 85
(k 9 25 0x1310734aca697b2d2474a28a2a4649c5b957015cbb122398b72469584f14e56cdb8b719cd185b46327c4b4971230c64449314f32e4185bc63326a1a5e0832ec49418d235ecb189760c256a3844a222dc8b063176548318ba9570e625c2dc932a21deaf9494bc418afb060c6b18d60d91930752f21c25a5152b05f48caf849a3a1a45b95754c48c8f3020abaa649c5d0bb50c478a9a8e30218c7314324c5845049510e8e84a88728260c979251422ecad88f29e19c4189328e88a7a2e621c9682b30613c508a90be19c6854314f08954c475430ad364358c625e41812a29e5db42a198b2f64995b2ae22250c6c94d0d22844092560422410c979764acb708116e18d271751065f4a78e52225148f0a2a562eaa98a995d70cad83a92f5ec54d9317b534c38ba94f49c54c4f95b2562145086b394968a9aae23a4b46c8a160523484095a8e318bb14e21c47aa62fa9382052b2a64747325a4bc24423d5110219c30844976594368a925a122928c18ea10e6ca4623a494919261222caa2815a4a484ab98107322c368a9284f7)
(br 162
(k 9 21 0x57c98891aae3bca78bea1e51c44ca1a2a24667525029a86a48be849a7a504a196b2e22645353152c2ec24c23c910f620c9502a5242868a89529c0ee4293222a508a89522464ac8e94b2267285092115a1048ea4a14e2ec2e89504d28429d151ee2a90224655c458ef28e968a59432e25aca092d2264bc9092b2462ecd912b0af95225653a5e25e4c8ad8da2568a84b8a74c450c8f23a246ba88993e3dca58a3a7a1de2852d1b2b2851c6587d27c919ee23c458832622344390a13e224d31230be21c9892a19c2644b48925c484c514714720c9194e12e2ca4f92614e3046106085724a504988ad12a214a72ec5e41b4891ca154429132a214e3082eaca4942090210a484408908d632ca18a59062625ad1305d28e978969132d64744c92525e51c9312117632c2ed132562424fa46548458909266c8ca25e096be9650979264b4ce95a4ac458498812924ac4a86b092314970988ba24c9f16b0a4ad624aa99261ee4b88318a13c2e83225a50c0d8830d64544b56b2564bc2791218224c390bb11a244a791512a5ac409252566c8508258d927c3188f21e22c54c9894924c99065c9311e20cb1b425cc9794e0ee0c12849310e1ec4289f13212f24cd904f9422b4910ad4ac5d54f48c73)
(k 9 30 0x968ad11263cb58a1a6229aa3896a3a39424d2129e14e1de53af6498870f64ac4583049334c11eb29761524b89e93e2ca474570ad152c684291d0ea454b71570811b4a113d12b55c9192f2ba448b2a9a264224bd89211e1029292223ab48a689393e6c85c52329a1253952f48453c20491aae142b48aeace1d43293125e594204969de4ac4c8959ca102488569b23154158429e4f84091325e6cc9e96b31a182918bb17b27c14240ad21024752109324427cd90e52656114f1747301d4812845391518a5d49689527a27a4f92144414e24a978e52ba644495672825d44f92158422a48ca8ac248477a262ae9e92d0ba2558b0a494752ca7852ca7a622ea938c1a5e24ac296d2ca4ac49495947112728c5091a828a844c4b4f427a608e514b484655857d049513176244a08f7284329691325246c91d12d29c29c63c4baae9589e8489269884752b5bc5044453d59c5349584fa7a7785752b53c53429c8903194e27c2e982142488a89b25bc4ca8604c9674ad112e2474a6890a86878ab94f1260ba4449f2264c491ad62260ca90853ca097691849a1e2427284f9234ac2157d04692692889a62568928888a90a94946c89744cd989e827c9344cad860a622457d1255243e8abb0a2264c4ef1572969683689128254498a8e04b4f51d0a0a96126909ee0ba878a3a9e2421cc5d8d90bb43c48a860da43c305132624456b1130cfa86908499ee55c418cb29e9191e2dc4ac39567149484898a0a9a2429884aa8e262a58d920553)))))
(br 57
(br 136
(br 83
(k 8 20 0x4ec43d871262a69da1e61da709eb0eb399712b71c2c2b9a5e6ac418a9a7e48c2a2879492826ac91a3a2d25d88f8a9865b0e9d85da7e56cd3895ace4bc61c9fa462be27c7791f2ce43c9790623a49b1612112a448e924a9d89d982a991f2b671c1352f11d24c4ad7127e20c91aae1e225ead95f2ce2eca309789927e2ac9589f246428bb2422845844988f23a5188921c2a69089f94624cab8c3a762aeb992f10659cadaee09513d15d59c7b11d32c278509460be5d8ad896c786b08b12d28c5d90e2ae56c47d675dc4a496a7e12a5589d93f3a44ac4fdb133a5a4a095124a5349889e9294eccd87d2e2af8988792d25d4748ef27c4acae93f48d63)
(k 9 32 0x658ce27c28428d2d08f24c6c8910d654c4486712a22c44cd312d18a2542845312219c4793e1422544488311e1d86c847106104468d112223c4f97608111e51aae43812a4988b10e0dc28491125364908670922144791513e5d85d99610a4c88795b0c9976bb89f2564744b56318959c144810f11ac4b4d911e2ce4b4ad87d12d5dc8e87893e0a6c988f584a309318aab8b389f34c7715712227c4489e97624a55ca31d22a62f9569792127a3a43c8870c659c3d88b1323c45081f4ab1d43b85192a34c6280bc629e252848b3223c19d291630ec4fc8e92625634ca497727e59cb896318a26447ade12223ab39962ae23e4bcd320c4745592d0cb92a294438574acb893f54c32c5289f946898c989d9e28781d461d3b53c898284831e29f8530831ac4acd914f4bc59c97a1e2ac9f25c2545093d0d60bc4899b07b11e14c9e8c11160f628c19899254b783f0a21ac32ca10a318c4f44b58c30a9d91d1754ac2998709562c9f851182a984493d2de5d82996325643c9f12d0a994a0fc4589707a1b48912223462d6f1e21449f8c1102284ab12d33a5fc609972c24c4b89291761314ed635dc54430aba9292621535d59304e8f93f6cc12d54caf8874ac54d4129a65c9e99b07619c9fa421de57c30a9e8ab15d28459d2522a5252b2e22ea276908bb0a6264254508bb4f4b8a1e13d19d310ab14427a87a5a12b294b7aaeb98ab8c59214ac9fa4609f4fcb889293d2ec7795744cc7))
(br 145
(br 167
(k 8 24 0x438baa624fca085f0bb1dc65c2ecba943142c385f11630ebb843a7e13e4fc8e8c164444a8a4a455c8f08524c22c408d114219c4487d0be4fcab12b27e27c3705d95761ca993f08e2ac8e8a20d91462248712617c478a688323a3b8c093e2eca0a420a355d630772ac5189307623c7890e544978a10a227ca49313420458ee30450a8a27d7d28208521c4c8a11ca23c4faca0ee242176a2b0e5048e8c505c5dcab93f1ca138ab86e14321c473a41452ec775bc44c9092f1214a48e99b13f3c527)
(k 9 29 0x12715d17715ab88c39b33166dca8a560c61e24386736e20c21c5cd771dc5ac5f32e08729d2b1565d844a4e2b6142264b894d524a09ca9789391e4a4524a198e54c12a9395b256b1897ade32658c97997146146728d125629a5155b0955bc4bd8727e8f85c54525a50c58d1d15a4bc9f895b8e49d5709617d514514a499d36a56cd29435dc628a1aea6cc9689fac2055abe4395353414ebe94d2ea2ac6289162c56d4117f2c29385153f29a49d291272ee7296f0c517712a3149fabe262a69b30ad49c57d7531c50cb7a3a2ea23aa292f2825343054919571c95aae908a08963444484f8d62ed3f161514ba9312e6494b5896ab610ea1843abe18e27cae95128a58c3f08b18c49c4713f18e49c258510d65dd870874bc3d8930be24225a6c8910a21f45089f13218c65c6b11224c5c4ba8a51ca495771dc08ecbade18731cb798f1264bcb88c6aee5049fa3e2c61265696513212d5744c27e3b9571574ac1263b9ca5fc1dc5f09323c1164388e10e8e83389593f2824bd452a68f83b93e2861492c6a28894fc55d1d06b49498858d1d132c78a4a5e27ca71575bc2b6b095112a31472a4e748a996b2da544b192925e5049f8750ab07b146ab9210ab4b421db311619c6c8518791b2304b89614bcc596f4ac8984b48b146ad88e92612b32e558772a62649114128a4a49787522656c9f8990ce2844f1571464fc4895317c28c8f12127e4ac948ab24a524a985fc6b57428c8f050aba1e4a70c51ec44c9292623a4b4750514175bc9792516f0bc9394912b5fcd927c056b664f94522c27c753365acc395f2e655c9784fb8e16433843a5612c498c12ee13e48a862a614e252a1aee0f2c688f0ee49cb188d25624c5d4af8f12948983f13e284584748a128c3a4788ba98247427d4915428ca49a227e154ad15f2de9285089295a2ac912ecf7))
(br 82
(br 190
(k 8 21 0x9097632c9e8d312e2445d09e86544c3e8899b23a889a5e0a11744bcd924c17c4187d2ac284174bb3c40d22e98a13d174d1020db111e1d4cd9226143e92b25218468946092154a701dc5728c81112142141244590c211c418a70ee126328958c71de29c5591228a1125094f2622141c86391310624c479220895146109358419cab2520ce68b360ad0a6488551ca54c3b85691229a6c88f9a248494b620920841d8879a23658508f14278897833a4244c8121c1a62ac2a8471962b8a310a0aeba85d4488574ac890a2a564a4ae97724a174438a358c2445688957c4ac9298a2524bca09e21422448112b34454c909b228249c789295fcf70408ae1131a49388136425c8f16529c4985d4d91d4484e50751de5082044d14e04a508933c4394b08a126228c49a7a3142ec458c5224e9)
(br 142
(k 8 21 0x488d295a5957910a1a43aaea11e188a0902002244408489de2ce63885224244791413946a40d2ba929312504a695a9083524092510a1e44c90ea482ac250559764a8811bb31c484331ca214a489f04c2b43b88311e49429c9925c1962ac5386513e7b88f1322887b88715625d81025132438b498e6947b89f2444292912710eb08e530218e3c8a18690f22552103a92a4b830b0a9e853c779612562b493922518551211435044856f29229c5ad572ee12122c55ca70815a4519452de27d3b08126427a958f213d29ca296f43c2051f24a069205273a451450ca2aae53ca696921e2768f896a4e1d26a4b38995040f2bca52788558d309524cd1)
(br 148
(k 8 22 0x5d94249c2856916c4284c8920dc6381851336421c2b9130262144c8830873bc8930202b0c2a28a29de2d2ae8b08990c42a94d10a0dc6c9ee25e8786c86128c2b461c1e4c716b256a28a1ad25093114612f4c492a1e2153d09f27a43c898cb0f70c25189334428a508958d25fc1d48727a28c32895913264b196510a28a44a8213f5844fd4d12e2242ed7936a31a9e83095a27a87a422c224a2feae85d1e44c941146364c5079112728a2809489b3a0fa1a44cb221e46390f284428a3012aba31c309695e424cd11131a2989e20b221c8992d06a14c3e8c29252b4428990f62ac24ab49ee2426c856a8a18e4483c94634481)
(br 178
(k 8 22 0xa28c71eeb194f1632c293878a3e13e3386cace4bc0bc3b8988f23641e46ca5a18450850a4e2869289f92514c9e87494110244976124779421843a8c70a228c428989b22c2448989d228a1343a8c72be6047b87920457c748852622246caba14254cb08891b29285753124a4f44c4e914e2243909f34414e2be639324941c8511d2628b593d1d2a480a20ea8a34c55881146614a195d25a18e4f4615052b1450492843c9410f131c2845b0f128c505812c228a8984385d49c3c439053a8a5343a91f204e5034ca1264184691ca214574988f20e459c510935d431c3308722431cd90c0aa640850a5e1494bc50d3124e788d114526223c688c728d0f)
(k 9 31 0x524ad9532fe55cb79631672be5bd2b27e28c55d431274c43a4b394f2ae524bfa3e2ce5bc4394f0ae63c778bb2fe57cab95b2864fc909ee28a66cbf93f242898b0895a8a978c487507ba5647c9394908b4c42484ab0a484289b228424c24a7a30ac789e9273942ec7889e9212263488512628c4a99d0ca2a8b08e93142047b8c52424bc5d56b0d93a4c78852255d0a3061364338751765249e88306c98e9885d8a215a4089f1450c728a959132fe484b189eb2a204a110a102124428ad224524f14b448575145365312823dc5752f2d24b45093f2ce102c292733a25e9283a4ad1424bc54c3e9b223c2b49f0eec58650810ae43c8911f2427282baf205668864d2729e4944fd7f58447d630b1a3e4fcb789093e23e8784891e10e558b0a4e418518879126d46c932127634f11211a228a184910753a44956312543c1a57512607224e5d8c736424e286908d31e25d878a1e978bc89d9b24bc8798d30a4f8309ca0bb12a31c8f9132046889130209421ce90f26e48911f1b24cb8a10f11e44c5848788f2d2a18b0b32112c59c7026b665d5b12be3452124e0f72ac6730a31c54d3124a4bd3d09695318e988c696149ca488994f1a2c28a191224ed2893b6a5e458d3d12739450c9ea7e13218ea498b142144b78272c6344518830a99962ba3eb58748890ab4ec18d8905124c224f71a20c6345212921262ac5d925112778638a30ac43c5094e3122766255334c48496887b0a1d28f95f6944ec909ca1a24f8a08094e91ca34463a42284b196126249c92a7a1ca59c9e97f5e4344909272c624e87931364102448c68a29123a4bb13214f2ecb99b25e414cbfac22629e89e97558c2429e9ca25a788518d3344396854d)))))
(br 64
(br 199
(k 8 23 0x518f64acb197329c558890d6254b78658ae95f2ca524b194e788d30a754c1044f1631a63c47709714e4bd5715308e93f2ce53a562844fcbb2b653c2992f1a22b428c29cbb1dc4744f3dc254b092914206d29cf705128c6988b49c25c4988d0b63645d89912234c4b15b0ad2865844b94f4bc3e98b2fa1ecb785187724c8a85f0a75cc284d32a622c57125142252728ad28634c3d88b44c1467290f23a2644487b15a29c5587512a6385c4958351ca54497a4a9089593115623a729210ab494e9)
(k 9 29 0x65a9e09128c1e97328253ca98a11dc0e4891ee14e8e83b97623429c449561566885395a21e0d61dcad34c0ad24c4881d32658cbb1120acb28510722341787d0d626410a44c770ea2b44a843a8a50c21e3b9423c4286569692c23643e8992566388d28c1265d8ce0ae16550ca320c31c4c9430fa19c4488311c15c5f0f607729e15ca32a65cc8a872a5631c6c88925c2b454c772561ca4b9a6b5859d251ee13b4ac948bb15658515106156a090f16124a72849cbb4c425692a92165574585250ba978b98aea569096d04fc55a421644888b2e67293b1ee504a49311611129284952129c68a9a2a2959632b622c358932e26349d9732ae524b28608c2364268591744c5150854941562e9222248789282d0aa1743e9caa282842348924a9084d0ea6b41d55d30a568929452ca49c789310da5244955d14d28ac68a28ab2b46085390a364e95f434c4a96117649c5052b14612a4ed490aea2a594bb96f50c0a14ac5d92a584929295142a69d92711a34c3d92b1762a20e44695f276a29ca14f4549285d9422642ec3588913222c8309294222a519ca0ee2f8b18bb49c4b45092e1ca69a261132545194924e4ac8e92924a3c8ab12b276256a085bc35494939613a424c568e90b62444687497616729ca31563646990a10a3c4a2855982344c6951132156488928612b4244d9142099514891271b2495290f10bb1a6508bca3a2446889d9452b5150a106a06a5689544cf70890a731c468bb089254394971a612a5184ec8912a604ab1821766c86c8e50d451529485a1))
(br 73
(br 190
(k 7 18 0x5d80d4a68ee488cb085344494234912b428c658d30c24386291524aab8514911ca544e522a1142a84d1e21d4a32521949709f1961f423d133041de5185f11e8784f91f0fa314e90bb1a6448728c10972a6144278bb244688871ee5582150f12e3047793113e154788c5146184a714128a30456875342226b293118a4541cacda4a0b22b4628a0922c482c93e0ea748928894a4a1)
(br 208
(k 8 20 0x141115121514ae93d4a4a48a1a622de9689112149444d5b14f24a87898aca2de43c53c87ace5ecc58d31ee8e8a192d2c262c789671454a468896a925cc69ae21614f463d2d24a62c69aae2ee2b443c9f1b321cc5892a26122628629422640bc5395607718ccb1a6a985951339429d213944a95a3bc1e52507924a8a8c0a5a0766caa610e898439a21123445691e2a69886595f3c44b499125284514b38c99e25182b4ef122394339560615148e8f726223a928e521e94a761a22b68997b15b6cc18ccb0c994e43d5332e28aa78c3ae60908eea99132ec2b4488572b65cc898995bc21cab1452421e24a9a607234c518991214b45087795343cb78ab55d1f)
(k 9 25 0x2b42ec8a9310724a83b8979ee4f8c50a321c1643c88925c488a89ca26415423c3b9461982b4cb47c2ec5f11312e47c1a8870a0b1a8a8e51222547b8c528427cd323a16d514a198743c16748461c59ca715a788993dd2950cad9311674948e9a717712559d0f0ef0e54a4b28bb2823dc43c774bc4bd7b0a7a8a8f82652f276c58658b38eeb78a1865a525bc4a4bb0ef4744587724a2869d8a2af6b08778a72ac584b79871b21e4328d127c2b44ca8a9f8f11ee4942a29483054547cad88f8bb3c492a5e13d5149112f28a8789eac214d47c7bae247423a3583b0ad1ca3c4a7116a185a4775bc2b6a296b1214fc6893e32c50c9f91e4ec5bcab64c3dc27c9715a13e778891224945092904b54328a4a56743c8f88eaee11f1dc8797621c214990a72ac47c5699613e21e5098a2423a429c8727e43c29c3739412a3b91aa98878f113d0e521e17567037254ad11f47447c3f10f13c5dcbb0f127c05c5717523c59cf710f21cd36cc64c568a12de54c4bcd355c2ac2864fd772760be7798b29e5bc8f95318729e1e23593e224394ab10f5cc31a5691d0ca17c3c89f34c971a22ec27aee44c259252de524af93b1b22ee6590f13e59ca7890aa6244a08a9a3a2e2474b2ae617547cd315325eab8ee25e23aa99291935ec1b57311d1cab484a55325e55d0f129484264788632f657c9f8ad276518a995762c304ab29c1467288517113e8e8bb1824785c494a7664ca88a71132ec4a4b99412d659489a7a5242452513d4bc5c44951d2ca2ecd33dd8f)))
(k 9 24 0xd10d127c5584d12e184728c11252b43486d05712b3dc23c9718e2a2b98870ce4f42accb1a234c2ac830671a656922314534979252a2345850850fa5386c8f11825341dc958fa748b193d22a28a24a9e92928248460848a5e1d4514672620d22aa5622ac685252b282bf81a545125094ad0bca4a4f49798d5344555102b3a4a106c95a25c21c314790971a4a1087344608508560f24287d05f2442882842b90f314990959061224387215a0b65191e0d612e439a612d286518664b906358d12a61342b8911422ec3a86ccbf946594f71531ee58c2b0833c43383c48328a21432868976284338910d64388f0d90f128cc9a4e0755945d9a60d22646c98a0d66393e27e18754c6086715a50c9f24e2841dc5d8939ee63c608610ea224239a62643591f2ae16727c5693f1ee4b847c78976284af86b2ae2644b91e10e89825ca118a1f44496313243c3c891072214698bb32c484264970109422648731c4b0bb1451ee25ca18ad05f244a30ce5bc594c70a323c6085d89654c1749f2e6196698c60a358ca985511e22653c6888f05e28c9782327cb988911a34c4c8471ed6b))))))
(br 82
(br 120
(k 9 33 0x10229cae9231451e4418a113e22ca197d3224c434976214548931321262ed6914529c68a5228aa4808fa62c69491895e4aba8abe9b514e194348992d2614d69a11ca269610ae8f728e31cab9692c2264d68a72fac694304a5244a8911ca1a5410ad654262beaea05d284948510932a4ab8c712e28c438b08f21244c84c4e92041e49511e21428a22c499291dc3c94312a574a71231454a4f71a2b28958ad1425f4a393f18e1a4d896932a584688511220d2ba957185504748ea0569422ec4a9650a7264498a30bb12a48a8a1e468840a9230889a4e14e12f44c20d410fa29c4bd432ecc28575131d4309692962ae3dd5312331c1d4d11452c69f8a2ace0c244ce515b0a153c9894b13134459d631ca949470aea628785dcc5a5ea4898a760e52c643ca4b0a2925393149d4d14112f24621c4aaca0910d44a8650a7a5628ce92260910d5235745147d0ea0770fa5492b1741f4490c23124ac3a9b9342508748f20a11743ca5249cc513f05e49f8f2949613223a4488d2a925d44aaba12aa09950c2315110f71290ad5e54d3521749899118a18e22cc68a3594a4894a8212e1d4284771265fc5392720c4fc7b8b62fe29c4a8b39422b4a494127c59c4fcad51c5cc62a221465145157532a0e52b07793f58c548c70ae1847b8ab1265cc5e4ad1614ad570f73452d06444d4ac8789dad25942549329647c93859d612561debc94b4b420429c61504246a194114147c958a0b526447503caf22a5290933451d)
(br 99
(k 8 25 0x548a12ac4fc5b1321e415c908691424fca382f05717c4388122c478548bb8962842ac89102a98b708e45806c876ac4f57b13e10e27c5b06e62c1222a49884767c4f5771023647b08713d1493649558c1121d48b06758c60c771025d8a61322ca438a18b7102265631522ec5386628621c62cb193b2922653f32c0c22848759c9383a8912221124392708958c328224872642b4310a228a40856829a7a1f44f89714e484790776742646918c524b094d36662c5253f262262938c682ed7326265d7515a4ac8e888b0a262bc898aca2849512922250451c47d412ca55cc192a4fd9114327e31a460569b22248b0bb15a65821c89394c58439632dc55c8f13e3bc9f8729320912ba4947512e2423c93b28a2643e98a8983d8910f222c3183e90e122254438ee23e24421c7d30a2f93d03e9760bc5589f2a42a44a9961b244c8f0534d91e4c293d28a1dcad0971b256c990992dca3)
(br 148
(k 8 26 0xc20c221c569b24f40bb3656118a34c438cb13e29c6513160453428cb18bb365110d92461843651323a514628921324782b46114ea084c8878f234c690a32ac4ac659ee065444b192328634c899450022b4a08872245e419b5e4790c43086c8d25148e8e50ad645211612424c4a90519232262ba908e524a1b23c91d5844c8929ee1b2d485499629c568290b2224a29312824084ac4ac3b9b2988890629b28886ca4211e548a09ca2e84f8419161dc3082b88798a184124d325c899231261165386989f14e095630a75fc25ccb0831165684087b92e478419561dc3e8ef2564fcb383b2864bc33897a423c96324644c2dc331ee0ee3088905312422cab16329c2249f10f24cbb2842b44988511615c3dc24ca32264f851b224bc28d3d18d17b1b2d2a5627e4f52108725e28d0f089474d1)
(br 85
(k 8 25 0x3383a91d4849515a2420ba4487b184198930ce2ae5091620c728458aa0349164a9b214f19c6ca5e2461b241a4e20415a6c840912284870a70dc3642252121410e0ba124d292a4bc498ea09523c69051cb188e4a8f60a29384189792650c49d630a160c6707520450c918ad0262ec119770d220c3d86312649d212441d415a3a88f24a214408933642452125c2244f49088511e438932a42a629c630633642a6ada461f4474813021265d8a913f29e2b49192b24a9085d9427b805f16e348ad22c41a4258c22d690b20ea1544290204790aa39b21261b22f92e1262244192308312e19c5bac62ec3708b16e1d4a10011164f44b8409b208c4189308112e0e49e8b22848706712e3dc9e95209711e3a8f70ca17c418a7126002448a1152ab9d208e0ea3187b0be08e418ad0d93dc5d8a18e927a438568c212a498b71521763e822c83344a3)
(k 9 25 0x4a8909412ba2b420c590a92423b9760c44f8908d225c184cb0612640bb184d913e9888e86943c264d3141152338a322632c32c338911dc21c490965d8549410925b848a4a10e42899131122568549a625c5085b87d14219c3b8c674965134248530ce1943e89796e18c4d0662b4248790ca5185b90a0ee20c3e95d1d416e3a9425d8ad85696e45814c8707a214488418ce344259b20912a4568d90f226461075196284975842447b074a9a5f45087524a1462dc3d89725a6852115d50428c99181474688d90b27b83448b0872421d41d4a11ca1065482f9161d2248850872443097610e258438611d21d2268f70ea3187b8d325cad81d5130630bb4848732c3d8d954c03392d22243853106594952fa5bcb08249d21066c9130773dc5497615c4587b2248103185d8720c6268650c24084093216c9e8231261024494e0c62445694f0ca1dc88881048aa6658a10a610c1d4d30912641d4d1153286484899ab2ee55c1a6a29ee29c219120ea22c508910861126992706721c49c659ee13d54c970a63457d08b3644c4899211ee5182246307505c4184307b1a64383312e0ea51848869364092458cb08b19621c8529c28c448489b21a4748a6b08698699ee1ee4f8531060cc748d95bc27c938f72a41dc44c890a33647b895132344508a724c8f)))))
(br 52
(br 145
(k 9 26 0x835f4268f70f22c6358670ea11e1e49083d90a18a3a47b8953c44852929c14e4188f1b40ea428871ca17c3387711e3445089215310a254f114e2643b88915a4ac9096e10e1ac4a88f204224c70c73642c24acf718e19c9788733650c27ca92f616c4c8ad10248818a2da2658c3694f28a20c5b92b2ee1dc24e8e95d26220c4ad2129c729470a725451c5b88712a314990a11d22a48105395217ca791518a3444491328e3944a8a108f20c4caae11e488d90cb93e29c6c98e4587885490e1ee948439131ee102748ba92a214314650539824492904914256827c872a5450951522b4910a71a22243b84395a27c4a91e09610223a2246511e53d4516e13e729274844a4d90c523a23ca49732624acba85488f57c2a51f12129ca398e5d82848708727c3952709f2642ed7f2ae24247893952242176a2a5e04b5c49099b0ad0cca714f0d68e8430575272ee8995710652453ac6102284428c124e749962f225e364950951141b22e9752c2958438a7a56428979310723a8b7afe0d14bc6b2524a94527e2dc5387d11e2a41adb51423445f57917928a4492948410e2e24aa8a5fc8105ba5e55c939474b421c65d774941f515050a4224248887152728a489158c112a29571751b24a8a961422428a448950c623caf8911022a4689274848a96524a8e828ab798f2ae4bca9a5651ca68c192b5245855b17f14e54ca388f5cc25611b6e10e568170b0a92939ee12a08518c124128892622b41c8a72a6364bb0aa5e45e4af9491b29088f514534751534942144799755c22c7895f29255c58cc106e1d490a7e10e5145b9ca7489389f08e21c248d905610c4589098e18253875194ab)
(br 91
(k 9 34 0x1d45d875514bb1e231c8792909a458470b252c1b84b25e1e42d8ad14c548a10be0751765586d24e0f43c8a115222c870bb27c2a4770c09163d812e4589f1762a45315a7b8990728ad10c7494b2ce4a49785f1ee2642589f1ac142298e91326280571caa985d18a3c44084a47888154d3b0ee4585b0bb2a45686708b12a1ec9725e12e358a6098458258d62ec3314e0d6055182454a11747488706125429c852ae1de2542555312112a9588110e12a748e50aa242508b19a203f4ac672ac156608da1450e5484ab21e16c3b84b22c0ae4ad2909658c1b86d2ae21c428f21123149904b27c4842b46b2a42043587909655c7489510e58c97021d3d3167797b29647c9798311627c93825c3758c51443a9e2c68786d043a8a4544a8ee21e6884b88793e2842986d11a2ac438771d22ea4a8ea142629e24185086d1320dc4b875035ac64f84bb362b42548124e3442052109f1ec2b43d8920814857f0ad17f27cc70d115a1d55744c1762a8490da1ec4c8358f13944388b12e4544f843835a8a1441d8a91167b84190a25268850a4a1f43c43592a13e2843c4571821f45690f2423a892885224d3)
(br 64
(k 7 22 0x15a20c5724e31c0ae5685f44c23c7710e0e4318910245152b4952ec394610cb176254890c71ac6c87b08b0833a42445309119c19c631434bcc7890a4e4540a6365533dc254c72ac12a22c439123642d88f0ee32c2684b22615c4192e1423043c4651124543c49518e214a70a28e5284488870d62244a89734c1ac3c91305b122284871960aa638359ee25c106928ad28a1746588529c3947b14926258417545184a9)
(k 9 26 0x252c28328ef0d61545086d1b21a24793e1424b8e512212e3dc729215bc194bf8d31ca89820c971225686988f13e3386588993e314f108b0cc262789521422183b89715213e4588f15a55cbb8549962987284fa26226568a931c34c20c970ee3143d8d90be0d32264b8851ac27c6995203b15c8f025c9f20d4306615a21844c2447b28a54c9593f1b243c284878a9ace4194327c198430ad34c3c5570a917c27c6706c8ca284770659064789611312c4f98eb5849cd308f0d311e2d89112a17c418488a112a5684f8a631c2183309f10645847a861e210c899520a1112be8a906623c338ad25a10ca189611e22c54829a7a5249694363c5d17d18c539760638be53d532761ac5382990e49ccd92f12e1063dc7d15a1763387b9525582b87894e59d6309215ca789107608f0dd5b2de19c9f08729e5bc958b64ec12f56c4c5c727cbb87d09f18cb78a934c2ec5f08714e34d7315b08329d430861a63c45392e2c610e698d613123e748492d21b46889115233e9e87486319c256a99ee0d950ccfa5e5589e86723a1f45496724e29c4798e0751272ec308890c66986b0d325c3e86995228a538788d35cc2b8d90a931c176318c713ea183288614e11e6995a138991530a5aa6112329061ac14c8b1321e24b845874afa1ac978239064ec9295606e27c4d14519c2a67b9520a12ac5488b12e1344c8862d620c4592529a13418a4f8ce0164c8e50d625c15cad15229e3d9a610e2a67484797617c2ec8b24e0863387b5cc514a704f59f1761ac532ce638ba2a629650c29c1ba7a06e548748da3644885f20c0ec6309e1e418cbb0633dc2184f9a60f21acc712d47))))
(br 67
(br 120
(br 104
(k 6 17 0x55c9113e8a87d12622a5592f21e34c2288e92a102b28498912849682dd151b434c6596521424c18c4295a43c4f8451062ec5596528c5c49489509f59465)
(br 86
(k 9 33 0xcb454244ab1062dc1ee48d1509112c9309315632c338771062b83b9760d419c9e8bd9262dcc892313e53c2497f08e728b889e9cad288d0bb1e40f2b89292824f45e5454b439427a48a2a10cc18bb25a54595024c913949883590a2347b9510ee4b4b8aea28a7484288d09a4c48e92d12e1e4368c713e0d47b86b2a44a43c97d3125082a41b49351445065922174369230bb5c44f87a5347b9132464ac9396d0526d4c896113e474208490da1649687ba7a1c8a2aa2284235290cb2147484b4bb1e4550931892ec3c8c72461ac4b89f11a4f4249952ea328124428e50a332c2390225c5492313e1521042486d1ac74835942c28409312a21262c88b0ca3a40893d2541165b8831961ca548490861341e89109f3dc3c8950ae31c9906d0811264288a86a2462a8a28b760c2348307918c2146505195224ce508b27c4a89929c5c40f229847454a693d2822e2368239d224c508c390a14627c658bb53c25d2f156664455310850f21b45d8b225475)
(k 9 27 0xa717615c7d28607d29cc511a25c7486718e14e4f88107298a1241394509a234408629760c6072518cb1061891e4bb0964f4a70a3444650bb0465484087923c132328bb25429cab1221a629ca10a91420ec198c70c627c8988f19622c4184594e35828c811d429c264cb1764981763c90f19463897156156218d314244ca7ae62dc29c5143e93e0da9e8332222e642913086152468418c22464984f9a60ba27c970a931c1e4cb0c524424495010d2327a959471265583c8418428a924e394a74ac9e8930be27a658b898a244a312b08312b515290ea624748e512a594a10e90271e4b70ab1830638d62595230612cc484929c5c46112d444594675112842a43147b931126534791f410ac48ca18a285695842ac2548108b2847b8418a38fa24650862a2218aa28ab12251820c972ae514bd84709e12c9d85b0f6234308c51461e44288b2dc106a2952a788215620c918919ee0ea0ea8a9490b2444245751ca514a30489563583a48f0ce1ec458790fa42828ca11226987b8a125c23c3e883142498518889961e44283e8ba3a4a098a2223dc328830d631c5193e13e28c418d31022ac478932a43523c8a92265041b91d1162043bc8312a34cb714c32c508c70b724610a20c8107d314204750a11de499460e528c6388b0b20dcbb0a12544444c8a127c48827c1767486d29d230aea465188f1a61d22ec5d07294e0b4a989317653c2e96e16e6383587d0ba214812a477)))
(br 148
(k 9 31 0x9213e4292318e2ec5588316b224b884c94d25e43cb88832dc2146d1311543a85b86d11a2ec3a9233949280dcbb0b722c6986590a1540d64288b08516c6988914b27e5045389196b514e518e548418cb25c25c549560ee29c328830851643a9464084c8729250a31ca0a45d9252f2b29152043a8891e42142642a4a32ba2ac569432da5349684c8c295a428518921ca2a9692043944b912112638bd8ea152928a691d10a154ae8371562244eda10ea49459cc754427ab2a6215d24a40a46132286b482dc4131c988a304a644204791568aac21ca214638490e522a368575f417448c534b5a8a5f48e95d25a1b425cd314e2a48916e0d42a87510a90833a4a4493131211c1a94d09234c418f70699021210da449564b88b0892ec394770f216e4c8570e522a224a70aa112328750392464281de539324843a946132658c216b2462a43688d5041c84f9121e4224b70ce89931c538909262dc3c8ba5f49298a043d2d12619ca690a4c8bb0bb4ac28d15106154264610bb1d4224810bb1025b823cd31324c42a8b718e22c408851e455a221152b43e8852ce494628ae93158c07d7f04115a2ce24c8369c58d11076176478ef11a264639530918fa1e49888315a0c614cbe8ae23c9f14513eb8898a1e18a908514b1b4e30860cbb15a559b21232d6b182da2a18ebf86395349431c750d35a42b49294615a778518698612fe1ec3a8ab3dc6386b14e0eca9851a86145264b72460f24182b8aa10254a561062b5210570f2628969451262a4928929022ba34d110c52dc24c6294f0ea2a8698928794214612b15a1f4a32b624c0e86b21e19c658d32040bb11c3090f2565944bc651a65188f12656c3590a22a5b8518831b4454ab02393e24c3287d106474b28b71563a81acad22c2dc8d04fa2a24ca109f224d1)
(br 99
(k 7 21 0x2446311a23cbb13f27c4c86b2b625c27c8b1422ac50c6146c8a954c54ccb11e2984b455aa62444c83b0ce59d110a99562ecb702e89f0534446316e32c938ab1ec25c0ce21a8622c950cb0cc1562845485098a3652128e15223c9f23e265230bb13e4445ac9512e2343087d1160ae314889420b64c89f9522dd131211830ca1b4ad8ea4f42ec7712143c8e85095a0bb1dc5595b0a6284a91ca1524f8cb0a124430a3b87d264a3)
(br 162
(k 9 27 0xba1234fc2a4bb146254429564c4458448418c21ec318770761124f87d2d628cd91ac5dae22a4ad2c249442856b726543dc3dcab5340ce2ead208f20c319132d622c4b8b893e2ec3b0bb474628418bb1460a91e91a864ac4b88b1a628c628bb0c21ec3b814c8f11225c6708f2a5a13064882a45d0be922c48c512e22cdc94217628c468850da1122ac9108f2a4174e90915acb39615041b2479470d911e9184e14e32c5d89611e28e1b4479692be9f83b0fa156778c50c634c3b84888b18a2b4a10a112c930a3176214468392d61b41ac3d8458ce2ec699221427485ecab2245713f1432445d84f8449564b4518a70f61f48f1413a4176209b21b4490ab0da08d1569189312e12c658c21462084194e0d6568ca062ad613c1d84d0c61ac29c8319654c8988f1941e8329ca36456832c85072224358d927c3386d09f22c698a91224c81ec3e89515a29c370d65b85183dc6728624c91197146b092d1511f44584192e43c1262a96e1228a83193212a4484a86b34c19c0f4610c65d86c89511216e498ee22a5085e4a881d20cb28990ba1ac4488f0fa5484895108a88306644c2198512647c339762ac9516e224968a1132134458a92b423c548ad2561f4418892e2285250e90da17c3b8ab08e32c2485910a2648788ea2a0832a4bb11e2b44a88929c2a42a48916e34c9586d0ee29c568539161261dc5094614609a548a895a1f42b88b2ec1065382697634c22c6b12f24aa5847104e50498419250fa6c8e52561b27b85d077214a315a1564a85587a0933647785b21e4acb3857196264670ad1563685592e1ac1ac8b097224698a719481)
(k 9 23 0x1631520ea494a114f23c56814d732c61b4a492b6744485486c946418afb060a71845693d2ec4f4484753442ecae85da4a0fa4289091e2aecb86ca2a2424553f1a2918204d91122343e8d11941e44542592261455cbba224847289314e1224c848952122444a117106551c91957494534c38cea3a27e50cbe941454ad9131494bc475212620ea9685b8bb1461f49693b28e22c498d949454492895a2a50c5752f24223a9688ea9a1a2b89ee0bb3944b8651a61ca8a8d92241415ec8506e2922be89a7e1ee9583ab5a5c429a42b462263582152b4bc7492148c24c24a72a5e5043953f26219c9694332c81092872946106368671761468a85189210a2d8a11152241b4751d2408d10813640bb28c811b23a4ba82509619c1e8491123286c86d27d650930892ea47921256126444b492d4fc28440b0a09328ce509325c224a916d22c23d2508f05c49453ce52ca454ba93d604152418e513ec188a9a21b21b2308891a232868892902454448670aa102728851520ea4889f2ecab5846289508f2a43c849282394224970a921462a421ca2c9310c0a42c38538419568888b0d91523083b8559525083c847ab661c508853441f43a8a90d12143c94b19616c878a61211b227c419561a25d8630ee194538ad12e224951322f60dcb198317623c548632ce25c6984924406e5593f0f2214254559761a2458cb1222645081a95207920ca70a713b2a46308514214e32c12cbb4944c85d8ca16e298429252ac2ec9524c2a4d30a490a47455089093264ad88f1761f4538a11222ac6ca2a0e94ec5589da4243c9194727e23a61d4b0a944ce520553)))))
(br 62
(br 148
(k 9 31 0x9f93b23e18c9894f1a24ac54861d4f1522042fa861dc24cbb0e523e1ac299935dc5a5630a748c4c490a4e0891ca28462a4211624927050a9e919632dc20c50c9892658c918d91e429c224a79ca2ec6892b1772ce418a90b729e4f8430a718c0be4189911218c4f8a7276c184fa4e9785092324e18c4196312160c4854332c4844849305b9215dd4324658cab12731c18a5b52124a4c46094511f2ac2dd6354c63c990b21549288b0c249c812624448787914223c2dc830a62ac3c49f0f11d43954f0b711e5d84b49931420c52c9707727cd90cb072aca1894f3221644f8f114218463d2510a1e2544b293132e53c938ba314a906109f1ac328d93443445d85f23a2c27290f24c4b4a2a4625653c644a9362444a687925a474938752c23442a4c5484a31a716751428c4c96e5845c59b12f1b41464b90616e15d870a78eebb97f0c149c2dc4f9a21423a85b0bb36449d2116131c224788be92e2ec4f9ca89850cbb1462425b85daa648c8e8c380a645a865b8430c666c6c8519435ac28d7d31e0d12053f0a2ac6918a287b12c08c6c87524a6cc2b98f4bd2b12128a8988e89f1436346c89924cf7)
(br 120
(k 8 26 0x2a212b5444c891182345751d22a2a58c2204499132fa4bca68ef2a6256c28b8a46142b68b8b22322da96927e3225844bc958bb2b622c429d22b6a689512b474134810c2a8a8a1ca93895842aa26b4a5895145684938d131e4fce29b54c428ab89692c64ec9896d1b9544d698f28e21493881524544a6aba23a3a8408c11a21543a8a11522644f9b54b405957496aea204488a1292534c693f44458c8328c538992ce625750ea6848ea56614b09831575144983449550cad8524954b44ad7d16331227c5d53b14e24cad9492864b4f70f74fc51d3113b2924c5271231424ec96a268a8b89a112e6249d8a288513b3a4c485d2da1252b074ae22c8518a244c514428930928f8bea2a2463089512b4445387925a49cc5)
(br 99
(k 8 20 0x1ed2309114c6c96b142204122c192718c8132204e9584893e1845583596e1565341388b28417c5314328a4ec6caea4c458c5c56729aa38bb2d657c8fa56174a699705f60cc28289323945093f1029194612c28c4587725a27cb089592a1469d8ae98a3940be9593b49443c8fae62928e86589f2465ac9fa8627e4ecbba9a2464ad274844ac514ba9b331e1e4204e554c17d2323a27c938c52d62dc890d90d62341388929a1d4b289514225c5d88b044a4e4f84f8ae5cc0be5d9272dd13)
(br 85
(k 9 33 0x16e2c20be9586528c458b092b12a4f94f15f2ae22ca294f60c27c0bcb722a63c4891d2ee4c45f13e57ca394614c2488b3264fcbb12723c254418ce06b4bd7312e1a22b828d452ae25c18d610d6a184b85b8d64484fc9724e51c2b8950b26ac478671160c63aa76112284a70c102fa8a344bb23a2444789724c0ba19c308832dc2eca9102284359251ca2449f88f0c627c18c4988310a0dca70a125427c8e92e25648d2709329e2dca31511122443297d24e68a4205f0952dc2452724a519512de22ca282446b2a44ac939420923a83592e122338c110229c44ac612213b584a494d0be1224a92d36a4c49f84b8a716e4ad45151495212c6a98276b28a62c61ac2316518c18d4f08f28c5fc9395313e4ac9d85d92528eb18a9a9e0912c24fd2b28a8aafa29e4989188f1232041b4511252a4204911460c6c48929268e9ee0b72a4a38671250e419cc112a2142a8478bb07228c490b2089594510974c410a92a221122542a88e9a1394810395650a21c8c49424448e8c16342a4508a2982224d08a2a4a292635810bbb1a4949d9a1484595310c4a8a25492885544154608a2a4a2554d0370be51842a223088e92506e1544b8a31d4e9)
(k 9 25 0x104c111ab28b8a421821885704224244cb587b16b27c891a11642889183926425c538bb1464982ca29cb89520725d8f7126208510bb224728288621555109336416b1eca91841dc484a90655946c8510911d45b8e48c2242608184096145084c8a1382104194a91b4494494d90da2845498d30a2648eb5a1a23046c8aa1214ec32cbda4a49c4952f1327288e93b28e4fcd29852225249894d3a418436889122394459212b62841165485d92b474e5143154e9122034508489320ca8995b58414632afa1522644bc8909a3a45d12117647489891132608608508ba8a8a89152429285185daca4a82a2309461ac2b8a71de2844c9650ca494448c153403694e4591253c6596b22634c5b829c893041c9151322543b891146b882ec488ee6ca8a072915132112a284f1a244c932dc3b8449520a163cbb0a11ca1944187522c52c3a8bb5c4484d30e556c4a8a28318c2594a89151453dc0c69085f06e5d874906254a71223655320413414c6992e28a538cb1a236429c899251426087910a1024c8910b71761742c86114216e538791b22448885f1a2518288990ee314538590824f8921260e92ec4984495b3dc244950be1a624c2f51cc287baee1126581949f16111ca32ae13e4c89703048b0da2a48a91223a7b9312b62144b8790662ec48483146254a704ec2d94e318e512255ca389522625c298d31b22ec2b8935cc24c5dcbb13e3b85395b13e28d2714f1ee22648877152276908950be32ccb9572ee25d6f048cf727c938890ea484bb9573448f)))))
(br 120
(k 8 27 0x3a818c518eaa79230f721450c6b1066757512627a62850ca312e19d830419465d8c48930920d4408951dc24ca109706b3dc1411242b9564a86398a18a498bb0511dc268a15140850e54507b12644c9398a3dc9e8352a424c4b93123a23c584b89411ee52d450f25344b0a3264674258810931ee51c918cb08512c89849946a28c729e063254bb03927a1e440b6a0c2c68992b427632c6b21e1dc50cc71560d69187914f5342ad2708324e8e89e91e52c4ec28d2f11e1d493a26042509ca24610a246b0afa0d62e8990c5444524b5ae20ea4454d06715c28a9197624e51c95a3a246474689264f89e8ad48c41a821dc268c50ae27a1c92b0ab474b584b0ab24c1ee358771260ea4a93e27a6383b9761eec48810f70f74ac4189f5c427c9eace2863c82894327648d130750934f44793f2465851109392b28e59d4928a0a2ae893a7624e9e8a7a622624988ead2344a30f709328c9911128515)
(k 9 27 0x584899271969283514220c27c7b9a64789915a25c584699ca06b204a30c22424944c91d24c1462a48f13e1245089315423ca18b08e527c3d84b12e24c57077161204bb04f49391e744c18d15841f87b1961dc2f897096284728931d40a6226b78810f225c568a32864748f33619cb39111434f432d8b1268a8a184ec9f3dcb39570a125c4184095a24c25c7b95212ec3aa613e3dcc38d31965dcb38832ae49c4589715a28c9518a1a6097174890908ba7b91d0ee29e9184f99628e20c4b0a336425c4192b0ba51c238951ee2b4458568ce23c8a8d90f630e25c418931b251c1b89909619c5708b17c810a312620ca388914211c2b976a282c64eca992b25e4a94324e5f57524a2ea50c9394628629e54a7a2de8e83586614718c5ec8319c18c262b195351c3597d24a49c518333644bc0ce4a94d2923945499716f0ce27d2f12f49d4748c0ce31911246c188892348450c9189705128c4192f05306620c888be0d60cd3f55c11c198530ea214908a90c228c50c9f2ec3441b8a30448d60cc418bb15c930831262546c95712e28c478bb1a24548116333a494a493d0c21d42b9b730625c4593b2d253c93867c8e93d58ccb88e91e25cd5847925204cd8cb12319c54c8b0ae318d885706b2a4a314f24c5d9ee558b186d28220422d11286264b39273364ac2ec952d625c2de8899615a518664a351c27e49ca384f18cb991f2562042f8a348c18ca194711a4ac5089532e2049f98324e5584f8f61dc2589086b22613e2981ad2b19644ca30632ec2248f0751471aca10630f63b855ae6362258991442ac908ce23a44c174674f40ba2046b1472245d8992a4c7)))))))))
(br 107
(br 136
(br 138
(k 8 19 0x1ccb927643c9896f16a31c9193311e30451c50a7a133246638b92c266c3e96f244266b3ad24a412a4f8989566c82e5292c24c4b78951e40866c8558aa304698988930aa34c969512aa948c092912d4c4c189312934ca891d122b4848c4f2de59c6c8f225229c614ab5240c6a48772f659c7792b0f24d4b49233164f41f43cac234da10ab2920b1a563983b25c51cd31a14cc224a714948c48c3c9de5c96229e4ac4ad1d0a495d1e48ea663044ccc716136453d2911627a6990f14f4d42ac248b91b2266948d34ed21)
(br 135
(k 8 20 0x175099254c18ef31e22c908b75bc9796717d4ac4389d94962c9e84f4b12a22845d4c126a21461ca512b0e62664acbb2d4182538ca12e4c84984ba426c86c8b113b23d2d15b11e1ccd312b2dc14e22cb782d27695890a9e2dc699332e553067187485351323065a8b1a561e54f2d264c58c5b8b92da56ca78934ec264d32621a660d2f058a56928285214f416aae95513d484b58d91de4d4a69674b41b25892d4cc4949e92d34a484c14a425a3044a95d17628429833abe9e88e93527a908b1ace2a6c193313d32cc7)
(br 144
(k 9 26 0x4b4ae83f1812ac4ecb713b5dc4ed5121a0ab4ed1d14e2ecaa834d2b16d5254d028a92494bb8e61124988314948c524a99710ca60cbbae6322cb85b824cb88b758486aee4ac664bca3a44c44d3b4cc10aca97508b364489690b95549d925292a09350a10932c42889126a5553d0932661695cc5355333230eb09495d45cd0d060a6614d5bc792a22ac338b9a1a61cd896a2de5e4b090d332524c3951306ca84cd4d3142d2a6a522522e499a6a1565ec5450d2c24a45c8a518a1b29a83bb0663cb3987116cd84cc934f454d412aa29a1448e9291333045bd4121a554d58672a266d2b1752ba2daa994d30255c8e94127a0fa5c92930e314aaa46a785b4a49513765dd732f644cad8bd8b909123a448528ca6643e85552b5245843e9b24a5531132924f4aa87364c2f29e90d332554488d92c22e58708691d4ad69028895ade5ec9e9872ee64c69aa6c18b995353469c9598333ea78b79060ce5d42ad532ae144b09810fa5545251d21a534948d9172918959612f229aa785ca3a4ec29e86aa25045d55d10d1065a8bca262a2665290d33145e4a88912ba5a4cba4a2a69ea66af85556124a0fa24cae96f25621ab0a9221a558aaa5229e545350b950449494a763042e52d1552ea2565050d18b544cc8c11514b465ca790d194555355b52f0b39774cc584b49535b463881172092225410a54a4628bb8a134caa85da4a1a6958ab12361c458b894d302434559292b6968a0849a928e83e9294d507)
(k 9 22 0x12316a2ce32c498f210c294670b5264294d31790c755d130339225a4448c21323684a85716e44c498ab2844949a9130a7a1a5aa5e1320ce16a4caa24c42a8d30f24285892e51cae89eaf241c2b8652d24c447498a4aa98b72562ea4ac44a1a162408a489531c2f2868b744c9798229e304588afb024c4b69074a44ac699720c60ce359290aa262478510fa1dc19c730f214a12a9892610d2ac94a5e13124c55a4a13124c479822a2898614a9aea44c833645a463831873364c98d3099856c6551c27d0712b4ec989b22a23649913b2242663998e4a84a9421b241d230ab8fa6048e9310d919451c224ab282604988dea4a315690890e6b393513241cb114d17359cb093b1552244350716d4cc8e9315e41121e5472824ec479511060972c4d9116214868c726648cb90b14a451c0ca4ac919b2544bc889254509611724a4ef08b1b21de528a11532dc1b90d15d16c9886d13e2d459d330b54d45352305c8d9276a98632de15c9893513e48c9998e15b59d2944c54c779571422ae2a9a90ef6544a507129304265311564ac44a7a169614449550655043b8399ab0da2d499a2664c2ad510775bc9d95d13b2aa9493d4bd2d))))
(br 114
(br 144
(k 9 29 0x24624ca0829a4086b25c3d85a95612e2e84f0c21c41b455049912488478931cc13d474932ec54c0e68e94d3125f5610e42ed232c40a7474b694d3821a4d48a12c42087d0a11c4448ad10a17448850a4631c790a691d1234a4368a12c41a9250555f42c4b6ac21f44285728a31d4913d29d1d11620c328cb0e21042a8328fa08924cbb1222d424d6f0949124f844a8a266638449292b45144495332a13c488b15f42b46914228a1a4a484087d1064f44f9a131e5a4588410971a44892d2241f47917427c3a9291020c65d84498e919821492464b4b096232c6382e9162143e84294e2925a4a111d1e42c4a192d2aa5a49796110e2665391d4a44906914d2243c94a0851942b4a12dc2e641c6391d25e585694d42942b41f92d29c3885290a1162959b2662c4204bd87311e1ac22c9aa860e64292708520c295332ac14e529a11e412e50c399562e8a183b0d620c53c589351cc50cad10e286458a12264884b418ca754c22d832263d8418a994311644c418ad142408a52be15d6f09d822d0750d3514a1121ec1ca264cc2ce2e9060a522c568961e42243ca3a4f829c3991627c4893512e13522d072ae0e455c4b0fa23c54c872fa13c9386b2264cc2e98e00ca3aa8659cbdac2014b987110e4592715a27c978331424ac6286b2665b8358569562145292d3362dc3ca461624b42785714223c4487d34cb9)
(k 8 22 0x54c1ec658a711620c4cd3d12e16c545450ae2dd1d0ba31c8a80f42a55f2dea283e8813dc3dcb90772d42e4b11331a46389994927a51465a1ea59265892d1533dc93858a6631ea187ba560e2d0863ca944c2567b8bb8a7b429992718eb08b08c79024ac439271121244f9490e4124a50a292d21c9291308b3dc388b11a65c84392725643cb70b14f41cc08f2254b5ac224812c250c225331a114c2ec410814ac54c879132864ad8f0792dc968b5a4e60a3a22652434c61c9315644c919272c4a084908d2ec608a198e1629987d0b93dd154a40714a54504092e5c91324651c9a99524e9789292214523ca1))
(br 134
(br 108
(k 8 22 0x7b8951024bc9196a16a4c48716745499820c972fa2542552348420c5712d12f1547b92124c2ec8d0f72441772a5130964ac7b87910e4c84ccb506524c958d610218c2492b12e398969311294848b08349c0f75453514b4a43dd271070e41384b55312c116958e612a9992f24225e4cc12a3a86b03a3998305a124b192548c2465354f19f4c44593528a4b4544f715151c3dd6b1214bc4885853149467d151516149327c1cc4389511e51c4b8992ae14c9994b2266384c4a892b2464f8f72260ba9086109f24427c9710a24a4097226625a9182e55129ebe98925658c4596528e246082908459154c4448baa5a6244c5490895f49512b2629a83392d4bc484a792f4a449c4857d12d51c5252f26a494204a392f2ae58433a5615323d293dcab)
(k 9 33 0x4b49283dc5845858d1774b53318a266a08b088d49c2aa968aa31a2c22a90222621cc71334c4a929a94896aea1ee8a854af655c52453d61184d592f33229cb492929e1522154112952c96883a92115550b994a448650851d44a4a098a1524cc9792967450515262131544a992d25e0d25caea0b09265f43e86930e2dc9892d2ea548be94aca8524a526225e62b1214e185710a5172654ba92d262454d09892a24acb8a4a10a2dc918108791f54d4844bc48c504bc9b9262548e28a721466d150a9654475892ee534b89494844bd6911a25e2ca8a25408f22649cc091222a5949788f1123c8449ee22a5943909231c268b291d0e64c4959691ac4cc8d12126694898a4a4f8ab96524225e958429125242a891a2a2624a84a926538484498f70d61449f0be1c42a88d0ce1cc3e8810c22ec1415e4a3b5265cc29891ee4ccb08550891f44756929c5e439262a289091d0f249ca49750fa4c43483509a1414bd651853dc1c86112f4a425a988999ee49c8387d242928a292b31249ca49312ea3dcbe8392522a95260820c4795252ca792b18e1024b84a4989025d85712b29c4c49592a0652545396e0409526249697125e5342dc954844b98f129524b597d0fa1a4249120d6a38a49074d42045a492a42514a50ea5a8cd890ade1e43e93117220c3388711624c5d85f5211212146283916a5aca39521212146296129a3043c87522a40848c9f2621846287510e22c498bb102b88b492b29e0ea1ee544188a617c9292710e22c57d2b08241c2b8512e42c88912a51cab0f729449d352442824189314e234958890021f44781ad3325a0e67b8870ba9495707712412c498f60832d4988f22ae4585a90a182638b909324499))
(br 154
(k 9 28 0xb08550b1162a790f58cc18930fa9489697231c12e58aea17231c3898728a488b08b0a5a5088384f9b220c8b0ad19c584d305ca26a88bd956589b11262d46394510228453d912924a49390f11619d3117515628ab3951255150c4a2a5a4f727a52c2ac14251491b024cc38a521d43dc538d21164a9511431f41b56907d2c48e89685b86c9562ae5385290648c2e89f162285430f606b22c538fa0a5584569332262842e9071624b83688f14a284d307d2aa55d512e42868a8ad2664f4ba95725a504aa95129631ca9945145364bb0a785c9a63dc87845aae21e638d4ae60ce2c2ba9b216e3b93d04792e83a2a2a83896a08b50c328b50ee5a49893d14252c8392729e54d890ad143102458b1176144338f7126624914845cca293d1a92b45c9313620e2aa92d1535442a6544abaea4b54130a5acb29712d20b10ee23c538ad286094dc83908f4f45ca42594628d497924ea29415842a2514a0ac2594ba94b2264f5890a8867282b088d29644cc7332524a91325349292f)
(br 142
(br 119
(k 6 22 0x20cb49251025442d97b28a5248788727a5d42661542d9a12ea499622aca90972662ac4193d16e48ca39454543995718e2545a885)
(br 144
(k 9 29 0x50c29e2992d0871b42f85b0f60cc6290f24e1ac998791065b85392e0e41d41ed7534a5142b48912e23c22cf70974cc8980847920c628712942949f0a710a1c47308b06511229c3e88f294a883912e12c9689f2261ac9998e0f725c569a61610bbac24a44794a12d084932622f2d09415549e8458545a52158d08565410a628831562243289367458545214b08a29a66acc797f2e26ccb485293d28a31c4998a1e4a0844a5a544314f7262655890a5021026514855d4124a2889065262214478a52043589d9ee14a0d82717208f24cab10f5ec24ccb04098ad38aa94557c2ec24cd31ee5d44584f63c7104793114e4089733a5d49e840872184b509714511e4993e0ca1c44087912e1a4ad0b90ca14b514a99331a62e43c93b53c028a78361a42ac4096a145204a524e19d53ca28492c24b453a52061514948ad43c0e2a793e5b95214e3dc3c89f09891e2a25394f05399611e5d8875842b44794524c23c4913e033ac254c30aa22d4a28a512717cab08711e27c2498e0a52ac2f8c714e5c853d5124e5249696e548638ab13ecca462544a445424c6291520447875176655612ea18a918951292d41f41cc710498810e229c552d227c44931292aa87510e2ec4a84c5232d5530930b52a4ab09312a5d4478b52461a84494313b3dcba8790716c41a897292d089195a1a65c9622ea2522b4a50b727c214831db654214c50ab1cc294971a1514698b112a3425a8551266254d0931492464cd61049a52b78b09891d46248529a5b41255318925224624a8a16f62452d292d42a224ca09c534a52c9694d2da15d296cc14c9496e14e1d44f9290cb454c708107324d691692a6ba8585452a4c1)
(k 8 20 0xb916a43c8a9625d4102398262998a90f72054125a29e3c90f54c2058930455c8f16e4c49289915254c52d2d18a555410c143c5294552427a998f724e43c5a54515a2945a92b15c25a43cb11945245c95612a52c9e8a91762ac528792266394f544c29550c15a48989924e2dc3dc58a66314296998a89ee49ca91673dd4b2262dca094d26653caf90724ea28b39330f75144595f4aca18588930b150c4192726644c5ba2a1ee296b58871492c4a29132e411354d6b21e4ec99883926162a1a5a25a4cc8998e26644c2c2a9a5a2b49e90f24e5249892b29529)))
(k 9 30 0xda44c34cf714e5d49184797d04ad43292c08970791b42a92d0ef12c524d316b24a878a4b522569889da264cc286c392613e4aca7a46948b8b2a1334a4184735045852925ca49750e22245688d32a684c489494e5ec2789f11e262a08559de0e491972588204a48da1543c9953125448785b092504bd9572ea51c8b0b08895f43c8a786358150caa951352949a10bb2dc5f54512948c2249496a0aa25269a8201256128491a525bc989455242dc5688f29e5bc5049f2662c4204ab0c7ac24b83932a48cb948444cbe8285212e4a3867090aa25252325a4ccba89527a5acc70b724658c418d326631c2ad2b08244c468971de4b43c96b28e6248504912114114148d4930243c1c97d08911348ca398e2de409311a4208a48fa2dc282be92b0895c41c85396e684b5947262a285e5212923c86a52116b2c633aa192516e2be49c5ba92a28908d2246a092d0d31434853b0525a948479097143484b114344c1ecef0691671f4958ef4cc4850f1231026043596b266638a1a629498217250c9896f2ce5a49589593d2761ee9184198253c98afa17248da13125aca38930952420e4408ab172a489197d1432665c96303991e608312c413e988f24883045a97b292544348ab3dc48c6d2ae51c998c726244cb497512ab28968204ab254948710ad3043c8a1ac24c4092c1847a9259c4a44b90212a5586655d4c4176ae907156be8a78ae956525751492e4b11452ae2baa08b51164ed1314724612a5598e25252455a5609522c27c892521f42825590a12e5a82e8b53040eabaa46156304c71752ec1064597225258861c93262312a095a12a24c79484d9))))))
(br 92
(br 105
(br 91
(k 8 19 0xa290d0f20f25284585125a5bcf10612244842b51345443405525c7d15a1e296a42214475490f13442664ba527b84b92139412d2b484534744082b86b2b42e8870b615a4190f05d3943a8511b41e4788529ca2348a90f1ec2785bc9492728e13c4843b1aca78a50852241ac4d11d16c3947b08b4c4879522561049384f2a643c9d8f70f644c1d54f2843dc5151d1064cc978359e21ee2d8b5915394879322521160a678ac217486841a9e0ea45430a5630a8888ea622562c83594713c55451493a560c2a784728e7b8358418ae4acd114f43ca3)
(k 9 26 0x12b3c4b28a525a2567b8912ce0c62448f16f204929310874fc11e7b8f134445423c7d48424a2151d0c43127893122a4fc908550d62f84b52b2622b45d06306310e788ad0d60ea4096706b51c92854a522c4e50870624c43a843a8e8889881f8811ca4fc870aa2621ca8ea8e0bc4896f1061ac2888f090a3a7b8ad11c17c4888311141c454e52424c41782f91159c21cd11021ac7b0ad0ad095a8a7893f05d2146b12107896226a90a3a15aa287624283858872a26c288f91d59420e8fa520aba42444a391d1e24cda73222448fa7608e8f14d4be8765d44394b27ea788e881151444395255bc23a9593527e4845292924a444a7a6217567c9da9e28ca98691915a4ad8870694b4998b5a265894502560c205211612ea6249693b24a44567095a3a838574544743c896b0a204a894b052a8a28c8519b27ea38a287a08d2b5150aaa4299825a824bc5a45ad1d1642b56f0f1524928428b5a421e45892520e28a8aa52244f70b19e215451c6524a3949488114a5484ec684e52b65248997329e14a23a548495852111a2644852510a45422a94b0a10aa389591d444152475212444a44ed1123ab78909251214747894722220c95878aca3dd2d314484b598f0914448a94f1210a623ca290251c4388a9116145491218a1220c548434890a6a4c4c29130c2259113c4928438a29ee0bc3dc5722228d1d2ca0968a8788f71461f9070a31641ac4c8a3394174438f62247d25c24244c989511223c91528a214294429021a4314164872624d48884f28c25ca785f5542224c42ba56204245271ac30a5096f25a4547311a18a4747b04b11d1ac7b91620e47816f25c8ea9e444c51165dc25c4126210e9388f20e41853cf73441749a92d24e25a90881226444750c52250d))
(br 81
(br 104
(k 8 21 0x8503d9b2264408ab20c4383e88f24248c9104190a244f12ca0f724e48c8387b2520e43e8aa11e1546b27c21cad21e26a5889f2b427c6b20e04e2b815c1520c3e93e1342b86d26a1c8990ada8e7b8428552042ce419571561ac3688544453c989070f2484b78f72460f49392227e9590f02d8aa1e4358ad0f61351e48b1322048792b0da588958d91840fa1445895614c5f4540f11ac43a5a5349488121e2c4908ca02c90e8a83d11e2644889f2ca28e7887930e5c4132358791229a84547422217c959b21643084d2520e25690f23a434a500f41e49f4546b11d19422d210b226420cf114a0ae4ac8508310c0f44d10e43cb7)
(br 131
(k 8 22 0x9f4544b43c496a6aa39871915c427d6d15225a365451491ee91888a3e17f365250a90d910a455634a40662057148429459d4f2ca204929292c64eca393f26a5680c2a7a42584a482893e17c9d86ca222a4b48f114548c53d7f28e7481ecf127606a8a8a29d24840c51115a10e1b82b90695820c8109f48c4889195a282528b19d215a1e295a6a9389691f0ba58cbe94914551ca78551022ee0c61d43e94518a22d4f10e524be92d484929ca1210c259c8113e2ac9691111e9a98f1ca4445392b0be1ec4f96225a394b287b18e17cb189f48c454929751ca52c9193567cc48a58a922248ce904094e27c9a85f1ca09874a8a25a444928450f615ca292e3144949193b026514c38972da17cb389f3dc14c1d48f0be27c4b8c5152444a494a25a514a18f751d1d)
(br 149
(br 162
(k 8 24 0x16510a2cea394923e5f49d8e923a21a9692525222c25a5393f2ca3a44f92924a365230a72049a82683912d29c3084b9b24a4b293f1945449089714e58c9d97d2924a4550570c24c4a513326a2849f8911025249197d25e484b58852ca4a4504a510eb687488b14e48c9685521e53c869312dc20c6c965262242459633068a8949411e21c45089125a484a79ca0d09e28e90d142204929411ca524594948b73a42b52110d5b48a82c9b222a4749113e7b89088b0d62946385114e43c58c1069a8a12d29688b1ec5b84ba3a4949489907b454b28b28611e2484294b73a4c5)
(br 184
(k 7 19 0x17f434a496d1d2a88c51b223a2a288949282998a7aaa43c5453b1524fc4d5290aa8d905f25c56a9e5a4408650d629c5d407a408975547b86b47454a422d22860eaa793f485311691d2435650c5162444a893513b3644ec552ca4352d0a8a3a48525)
(k 9 28 0x563c8908870b4a621587a144548a10fa24415c4391607a398968f61ee4845496e14a2dc8892e25a4c9b5204c18512c6494554b4a6229e7481854d155474b19233dc4c47b8a530a684aa89a12d131534752c6c6935125594184aa9652624fc54a52444204639630e618c7b9b22985b8871310f751c458be58caf87b0871ca878c713b59c8f84631651c9f843a9e70c8f82f12115cb3843b06306d1896b3e10eb182b92e25a8787b20c0974eda128e4b4c097d2da4fc4c9891354444b56117f4a4b287b3141e42a521141434b295727e4942423d8c5444286629061311d50f4bc9982884584e0be968a92ca1e29899316e4846289f49c1849882442f9211d24444b53108150c1ca968e24382f82f9114846c8e927e4d47886118c27c2f61c4b47b0a190e11813a4e58812d3c48712ec38f7122394c09692ca2dc74949282013aa24b4ab96361c9f85305a888a918a27e94853d87364ef05712d51cab88896e494264b09ee0ba2dc3989f49c94894a7e10224e5b9114844ec4ecf14bc1b8d645453c6c97f0f61ee779311161d41188328e47c20d2702a8e5244244752ca59c0b8370d9294548938fa58c9492304e22c5f04854f20c1f898a4e0be188e51ee22c4b96e0834b47492104a4fc948392622447287b8e51f42423a9831ca3bc8fa9e0eac289093110a0ea9696e2a4871ee4854f2be4549796f0e655c5496325a18c9f99305e2dc4b911017a622dca39431023584b49728e49ca198336412e358872ca22c5f08716e51c7bb461e2454af9270e63645288129e51c438f625d4f0aa4c4a396524a454b192727e5a43293509a12e1792d0970c41196723e29e2f85d15a30a7610e204928ef0a20be3e8750e208c3bc9f0aa10e458438f618c3591f0f749cb12ac3c42be4ed3105b9314b44b4f14744d56327e43c484e524a13b28672a520ba4eca912149c3c52f61ca494102152d0da4a5871e24cc41a22454a7)))
(br 86
(k 9 26 0x395514a4128512821843a92d494b58969de49c4893f13f28672a86a1ade7790f2664b49296b2b620c9d92728a2469fa5214553ca89414d431c5145448cbe86129e4d43a8912d63bc9fae20975145d14129e28263c53d2331aa18aaafa12920491a9a07553c918a75ac2c56d0a0a9e9a8bc853a6a9683944fa8653c26a3dce514e2b91f29621c5ad2d1b2184429235141cc2f29d88e0d69197b07527c29ca1ace53c2acba8972c44b4f703a90e38a3a08a548a2a4e908a88359ca094188490aa194c897112e1b45391d0ba184588910e40754b48f88313e8e89724e094289251b252893a8e0a0965204d085545429c242ba9412fa43c6c97130ea18652969a8251525149185d14a4b49292f4c425205350c7b82f0da1343589714e2085386b1062149488f20418a4218458843a621028791f0a510225d6f08149c1431d44ba4227ca0931072594779291622951d0b1094a38513a448c504a50a53945392712310a0ea5293b16b48493a5a2e255c528f70d62c4b3a3a2e259c4197b0e4116528e55f428a90872a825c45711f25a0ca49cc751c51c9993b12322c3c92d106395150a74c4f1)
(br 176
(br 32
(k 9 26 0x712aa25a44c48c9f3c49793b0f11634b44d51529229d1149c8996730e2ac7b94b2da594a693b2aa24e9694325e9484f8a79e2778a7856d4f4d4b39871565b4a593f2764bca6a8e22226a94ae210e27c419d222a928a793514f50c979712da0d69d82f92e29c93a4225a544a38b89d2548554d913e26474a8a2e21415bca29131ee8a8459151111e4f11114bc4453b13b49448db124e2a49111506b204308511622643c896b0e5c43881ea8a22a889350973c43c42f91506b2147509a9e2524910f1029aa25a4968d64948a9490ef4a49394518a6380f4439de25aa493529c554898a512e2e29490618a2763a89f2ea15257c6b25a1845bcf724e90a3a0a92040534547794b1565c52950cb198131e56c44d2d2ae23a9a88ea8e25a4cd3b27e1e24754128a5242944182953f14e0e48ea5255cb588ea6a544e925e18a33a2dcc09495342dc5296b4748a84191516f2868e87baaa44c53d6b08a948ca89998a9aa422661cc2895728e5048a92d494e5)
(k 9 29 0x75484729132665b9472760daa496704710c2687b0e60fa4b82709e12e9f82d9b218c1065b8c228451c2d89724e4789383f2761d47295712e284b1014481276479473dc27cef0630888ae9f82711612e7792317c3dc4b8b713e23ca902949f4b44c420c3aab678896aca2c6a28ab10a3642e29aa42222a3811d2118e444a38a91e227c11c3992314527cb28d62921ee908be4c413ea28a52269a8b10831295248893529c27ca281290e5c43c95703d2ac589de0b10c5484409652a22ac3d26a3aa3a252365250949ee55cb593f26a5149689282a9022dc514f70ea2142044eca718a16e3587a124314714842dcab29224aa080aa409564cc4c8a79430d61e962144474485353c44cd473945f45b85f0e65aca793528e504889232263bc938d9262121394889473c52f1944d41315044c488a8e64c4c5335d44d4a08b744c4fd29088a6ac1a2a5c49794b29a2e22fa1228896f13eaaa4229e7b8bdad22aa25216e88a9e594989352da5349998d11558ca3aa22de4bc90a761134444f9314b4548aa9215142aa51c88a6a5c4a59451ee4ec968199314844851309aa22484913c426a919332be5049f8f72964bc5494324253496888a76a48b893549410e2dd552c61024b9330b73dc4d5473a409f12e4d4ef116358571150ef10a788ea28a488a393544450d292960d608e6389d9ee1ee4b83f26217d210791ee2943e94b10a22c16e6f48b4844b94515227d4f14327648c3c9471856b452a921353c40d44725252c9992d0754844b86524a5884f8790da4189485ba42444c547427650cf726631c4a4c513b4b4ab92f12209a9b34fc6b25e57c4389d9ee2765b89a8b70811f54f19b1712dd6f4844ec8996326a5152512152428840a820ea21c9d92f2fa4848989098a1acd09e213513e4b96229e1c42894111d3c4ab94a0e953d4739453))
(br 72
(k 7 19 0x5917c7950c6310227c2ac7d14220c3942869189745487862a6620d470d955c1ec4f1231442c47289706655c4291e21a48425cd91020f2478ae16230850d471d423a2f8458fa23c0ea4e0f222c8711d21a54863c6314315c7892725e21cb38408820ba2f8ef147454f7)
(br 167
(k 9 34 0x7d0ea2dc5587b0a22641f4444790c526210c459e21848312923a7b8439de22220c4fc57214394b113b04a47c9792727e21491894a8658ca38610c543c50d350811f4314394b116428851cb14449888e1066c88e80fcc51320e49f21e2047926251ca29552ce1945283110a2643897b2c644c14a3a86d0aa3949093e1cc1b43c85711c1d47d0573644c53f0c204f98a60cadade43c508810f610c3092e13c830c606c8aeab94715b49c8f07b08f07b194628390e206c3187327c3a90f2c408b3948f0a23c49390d08f474b195f1b20fc4cd4712e16eb392f3dc44c3dcb70970f64f9de2663dc51c851062ac778b712e48c5f0bc31425c9f0c6061474f721e21ca908504d4e53141ee8ea8e4445887b04398a4850f0a22f88110607212eb19b2021a862f8c29065bc0b88b0e63dc2223c4831b251c278ae18c750ad9711564bc3294524225c7286d13250c8327c3149493f21a544908810e53c4a90a515b28a8a83bcf72149f87ba4213e50c5885d26a45438874932214439ca102288d909713e2948311c410394970633dc2507e4ec25d8f24255c508710e62045bc44cf722c23c8300f4fc27851c1291625cb70bd9e2364870628ef3c4949112422841786290a2040ea4590618b20ca38ef3642dc4f0e60ea4780e2558c509e1543188f0ca3a96226620c971f42628a94b2ae4bc998591ca1cc6c8458be3bc15d3f14414a7892926251c9d9212668789987292e51c318a50a21161547507d2c44783647d21c2b93e129454a28729ee252999690f71deb892f1354c42c88ab1e2a26c8aa9892d216e9491d28a868534b709e3dc438d936e1cc4ba4214d0e25b9061ca2423a90d13158d3f13543c25c4c4b70ae21c5293ea1843ce91e251c7b8d92a453)
(k 7 23 0x25221450cf12b6594515812d249c3955125e28a474a09e231c939810ae4bc5895113e394ada261e25294727e29aa48a09024ec87a5a17455c1511049189f29255c289caa2842a6651c30899899a528e8a526a23a87845a4e31c96a4a11359c92a2211151cd9))))))))
(br 85
(br 84
(k 7 16 0xc60a64485f11e4d4a387b25e25e1d27b9ca3c4988789614a4749ca4d4869312421ca328395330bc5cc590972ce4bc90a56358998a39123a4a193e1123dca39352822f27892225a0973dc43a1a21a908479d210cd90b19231ac3c58909e2045290712b51c214e526222c478439b23a483)
(br 72
(k 8 25 0x14f06349c1f850c9391d2468393124a0532768888126231a2a55c908ad0532468394311c4848e92724a7296208f14cd907b4bc0be49c471ac49c839061621ac2391125e0fcb186616f17c4842f88e0cc4186b1040be5886b1cc1741622e8d61620f60789a87e26a978854449284945d0734bc449ca16250c448852a622ab191f23a4347292528aa388a9210e650c929020d6544d925c24e50c4713c63c91814c999234848694f5f40c45124a1234851d08f11c2788e91551cf71210e53dc7888b1211ee50d5710641c105b90f70cc8f92524e4c48a888a3a1444844f1731064fca199704f55c0e48aaee3dc4451d1ac4bc929152864744595351c5708306b1cc8f8752624ec938330a64948e84085f0ea14c8b22239487)
(br 75
(k 8 18 0x6d53c1acf706121c9892f2dc63484b192514321c18ca51e251c9891126a29c1b4b10f73a51d040a421128a8d91e23985b8a386914c3981b4874d44841c8c64bc4d4e90ba0e6214a52b43dc298b111d4a492892a5e039036a76408e641cbd84285d53c0851d05329421cb74842c41f4f710e1cc54c3728e218949431625d492ac624a0b74854329e58c1baae29e0a7094a088128ea28ad11e1ec5888710a0e61b8633a4e512f2764fcb395326651c8394f1160d65684857d11a7b8b108b18c222116908da364a29121ec9f)
(k 9 29 0x6e394750533dc358710c620e1eeb7a760a64391e18421d2d28659c9787b0711cc14a968e90873dc2a88f0e920c0ca39a4214a51c919331d2a183a89e5380ece904c4bc294a79274848912310e2421ac832dc2a21b81b8ea2042c863026154106a189e4683a452a861949585305e18c4793307620c13f21c98a869083a94327e454399ca29eb782e88f28a4c43283f20e49c278b74b407123c7516e4747292d15c0ae29ea392323c1f8732560ea468653dc14c610a5224430572ca544328530c6184218871121ac7d0f10e650c51c9a93f11515a1552922231acf9252f648c4b5630919629388a9a24c46d15311d48c4490710243492a8a28a1d48506886d2c43085f1caab8a18d12222788e89489294ea293f262444e904c41897125649430962524c096926a23c5b88528a3946d5d428e5a47493f24a2149590d14a4381d48714a0bc4484f1d251410a238491d2094a71cc1d4568a510a41c6306327c21cb715713e7bace2622be8e85fc9a8a510a4a51d03a8a695850c91a3a5390e14329ce909e02092953d1d1d2112098a7a561129192d0fa2622143690e0cc1196723e29cb70438369625bc2b91f25a59c3195a0c24494514e14e98aaa24623a4c4b39732be6c41d94e41c2f13b23c18c788be2464ec3980785f20411c8708915c1d4b739420e3689fa62514b78891ca286a793e24641c928851ca0cc4484f0820f45b92b15a938a2829a5a0a69d8478c628a4f823a4e15c2783b13b24629c278a524e5b99b3dd2101554f0a61943182327e57c98857053882bb84f13e23c8385f4849394722a418750c22348689090a47c9294704a1ec22a568da15c2422994a4443488121c32838947514178a391e18c4492b1233dc0612c4870872b4b792b14a23c28a6217c484833648b))))
(br 72
(k 8 32 0x18c470ea4348889922c48c2c458d4706358c90831a0e43cb128a344208710764583e8f216c51d4314359c286a38d623868a2614b4749892b12349cc5820a26638144c74cc20e04749c6b1532c44456f10753c11524eb1962a3916174278264f83d8990cc1ac288330ba2245689909e11c730b11631ac3c92e26648c9385115244d2f0710d11623e8330f212e728a90d614727c68833226479070dc07349c152563642980f24a12cf704f91d2be47cb992713107a234811ac3d95322c2c87107212c3e9071120352b444c9f1de41c1c98b14c2789931cb59470ba4cc7b92f12e2b83c8be02686b0f213c9f1c4054a11324c4688b106b2b42f8508a61ecb58810721748888f12e43883)
(br 61
(br 99
(k 7 17 0x4b06623c23c4846329ca389996e13c4cc6b1612a44cd2b13343c41c590531120d23c83709662c9593e26422c3193124227c4b91f25659c9390e0be29c4784d1125bc3a8e50a949d230a50871d44311112b0a705d4ecd992309e1ca4b88711e9688ea6657c1d56f15f27c93a4226473)
(k 9 27 0x11c3294b28e49c2c41352b61443c312ca4348b0d63a49787788b28e438189322344ac32a66256418484632242044b48541c3a4589331f42422592d12155c3592f0f24cc2c8ef28e18c58c8348c246748a204b48432820931252444222588471065951d3069694b08e8e60bc41ac612b2c44bd456144bc2427296323a4543c8e65953b1d21068392e25621a9083ca3a22c2e8929ca20e74890a1e5481a48305e09c9893b25e1cc268788328fa144485110a54b40aa53a1e08e83823a8e0760da439153061443c9472269185146326253c399b20b124628ea994521e2392107d21c508732262991605358d6f0d61272a653cd90a6514294e52264cc1b8872242c44493220e1ac1ac7d0d25448785503e98a998990a78a60ac2390f28e154b111118c0c63293b29e43c8a90709a3722c82f1423c83183e8630d21b473364364a50c78d64192e2424941f43690f23a594e906b1c44849291204a224a510f51c20c5112112e9885383290609c8385d27614c21c6b06b0964b843a26106a790f3c41c4358831126c9524f814c8f95729e434989511114545d47286b2e6908899e24b90f0ea3441d4419450c21f44b94a035a264bc7484a43c908832de4687491314a1d23a8791064f81e41e4898a64ac1ac872820ca4285d25c388909021d41d47890f28a4bc4f85d1ca214a506628468a5a0a614a899120750f122ca39451ca1647793324e5282d92727d23093a5a12cb193b28a03c1d87d0ba21c208e90da538538a22460864d493a2654cb18545214cc0928ea5a4bc47565121184485250b251c23a35890a5698844d5121a484a79e21128784a4a73943941851d24227c8788b29e749525b845933091a0e318a90d60c629c8906610c22c7310710e1ccd122625c8f))
(br 65
(br 91
(k 9 34 0x998a70d617410a1c46b28608c3e8691ca58c4f84b14a25274878a3e51ca7853c8a88526228635a423a874a1e4584f98a28e4484486b2644cc538e91841122ee204a51ca5348784b2b6a196f2924c41191f0fa49d211d21e2628610d60ae539472c64585f06e4cc79121112174a28c514e1ac3089925a62cb19334ac0d613e749164ac8a859c9384b27ccd87d0d60ec0f92d2ee90881121234b584849886123e55c96916898d106e1742185f1b448c95a5e21c508358a599b4840ecf106b04c1ac4309496324a8e9512221943588ab0a294409311d23c48b01e54f2d62842a92f3565242d88126251c87a866148f8e91e22b83c86b2563a497ade10e0ca2a844c789164547916128a7498a22211d1e42e85f10e1ac89a423e848497a8a2428f91521e2564bc4f8a153c53cf139421c4846b25247cc787921e11d4848b2664bc44c9f0be4ac98a5a4b845835894b060bca194e4cca984b11d58c3087284121c4a49890f2424cc93a5624e2f84388614c194928852242ae74821c89475130890d6868a288553ca9)
(k 9 27 0x4498b58430a421948392b0e60732049292322a1142a86914a0cc46a8a23a5482086e49d212b4096a58610da1cc4489e264256a292313258ca392714a429110909152b417a6211d2144a455c5490f23e9084086214a264e52b488812d2141c1164a46349c929d21124ac0962b4b294b26651c98a8a4344286520e4b91117449c9692b27e51c989112e20fa39831a6650c1f92312758c548f22524843c9432220cc1f92b24660c48ca94bc16c4fc6d0f2184870438ea52c8387121e59c159250d60a53643e8e50d622292896a1e2642655106b284174a790f23a074159631e41ca43d6724a5f453d4722423a43a0e4b81b4750d64a4908570e24549989087a48d270889351d44f12f07d53c958ad0f24c453cd90c544c389230ea0569388d1cc14a939230721cc299452264bc278e52220eaa38c515453891893a4205c2b88914a13c58c7909624e878af96341c888970e512e24293a9e083a424c49592353cd912721a474689291e21e4628a503f445130a551c8b0938ad10e1c80f8e508725c6b0f218a1786292124a15a7490d256474a700f8d625d130c553c484b3a0e252484890971b2529524f85f))
(br 99
(k 8 29 0x7292727e948a59e226a20473044a96868869b228e26a39a2a1121cd1109f54c31444427c4d51d3c48695b2d25449489d9b249d4b1e4918a187919b13e57cab94e5cca495b0ca15a218ae4fc8f83985e102b7896a221f53b0730ec4783986307e2f815c7314c4fc314968f20cc838961125b8a18308e64384093516e98829d571532be28444b3e9185387110a14e3085c4410be41da111e10e1c43b0ad142b797d16e102448538890664c45092509413e628faa28398ad8fa9382b4aaa863942f83ea4e2ae8e92b21a2244ecb713b18c55d830754446b48427c4794d29658c918a5132262534a2951102264918894fc7297113f4843c49f98a06b2b51f0ad4948683c4754444b51d08e91124e58ca094a4540a54851d10e58c8688127e5442591525c368529ca264478a155c23c48cad36513)
(br 83
(k 8 23 0x21c20408240a761f44486908117c6d11e2a61280a8b606d09c4907d177152908af93f2c6a18a19ee2763dd7d09e2a64389f84a15a2d84905b23c4b07d0691e4a51534442b47497d21a4ec928329a127e5c436a86568a10874acd887d484448a2a5216156d1108893f25a0f4492ea1d2a2ac6242444368650d21ac8507291511c358330261e48789091515c8f80d5432c647c9595309a8e89584b11d2b47b8692144487d0a240850d211622563a50f0ca4453106313e478e6052a523a4294f11354847334660c1fa4e0f16344c4b3ad210ea894906d5049d97124e4454716e1772623dcd989f12d41c21c3982313e41c449931eea195b4849f8438789211771cc8fa3a4949488fa564c44848a88394123e8e88e9e24acad12110723ad992b282baa8a10e2f9470968a195726290a3a56c9f9622425047891d25a242ab93f21a51d2713127e0da9392d58d23)
(br 47
(k 0 0 0x0)
(br 79
(br 9
(k 8 22 0x4854f21ac39513265bc9f9312961112c49498326a53c1dac61bb41c3a53b33ea990f04e14711113b484788d90ca2b4468a63687d25c05d230c544c0cd8e92b43ea9e3a80daa7a424482328e5b8949072623644b84d52124a4c4bf9230c64b4529112de89947046178a787491a18c528e609718c919212523a4398d608e226234908d60d62b8a920e0d6319470732c45b90f49c1e24a4ad9272865b4a492548cb48ad93f2aa4a4a5a8a2fe8e84b1b24ec0bca528e41cf7)
(k 9 34 0x44418ce51113c43c83595212d1c4448ad1321e4168510ae1942223185113236888b562221f83186b6342652907523c41d430f42c6319b25a40c65bc6b12e41c6c88904723c7b8575142a47b9532dead86908391e0185fc2a9653dc2884f12715c689112d2364b389729e3989d96e43c48c21c1f5112423a4548511121a436aa61211d22243296924a58c8e8a91cac388f0daa189dade1ca3980a87307365c588890d24b84b91143c1ad130060c51ca44486969262544289151e213c3ea9e51c484a90d65b848d47152af89193b11511114f484728fa14553043a42a1a0e14327e51474a46494a48bfabe5b48692b15f474b48d925259457c0329651c8393b3dc531614fca294144cb69492564749381f1290e69a84f07e71c9d839ace21ca796921e50c1d2a793125a07c0184f2c643c3c96724e5b850d211e24b4b393f24643c0f92711c21cd90230e643d110a18f714c5703145353cb191111243cb38b79630d643cb725c4848f20e08748c7b927276a384e11309c1248f2c65a4a595328661c4b88721e65c2dc44873162a782308e0f72dd6712336414d0712329e41d110788d92223a8b70893942246506b2a41949914207d2dc398a111224e3dc92a460d6438919524446c9071c41505b24e0182999729e15c2388f2761e43596721e49d470ec0711123a4288da28a6c8f10921544686518a2a411c7d0111e43986918c1d80316e15c07e908ad26210e1ccd903693b4d4838690fa4b88385e1941b29a9d20ca2b862a4606d67c0aa3687d15a1949721ec78a989688728a0bd6311a1942b92321ea387496e0b74848902096e898a605348ca387915f1ccf706c90e1e41383b09e0bc15311c0f8a6090a3a43a4616c34827076588a59d213b2253f10759c7b87ba262dc878462583c4530731f41e94524e18c34811c788ea3282b5212241d22994724e5b83a91e2842241cc3b3dca5))
(k 9 38 0x1287d25a224a58ea5294512e65c1f88e87488d2522043487d4847288522aa781f0570ec4486d2ca4347529608e14c9707ea19470535210ad4a4a09451212940b8886a188e3a829ae652ca4a9e51c9690d24a12e8e83f3dc4a4262908970813dca39452969d99711a0fd7709e24214a449522fe16911c348a61180a182f484a88f153c9294128e214f72220d2208a7a960fa468299d24b8710a21d49883a8448f22147294528e3dca50a508c1f47499f0524c42a84928e43c388690a20fc3b0892a42789617f0f10fa3a87887608c1e4ad54c4288d0e21a45486d21c03aaa653d4b14c8a84f58c2422764b8f701531e424a3a2967492e15440a425043691121a1ee8aa9e12eb18691211d4a38529e22988d0461c4c50470d23944286d0761c43e8a9262198224f7264514908ab89912e584438232564a4a28a94ec8694b2623591f24e0d60870faa79292920b42286928a2a44486b1ca4c41188d484a388e9ee58c51c90a4e91811c9d9ee3c48693523a52c9099b2fe0fc2948706b58c11c2312551d671450761ac9a90d31a5540c5210a61f42643283e83dd612a244434aa62823dd711e28e86b23e0d6b393126a43497061112314a5086aae07d0ca5286d0d25c435a423a81ee8e88f8d613d211e24c49a9272a513)))))))))))
(br 82
(br 120
(br 142
(k 9 27 0xb49312ce4cc204e513348c698b48e222c9d92725ab284b4ab8f212a908438e2674559450815a49393b5e48894108b0349d2539210a7204a72862d49992710a4ec698ae0941c87492e24221854ca298325a5d97f14f50c6990e15a0f29087d09225c428c202350c748e20b720ca3099a9e3bc9092d23e8988f4a42625942b4a32ec3083a4a71a46989a08f0fa29c4a9d21a4308778cea9e176b396d26629c5142b8a731e95895a8229e478958f24ed290e91791e5613dc1e49107715a254638831464c85381e8f21544a8851291c42982a89a0fa1c4a084b26a674a29692c211634c99184254458a32423a44295a2445592612d264309a2296156087584909310553a421c6735222c87822a525d9851322148311e156b9898a561a41f4f72a4106749730524ac29c772d20f2438f704b956478b51611f42042a95a08111644421569242154a09d220825c5d9060f4498d316a1c8bc9332764b49a94106923c1e46516a1f4491a526a102bc96525ad48478531062623b8650830d4968bc95a1021c9b912d4445a9416641d23c85694e4ac5e46511331c878bc85210a3b88991e1f45a859c908f224b1215a308428691c46886392108153c3a42dc79242298770ad4ac14c710710ad2dcab16724244cd10812425aca598d25a534728715041c4bc85326221d6907107953c6894118e4ac909691a52902d8652043884596e24c3185103d27c4b85f12d1dc1448f05716e558388c212914c479b30b61841e87b16e249461310b2b7aaa87d2821a4e90ee34c554ad0822f2388610924b46892a24475)
(br 152
(k 9 34 0x673a4a990d3325a4a486129a43c43c8b25e27c4a8a11224ccbb1321a42a87927e15a20c54c99a9629c28c6114b2d4da9270a19d2cb92f0e911658d2b2263452909394f4a53513f2ba5243c8a2952bc9950328ce50cb08b186715226aa79611422ba9797621e53d331130873a44b93b28e9f894b5617645927594152c6a4210e1e45693332a254b096518d2a64ac3493f2fa4d4554b52c25a420cc6aca7489596925e49c9f9430d25948518d44c6d4a6a4224252d5d0795e46350d1d424e4fca39551e44c8a914e9683a85d8a294927e8f8ad2c2604a6887a5e44c93aca256b480e23b9430714ace92ba684a7b6a4b41e4990a68f2504268b52d227e93945242bc8534791322ac6112234407920d8d0d24b44f88b2a57509f9d24a43e92d2664841cd7709705c2547925e25e4847b10e15a1987707d25a23c7493f49c0a23a92152c89810c8313e2b4be8218288f223c7528c4849a94729629a96899a7e5044ca7603958c33a1e0ea0f22b8872960cc21ca30aa10c5484d12d1dc8991608b21c8987308725420c5a8911dc17d2b06612c1dc3395a0e62444383330e4bd970870ee5183a45f10e5583493e2a4bb048ac25344a8b08bb29a3b827e8992122c4b4a313e5684a8ad19c5149f851a429584a956639b20792dcb48a934c51c21ca38ce1cc8984b0a115a488ef0d317c4a4568ea28e4f8aa91f16a3449192913e44d871551163b877a1e2c2264a70950c21d2288ad1222843645f2d225ea49411472a49489f2ec93)
(br 137
(k 9 30 0x8b5049d850c5954b12e314d28772b69489f1522b64ccb792f322cd86caea0689466c88313eb086393296874afa0a34b4ce8cea6648c4c9732762d4ab96153418e56a4e0ad0e25da7e10650d871eea593313e286ce95f17f47cbe877a9a25aad8595332fa5bcba94f312978b50d35ec31d532ae49c2653f2e65044aaaa12f1dcb388b11e50cc3899a5a21c1d5270a61a4308d312e31c5095727e264e50ae98f2cea78a793e25a3b84cc96a52124459760c2aba5b52916c5a83ba4e31cab95327e13e0ea72b2e6a46c8ae8775842523b9422aab98951a2bc810e5d89f11e2841c4408993dc5b92718e0994bd1f0934ec628459b20ad614615a92f2102a6a5a1763dcd34a4146498c718a2dcbc94f176cb9730ef5843953f51453c102748a92864fd550ca1a43c8aaa522822aaa7afe322102aa8b70795b44989f1a6284389a52b4514949333945e4729554b42d4d12c22522aaaba9a908a292211f2a663c514d92fe344a58c496b4b459d33286948c7a7e1b2b0ac62ba1769689685049692a5d8970a323cd9045a9e9484ed2927c4fcaaa9a29a2044b8a330a4eca084853f5545756d2c27486514d2461b250499a5a4bc3153f1a616e3144b93e1c4831552444ca2218a282b288511e254be8610ea1068894529a29a1c8a1111124d48691323450d)
(br 147
(k 8 23 0x26ab38c503a4bc4a9231421ec9f0d905f2fa15c8315a4acba89121e5184d0c722c254ab12d2dc365730518833063a4bc8ad1794fc6892f12d395292560a35e5610795cc53cb092f48c7512d02fa5a518c22c6365331572d2244519a60ad4a4b386912a5fca298d03b2ac5852b12251c7281d96e7b84398325a20e9986328e5cc9197513325a978ab1293dc9589912a2666394e1062ae3dca48ab1795d4511161ee1d829c831563383a48b1b21e45b9c70d92ac3eae64fc5e4a4834ac29183e8671292b4959a61064d4a91332e634c3e84d0ea72a422c6524a38bc94729c2a52b0a9484154750832650d)
(br 162
(br 180
(k 6 26 0x25e314b188b0c560c6c88530a23c4c8a712607d674c096511e66c9789308105e729ee11e0e8a78e523ecb87b9931dc142a7a9a2ca38a3b91f276a58b18d312b394508a608232854a1a5cc5cc952c2524ba8e9)
(br 134
(k 4 10 0x58d612465044288f2a4aa94d0a72647b921)
(k 9 30 0x10287955314a49d22a4074ad38a2822a57d0ca2820887494209418d204549750e2268722144886117d625210549d2094ce97510a23c3e8ad38a43cc88a1052d49950e921e4aca4a6a176296a685d11e29a3086532a58c5694128e2449a9b20bb484691216846dc2581cce95044286527601257d3a44d1ca094d08850e25692d17d18441d492c651c9994d5e44c8308b705d9b23024b49d92f6cc2043895a05a699794846cc242d98baaa89f01f4d918a34ca4a422043988f14e2386ccbb1164fc9d8458a727e9583092610a2b52304734c4f90e12329a908f62862d44f8d329225eaa95b0d3116a793b52c8784b4a4a0e47c9d90f18a1ecc196b58c3640fa309760f42489f16e31461c5d9520c44c90f1a6518538978e25343087b0521a44f89711e24c4c9ca15a15a2dc711421dc5e54d0ca1552b50712f27e50caa95d66c15683a761ca348728d3264b18ae96b276132539671a658c15ca34ac6c89f3dcbb23e48c5b8970ca20499829ce520c478a30232ac4f8872c615529c7b08394ea48a1a761061a45d9b22562c62054b0f6628628ab1b32ec710509769f84088397613e348970692dc478ad14e23848cb18732aad98a72de1f4128a32765246c85392e2d4a589f0b42149309314e4c9d29482b42aaba95b20e53c7b93f082a09353644f96328e4ac87836535524288969421c44c8912542642ed893424ec9994112d27e5bca79574ac5092f0d22c67b891123524a58509d2394bc95528eb080e21d2508c51ee3643089910a25c4fa9e23c5381dc50976264574308e2214778c695d24c2ed3f14e0c26c95a28615aa796d65cbd841d3f52420e3dcbb10661cd197718e29ca58409895249d8a32f6b1827d07146ad82ed4f43d2912a0b1a0e2dc728a925a34cc185dace15a53d2f24694843a8255cba89547c03a56353cc1b3650c4c88fb2e94821342644524e5191604ab90f2ea254979414d4b989aac251d65)))
(k 8 26 0x5f450d292c663426aa595d27e3dd2162443db134a6356d13221421eaeb3a2faba89115a15a1d4509752da728628d95844a4254d94b452c2455d1ca55c9794f2c2674daa822c632a96af251c12f2b43b8ae9a22a43dca58fa266264a5a6a43ca984c9d220e478bf9de50c24ce512f4ad2912f47cab93f12a5855509faba58c72a920fa1b227c698ab1c55241a4a10f723c6883095a2443a434ad2395212f22654d0b39632aa31ca993f12d5fc13e83a6a15aa1a525344a4e512a5cca39615944a4284c714f0a252ca32662528389306c93e1b26392f1429682e64a9b22ba9093320e558ae832a5a245790c713eb08aaa8253458c94a921264c8bc84f9b22d44283891e4a44c8a118a7482894725a5843389913e5b8948c534d11))))))
(br 116
(br 144
(br 148
(k 8 20 0x23c672865387d1124283a96e1c44744087d112558a293b27c5085589f28a958a783c9ee5248892f22647c5092e11627649c7943c0a65744ac1262a86531a5351d61c7924e23c559451ee518448f70f226a3dd3b226664b50554fc10aaa94d2ba4ac9e89fa8a5d828c8112e1d4d59351761ee2ac3485ba264ec9fb1e47c508932b42ec4ac664bb5141f52704b8f26290f10f4ec7b88f1561451a4ad36450ca795b156286c093b13b4d42c23aa260ae50c898832ce56c8fa8a25e514348712ec1c493040a8a44893aaa524e5)
(k 9 30 0x56c32ca727a1c46596f2862767b8a909f194cb94f20ead8d912e2ec2ec6c9492661f4388a12561449516ea9861c1cd3f54c958b74c41381312ec7710e398971962a4499071462dc5306296e2ec4a89714e0ea988ad9464084f8a71064d44097915a2ec5b89708f3946c9492623492f24e1ca4ac53c226728a74fc6288531a52ca195d2924bca693b12f4ac810814c455d9506c8852051127a15a27a729112aa47ac207314e1944b89315213d394328831b2adaa6254979275041c44f4498a7081224e50812fac68b71522aa6c872a9a1b227d2b0b71941943948129612a394124472ba4c4a59791420957d0e5534194408713120f45e5356644fc15cd92d41cc9a9813dc12c4090a19b2244a8239ca52c5495d504214508a94f4bb0988850d22d440afa116e485536a878504a9315450831761ec438cb0fa3942dc21450cb70f24ac5683e88319651b0e2ec349020a662840912176388651872a44988f07b872976554a48b72044b84095217304c9308129c20c538aa15227c5391e0e6568c55140e6c692a8e85e535089534c685511e5b4499492aa28c11221c2aa3a5248504a25c2f2729812fa5b4539252925846911d1c4ae8392620f70a2584aa8e547450c891264fc98a7a27a1a4b50891312eca913b3641f44485f0498ce4188f12e61c5b8f714e2564f4ad0891d12823642fafa53d55071154176be95210a4eca192b12a1f4a08971021342a42547411e4485512e28cc69ca15236472a6aa282a8bb284ab))
(k 9 39 0x3c84f9b20a73dcad8ab1061341a8410a61943e96318a4c4812565548789313e1cc559673826c4a7840a4e23c7b8c53640c89589209728a988a70c44ac72b221b25a8a28a28bb2043c9552da494cb99118a24c710aa8a2b022094d0aa1d4498991ca124c895a2624cda10d913f4c472a7610a4ec53a0e2a62051311217b2624094925622414e0c4e517625cb196d2924ad33095902c0824eae9029fac294840ad2145204a90459b20770370cb214815146287516f2c63dc459b210a3653b13b1ca58c7b87511e32c628b74cc365130d928c2142146909460425c65d633653128624c2147293208e44a5208520e4ac2ec928890924c4b1b022ac5b84994650d291c4ba87bad22a54113321e1b27b8a228a49ca699534a634ba98934212b21ea28c50f2c0985032224bc8512925a4248a92765853d0ae828d5d49d2934a54ca598528612e998930993dcc895728a144ba8a92825a5351330ef58436648caf947266a29575041c5751454d44a894b0e152458c0a962822883153549c2a54932204794652c14d292ae4085a55761c34844c959692a62dc8f851a86164584a70a76345859120434893252a293d08b0ea176408939453dc4989910729c54a82524e508543c0d2728490ca5d4a48951e44cd314740ce27620cd92ac3c88b21e0c516d4c4d9156224c687113d665290d955c224a7a9627eb085d89f2968982629fa8e1dc8389f2ae44c539550a743c4c88b23c4942ad3b2048ea22266444b796d2ae4fcc69133221294454d2fa594395353624942ed490620928695753b2dec089fad22520834a43488f2f209444899604189b126a5a54512b0ea1e49292e504b088115622ca1))
(br 136
(k 9 28 0xa30a30ca4b44a9730a251c4ca962564cc9f87910a12a3b8872964949a8512c2639b229c388a108718e54c25253d4b1e4b512d2aa604308852ea9e89fa5e0a129c2b6539330a64fc24cd31962652928e0954842c875146638638a72424783e90a09531c39831c574ac1d5210a34cc2250f09624cd907315b25a4cc5187725e2547918e0fa478c510a1b22885aa9225e28d610d92243886527d3b07310e1334c4318891354ac3d8c21444788509884330648c2a9b29592f4b43e8671314cc5d90713353c592521429086c9062d49e9490e25589492f26a6044a8a34341212ac518770a323c628b710a29c3650f19634c364b514b28e22ca14ec2d4830b52ec810b48ab2421549996f0ba5a88b0b226498844a5a2764bcd912a12620ca321a68816e5a8952ec628750b21ec4389711e264248612aa2140c71d44b5292a6aa97f11212c4984a84498e20c498732525d8650a78775548f12d4ccd913f34417658c63a521649f44c29263844c484a331c5115d5b44380f0b499b4843b13319c27e63ac6226a799d12156c9789d90211f3649e89923c2ecb50998830e60f2a5887364cf8398a33125a50f03ba7e8993d25e204a4a6209892a21c4198324a6c844a4255890a1a21a2ac44d2128e52c879264880f2484891322ac48549244484d10b24b51d)
(k 9 36 0x21c204a311d314268930933dc475410c20949e8972a47283dc99a3a2142693d27e27c328571963144787514e2482661ca409a52a49e82910a8e91210d1c4790ba21a9890f0f705d90224c83b0225c9791327a174728892d4a68a115a9489112b08698a006a4eaa941045887314349494748127a2d4d29951614d43147b88e91232c8793d13e1944793b3622495224e2e86951d2144ccb49410ea43cd28a0b124f4b69951275f45853b1134d44346910d1e423a4d5610f248ae60f21c4b488939449c2a85d2264a54d11323a68824d1d11d25a8eb0e2eeaa83d2b64fc9e9952da4d4d894912a4bca091331423c910ea29c5a90f06a5347288525c554a694917d655310159421e4ad48402a93114e5589712a1cca687918e2b4cca3a90aea0b529a908f714b4744cd3b27a504899992ea4b5252ba1570890c5176112314410870ccbc84084b892308638aa30e154a30bb215212d212b4a5412c65d40ca21c51a424993347460d2f0c4a5a5d4cc9331a649c9f96344ca929a2b448525155174314a0889062574ca92527e6a49a8434ba84925e23ca08892a49293f292bc97d29a2b4cc8690ba48853521394394a70e53dc4a9315141525144790f15a4c4448b51ca0a0a3a5492629c50a524c8d9))))
(br 137
(br 62
(br 116
(k 9 26 0x1de4d49f83149725e52c59c7713f49c5488f2ca2c6a289496e2527b84fd116146152527c1d49498d24a4ccb28852c66045157530a4c44a4c116212a514f11333bd1d03a8a292927c398a116a4952122449c7b83dc9f474b19231272dc27d11102b981d4972c22d427c892ca26428812d29614428611822041c4478752ca5742c89903b90e1ec4b86b204a88cb9e22523c4a8b0a518948c149412e304b091d5147895d2ca55c97933102b9822440a42574789421e2549ca19d4a4c09232e2644b297314f1e29992f1333bc4859714f4fc24c4f91d25e2dd110aea9e2525cd4536a645511293364fcb297f2c65d4be8b523a394b99974d44442046ca4259494872ae65455308111e4a4890a2aa623ca8935252928519511253644582393e252938a89712542b85a96e2a5851730773c45191110213e478b12de4a5310a91429a9332a21e49487311e5fca5847152908afa6215f5156711d55c9388eb0e1a428c8525e252608a29b20aa4fc989e226a888b1584bb)
(k 9 28 0x2c6788a78d11e28e88e96130a174a90d0a429a97d2ca1429285b94524223c638bb1e22d51509329eaa8176a98f1454b103590e23c2a4b88b10d23c42b92112125c224909152dc4b4b18a6262c683d9ee1ab4559d25e4f82e982146638299712de24ca789f2424546f55d1154c42859d1313c4a68c08d24944c49995123e52c9394d2c45452f11530430490ada5d87b827c5d9e25844bb7a1644995b0ea2c44c92514f2e256cb59252c28a931075225550bb13e2a4cb9635141827b858858b1e498990933bc3dd6b0ae25c24c9f1530f7484389312dc2ca99899434116a8899182594969a20ee5ac4cca894559d5f18e25a534a893b28a8fa3a9485a9331824bc4ccf12764c434497a5a16a9f89792d27e59c2b8b7262aa850aae11e4891d44427e069c8353c5314f1dc444ca94525ac2aaa04c178311320ee1062089928a2047b0934847890d2664c51122a4b4a28350ba26463ae233a3188691513f24a889222c20eeb8b2e087106a78632e231d7f28c25c651633445488909605525a0ca11d3f2a60ec871621e2478911162a4398438960bc2984792f0553c459d0d08e2142588b11a2a42a56512f15324c9286928a9485184b24421d270a34544349892a3b84548690e638890ae5d9b20e204a4a91c44c89f0ee25d4f0f26d44997130a28a50c9992332e54cb89572ea1e49f8932bac89e24b43c4650a9224b6851a4a286514ba96d2ca5543893f1325c5b9122096ad68e9155841dca126a0bb3c4495892da4d5213942621b24ccb113e5d96529a4944b8911214745b9351421823c488a1a2222544f8b216a688588ea45428a8e86ca5a4bc998a92244cc9794522a5944f97126a5348eb721823c42dc592224c824cf139573))
(br 72
(k 9 30 0xd136454c553c49a9731a25c53131232c4349f2ba1243493d1422d458829e65c505611e26c8b128c188690938c73649196b0c70c44095a32c4f89a9ee2a66255116a2851507895136458b3211e4cc4c4f12e2214c48c52a4434d309f16a6082aa9eb524c42e2bca8a4345ad8916a4d45c4bb48448c589350934852517f2e22b4588c526aa684188b1211ee20c8a8751167881de35af253ca885912e4948a8570ea47865a6a27a6282153d2e25444b8994c41454849a94f342164459522d4989151761d4628d21e2484b10a92b427a48cd288b0ea34cf1242cc8349a225460a3a0454995c4a2849142164569a927e49c97955242789ca19610d3649789f53c438c70575cc12523cd93121444fac24f4788a1242888788b10b09ca02924c9188112a56cb695d25e3142e871146788b0b6212aba88a93209f345510b11e29888e8e55357913531c4852515522a1269a8b524a50c628a14342d43a93d312494908b10cb394408c73422b48e9821e2132869b227e2de1463b83aa9e2b6588c15e44f82992a24247492b121534d49f94d65c1623b96a1421dc32cb131227c98ae61046c53d0d927e24cc192f266284f1093265111e448c88812639a421242999656c978951822a624c9724e0a11ca1dcaa91d0c622c2ea42a285717931c23cd309543466ca18f712e11e9181898e0ee498939624f86585d1a631cad10d3442d4a90ad36489)
(br 67
(br 84
(k 8 26 0x968aa264358894742288524a176628a10b227c504a288315528a594ba89924a4c51d26a8693d042902568409622522144a4a32e222cca869262314d90ab9126387b9271d20f62625a8498aa2149a9251422c52109a9762b4d923c12647c5893b36648c9a92f24e4b52912d5849f9ca14647a9e126b08990162142989f32e174b98aba7a25c1a4f70f62c43588b0418a66296b0810d6508409a61766385086d11a1741a8450f249ca796314634c4587b0d23dc428418d65b83889684a46d154638a35144c8250bb3941ac8d0f21764082a86a07a7b83185b18e27c8507706b48cd92b4f1)
(br 150
(k 8 26 0x444cb24c35878a7a1048a9410c223c194c51124c931162634264b507293d22a7889f16a444a0942344444869451a2634728791645d868851824ca31a623d1d18a4c8750b5a8a4f8a29420a14445511d6344fcc6a620f2474474e52c428c688a61325a8895e43c4690b12222245b88323e54ca28b512a2b425c5a87928468a420ea2ec9089515a1ac4498e0a347c938b5a8a16d47c932464ecad9432c24d45a8c0a2a28a908568bb1ca4743489f28a7b890a1a12e28cc995d2b62d458a5e2aa88a521b32225d93518a1ec4196b24a2644b90d0651552224fc831232b4629462628a8890bb1a4d9)
(k 9 27 0x9d858a825d49e95718e0b88f29e9413c49f83c4b711d12c991122d492844a1a25212ce512926aa88a0ada10a2e8568a35142d43c4908b509f2c4bb066cf12ec869152542b49709f1ec10a7890d102504988431d24c82247b93e6884f9160973a43a468b0a264b7044a424c486915252264218448f22dc7b9422521e44498e1d85e5511d24a51102b435a4623c9a90d0ea1a4449210949884849892f21a2d43b254094990835ac12a5d90d5544089fa221064b9b22be0da7494b2223c44f4850f73642a87a23c3a9750a319423c851ca1e23947b95724a4095a1761e256a7e11d1c48b0c215a0ca5d9a20a6162364749b323c728f20711621e4a33140f22c48f2d4358389060a31ee55cf11d2444628b52dc2c4890b116a2224f48a90d154448f70ea4749508a95a4fc35895096184418890f250852c3ca3a23c3985b1b24fc7b8e52640f2448f115a364588e51424b85184bc9d9e23a488a52094369c30f15dc4858712a2d44b8a11a21ee12e4bc919e24c83dc995d44ec7291216a28c790f714f1a294a2a32a4f4a09231e25b498b560e95149d94155c3447894515a2653f32c9304185692918a54c5a9d21a45b8970e92243a45b92a2ce4f93d0d934447a42494b18204ad26a48c4496324a27cbc8d911e7b81e49f2c650886932089474b115b153504485290d961ca8858a3a2541762b52151428c508cb13e264b591d2526dc5b9874c515028d15364c702c45a8d12ed210f24f4508992761644f42b5450ad48453c8318e2daaaa52434978af98718e9885a8d258c1164c8bb2521267795f47447416e8e92f1b25189095a3a4753c543)))
(br 116
(k 8 23 0x93484285292224942551d1dc3a8568a3121284929312464bc9f93e13e2984b8f611c3c45f0a122c25c4758531428c3c41d93f2aa1458510293827c6292e17c308531b21443b90622407518c8e81389f24ca31161743d88312712c3dd2522211c4b88923c20415a909263bd570551422da99925284568b50aa2aebb92f24c24c3712f27c9f82b43b49c1c45113f24e1264aa6220c2b4478751162ce4f8b147424a2549310a27c4592710614654c5f15c2a21d4aa92310a224b1a9e32a97953116504c393f2620dd1109f314239762424fc25214ca313e7b851aae13e8e88931e11c9892f24aa184a8b111a47c9793f10a12ca28892a63045a84484b25c3952711d16249c990f611e2424b911284cb)
(br 108
(k 7 26 0x9a8a98bb116789312fa5688a86e4ec3a85692e4984f0be26a639250bb12a314448372ce31d110bb0cc31d6304a8ee25d0d08e49c2b43b84b066c951dc931ee25c6288915c2465188f07224c40911112434258c62640f2498410b21c4b397f1a22244c8472c612c4b96a0518ee2644494311654c5712e4187b)
(k 9 29 0x4b48e83b8b512f2c46084908e0ae12a3c49324a31415ca109326423ce528c790a124a418750479262587b0a122c2ed271a62b424c5d8832d613448c4c95d24a16a9a8e52429397d2de2422422a8434788f214c42946104155150a35043692523a7b868931132a9878a8a4f81dc28ce525e4c87b0ae494be935242444609270772ec688751422b4cb06b0f70a13946892f2624c88324e1d454cbb1620ba458659a62f84f88f26613e5145a931264ab849460a425d8811a423a788509322344084f89523a504f70793144788e85732c27cb50b5932348628992c4568888c106e484869a64b83b95116a2b441825c8134c3291123a1792ecb114126424cd12240810965d89f09f304628410d25548e8f21125a94115a15a4c98e28a13e3948a945146a791d30e2246593b16f2c625c2c2a79535044944ba664bc1e23b9655156714f2de30225d3328a29e7892325e5fc1dc5f14f61da709983b8f24987b11532c4ec909a63042be4ccb13944f4f11334bd770b10a65b54f26a5559d16a5147893b0c261cbb85f262594448cb50c27c6088b0c634c448cb05da4212678943182bb8d115c43478a5a1460ad25c4295f3c42b8c11a2224ef0888ee4845188b1a63047892d1de1ec8f14d25e49488869078ada909310a1514284568cb15d1f09725e12e518cb11e2384d4a0b023027890d096a1ab689aa4209f3c490a8a22a98a4e13d13e4d4a18d32aa9092511d4cc23c50a8a28c4c827c5157d2b46587711e302c78a2a46788a28a2a42284b09852663bcae97d1321d49a83a951182574b15b43050d09f0d23048a86d0be689ee15a13e938a3176314448992864d4888ef31d29))))))
(br 142
(br 62
(br 116
(k 9 27 0x205272d65d4a92e2a299109f2c42b931092962204368950ea1548f2221cc948514205871844f88f3921a4448a69756d47b84535628a4289a92a15212e22c5d90224c5198a1d441c9594f2925c4b69ab2c294a4214512341d2112e2469594b09714e7b89894924228a9496e26692818ca743c5252704524a214a912a24a5d4b130423c2a4c11214a4791291824b9610e64ec6588f1762244ec1b8492c241c4495651d450b749c4aca4aae25223d331612ca3dc8f9692e228a9d9332a44c87b9461812050f0ab48c25230545494524538a21561715949193b2c651c4793331e49cb69a53421d4a990252ca4a6a27c54c9494f0f731649c2dd4f2d6654bb85ba9231a3cac241c625a114b266b8840a4612648d751430d29a89a93b0f252434899b423156d16b2664d5694845cc8386909255c939332da50c4793524219d5149aa9e3047139453c9887b9274ac2c57134a2e27298109aa9e90852c61634429451451269484f929162a68938baa9e50c6098110a634a5888a4253413545584f1)
(br 148
(k 9 24 0x1e2176608c635e20c9f08631c39893a4a4b4449c963c8a94533a21a63c3a8a70e6248b09ee2d41a85aca31c4a685386b29e5ac7b9820cb18a1d58f0ca2d42a5250e221ca69620e62245720420c2c25344121a408570410d66089f0f24b839825c4b0a911a25c5188b0a920ca70a331c2d4572042a4399310f220c51976d98224b515228a49ce5322104329252ac20c28c812626b45887926411a1385d89614c9088b1822acd110721e0c63dc890e21643c88723e1dc1dd4b17628c112439a21464c89f18f05923c2d4a71320aa458650c14941cc7102321c6288a9de14e559624984cc9714e09f28c4cc524a33dc5d8308f20a6609521253dc89053534b588781d92e498a789f20c9899103055353c5149d96b1167b98921e28d2112b2c25dc4494531228ab592705353421a7b90f24d9308b16128c870871ee2c22c221496ace5187ba6626620cc113e2243c991262b18a588d24e58c438a30c1204989320925345a8592a62243a88d0a324c2d49f132304d10455212da5344394553caa8993222426892d50cb7)
(br 180
(k 8 26 0x156248559761d4498559121265188109f43c6984a8b22d5112ac8906a064928290724d4988791255c4938950e2588448794b45b8478ab09c7282c84a8f243429c558e54841129089211240872ac26081252108a1948685590a524a3925182548308ab1821d4b28c50812243050d16e348608a31022443996328e2543a8590d2224c7072aa20d6429712423044a8910ea2042ad150b20d29895529a1824cc2c89f29a1cc5189112a554b122224cf116712a45427cf751427c538f7102134988c131a52c208931351dc514a91622dc838428c14441a6588d2182a496518a22499)
(k 9 34 0x60849c2d486a5643c44a8a1529d87332228a4b4bb840a7621a2dc4356b2245853550c26aa7a62131434790b7534b684d42144d4a88d7906b0a8a29e9d8a288568427c271565c4148308e2304514890a7b0e6ccbb9532aa6ac7b9750611c46cc851825fd23091aaa43c9da5a07298952535a90811a44ec9310f1822ec348652c5210a297726a4ed613420a45888906a534989b90d251cb18791821cc9989372422c5188f0ea27c2b89a9561cca38930f2488a59a21644a855869a9a044ad6908104ab1ee2484f2ce1842054b1261a25b8538f25940ce908d30c653ca9965106184498bb254a39822de5182a8650d63bca388106a5888116e2ec698614844889f2ce21c4aca32ca1e449868a5a52c32896b0a312728ce96251c9d8c55840a3125614d4868a896522a9884552111e3dc69855122184288950f242859062b4263c9187935658c185511ee10a5a869151304aa97130a394b294726a549255245ac07247ca792b6240841514b1ee25881246a88692e22c2589210854c4f1011e5544aa8aa8893182104838650d222ab8881292c48789a210d4c4b70d1594254b10a32e22c47b8692922dcb29523144493208a9535bc8f9472465ecab94b121115654a590f5449aa924949898104484491634c5887911e8a92526252cc3ac25d48693325a3c511))))
(br 67
(br 120
(k 9 33 0x5182dc99051923222c38631062464b4728f7584a30855e43597109a4f44f93210a2c87511a5a45d94e2d4264b10991c40ec6919454823c28ca7264d082688d0da2c22a8852e2548b115716e1381c4a904e3482c9790e240820c990590a294e4287109a5499d0d253d2309392326466d6913e27a50495b0aa689689944477048cd09272ce55c9d86b126bca4251459cc716554c48c9e8a922a4ecc494b28224c4c823a8ab88a2a5656815ab885c56131a434a79512864c42699916a138710922e2a081c84d6740884085690a1c448b122c21c4691612c4a92222084ac5525a3947b8b110a1a4ab121276554c489138a1dcd083b0ce15c2587b0c225c7b86b16a4d4498499521265589f1a615a5b85b8ad16a1d46989f2d21a471222298264e50762c424cf70aa2e29681a47ba6a684bc9111dca18ab1532b4208530ce484cb05b89924614d7113e184148490b24d45a99d1561ac349a229e24e8f93b1a1484588b394f2f647c5a9690d25954b26213224d3d28a1ee958344a796559c9094b2c6a195f2e214e0f250c6513216e1287109719c214a914f02c4992d2621a9514c094d35647d3d0e55c450ca78f72a63bcb190f15347c98840a56568a594329e0f48f0a70a72dc478d215a5c4d15ad290b512634c4584c94e31c5d89f0ea2ac4b8b115a2446892a08f14e4d545045a6a9389384ca8a16c959ca28a5946586114548ca187313e1e43a90603b29c5584311a22c4f93b12e2543a8b10f2a980e21b895514930959ca28a4988b28c4ac1e4ad19614348ca70ad25c4f824c8111a25c4187128c2464fa4e07b154a94845149484aa7649c2a54f13e2d2a389ea2212a5d86743ce9)
(br 72
(k 7 21 0x5e45682a91e548791a2908a9869ac24948aae22541a4ab0c551412c409315042a4558ce1762c22ac4796912a1d439a4251d890ad0d61c47783921a2d47b8cb0ae454398d124c2c84188b049344a990d18a43c7b88524aa48548731a251489115264638164932c20ce44887932888e5)
(br 116
(k 8 22 0x9348ca399b0bb1560d22b48508b29c2149f12e9089d94528c28a2ec51926878948258c2c2824cb0a42b487bac6089514389410a654c499752e22ac2aca29ab30e1e41c88b05528a4088918a9093118743c5895223c538832560f420c972042084911f29e4acbb187214468890519323886913e13e338398c225623c458a3081214469562d20ecb104192b24e49422971282a292313e4f4588a2aa62a67b844956524a93942ea22c22c711462a427c790ad1355849589511228aa7845a0e408aa8c56ac27aa2a1e9092916258d43)
(k 9 27 0xa28225530aa10224c4788b514b48e22142ec4b8533144f8c708f1245d4ad05388223c2144584294e2ac5189089a10a5e44916a408591212c24486290628249c296aaa42224ad0359022b4478930815c4990e516a1ca248c21ca9284185591e1467292508f4f428a3bca1a9e494728a324c214c504927c568791c5290baa9e29cb29251de47c87a6203d674bc93d0d228629ea58f70e549c47d0f034a868aa5207b1962eca18a32421de498694a54909325415a94a62038aea4c52129a5048a890a922b5a11212d25d456847952559250204bb14652c548d32822567b8909ca20e96ad62964993b12149c5ac692ae14c55ac258853c9395303d8490c24c45508f1c44f8251561465a96915a54895484638592929a850ca485394914962cba92758455af64787711a29c45849554c38251532d4a488515a314a90204418b70ce2ec22ac21c461514584650c531c2a44094522521038a422248f9572823bc7292510a454b192728a31d99132918a9a8e0b726466454c4cad2968369162e2698b18d31542548529613b4b5210931623c85d89693e29c4b8532e22dd0f0ce14632c3687931cc4a22031442902010a8a5d4a4ad6c49a10c54a45454116714638889092908a592912650cb51322927b9252a49893528e2550d0518e21d44685a92a2a6888ad0b25d42ac2552d11a23c2d86713e0ea589120a30b1a5255a2a11432856a422423a89496a2343497512d2246d088ae23c815a8a92d09624c4f9654a4329352ea0d215ab88f22524688a912b0890889156868698a30925449a895264d1))))
(br 84
(k 8 21 0x17924211e3c49708f28c2ec58a6211e2ee919312ac2f27b94529e52ca88788855a42ec558d32ea3dc9889713d2b49a855b122d52124c4c412c8f156156338f757c1271ad211ee25c448e516b3141c49324a4f86284b31c0d60965694f2d22ec5a9e2a3832cf70ee25c5d8b11564346384915a184448c524a514a8b3212628c93a422a85891e4ac4846b08210ab49413824c424cb504120c729991322b4929021230d2b58b116a3dc4855528251c9a8e524a26549)
(k 9 29 0xab1ad21124b58c728e59c2b94b0ee1642584a9ee66cb78689020e43089718aa48931231824c8b786888318a31ca89491024c8498a2126b492128c3143590d1822ac418930b21d4389610408b091e31c2ed53525152663c5110f11ee0d68887b932132498751a25a83595a11e1a50da2655508f12112a408772224f51524a1325a823d611ac28ce526a24c2047b98aa485bd4918a494ba8e50d2585791e226a63cb59470ee34c788c509632c5189f13224c12a34d4918243c998751e288ad22b4b10bc8d892a2886892b14727c7892320e4956f1ca16f27c9e96a3dc3c4ad0951e220c3d92e14617627cd121aa18888ce24c484518932d2588444bb15a6089918a0ea49c568bb1e2254a593d09f19c728c11320967b89318a2c4d30511115bca48f12864f43389918a638f22422c4608b5031cc115628c789210d29993d1264d5690f162431cef23e2f24843bd69162878998298c11e4638ab5441e47889f16232c4c8c118e2ad1512122a4449290d525310458be04a91631442a428385bcba893302889432f252c87a8e49c434771ee0359568892e12e3dccb039a4243c22d1527a6389089310a3159907915620c4996b24649c9e8772923dccc9431a25a84848b09625cb58b51ee24d8913321e1b48a9271ee50c4187311e32c670ab394a28ad03d98e13c4785f12e32ccd883035a225582f97608527c4b09350c454928e528649c4a96212610a55b3216a688498730ae31c938835ac66d2312718e22c6588319c2acad30489))))
(br 147
(br 67
(br 120
(k 9 36 0xb61d41dc8392b27a54a6a538c51073643986120c0a8548664bc3389503996a5585584e14ea3827c830f62e84189a94e3c85aae60e920c811731b2c983648315264c3a8b11ee4841197313e16c3d8990f25ac259221564284fc8307b29c488c61423448785709a17c3b89515a51c588a90fa12cc18332fa0811cca722c0a929c5593b58c1387b0ad27619c48873162318770a75cc4299323c30a28455a6a0e42588128e60c3e8ad1322a4c70684a71cc5089a8461ca198b113e163394b50732441ca2b47319c3e83a9060c64f49785b25a31c74a8e658508ad21e2342ac8b0961f4d1879306264588a92d651c418860ea09c1d47483c93e3641d4811063e8a287a2445686281ea6a2d4559452a44bcba8f72822b49e92b0d115a98a8e0ba4589a94527a5043a9491574ac2b43a9562d6988a4a5e0caa3a5a51814e394770548aa1e498ac617c8304e0cc3084f1161469699308631c338f72e6314b70c71490ca1b2a78a318e4346894510d4bc9f2ae0f727c948e918e53d3f17509f28c8314927e908b289aa9e434a904f9b22d4548c702c5d47b8cda42488a49750954c4525830a943477041362614b28c2a52254a292f31a52458d2d4f453cb1a0e0754849895a13d27c8395725e1d44f4b70cb53c558a91622ca968c73952303996203c2c47d0861342f8951060e628cc50c23943a83a91e12b3dc3a87917428c8112209f314a90632ce3384889f22c5b9310911acd3)
(br 84
(k 7 31 0x20d291291dd6328a28a18a209764c4ba92f0772dd0d0c0a5231ca2afa12918a1ac3d8a118e3b8161b228c1d0aaa5257cbf8c72ea4ec9788f03a5f5a3157176554ba95d2965149da0e21a449932e61814a49795d2ea3dcaaa4626269862a8e1324890f17d1d22843493116e34c83a4a4f45692b0be8868ee9f9572965cc4493131225e9294f25643c5693b2ba4f46254518a4d521121504588e5)
(k 9 31 0x1120710ec359b24f9450c220c4084f92a102344b514539427c9112326448474883284254434d12764f4928ad1164ac3496528a5f4729312824a4509562465b82b43996324a5d92b04795a284671214543b9d2a792b2763994922a164d19931121231d21d9071ee68cc992f11215a20ce54a4a392512260c9f0e92dc24658c7b98327c13e5d9630d251c318891225a92b08622c5ba1a1b2638a294e08311251cd92ac36465932065a1a59d6308aa5291855ae66884d56315a51c4588f1ee21a1d8b72625144841ccad48c97886aea1064d52516368c1cc33b2660c121434bb11e514458a718c5fce50e531c4c84acd8544a0a2a4bc9e96d28a3a44544186896a514364e90c222a51486942948545232c6728a0ae621a92b0a055a6a48d152c4162164ba8650f25f4a69890ea2a8b71324942096d28c14b4c47484fa426c88686c8712622aa2ec83a429186c8960d29aa5210f1769491615c1c48f25612b0c39766ca1a1d4434830d21ac27c8b29215c4688f3442d4950aaa7e16aa893b28e5190f364959310da22a43c3a86d3442585a8c61ac3a4cb0ce22c810908f728c8696e13e6383689aa425583488129c48c6c9120a3364194479a24c8102418f71962246396a22c8a8a32841e48a9732564d45b8a7156224318a39d29282ad151165844846d0c21e49289929a194254d92c458494963132728fa08a85511643cab9412925853510d4844686b11212cd128e204204b70c21b45ac8510d25419d251b124419ce510f264518b134c4544fc9d9471124ac9a8fa664b69492ea0793646985d8aa9b25185d96e2d2958a715ab08308a315a508a39156244d58116113260460d492ea4f4d09472c43444aa8231c18e4351565451d4516549431d311ca5352d)))
(k 9 31 0x4bc4c9a2868893125044f4ab2fa514568b08a231c518a494d16122aa299508a9465cc3896912a344b08868ce52c97a6a37e12a97a62624568b1a826c8639ca0fa266cd8112cd97f21e2d4959312c26087d454b484aca6982634aaa1a0d2408ad0f228c9aa421b20f24093525e4f4569211ca6245a931494292435212820ce21acd9350675a45f4909ee1f4525311461e51505d2d62b4a39792824c54d312508cd84c8fa364cc9621b5342ba925302554ae9451454c44c93d162624a09522aa0b119d1a454a922542c92f2d651ca2a821c467c918d656c13e91ae64bc71d471a24fcd6a925141c9552d6ba8bab425b41eea49a10ea86866c879632aa51c33634a1a9a8b119b21a2c5a108f15243caa8c75ac674815a427e1541c88113e22ca90ea52531058ac2292248fa2b403f2a4cd86118a3dcd2a6a3944a881242262428b115acc85495522abc819d691525e427d310c24c822ab0a923c89791521a23c518a91061f4d9149054a7a6749182a5351dc4097938a1d5210771644f456d352d25249092f2fe5544a826b1a1d4524614c43149aa9e13f1dcd91631b28a86c95abe84d4504909692aa358830a35845689a8692d2588752f28a8b39b226ad88a4afa34c514a91551a64d48aa62c484f8a30fa28455862a92634a08ad0f229290833a7a2423a8b110d10d28cd9534f1))
(k 9 31 0x14748c9294b2ee6ca665e42596928221c4c93516a2845a42bac21564b9252e64ac3387706728e5ac9508f2c40fa5194b5dc438a78e612ecf9b20c73650f3121824c858a920750a625440a9618452cb12d51114b54413325451aeaa284cc2589926a21d756445686c8a495610610e4ac7793f02d525471472b451d6107d0c4174730ee2c22b4a18315dc255870a310e50cc709617d58cc986c94643ca18c74d44d45898b276654a09112d6e48444519b2bcaea28ac4812e6caea31cb789316a28c43ad221a13e4356f126204a98f21464c8a1454058ca310e19cd91328a88aa661dc5690f16a664bc94923eba9a2169132126a9a2a5f44fc4cb32222878ab28a9e8868869b29785f51504bad64345e535332684c48c7246524688f2535210b188f8d10ee31cd89614d4d91434f42ea6ca1e54c5184b10224c5054b0d95246998917d5e43654d17912a3c84593f21e4c828cd94349980691741c8932ac670f22ec63991312069254508ad09624c550d928c40a2a0611464f54528e284ae8750f210e97a460bb0d61e46918e2b45194d1a6634d09231265e5213c413d5146c9330a352c32c9192610a909e2242c4851c4b9e221c4c8813126346996a43c4d41753d15a5546c845a8e214bb2a22a230971162494a9)))))))),
(br 85
(br 102
(br 136
(br 104
(k 9 33 0x48c87091a5a4cac66c9352f65bc2496122a16eb688d1165344553d20ca782643f4c4295091153054706331c8384fca396a1165b90755c0d68a89911a5c80ba264832ae1068695d2e64fd472464f4a688d04193a5295916459c41a5e2620b513a8a97d18e9a93d2b227a8489b11a262a690713143448ca3aba4bc750872463984f53f25e5049a83592628d1f1614ec11516e26c9916a0dc1d4b90b93644c559276a382fa0e31c9ea664840e60da18e338551a42c8638e226c318231d41a42c9822041d4b907305f1d4318fe28c0ce608b90fc1d4338690a78fe1f90614a18e3a84c98221c4d4b92421844d0608fe5084249991527e48c968b98ce63863ace0bea386314654c31c7f1066c86c8592661cca792f0ae4ec838870fa454508831332649d0b90a792a6c96a95831caca7a51cb39411722d4989351630348b923452895302baa660752e51510919c27a6084f5a54546c53514a19c9920e2124d4b89412f224cac96107f41d2d13b28e28d1f4741a458c5642952b4fc5356d31c9794f0fa2349e83a8b24ec5b91d1822d501)
(br 99
(k 8 21 0x4849d895ac651c1fd2d23a18c5d41a46590d1462c94248c5aa7e5cc2569f8692765048e8b548414a48ac20d229842a5a1421a4808fe1212469f93323a22c755641a45949689d26a284952c21948109109113d1641347f1022341a49991d28e358b513f14c4847556451a2a25621c4086b0fe84826295a7e12b1cc26a3d92d0a2434368c641c1f8398912564b94e12a35c4892b11619c398e20e60c62f8fe1ae509322de4548e9470c42f92d084ada3382309e08529c4d0a51fc5083f16e4c8532021ac4e9360a30e21ae4586b32e19c39a560814fc52a025e44fd3110d153122988a383f4ac122989bb1d54ac339534fc18d670a51cc4393628e404cb070d0d0430c60dc4b4d72464ed3322a54c2550951c438730a61ad730a514129a5449b0239365853321a0959150ce4d88e9f84aa420ca51895a4624265abe09d26c849210b22952509fa56534808712da4d49092547cd9)
(k 9 28 0x4cc8e93127a55ca889914f18b2644d4691269f8958a240428e9f99620e4e80d274a565b84d4d90fe4585c8d913a284cb93d2ba0dd0911514f1fcc113327e52828e3f8b726a13a519690628a8d914a5744d03fa6247430875131424a090110a2552b22c1096924a5749e8b712665c5a4cb13627e5a89fa660dc6d04599f2662025ba56364c58cb0339b24748089314e56c9e9072d497a5a13b2e49293527a11a5b8a106e1165292f26614265829a42916294d914f2d44ac508cb1826246ca7e23a23a5c86112a2846c84d06323a1f44198105ca7e8a86112a2d46c85a8ce9584595135c24453d1d32c5284996e40a421824744d5630b9494494d9163584ad95d0b90be2c29f85c86e27e269811ae9684d46ca66a78cb8b70b92ca9f8553022842d49f9022ea9a86524a6b45852d17516453c950a34bcaea621721725953f1312d4c2840a0e20e9294f23aac8969ad16a25492831ab257c3a84ac814fc2651d54425414299996244a50990870de25c6b91d2e64942b87f2e44a8a51b22dc8b09693f2e43499512a2844589f9b22dc609254850d)))
(br 142
(br 101
(k 8 22 0xe926a35c9690723e07f2a421cd104658c9aa8e41c399552a228cd19832e23184f23ebd89aa6240455c278d18c686850c634841a43448d14a4547b87514e2b4428688338a54848a9222424a8504d13944844350112a5947b87518240872849cd12a4408ad27a25410254a421d551068a429a80ea239a24c8398830c6242388953a5670728c647d0914e728a928a4cc3f8729ee154a892d18247c8395515a1c41fc14a8490e41cd10994c43450d0a79d2126488d12a256455ca92f635c83a4212e424908a7405530c6ac8a50fe25c4288d2662124c813c99212a085689a22a98835a4206b14a14c9297d424610be212b09070a519424456a025a417480925132424a909929cc7)
(k 9 30 0xd12824d43440e65ca2a194d112e5a4548552aa5147285ca420b26389a09a8089a96a202264a506b2552d07f202848358b9234424a71ee0b94b4750394458a90b225c5385c95a28a4c89a4052d0da244469093040ea47c8087134431d6912e0712dc47c831ee494a914e18c4882a4833045a88093d2823044b8369092644895a1a2276ba9452d229cb28f71ca65c96972096a56304409254244ad0122a2e4b89352864cc729215646904ac908d24a87f0e2554728a913620c5c9d24344ec25453cd1424c097b28e594728848459d2468a513b2441a25b89714e424990955a408b2b4529753a5451212a416eb98631ae25c539532be294c089120259533121434344b5068a864252d05b9d25145a8912627b8116395212dca886d1212a42642dd0915213cc59330b754c5857b3443450d0692445aaae25a4d51f1411364b44693120248426c408a73a434471091a824c49d92d1a2484a90991524584095a1a28491f304930e9060a763189193327618cbd92728a41c9ea42404b39310bcaae4c50d16e1ca3a48487289a22c4c863262405970585574852d0244812b224d211d24049daaa20254474aca202424968e52548f84853b32e4b48f81d53b504b293d1215444855512d2644853108112e3944c93d42451408b544811d215c4b8a727a9095a0a322c9096e1224a865c81116808319214352b0e92121827293304595a90b0204592d484ad2942e4368b7126604248a50ce2647b96a31c85))
(br 82
(k 9 28 0x1570f64bcd10d11554ac918750d1364ad12b1425953104c936274b08a095a14d3646114e1c44088f89f8a72ba5692732c48c569270b25081fc3aa567298e0e21b295a4a8487287f2a41fc7489d14e394188a3262214b7050a567b8912665149a83a44512e634bc88b0725544a8c70438c2688810b20e90d25046395a20c998cb1a22044255526a6c87292209724c458590c2b482b4d92c2134999073524c44d82694216438ab2022d4d2b44988527a8494126a17c83955102394488711063a87492d1162b4185092aa5387496e1b2548d748424e65865a5a1642a5210909964b44b88b1022544e8d229c928b710a868136868992ca4f46c8a7564b55d4814b46894314e234388a12da6a4c497d27a27eaa89f91f1894b44ad312f623eb389327a09892a6c87f1260ca25a958972b52102b93331ca114e27e48a9a1b2cc8b690928a93850c42451d1f534c712b57ca792f24eb48908a09a20acaf9330d149d790939965489596912e51c0acc292a2042093d25e53c6888316415a2a5452aa1164a9d215a32c938659d24cc1485928e09a9592d1527282689684ea76214a29271a4b709b12a15c3a8a28d212a5084294629c498a693f36449c6395a16e394498a73a5650a90e23a4b50419525f4498851222d4504cb2421650d0568d220c539632665d4aa84d1360a4388c8a8a594345270915041a48114d0692b4a10a115a514b197524e212a08912ca2d4d9050a7a2d428521164485310cb2824c495a1a1ca424e956501)
(br 154
(k 9 28 0x53d3b07524c3a4a14844c93d2ca2747b9272561029684d932b09753022855116a1a4a185925e1b42ea1a132a792b026555196a89430c21a49098532e2849511608320490972266569b21720ea6c86c94258ca39272ea5849e92b13a2444ca8226619c24e3a8450aa2464e87329e6592f0d94b49589312d2dc9d84c94212d2b2868912e44a8b515a6885b826947302344584e5143352614cc895302564a294f504992fa4345a83455728e6384c8e92e42850707287f2846ca4210d2c64f4958e512a2e4a999927631ca08b528a24c99242a88b082442f32c264b183934e5f42485915a364d113a1a25a86ca1a27e6386c86cb1222c728d730a204498512421a29395916ea08a088b1326443e8e52a2564909721ae5052d1d5150364a349cb98930a79962c62eaa39b254c9d84c9d228e6b8a9a5607f53c9d95328a4fd430c72841a2b1a4e15a344b90e9205152aa24e7b94d25e1ae919214c44ac5b8b9091484979271a20cb3a44d8610cb12231ca0a2a4bc939452567291a02984ac992d45c8a14341289518e6c84510d1743493b2e21646888d0352447295212a8f81b46586912647c468a13325744e891204c898115a4ec7297118e50498854ce948525)
(br 160
(k 9 25 0x8b0cb10a7288d0da0dc2486527a2b4285590a127e18e0822849d893996454e50c72a4990690dc60a1218e6049689306e6b84c82ea1a4884c89198e32cb395d09b082214a695d25a4f4e509a4c4868ea0a112a6384ca2a59cae8931526c8143394a890a55c9d90d264968ad2f22123a84d12d4c48a91f1b22a4b904d863a864cc6253151c39839a462ae2b94f1422629d826d3124d150969caac849ca793b1368a88d2dc991152e448d2f1524ac8f9a216e395010e508d51c5b95727a29cb38f7266514e90a91d22e5250959d20c2728a11b25148a8911a29086084aa022b4988750aa494aa921041875344908d745425a8697215525a284d11ae5742489d28a5344c8950824ac4d9b21064ac998f72627485c8551212dc658c10ca2848aa1225a24e8086ca42424aa952202142848651225543a850d1523e4ac48c8f92b55426c95a1253435ca10ba194d90a14c4554cb11f2aa4c4a6a8a28a549252426389989fa4e4b4a192f212434c084d1095545b9311822b2244569721721163a8ad1822549989128a9081d50d264928569d2428419365849d9271522ca5c89da02849450834bc9984d21a196608564b92762344a88328a644248691d290860893a429288490124e584cb92f24a3a4a115f266104508993dc2dc5c9211823a8848c72ae5442690d2d22444c86389949ca28f72664949d1091d220c1a46d1324cc8089724c2e41a4c14541472e4c10925648a89924e494535014b4284349010a11364994d13a32cd139481)
(k 9 34 0x954b40ad48d59544978868c0a2a24c9192f29e6c84aa3e0ad5649d8a116a1745b89325e164c088123e53c9ea6221a269325f492884a420ae2dd0112130425a869211b25c82a6a68f722a27480853d4d2664993f0ea242348b6afa59448481212134429ca2424a890a7a5149891f3a413635c419513643e85923e29c3492d0d61d44a89127a22a748509ca5355910918c2dc4d15918e48ca291f10a435311312d44545950d0c229c3686923e5c8269824c86ca425f480a561b21615652d0ad3a4209070a14f44352f09547c988869723058910d2a42122846cab210d514368acaaa9582b499a2a534508b50823948398e18e0714245389d0b21845b8a14ac2094320e604498e54b49784351525e5145093f4c49e8b918259420e9088b1722849f9751015146c86d12a5947b874a7a31c55515080a9a554b2a12468a95c408b1325b84d98e25ed485cc8d32c47d992f251cb48b9534cf8ad109364ae9892e24b44acb1a1a24e988394992043285516a454d1))))))
(br 101
(br 107
(k 9 24 0x1290568954d5152a64745a8a51470b51b24cc4a51531cb794f2be42511109222408254a4a1254849cc7093a7a3584393e13ca78b193312650c6c94525a9a9533064244255910280826a294a94ccc19432ba48c929114bc25e549ee29225e4cca6a025048e899a525445cd590b517f54c5449aa521d4ac885584ad95725e4b4469b21b29886d28e2b2b99413dc4a90708716a8891543442425e54a66294c9852ac65342ce584b49524d4c795316a202ac8ad18e948a0a1a133286979354b44252309ea522d45694d2829284792a14a7b8bd859d3335618c4f8c70e6564a192d24e94a3a16a294871412848a9ca044a0224c438f712a25ca50890a55641121ac4f90a1841a44494f2b257c9515f2f6a28154892625287b90228649d092a28e89383dca52a28e94512f4252913d2a29a84755f24e4bcd789126a54484a025482e90114a0ba3089125e21c2b8a724a534b50812523982e89114a454ad10920225a529b229e36453c67126284a88a890227c9690944521)
(br 132
(br 114
(k 7 25 0xa4840a7a20cb194a2a44e92f12f1fc2046d49cc18acaa63a4b494314928ca28930a090e54c9392f2f64ec9eaae25c04092267cc187d25e5394f2ae214808a085525e4f48701d25c9394a908c18995c428c1ac978a35dc65c9e9612fe5bc565770d6638bba9e18e938cb95294893929454225250c709e9121ac4b9431269d92924e14a918ab9d22041cd4f24a2a42a4a18a712e28c9f16314abd8a793d2651d)
(k 9 23 0x27e518bba3a1a4b88e925e14a474f728a27e4b95221c56827c6312f20441a5223e47495053a52a68b189f30e3dd530e61122aa474911065c4a888511d0a549c4754f2a454cd195355c9385f12e3dd410ca12215a4494a2aa1c92520412e2e88127c1125292731e564379711262a5010813644746c90127a1543e8bd9412a4c115512315a305274a4694ca92512227ca148411549c5393d4a47509110624c3e8539023a4b895312a55c8e8570e62947b9320a727627658d8713153c9293e27e41853a3a5bc27d2f23e88821d43294508e618c9f9232f649c35839ac62744c84747d15506a1228e94a2844e9461464ec28c91a424a4b79970c654d8304ec9f89128c9091d22433a3e11d15228c891b22745089125423ea2896a922b611d55d492e265c48d532de4a4afa824c454c8f8330ce4b42546b22a4a53f12923a60c2b96f33e1ac3395f13e49c91a422983a88e8a906e2c63195124450c4c9575549f85292119c4750113f27c574a4a4e9e824aa494a2aa88880a42264a9817a46b98c594a909bb35a544cf99111f60cab9711570a547c57d4327ea089d91f5d44b454d292ae1025d44aa3e5455913113b2864fd411d41952522a13f254990a189daae529593665f41cd1f30658c298431468e83c5592ea2e69089949c21ca99312864fc538990fe485232b4c7031d2921c4852723e2cabf9572ea24406747c2753f2f618c0cd272945fc69131594244569260ce919515342aa9e8aa15a2445492a252408938d90ae1ec549290ea055121244518a92944f98e12240849aae54415252a5aac97122a13e27630e8f98e48c8a92d1531534eca48a1a4624224c3b55c57c6713b53c48caca4e23e24ea4af68e84ec2051d246638a327e0fe4f92d0a320c31d2144450c21d294bcd1))
(br 82
(k 9 27 0x91142d9a8a2a94112e6341557f2ba7483998e185210ea51c6c91f2621a7514be84c8a90ca584448a14a457c2a53f4ec28c59ca7a429987292126a28d2f02f92e31d1f14551c0a14a49a98e3648740408928c638b08922d44c9071423652916718e146418e50e9224ab88094e202488ad20e90856a621014843088918e41ca920410e1b25192131d1125a90a7e2b458c9110619cbd90e65cbb81307615c318a926609da5a88a8e31cab9073444bc9089928e55c4853328a24225ce915a112484a490715a47ca28d14b45492a0e939488a4627613b12a204e51425645697f152909472627b82a490a021d456511147344949074342022a42b88f040a423dca74cc6885313a36497887031c8713a1ca9f83325e4cd011ee1012426385f2844c8909b2398688810893642b88715a2a49089528c2b22d4b28a12fa394868f712a1469481358c830869a291a4e0d931c2b29992d2a4908ad24e92829c7b8930ea4d49125258c4c94914f27a2241588d0e634419c1314328c4c8748f72f63189e92e72848a4e1a23952d090863344b393324e5144b8a71ee5a85aa1a1a230e5d444953485010d38418aa20498a424a4b18449ca126198951291267b8318688de518254673a40c67b8972c6a99521ca25293888a4225c5693128a29c19d010d14b4224850999121bca931d1d)
(br 142
(br 123
(k 7 24 0x28a7493b53ca890724e4343895522a4b43a54915318c49c9d8a922a5344ed4525a90892a8e1b43a5310a7929394a693b11e1bc4992d26258453d213c4485351311524a4484c112941c3c53521a5a8548988c64c81aca925414109e11a26863304e50994d48689094f2aa264b0837a6a51c8390d1275249295221a485a31214c4152409750c118c1d5470332644d47112a7492221c21cad)
(br 62
(k 8 27 0x4089a9e24344d5630aa0e22293122a16a1510ce23c949522e854a5a25a22a421e2728408a225428c9894722a134358570ce0a31949f0e6204288930c7254d10d11523488683f9a2888808ea1611a212434a423c4948752024943891122a3948d04905714e448850de14e498429522ae4b90711e6082252120e4f86305a15927d2105d19c2386111e1bc9a8590fe24c989a220480872ad20b214e338811ca5a8408c70d65145396120e23c469821a22a49506520e289110ea4885483f88106b41ca788909f48c948930ea444a31824c84494f11e4044b94d0974a4929312920fe224a91531944ec9f13247c4a9d224624c24cd114620c4288d13e31c87)
(k 9 32 0xb52243c42f6908b1a865c455559224339a210699890a8a312788ba434455350d124c98842a020d11249896a0c122511244224344910a4244154418689ca1cc2192d24a448850da4344f82e9821c40c8a22923945aad218e9484482d4a3344a288521a27c2aa4492a4cc908c120415419c1ac4a88f0dc54cb3aae1120cc9198e494485071214c4505011742048393112e484498511e2519521121249090d12a31c4f88a01749f242549224680ba1c43789e9e25492110e19c912620a49691506a494608450c11d420c2443586f2244b83d0911349a86708610e3f8570c229c1a9250ca1143687112430454a0209e39847cc721a888489024a45f01aca911a5343882ea9a59cc491f2625543885516a6894510a2a423d4f22aac8a70d12249282e82ea9e524838550da23cc11070ca2a4cb887112234512224889508a4a43a8b211218e438671a2242948430c71a251d2d1290ce808409824d4ad0608379a29083994315914c4188f1744845106624c3a8a4868a7a484b989712629c32890a0e24231c890890e51594f4d128aa08d622a5a5310950c1174670c70c14551113d1a25687882a89f2a66145d54312619cd115a0ceb494511e20c870911828085aa5209718e9e867202494a90863485188892e41ca2828e25c471069e9e22b46388894e404990a928e54c2a5632f610c519352662044a87323e264e9)))
(k 9 27 0x1824fd11564a197f2ee534b789fabe26a809491353a431cf113d2544092f2a2514545231524944fd1f049a2a28e47c9934423e4f474a6a404a68a92465149989925ea784a9ee484264ad0978a340439451851a8a2ea27a72a6651c4189eac61d44a878a62a095d0d14341455853d05412a78a461a22a2908b50ea1a2988689b24f4a0895112a68a0a4a27a4848390d146132568b51425a44489526236468a2a0584991ac4fa0231c9784bd015641aca28832ba624838ad1425e44795928c19d690672a4202519b21a20aa97a1a1e24bd230510d128d1510d3dc5449524a22a3c49e8aca029084c4f11b231c72961099a5e80851a422025687ba4a40a6a050850a6ab097329e484254ad15931cd91412244859312339448c244434ac92d15a31cc9ace4bca39751ca9a93d28252444846a426885d4518d596553cab95926a9193b0e603a9a23647b98522a5845189d29e5244348d4d4968a897f1ee285290812242049aa822ea59cad58c1221ca4b47b86720eac871112102568e61634d49f28eb99e217d0d94d44290d2ca14c2fe9fab251c51ac60ec9089f0855cc1ccc72ea4bd0121d27)))))
(br 96
(br 92
(br 116
(k 7 20 0x72826c4745d3024d925204e52a21029d90a0d248cef07d1441023bcac929214750812440be5d86515a1d44893b22c5254d1293644548e9252ca4687792947c106474838bb48410a4d9ca0fe278750ef24445837a7612e8f87293b23e5ba562922341e95908a1746c8e508d1d48e89095a2765a89127c1f44294516e3944a5252844943288e883204a9)
(k 9 26 0x534a293f26249c2a450cef1a249488a121a2568b991124a9581a5293944442154d3c44c4444475590423985cc1b902938b991a10c2ec8e88e1574445708114c49c6f0830ec1028e88d13b4a54315249d494cc918d924a4081391a47c13c8313b27e262998ea24e60c4709b2764cc9f88d55c1a4918ae06529c4da2211d1cc1cd2950c4ec4891f0be1145089b286444548de12b204431ac2b2514a794d27654c4ed431423652911d2ec8f85daae2a68889f91a3456704fa665cc9720e1ca1336144f891444ba83aa4a53c15d0d28a0b42288391a49c5cc9d9111a211aa89294741bc2451125c1d48394f28a11444559634444d91044745490a4242f8ef1a227c890e51a429d3b1b22448f8a1042a3a86818ca71222b4a48431062ec4b47f1315144b48906927c2147523e3648111d10a2b81a51d2d427c4744096a0e655cef1a24351105723a4684a5ad15a2ae8e843096a3a7293f08e23a9993125c5d08d09d90a45497a5210a72868a5a48c5091f2dd2114f276544a292725a1d418c9f93123e344889e22568493208d4ec47452529072a528a84f8ea252c7ab20e523c3b0b7144394928fa1253958105a902ab8948e5594394a91153bc23454a1a11d435311153c45049d899953594398e50b70d2159524549ca15284a521ca525230bb12239456ae608150499873256435570971f42a4524e52ce514398a3b4654c28eb1a1a076ab8a9a662429d89d9632ce4cca796521a55d2b47423c2ae90a3a20c1292916e1cc4aca71122347508eab23c4a29312124ec779324284851524a3c4998a9069434454e528427c0a2a288512e4687526256492869364f7))
(br 132
(k 9 22 0x5d0c71812e6a4888aba398a982e8e62983591d50c18e888c605d4a44781a45d6046d02e93e0ca638b70c613f1ad1106d50c5255326c1ac4fd1123a53451439a9247c5255305d20c9108a8c727e5f5492521b456894a8a2223a9160691ac638b71322848e8892a426c930892522340894545d47453491344252286c389b15f65cc199f2f62dca385b90655cef14329255c7795248c62c9591127626d3f06924c1d41d5290934442a89b12268a5e075474215111ad1d1045386715a29a29c850d11542e8d20bb1cc5686b50417642b5a2ae22c8f11d17c474a9053a2231c938932ae3bc6884291a40491049a3a4447d09326c1ec5b4d9171252404bd885176a694114112d4a4b71232768e8a0aae04f55c8f514326a1834a4e2849d85f19326c2ec948a11a2154731291291cc7513b5d44746312919431c42a222ae3325682d202154936144444f44124e16e49cbb4952108d2824a4c2851c3a9854acba8b1a7a2828a94d0854745252514923a4884d92348427eb1a764f87d06c86ca8a958b9a421f4928b1a9a29e54c9fa5213611a399427789188524d490b227c4b89d0e21f49d89318d26c979311de23a9093f2ba0b226c5d93f27648444a821024945d8ca0fe4c8a12a4f7040a3e149474850450d43288d08d5d42a8b19574941a54d04690a28a349de2ae215151452426148aa7e0854744085f1d40bb1943a94915aa084090a4c44892522a6c8909421025049304991f1422345d2a4e9)
(br 77
(k 9 25 0x2620aca4e5c45b94526515129594264931311310b48d25152928eb18b18565154c43197316e4c88d05850d27ad59c72ea514435734cc499573dc204d90565151264a4a18412652d13324e1ee8aa4a24e24e2a4854041e2a19831014cc95a5e09f292949d2089102266948a91b24052728a4fca195325a24d2117527a5943089d2f225c4288125e36478857d21036a420d2a49ca24a74892a0e22a998d10894f49789e9e222a98a8251c4c44543c449a7aac8d929a4c84f4729e22d4a38ad1b24c49294d242968a6a022864bc49d011023dc2043384294327a729d236427c748e52025a85fce50d24ac509311b225ca195320e4bc778c74943a4a19071ca31d1517f26628a3d91528690a529d88384ec6b2a641d5f2ae1de9f8d129e24c4fc29e9997359cab85308624c5ba420d6a38a4a020ce4184f9312669782e92f266b289086393e2c67795312643441a4a888448972a655c54da92148093122a2e8c49a21ca1689391a1444c8938e551c175590531bc2524cc55d4320253c24e3596e112549314ecd987f0de56441a42121121455591020d1565992d2434a39254442b2b9894ac654c8095128a0ba888ab90716e4ec9388f48441c9893b50d490278d150c1993315a4c42095314e2ae40894a1a12159c6b0e541c41ca928e4982529583e9ca12e5490d2ae4084c8890695642144a57d4cca38ba276378b7040a5620e4f9062e651ca48a08999e248567326499ee163394242838959ee4cc2155f14f2dc37a5265c4783948118c4cd470a18a3aa6204999ca1c4930478a986e50464d6739439aae05d0ce429527485b8734b51d)
(k 9 28 0x1a412672a521ca2c8bea922669884913b14f50c939310e64ccb98750de20e498949ee13b5fcb714548c4cc989762869682389355c126429610da4b417d2148955c24c81262126a485ec932d5ad06321a47a42292214114318810632143f87124c4ed2b0b70851022fe49a422345247f24a3c4249167484b41bc8512e908832ca234478949ca3a4928552a422c4692906650c2488f2624541ccb50d62a4d108147c2422924ece51154c4b48895049e8752020ba29c5442d2a0a7614414871145164929612024c4cc90d0e51d24ec98863176434808d242841ab24c48a9472a23dc318a28d11ca448ba2420923496329e10645925262286a8a460e5174e904190a28813c6d23c3e86891a05618d3b524112378632463a8ac81a549484419690ea1167487d1a240a3a115504869420691122d450c539ca5a4a38a1a92266c0890a1a266204e94745dd2507329e4c49290d28291822c868cb9ca4951d2821d2c0a8a0e91128e86b44c463474b3a42404929594ec9f92623a8f8d92440ba5144e8539571de428d11264343e92210a789012ca292948488694ec8f8d91424b499098a02484a097123e3bc49ca0a1a978a09332da16a3e93d09eab22ae51cb38a70d662c6b4c75244688108b1f4c89a93328a85aa1a16a688f125a26422aaca624bd11))))
(br 99
(br 144
(br 82
(k 9 26 0xd120217c4b87f26a276a686706629c5d2c21c45681a4f10890fe2e90d1772ec538b505505f1fcd10a925c988449ae4052d05f27625c49c5342417429a3e091116348e605d3944886102eaa6a48590ce4d4568d710211d1cc569351ae538a49761e28f93313f15347c389352be808309524a84d5570e64fc9884c47347c9190e08908e15c378550f64c44592529a4d43287515a1c4789014b4a30b484891d424732b211619c5d8be27a6b87f0d11044ac9e8a9a7647c9992d27e2686b91d21c1e23490727e5549b4444741f4212344778550ce56422935534999233620923892a09220844a5a34851ac20d2534ac9492527884ac519de18c4d8bb23a48c4ed531ae19c9f848a661362b25541d47792d33e8e8b71364488d0fe29c6b8aa2d44b8919e2888424404951cc2988b0c6104999231463949a8f12b41d42693b23e0cc338959010e20e4f11ca5846b89111f0823c4ad204310a91164b49d8970ce1fc398789011c42a4319360e21984d90e11248855d1d24e1f44d94112e05c2c83310e728549ae039912788d74441c4810731025390aab95b2924aca18372ce4fc256c5abe344948968672925849f9e227ebb935039a3e67d0114512a344d498d2aa212c19351e227e80ab20953c56d08fa022093304911f2b256a620672025644487f57c1cd4526c4c454d012c2212688331460b25692321c09b5bd5305e15a518a6a8618cac92907795710e5691160c999354ec2ea999ae0a324a848ad0aa59c9493528a2a442892ae635c7889b266939b20488be848889ae20228acf92530a4441cd091745b84254319c5353102f8e635c72a760ea10a7784316e0ec6b8660de4c53302e9071cca71452028684589ea120ec6b8e516e4a44498308293819c5d26c1b2218fe0751b2224202398e524e8485f28a2983b2ce3bc9d89b0611273643f8e5112218d7066438ab8729ae4cc9f86ba4e12a3993548ca1)
(k 9 25 0x1231b2554142be9423593e365591462dc319231354545d95523e469710f11365684aa1a1b28081d49b15a0ad1a4449ca364808bb14618c9189120449c8090d2a42763949b20e47d291291b214d0aea29550655d51f0de29a4fcab88150c54cb72464b41a4a924a2523a8aaa92141204a48b70ae5849e89494927a4aca08a7234c0925284129394aa871234d14242665089e8ab93f09554c2553b13e1fcd10c612a5185091a13e3288124a84981109245110a99332fe4945b8ad2864d472a761645492d28a4044091f2d41d413b61c670a722c9682c9ca364a102ea2a25c4886b12a4490d0949424b4889252ae8483aaaa212319010590ce394969292d426a949526b84fd0115a28ca18d922a988194348cf87f10e1ac5d93d2622048512a548731510ce1f45d93524426642854a5a2dc9b29a29c2444495a2764f4ac9494447288b0911528490113b15227628c999154442548895526a5449887f4b42690702e91550c9d93130e5d4b08752664d49114925a3e8af8a9a9208926d11246544b513b2b4525273451d))
(br 158
(k 9 27 0x5d4a3a02ab9872be584438d720e59c9f8729014a44894d26610154d4924e18c9a8689274540a516a51d4328a49c48a7614c9893347425a808ac8264a0931254a50994b509129292c78bea2a2924553511d2d47311d48c690398a713e12a2b44fa8635c6147522a8494515214a7293326a12950caf9332ce4d46b927404839232841841cc8d0820fc388910ca4ccb895122a4d48e94149428c174a29bd27616555cc1b12176928beaea252c78beaaa13268cb994d0a51a5471831465ba120ba31884a624d49184d47c145294a384494654ca189514214a988529ae5348ea0247c9188d24a454850a91125345b8a32460e42287314e1c48a88e92910a4fc692e6136a488d1272c2508b9a021731a457d3b4c42842248d2b41525a57514e564a49350e22849f9072528f92d0a111229c8f93108f8ea9d89a92a4c8ba8690992842854d424f101cc50a56062aa868a762346b94713284933109544428910c626622a4cd3b2d419d230d128c2666b8761631ae2348391f28eac88b14d4242688509b212338a74743453f0ac8d11242c9810950c45193524a4740fe44827e18912ac8aa2c63084a8a32442557507327e3381887648c6b8852665289d0992b24a43f89d07648c9986b1469888ea0204fca5164892665c44d8529422d4294d125214ab38a38ce2125d9510a12126b9011093c448d074b511)
(br 81
(k 9 35 0x10e4485711a7885688e15a9d88e8be2549a89911f3441de214a53940873c45490d224611272763a86b13a0ad294d90f124447448a2a16512958c5954149ca297b30e5dcaa96f286535011011e2244a10968b1a7647caf94a88857ca51762c656c5555711a4a44095f0e26c85690e0bc359010910fc548729272be5147782f1761aca10a128a3e850a868485489110a1c45686c896856945365010754ec2251d1221b2548550d927413480a521770c62b4f11223642f0d94fc344e524a2028683646f2144342ae44a3a4fc929de5286c8851023589683d8a91b210c368752243890e1a206b0be25a688614749f90124a548449321226c87e11a21ca10d904ccd911d3c4a52244e87113e404a89150d62851159c9882b4495294749884492a2ae134d10bb284234969b21b23c4751274ec4c9111ca2925142851122a10e948888ea12a24472b064042da9f8bb2220bd4103f4743643645f1224c8234731ca4549686f0732044391d24a5684c8a12a50905317623e2dc3a9293321c468941132404b492521a21c999272ba4b4428969ca2a48912d1761d4424f12542ba8886f082584999491a228a809310752b49a888a5a4a4615251e224a268a90d1204d9094a5a214689091f4a5564a3943404b09592663bca69492ba1cca88ad27e1b41528090a1544a86b0a51d42148d13a3944750d0874549282647d15a21d35054912a084292526a5049111d10a47c7294924a9d83e8f10f1244728731324948a8ad0725244687e056a023c4a54c416478895444056ac651d1f11f3443f1320e6528295632ec2547512b0da1c435af629aad97f2ee1410c55f24e50d0909110e0954251115a132524504a391f2865252d12d34423e84a9a112a2847d2b2ce80842a7e4d444533084a569881d52d2027888f87328a4cc2443988d0ca404429472ca4fc9a9334acad109494a51091ac2647136575)
(br 49
(k 0 0 0x0)
(br 74
(br 186
(k 9 29 0x25a8e93127e43414a275110de35c3da22454a893b2926c83691a1ae448a90a55147281229886e86834a3a202aa8bb2869893b0260fc9a9511762d44e8a925a1364488a9224043890713e688688fa9982d53b23a788a286895514a95868a2a534af8ef2628484ad4729a3c48a90111d4d4bb888a9257c8395b052a8e41cab8592ee2243e93507e2222251d4cc0ea358874fc2dc2eca50ea0ea6c90d07ea18a61362222990a0d225c888aa90e3644293f47c40527033a224741b2969311aea689d26a434364f122a4fc938529274cc728294f11f43648495222242a461151112aa2b44888d3447885d2025149b24613128a958d3a3e4fc4c44b49f9314ac889e214d4c4d111148ca50a521c4c44687e1f47282a2888a287d2a25cd57292959312b6089564348ae9630d255ca88974445d8a495363c1fa3e276c991515750cbb89587d57c294295b51ca23e33a46848808a51ca1731a42a93115a789232661f4468aca2a5452721a091444b51310da59ca4907286084868590c24cc348e522a4049394126a0dc489ae22213b425631e214a9182ea8a4c43453326a112b487d202212344809793124d4989694b41a4b50750d22b41f93214aa1a3a1e22b4851cc0529e221d671224fcac88d22a4346b92726227e35c59cb54447307315a4744ca122745484ed091365dc7795f2822749a95111d59c9f94712d4c493815344275830691f42ec59c809a22746b88a9b25549f9510688fa545310d129a8490d50c2448886d26267c9a89d21a2d48e93f24e454548f148c424808531221a2425110712224046b94a2769f90d19f13698839a4e2228a8688a50bb1a41a4a722a1aca1a3a13a3eb6a0b54444c90a052a3a1472949fa9249c8a8b521a2746939423)
(br 172
(k 9 29 0x2762124549f9b20989a2294788914448386349b10762c262afac60869fa562629d8a6a4e262a889d9ca23a4489fa2a9986c8a508c51499aaa0d110ca10b523a4291f068a224b48f8a115240454c5285722a2842847529a84888933202454d91851ca454a19830d671caf8c591d4cc1251f11f266ab9075044753512d0d955c83a8a20e938a6089049444a69431328493314949ca293521a4c4444f12a235c1224389f2848a88896a2a442888814d1119c54885111244989330a53c49393513f4348a9b223a504998e526a4c46b9151e2214ad1111a283a461360dc2642a8892123944b94a538a48f10ad31e0fd1f2621e28891509fa225a82b43f5543c52d069091202222424c494911a1742aa562b4a505717c1c8c589b2665243685522a4348911535c358410e26c85690a26d114ac5688d2a21b4a290d0e217447d010a52121c49685d2ee339b216408e5290d0da454808d215a8e89f05f0fc202266af9b26b82c8f122a1b4a71ca2d4364850fa4c8538154d914c428710d61048a84fd094446b94207522252a0e1324b42251d29a27e8882252d4ec6949112d4d424478a620d25a89684ca3a729a23984c4cf9163646b93313e1022821a28891d4249a9772ce2125bcc793f23e5295710a14a3e9071090d9284d71cc0a6a695726641d2709f96720e49c4455710a2928e91f04748c11c3f10913c2b4d71cc5cc9f0760988715210e0e614c4448b1523486888a2144446d08b0391cc388ba14a3e84388b4d42b42b8d7234224a705327c2308491102491225647c53294438e635c8a8788da2d447ca90d12222c66c8a112b35c4391522c475070d911a204688f123a47cad10cbb)
(k 7 16 0xcc8a928a5a43453b1b25449f90149c8692d23a1e2a1834a8a41d3312b5341bc295011a226ca88462665084890a1b21a295a221b204340533222214d723e0a4a4e4ed2d2a65f4b894d09fa5688893a0224e8f8b998b36664cb6896aa65dca19454542a68a84b4d11e22644888b1a4a88b1a3e2b42d4854744445694323a2ec5090135c73)))
(k 9 28 0xad4a4345491271e24948a93b3648e8892221bc529531731d49494928a4542b871115282359422524284091222c4b8409222525a85084612288814d093bc47c44a3a15a6b84246892d22a25a5a92926a2129f8a617c9daa609f1ae508789092b48e9531124688495223ec182b5091221121349a9310ad1a51d0ad35c4748522223a4247d0488ea4d4728a911623e4088d07510c448568fe5089887524e2226b8e69182242845f082344568d748c3a86706e49c394789091522ec48cd90f123a56886076429011111092849888520222c2fe112939421c4778e61228e8d707520249c778591ca4d4988d723a494ad0751f4530a11b24d93b2941ac4691114a0d62144888b0735ec3f90d2845483b0be26c3356423a2954528e27492901043152274508d9157294d988ea8e494869014b4a893f10a2441ccd707522a2a4928a0a8e2d4ab9351290d92be9294109a4c49a8a916a434a5197214b388493f1e24d49290d129405450afa120e6468b514a4c4a390135c2151d56543))))))
(br 104
(br 92
(k 9 28 0x44425e93a6a4acd90a1a7e48ca994115a4acaa9072662dd2922a39467421d1114a3949994329a58421cf115a2b24c897aea4552d021a2a1069f9b2438550622445480c29f88b21c2a8a91a42b8632464cc729510a194125651c39933365591152ea4cc959413c4838b753c0da438652562b4888912ea2dc9992d22a9883951536253c939312460fe788269525ec444b51228e852959115152349812a25d49f9112d2234998369e20c46c891132a486ca1203996a0e63c49f927364871520734b55926618c489094ec5640ba7286d2c22b45a8d94b451d4f0d94c409a528e53c4595091091351ca4a42a96516a4bcba93327e2444d5241747289111e4fc84a762c23645688f16e474195c94540d6418a52764d49988116a1024f84190e0be1ac389352524c48a89f0ca6c90706c93e26852881164454ba92d2125d80fd0909a065204d917511043a1a124979612924ec2f85715a504988f10ca424450529e24449928c1e21d4a88a91225545aa3a17d544938268d61553512d4bc888438d225aa9896a7e12b444d90a94a45940b25194a8481464c89a2049490911e364468752a61a4888c68f82ce788ad2464bcb69410b54a4a48a6a7641c9590e454188b388b20e1ad1112b1544353121207514a22c2690ebb82b26c9e241cd0827e6ca9e67c4d9354449d89115a11626d152a222284aae4747285495904d1573642c8e52949891f4b44d45a843a220de8a8378aa4b4568449493941162b889294534308650e22a4a088b2fa0fe529752c24549a93b0ea0a421c6b15a0da889334744b5311a44cc4d4e51093641a51521a0ba8ea4e1062221d51d15a394a889b2dd21)
(br 77
(k 7 24 0x5d1d43d86327a4b48088f13e22a98896a2255c4c54729a07290e9d87f0c651c8691129448497a661cc0ba2dca48d24342952d22a9382943aa4e24c8889988713a10e9e84f22251c39a7624e86895a5e9a85b93b25414909e2e89505d2dc108350923486d1292b455c750e25d41a5112a204f21c4a94d0a2184728630e61fca88a511e4483f8932a51d2d449c4a92f24450909)
(br 93
(k 8 27 0x18b1350ea1044d45d12a4bc4d5212ca6c886a9a4f48f88a8939b228c9e89d152988939421024989aa5a1521a47d22223e1ca9096725a564c3890ade2c6939752543a9330fe3c44b4a912d47c6911109503a1d4788711a4298630de23c4587f2662a489034823a221fca889f21c731212625d4ac9010ea47ca88890c45183947d1344548f92212a16e438710e517c1a48b0ce5441488d0892444b4a493109a4f4a884504a2d4b086511a5483ea661cc9312d2b51d02a52721c56843a3e4cc474a30be10e3983117f36421d3113a2848892f4a44542dca308894643969020cb728c9504392d2aa524a192b2ee49c399b509228c950ca25e949b225a2de8897d1492224683d142564948509493944a4d91529084a8690ea2049f93125e2848a8d924509)
(k 9 26 0x23a28c438be3f93b22a4c48485707d22c9186d1111d4408349331ac2a63941a5091524bc54c3b1fc7786d0ea1ac4088720c07b1165190d0f1484978848129068894a1ac0a920c4d21c47c8891a1b43a915224474358890fc20c11d1a5090aa0f41b4871465449687d22c338a910939429a4b52123e0d252a024a8a680ca459012220f49547414c75252164418891021fc9992609188f1125249d92d1469390e0830ce2e9262921d51109a10623c21d111121c4118888a90c623c444d90b23953b0894740c24786724ca5127091afe1848314651c9792b0c6939331122548a9b20ea888932624083a92306b04925420c4a8530ce1ca4990e0e23aa3a10e88858d1d0ea4492f093294692d4146548e50519521467894a4549909d8d23641c44484394a2548e88e8d693834a6214a524989152664fd110831fc3e8931cc4a4ab9332924f48f92d2024448a8950e24e8348931124544849592f2023c4ac9752c64cc9f9275242947111d4ec21c4d1351d44f88f24420c21c908fe394234a914a4ec4c9332842522048e9570861b48f8930932dc50810d1d23e49c398fe4389991a0871fca50bd8fe9789508e9264889d146264ad))))
(br 136
(k 9 34 0x25e4aa564b49e850a6a5d4439761ac80835c8493f2543a4892ae1cc439b226c9d91d02c92e4b4b393b02b9d24592310613c0e93bca309e54ccf89b2ce20d472b212e40857c8125a26c4489710a438a38da1166b8b993527653d2f2e42124f4bb26a59cba86b2022e5490d92ce4bc5193f20e19c2e54f0fa3a44fca523a4049d93d1362dc4896a14712ea789a92b22cac89325a294418671027883649e92f1124fc8e97699810e204c590955c4b821ca312e1b491aaa18c9d8439233bc99972187246aa86525659c9990626c3384ac0ca23a9daa61f48b15f3bc2e86b12b0ba91845a5a0a69a8779234bc48c832665c8930630a11223993529e23c4b49310648c23cb52665d85d8ce2be4bca995b1b220c919292ba49422cb729a4f449a126b81ae958969422dc9a899a7a1ae4485320e5d91f27e26c9d91d2552104a52f35c4a93214111655cba94f292292369351b21b2a385d87f14e1ac5289b4cc4ad6312d25625ca31352667889596326a554745474fcb90ce1165b90107d266564a389b10e58c9a8a31e22b29f9011261a4339221724c84fc5a9b24cc5b8814c450499a3a16e364951428682762d4929350ba20c979ae58c244484969b243890a6612278858d9d26a53d3f0871fc0735cd2f2a61b24584386b4fc1cc7f13f58c9714f2624949689f8ea22ca31750e61f436899a761a4b689d916908488d66b98725a3c48a8970fe4fcb19312b228c5509092221ca712f24a35c4855522a8488a92d41c10e449765c8a39361211025c86b11e20c928671122145a9d21225093d12a4f89d)
(br 107
(br 92
(k 9 30 0x968214e516a294999351524352f2ae4ec454692ea22a524a99332ea2345292b36442477a620da8e81166c8b510a8a891a1a41c5097b122102a295724a4bc938e5266ac84284389697612d104ab91623c2789f0da1cc4b5350692d44b83194e2523582ec398430c642902244e50a713b1a43f1522620e553471491aae256ac9532aa4c52d0892042944b92d1061cc388349592821c45b9120b71a48b04f2a425c8114f63423d1514f16a5ec3785d0d26844b8a911e2ec9185d9ca4390a0439021c45b89715242aa225a3946b474097294458830aa0fc488730da3bcb8895823a664bc810e5455572528685b8692945b9ab27653c439233bc4b89f06929c5a8911524c4928279020fca888e8d614a2a84ac5d4a41a46dca5256634b49512a64952d0855d54913525214f2144594a2a42e9421574549a88915a1ac9185d2ea294969b2054a3a6d4811420bad09290a98aaa86a086d32a5d4d90852dcb892d24a84a4210a0dc4880ba54c854848a96717d0d29d8710a251ca88751515944c491a5a2ce51cb290d10299a3a0ea02ea42a4899a5a454b18a4a46349454a450495847a662447784091610a97899a7663d5708b14120454a120252148d1211494ac9292d0855644352926648c549b224a1de8a94206f22c23cb512255c9d8a11ca4c8215212464cc5a8710972a47788110d59425a8e899aca51441a6221a9284392355c508d9294f7)
(k 9 30 0x274424890848811041392b0ba2524682e88ea7a2a290824d1d1ac469120d24e9520a94a4394a52841128495a21a1065493225e2a4298979010ea454729422123d8a70d61ca9192113c48413ca914e1b4468931321265688713a45811a49865093266435972a44e8811552645092a202046a82848a4a9a4948a96510928241c8a96124a5a4252664d496875284394a5004c24861252728712948a8455291b40890c24a4c486712621ce52954908094a4a840a1a1d4505094842151d05251d48497901091a8a48caf88328a2947b92748483a3a584988b9a662022488d24aa08a4a6a21295834a52262404949272a2494438f70dab289989e1772a65649a93d4842c290a52544989992021b52d10902ea6a948e5284a902551d0d24bc999b14b42a4f70a55849e99906914a5fd750922049288e90a1269a89e889394a88448ea1cc8a94d55c5048a90d0a494a27501244244484a110e2549693126a294485292ca5689088aa521b49a9752ce2da43869122142454951214044b49a965282528a988b2a44bd0d364bb15902a4852ecb89350b71a5212ca2b49287510112a6c89f1013942ed29121454a6840932244b5))
(br 76
(k 0 0 0x0)
(br 134
(k 8 24 0x28e48d2b13f12355c5496713625c99a6a484428564f710e4092d0874544bd3124a12121c7b92f11525e9f89984da7e4848a93e2ec96a520ba4497219c28e7b85c90a2529091524a4d42524094527e48d51292644789312424bca39722244694617229e918a6ac65ccb092507318353c44946ac82852913e26cb990e1942e49a92f2663dc6d49c1043dd2b1271364b4929310ae4ac26c439010da205350ce25c7508f2a427c94894a56348204b95cc3289a84f90e5349589b1521a43588509f3dc1729aa6219c830b9514498892d44a89d)
(k 9 31 0x10121228a1d284819c39a4214c5089aa4e12419d2b1274243c4551464a94a063425470a526a3c491053ce94249a88f102454ef08724e9486d04994701e08c4494a12a4248722c4f85296a05f1062544fc90a4e5dcae84aa6a529290e22844784392251c9295212b24e3bc17c9392110e152ac9b911f10e7492a28e5094a4a531025440a5a54466c8b24a2444688f5148aaae13f15a0c4a99092ea224a4a2a3c44a42148f93b2821768a90210e78a4213e25c4391a04d4471369f9672aa2d451c5527d2f039a2a1e29094d086214198410ba3480ec8712e528848a5043a2a4b54708d2762d49f17617678859d4129a0874d52114748c45529087102528ea77805690e20c40a8290aae22aa3828252a4213c4f9e204689f3c437881484989511124b4abab211a4b84385183506d1220ccab8972b490a2a1048fa6a15a15ccb98914a104519232fe53415a43aee20d2922c4a44a4aaa7e4cc554504b89292da53c750ba1a49994911a90890a620ad295593dc424ab84584248b3dc4b85906e52877aca1b44f820c969ee55cb885f0e2484811554a427d2722a12d28c77a6a95826c9394a51cba9510da2427b85d25e59c349592829281bc349ee13c5192f0d61b43885d0892ec4b89113e5485d49fa6a3c44d8ba8f136e2842ba2a9a9472f61549d9de3dcb7955129504b494d0b51de2144b949544ab84fa8a25297894a3e2944550910914929a08322d4511a5d4f726251c8a8a4a6a2627888aaae9584f909494998929522524d4528568b7a524584f14f204318250a525c4bca6a5620c5d88a8b508b12e9490927c48c5bc731464cc41a820a19760e44693b0de174db89b2fe204a890e20caa845a560767b82513b27d670f728a5489195327625c958c290e4cc2ed4312b15a7b8a955d213a4b9))))))))))
(br 148
(br 107
(k 9 31 0x998d204098a1d4c11522942a4178fe908ad10d14a4483489a2740ae2a4c10608c52625443e93ea48652aa2b44e9262b245456aca0b64393d13213b484a696310e50cb2a02202a28b382a4e509f4352d2622b4434990d4a1a409253462de29e1044d92518a4f8b50ba0ec0c15bca5a66076548d221c4cc99262a48484691320f68089e14f1a4b90a910148492a7697898a5a624c09652b24f4aea0244cc39231a658ca888b2a61894bc9d9ca1334bc4cc498d324644c9e95264cc396312d52c98ac22caa6899a4a2b439480a3a454771690c397d3052125a1dc4689911644c9ea22266055205151a64bcb196527a4b41d4529632ca8091313a514a59252840a96044ed114844e89928a52c86a6a1524844ea120834b4459152964248e8a5a1a0808e54845a90664c16a349a6544c696328a152242b08ee2854906922a3049793129a5045693d28a42490850a02898a48c1a9e62c898285212265645552f149594cf86b15ab39634cc4cc8e963142454bf89b0d69da4e1524ec4585f0d61ecc7987099a22909932d629e14c4585f2d664c3d86b30eb288aa921364cd4327a48cb1a5622a474968b526a404848a98b095d33a2b4c29cb53c4ed151062a6a68a8a6a5544d52714d212959451014b5210c12422a44989d2b62842a50126a9e82054952c484a4a5e4cc20c24d4f24a5244850124e106b18929a64245c8a78b6242969831252b29983b8834bc25e29a5672a1e2ca27425a9994f1415141a5210bb1244354926224a87887aa21264c49d2125485286524a274791090ea154b794b0f229490887a763144e8a4a1a409150bb22a152b286d0f64aca493b2464cc3c94222a22c97a221691a48885b13229c5492f14243c999722a620ca28810b6a5a4950d12145420d1112148c45488a2613644d3b304ef)
(br 105
(k 9 24 0x5092b2765944c827cd10f24289da2a494404909ca142454729e21e23949896523a584968d124a54842853a929388ea764ac418892a43285251d2d44b842a26534928e913b3c44ec2494d24a4844b89342422a3b92121a3dc989132f624eb38408a91e225c4c99707ca5953276494a10a12564945393a15b0991125247898b1a2b3a4e534cf93b2a6474879974b42a4508834bc870d12264848a8b52924d486a2221c4f8970bb424879425849990f2263f8591464ad2116a0ae4286113a09d3a49d8a725a524e503d9420831e25093b1ca28c4293e14e2845913a3c85384ed0f485110a79d215a9d93113b5843088fa2210e9589d24a4249688522c52c3482b90a1341d85d12154c4aca110e1944e8909d25245a8f12241ca458729024c8328e51ee4ec2686113a11254cf12a41424b58d1ca22c8e8891415550d1630f71272b52d21e4ac3a94927647c3c52f0f12a45a820c7f3945251d21a25e21221d0f4441243084396a4341fce51e2116938a914cd1294514ac8a79ee10f4444452d08b22a34895942256444968a125c22c3c95a12b5551f069095210e92222c84c4999114ac9691d43413b2c645a5643c8f90929a17ca593325e4b56f07b9492c643c89941266285152964bc9391f2124b4608a22562aa9096723e23e9292f29e4d429d0d112274a914126a4c49594921e4ec8891f25e212a6834a4256446851a1a2a444ca491f474d10d3ade2de2125bd4f47c4299714f61453d6115243447420c51a9e2b425c5359453c1ad615242055915948422c328ad4b42641aca323e4243092115a2a4d1394b9)
(br 104
(br 92
(k 8 22 0x2b29691d21252c3a83f8aa0750ca444993049d8728778ea9088710f31c4248d0e50e522c889492940fe4c4a52261ac8796308342443d1508b2244690a2425944ad0911a474ad0e518444cb485d10e43c2993325e184849211b427c44c8511a1b443852a5e3d83a89d9ee49c959531065249992f0a1a2a08c3d84f24e0ea2b53325e4ac1d4832148789990d2860a68998e2121ad110690832264288aa2221c529124d88e822c691fc9782d2a2554468512124ec308a51125489a92347c4b41ace521e4744ac4b48e9ca4c851055424454b28f70aa4d53b05522a8881347f26a4c47791d2922924b431294908a90570e51ac8e84f8831fc3294906b2a49a83fa422e8aa89914a07a8e842a565941749f22443c214e51271fc9a92147ca3)
(br 82
(k 9 27 0x5110c5a85b2ca3aa264290921e1421c82ba562d42c8651021ee868869ca2ca8091d11348417549033444830b50aa39421a7b9212143292d2222048f8ce106438208908e52121741fc711d42845711f25a194591de0fe408508663d8284f127a524ad86f10e50c89826c508873c4b50ae2b4408650fe30854c9596f2ce53c7f2d25248888510621221c9387b3944f50f06125a44c4291f22250d210969062d2899ee29e9191602ba122e911012434328b503f876164870b50ba298429361654b48e989189554554f7085094ae83b96a788812244244d83c48f9162d47290910e3a8899121de39493ab623e19987089a3e5bc998fe2668798e2ba2149891d2761742a8174969123d83f8c20eea488992f47c2d83da02548202429e24cc86880a4247c22480841b3e96814d0142428684a5627a2021852d262978ef13324e2d43bcf11091549092b2628e8ae9492b24f42a91d15d2a4888b51274849787d2624ac52c1dc63aba185091de4cd0f0268aa1241dc8507710a25a419492622d45708922c3793e12b0c24287f07a26c1653b3dc2762b91d3940a415cf716ca3)
(k 9 23 0x2d8a121e31c1a86d304b888113d1756523a1542867ba2a22a4849790f4b472850a3e0b2a7a4c4b895d3c4a92763895222c44a3a1443a96107294652c9a93221428c42a2a13253c931594c459d2f0993dc25a5493122a3949087529a8687289921a4685a9152ca60909063a124b44f8bb21e2a49090d10a4d45a91f292508fa10650c3d89309928c1523894d1ee5a86391a1e224c24d1516a5683590a0a32d44c84c8924843486126a154264cc9412a44684587895a2648544c22c264a311f24c4753b10a4bc468ad394121474f11d42b42d451a4e24ca103b94d1121a4f118e22a50875424870508fa12b21e524a1594484b52664544f4ad96927622cb79592964cc9a8b54c44c955444304938214c122a43c4ed592a222a9884ca3a132458608e5202225692042e24094621e848454419025249995125a594176408da094338310c23049a9424845a83491d25a14c338439132645091106b28c2648e91213b1d4c494d1ca444979010754744496a142444848ad2ec4b47291d0d20d25aa920811f41a4a10da40428840932154474893044904126628ca593123a42444d3b0a343c14687a2208794251a5625a264b390923ab784393d24240498aa650cc715514f1ee9989d92620c59d632a6146b593d1412624cc9e9270aa4bd1315313b59d430a1a760ea50a122762847712713b286155132de10250ca5a124bc90a5a26250c4c49e8772d62d89347423ab29432b210ab692f2aa2ca8493126aa6824c8088d1a49a8e517631c459432d628c1823490a11a2894d115205493c49b)))
(br 98
(br 92
(k 8 29 0x29e25c25ca291510e2049686b2843c88912b1128f89690f2128888513b0d221c555214448494129a434728692c62644e9652d2514a5a9e49c515230a721452d2d2ce3bc20c4ba3e26a4548687d1454b46396523e89812d670a62d25154f14ea191622a5148495525a4bc27c14c97182778850f22268e84f90624eb18a98a48ca728305114348f84cc3052115361c9196353c4851f25e9589998e09d27c891ec242b780a6909333125bc8ea7652c2796328a20c5654914943442511142a785125a21a395270814bc0a64587293b3a49793327c444509352c64bd130a490d49c9598e4d84185114f26a4ac8a94d292435110252b242886a3a109214394711d44448694a1e40b243d2d3024ec22d1f07b13c4f86d0ef104a48970629084848523e3bc8689f2922e8a2883284a3)
(k 9 32 0x394112979261ca58c78a7a284a982e8e54ac3bc7905331c9180da4b4ef27d130b0a762643c8b513327496885072a9e3bc25d0f2c648c418651761b4539821dc3052b11d31c13e394a4a9e4b4879454045249089d18e9392f027d3b1554448f83b10631c4989592e9090114e2644e86d0a33944ac908e21323ca123e90d0971021f48a86921223423e5d91224c9a89d0c7284a4896a1a2644348310d4bc24e63a1e13d43c3e95928a4ec3490d0ca2044c9de2424251d0778f274823e63967424978814ac48c4b91d1091e251842aa624ce521c4241534843489916cb494b0a34ac728d228c9e9c72ee1345a8891328796324a2142b2c39652aa4f5434ec2647709929241820d2128428c28cf1202534c70bf92513e9da6626613e20424a409492ee274c14ec2790924c4ec639211265644f5974444f52d12b1d254ca1890afe58c96a6a12153c9d90926650c6393524aa284ac9f4bc474394a182148124c519634ec9a92d1334443949d14213b394f118eb384ec459112124ccd3a9e5dcb196513a4b513099ae24ac7291524225e80a1a09f20c3595d0f144c44d01212266748a30e54349786098728a4bcb5a422c24853b49c9b10903398e264274792244449b0891424188889922c28c4e8970924f94926a20431c908a113e80844d0147408b484929554ec4194324644c9a91f2ca504b191128a74844c9f0a10b655521155136638518ee1de4e897a1e25aa290910f26a49d630e907914d3a521404f1121434a5))
(br 99
(k 9 28 0x8eafe284116bf87d32e8993117217f22cad1ca4249e85c8cc9014b5612a2514ad89f03590a14aadafe424a315b4f41ca2ec852624f4a292d2024d8ad0a30a359ca104cab63c4848c158c0b695a554b195b59c8aa5a4d44b50d09f2845d921096ac280a2617f22c8082cece9121dca29468f8514a34ed27121212394569831465149a87b4045c98d09b284a589f23a3944d4ad49c199491452ec525a30a358d6b1094ac584aa89f30e2845d92b2ee9188ea4a25648c78a221722845d92b28a494889511ca1a448c7d2424c4569095bc09d9727292715b6646090913a4f5932d65ec14649c8e92128a0f252b32266728aabb66bd4b1161090891ec998238fa518ad1361114cd972da2b269ccb97f4acd7ac60f24cc95976078a9628a908e513b4ac8a946146219af68c1729d95b33e5acbb86927a14b14c8720217727651a8a1464acad96b0ee2b49e8691ac21cbb13b4242584449994a2669386b0d22b42fe4d4a32e563066c1a1e02a45322444ca691612c2d8889760ee50a3e07b14c5f11f2e411658c2b51313e2985f2c2bf93b1360a658d6f11d222bb850b0e0ee2b567266a99430a69134b4a49722b44c87d13a3048493d2b622c06922d1310e1f42785f29230435a86b38a90852763d85b0c3a86524ac94b13a4c42e5452e22cead90928c2665d84394656ca11331dc28c23a514aca664949b1435dcad850a764256f0a19331824c48484d8d21ed6f11656c2593d22621c5309b4ac44c87a220ee2968995b47c2b210e8f94314c1193b2ce2b299878a26a98b792b48cef)
(k 9 27 0x1213bc47c49a8a134ae8419132ba5fc809232c64ac850891b42424f91a1164c85390f27a7882a88d1241b44093a05520ca90204729111161fc428c24b81ec810ae358549252461b49987f2021544691211253854c531120f49288b2022145391111a4c44051309e4986504ac8112614c3290644c750650125d8499112c6404429312565a85114b2261e4369112464bc848ef2764c88990d2564e8fa03693e0da958314242ed0d06921a548991262d4a494222622c84a4e13b484484728a743c5d86b09f0434cc5d8991067b87b86610a205430ba534ae95308aa66a79212024f4e514244496872a922d4930932422149d8650f724ab38a125aa289d0279ee484a1a1a2564ec279252ee3c48a90f11654c1b4e928a4f5311214bc276b38bb1152425154f25e8983691d1e2494509650922648a89d42459c7282145d93e9989d09e44c50a4e22a4c48484f9712843dd490bb4444f49092f4ac4ad3b0219ee728bba1e779362a65642794b12722c259672ee4740b64445314225c4c89d53c1991f0748e514c4b8850861d24e91f1212844c8a724e878f7043c891ca121204868d61ca53a662742788b16711d10d4313327c9b25e090916204a189f11a8e85513228448509125444484750ca24243c86a2a07527c4ad2123e7484c8850aa0d226427c54a9e5844da9214443c8b0ea2048f9ca4185852112145427d0d44cb9))))))
(br 76
(br 105
(k 9 29 0x728855148492a669022566b8568924f435d492261ca21d350cd4b44f823016d092a49689513e1fc248751123e8b50d72842d444cd70a91ae10e4a8b523e1ae8e850a262244f88b20456a0205a08e4387d112688424938e903f9a224ccd276276a29028a82a40ec344605094ec41963334359021a280839559282534a593b2664b4669ae23a11ade212454ac93510a24ca48a120244c6892d0461023e8ae0a944c4b0e50a11ca848d1152528528d20d10fa408a9304202729132741121fc3a96f18210e8a9a24cc55d1304612c3489f21235c5aa222ca0e54b49393b2263dc538d74743089728a14f07d4ad1f25a2250913a23a2123448b30425a3f92f14625c5399928a1844ea6a09a11d2265648b47ce912f1091ee4bd2b14e224329151825643e81d9a24281654111647ca595925e294395492261b4604e91a41ac10942066ac66894b25e4cc2c86d12b0d14543293501665cc095121225c4e84d1122593b14a106408a7075106238d722688972017a2a514499ca4049e884a3e1423b94d23a2244b4505152ae28428d1f1264042551d08b21c3b9a207f47c2754f20256c9eae21a2134998a127624c3a93128a29c3b89522a29e8488913a10e808d209514e439521335c51313e444f1)
(br 81
(k 9 31 0x3d08b28a0ef4248a97225d2b052a5a86880ab61022149195124e444b88792661d428a8493a0fa508849de4d48682244eca50a54743d0fa49c84884a8a9688883d4542743a87d4c52d1de454bd9712da48ca39272c247c9e859212142438184aa93d0f42850122a4243685959c869310ae7888481e8ea3c418421cf111608c4291227417c592e4294989411e252c1f49ea2648c9d94722a0ee3aab66384448b12b2e4779061de9787f08503b9311de788969092664051110951c9590f18a514a888483b9e23c83c87e0fa4298e1b48a8a10a5164418b51d24a811cc50d620c2d863a121dca89411d24c43c8f116a4f84348098e2e4a78b59d25543f92f12645413a2e4c523a2149787f126295093945481dc3d0ef2565449e9312924448a8958d64188e8da05a4d452a1e0f1474359312e24f49a91121a5448a88544c4444113e22a544a69351020fe8e8fa0358be4bc9a93b13b16cb91424f4e512725a1f5010524832e44b4e50be22a958951424d43bc9d94a7b88a8f212f1ac4a8c707a4347b84446b21a4d4268a5474419360492247288521c21a8e92614a1ac728f12a4d1026c4b4378e501644c239231124a84d31c25459106124978a697223e3fa12126688a90b93a4172a0ade05b17260489ae247c3b84ec449721e8688922a41d4c711f0ee4aa3a1ca2044489307a43c9d0750751472765a4309714ac8f9092a26386897244c2e4830a527511011c810f42c91f0ee24c878ef115394444c725e25454a6a2660d112a958894b48a9710ee24c4b48a9ca44caa85ca3a2a50d0950813948f88518e2a48692d514cd)
(br 65
(k 9 29 0x254222779823dc4392717227c508e503ca260b94548793d12608a96877334438a512f12d334850ab9161fce50c10e52143c8ca11530467344394d715209335d0111d12b12a2a677a223943c893a026289a8e51521fc9e88509a3047b91322a3345ca8a12a1a244d6526a3144f88b2b21827b8b28852b28a8a528a1242ae689ca14a5488704135c2664294128a8086686522a2a4729352aa1e43e88724e0a3a82669551ca26cd118a1a24c4a514b0fe4c5594b43352d5049990a294439132624749a8393446b94512e4544089f18a141112689825c86891528252ca28c52623b8629571275645486919a534b512718244c5c9421161fc3b89f12e52c25427c79182998a99de266978890791ac438a7b0614a53c4a91d3145c8809310d73bd131475541f45c9551364d45288910e1d4d144425a609591ca5147b88724e2944cc4a8794048a8b92aaa4a1a1ca1de0f28f9113348089f16a2a4e908102052d1260d4888790b22d84925e29416c950b93943499a214a489f1ae1dc548250c15144ac4b8c113e44c4298a14a3fa1211354c4c4ef1521720fe9392322a4749e896a2626c4bc48cef21e4f44a90a1131fc8790123a254c10851ac55c791132a4d112d4244388990924c3bd1f113444f1)
(br 73
(k 8 29 0xfe17cd112e408611151b47b8851365246b8a11522d4879452121230faa99350d613c9792d2043b89aac26693321e2d4548a128a0fe43cd709d404a49ca22a3289a98a08a90250422d1d2a2284e512a404329493a4022344cd0da3141b43c8ad9d25246291d0d28a8a11ae2a40b68e840a5a44c8f93d18a4bd0911d1945a9de12a344899492a226c3286888e99a1a43e84b2925448090f5846b909444136394d127a4443490f1ae424a28a920260866851c4a86d334a7887116889130b2284334b513a2a48089998251419a4b5413944755509783ba22998c11ca194d701c9ca4749a826d1d4c4f70e5262555154341ca344aa87f12e8e8752622b41d94724647c1b48b25e3bc21d1306b0ee434aa8852a48493522243cf1)
(br 69
(k 9 28 0x454594690789369698e136608850e92e42548915222a6688a9350c72ae10e408654741acb92b20d2668853441ca2552d2b24f413c74a1e2a59105c885344628cd2d22745487f28aa78729353dc4c49a91d43454c19a8a97231c0774ac5690e11c358670955243a86392713a2e4e511204c7b89f424548849493a40eea8a1a0d115a4389f27a3a43a8f74c421c2864391f344f10591a2314338f144431c5245654526251d6336618ecf9351113bc51d3d1633a421c74aee3dc335271522ae31cd10d119421c7914553c444454d1434344f108c046668b9305231271a22146685727a10a15a47cbd851424a78f754c4049d18a48c60884a622e425a405272623dca79e23a4345150c727c13a49c98a0253c369234342a680a221954248aace5445c8e92c6534d395b2969380baab8f124e33427ace4048a95128a968c524608ea994327a4c44f94f554294a90ab8f14b418e1b52d13e3a97129e4c48f9de0c71a2968f723e445350405571233bc98a5a2ce8a87f2963040ca37a4aa5a2945d4779e21e2bd9a21e2a289f11f53c54896a6a19a7b90d475130715571822ae84a264748892b1ca43cd7)
(k 9 29 0x3dc8686b1311ae8092f0790792141e463a222025a86d0e51ac7b8628cd0d63bc538f714a269111d49a94f24e3147b92f11a2246b88528216a2688090245406b4344689544444479334728860c14346689513e4eca49351ca455450c7202222628f713ec088681dd2725a6393b13eaaa660aba3a09a449010753944ed0f13d284c726253c7b86b25e215091113a414a2b498899ab215731d3d0671dca58e910e218f70d64bc7789f3c41631ca50c9882f9e24d486a66524a888525e2183b84613c969011821bc4384b54319c2563bc27a664bc6b1ee68869cd106290110c439310c21dc3393531c4d4330c726a56834431c86a3a4c44313d52c568610de4d55305083316a1b43c807262424a58ad10e1dc2798e7792f0c727d130314c711243c51c4b0951d4404469152b4368279020ee6b8809ca2188882de638f221c9585d29e4bc8684d0d23144687d102808ef0c13dc368a70cc314448810ce18ea28e513e35c3142d91524e4c44f92b1ee29c63a1a0d2474a09e2428e91940cc538ad0de1844388903331c3a8428278c73047486390e4d4358860b6344639de27cb9))))))
(br 58
(br 136
(br 120
(k 8 28 0x898ab91f23a20c979350c72aa9d8ab93629c1ed0f29447444c26d550b2ab91511a4cc9195b10615531d4712147c538a121e27c979722964cca39232764d48f93d2b6b185552d2461a45d91523a5749e94b25e18e52a1253c9b0da1543389706224c429691d21dc308468e229c2aa5c85927c268214b9564484a10a71a44084592d2824249794712e5284f84fa9e8688490d2a65d9353142a62964ecef28e1952d25e47c4b52314227c8791526654426c34a7a56ca785d90f22a48c9993d23a31474a424d425a6397524656c9794f26a5450d25444c518868b191d44c979365a89d113063a2647440895424c1)
(k 9 30 0x4492154c458a30c23344ac529210a534c6691d42448439092112628279822ce528872ca51ca5913262455531de3445184194e4743588b25a334608f211280866a6a274811351a2234248c519a328608d2256504b292328e4bc9892527a29c9a93322a3bc294bb2fa22446858521284334c516a7482125190f29a504ac93310221c53cc125e5448a9354ac6b91313a34c668294c52264cc194d311208121e4ec9f0fa14c3d9821063585290e18a3048d08128422c4190a10a4d8528d310a284a308986e66a422124bc4383c9753349a9150fa26a4684cc9b48453d2309f44c528d310a688898a310a10a528428f221268850aa214260851a2a1465383caa61164d89d3bcb916f03093b0fe6895125a164608930813bc204a126a4843d88b0cd13a284a889f226554368ef1164d45d9d21d235c608caa98691124a82269991d11a6889518a4b46b95113a24234c4846b90a29451ca58f2266a88a39361334ac205973341414849b344504518d35344e9722da112998a129e274629992f25642d4d14050d0872c616a22455c8793630426c9d0790bc5084d92322ccd89f14cb393b11d09513a58c9e8a129648cac8d108b13625d1d55c6085aa020bb4251f13e898778b892313a2845d84e97229a8e12d0b95549b20227c6b02748714d1505c94a0ce2d44089e8865443081310a0f22f89d22a1a24a88ea4228e0c4ab99a1dc9b097136b385097612a214a889d2e2484669632ce1bc608b90fe8982fa4699817ca107781951d25627d2d61c8a93333a2744290913b43c8f9720b921461d090b959c869350c26285448491d0b94ec4f9b72d23c8710969362248106d314468629762ae285130ee0c43091513ab885292a23a44d010408852e4cd28cc7))
(br 142
(br 157
(k 8 27 0x2b4cd2425a44b8a30fa3945b14e2e2629131094b4778891ae47d551a661c3bce9266454555510853149a82d94a27c6b87ba620ef33472a5a1a60e44293148433455cd744c1de6686f09e16520414d712a24c456916224204d711a29c5c4a312134c4f8f22128f9720438cd242458238cd0811745316cb193313e1ec699131126883449b2543b84b44d8939ae3148b14e3346916a12a3bc1e8971ca2d4448b09a249814cb912625c848d112a1ecc109b034565212504425bd11208914a394d11a54323e1dc2e53310c5a8970f627c2868499d23e4c44687712a5185c9826388f89983948b34ca50ad234368848d605b50c3bd2d2124d4998772d2404338531d24d85292e1de4287452d26a2e2a191f27a53c8088d0a65184d8d12d42d4930b9304f1)
(k 9 29 0x6145046b89b26244ca5a5a25a908e526a47cb915324280826cb91a41ca2b52d11a1fc47c952f64847786390a1a45a9e21e21e2808ee1362a64a9a20f12024d55728e4c50d04298225a215212044f8e529e25ab292724a51ca09510d2226609724f45051f15524a2d44a9792f659531090a5a32850c4491327a304c7185594204518ef134294bb16a2423489f12d164728832e629c699e22ae1821572e5214b4b09654ac1463c5091dc262a984a94650c5a52b2c253c4f8d31ae314312aba4218eac8448d218e60a020b948431c215573c45aa1a1e20ee939333454d0424ad16a449351ca1f46b8d32623140d2639821c410a6e46b87f1ca34c3ca424d43e88d2ca2b44251f09891f2aa9694f11a0ecf113e1ca6097212a688568d11dc2250d65419d2e5410d21e4b290122a584908f118227ce90ad0d1334629351214342b48d14d2d4434d706b8a7534668e530493101133434a59152c22120792053318e15a6893524a4ad571090f22d8b9022d2112126c4f9412e45554b12b5a4899592621163e86392a2245a8848ee9682864d97224c68a1e1262b421ca196721e638b53c431c628b509f2e40d4f11a416a4494127a15c4f9652121a4958d118e2e4c10b92563949a94b24a4f48994f1762345a90d1121a4988c13dc1023143e89524c2c87106288b12e3043c9024c49e92b54c4683c8f121c334628ca15c348b93a43042e4d30b931c9e8b50438b931c748831262d49a95a15a424d147d71))
(br 154
(k 8 26 0x5856921a1248f8932a2204d1202262564809366892f23e1fca788d25a18e93893a46092418529a65545189317624e628813c4314528594ab9e22c2808d10c715c568b504d9e29689317605749cd309b4948aab2102898408c5194455690a11273c50d1e4204d70792426689d072a761a44692703c9a631c2e94227c294d70508c730a27c790a72869696913a13a529e20f2a88ab8ef55431c4d22613b45531093a5a4c54112147c2852b08a8532e21f469a76394998cd1022343f9a222a2b296a1a09b344b087f1065044e95a05d485252e419a47c3c85c87734c3288d126254aa82aa409a622c3b8a10ca5d4ad4849893d2ca2262549389d9728a8aa8e554456414ca518a788b50999213c5010812ece9)
(br 82
(k 9 33 0x14e9084486928e2751f2ca204504409472aa4c490a5a1e20ce0f4b287f1764b4308ee6384913ea0838a621e2268a0a5612a59c9393116c4e8b90c716411263a422142ba255410d2698978b9345090d1042a822ae9094b60c95868b2a51cb68d72ee49c5053116a8682d86ba622b4b08f20aa2143c5311a2212908b5284504909d2109172205412665b44ad2d13a282868969ae3a4668d10f27288f847c9998e8989f21e53c505271414bc4249390d2da4cca7a564ec424e50c74c42c8a10a3314224d7127344bc88489515a434448f23a490a0210903da122145a9a216a5092331c328e90a29e8a090949403fa5a50cc714e34cc28a0aba788591022d4312ca97513b24e788812129089d91218e18e9699a35c434849a21e243ca193327608c5196d14e2ec2c92b1062043c4d119a988869411ca8088493b26235d251253a439462a7a12d24e848852c2554878ba8aa9e25b52116a282868939762aa668d70ad18e55cb190f1ae164b912121a728ad8f148c484868b524e334c5a9e2264ec6ba860b914263a5612324e869093444b4aba6621a8083150d4947486898b4f5835641a2848448a08909a284aea1464087917534c31c9b17635c2125d9425844045d8a11a226c958f71ae34d8b101104212908d727a4048305c8d1634808c724e594bc95d4cc26c5c9590f24cc9096d14e4ac418bb1ae9881e472a42868b50d10ba2244cd211ca08c698830922143c83c8d2668484cd112141204a12025d42686927a3bc5a9d22023a4c50909d2434651091d24e85ccc705b4ec21ada9a210a268acaf21729889d10d0f255cae93b2c652c87aca2663b844c7925e5d890a02424212409272c2484728639729682d97911225a5c98a1014ece90209361e45392109b4046389d0f72245d8a10ee3a4628d27884344ccc727a909313225046b8e94954d)
(k 9 28 0x729711121dc8f893176254ae95513a28448c95872a76116968a7aa61364f8ef0b947c48d1512d44c3bd550834842845d85093621cc74249999a304539132965749792712a47c3b89d12625c509332b2988608921726884489d10931c6b93340421c104b916448c4ad55242748778c59ca2b49085689d14218e60b0a1d2958c2a5a32e44d010909ae5d847cb91123a495aaa2122e5311014cc68a9a1552e46085dab2628aa898a2a35d251210a30dc459130ee24caa89517635c284d12021244ea1a0595642a89d182136849e2276172285572b65b4728ef089304a792b1a20c53c455d095344ac908d15540c7505092565c48aa7a09da42284aaa82bc8688f12268683488a972276848bb2aa1dc14644d4128431d3d0f2345650f12aa454e902d24c0a3142a08831a60a25ca12304668930fa3951f0b919449c868d11823346ba020e50da26c48c89b1624d091e23bc3950121a4e83e88713635cac84e9de20c9586521a4cc6285d8c1504314e94948d)))))
(br 157
(br 136
(k 8 20 0x2aa3a44384f24214251879051a123043290134c3148089d334304d70669021e44486728e35c608d310c2aa84953344274ef1010d7202a989d23a5549aa2618202945322d2131411cd3040a42448748959464f8628d731634cc695513a47c9790944c25c458c13bc22a43c8f94f28c08928c55424608692422144683caa634c214a5344b903453510a544b924201b2e45a9691d28e8770d121e668a70c52543389695118a808d70d11212e4d30a12753308996728e9696f0a24d87a1721ac5910e55450843c2e43d224668950cd11510a5c9091ac509462664e844884a1e334644b928e2852b04312c43cb513328e33825a2385b2260bc1f9464f98e1de19a4242c86711651c87866a421a2608a10cd3146b8429de2748124c54c26a62a1e4ccaa91f25a172a39092264bc22c499de18e2c81eca52de8e8518c51264388998234cf1)
(br 142
(br 22
(k 8 23 0x11a2546b16a788b619a3b9612a61e2998570ad134538c50c73042b4548a61522b4224cd18226d451010a93446083b936114628e944c514d30e92123447d1ae14654c998669361ec8a8d30d329c174c509f3441f4391121ca9688fa265c82544548948448429895524748f71a62a453860a8a314849010639722244f4d116a3dc698a93c4690404cd1dea28909ae5243e8c506e4c4d69092aa1e46085a8792126892628c5c9122b4a48c105354c1ac9b1094845a8d38f219a7b8aa86b4cc4842d48917247d13043c6b2e46089713e2d44a91f0ee2a5310c71122a4f10c135c2c266a021362aa4488d0ee1124a85193e404184b515a17250c1e94f1e254c8992d0d227ca48891821548b3444042e47d34c1a4608f729c3286b0ee254518b51ca6695514e1f46885a8f21d2a28908e91ee1644f89515a3051305a895334a28aa0fa2f8334e92021c4449361160f48714522a404d71093c49310131481)
(k 9 32 0xcd2a43c8d718e1345c8f718a30424216c689023c46082247731c26c6b05b28a304b88e92422a44697235d3312b226a18a70534928e90da14a2e9123c4728792623b8408a526c5a89711a1a231c5b09b2e414a6893e29c7b85c98a51828a31c7711a44ca31725c4b98ef256304568a712e8f83682e52116a254569852626394914a35c848279821e23046b9ca27c28ca92564285386134c07728c12cd1224428ad068a2635831c898d64582142d8791ca4d8a514622cb90459726b8f70b929c1161a45192d2e4728748ca3bc1d8a70458b61c46b94a2d44a877202224c505c8a929c728b51a26982a41e8610b225c518f710a26c74879112789262022942426689b2244a86b96a1264849595a1127b856856a12688698892e40aca70449262545a8d117214c4d8d61de25c538950ce25a49d011122d4c50d11127881a4890d6639024386682e4d112a1724f87728c3c5330848729e210e5487d0893444a946638899820a61e251878a263a45491611610ca48e90762a4538570fa2e43285c8a6a982e4531463444a86114e404448518a9141224c71820b926cb98711d2224b18c12a67884d0f12141f53308544c22c772346b83085c94e6980d6609723346b84d9533444a8ad14e0a72e4d33022d444c4da8a182998698ca05ca862ae898c521249ca593627c5498e3482a45a85f08a584428552d23a41086898278926112112669550aa5248a8773442249529e44c2e53128a1129088728c44cad0ad112748b51e21a24c49091313e254448f10c72b450ce90fa4d83c8b09a28086691329e3c44f8b55cc26c2991316a31cc50748c0a426290906922414c9f12a202568f11a22d45487754c23e459822c2344518b51821f4928519d22a5330c53dc538134c111221226c6099a4c4aa8669de2c268851a6a13e54c790c15241de6684d2a421cf124c24c809ae09335c6887d1821a24a84594e3c43dc29d2b2e4d32043f))
(br 82
(k 8 23 0x3b89b0d21c4409592825b4ab93316a7884d99a1eea2845889194394909ae0958f2458890d22848498a11621e849251d23946b97210943ca389f2ae4ac988e531c22c848b51d24ccb288998e4947893a10f4842844cc8901b345010a92749885489d1422d47888b3a44ad251131133c5091091d25c819a8090f54c72867142214870810364c4b19251726b8c71ec31c2e418e44a1e4bd091ee21e4f4d113a21221e638a90ca2d44e8c52824f44d26213a1e82243c9e22742d4814044b44b5092624f4ae89d2425148504ea022a4688490ca5742c8c518e668689014d49286286292a2a4e9121394a314e0891e22ca5c8ad0f1344a6a121129084f88956422c7494e15a728bca6a1729293d0e5274d3)
(k 9 26 0xf107918e1a44584d2c215cd11492745385090f2ce3dca395513e4ac8991516a49cc5087164127404872a42a4e9099a2a314898a929222a74972202498749512622745499a181484d70909ca60466a4a18e19a212604b939434c6726209318e8495a18a2b44481f8b2144548a10ce9088493324a19c44921262525151e21d20c114c9388526c9f066a3e26ca78f118a3047b92f10918e77a261553950105c98231c4a93124e2a4999010ce44c698be0896045686d0ce1dc548cd06b1362a48b14e40469036a2647c938a3256404698930c1334d109098a554848a914662c939311212aa699150a93c4454d10e52aa4ac68a021263444489d1e249cad2261ca6390e22a182908ef1526ba820749cac095d27a13e789330b909a8a84e8595813944f92122a31c5c92f28a8482e527266aa86395a09d55501026cad55ca787b1263a4548ef1824bc4e8f72aa33469a2609d2427488727a12a395091a62b4304a109d40420454d2555424292972086284c70e55142e4938d3112594a089314218a24c6986e4bc4e8c128a242809e22ae3dc425012664949795509f3bd135344048a94935c4041369088498e2254d0fa2a4aa8789721543286690268814cb91d29089512e1343498a2b45389d14247c9589309d34c31513090893b0244cc50ae2b5010b92a43a525101554484cd0e51e2688d74d48d))))
(br 166
(br 40
(k 9 34 0x35c4bc728c727a13a6091a1061a4d093d2ea908504a134caa8794241824689d15a2d4699e20a4a4e46893ab2868ac897a1235d010892024347d031c8d28c628a716a2b43c8c10ca1a44e99a20298821c4d92b26654c3293d5248090d16a4b4989a225a484928939e233535066a122348686926a5c8408a294627c5d84998252426cad16a10e5084f972212349d20ba9694915a51ca78939a259461d0d21e634f116a0208ee20c568d3224429022746292b1892849a91f27a3128084cc9e92d21478ab231a2b48f9014c410a345012f26c4cc883164484d7159242669250519572866383b936254258670b627c2c86909510e508254890d24588512107f27c409a20f73448314e10a3c4d327a10a4ea121a20fe2ed091ee29c418d30d13c44e93d3942122ae5d99913e394879470f149c3c5330f14349a92531c538d327a1a6a78729ae33495863a623c89084499a2d4348f13a4344728968d24ac868a11ae5c94a1010fe5444592118a234788c110e48c4f8a1112294101574688c12ce484a0aae6646692526a4c51323e19a8798e2b244d610f13a43c54f07499aa98748cd194182998f1434434d71215244e8344cd13a21e5d53129e44c294669ae25a78972096912528989a252ca784d87234c6b84099a3041552509a2e43e8851232263349d0955443bc8d1233c42753d42511)
(br 22
(k 9 30 0x809510d33a4968f116a3444c44d0e92a252498a4a1e28684947912d16a3941828f9a2484c70951dc498729e21823445c8f1434614aa9250aa5143449509692a29c5c8e528a8484d0cd2b4344b518a19a80847cd11724844b50920235c4d8121ca0f4e908919a2d4748a71572b4b08c51dc424748688689729693349c788609312f2564728b91a23c50d204121254d1112494b08729721ca524b089f1362ece91264347887282e9026089286512a3e8958449a21a2a49312f2334b50e5314694743c49d0c722603d26d3312620c3a4bb1a61123284d8953446b831c5d98227425aaba26134a48d12aa0a79824d89d302564a493114e17c748691ae21cb08a11723c84b55319a31cb50b91dead90218222640a1a05c98a48c6b94f176408a312a0bb314892ea2841a48e96a2a29a9551a23a4a485ab421849ea4213d31c31c4196129e554ef1ae3445c975424304a490d1de2749e9353c5111090d24f4628c107d3a49989b0ca28a7892b15913d42474a421ca9a8509494341e29089b40431c608d1474494869ae136274cd0a113a5c878856ce92044f5090fa15c4e892a1a1e2a48868c135c930c71093044e8d329e394628652564d44bd0113d26a404909a225654ce91728f8638cd2264844f49d0c74ac3e88121a4d4424d70aca665ca224682745d8570ca5248918a1243c8d31a21a24044052d2249e92b2ba0a4bc85924649cc0879101344a4935262494770d10f22d89b31c5a81dc84a0247c2493d2c2524e500348929251d2d24e3147293526234c2d8ad12d344134493c44248f8959a635c689720f2868788518e50fe1ec5c949204699d20b634c9e8e51011ca4f55924a5242c877a123a45c89698a2026b8d12842e43c51329e0f26b85912a4f45e5011474247484599a12d424d1444a5)
(br 67
(k 9 28 0x3946291105d344808ad0ee2d44a88e84d81dcb51132864d8d2504d118a11248cb9146638930c72844249d03e972444e914f4d434488889434089174b91d224c8889d18a2849793505d344f10970c54b4639010669064487710a24c3f88094e212508a30e50a1484d30449361e4bb0c717624cad0b943428a809092741766289d3c45a8728ad1364244290d1ee284789a228a18e4b4b91273c48689d1a2405350429720f2668a09d22845d841a122d47885a9a613a868668b5172524d14445243c8c516a22c5689d0832e48698b35c810335010f119ce51061f4ac88909d3bc4750d0e919435cac8cd2e43c480b1628a424ac87d0b6484668651dc5683292a1e22e4d109b1765248f9110ee1f422d230f61ca5198e468448c722440a5a4d47b9450812ecd18d314e35c628cd13a254958e521a4843c4308811ca2226988318a35c4e9721a211284a3e0e52047890d2b2808408f10c5134e907791244c9189521a3c4164788808c2638d71a22d4458ee1de31c1dcf125e18eb088091243456d490c74446b8d310d2e4790e524216430909202202688cd11135c35cbb21444c3d8810c7224124449a62b4314831d207a5c84acd329c444d7284a5)
(br 64
(k 9 29 0x3051f0ee314a49431493a44852b0b08ad3a53321a286688999e22ae5243a52b40419a8fade50c779ab1a635d212963dc998c724e4acb28a7a6226247d250e50852e50d0c134424cf120212635c1849b03b1a48088555d4116a18a584ac84d16a5449890d113404788b929235d3504d24e34c91933256109504c0a42172628849d22127890d2621369a8791093443e8b5284404c726a1367888099a48c999432b65e4b08f744c95877a6243ca3977292212939550f22e4ac85c9ca2d42e5250fa9682c2669512b22844492126c20d13068a6284955089a6622c5098e212a48b512131418aa9967226334809ae116334334830f2424a49722664c44cd13434554428b526a78a2204f936b493114509b24c485113a4bc8748c122454cb08c544c28cd314307a504669272f247c3b8a30b2638499535243a4898a72425e4698952621a6808d2136778609010ee1464b49514e848749091122126395a1824b4989090aa444329011a65544f8ef1463e8668892ca1f4a495503492a49d0929e584329a2182524808894340ce608952b24246691315a224d7089b4e5948492321a53c468849ca27c27cc10be0d6418f71211ee4249894b21e28c970c72b43151f0651fc25a6091218a5385189f3446b89595315a2344b9a65c84d8553c4182a990d1463346b8c72d51d)
(k 8 32 0xb89f172594268e905c90a29c8926a2541f4a106b2d443c9998a25a44cbb1a61826b850971424668428f12625246984d31c1d8490ae4c4a48970fe29c5d863a2234c394d72f23bc6923e19466834831c692242b8f7089912459230fe1064f8458fa106394a708b34cb91131e2434b50ee089304930969490c25949591f2e49894609f30478855c9b1a635c6923e28c3b8cd0ca80833a609124a8448f12b425a5c8a31a63c43491112625509121065514789d204a8d21348894f24e1bc9b0fe224418651a6172519611114342d4f112668a3a1820931e489831cc11a45643c9120c74749515a4d85249b0e53442b9010fa14c418a298224d0907d34c4743050d20224e788930ae6284d8ca296194d70688e531ccd09093627c698888fa5046884fa1214950cf10852b431ca12e42865c85c98a3343b8933a48d)))))
(br 67
(br 184
(k 9 34 0x8d226434a48f115a1dc808bb13613a848448a91dc1d9490a652ca385b0f623e9586b11626ca193d26a28492a82394868b921e404c718b29298813a284a386b504c71361e4329551094547790d1ca2d4929211723152d1251d2498285151ca404568b5152424d11151ca1b45a8a91d23c559049a124d42a48aa42126328791a231c494b921a21a8099a054a422b44e98b0da2248a902524275090f22e4969ae0794d49e92128a0518ee448ad2ca1ac4589b1a21e4a583c45d4d45d4b4a7a43cc72c2494748688c72263a4b926250c17624644952112568d71a63342a4b5077164538610ad1ca5c9314b40d10d62e98e35c6294328a404699611d2a48710830ee0ee3c85b16a328548c516a1e4930aa85b2a4498a5935334b281122b4a924c2d88a494329151ca4c424c9a915262748549e20aaa483029099d25a5492b2924d41a86522a4c47885924a26274a82254224d10c48f118e1ac77126494b505198e2541e8a70d624c388ad47c24cc504b8b628cb90cd0fa454788c71362e46291f1a2459021263450d0808d120435c6395229c3356104a9a21a831ca914e1d8689721721dc5a93d2623dca7aea25a2fe6395a1092a663a3e15a4d43e8971360d49891512a2d4628891a222c9301ca42254808ca1a28683c85c8849a22d46993d174b08a73c4335250930e5314e91a51d06898e13a8088a96a13a748899420954248d13559c3354b14928e52c989352e42246890116a18e3c849909274344a14b418a4088b2a24ac9e88d19a254a98c71429083152d13a2348e9492622628094f1428688991d29e1729a93d21278854cb098a1ae5c84a99a34c172628a112a9084a96134425a5c8d1202474a4a1a2a63148d1f511)
(br 202
(k 9 32 0x1424d449c7731c424d31533a4292698c72e42ec5684d0fe1e4328e91723144ea2618e484898bb47c3c45c90a1723a44299a0fe6b849cf162c1e29e9a212149ca192f2b262c328cd22635c86a020f20fa18e3b95228431c490ca142698cd1d2142688110938f21e2848cd3143a4f707f2141e23c94e18a344698a72e42a53d14518a524424808370de554668b525614c2487f13608c3398e35ca38ad1a60922b4f11d21945c9120ee4049d08697621215231cac87740456912214424a11ee29c6289d0c51ca344b90b94d474884a4a2694a24c2429391329651c6934c3895124a3942294f1ee1e24684309a1fc568234f12421f42a52d0e25a4418a328e24c988404a92561c4691365d91f03b9523c4890f105d1e2908892d43283b810cf11a4a189b0f228c4b5870a911a2b44d8d61941a4890fe13428d1f21a1522d48a83515a194a492615ab09a2089202869ae10124e5945a8794344945a9122348f885334624152688ad1161e43b8a331c31c8d1ae34ca48931ca49442a1231434c669d225a1f48a88d1525444484d15a179214a8a12262b28e923e14634c3f9e20d247c8a9a25ca3a0c513625ca889d27a59c3c51316a638ef21e3a43289190f2e43bc8326a1e2a785a8c543480889a622024984da3a0a5434d30959214b48a90f33434c869ae1214ac8e85a8692ec164b909b1ac215611214f480834a2a16a4990f34511)
(br 211
(br 136
(k 7 23 0x3bd4721e6386b1164d4328c2a9e3a4418909471de43c9a9e21062266387614731c67044a123e8aaa1a4041a4628b5031c772244194a3a51d14721e9887892612b434d30c70a39724599a21a22cd712d28e4247791f29e21aa585189543c3285297218e8a8930c7284d10d114a31c898d71132d48a82c99a16abe850a4212a7489098a24629c518d31ae0da418792e431d0110919a4e8335471de52ca7a1a12d44c2251d3c481)
(br 142
(k 9 26 0x12a25a124a93445a9691de11a44c298c515a26c4583b89b15744cd107723e808548770b2454728792c226c629460bb11626c908ba1dc3c9252c22293131c7483b0729524b43e925262584909721120ba5c8469a23a45a8ca11a1caa08b52d28683449698e404dc9b10c76249888305d3146b854a1a34c435611d2a48628c711626c698610d34043148d0a93c43c4909014243890a0ee18ea29310809612ca639210e218e1dd570c7124418d307649442b42112328a29d20a90761f4392e424235ca90a93c46282a5211de4ac5c91f224224d110910653c32a021e274b1225a34444909262214538c51ae494418d30f208247cb91d2a484c4b91a2224224f14342ec688268612e4418a718a1727486399d19a3444a8f725a11c4d8830e219c3f8490ca2e4890b935c2e444a1aa094a0f713161d611a629c2a44906109aa284485b1742e4c519d2d416c2995a1161644b8c71122ec2f8a707e3f88492a10628c638bb14e3151f12d58cc7624869122546285b14e1ac4d8549a645472854a1216a789311093441c5b10a313629c8a8d31ca4c4688cd18ab085495a0f14d4791dc0ec629131522622e4d31e24285ca4a28a23e394629132a6ab9471e22e4989493a4810548472ec2ec8b14e1026b87498a0a9102908f12d42d416c8b14c14c97068a262126293614e1a25d8b508925c55cf120c1ca5c8272121dc688a58a71014ac5d86124a548b534c69)
(k 9 30 0x4c4869271ae3949590f27a49420c20d5318a2e4284d31e244d090b91e219c568a4a6220d1f0412923c4518bb2143c43951f3a447c112638bb18a1e4c293d147344728d74b43c5310d11944ad0d2922924c45694711f20c72a4e1d24f4a140431c9089b0954ac14cb930a3344189095a109284e50b93a43a5250b943443462a021e22ec771e24842585924a26c568830ce3a4779121244b87f1160388ee164749252244b8490fe19c7288b106434a90c716c4286397218e5089385ca566994a1ca2ba9090935c18e8093115a48c9586b1761a44ad210a52264c50d22a6888082a52d0ba4185da462741744eb5a47c2a62745322c26c4192315219825c5d29e27468a260ba0ba549a60a61ac688cd1521764d8ee0ee47c298cd04920c688d70c744c514d305b26ca51091a240434c539e231431c9b21439420d2b0a533429d011761726885b28c1042a48336e4c4a490d17254c7792513631c224d118a508292aaa1252c749450d71a631ca4a4221214c41a3e23e988c50e949431515044a4e515015f410420266a562745c88f8da2142e5491de314689151e225a868d7149106988b3a262b4524e9131495652054112121a4049889095a454508f11a22ec6989b12144c2a4989ae2629292610d3c48085ca4244c2e4e919a35c1dc3e89b2f235c7b87f14e314b48590b6344668e52621e44b4b915a0ee908688638f2509250f13a4a50a4a0231c6289b15a35c294e919a292688284c52e44846d0e54944050d1491d247c6689d4c41fc4e8a50a331c538bb18a78902226334908d724d35)))
(k 9 25 0x284484d719a11631433462afa2025d88504d94247c548ba18a96880a6aa085548318e18a9a92522ab284b5533441ca639461523685087293629c358d70d120cb910910a3dca292724628c5156522a21268a9223e3148993511f2e45d8a13a40b622d271ee35caa8d121e53c584a9a4244c979a614243433447c8314e26caa8d34046b8b962c2148f85b1161fc358ad0ad2544e8b50c72842ecc53c444c1a4b917f2aa58ca48a31ca52c9590f31c1429090921a4ac298a310649474a4e3166984199a1d242451a3e35c28a938d721243c90a0246820cc51523dc87862a4e1fc3144d0533443452b06390d484508d71a63445c9122a6a18a19d253c448ad106125091d20ee4086505694f1dcf11722146983bd091346b844d2d434434d10c521a50a8217514263a7a1ae1ae5490949431c524789552a62828f89b1d22b4a188321e4494f16a24e86895a424bc44c5d90f1ca4bc668d724250c4283e0d726ca14044ac28c2d8f107f344aa8b95044ad230a14f47b90f1d21de928d362c3c47295b0e540449d0d1ee43c4b54b12d3bc31c91a562aea988fa9e2ea48ca79591ae20c9582e52d4354307718a62c84a5e1ae424850ad202424d11532963c48faaa0c7424958d32a635d4910913a284ac9494f44ad250a2a3e314e959431235d012ea5a4a48ad101394248b9077142788139a63342e4d11011012a4688b915a2683b90127a134e91214953529419a418879163bc20523146256c58a99a244c35cd312b43420cf1051a1e1ac4d867292504b395724663848d4118e454c39770fa494a494b21e4f4958d725e5d8a092f40511))))
(k 8 29 0x49434535334304849591090813a45690f2ca454608d12b21e43490d20266926212304ac8a90f211216c9b0b2968668fa524504469721131a4958ad29e5dcb18d12024b48795927a4851f09d28216b26a39496a825c942090952a08c10b22743490d2022e43c92d2b26b86688130a5947889d112256848b28b5112344468a113a8696116521a51cc509b1943228497945451c978d1554748aa884a963348695923e53c5097202255951cb91824bc20d0d14248489a4a12f2aa30468a12a48a8831d2b1a2668b50c24848a8f12929a840489a1a2e42e52d1de17284915242284d727a8888893644d792021a48f9552924545398133a5d4929610e2514a09090fa13e5c8968b52ba5148f9132ca6248a94121224c9d2421027486695a2b2508a90a11521a49091535d31)))))))),
(br 136
(br 94
(br 91
(br 93
(br 116
(k 7 16 0x14a23a1b5991371f4538ae4f44489494296852aea0c29883b82aa52294998832bc15e15b4d52d4a4b194112a56498aba25a2aa94aa209298554c51961204a893d18a8489496a13d2243ac205091420cc578c215c1ac710eb154988b52ac12a758570da27c8e88b0aa28cc702f1511d62d4554831512844f8c5252226578ee29e534a392d4240ce528a10772664a45286f146474a09d627c4583898a2983cac24f4f1)
(br 120
(k 8 26 0x578758a793e12c7905e1b43788109520c53d8914e22c1e487113314b08b50418bc92147457a9e584338eb0de21c5089f0e20bc5394a1230c69e9890c24a8431a612c7914622c4988311521c254a50ea3145a83c8a52847726a09ea4609eb2a5743592a978a314a1bca09d622c438c5524525691232927a8246469d62944388b09a9063885390214e978c51822bd2904aa5e504be97523a5b4254c126e12a5cc89a5a14627d3d2c20953ac8d0791028a88991f13e28cb68932c25244695127a4549b9420c2524a09ea31509)
(k 9 28 0x12431cb192324254442a3a3143585292a3d48a8eb0952423ac254870d65582ad1d2bc9485d45452148c1848322610e698a703c1d421c3c83d106214a528e5443e92d22a3ac4509524c0c25591a024b3a4bd2912a4f8908629121544b42543e84094a3ad4f1291d6868890af94a639351e429e3a9794c40931f4758f22241d93e18a3ac492822340f2224d72262ac9886ba523086ba52434898331de4ac1d8c70fa4185109613c2049512924c434890d7114358a30930331474b44490f14e409d618e15c9f2d41241aeac8f21acd49750494f41e48923e4dc8d8908fa27a988a345423612446a4209215c610aa28c4a9ea09f4a46397323e46c35cc18b9a1e31c4f947092a789494b44cb18979490bd92634c7d18e3d53707d14695849830a4225e8d88118e102758490961ac378498ceaf84844851b25e2429485b14d204294c707744c484ab1153ac1dc9f53c16c698921bd530ba9462c27591314f54c9489f0eb0de638f5236485231251ea1e43a88108329489424a107d1ea18cd184710a3bc4585083189221428e848ae2348a91346c22a50a521ae8680f24986d0ea262154771de2b90d0ce21a3592b12346c24c891061bcaf0998930751acaf27c1268695510a0ae4a89184906624c9f04329c7a9d611a0af0ce08e3e8821bc53894906082199154842346b2ac0fa4a91329e24c3b902608254af0af24c3786b0da4d44188b29621c24d1b156524878559792925d4aca4214f1e5150ab2245a88111a05a9265583e9350923049092a46c2428aa922344fa3a13344ca30af0750ee22497aea154468a330a1f4a39150b61464089093e10a94851a1e8488a88928448414954d2121e8486b10e156248368b21425a91d0ab12a22c50912112a083e946156468948b527cf50af0af1e4608872625bca391d434d1)))
(br 98
(k 9 29 0x2c88d8fa4a41894911210a248af2421b44b4aa9732a2242554518872a2a783e8ca25e8e8b988515e6b8b88d725ea387795310a21d630a7aaa65cb19471ae134c0aae10248427d7310a58ca891d28ea5805f4b4851211942488728c1c48b13e2643d027c6b4846388d1324484b8a71214751b08347c1474b4448851b4c68490b35fc4b5132365441b56323a35d3309709e14f214a314e524a683aaa2434208811422a84858715125c6b8992361b452caca5251c4846b97b2ae58d8106d4cd2b08314627c28cb323a11297a1e08115322c1ac83484b18b304588321e15c438a64ac1e94621e56c8508b35c8ea2a5c84c91518425a2042c8830ee12e4387511a13e51c99a761844993d1b4448a712a1211212249b95723e4cc6d12d4ac1e85512a578c72d21028e951132748a50d706b8ae4ac9091b22a9484d0b618c288610aa17c5284490e14a284438550da3d82251306b87d24c572c6112918550c21341f46308b29419a6e0369128d8330c2418b31469292113e2844684d302294ce92d0da4a428d7128235c1e91311228e44c438892925448e8a61251b42a91632e2a696892252578b7a3e0c628d152e42343089523a18cb88771162945244388d12a0c2529126384591316628c9488989223a21e979132e44bcd708724c9908927a524518552da4b44a844a3a264e9424554508419d225c368490208a51c47493e0e2c689d8ce0b22897128e43c20c19c9f0c62cc21ca114e2c20412154f26a27ca308525a328209470be19c6393325e1c45088712e52972142295490c212e29e5290229225e5c93d424f1)
(br 83
(k 9 26 0x256ac895a6a5552921e1dc12c892b63d4b9893106908454b91121551f28e1d252c439210ee9689088335c4a85282092a2e447d211d28489b9090da0826b88d2461947a8874f435c7a8a510e48cad9472521b42a92d22a308438878811727584b12a7884bc6b27a1663ac878a4a662b6418ada2a25e95852a7a1232e4d71e40ef48c599d61f44c92a27a2648709197222c4cc9e96647c1d52b05c9ae41841a1e9084c82a9e24f84c84b0d61e44f85f0ca2042a86baaa27a5844c9e2132439264289795912a3c44387725225690a1a172246978b8a5a454454990653c43c42708aae2d38eb12a082ad8788b90ca8789b8f13d41751942f89590a2cc319372529187d11a2547493d0ee1727a8ea2424cc9891d434a30958771d47593121a21a9293d12a4d47a90f28421c448a512920c3584484490648c4f9ea18c1f4a31561124dc418871e2748508208571e46b8ab0ca3d48aa62474b50f506e4541ea3e92a4f44f9290960774cc9d92b1322046150d2362242547d11b12c19c4315343c458ab0792cceb12d266978418a3b2227c7587705f4f49492322a848448f51333ac8f9090eb4a43ac9f106908474ac96d0aa19c9887d1423c88513213d0b4a363c8f64549509516c2369e8209124184a8673d458c58c2b4dc1949487d1064342597310245887842a1a59c0d8312e648c4092628e1169e91525e0cc4f35cc1)
(br 73
(k 9 27 0x43c21e2b8879022a67a8369a217c2051d4249a88eaaa06d3d4f10871945586894610f3d4b50791561e2aa95e2760c1224509ea908518908a30fa6248daaa898c1544951d61543593d2f244c3acb526a28c1ac419592bd1d0ea19927a4bcbc9592643b8810ea4942548935c5586094211235d5d04a8af2252105592d14634cc28c133217c8691b1022651d0b24d4ae8852d2688434759822bc5aa920c110435c8525a041304a3a6e1943688696a21a2a87126a1f45093e1662542f9e223a1214dcaf1d63c4e91531ae87a6605927c0ca494989550b24f8b33a44481f4eb03920cc10c115415ca11321427882a8590c21f4a591b1022641b4d13d410a2644b1123bc9192f1ea34427c7d1464c441a8e1021e24b5471061f43c4af12115c1d53317c2bc898751e2214a393103b8ea7597f21c102609ae0893ac508831660ec2d46513246c428f10d74d50f08913e3d49183c90244c518992ce6346b8d12363c490a129484482d4890d110622c3b8da3c4428a121c2650f13e4dc9987a8af08d8ab2bc788811ea8e87526627c8792a0f52123a84a8ce15c1b51b09527c9990f13c2845515902da124a8fa112474aa8f1087264eb0b09325182b89f4a42bc3447d21e21c75815f3448911a19caf1d6558551423c5210f11214dc8d8670ef1e24a43e835a36578ab9061d43ad0f10223a438f20793041824f9690da9b9092ae3bc8796726a21c918ab35d15)
(br 68
(br 143
(k 8 20 0x3722a294a58a10ce2986317215614a4598e1563681acab2144543ea36063424428f517221c4c8a143c2847496a0fa48cc10ab12a29487a660a54244ec5ed0918e298b912b2aa7a84305321c29e4ec848f554d2f0d619d210c123a8982124b8951322ac338b521c5288515e2965c82ba522361721ba5e44c998748529ea2e433933226908578ab2526090602092e959470f61722bc832662d44c85cac643c28e849411024cc4255d10a2d4a508344cd3)
(k 9 32 0x9593b2aeb39252462ae42818c95102ac8b52663042a64a8d3264508578f243c4f83685ec1aceb1e4468d32ae13e99ab21ec4c94109e2ac25d092e40b921c969064945093b0952ac9987b13e22cc71334dc35c1ac4a8ae20c2d46ba361569188e9594cc878848509ea6381e5093ad3d057cb92464dc8b2663041f47b03e98210e5c9562466b8559421722aceb06314220d0f060cf525c5c9a6908439232661dc21cbb95328e1655d1de4249681c4b918ca522a1f4791d602490e1f4898832d4748c202ba123d98e17761c3b90a30436820c7925c18915c615091d21c47924a3048a8f522c1371e4a5149554c282ba4a45461c8510e3a429474b1222a6086d10435c7a8eb17209443b5a0eb1ae6243e8ae0f67a8421ae48c34d532262783ac898d71162b8d614725c7587b2342147a8872123a48a93208b1de0f6418c110e9591b26e11a899231ae1ac698992bc1ac6090925a13c9d8eb2c651c484d712121c5a84184f15c998e92ac34c5c9492fa4f43590d0da14aaa9251423d43a4b50fa1426b8509820a554caf0a52ac2ac4b91a15e544698e90494245c8909ea298559474cc2bc7a93326418c5793312e1aceb1a50b5555134bc2148985c8a89162844b8771e435c35c8b67c4843c9d6050aba3c9a60f2c485785710935cc486530415c424d313c20cef09781ecb90c112448d7f21aac87d26631ca58f214c7aa8e242133485150ae2927a8c70ca3584f4aaa42544b194718e564e927d29))
(k 8 23 0x2624a459c564f51d6a392b1162bc8e89f0f235c5984909f1560af53c8f90f04f87b53c2f8f207b53c559314a48e8f51974aca32e429e5192b0b927c631592144187d2625045a8989025c4ad86128c6b88d0b93d456cb312e5a55508d1dc6889483886b14211d0f6a79461464ed2b10a2acb90710b9284f10811426b89d9ea172046972a793b24a25c7aaba2acc4951084584a8892146a082e5370b92055506b0fa20c7a84b1ae17c5a89716631827ca11dc4a45c9a21eab4a420c7484c1057af209f2849d94f424388d14f418c3ac29e7895e4d48d969256284988f23d43b8710091f4688848720fa2483d90e31c95))))))
(br 119
(br 145
(br 138
(k 9 30 0x3da6e10c364504a390e0f211c9f9512564a4a48734dc5ddb11475ecb915b0e63b86714e11a2245398e18b51c53966254498499060be28e3c48d8a31321e48715e1cc3e8b916f13d24c28d1f172126a79475dc21ca48732c62bd2b16619c224a398e36231ca709113d264a48aa9621625ca6e0f20a70f2519724acb88771472a2ac8d10a8af2156578d12365d53d1d42a2a09554b51d04dc9f244564499b2172bd87725658c21cc716a13735a29c4392d256504acac64fcab0499590d4a48488d94f436427c9125651d871bf2d45dc8318eaf86c93d2362045099709e21cc1824cd92ac27d470af10c638b553c8e9ae16315653ca313e564508930d654c438aa156188b50f22821e4f151c3986cb0e172cb855a4a2925791b0b95dc60c578a890e6448da5230e338948ee14151cc19292366b8ac92a31c5643643c8833c429d7d30215eb78c184b5dc12d5315f1cca788f8ee14e338449ae31c3651b4f45d4a08a3ab24f4929614b4eb)
(br 129
(k 8 18 0x1470ae9822c4eb0c12bc8e95b10a26e4891b12629462835cc523a53c6387910a24caa97509529c2645898510e28caa8933ad5112f2e42c4e913b14ea09632a25dd550a71465c8539474c44fd370519d69283d8a31322344195131c4c50d1592764c45888697248898a3612a1ac4381024aa8e5391b0a72c4d70a39d64c52f14f0a51d6b79510ce1d6978b316337ea393f06b4dc8da7a6c8628a3ab22bcd88b52a267c5053d25e14e7494f13d2de58c258632ee2d4748a10de28ca788731d2d)
(k 9 32 0x13e7583645890e578a38b528c21c470d919c5984fa6e1b22d47494129215e3a95b25e5383d91d31c4284bc871b2214b925214e628a089da3a27d13058851cb95541d48915154c50857551504224468b908486858a4a2645292211e359123c4b794f0422845291313224c748451461cc3b8671065a8b310a31c31c9e93b1461626b94e1595447892527a5dc538830e644c44ca310a2952f02e463925245470e61b44286726e294598de1222e46b8a718e629290519723166b89b95e20c4ecf114d434172a098e1223ad2f0499ae09328c5a8d721c428c395e2b29b81094e10e6385388512a31cb98d10ca9d86ba9e5586b8a34ac1564a4a30d60dcac92b1724dc9d85188310e0cc4c88d2761dc470ce31c6f13728e5986b925093554b184710a244b791f1592e42d86326e1dc37849a9e2cc898c754cd94fc4fc2544f90d0fa5544c8851b24a49288d1122446b9d62bcc10c51464c43389d94e24c9597f1d618e4ec448930bb93d29c2149f156304a99412c675874a62a382e4a710a314d70e91d61ae948a31722ad3f0c50c52e52f1532d408e08e4f8770d625253d7715e7596f26227e1d6a393d25e528b30ce18228c198af25e5bc2494e1e227c55a5613e4ac559a74ec076498a70d64fc55941049a9e579ae2aa2cd1314714735cc70c714627c578b32e4d90aca565bc9894f2263a497a3a9683d837aa793f35cab26e26220ca70b1524524418f215e1ae488a72245085a8539b24c89893710e61433899142294969721ae4785394f31429c579260d74f5290b127a8e89493f26e54420cd9162314ad94f3a429cb30a731d1b)))
(br 151
(br 108
(k 9 25 0x4c44f8a8881aba52c8d9c32a6a798d30647c3ac8d93710e23652a7a27a47d592522ee3ad2d0a79592450d15127e1122c2438dea9e8496908913d27c3e8651a253c2cc928ce27a819d60f621c2f8370c628c9baee20654c438d10fa4f4a7a62a38126bb93e55c4b5374ec28c8191b0ae3c5130a307d60c2cc932e647cad83a90e2b64f854d4f51c23640cb319c53c4fb2e252988a7ac21d4d39292ee6ac3598323e30427d4715c104a788e4fc56c6723621ceb055a064b49f86718a4dc8da7a1312ee5acc195765c608671024fca790d26e5848d97314f44c770ab0a51564f9a2aa84f843a1213e5c94e0493ac2b93f0de4f4928558be62c28c788b951ca98a994f27c40c7327629e51c9da6e276b987586f1dc3389d93d06e46c9a94729627c7893f0ce53a5612d14a2269f91b05f2d40fa3b9624989f08d8ee9894b0c62368482a69697b25684884a4a4349a9551e22d458a6e13753cb993d2cc2a660c408ae3c4868892e628d470f10732946713129c15c688a72e65597614f4b412a4989e8e6ba8c54b498aa609b92696b161acb59ab2764ac2245b28e14f26a3993d5cc2345a8910661c4429562a624c530a893e5ad7b05cca71cd1b07314e1c4ab8b525a4c4b59b30f21f43386b0ee2942ac931625d8b39352625cc495292766dca38c60a7584948b90b62ecad8672361263b9731774345a86b2569f85c83e9628984c8930ce147424a760cd7)
(br 120
(k 7 18 0x12b5543b9353ac16a51cbdaa28e97325a14e3ad3d14723e488a514725612b29d3d13e4b5091092aa948588974ec0972e44989f2c4d30eb2b6a785c87d122424968a11064fd1314f13f44c34d3b27a29c8498a2ae509d23b8758b249849a5214a1b89f29e52c318b8a124ac9b81e5510e955d1d04f9d6a38418ce29c3267594f2acbb)
(k 9 26 0x81a2646c4f8aca56628d70ee0ea449251d66941849a9594fc5d55d0a4a362ac5187313e9e88e89f6642eea493512513ecc97615620646c8918a4dc9508e83597634c338a5224236204ada7e59c8693728e34c6b8f210e818b30bb3a44f8992d426e46cb11b42c45d8e929c29c27e1728d92218a2e44f8ab4749295d0f23a453aa2428564c597711253c2195b5449f8d32765a49291b26229c428c5176a59290b10912ec2c4b312e35c8994b10327c5398209f2ec634948fa19c4393715629c9d83698a4f4b48559691424f4949ae0e92eca896a16a24c438d129ea381dca8b16155214214bb4a44a5610ad9d29e91b32a2e4eb1470bb2d435c991564f4518b918a344a5053a8e1329d9374752d08996a3ac538e91124a41d4898eb5743ad5128e2e4ac925276474aba3e0ab2fa62cb495b17260d5710e2d255c2449d8ab90a55852a4a3ac2ad470d60da2a24895d236498c10b58d114a55879132b891347c1dc5394628e69817b0c49347cb313e16951c4c8499a628c4b97d1722cc51c9d94e2ba3ad710a36345a52d2da9488d8ab2522e44a54732a44c488d335c284a38494a893e52c969834dc244811370e659848a360923ac6705111251c4091b0ae6b84a80572553d26224c911424a464d2d102256929ae27c5298702b9269b9560ee24a489462a61025594e5d844d512960da9693f0c255c24ca389692e5084b94e23a5989b85a49f124bb0b48da12e9b86e23a4a4ab94b25a5184f89b8a309f54c49932328449d214e25c339a710e54c9b9c52925ec524472fa6143697516156ca09293664fca597227a1ed1b31509)))
(br 157
(br 73
(k 8 23 0x23e4fc1e25aa1e16248857ab23a4b393111d29c4fd5713f36436513055aea474698af2a244d0306d3142042bcd94943c5290a712214e3151d13d2bc408f114229e5988e9562c29889e93e28e43c409373645744393d4a4245134244c49f82ea4a34c5088923a27cd715e3649f0ea09f2bc671d621c4c89f94e55c53d672262aa3ac788d10ee21c4c814e4293e3443b8992aea9a7a1370af4a4b99133644386f05727cd7183252a38a10528ce2bcb30570e655827d1326e29c81878a7a2266b8871022262b8ab25c2a6439a60a509f2bcd915644cb50cd9b21cd411474752d)
(br 61
(k 9 28 0x5340c12128198e5f4748af16621c558b126e9e84f40dd2b2ce6389f1561b410c852aa4d4929a32e65849ba8e12a4d459922182398b3306ab86f10e554bb89f2ce5e4a494f2b64d44893715125a59d1d26221292aa62a6172aa92b1ae10e878b14a44acf100d93e182588f134c54cbb9670c73acaa8913562565798328e3c4588d32960ca59a3e2068984f4a70a751c94892922172758c898e3c48f8d615344cac8e929652495896a7a5d40829686d1a62c4a5ad225a30896a6a4949491f06390e26e5784a96644c4f8a11694a45ca122d22bc4895718e7898a03196f12ea999338e6dc3385327c878b998e21e2b89116f4c43585cc5c8af1cc589590ce6ac7594b2ce8f8a98860a759cb3084ae653c748b94ac0951cc57a565e43a94b16259c9892529e554adaae2ee2ae48b0612d5551305b51c226c99ae05585398eb7947574628b7895a1292855055534495550c743c55d7d12b0d123cc109f52c615350eb17255474aa20ca2245594f2b64d4a896754c25d1340cd9)
(k 9 27 0xd929c788b918a59c4891d16218c478d728e2bc12a5393113d3653d2146094e1b24a85389a0e61784898a12a5889492e25a2b8a3a9e59847a0635c15ca39614dc1624a54714c4a42c55b34c51c8907904c4bf91d2a225ceb2ce2bd5326e398b117223c2c4f125ab793e60c40c408af14e3c46b18e2c24ac4c41ad4711e8188912b2069286390e5cc51cb30e9091424528d710916275a7a3c41721aea09b2968929310a713e9e8870be4ad5313510e35c758c115ea8847ab61b256ca38b308125c2c46b10e2982069e8e929a5545c93126a21cd588193e59c29d250958e95bc488872a25547516610e758f112d56cd927e3984f4b50e61544292d2123a51d14f33e57cdb96f35651c758f1256234a893f4a4ab0a51033ac59c1f4c18eb40ca892d25256c214b323a558038ce137364338e61dc43858cab35c2c4d30969a66283598e3780b9aba848e614cb888d23a67cc18af35630454d6316a59ca38b11372cc59cf12ac8794b1a68f8948b327e35d13)))
(br 85
(br 175
(k 8 27 0x54d3d1261943e8951a25b4868b12aa27a6b898a6a1545c94f1634743465186b27a29e54cc9a1252428c58b0613142495183224b3a2a1ae4f460d154a43a44491d2d415cb3109262608b7a069b8f114e1422b2a88b909131c948a995111515caf0e927a428244892d44c4d913130420d3f14a16227c9f9ae09ba2a4f56328e60c4748327e27a6c84f56318c364e911d6cc2b8ab8f62c65d4ea98527e28443a82146cd82ec6309e825254732523a553424424688350d118c4f458aa627ab68c128e4fd7315914622a4753d1d20bc589570ae90e5454740d2b08e92618c3d87312a40c4785c94e61c4d4eb11515e2144a90e13727e4c57531c475671674a51b)
(br 181
(k 9 39 0x23a2124549714e3043d8573461f4528c726e4c45c8e91633c56f2f69597f0864d418c37a7e2bcc988729e55c949672b618e0dc454454a692931684a6e3c41ac63aa21622195b15e21ca30972ae4dc18ca72b659c4393f54c28d730570d12ec8e8271466fc35c6f12e4984ac4190960cb9895aa60fa438bab222567488ea7a24c4553525222a988b78d757428d571822129f96751c75851828e5c8eb2c51513f3c4cd8571061633ac8d2825b4224a4a3a2942b28a9751e22c68eaa623a5789f8a72d21944748924c4fcc1058d472b2239292b64c49f94102e28e138af0a39b243831a6e1464b84f4eb15c58c418972ae67c57aa623a54c934242f6a995513d58c949351d6a88499870872ce56cb48c167c4253f26ab9a3e0d942447d151824d4988a3a7e1f45c9611d253cb304ba565bc55c9a98e22a4d5470d9554474a721a3ac5bc6386b3561b253895a8e16f4ace94c451d5313524cb3a061064c45383f30e5fc748c71734fc32ea79832c65fc7590e1769a86f08eaa6b38418a99ae24d290b1a5654c49a3e122ad82ec930f659d370eb2cd1b)
(k 9 29 0x1b26b94f24a5748e8a0a124548193112d4fc4f835c448910d759c9289f364ab86cab25243648aa6e26e6886b89114e5bc988831a22cc24d1b4241ae2e825c5d0c62ec1988d42468a560974ac6893f2ae59c9b8932e25545a8bb47c2aa8d9d614e53d1d11d083244f10959123ac688b33053d0ae9e8b8ab65545095d12b504b18c708624c5386c957142674aa8b52d253d6f1870574dd5114f3c4438ac9512c626e4f5750572bc6883d9b22d4aa8f147c27a8f92b5344553511511f26a9ea620632aa2ed6f29e5345a93712620c9a9ae09115c3451f2621bd3f1d627a819670b192b04493135c48ade3acd92ce47417629d3d2b631d0926a1bc4c53f0a747c24471135256b48811a228453cf146c950ab93f2c6298bb13e53cc385c93115e545372ce11f26eb18bb18c5384b90e40c29d1b11b13f5bcad95735c24446c929b22245a8f12064984b8870de27c5d8c12ae7596223e55c13e8488493723e1c4a7a5629c25d3f20621c7891b2ce6c89889f2d412a398830f6638a891b27e4b45397205e5691768f89f29e24c8da124b51d11b1b24744f9d67485c9030ac8d9454ba85d55926223ab195b24462d570753a4ae929154344454b910c544b506c9729682152d1725284ac505034c446a7e27a608958e91727883185d9062cc22a5a4ae88d2eca695b36627ca31262ae969292622924b4a08832a229c4393158c2b24b4b189328d910c194647d251631ac24a9ba7a2563649e86b2c62945389340c2a243a7e1b228c5c8ba97610a538c73a50902553713e3189313d5ec4acb12b61ecab8872e620c9f84335c2c68f94918b2c45c96f2aa3448696129e27a494638d75cc2c58313d4743d88ea6a56c948c5a6254c9689f3ad47)))
(br 79
(k 9 31 0x13d2ba69ccf9690eb454578c530e53c41ade224748b11514a47894b0a58871ed4715310e6996314f28c0f629a75b2e4a45c9a730e538e614cb48c51123a45897b29658c418a307334c5cc5735eaf83ad531a658c0d935cb194e1d4578c529e3a4a3ade58444a5a1ae35852c9140c0d95c46089530e3aca59a70eb35d6f25c58c12a7591d252234a594716214c44aa653c488af1465d8848a7aa6194448a9a3a2d431aa99ab30e284928c13365ec6b9492c4a8858ace34c9496f0d724a25aa792923a23abda7a15127a06d4249e856cd924a3045a88935ca8a5a2525caa633e989ab2de47458ab20969b25c4c68a52f2a99510bb3c48e9d227a5b46b04f4d7494328891d21d29693140c1092bc8e83327a23a424c38e669c5292d2f65d8b91ae6accd96f2061ec2bc6b4ac2b68a92525634cd99032524f4b383186e5bc8e9592da51831818d091e223a424598332625655321a5d86b20659c9695b58c34c2eea9b7630eac87b16656cb384aac6206358359720630ca1ad6317553c4981ba565185990312558c988b916a748968bb2523c48a86b9632453d51c56c5189e80662b9312c62446baeac98b90c62d4a389eb7634251ca316f125151156b42628aafa284475670b93a4949595ac2ce54c4b47d1634ad091472e4358b120653d4b4dc4d447456cbc87b1629b8ba87d454a894b0794a44244709491d1822244789924a84ade58c2965d9d629656c9714f69d5309359c06cb90ce21c0827585885186f2ec498c54743c44794a21221c699a32ce948488a32e406c4dcb92522c47b10952c106298931a63ac519632e2304b98b1495470a590e244a78299721945d8730ee25c49a621d616a23a20cf14f43b875ad61cc968b913d4c4a714f30e52c988a332e58c4b80d969c849510ee5247354c438891723a45894b29e58c418a320665ceb4ad0f0bb1094a45bd3116f4b42a294ad61121ac870c559d13)
(k 9 30 0x23e3c49f88e96653c9492d08aae28d8ce9a604444d5530e2aaad85792a23e162aa92d2524544fca788923e54420c912262c4c3a362848708992e55c2848340c34ca788743c47446c4f55b07a505551a62aa4a98712d40c53c69a1e5bcabace13d4749a8c0843a3a57d0f2b24944f5310834fca70891661f4508b88cea3a4a4ad9311b24b45711d59c748952a243d3710f1dc2844a8b13663ac8983150f0d91147585285727a4d46ca2622a488cd9555044f45a91325a5451d11a0da1124890f2c4770912cc2b62548988f10a3ac331221c42f9252a246caf2ec1128484b43e8892bc4c9312522c41e44f49514a5ecaf9352ae2c44f52526218d370ee2b25d44487324a8786f10f1122c49710e6c843836a262545894225a818494d929c25a9b9a618a29c85044a260e6819372448e9ae029d294f42993143cbb91d05a9d68f94f1461d63a8b10aa2947588d0ba10653853a128783aa7e22440c98aa61ac28c449265844b50d0eb27a2e428d1d2a62544994127e4b4f10474a724a8790d23e4c4b096a02394e314a31515c4ac99d03653cd98532062d44a86b2a62252b0ce1463648a88f10654c184991122844a8418ce1b28190d1d623a5a85a8d66390e0a321c508950ae54c8188107b2e48685191e2d45888f96630a2244990d4fc9112b1e231c479772c25ccab9631121e231c2b8a11a22250f0c740c869530f62cc6f18212924c9f8a517258c3391f1666989e94f11e244508a32c23444490d27e5d80fa878b526234cbb16922a33a6e2a65bc224d31d66444193d0de4345c8b525631c2d4638c10924945d94e1623d96735d47))))))
(br 105
(br 151
(br 73
(k 8 21 0xbc10d0e63e8c50ed1d0a532c40d6717643c1e24749e8d15c4a890312d23a40d5523614a878bb4dca386890619c5a4448650754a45d8be21e474a89470d620c5789eb2e43827c5d8cb2d42f91f21e46d3115b23e4a49e8948f220621d4718210e47c3e93124a508d11020af12518a294374dc1788310e5d851d532e665c4195d2ce55c43a1e848bc8831e2284a3841a1228e9486e54721c4f89ea7e47451d3321e7a89f84f93154c1041044c8792623986b584314588c10e20d854c7322436e4d5530e63e96f28e17c94885276b090f0e21ac3b0a11622949aada1622646515514a41858ae624a9989a9021222bd0d1333d4d7)
(k 9 26 0x2364dc4f95e4242422568f93d21a4dcaf0c64b84f91a21227ca525a13ea390f0b935c4244293214a51d331821225a827c8910244c24a9090e614b793503a972968610af1f44684b5352649884496a12e608379510ba5cc438249121cc23a4cc8793f545250891e24f88da7a13e6084496a489620f127c2c4849126585889f09687b0c24acbd9572422048d8cb2c4d708728cb890f26647c4894212e27c528910d71721cc8688156412e94b660daca8b519641814c9d913256508650e22aa2c489044962378998fa0c23181ecaf16220ca391a12e284388892944245091d544424850359621ec8687b21235c9d89727e4493523a69c438bd8874ac4ad0d13d3c4af1424886b84395e1ae564b10c61228f8830b117211c4087b09e21c418de47425ca510a3984f50914209a589322b21125c9090b151c8e89903d92e428439424352d1610d63c42b95523a2244386532c878788aaa421728492d2264d45650d10d4749b94621251c284589551329484b8969214a4d70af1cc424aa9e21474dd1d1294cc868948f12128993e6284b9312124ac878f514229448856cb108e4ec9f09760c1628f8a125643c5f0b110c25d3307b19c25c4face1222c46106f0ae579472cc294a3831a6e1ac3384346f35c9482446f04e61c2786d10a19c9295d25a204891a20bc4cca88f117c20c4f91a0ae5989ea6210227cb51821122bc43881166234b114247cbb))
(br 157
(br 73
(k 8 31 0x1ea13d2b243ca489925a2155335c438af14a52c5189111d2c4338aa92e2aab383988f55c12247487898902bb98747c455470890f524a4c4aa8a510a51c328b896a3cac214251cb088713e848b093d296484a38a31126283053d07ab12424b399f14a1cc890b22648e94718527a43cab9611e42062ba961323293111520451cac8552624b4a596a0970aa2b8a110243ca38cb1821dc5849e96726a264329ae4c4689620ee27c479670ca264a34dc9f25a6c4cf96f266524a898d10e47ca390f2ba49426e6ba2a554c088a8792c49894b1462d43983c95d09f2d4a50aa9621cc3a8b511e5788508907743c408994241624f887242688454d71424845a9311a260a521331462444a4872427a890a3a2c4314af0f5292425610a1304f1)
(k 9 22 0x4745c8d72bc4ca0635caf85f0e21f44493316a5888494a284849211ea304b39514dc574b908e204788b38e64884888f92e6582456751c8786587321e644a38b510a19c528af0b54544796612948427879113122588608a521244c4891221e1d4b912923c8b04b9622446294618a2526586596208e25ab087d0ea5185083698a1f4968910ca2e845aa6115162a38a3b0e7885c8e61625a8398d722428c8f15b0b9314989630ce23c8a9292565790e09132c2cca108b294d38731ae172284958d72ce2a2ab93f06551c188b3a6605d3144393f0ca658238cb69c2e46f1664b82c4972245a84b89b92240caf8d72664fc9595e2585885f0ee28e6b88b07732c5a8518a38b911c6b9530be1dc5a90e0a310c6f11e11a2c44591231825aad9472062243e89107643cb11254245cd2113754415e2d24492121e9493d1460b12248e9094dc0bc2b8e68a821e21c5791248459a5228c4880e04396a5544496213448858a422148488f5842244a4d71229985b52922a2ba848a11822447a97307d0872c448a8e0b54a5610b12522525789121e2948e909226b785288f4cc23c2a88714a2bc488b31e40f69b97f1cc7506d0aa28c9992116a2145cc991823287a8a110a304489131325245790914a78844cf116921428e969091b43c49118d2122a8579130a34259f04888e8785356127a5fd2105792e39878ae622635d333149f))
(br 79
(k 9 33 0x22a6b9730f64744c8d11122445293d04787a90e4d5532625f4b7a1e266b38948ca52cb5810e35c9fa8e5ac428bb1824496d2c64cc98a5608aa56a39e2122518438a3a1e3c4c515e1ae9086b84b4d754cbb92112243c3e9621cc86818a45444a7ea988f40c2145a8a392252c528694a5424578a3a6248451cf504b0474f4a58732ee0e68e81495e4b458884a62484bb0af0af2c42c4d74541822844788516a6b855122294a58578a99128487323a1ae3d5151d41e4968a489090927a2d44483895e305290af35c4887a8651a22bc3e9690ee1aeac8894cc4cc9754c484bf8af2ec0f21f46baa64b4b7a3a09f9ea9489aa2a2a68e8af5ac0e22248a9ae2d4b103c8f5565310b52124d49688f23a4f44a5212d6a592606d0a127a2250921a454328bb28e58c99871132a991d036a5a54444877116264b11092147898a06e4ac988b128d372260c12b63b8c3a6251cbf8bb90959c4fca5a261cc879030998f52aa4949f9491323b92914a4248189f85751c8991e18a868ac83ea3a1260ca7aa4211e2e89ea120aa2bc4f5091824552926222a344a313211d244b120627a474c5062a6640c5bd5144c448b193322a28c9595b206a3a6e24a484ca97330a5d4b796122a2d47914a1d43e9671323144497f0ca2bd3310a424488731210b12524cc930a62667a8a4a2a4c444a6e20611e99a8e1152c52b10321c4a42253744c5650d35d5f)
(br 137
(k 0 0 0x0)
(br 81
(k 4 7 0x2c5774242e83126232c5a824d0723e4dd1d)
(br 89
(k 0 0 0x0)
(br 61
(k 8 20 0xe628e6b9622d4908579ea43416720caf11e18c458f20b52621c43c88b54c418f511e658491914241ae51c3e86b1090e63149e86b24435c8499618ab58b124c24cb505892625c90873454b190d28424c5a8848f23c41063ca425ac1386311e40ca51720791220a506f51c8aaee848af0ce49849aaa264358849962c4252a988516a2bc8d9ae58c5c9125c55321e47454d151125642bc878313d45c890a1a0ae1788b18a58c398a38730de2bc868b50ee43cd70a61ac264174a117215452873116244ac86b23c12c6b9472c640ca590f32d5f)
(k 9 28 0x10e5d8992ce55c3a8ad9220ba8784498240c2b6878874243048498110a5a4ae95115e6b80b456cf52845287a95e26e9885da9621cab89710f019a6257ae21ea2d44c90f304818508af122b38928c121a22440865132554428870c14c4529ae3c86b91a2622048d8870be2143890718a4b48a89112e1091e48a8b51a21e8cb0ee35c60a3a2124a4478710663447885dcf5019a12399090cc174570ee41c8794935c0e6bb8361ae1ae7a9072923149a8f1244494849961965290d06d1161ea2b861122034399121ea4394205535c3689150435c438848f21088488489e468488d71a23c58110925221c3293505d94259c27a9b9ae41ca48cb3d4a5847afe40cb88c55b44f468aaa14221e448811825a84891b25220c868f10ca23c6895e141424970ac9e23051d48456c1dc8e85f0ca6589707a40c9490721e1314cc1f53735c2526b98a23a6884c94218a448f12c422a4b8c506b8174d712921c9693502ea9a9e8ae1ae0d96717f0fa6648786766c1b54108b1ac4cccb0552d42362b8d7244a124c5d40aa21ca123c4b93d2064ac12c4391618c3290f4c41165d8891252120f20ae4393f26abb92d26640c931415b419c43b1609621d3110958c1125a9ae5285288718a8e84391a1225c8448344892e48e91b0e22d46587d0890ba1b45a891159494930bb1d49890f0174948b92b28a8b535ca109722c27962172264658589263047888f1bd47))))))))
(br 98
(br 145
(br 132
(k 8 25 0xf10f14bc969290c751c2824ec5655147424aa8a5e4b4ad9465bc2e25c8ba1462a892ac2614be8992daa88932de284368f12c656c968d628e4dc51d5140c2143c52d25447c959852fa40cb886d2b22ec638892a256c5cd253a42a265c969725bca985c9d213b4947315347c328f112a5044accbadaba84dd2b2b24ec4a97932a2a2818d2a9e234a099d0ca4a4b898d30a5f4d908f9d225ea8a7e46c244a092d27e40c28c5d922788b323a24c9692a1426b8a71372bc2545d0cb2762849f92d0fa184870c73644dc254c726454c6c89228e4ac268bb0d635c498af14236481b061613652913f206c891b1472764fca494101b14cb90952251513f44c54c365412765249f91b2524dd21)
(br 108
(k 9 28 0x2442448690310d58ca30af20d3f2425c48688927a1cca797f2a61ec419771264f823a5626421ca511f126598a889f1dc2562a29d86511a5049293d266454969462644a89351c40d0705c95f25e9594e28215524a44c388652be5c88d28c96889132254494a511f21cc70912564b4448931322544cc4ad2d23e5293d08913b2941acb91224f8a79470951dc6389154c2c6a690e03127c4c89526620c5189327a51c4891a122898234b92268689b91b14e51c95a5ed2812f21d4f2ee12c498492bc4dcb313d1bc8394718e28c538632ec1765187b2a64845984888991f2565188111a29c564851665c84f88f9461069f863a062544c8d49664ac054bb09e4dc49a9e1dc8db2e11a2e23c49089faaa24c92a262cca389f25641c8d8775ec31c4984fc9f126908aa88911a5ac9f89513f4342491b2bc27d3d08d2e431c4990e10d2bc910c72364c86394a15e27e49a260872444989594e2bc1cc6f0922145648d2ecd7)
(k 9 30 0x1591ae2cc439724bc5653f27a0d6578aca3a1ae4749ea361728989788b2364c86390d0b12e48910d18e2845190311d2645791363422c2e44904192b306a8933474a69412e40c88e9664f42e52f12a24c2e4abaa622421c9f27e0fa475132145d8a98358da57812b214a313e4bc589722845d8631260de8988712a4745505ac992264fc3892f15e428491622845d9ae2952d02545ccd71334ec9b86bab29f83595e29a8d9221b474899b3229481aea1032e424414c28d2d2e4c71034dc4989da0e226578a714a25a2bc5c9ae14e8d8622360a257828a7e5bc8192d11d1f4474e914a3088e85443790a21c3197116235c4f8b78578d62cc9114a41cb915923a0e4968c72044985c91d11d27c528812241ae29c5296f22631c4383929eaa92d1845085d52d15b554e90af25a2843685c9ae5253313b09da922e53325619d4fcabaa24b4308e95341592e57532a5b4598a714a534b0848a924bca08528af4cc4092d0b9284172baa5626e8ea1a09118e4492d4f44fc42856d371aeaa858a7a2ec8694d1466d4508a54a5210a70911cc8d92d0a72bc5089901ad2127c4c8188449162842a91b2ae26e5788198e4889092b29c21c378b228e6849594610e29e519060c710e488a718561c968af042a065188fb3a8e972292484948578812c49f93b1423b89095726e51c4093b14631c214992542bc2a26391b1324fcad9222853d05792229c244b112614e508489961425d9ae8a8a78a78ad94614643895a42242b890714e5c84892a4bc52427c6d5712e4b185792d67c1ad3f0a718e4dcad8a3166a384389a092528815644b42054f4a4294294a325e234498950c2204e905794618c3993f0a121c998a7087244358a7a5e25452893102868ab9762a227c4893725256d130bb2b220c9f90725631c538a13963a4a39734f4f1)))
(br 79
(br 157
(br 120
(k 7 25 0x12b2e641c9094f2e457896b0e544b1972564b48a3a9606cbc94921e2a2b7895a4224406d1528c22d531962422ce578b12cc3644885924c45496a662aa24c99a5e25a22c4b84b96224ca594726621c50a5214f26e96a261b22de958c726a284bc9491d221c8793328e9e894848a7a4b509)
(k 9 24 0x12227a01b4f551424388b10c3aa2ac8214932247485996352425dcb0852423a59f1210570d55f0a705e06c28c848d656c498d72ce116294578b3146909b20af4f45885529a0aa968ca23a4b4929152a235d470398d924c0762cc388530ca1dc8a92632c572e61243656f11d4cc2c4a754c38284884877164749710911b2959491095846588b07128435ab65187b2e6488930220d654d6121e4b42a8438931691ac909b212e508a71cc244399621962bc8e9132c2448428cac48ba8a525a0e68e9132421b474a6a04dcd92bc5713744c4389b94a43c8e89b9221224756313d52c1ae48496a6ea8896a8e14a998655b44ac2bc731514bcb694d12f5542453510921c454d712552c3291327e43c99afa1624249098921e5448a8578b121e29c4928e12e234539353644b4991422424d5130d927a4b4aa96d2924cc9087115e3a4850249b2142364998da6b81f4d9295291030a3266256c6a2a15128d3f0af2cc4550f12f10e3a4878ce1224bc7492927e4cc3114f0a31168a8aa1352e6459291460da27e59c6bab64b84b86b0ca2a848a2612e99811c912cd2116116751c51d25252155090248ad96d22c1f4a307d51c848731b4c4858a2a2bc52875187224a88b310e2652d0998d716656c2b8fa116a38a68ba1049a88708b1ae4cc3a8870f635852d352564bca992214622ca5045a42174893642062086520e364a72e419c4487114244c368a39333644c86512125a3648a8a109616c4a87b35c818e911d1ae58c9e84b26a5cc998712264b4424d90ca4a4748d60898635bc1d85e22628c570ba3a4338318d607aa587b033912294508991d244c46a064ccb91611464ac4494f12a54c6590e12a122bf87b1cc2645c8cb29cc7))
(br 175
(k 9 23 0x27e1946d26a17299969292534868c723a4f423a278998258d65c9692de524c3863a7a4884f4896241551164897227e9e8aa4dd9f25661c978bb29a5643393f1462cc999b531264d2908706d53c9e91d3a426625e1429987e5cc5d8a7b02266b181f8439125cd130b952ca38a3913155373761dcb39410892669098525e4f4b58bb256ac86ba9224a2e46390d2aa61c9792b29251d3f2447492954423a5c87310a5d4948a52568783982a8830d621c9f820cd722c4ccaf2e44f43b04ad47282524b920e61c9f96f56458ca10b907b2445d8a32a66384894f0b94dc5d9332c61cd1d12126e494b48591122549e8b11ae27ab19592662b29f9291422489a91d264154244892b24fc948af2151511325643c9991511558cb48e92522aa2e444cbb26651d4f1134f44cca3a6a788999211465642244883b8e626e2b8b92bc5388713351c2e54b0429ae8183d8b931c266484d7132224a590314e51c638b90c42bca504a8872bc368850c624cf120e12b20c5d84292628c2aa7e1632065b49592920e30e8a88335ca7844a8e45845a1e2b240c398b314a24c673642c69b861d25252504ac8455874f52b16364cb384ac9517256c214e92064a4a7949296a982bd3d1ae21c59d1525632c398950d65ad3f10312b58c8e906256524b194743c2a69b8b913d40ca58a9a1e4a4b6a4213d1ccb58832b652c54c9f94927a20c3583133a928b92065b52f07714228c4a9212c215b13c0e690aa6488e911252ca38878ca1228e92618535ca799f2528989493d3c509)
(br 151
(k 8 28 0x8912d17b4dc4f4f144c4b4578f1584528368ca0af12e4f4d5847554819b21546588310e2b97313d4cc428f10b956c5551353c146aa8ee12d242544948f111218d4f27e284bb0a889753c8692505e634b393d2de4fc35a5643c2a2a79671b254c5094b10e4948786b16610e9fa8e29c5bc1b2398bd8731c4529491422444486524c2848322632cd70598a70a71ccb917624c438ce21a2ce51c999724f49ba3a3661721dcaf06b0592bcbba7a2244ad030bb43c5bd1d13d2061b85c94e51c54c658bb21c25ab095128252412499112328a393d53c1ccd70b692e2145083b0ae29c8e8990b91548301315e53c9689509e92d4dc4f52929643c5710f194254a1147474819261ae4fd1313d3c509)
(k 9 23 0x35c2e4a718e1ae998871765bc18e5c89110a1648482c92a21c4a484a7a1727887895521256c43915524550af266a582ed9f43c0aa1d29b93367d1d08e9b51551309e9761214258d2aa2e48684252d4a49a884a5625a7889fade1374945c8552c64d49490d25a3c55113727e8a8ad8f12e23a45c92d43d890bb8bb14e5bcc09551325a496a7e45452d3d10740c56d0f256b98438226bf8ae40ca58819965543db2e58c8e8d70a121226e44839922454868f124c2b62e4849134dc24d9329658ccbace24215cada0e21263815d5b43c95853c4492d1324a51333e524a094b1512968496923a454b388ea1eb780ec1797212232cd721e4744c84990a29478a664b8498892ce2253727a4949fa1212a9989ba964842a9590771c44a4a7206106638a793341c484a78891291648392b1212de4ac418a722c0bc7b35c4dc1cd3d43c12b3a473264424910a7a662cc398471d21662b90f26a4dc6384b91a266a58a71225c8a590e6c8458b192213d31c14663a5a4fcb394b10614a948e94242c6848e92662c47d0bb048a56638672e658c870bb0aa2fe59c9b87d296488711623a51d09e9ae3a44d4588ae146439331b436461c879032824dc35a2a4fc19d3324a2b22ea9a9672e229e9593f20607d53c8190f166264e90d631d2d02590322ca68a79062564894b15422d1d0d194610eb18e923a1ac4b5034246b97225a4a4a094929a4d4998c714a0494b42963e8891b4b90e22c4a88ca24a4cc8e8d74348e93314e43d511264fc4188b096494968d90ba25a439091664a4328948fa25231ce92140fa2448a90d26a5ec9e8a554c68ca32b626a8388393558c53d731634fc4990f1714cc948953c547))))
(br 151
(br 73
(k 8 22 0x3a41ae899b29684d4d719c364551135444a86b90a1ae408196a98812062edb32264884945893512a294d7176244598a34844b50d0bb46c28c4dc3d8a30ce48a3a2424b46ca9602b88935ca582b89e2cc9f91b0764ecd910a25a9e84b4732c44191d236aa8b32ee5b4ac9692c2494418bb26a19ca4844a3a21aa782b9ae0ea12e8d8a64886c88923a3295e0ca2eca486710643ca39350af4f4b09e2137244474bb14235c5190f2e2364928ab8364d71cca788328e46ca589e8d716667d0f05747553043c734f46594f2762cc4194129655c8e9471469685791b4fc21e5088794f11a6ca5213f2ecf105787336454d0f1d232c518551e23285089123a1accf9731d23649491b48509)
(k 9 25 0x1220731326b86d25d1d25253c9e91b2263a4a98a785328e17ca142451c4cca793d0a60e6a992e96835c9736444c4f35c9486d29655c9986ba8e3641ae284971d44085709e40d9103292e13c749060ca20c1948e8d928c770a512d28d0d0ce0b928c2549ea122940b91cd250d95549e91b25a0e68e93328e4b90d10627a0848e6204ab91b25c41865276a996721a6b94e11b0be488730ce0d9424470da172132474670ea4283286c88e19ca70ba1464750d2265985c9132127888902c8d710d44c972061443383391220c388b30d92aa5193323a29e424788b30e65a4af8510c228c850a3236474485031131ac6c90d10d17244d3313d113544d708923a84922578488398912845999605c94684848aa62043592102bc8eb0a848d714e204909060a1424cb10f3640e6488a32ec2aa364bb8730d60ec9d95e2848789119651c8485094929e9e8a73c4868a78788d91724ed212a244c8491d27a10d28c990f1242b9ab21060c65d8b9146172a3881162264508a727643c4d51d0991621dca893f1122848990f1766b8508a394665a5a15514a3c44094725a43c4c86312e418d719c870a32263c4448a128e13d25a5192942425c4d49293b25a554a3946a881cca31ec1e28490626e44c6593210e3381cd0925a8e8b10d906712b25c418bb0f684884a265984b92b10e2f6598732e4424438831122c49f8811e2434584438892125c8cb0ce27a43c9693f16f55c448cb4ec28d032a623a8988e04247b036a98891094ac3b8a52f660c2986b28e18c9721e4cc278d910a20cd70848b911d4849d92d28c9f8abaa64cc2449710940c1069ea260f61ccd70a8a0610cbd91f2663643696927e4b42950d2522344b8950e64485291310d224bb07115b2e499883176184b32bc6f))
(br 157
(k 9 24 0x53829c7332c5555b1422b68788e8a710c57857a5618312e474ab894ab66148797322c508a6196a38658c71ac2bc7d122c393f15e1cc239672426ccb192b0590a615e3a90f1965882714e0c22146c9612822455b18515eb887d0af2342e51d28c58c51ccb19c24229d532b61ac4a8891422c4d701d54f14655c47cc7554358d70ca25a8e88911f32c84a2602a8e929c194b118c154a10509964884b890922598898b309142422cd922aaf85390a24247c748991421548a92d0ea4a45891d28c424878a53c428444ca0946474408b11124a84dccb2522cc2cc4890219422cd91612a61ae368911091cc9707309935c4490a23a40c4393f28c424f16cc1642c4890570714a4d90ea1cc848e90913c4af24d4f0a52124a224c88489261cc9692909695e1ac49aaa10e4284398e18e29e4892e18e3a4990932c45084cd4f15e266a384254f0ee544508b915e244750b94841d58d109174a302e86551ca70a51291d23a8851322842922c91515e4f5090a712c2986c86ca125984dcb319c14284a060f12dea7857a121ac911020e6132538848a728cc70c717129cb38e912160cb986b1465c84585c95e44a5614a16710329c731153c496a564cca3819d4764428c910af22563052881266489961e22ae969332425cc328891964251309eadea393728c898290a321cb986b040cc7424b985310e44c998aa14f28c909d2132a987112628e2e4b312110a408518812c42e427a39b225383894f2bc4844884392e10e639962a62e43988126624c8947425429c4d45d09753c578cb126908990af2c424c3650324429c59d3725232c63a2a0abb2215e44a063585390e12629c659155cc6f4495910894b4488af2a232d6305d11232d1335c7b)
(k 9 26 0x2043647313d0b24344093322a2246c92240c364951321322046c8550e621c328890ba4b82451d2c455c3b942122428474890e61747489515c5d92905d3640ea6e4cc2991b05d91d0ec8708720c26e5d9290e6868750ca5785986c8b34250f11d41c12a428af1624348194e0890132542a95e0972c4468752e63688b1372144390f0b129c4a4a506d12e508969132642266c929242474438a543436481084a422949a8550ae3644c881244d709b9610ee5d8848b1244879e2212212538f110a1ae21e5391b23a1ae588f124c35c538bb58c35c7886d10a58c3d92b0b132c53046cbb3643090d1e21b44288b1ae4185382c44a9266b94209722cb902946346cac85312a4fc5090f2565cc20c3187b0ca2246c91d02249114ca50c21b442aa61ac658bb31c05ca2a3c45391624c870b925632cb39714b49f89506205d4aca09b32c64fc564c721e29ead8954242953728c1026b90d4cc12e6b88da12818255092cd47)))))
(br 154
(br 49
(br 73
(k 8 29 0x6588a9462cc4a86714e294338bb0d64dc5a9221f42045d07e154898710ca1cc4388983992221ccb12a1134dc6889728c22648a1a1ea1154ed0f0ce20cf108da7a5283d4b11062943394e3c8d7032d131cc598f128e20c3e88f94a19c7a832c250811665a8f524425428c7122c166758599221cc438a520e1ac970831ea538d726424425e2ed3721a20c538cc9e2344989152061e24a8f223c9f04b92228c5388f0ce5589089927a1ea4694f0879d6588a58b127c2c4ab09922a6b88aa62162898468b5345290f10f1294ae8909d612e9484eca52d41f48b0972668991f0eb23e4f49987914a574928b52ec1e42ec51d711f44caa2236989d210e12a29cb10e21765588311e2cc518b505a87315ca50244b34bc51a261662453b0d714e46828c4a873294588710772449f1133442c427c6b8ae102599130d64345182b9a219454c870b32ce4b89789e9312c23992921e46c773acd9)
(br 85
(k 9 27 0x1151e22cc3991f0ce3acc891b0391213d43392b1060da6b96716a16230a524bc988a514720e20c468470ce35c1cc8b08d2420721f54f1544786b0824947a81caa21ea2a22628a8aa266908519d62cc4cc17ac61ac5306b8fa8d92220e0be3692112e1c48b01c8aa25d2d0c191e22c3591b2421743986d25a19438892588a893329cb89720b92421c44692d2f2524b11292d4d11291ea3c44893114ab48589332c646c950948912c49f88b11a094418670e24c4288a714a9e82347d16a4f41c89113d254978a725a20cbb020c5a9d6a39371721e24b8a518e172539313a42c43d4f11724dc528d70550bb46c999072ba5e4818839e24fc2ec4d13f15c23d3d0b15a43086b2441746702a8950e64dc51a2a174b485c9293c459858a3612a3083c49996234a5c84347c1d46b27e252968d11d219c9711529c5906702513727e4b49f24217cde9412f6434339724f44f4538e60734c4969212944fc4aca7262484638832aa2eca3aa611a2445109291558c9e9832e620c2c49e9414cc4f496ada28e4f45c96127e2c4b9a3627a9088da626b857cd723e18946c8693113e5049f83c4b94ec99a8e2628183996628e4ed530e923e2cc973ac2ea9992114e4dc484aa9ae4fc969514bcd9)
(br 79
(k 9 28 0x911371333c415c454f110e1cc748a52623c8c70f107a948488a60fa3d4d12ec2453b20635c35ca89371164c4a39672c6344959721e22663d4b929c23a789372623d43290d1ae2e468a5e2648982ed151d640c969510ee44cb38b90368fa9d89720e26e6b835c89aa29788f0af987166d5a5214b0da1f46b0970fa5983ca7a2a694853d5127a4a4b191321e518b595320e35c2a9672f223c369294b40aaa8976cb83b85ca5e1e24a8bb8fa23c23d070b935c2e55f2529982444725e3d4a888b2964b42a9332e45305b35c1e82a92e344658650e22ecb485c8f52641f4b516625415425e5c8b32d248a9216a748544cca922d48e8b91760625185c9162cc949e21e24541ac369720f4948b51e54702a92a539620ce11524aba93113d3a433a7628e439672421cc19d970951721dc9094e12b6148187724227a289ae52c3449fb6228e57d330d71e231c14cb9132434418732669686b8a713d20c145310d71cc29cb354c40c998a34bc3c42e2a38832c64cd2b21e40c6b84aa1a14a6892f1331cc22cb88818d10b135d4727e5c835d531dceb1312ee4a43397f05e1ac9981e4912cc5388b0a64dcb18c72ecd9)
(k 9 23 0x6b9721dc3887d12a4845285393219c4586b88b1d44b4b30539ae5a85391532c25cd10a53a412e28c4dc791165886b97219c910750659624a8533c41d47498e0b32d435c8109e94e398d114644c758479e22e4639b22ec389623d43b86b12b21e1f4951153442c4e909526423a5d90329c419130589e22449487323e1b42588b2a620c359721292eca50b1484244254bb2d41cc2d4a71492ecd705c93b29c5d9311d66c89d8b10d90da4a48f9464b8a38a331c2d4528ce4394a4743a88d0d61b49987d29e44c3d87586f2264889f92d26e1d68991d28c1212cc35922254788d11e42d4529d221e1e25893209124253c9f9311d64ccb111a19c529720f24185188e90e2eca70519727a80e22c4733644c8b935c5dc2a646c749732ec870d640c245131061d45987b32c23e758a51ea3c41bcb90d61ea5384a92253c4ac8715111b51c3647327a1bc9993f35c35c8306b8f63c43689125a11ca78b510e3442987716620c6725d2f))))
(br 42
(br 108
(br 85
(k 8 23 0x24c288a989310625e4395e2624786149890eb183444688f0ce0e6498810daa78650d640d3709122aa38ab851cb12662eaab91f12d4bc51ce92ce122338aba42a79720b914c15d332061cc4989510e2aa15e98a7a17220820953294328ab8af4ac51c2349f3453b0a531c8114a5044f89106f0bc4689092a4c42093d0f621c4cc6b2ce4bc4cc14c33a9e5c85b53346c4b4979332523982a6a7a422369e88720c25a5d983266959ae20624c338830f612a9884aa565043684991a27c35cb10b25384f43d906234329210832c64389f16213e9d8909ae54c978438931ae22c4087b08220c99878a9e266a38a7b3628e3284f9a24341ae398531a2a988d865234950a30ca2bc39853c9115c4fc8308359c748488ce0a69097213e35c5d93300a504aa85929ceb)
(k 9 33 0xa390e2952b05e5f49484f0be4dc3b88d1e21ac368d71642593308b19c3a8910a653c3891312f1bc0f644d2f1465782889995e478519a20869d61cc8711612cbb0d70a33ac830879d615e338510d623c2bc591022c43887522608f1065ec3895e65cb9947065434d7035d3710e4c48aaa6a789109528e27a6b97608d35c4388112209c8188b0ce51c8787b16a2989d9460652bc5d8530d628c3a8914bc1bd2ed2f11315c2586d2821c45185911320c3a88f11a2c44885887335c7724c11e35c7b1a214f4bca31065c821c478b91469d88331c1212c659ca5a6e5c80f6ba90326619cb9296a393d1762344989513b08e578a3857a761cd530b90ae23c6893f1ac0ce1449593d362ba94b1269889890602ed4f4dcaf0d623c3d96721e4cc488931dc52c1e95311a1ccb38952424f42985c94a6382e53b1622343b94e30a1069690e1554b49990327a4fc9594721e544788b94bc244498398b22e4244b10832d4d713d14710435c952c20d63388d13328e6884189521c24c4585e0832a258c9985d27e0f6b090321a3c8b90d619c1246d11a5389f8438d74bc368750d61ec4188d2e658c8689125628c773ac9f))
(br 116
(k 7 21 0x12f12e31c5182d4bb1460f2538b6aaa31ceb2fe1471e5710a12949585552f2bc28d630832bc3d8972a614aaa84994e31c4688b256758a9ada58c509e22a64fd310af2e425251d2d256574468f10ce9d8588f114727a28cbb0f1266538a523e8e82d4eb05d91d2543287114623c6596223a35846ceb16d4b4519032a253c9892623a9d822cb116a5384a94a2845c9560a74cc948308e21f45095117247d21)
(br 92
(k 8 30 0x53a422524cc9886b9372761ac1aceb4549f12e47c29cab1514bc1a527c558a107550456d63102156b383a8d63442992145420d2f28c2564f9631bc8988785f0ba1ac2b8a88958972bc8a9071e254c91097234258a111623c43c9594e08e25c94a4228c2d86b07e3d49894b2560ec3d89714c8990f0e606d22c5725e0d6242818710fa284898f20d656d9703aa2aa88908a14cc1bc4586b1ea44c3d8730a647858d1512e4cc35828d152665e487999296a395d0534bc910530d615c759333c45393e0d625c4088d25a0e6479330534bc509ae34a1d62989883ac2f17541d4f1474ec4ccd7129146958189a28a9551034bc1464783691625d2d014cd72fe4891f25229c218a125a1cc2662986514e60cb592f23e28c6d2069084589712223c9091f1994ccf12acb1)
(k 9 29 0x11d2ac6b9624342c4cb09327c23c6b09318412653c4391b2c4b6849a962c61ad3d08727c3c4f52625d8498694b123e78aaa05d9e2488af1b4544869461e253848847c979d63d49314f12b3aca590f11e31d332361eab196d0914744cc8d94b25e1eab196d23aa9820515183544a5a764c44ec9992f2f60f127c24c4b96246c3284994e31c869d64c5751612662046390d28c7914a0c74cc4751b0b14ec2c48114a4c4b513312b3c43c47a8510ce2bcbb33223423c25e46cb114c9104bcf11cc458531ac46c4cc479732763d5512c6de84f8fa1ea5b4474d494723e2eca59530fa5a94e23a3aca30b11b428c3c86723659c2aceb10e1cc9d87594e3c43e8d7454528921512ec998a50ca1b435820e4849f0ecb112e4548f25e26e4a8488b525e438a510220c2d4a7081122758839151447905d8d2915614418eb0e61d453aa22c86704f8478a72b647d2107943c23cbb0c21b4468912c46b91512a20c93153266be84a88eaa28683c98e095454ab5e44749ba5a04f2c42bd371d643497865aa631c528950a220c71054d792264acb19471e40b14845a93118e1257930a29d9b0a219c3e92d1372265246392b1229d8ab1e235c262a49531460b25593b2428a9421d61571d622ac287d2ba5886110615e22c4397626e9789d8d626e9690d2363c9a93440b54ec5d86d2c631c6b86110e544988a31ea1244847a8a3a5a28ca72842a6909512ac4698112145405222c27c791f4204970eb1332ec959492beb684847d0b24b4a30750730924cc4b96327c3ac369212ac2ba3e9ae5785d8554b1ab64f8d744c0325a9814c409f554793d4b1041d2d1ae4545182d4eb1f41f4478d70d72d4af2c4605310933d412e6b9022947b1470f554c3392b075aa65d94f11e20c4b87a9562e2c08838972ce485330b158c3ac27c558fa2853b0f531c2c4b5027ceb2423e88314e578af96728e4eca53c529))))
(br 70
(k 9 30 0x7501bc352421ac6586d2c43b8a113e264a492229c23c40ca702993e20d5d19d752421acab11e0ce3a82c48793f20620ceb35c2ad852260e92bc5106521c3c8c709f29cb904acaf1061ac4589f175614106578a21066391306721cb90491e44c84a28c13d4f4bc1ed7730258c4593b2ce61427c770af44ca583390e1e49e8a3106488688a714627c3a9266c82ba488ea3a4a49290eb1b432874926614410575990e22845191313e6e4248593121e4a49223e81c5210911e45c9494740ab1626c86a1e45087d2925d8948790fa44c6b859292264c08329b23083e890926164a492917629d2501e4176bcaea124a385f10221c878d136412ada3a4509491321d4589510c21d28e87d34a4a827cb93d42e416252c909726645d84110228c508593224f43e8a71260593ac3653d4a42e4b69d21d24a87957430836458475176ae86127a24c4c94924427a36448aba524d481a4747a84f8870e624c5d84c9ea244a48790e91d41d6558a72e425e2acb916229cd91b43acad84ad1f1cc658c711e27cc186c9461724186ca7a2cc2449311f27a15e5ca3a1d2364a70d92ed753c40412c4b903089914e1e4af10f4847d0b92761a813e2997233843c35972bb80faa7962a386c8b91441b2a792611b1f49513b15e12e9988b0ce20c4989f0d94f44a9ae17206e558574b14a45d89313e59c2c4d903ea523645c8771e45842acb91b21a8950b94844845caf21b22ad3d3ac2d623c638af12e5c94903aa763c8788b90fa32ca70b91bc4cc9e8a312a51ca489913d14e1293e172288588f12ec264eb0128951e49347515)
(br 73
(k 8 21 0xbb1622647aa522bc328da1d44a95d0995449783a946116408311a22942bc518b117626e1952121a20c5a4908a9af221c4790d3442265d94225a528f222a0d43a8b207d2ec458a309a4ec1f49f0ea2aa5288da3a2c41e53d2a24c4a39d20733a4ae8790ca20e948758e92944ecaf2c212a9e8949ea1421f43d4991b48a9e213e294868ab22a1d42943524422cbe95122a4fc1b581116a78872360649d95e264a390f0b315e28c3d89f0952c4b08190a31dc2ecd13ac2625d8a31662641aa2620c3ac4587b13244c588a32044c45789f0b63a80d4b3244d9)
(k 9 27 0x4a4f10bfa425e4438eb2442c93d12a5a41152e48702ca2a3e91b0ea284264791ae3d44788112a25a3ac508190871325187d10246c2852f08712428e4f8753a42083d9ae10e658949565a89881a9722647a8951d213e3c916588510870532446709f15611e5893d09493e2acb509f2944a843841cab24230929166236578a50da4f4898791620b11f44396a156989d21d21e452af225a1ea43c8394727c9894214f1e25cc9892a4f4518a114a1d42d5790de20c408d74bc48423cb53441f4578f51ae4c4528b21562f24f8a14544545e44d18e0b43683d0ba21c7a8a5244bb07b12d2ac2c42ac812e4c09310ab2444b4589ae0d74b4988b54bc2e4c08a20ae08e11e2b95e2ec4187718e1322542e42d35c2e4518791322554713b1ae4885784aa5a25a4fa5e0f22884887710654cbb8d70e653c144af15b3a5310830b135c518950f22442bd2f1bc12a2bcb318e60c4086f2661566b90311620c6766c2e42e46714609d9724344c88f0ee2d48d8654b4418912625790e0de1ae2452f44caf0da5ccb08430e640c338651623445a91310228e45865cab23e60cb896320644c870f24ac2ac3447b17212a328b116a5190f1531ae5d8578ee0a31ec830a326425427a438e635c179612520644583c90610635cb90b928c12d1cd531dc9f02544193ea388b2a60dc5784f8ee55cb33acd9)))))
(br 70
(br 175
(br 138
(k 9 30 0xeb28c8e867043a8e538991092842ec6f14f2cc1e4a39ea0570ea9b8eb11640c488f116620c8d9672bc11e5d9ae2e423c932662cc3051d2565783da123ac7a89114f264a38a109311615ea98991665381e4a718c11253902252358448de116248a79e211c53ca30f114f54c870999071ec7a853142244d394f2e53b0870a1224c709318e19c3b8871cc35c40d090af2ce11e19c2ec8e8d6258eb08929c83a4228212cb188e0ea2246c9212b62ec8706b0d914243899a820029b8439e2c18224bd8671764393326edb8b32361371769094723623a9999b53c26e15e6b8491e25c9031264f45094720e2ec6c86b0298fa2848709e3040b48e9890c61ec3e8f51724484490323c598a72c42bc8494910e22c225211d646c0b55510935c1c51d1491b25892a04f11d2124194153c3585d8d911c759465584484b0a9a122451d24a28c5049e94933256caca9e1e25986388921e608959420639e2ac8c1122998990872561545986b26e4cc759722122b2aa8910fa23ca08b910e6c8439071065ec6394f0eb28c58d2b21e4dcbb8cca66624a9a5217624c4186b20627a1b2a99414ccac93f09e8961b2a7a760a14a4254791727a8a30791b22765cb6e15312c4892b27ec481894f172b98949661494ec9e9072feae8a993d23a30492a1e9093e15e36413e7a99f182949632a261cae87aa922929e8bc8872445e55718e27e524959510f54f421d5718eac86c8b925221ca99d61d609658a8e1621a52c42c5590d42548306c8029e89e9d62523c856d3d61ca394935c0f25d5bf12a21cae9773068484fcb797f2e6494ab9875644f50326e53cad98f191574d08acaea37ea89712421714857904596263d4915d4253b03c8871464599316272463824a921aec78892662648189eab2116a3829cc3916959d50a4af2665511494ec5d50947523)
(br 122
(k 8 26 0x79236534a39551463442363c851154408675249985dab21d44482445189516627d2106b344328ab23651c2caea23636851a5211b1b4a10b112251c94b0213e244b907915e2e4a709510224448494976284284892ea30899051a52156156b194b2a65244f4912364949090f0a31e405aba9125d846c92a5236a120c2172368950bb1543888129651c998790ab244c70710a71e448891843aa62acc489e89eab628456d132424f8bb93f08c48448b525044a4368e22a68e9762e44c81e4538aa264558b90e2578a59412461212ec978a12e24fcd48710b29e85da8e2645caea057b1a2440d1510aa8e8a4a9a4fc4add514956c1550f0556f4a085c9632364dc95989282544ac8995d421d472c4f1)
(br 146
(k 7 28 0x22c49976ae848b5244c1cc6d2ae28c3c88f31e56c42a123a4598b113f10a2c4d711340c24444a660a14244dc9f18e2ac598e9266908849551ae9d89d92926e35c2ec44a125783c82ba124a47d03e9228e89489d8da0daad90f10f51c13d3314610a488e96042ee8496310e2bc6b9131094848193f2824ec9985909da4243c4cd0314761c86ab216274aea122122559720e924228c63a122b2998a11ae2c4a7)
(br 170
(k 8 19 0x2922ae292909765042c8991d22e42c4a70b789ba9e61c4394d1d6204aea425252927651c4bc9d94743c61c6095731a51cae9891d29e8a894921e46c155210e220c598579720ea9e8a490a26491206a692115e2ac4791317548c6387925243cd286d04193e29c3087b1564291b1471a255c6b92b15e0f24481796243c5744518e29cb913f27635c8992a1764f46b95d2821692f3ac4dd4f14e31c438912c655c3b8758b946c23c17a2615b1dcc39ae43c3453b0a315681887a7a1293ad07154d9)
(k 9 28 0x2ba608ac844d59574439492ec44d4d23629c3ad230b6a5634a4f5233641ae5d8732063444787910e3a43a89909f364878518e90d64bceb1e208243c958d90325390a1594cc948428d95743e8914ec1541b24296125e44d6d1125243a87d1944cc749721333c46890d206224a4a3a27a2421f42a895aa22e2ac8388612dac091b3642ec410f1246a389092b236565410d91811648d8d1132224209135355326e69ccc9792de41c4f54f29656ca38d111e112a095929a242e291312f48c8d97142421e644a094d3641f4bb079574688a13323a4449590829980f2108aa104d49090fa564508993041e427a848ab0ab224bb2b246c2ed472824ec565330b226474a3a2da1464844f4d1424a08539d20f2a887112215d5e4748a731a6a4b08d15644c90d1472e42c651cab18e21c6b88f0a8a1a01d4253d13d6441794e41c688990ee2123446b8f111e4f9133643a427a788e929c818c11092ec5ca3a4283986127a0b42088b2b2474908991125885c8544b91662843b9222a62ec2e4915e46886d2da1e224453ca8972644d49894841e4890910892e50d04f8a35344dcaca4226e9194b14f51c4353f10e1ae9796312b4ec8384855d2c689895ac217244d413644cc6c9d21b25e4ac8ab28e3c4838ac8894dc225413044bc9592323a176a891311d4dd090b6a465645fd2123641cb098729621c9790f27e4eca3ab60ab1614ad0925e4ec58860b120bb4256d2064fc898bc90f2ba5dc959d10821768497127e44d2116d1e29182ed096a4484589d20eb485330792453d1d575)))))
(br 168
(br 145
(br 138
(k 8 24 0x458912e4b797123654c638c594f2a6ac8a323aba97d12b1728499906397b2e69f86b14e4745c96f2a6555790baa9ead8e897d5843acaca4a256948a38525472fa65c63a5640c51c63a525649297b2aec1851c2bcb11762549db0a28cbc93f2c62248e95d212555411571462c44ed5924a4fc554eb1592e48ea3e3321ae9d90912b2542547719f53c53d3f2a631d370b5ab228cdb94f2064fc24d490af1224c9374f429c588891262ec3c9a12a66649497d2e22ba4dcaf2b23ad21)
(k 9 30 0x9ba520aa5c8c710aaa947132434244bb3023a48191f14eaa8c713e2ac74827c7d1569093b2c640c4a8a728e35c27e485553ac22660cc0aaa4dc4499d43444da51326c86cab21b22ac5395d08225460889132604429492c63a486a362361d6908d7226284749591212e44c91f14eb680b92362a88db1a4344495d342aa9a513225e819b2564a396d6d42153316d15d564f10950f256463857879214478f10f111e898c11551d4908ac96d1d275a7a10a12a4ec3e9611123a4d95345251d0498e9214652121b2083364850852e42e52107729c30828d551d6748a113210a2e47486113229c7903c9d62ec0b4af1ae2f29e8389325b4a48411424a827c269471661f4792566a4488c715610442959132284c108512b3ac89895a7a634a69e2024d3d35c7591331a5c4a395d364164b91945748f8bb1d223c788c715d1e44c8a109a184a095726e65d091570a747c998789765548da3a0532e49995339240c8d9490e2264748252b223c3082c9e2194609622121e4564c11d2524424d911e1f45c9122a61622ec519612562566ca7e1b28196d15d4848d8ae96d23e848c2b1a28222ce91a91d2b88b08f120646d1d0acaba4749b92129c2269b8a3a7e5b48e88e9766c430a1a1222f26c9210d9434308e94cc6a40fad48a7156b888f2365f4a08850c27246097923aaa93d1d5751492122e4438c72521d4448898af1245186114e12f5745c9422ea7485c8af2c44ac8e91334a2ac6384930456451d0923e28c5c8a71d2758998b140c4a48488497644c818e921525))
(br 151
(k 8 25 0xba82bcb31063a48513229c948c1a664fcab26e2648d99d2c26a4489b21f4908b90c1474228398364ab16627cb914e2842c87726e124608e92523a81626092a264948912c2658598959611474a4eb23a214418a71960908ae364be98553c4094960c60cd70b32e40e69f89f44c0f63acd9226475035541562e48e8a1132524d4aea1f4d284527a614574ac9821848909e90f1662c4c697110651c3a8a719627cc494911247575172304650899721372cc95ab22147488925229c2e5214940ea4757519d075615590ca6a4a493d3c4081574bb0ca63c5c8a733a0bb20c3e8a71121e21465d8871ae1544b8a71666a45592a1121685d9422645c865053a7a584ce9b21372ec2385d85a29c4486517244d255d46752942454c236a787319620c4383c94627d491554dc328b59560792c4810921d43c4a70e21e2ac8aca3e2842444ccaf2e41e48909115e848484b14a4f5)
(br 157
(k 8 21 0x911261723a972214aa8e927a24c4a9561728485c9b20aa9565bc3bb0e266a39773ac126559ae17724c4aa26055bae1ec6b8ae67c3b8eb2ae4ccbb95e2564748f91521c0ea24cb32267a8c715d14224c454154f512e56c579552c43acd902ca2a484758d911c24c6c8c710e4888a9665182e44394e212558af21e35c252578c73044dc559b21722bc6caaa12a328339ea4481ec751662bcad8912662ae55c9b9292aa3a88515712e8a9561664cc4b15c47858d1f0d64389b8de26e05657aee26e338770890751b25598e18e2cd0f09115728c931cc35c608a99ea22a8f89126e2928e88e8f5484cb12b1722645648914e4cc8987aa523a4a58298b91d23c4489131462388495529a4f4498852964ccd905c9b2224498b090e22a9488a8d929c5d46b13d112364d9a6e44c3d5334849f)
(k 9 29 0x32e27c244cb86f2ee43c6584584f9566355b16613e3d4bb1621563d46c88515e40ca74dc27a7a85da42365330f55bc22a848f54fc27c5d4d935c3d44dc7519620c6b8f60572acb99490f28e89992530e5bc3d95723a4ac8a9673ac4947592152c8d84dc639768989f9492ee4a46c8bb2ce52c8d91321e4386c8588ab8ae21c9493f33aac84b8fa2aeb78b192b63c3656709729c6598526e8f82c427c795dc5988b21a32cc388a8f50608aa4f9331b217d370bb23e4cd5708f15e17c658eb0ca2cc558ea20c2bc6589f21a1cc558d924443c4549f1d64b84f88529c1ea58892a26254d70371574ccc394b1ae3ac4f90322a1224cd0f21a44c909492368e92632e27a18e8e8eb1462e6a79632ba56c66d091cc5c8cdaf65644547aade2e6a08d72fe2fa5054f0d959ca690d4ac53c959094fc29290aaa5597711d0ce4fc758d72ee8185d8de52c29e4ad3d29a434bf94914e18e9f8b6ace29eaa94b0574743797746c2aa55d2b1154f4a686b14e56c0571cc5788323a558eb18f53c3783990e56d1f19652c868f60bb4fc9f12b11f54d2911f44c87ad61160d64b8a324a19c4f88a8c212b45495182214146558b95240c240c9f8852ac318408d6848990318952ec244a31e413353c608eb2c47b0f10a6a587891d43412a4f94b162538564bb1bc1963c85da124484f9d20588eaba84aa1a2ea8f851aaa46cd90aea3e4246c89f0eb43cb0875a660be12d370f55246cc99a9e26e6b90311b20686899a3a498588891ae32c638bb14e4a4218632362a6758aa94124a4fcd986514e32c4f88511e68ca30ce23eb1853875a2a81884a1e1554a4d921d47))))
(br 122
(k 8 20 0x1374848d85050947c4985ca8e2269e87314625c639490b94cc388b093d244ab246242498849d643cab94b2665243395915351c438711471e4bb0ab0f21b49489488313e498b93444f42e509252c08519320909422e43895623a266bc90f153424a092606348c538c214e26649a8e2565049b94b2265dc3093310f54c570a997643ca38de126172909331ec1843385c8da4382bc59aa661c2392b14e2524240da9ba429185c849a1255b1a0bb2c69e9291422c63589992606d1e5210451c45c89927c4cd3b3c42520f22456f0ab47c49a422365d957155176a58c49294bc2449491b31a4f55b0a9a96a389dac60aa1a25247925651cb1a6635cb1)
(k 9 31 0x94879053848976ba8c7246182999032560aa94878ab225e614d10e22653d0ae95e1c54f4a095924684a920bcabaac8a113d424408438c20998af3c53d29c4c8e905782c8bb42499aea1f4d0a924a8b91492f20f2c68a11224bcac8b94841e2948e92b25245c91f2061d633643c6b9631a2849032424ac4853b09ba12a38579e236a998b95d42922e4851154d03ca421264a4c1434264ba8ca0b921c254578870e26149d90311b3ac5c88faba4a4ab0b91bc2364a8a724c4ac688bb12243c3e95904729c244b94bc574a685521e9085349511e11e6b9210e21f4489291724f89995923644c4392925e0aab0a1a0a79790926a49513228c53823a561cd3d1a21c44f56121a4845d4b921e0aa9487d194d90f117513b4ac459b244c908e92c45744bd3320655c8787d10e21eac9211461c4245a9312312329993642e4a7246304164a09762a6172aeaf22764bc91a26242748226aea822e4308791a2664ad92131a5e44dc979b2848a596f332b0aea0790c70a12ac338e90bb23c4bca70bb1ccb0a12195752b29e929095a6e46c758d72c653499923296252a389136a284a08a74347509e8991724284c8b909f30e5349190d33a584ac8ab3c43893b24212a1c497a66345750590f248890982043cd118224442a12ba97121a2120a5211212f2998810925d856497a42194788991d25894947431a5d48ea1e1413645bd293028d949087a52504a794b5742ad570b914108da5e31d4f3648390f2ae25ea59292920934a4c68a325619cb799323e9b85c9221d61b23acd156c24d1311329e9191d484182a391323a48c9d95b40d55))))
(br 108
(br 117
(k 8 24 0x54c4f24252c748870ee5b49f1163c43c4868fa2cc8d89314611213e28e979532fe43d750d74ec3b827c39aea4bc3c93b09f5b48da562561f52d179124d485bc2d0f4952c225e1560ea5c93e24c1723eac24a4224810e61e41f4a349424c3b8a310621c408891320f42e5251944b4b109515e28c19cab16212a4398d1069e8928790ca604c68b11320b44513d0fa43c9d87328e12a4f8ab1621949488125a2e4418aa13e2ac4fc8d96d25a4ec27cae8fa4a8ba8955f42449697922628eb6a1a156589610a78fa948ae8a310e5848d98d09222848a4a3365dc9291b60413e2cc7512122ca58e90e628c3c8b12e451c02d3f0b112c8d8588179ae2da5d44117b14c40d5753c21cc195728c19d3d10d1dc5555421a21c9e84b441254188208ce4f854cd493e2a827c956543d8b115e19457421c2a93e1cca307d4a48d8518b1204254564552ac1f4b3112264b5)
(k 9 28 0xbb09f1dc5c95e15e4890f2c62ea9b848a8e17153c5c96321c6385785716f48c2465c92d044a469084196a59c2bd2b27c1d49305aaba40c2ad2b13224c4a92127a3d84a42cc932364ed4f28e2044c8a79e243c9f90327a2252f097820d0353c4397224c8f90f27a46c9109da4613b4acaf58d551551269093e204558871120f4b399d2fa28e969d134a6044c8b52da146488af92d254a5a1a29e4844f9772ce4ac3b9291234342e2869a93365fcc696d34a4b4b188b11e24c48a6e2ba21cb92e6ac84a8b519454c4bca32141222aa9b8774bc1d43290e13f4bd230cd976a985d88f2a659c9b9622fe23cb52c631c4c88344c2662529b9471661e46388512b28cb09722d43287717f2469f93d4944349d9230ee4cd212da4ac9489127c969671554bc8982a95504f88244cba97d654b687d11e1dc9508b1ec12644c44aaa26e4a88f13b1ec8d883266126ca89991b25a20c8687b2425595e1232061dc4488321e46cb192d2d660cca91327651c1f52f5544509f2b22664a91331c25e579630665b4c492d10a4344591308a24cbb0ab19459c958bb25e24255973352a98aa9532640aa999a92e65548791b2564dc4a93b25e155104ab22625e54cbb112264b503388b1d43c88534a654ac8870ab244898652e453cb08652762644f85789524c5748d96d11e558b90af1e4b115913325a1ac43a4244c5892f07d1022143c88728e604589952b24989795623c3287b494d7))
(br 93
(k 9 28 0x8f8998f127cb494b1e4455290c728cab9ea05918e5548d8193c4ab07d116248758958eb2c49290e12b2828aa4627a9790d13d12a54d130959153ac565532c24342c5550a15a52d0f11841f4285591ea2ac554f10825a827e8a9265048692b116252559ae1372ae0b46b8f20f29193d082064494eb03f2523094104a9ae978ab48410e4dc9511e11515424d212c44a4611572acaf0b52aa22c4994b12a4848988a9e24085d4575153ac6b93325a43415555242494654b510e0ee5784b4792c4b4af221425e9589985a9d65aca08a79562155d0f12bcb8855aa612b2d57515715f44d210b50fa9285087310e2c53d3a42667a8af246104968150ea504978ab12f2d4429120318f211c9f28e31c11cab2ae13e438438630de2ad2f04492a284d70c715635d410559ae4984bcab26e1f4ac8b32261dc27d0d11e5783c83ac9527c2552f0eb15431d551332148d8b210e07930e14d5f21e4bca393e2ac8d8559ae0f2498ae18927c2ac6396b2ee4f4a586f0ae18e4f8a36d42554714b5844959910e332758a58fa1242c9ea4885591b25a1cc578ac90e0c65a8478478933c448c499252aa8691b06f1264b5690b52243c4871e43384a85535d1d)
(br 90
(k 7 24 0xf44a9222b8670ab35c328852261568e84525e01e86508a134892261dc730b643cb10d71d42ac439130ee1568d90d0e61626b85591e11e7a95e1542bc790fa09d9ae578ab0ce4bc9588518e225291e228427e2bcb4a2a52c8992f25a4cc2a87d1ae434408f10f24a4478a120c264a316608e85721c9981e48f28cb1132254868c710a2ac598831223c49f0518ea27c27d130ce20ce9)
(br 146
(k 7 18 0x923aa7e519372e42253d4545091d2961569791327e4393d25e5543091323a43c518a147c4092916210a96821e4f8589468a9230ca474898d71692441952f0652cc638851e4189224b4a2a5e4598851d6564898afa662a650849a5e1551e4b1102908e9)
(br 153
(k 6 25 0x1727a85528e35c6588513e13e1dc9b90f25651c6b9ae5744a97127a32ca389f2563585503b1857512b1246388116628c3d4a10ab1644c8e92520d71e44483d2c4968f1)
(k 9 40 0x25657962236ae86723a13f54d2f19620c48a421169e8f20af2f29b90d2e65748d94b1064fc8e891972908f25049e8591126a4c4969276aa8c71662ac1a9470ea2140de2465bcab1261dc478449060af3d45c9992da1e9690c75642c8ae8f20d4910aa1143e90f1962cc518554ab2c651c878c716628c851624751f0b925220c918cb18e2cc5590d27a1d4650be90a25228c338831662ac4291d4846390d28e1643a8c220428c4886125251c9e85910631c86942112748ba9472aa434f102bc5526e51c23cd72ce4ac8e8b92d23a4448ab2c4408c71e29689910f28e0e4248c72561d4488484484eb0eb31c8786719624c58a3e448851ae27c968e92541d6558578761371ae40c8e9569d877236156478cb14131c2bd3f28e1e45c8a9831c9b8f55bc2993f4843c88327c4dc9093f59c4ec870a21963392d0154b927ca0851a8e32c5992308b2ac6248112a13e448d72c44c80a31d6af93e1169587a8921dc1e4b48eb2bc6b962264788c710a9483d4598eb23e4744752329e0f61224f82ba7658c8e96728c28c4f8822529584594714659c958a106e35cb12e416231c47972c483390e0a32c4428b20a34a4ba9e225446c15c3585d12a3d4c488115d2ad2110e4b44192916244823d1d1563d4408831661f4788a30b228496ad23a86a48f912195484ae9ad2ae59cbb93f53c3b8f11ea47453d2d0792c453d2b13f51c4c92956414f2bcb11370e60622488510622c3b86707323c6590f18e1561d6638851064f91b25a448f10b12844ca7a27627658d891061ac2a9471ea0e49687d246164cc92916628c1e4b11422522249909b95e43c6b87710632c6385925a3c4598a11461e42aaf23087885195d27e3d4b897956454c992520a33d5370672841463c95951c18489057aa6428398af14628e55816a462648d9220872444f92d2521544788112d2b220c758f2284d724d15))))))))))))
(br 91
(br 104
(br 128
(k 9 33 0xb522a2ac4dd9513b2ae4ac8f92f0ba9352923e94d27a3053305a53b3121a48d9334dd150c14e44e4949412ca5549e95d22a55d5f08d93220c55ada5785dc9b9351834b45590d2725788690e51ca988d60413209b2c4418b31a61a68d9630c71a460a9264418575454455810b55e4978265151829984d8ab28e4aca98b10fa1545a94d276968638ab25a5d45888d21a43a3a1821624f4a092f23a584af0b51e4ca89daaa5944a4850d30ec468578d221c2549b18e43440ab213525a0831544e42912e579751365a87f0ce10e8e8591322cc4591b0d2254a50bb87d3121d4ac93d2e2a7896a9a0fa46d5328207526a979a718e4f4a68abb029c89692931212a578d229a04d83a3496d4b4ac886a722c56909693d0ae3d96d2ea47cab89e88560c8e94129a5c49a89929427abb9892da564ad87d12d4d4b388d2824e48faba1290bb2d4c491d54cc98a98951322ae9c865146474a093d4bc8f90e14a4dcab9533124d44b4b51354e53b0b4a664749a93d57d1309b18214a96a1e09509b2bca691d002094951d4698b30ee1c8830fe28c4584139218eb49b10836043088510d3042725591a05592a594690614dc1acc7031024228b50fa305490ae86924c4b89b11a588b49020452d4558610ca524408851825a419027634939254971332bc19c5790d26c2364d8832be4ec5591d0c2204474952d41a4850752cc2bc58946236214d30954b4608920811944547509b2d4428c10a42a61ac46c4523a454b494925e07a4092d2764d87f15324c254af0951943e82b8d221c1d44d8418f614c358672764b88b16634c24c46c7716621c3a840936588498951024282a9755b446c254753044cc3a91a13926d0d1e44f42147516415e25d390ce28c3288110a2d2349410b30fe9696506943c43c6123a2d2a489b294cd)
(br 93
(br 122
(k 8 21 0x2894d0c61d4918af2b646c8f8c20956d4cd8308fa534a110929a2245188d10e4284183e890a120e4a1116224318871461d82a93929a56d5d0d28c2168690ea594898552543e91f2b60fa948289125a42553910e28c490458211120cc49146234ab08e93d1264a9232421d4948a345451ca9a425943595644ca590f090ad222c899490d68d890a3a242228909365841a52918e2145189091a3682b84ad2146ca68872b2574b10be8baa7a13d46d952525346912b4e44e56506727c8e860d1b10e5885a51b24219c452ae2364f49c8a32428a8a989334cb51312422964f49b92b2465248e83aa4251d1b06b2ac2bc490c62364589093e26cc1)
(k 9 30 0x1443596a1d44cd2122a27c475390c62be12a5a9153062e69089212a12a639ab4dc254710750f24284194223a578930950ec2d222c4f531092564950de5588e803b20d4f2bc1564a94d46c690961bc4847908a1243184a8a22141a4b513e448255331a624c24d5b09692a9889992326234c2149345457015c99a6e58caf0448ea5584aa620d22498214f2844988a91d0c21d41453913529ab492a0c62149f1363e8a302b8ea1261a4ac87904b27c448a34744cc3f30626cb108e8454af242368450c62c49521e0c24d8a32c21e44288792125a1e42495b1a624cb521c0ab53c6984492620c428608d6578b196a21c51a5211d0922143892d24228cad8892525a8ab15e8682caac92f15615458a5a21cae9291421d44284f96a454c19020ae2669084d9824684f4b28ea07525a3c92312d54c1f55b1024a831c792342548511b2c415c4d8892a656d5f12147c4d52912d21c4a44348723e07d435392ea0924d93d0a7a664dc4092323e6386393d23e9081ca3614247cab93d2724a4419a65a8124af09e92a54d1b08126c8f8a121a60a2603f90f25426d5551c2d92309528c51d650a12ca429132421369e850a3e029a4244d3d22a5782049523411d12491893146594950fe454ab0851211d44685528e94812a3a8852bca388da3e5944089e936129484ab22a6084d90e1590fe4b4a685185351c8d97726e0d2919132542551f2520ea28d1531d09))
(br 88
(br 92
(k 8 23 0x2564b89493e18c5b51d04f9464755f10207a4d93110e8a84d93123a44c598d31d428c4d92327621c9991d56412d6529a0769a84e44756f08a584a49314544399529a2deb289b0af23e1fd591390ea27c1b44756f455551394d47908a8f21334543495b1464a465d0f1b4a6851a6a0ca2688791d0f44ec9493e9680c61a5150fe4f82d03293e448870ea3e825c792344544b48e87a4bca98258c6564c288d08b5943a9232262cc0f48e9a61649914126e4a4c288b1367a89a84b8aa22c4d51f1320761a91d07a13543c8e89d91629e3e95f10e8a88a93611b43cf501f91b4e42f89b0f21ec578810fa21c908ae8990d221c9195b1eaac8ea668a5)
(k 9 29 0xf548ca983692644c878a311a2945989b4dc08b1461553706221c4ca2a3e9590a304c8891462cd372d24e515226294a684910e1d807f22c518ae2bd370d61f44990f10e2642489b3341123e8cd29a2d2acac622a15e0960ae3a90f4545085794a0c6909631214ec4548913944c4fa6e698b78284750fa2b89ba6a0d40ae8e98313204a878578ea1244381e9368a8f221e4555d03d90f23a48c8a8f50da44c519121024f9390af25c4a88787519ab18870cd1ac1de1ac3b8ae27c930cd15e44c438f226cb508a86f0c6132898fa25c25c7b11a2424d44f88d2944a80aa8aa92264f50973343343c9021ac4544e4cd2cc2bc11225e07a7795e9b87f0af0fe4f85a8d2266898cd11a8e8f510e16493194132a996732a2d4aa96927a60c9d9790af5642493114a44c16aa696d33418d210cd4d44d8aa8a3ad25e44cd3512a594ad91520443a5a1362aab789716628c6982d5156141152bc550fe58c9f12629eac82bcaca9e4bc3f8931a69984d8a551c4c84ecb52aa564a396352c2b23a8da24287899a622c68982bc294b51d42d49f21e26c49a720af0fa4f9150c29682bca51ea5742a90f25a24c4f9472c656440931165291490cd14904a96757c9993d2ea1ea2a22ac084cd994b412d210428e8368b2096c4898ad212157d0f0a528e1ac5981b2465cc9a92625c1d93d14a1249789915f07a668528b227a16a3a5543352b15f1329884586343c54d131369c80b266a724ac17cf5136c188782bc611652903b1a644c5987d0b32264588992a3344c8668da1423c89b1d51b))
(br 138
(br 58
(k 9 30 0x2249c95e20c8e96d0fe25d21082664b095323631c3084926226c31d0901c95e31c3485790925c3d4349090761443389f1331264d83d03b25c329892243f81c8af3049508312e59c6990e109184999672422847d1210d651cc48a9aaa2623d96509b4d4a0824a7227d6909da4226cb191b2ca4242acc10d651c98a521121a4498aaa4227c4d90a2520fa8e8a11a64dca391b13627ab184111d16521d392625a89c89524230459c9b0ca21c498b51e42d4449292ba50481095036956578448791a4505690690ec429290fa4c82ae55410d4f1e443a423d42883b09e1fc4087d10a58c698b32124c44c8ab2e427269c8e9562720da2b84918220c15c418b61fc2ad570418aeb490f26446d890ab1942ac4b88310e4c4918d31265a8288831262d4790ba9321322b86909259c3d88712b1e4909720714e45c84212326453c831721ac4d8b52662ccc705593d18e59c9500392a24c9b12e585090c129e6441092316a1842d45c8f242481081154cd)
(k 9 27 0x8ca306e2049093d14f13229e558b184606eca99a12a1064c91b26e47c3d88117c15320ca082353c54c8d92958c84b0604653c5985f19c53c5c8a7881334908a11373d55f04c8a113ea787905993e34c55b4e13c3586f0be3481b43e8790d23044ac8b21e0ee9b84518e6685521253c4f88513d2d454d211422583185314719c8709912a2ac418638ab1542543590f26621c9b1231a60fac48871569d89ea1218e20c6986b13624215ea784f2ac3e85589518e9d887a5227a8486990921c6908306d21cb90b91e4276578991421724d8f510f594849460aa5249c8a3139136368638c1114304b515f2921fd210fa0d24389ea12242c480f4a32364ac919532c2644909892125c8794744ec5c89d9094b42883b0b51f4878698ce409120ce33426c449561ea2ac5787d0ab3343c90617520c475472ae3bc2f84b09547c3b0cd4ec4f419c9559cbb923276624d38512be4d4a38c12ce14c5989b0fa668a111219a19c954dc20c4c8670961f4428ca21c1824491f26a114428a10f25541446748420d290418761322d58d34e284449831363d4335092aa4a4810ef0791f44094627a0a2578850f24748489b27c93))
(br 143
(k 9 29 0xfa1d4754e497116554a588514a4a45096614a164a332e28e9a86721e1668d83c8a3252264608b512a1ac8d84c8950d68781e0b9a9e554b348417c164a362c2cc5186e13558c5590e25e28c5309626e62cd397d2de4f4508570ca4a49091b34c2e44e51d4cc3341e4428a510f2566683c9422649991d26aa785312934c0750144c90f5948d9290f628455ac60f22944c8622421d4950cd1565a88754c0c14e46690916a55c408aba6e54d2f44c3d446c948d30ae849570630b32424ec778af10e4d4750ca1564a8791421425a87a88a1ec1423e88719a2d4a48af0ec14419c9915d39137242272609331a60f65794b2eebf84bcab0ae1827a8595540ce334b2a8e2d4899021321e44086513b26a4cccd08d2ce84a3a03aa3a849490f244c439350ca4842c8a10c14cc1d4b50af4a55324c42412e474ab34a1165294b2361fc9511b12a6088e96a0af4e47b06b2364eca595316a898358b94cc2545088d1e455c63b1215612a2ac4b8990da9c83c926438558c72ae2e431845a724cc9591348414a9c9891322e43293312a2145a89da42518c49212a604b54d7b43c44c8484aaa612a498a30951e4428b51134848d851a1e77843ca513b4dc1ac4b13917c408a38d21325784689714a5c95309928e4ec51a561462651334c89)
(k 9 27 0x254ab0ca262484899411823a88d0af4ec2d4690ae0f20b54e4c29652ea1f50d0950692d4ab0791844683a9822724d42546915d1d10a16a0d2224468ca4f84d896a3a4085d44a88e95e1fc5192d28e5587708a2729a8b50c21e42644687920c1d4699210d24b4a08c12ca05a8ea1a2364288e83d2041d4468ca25a12a2d5395a44d5493340aa4b8c111606912651c959313047a90a136aa86526a13e19c13919cf509b4ac4f0f520c1263e90243c2c64d8ea4c4b50329263a91216c378490b258c15c558f5284458711361a49589589325a4d4328224752565a8972ee22cb188493e15f2d4690893bc6b2a65781a4851ea1443288304a1b41ac8b1a625cb90af0fa072418690b21985945c89b3048785c98e4cc1988b26a2148d036a124ccb495d25a304554551264c4284850848d23a93508d9125a8358751f4a987a9090cc7f018c670552263a83a8f61123487f2d44090f262424458b90a12349a88521c284a38871362bc3288513e554410870d624c2491326a3d49903088656c41856d4f09618ca393b21e2043296a4ac34c7f29409f18525a90896a1e4e420c4ed2f32e1fc4f92b0fa8494a1027a83911a14a329121ac1546d09c9ea509350a78a10e20e42b8610d64ecaf2c63d49887f2d42149928d29))))))
(br 99
(br 128
(br 135
(k 6 20 0x2755d2a63c94913e31420cb522a554a88959650a9a5a266255491534accd13e74866a7a4a49c83c86696aac93513522a4c83498239650889)
(br 187
(k 8 24 0xa993655cb396f28e19a3148e95353c1d4e92e22a69ba5a3049e826d4f44c44ca98a7abaac8758754342b275a5209d3ad352929981d658caaa5a55cba9412a28984a82ce3a92a1a444a5a20c4f92918a284e908960444c41175564a48a2040936226b989713a28d33264142998a327a554b18aaaa60a118299aba4d531028c9913a4a46287b1126252d2925640aebc92a3344a5810cd18428462459d0d4b4a4ad252875826c408a3274a888530e318a11821d2124c095118222451095264aba2a0b303c8ae8d2265311124349a98326c4f4b39d619a52a664a55f16d05c49b53c9ba3a62494886a625740d85289522a1bc8e86327a5d96730607b254eb14f15c4dc6b0a557c4dca799a8d88527a2d4868a11321e4b8a5a5643d8eb19a454b196708951ca48669064d4af8531464c487)
(k 9 33 0x1824d88b4b4bd91b0ae05127426ca116a5da265bc4d53313516a8a894ab20669584d89aa6646c230455974cc58d8f31221c4e51b26a9885d89b0e94cd1d0550ca2ac5a9830f659c1fd3312a26695895ab2528ac88e9d2524989152364f49c91333446cac8b61763128dae604a9514cca493d26a60c4cd311e48a87f03c8433062149e86f26a7597625a334a514d2629c825a2889d4e4ac94119a22c4085298a5d4305892ba5ecb6971085475131831762ce1ec8911643aae0cd4b4a79311162622d4aaa724548e89f0b31fc1647b1973065589c8a54a44a49c97612a60a6e133334c19812da3144e9752621513355925226289843932083334e91423051f0a6b22159574a9a9e5eca0a66584a493121a624b2831a2a4f4cd09b4dc1acc11420c24c83ca362249a84a8598f22d418c9910d3051d0a307515666889134254518892ba04d92a348b511274b02236aa866a724a411b1e4534e921a5644588d982598959324e4218890cd18c35860c9b1b519a64453d6d2eaa98d5b2a1ac86865c9553410266a3a292b984ab4a1364f866a821d29aa6675826c95a5a0fe28ca4929282564c08612646286693a25a4488da721365094a2363aca98531064389b88727246d1f51c2244e4eb2de60c94819c428f613a1ac3387f07e1c43b8891e46283d8a98d20fc9886710a1dc211422640d64349a86718a4d98122a264434c11568e826c991122844d0668672ce1fc7929494826c8e8a65d84a83c9364f8988992a2474204cd5053313109d334379551332947588b0fe4a4c1857027936264378a136662c759470fe4a4529891161328aa565989c88119a4d41e4c1099a2a5544589f2a2748c52523183046695d0ba99a2844fa62998b330659cc586b0d24184cceb136079524cb99a1064483c8c630494a3611619a8d91d21d5f)))
(br 98
(br 102
(k 8 28 0xb608420410611c63264958b322c2046d0f606308d44cb90ea4b87f03114c1324187b2d409926d1325422c51c879324282e49711a2542e47b0dc3b824644c9990f2ae01c379324185c8b61044686525614c1b86b0f62040dce916634818c3d8d211a408771324e80e8439361dc9994a07726c751dc95264cb9810e218cc48550ca1b43585112e21c4e895a1e2343d88511d09c4182106e11a1064c8773a41c45328c12320c8d83b2e64c8b30990da20845883204358208f611b20c3587b10a3b8428ca11629861c992764d4368450b2518a509926c4d)
(br 92
(k 8 18 0x4ec508671e2102ac88526caa86f0fe25c6b085166a981fcb323e5bc9694709758c8b12b13643814f27d211324589d09f1ed230a393627c8307f12e27c5289913a1b50911f132214a88970c14743589d14227c60ccb9732c64949a94f27254c9b04ba3a5944fa6613e554929390fe48c9a91f20c26d2944c6c44a52d2de8a91f604475572960da99846aea54461d091095c41e875045a564c8899e2212909d20d21b47487f14227426c4fa262264c83f90e2782a92d0a11211e2429510a14249a8ea4544b4991770f61324f93a06522c788438ea2244b87b294a3)
(k 9 26 0x1328989706d28c28cbb0f62744ec20c9914623451c27634a5a10a2545193225d3304349951d5909910c13b1a5331442989d92d3c42144e9211e24088e83b932154949490410bc3484f3041591d490819d472aa10d674ec3c55713b4dc1a4832be46c95b060a38ea43c10c674ec8d92b04287a1942d89710e184468670ea8e8a31ac1e2348511462144e9150c24843390d2924dc3191b2be4ac879472ec2da9d88e9d211d3a4810ea4dc288348c6264214a30e912a27cf1176b793605183f13627c9d83da6651c890894a447c9d8d27895927a12e4e91b23a5285184d44c3585b0f62cc4187711a5444596127a19cf113b1a425c6122a2d44289d1321e2b78e21460d2594b68872c647c12d21c831764eca699b26e0943785723e1455313e8984d94a2664ec5291f2b24ad9513357ca3828d1348ca104694228e1ecaf91b26e4ec8984b83f142304431571ac9b0e230a26c990871161848f9370fe1c4bb03584692a47c4f8570f617c890a610e5089928c1121449b18c598318a148c1365093a25a4748d9672b24f49b91f0fe1ec2693b0c61122549f2521065249d8752ce4e43891f0fe48c8708d936468cb8bb284224418d612d4a44693b0d646c20cef23e8984a89d2cc13e8998210644c2689f0a25bc9492d149164ac8c1092254991a40a65189f0fe54c348670961130a62ec338750d24a84b11a21c8b0670cc4b85b044aa64d8899421ec4e87794924a48c949e211226c348c61361dc4687b0fe124b329509)))
(br 93
(k 9 25 0x1444a9120a7a7a4d4948d2439470872ac8a83aaa210e4087f09527c26c879130baa828f84dada1c45b4ab85b0c64845587f10e75890a9228e7a84dcb6a66c184a9332c622c969471a49483c8eb2b2134948a39ea1194a12a47c29a48ca50ea1bc9482190e5444683909e1ac1dca31232365dc9292d2423bc4f9712a20e43592909e105130a52a65591522411221ca518c08d1e244ca9b0615ca52da2047942406954c9b0360a29185b09612a1a48711312a1ac9b91f2a243c48d330964e82d49b0ea3182a94d15c0ee3aa12262a080f4758ee4a498857066134811291bc44c8b037a1219c2b86b2665584a88927c3f84d946474e9057c951123ba460762b88511a1183bb664c44d99b0a683ba667590f23e12a535092be14a1b47f0a515d530eb1bc3a43381b0f24f86b09603c8b52424089d4cc3ac9f26e47c8491b0758a60ec3492a0fe4288d08492a214368e913a2043c86f11a9186615726e1248f8a505e2463acac91f53458d5f33643c2589b1dc3588612a4249b85521e1bc4d9ea0da50460c27275aa619b14d2d0bbb36ac94b1dc08a0d88d19c4a43310a2ee2144b0761214f52312926a46c96833aa24cc43491b369b84282590910215c771ac0cc2587913654c4293e13a4a4468112fe2146f1290d2778a992947c25208ca51ea6cccd98f3060a24b4758a64cc358fe89899837a465584d8b886f60c55946508508790a0a124ac8a8751e24c4559512664a94b0e22264f4989d21b40b51a4a108a2624549099b2be19c3190f0a2504e92122349b11628c428262a988da7a2c69591309560c949351352be54521034a8e359421c44582a94612a4d86310e7a844c9b1464248108947483)
(br 78
(k 9 28 0x852e48a88112a4f410e4a9d23044dc7484a9361d20a8710e9064a886127a5a4609091022641e45c84d86e1ac4ed6f2842e466895095284510cd3d48f84c91f2ce23e748a566c2845c9462ca494a08c12624dc918ef21a4d48d91f1323d45286225a4f5235746686b5755243190d2ce4d49b86b1365a43a45244ca7a2cc9aac619a3a55109ea4658d7b13752cb985049d86b0f67494b0e94c452a6627a42466a3619a5cc448e947c166669ea33a8e12a3a44251f44c1824a89d92344c17c3d9461424382cca11360ea5ca5a11f1d4cd11f29421c26c3d9290965c8f20b91d49908f9ea28c999121721ac7a88727a424509230b91232cccd08d30448c998b344c674e421423e66a46254239091023043ac5c9123d422477094896358a10a52ac3349b0ea07b2a63488111260c91848d1509a4f450a122962884a982294594749412121d23a9722527a8998358ea2949e8590ee668a60ee2821eca385719d3b04594f2c622a51ceb13652c129250fe164e909e0ae1828489b4f4528f50b90ea204cd07525453d1f09919a288288952621645585c92909665c8f9410ee4f4428cd1d41e4990b929460a665983a88f933132a08cd14a234234890752e4a34ac07b2e2cd93114a5dc94899256968334e917221c4c94603d1ec438a60f626c8d04a946af828ccd8d60349724ec51a66254448f62889d85c99a2944c88705e51caa866a1226e8f8f554c13251835972458b287b0ec11a12a9d9363383a4690ef4b4b795313d424128a319a15c1d85114a1127a89926a3181dc2e44093d2aa4941d8f622ce90bbb62a58991465948484f46960c2e51f0a32947a8998810a26688d2cd0f05cd3321e4dc1d53b1165c94f10a454408f514b2664543a8851024f4a31322664f5131232c61e48488d24a44c7581ad15224e91332549f)
(br 138
(k 9 30 0x4187b23a224bb95321e4c49d9d218c4587493e1424d8369461362345590a27628c6505c946124208610ca2149927a0891b49d8551561844292313222c2e4a321c082468810832149198208321c339312763a4999231d627cb50871ea10e4d821c8920c2d8ab1162cc518a12541724c99a1062aa14ca315654c2e4e90971064e420555484224518c61464284191b23430a61cb90d24c8418fe11d21c544e92d40855543f9724a4909663069e8a7935242668318519728f82e4cd1424f49089488911a284e94cc172519424f49891d1ea4187709b21c3191b0962625a88e8ce236758448f6142598850a161c2847f12110e0d21ec9b1d64749709b10e5588d8a89724248e87b2aa27c4b8a32342d47592323a0fe5c93217213620c990fe3ac3d88d0a62ac5999acb8508b31ea25cc107a8d23343d87f14622c3b89b3062cc2f93b112264951d45ec4dd830961a47585c8890c2234428ab4cc4384496a47c20c43a360ea2aa5188727a61c5aa7606726cbd88b23e4c4848f523651cc113b1464a8508fe11a28c5a8953346b)
(k 9 30 0x1090a311a20c4582305f67cbb91b12e4ecb90b952c9e8391322845a89583d8f22aceb0a51a41a4519361720f65289711a2ee2aca30d2a387587913c2e4f503d8b551c8709f0831ec5a4a31ac10a5c92d09e4e43f84294a184368f116a25c5089915628c53c9594915675a660428f11e4348872942786b08528c4f4f5153164108971060fe5086d0eb12b3d4918a52a243c3c96a1652aa284a98792145a982264106a792b0461a428c9090917c284590ce13353c9e9654e41e4358c113275884abe246778c483d94b54d0f15c14a918849ea0d2608b90a54cc4c91ac1820c5a8852465545289f2764cd4f1463bd1310f2a24b426d552fa48c4388111628ca688d13220cb29252267483a9394ec3199711684a462aea986711a2a64247b06752c9991b03d1161d440972528e90432644246913b1ac418788da214625212a23042e44c93b1464b81ed092764f43695123625c439211d21ac419560ce2949294214a5a8aa84258321c20c5292a2c63593b11d172519ea2822c6614831570a54ed3914f276518a9a3a15d48c9086319c28c6b33689878820cc48f2508ab2a22149093323a1065a8508d62643d4c11d208354ca884b0a225ca09890d64844288d14a2045999a2723347890912b4841d86b1163a44c9720891422d42e48310a304a8ab210a4c83389910a2d4609510b220c424f12542945a8890f63c53d15626674a462a647454d552ce4d4909331654e43386b44c11d2246687910a46c9084b0c652845972284871fd1f))))))
(br 107
(br 119
(br 98
(k 8 26 0x44c21810cab95e418284832ec2986306b1213c49304f9e22847108329c284499022764a49b89321e4ac8d94709f234408a722c438224f112f4244946922a4b49d92b0f14dc8d8651021ac8788714e18c1a431ad242825289a4243ca493d10e5288988988da1e418932464c821c448f644c528992f643cb909510e5442a8368ada2a498612f658c8796211b20c4084a9e21f41dc870692bc588ac9421065392b2764dcb50579724744549326a1ecb11b4b894d10e4bc9687511a20c4585244942420ca112a2942e4990b28ea524850c21625a842a1a172564c096914a51c1889b93d4b42e53524a2825ec969a32e6908a7a722c6ab896a5e2f62850915b2c6879e22a22d49e93929a4849496344ca3)
(br 138
(k 8 26 0x2424484d91226c2052b2721f42a9460c64a9622342c4af10a4243c4a113d0a14dcab8510a64ac7b0b515c28c3a84c45bd372924d4a307515e59caa9370c6369872c5290919425580ea1ec0e46d29e204269121024285b08917c4ac63c8907e1311d56313e16c5885118c9a8a107516243946234b904ac0bd5f2523a84728c2b88d10e4582044aa46608518ac8b12e49093d1413c4cf9290b95bcab88b326304b394e051902234ab851a6e589761e22624e44dc3c4a7a522a240a465ec10e5198751cb10a325455909116214ab9260949462d42625255f1e4b114e2544285dca32843392d11623a5c8430a626e608afb264e4bda1e1e227a5a83aa522acb79672ae2ec499062c648d1b)
(k 9 32 0x5ccb910259cd99933064844d86711a22ca712f29460d0f15e2b69b89516a304bd93b2360f160c2725c896ab25842d4b09e26dc9d993306484a72f64bc8da462525648795b2f655c4a8b515ea98988b9a5ab1830418d1b25e20cad860b1a484ab88b0c143c958992764a4468a529c9b8a34f4294294a31822985293b44c4b45592603ca4248d2916a44c9d8a8847443a4644c948a528c44d2111a1b4499e22be14a918951362768984a9262a244d650f11d65a95e0899e24dcc192b2bd5304852b12651a1e0f111326e909463ac9d89ba1e54c4a83c53524c28cb556c1261bc9a87114e1f49892b25e75844c9197b2bd2121e18c5703295912f224494528f21e2b19461b4a99022aa2949a9650da264469720a34e42a227aae9250aa4a4528953c52325654d47048d512b64dca785715e5a8770b65bc3da3613627cc997b1321ac51d632ae16c468a992309b1ec538813ac3c4758a61d690913304b10b188314728c4c88d29c214a108a146928531264dc898954242ae2a228c89890a524944d4814bc56d0f25612654d372843184dc4a96d0da58c8d93529229434953272509212b625e8988e91b2264e4b513710624c45a8e226142a3853234f115b0755444a94715115154c8797315e788408632a65a96313144c26d1b2c424a2a29795b0a24d490858a261a4f110658c95892a5246c1d8ab14a22c4292d2129e853c58902114ba93d0831161d4848a72544283189b22426d9306d14c20c8d0532bc1d44a94206321e4d8a114eb99212b62ae2c513304bb)))
(br 134
(br 128
(k 8 27 0x12f27c4c9312ca60a925342d9312c25547596523a55c9a91b5d44744e51b2824d5510895a4ae8ab0ea564438a302884aa724489f26a474988b39751714c444955252252ac9325a819d2d4892824dca69352da4c53933251cc689f10a5284e4c122c27c60805a528991dc5596a16a1326087526a4a860916132628b68c118a1a4854b42aa8d8752622ac6995725228c4c95926a23aa890208992a26697969089214c10925745285d4952727585291311326444d512ba34cb50b55644588110eaf8b49490b55443895925a4e4cd)
(k 9 22 0x29c0da4488514a1163152b26a969735dcc54a4558af1d62e452931069254458a70c52143c932051a561d6539324dc8986d2ba56ccd0af0d218c3695118a215212da20c8e913172294990da06d10a2d52d29c2a85195e16a94836a422343344d8b51e469a661a607f31410a6295526c898791d62bc9c9322944689b9168d84c8d314e2d48103b86b146999971020ee8984aa7219c1dc4098a2bc4b48b2aa4a41dc6d24c5d89c8929492720f2ae84c912272ab95514929e94a5e12908a12ab2a662ec9b8d32629685d51d16a554c188154429c3192f4ac544a385313c0722242251d2722e5330a20892d5294840770a6498499122e53324a1945a95525a1ec9585aa522ed230991361942f21347925a2f2a8892a6e48ca482524c15d2a23c94925492ae214e90939334266a384ca5e5cc3b829c4caee288b8a9e2351b0a0869262534ab92d24c979232364e4a995516a1129486544c1972664088d4745256d0a22ecc08cd17208148529272041a664f92112a46c3385144c4a52d0930831fccb8958ce10a9788e96a4a499314c10a492a12a44c13c4a94e8d8ae90e5d44bd5714618a908a38b4a665345595556c968d49695445a49794911a304b6976182cc87911d1490bb474b68a31564088e91a4b42424492d2a2234515e454490ab20a093756c8912d51c8e92504487556ca38d32be2ac8ea5e0bb4bc9188530e494ab8a31a640935046d2f2ec1e4d31562d451844a2657ccca6614eac8208d25286081f863314aa83189f23a314a684d15621caf86915322ca54e414e5b444a664c828c8987927c469592ae2ac4c8872e625a36844a360c51d52f2e4f1))
(br 144
(br 64
(k 9 26 0x1552362be2c29797110a28489844a763d41f47a91354ca692519aa88ab14d3c4182a88a31562146684494a285411550f1505591251a43145086d10a294b9159060aa22ec368850b11243c8a52a65c478aaa4ec7a8ab23a9b85ca6a29a0a52ae5b56114f46c7596229a53829d1b30454c4f8b14941d62145aac24ec2886724a5bc609411535e55f0608f2498ab0a8ab22ad370ae94a53cbe96d26e24c4292512a184f1042a4a5c8528a6a9229aac98a0a52f26d4ca8c56643e8930ce2d44a8d32362245a4a08a9ab26085aae22a69d8ab0891a678a3a16a46d354cc5544dc4ac5d87f116ae94a20c8d8a4a462aaa88930d496ad689ba2621e555950a51230a34ac87822ca34eca991b182ae937126a78224a51822c46503a8da2d4c518560453c4ad5f4cc1d44ac575590fe604919132d44d91b1162925c9330cabe89f1e25a94f17222c5587b2a65bc609872362666289313348cc69ad12b43cb395553418a458c29a64cca891b4d42fa4d4b13d5290a4a6e0c6544c12aa5645083051d18d372b629e9997907956445833a821441e4a09421a34756f1514ed5f0636b44dd710b121c24c57d3723a20c75155282be9350bfaee6fc9585246989b07924d3b2aa1955bcc094f4acb10af889544ca98148c41850a6622c2c40f49b13e6081689b3142c5354a45446996f0d6214338a713b3ac6647b0d34ccc38cd0893044584f88b20c224a788b18cb90891165581d5991164749a9411a619c5a9e28a8a69251ea1b48e95519a2e509)
(br 40
(k 7 19 0x21248d0946c295391494cc65ca8a9a4b4ac88d8f21c446c8926a4a9610a11822944593527c328c486545432a624525332242244122a0e42d4f533256429d390c21643d49e9150e23486d1167881e2154891421b44587916a06d284329824f91b4a422a4481f49516a4ccbb0ea1ac4986d19a4a4ab)
(br 141
(k 7 19 0xc50f27883a9821c45589b97213348cbb0755447587b53c3588b15660c538b88790de1fc539831d622c43891aa6ad818c1992b2e29998f306544b9ade1d65445292d43c4f43a88b2aa424314892a21166090616f53cadace2664f53707b44c95)
(br 59
(k 7 17 0xa315e1266996229428c5d88505b0612764a95e14a33833abe1261a45d8f20bb22a4a92f0a5314898595d41fcd305515e5a9e21621e50f2ba948490521ac3688713624c4293d22a1763c916126294628b53124a415c899421629584f9152664ac5d89319a2d44a4a153c3152f21e55d610699e22521e4930f154c168391062526284510e3344288b14a32862a121621545a89b0fa284c1)
(k 9 30 0xaaaa656c9d8a326a3d495a521f48486b2a2454224a7126214294608930c26287103a8a52246510e3342bc1f8d31461e4891d41d49b1060f438860afa0891d51526a1a41a87d1421621e4228c50b61123a86294622c22a574753042248a8da2b8850b12d44a45881f15e28c4d82b8a71a64488b18a214a502a8c10f2449130891ea1e52916a22c4184498a0da228ad9511350521a4a8a5223a3c94d1f416c4489b15e528851941e45793d26619442826ca167c9686312622a224550660f627849a2622c5185098a05b07924c318aa15e349591331261bca11463d45a8579365881ec2248b0b620c978899a694841a662d4428948d3266388208d225251856cac96f1fc57869a662d42d89b2c4a50c508926e4ecac8a725e2d44d962359e24f8af88512d314998af9a622c438bb16ab9833e44ca8912949372ae4ac668710fa26c8485a0544788aa5bc7f07d2d423a52126315130699629587894a4ec978af1161294bc8319a1843c48510e24624cb79510b23ac2487b1062146307542422c2c4358af12622d293043687615d4543f889a5220ca985294e13528ccf95307f1ec57c3f0bea5257818ca30f63a83d94a25236a6291520c18ca8ae613b53cc119f4dc53c5b0225292948b27c43828cc52ba4281fc4d47b14f20c8e92f07f4dc9d88b27c1683f10e5cc428d214f20ca12e44a4a99561762bc0fc2a8af15628c3ca6e26c458578ab18a44c438630da1623f8a314a1429981fd3327a968b38ce2142948b0b122a4cc5096a7887882245793b2661a4f14f43c51510628c428cd0ce22c5587914a3283c95554418c9c86f266524ac91d0fa26c5d87507e6089e8ab42495)))))
(br 149
(k 9 28 0x4a86688d8439765646687910a22c305091324a8eb54c26417d471625184d87586f46c46c7f2b22bc51a6613255851942044a2a0f61881ed4729e3a8c521e4e45294618aa99721150f2518c114a9484541d54f156584239292724f452946504a9828cb914a26c948af3145a84a9822c450a761624dcca81b10e4ec3583313228455a5e28e2ac284588c10668a92d2a63ad230b118346c558592522e436899036946848454a31e42d445b22176454850a33069d818cb554c2d52f10948c2b20c5332124548d84aace2a69786910a224468992522e4c10629162ac5899a408162409764244c8af0da1fc0582b07608c328eb14222c3daa64a8a322a4ecb09572463b83180ccb1a2a51c3492921e5cc46972294531470a70c62e4bd848d1514a2d4578853ac1d8575646289180f25c9d65346b07954c6092f12f2725a81fd634dc2b8999022bcb117b22c4dc9996303da521955f25e3ad3d1151024a8644b38990fa64c2492f2c42ce8a93906558d370a222c52509065c7f454b381fd155bc524565155445ccc5079094a468aa8e0fe1450912d264979722342249508925a528112589494544689513256481109214454b52665183b858884a52448a104b4a31fcac85b1825c88d0b922c28d7307f54c9788a9022a64d93314c9f09485ca2a4589b9462c4378873961fc5087733665c22c27c892ce5ec5a8454b916a518cd14222a2c69b8812c55f0a71123582251551c18d2f26655c5d88a8b914a2845899b21e4bd930be46cd3)
(k 8 28 0x162266408b92c6544ba84b4a34dc205530b94e41ec2c55f26663c9c99109354cb98eb1fc126264b12bc58cafa264f44dc5ca5e14645428cb112634c368698770d65cc7a9391d625ac88fe2529e9e21760f10f146cbb2761d49e8409135441a52d03496a8a8eb1263b821cb118ceb25a1d4338510fa2949882d10220c9b0b110446cf5044d392c4650f12bc27a349560631692ec694dc4b420d1b1fc3c45294622a2ad0119a10f204968ab06315626d1b0b5554578f10a3294990b1176284968b24a88d8710a32e48b)))))
(br 105
(br 134
(k 7 19 0x272404318a32be0b34ccf11574841f5510892725a9490a8976ac850aa624c8e88098223a404a71012ce43825e50a26484c29552724ac60a5212b10a5455926644c4c53923a5c8275012422bc9788b1465649c8a514e2e4cd)
(br 89
(k 9 25 0x5541334ecb90a32947a929274274608fe17c8d85c84e8b94e44084680a46c84aa60b288d12e5c9091e42e4cd1e2ac8878a35dc51c58d2b52c3d466a7a12b2e46684e9822844c8958cd1d49a866a7a2760d80a24ea7651818aee8f85c9771ea4e4ac91d2124ad2f051a2a14227461466aca5ccb90754244f8a527a7488a93b4849c89913a28431a761dc9a91d0750ae18c3f88311a6683194128c1fc4186e5dc5641dccd146b2822c790fe08c105591ea528134c113a2588a87d1e22749f0cd4f413a3c9291024b44293d26a2343f88319a97827c4121219a9e9d208e4e43b93d1d246c788a113e9082852b23a1642383ba7210a338be538a98c12b24ecc29392ca27c2368a8752344c9292aa2849aa022024e49795d32e3d49e95744c2422524e895a72529511823c48d8b08f11040c64a43f94a1788da2a0fa1e46089725a274650969392949b9294c445445458c258631e49789ca769591b050a72b98258820f23288a87625296814d1d08d194f109d87b0fe4dd3927428c5387b0fe0762097743cb90a506513e9a9592aa8983049893b2b6275372363b84ea7a4041dc2744b16329c5189707f12e3180f06e2045349588d17c0d91b25e1355941b8a68be4057713944c2629c86524a44c9e96114a4dc40a762262025649e9394ec3a8908b922c47334b1)
(k 9 32 0xfe10623e5c84494e2596f08e2ec4f866916a99490b21b4508991534c42788fb362b83c86e06c4a4af0b918228474831a8a90f272458c12c42785c99a2d53b0a51724a4a30d6031252a99010de2ec508a30d60dc3316304b2e43e8a312e15c2245384b9729d884a3e2be1b83b18c57c0a614a8f8472a2458cd2ae4045aa76408538a988e4385f0a596a4cc2044126215e4cc9da2a21e5c85ca722e2272af99a2529e8f54d40aa1e45395b10a234a593d1064a48793e3d4528c119a44c4ad390d61c44e44b91f2e42c460a662be448ca0588af27c4288d2269b8a11120af226214468a14dc4c8ae4244248118217c7a88719a3b847c189622721fccd0cd3a44f8471764585c8d627636837087a724389494a0fa40a564f43b85f0992bc15e4f912146334af9ea1eabb93314244c9d13b3c4c184ec53a5624c8987f2b62269c92d0fa2ec99a5e46c25212e9d9332848984195e1592262843f8970da949511732ec499150529e2544979ea448748ca1763e83e84493b1260ecaf07d1944eca707d1fcb11370f54ed0f08ea765cc898279ea5a84ecf53042e44ec2e4a733e24c144f51062ec8907d09314a28cab851a1e21e419124757709b81550f2ce94a761dc7a8bb182238448c11944accd094a769c829c3e8f2224498710da544349151ea3049f0a517627c3c9612b66143f93725a5643693d22a24c358710ee474468bb97229cf10afa5255c3e90e4591b11315f1ea2aa3d4b9182285291262268488984bcb926e2827a9355dd1f0bba3e8a88a99a22a8e849a6614a44c1b4a114e5d8948b122a9583d9091ea474a990f27c14e5289711627c3b96726e24c4385aa923342251521257ca59131e247427cf52ae16a17231913544475334ec8148404c4a52c48094b25220c9e8994d44d4a12a2304ac939112424c5884ade54c9f1e23d48d8cd17221d47)))
(br 102
(br 134
(k 9 27 0x2d0369720d21d418c9925e9584d92a1dc3294e604898538b30ce1543292504ca669589527409b2e42694e4185c8831c45a899899a622d2664c49795b44991b29253c9c83494f32a4191330426a195532460499364ac418a792a5bc9904a9984cc99246154338fe0ee5a88b1661464ccb947429ca509d1361dc8987f0b223a6092b2922e45290209305b46c1ad3914f44c990922a2a489988e98221c690812e4304250afaa2338510995642ae48d2b2662da5c97725e44d2d0b91321022ca6095126e19c8e83394a14a8da9e5844b46091b4ac4759507508b13a0b24a87118c26ca50a5063304812c21944cdad5b429e4cc990b248c599890e20da6644e97258418d490cabb84e49b923264b0ab2a398a29e1326286298229c328812c2ad8b494916512a2952d12f594628a316a5256912f694bd889aba22c9b95f0832928d899b1a4085cd2d4ac1d445937256314d297b31257ca086955c3144e8e22928e82364dc958f2b292f0b22d4da8711565d5311652922aca08715441e5392b28084cc349252145a89514a12b2e43495b20521)
(br 89
(br 116
(k 7 20 0x126404248752260ca1ec4dc932e6102629132542264a8fe1064056110128c07aa986d1164d8b190921e194a513d29c29c29c7f08d25cab0c692b464c5532fa346978408362348993711525a4bc929514ec4b56712519c266a992d2020b4beaba06a254329252ac918338758ab26e2348793312f405bd2765452b0a4a5e5449192525ac48c4893266544cb9bd2264049d8ea4e80c64b98a11a5249d2761ec4188b1461441fcab09d29cb9)
(br 96
(k 9 27 0x4592329e47c9d9590da20c269151565c83492e1d44d8950b918a26ca088d08faba4c44a93a46c99a722c40c65c8ab2042e4a08b114e2544e89222a15646d4723e43c9da1209d62d6909d0692ac214808b91250ce454a890121e4e93d1363188d92321e4ed4d11525446c9d96257c46a921624043f84aa2a4ec9285c8ea3c81a46720243c2c82fa9a29e3a9632ee3029da6e24615f0dc43d7765c8f92f2764dc55a42272898268a78989ea2462b2a78ea5cc4253d51ca68530ee26caf93b13322a29c9e8b10791d42693b2a257d1d12326256c9e91f13627424c8e89d2ac9d93760410245446ae24f4ac8b93063029d98918913418c7913d1441e47514d0ea4bc9e91f5ecafa1e24a47c628eb11f12a26d5927a2c40625c94e06e29e3189b276135091a9332a88a795f0a7694a8a92102b49234ac46c5954940420c8ea2627a0cab888da9a236af84d9720ca24c4d9492428a8a79150ec1d53b0970a22c46308d2ac7a88a8a4a1e1fc0e8592262541d4f51473149d4e553)
(k 9 23 0x5748a885524ac92f12b4dccc88b2a254c21ea68a69154dcae8aeaca3c92d08a8c6144a68428d228e958753126451b169063524ac83c8ea4ec490cba1e4d416443d3b3065454914729254412abe48c1fc54d0f2569c8b0a0227232e1649a8f52a2a98ea0e20544b501101101454919212564b4ac94754c1649d1015f425e61d3b06d18c0983c84223ac585907e2a6968a992b5f490a1e12b2a6624790ee5f45189d1d48109dad25644554913d4844b4af94d4e4274969631362049da0213b5652b4dc1e4346a992326aa687515d1a3136a691526a9c92b1494851b2c40c4524490b24b4ab2120631e4ad90f14619cc506743c1e8791ea1b42695f03d26c810b11ec4ac9093530e44c6287b2e219cad91f1d404d204970f23f83a8a692e3e8319061461361143d95f1161d4519472048506323a534b88d229a09722d5921220c3e84bc9b2b61a48f8710b215c3e8f24681eca31444c4258a787f0693150f2ca454a481883627643d391ea214272348790f625c4d8c61ea22c5350f0f40a23f8ce1ea26c3d5351d419d1327407f1443e93a1b41f83690621420ca305b0f220c5191f2421b43f91d29a02c7a9160512743f89a07e4ecb10830ce276458ea14619c6329c4544688f8fe11a1b89b2acb9)))
(k 9 33 0x1e40ee318672763d43588313612426c810de164991460ab27a17c298c61dc750810dc1083ca6e132528408fe1562363c8a329c1e462863106304b4953404be94b21e154338b510a3042b8c526e47c5294917346c7a9812042bc418b50f22046908d8ea9c83a8812368484185a4811d24d8570e92ac294a318418c18c518ab45499099236538205531463f82b829d2318128c0c4a7851a2a58c4b88323e634632e455c3ad2354c15c4709b15f2d255c4186b2f6b794726e22a8f83aa4616251853ca31fc45446a02408409011d25284b4b929e2054b0a896d2823d4a494f2de292b28a4a62106d69372e44ed1f14a4f480a7207520c20c3a972214468952022942e4a72ac51c2be41b1a2c6bda36458358c12724244c88b0fe1326293715e4ec15c5314e28cb08a99d2134588ee9589b862a3689826c26cb921228cb0818c8b46c22cab11b65c5284a9d24bd2b0b114620c8092f21e65c529331d25383f8ee44c49aba14648ca98932e229c418b512a46c5593d0519162564192d2662d42ac952e225aad93d6042e44594126612c418b512a7649ea9227a8485590f3866089991f11648c750a989aa66102a891b156a78a721e57c4cd8126e1d29e8b547414e0c658a2a47c498c127a4cc5aa720c534e4548d9510764f54f04da6621ca895f2f64547593d16a12e588af4ac8792302c55122a5c90918a2bca30c523e4993913929c9bb2e12b3142c4a7294304519391164249b8459d23b88e854cb92a2628e927a4248fa2690812a12a75a465a4125531232a63a8a510114a2c44c84d28c3ac4b08b14b3ac268a5146234978b20f52c45595322a5943d828c8b1722984b0ea0dc97aae07b54d0f0690ea3049c8594cc1a40d274a023040dc750695a4288f515e42597074ae63c8af933133272a98a311a2c44c84d1dd2b12644c9d)))
(br 96
(br 119
(k 9 28 0x24a4b4909764ec4f494a722d4628328ea898a723e4dca392b0898f126c6306327a2c43a95b23e4a53108989518a5d96516a4ad1b0a113616c2192b1ec18cab0429311554a4538ab26c8f906106918ac9374545a49889b1312ec8a91b16a08b53d210892ac16f48d4f12a47c5d96720c0da4c490a4635833096aa65a49489912d27c4a55f13b4841b49da722429184196a8995e1063140d8430a65cc8a93d14e51c4f84da625989089d26222c4d88919715f2762749895325ead850aa255c4a58313621513256226b18790b625654ca891b2ae214a708947c47d15026e4483329e4588d0ce1e43d8a7a2a1f5212ca2144aca128e47c5589913a29e97a465c8a5931031a625449695917247d630b364cc197303d2542e47b17620c57c9da4287820c46c98a1e47c57840ad2106ab92a13a4accf85f15e2e49b91b23e14c9d99313b23ebb92f1ac2544f4c523e59815cb311227c5d95521e21e41a5229e17725e41a522bc4f93b18a4dc5c9734844e41ac3e88b172ab89b25227cb489493d4844a4bb44c26c54d574550914b12313a9e89ea3653c4489b0952523184ea5e1554a51310f07d1d44585514e2243c40c51b13a4a8788955d426cb52c429643c9698b2e62343d92f17229c9d0a754c48d292369582549d16212c578ab14c2a60d227454d291dc338032b627ca586b09b57d130a112c118978662523183192543c4bc4fa8e15f26d6312f1bc162a98a98ee554468a992a136b997528208c50a560a14a4af151434538ab2eceb)
(br 134
(k 9 23 0x11a48c894a415c9305a2ac328c528e246272498b913c3146307926424c5d84685a4aca092d25e5549513a12a2ed010c520426c9584d818c930f24c8691729988d0468338d64d98a26626c46a4203f24c3c8ab246578a48892725d899a028e82d812abc84f25627427c5d8d64d9411714b54b2461325784ca5e31a8e880a369882ea4d89f2626356911a4e413e9988109f1a49792d2726289cab624a1534e44589ca424b4c510a6352918515720c7f08d55424a4f93a2624e4948651f42645091d2a21541b8850fe2542748d1511f457d551312d50108d07e3065b496a5217c229768985d45a92525e0faca9411795544a45a8992661a4d4a7231429e6297289862a8e4ac5112913940452cbb0bb93e26d310ee35a95896ace53caba962341351d04c97929253c9692aa89410a7aea5e4a48ab2525b553151332574a094d0d22e44285b55f4ac98949252b28a789c92a524ca8a5adac19851ad2a2475254cc0c62cd4b2ce278a895f12d5d4aa9254842ea27d3324a274a09832564b523165202554969412620c69589d05e2cc9184b46c53c664544329322eebc88d17755c5c92911d6145a5831292ed332825545548e9312e25d4ada721769292344ceb)
(br 144
(k 9 27 0xc64e49590f23a0b10fa4a8a727a28444c2c55f3d40de578721ea2562249523a22a361064cc8991d2b224c9b15f4244cc24c633ac22626d5f14d0aa4747aa363ac770c52b21e57111d4ec1f43291b09247ca68d20650ae428c54a425422c254af15c2f85524a21425c690c51947591a09b4548f88f94e554a88c52e426e4ec8e863224538532461944688d88d89e91b2b619c9d8f544c3191629c1b85f02c8fa3d8579061949513b2e422ceb16a0573d43e8eb28425c931d415e09229c7513357c34a3612a3293b0a74a40af15c952345a87a86526c48cb907d2846d11305111315caf54d5544c9793b0fe29c3293322a2d44292d041144194224af1a422c574a415c3b11507b03f3145085748b10613c87a2a1fc7512930a22c8d0c522a4d81947529cb90c526e1ec4d9131624f45da3a0ea13699ae603a98a9482b87b0762143f8b95544a4bb08a1a4ba92512a848578a787e498554b927624c8983597643c979932e67a89483313618c3497314229c5d93312623424c851ea4944a9d64f85548904111a27a4284b2ec928651722528f91d08945453894a76082198949d655862831a122aa7a8498f52c48a83e8c54a41f44b12b4ec1e46502092a29ca989f3ac5cc9d8aca2a5dc2859f18546c18c9709f14c8982088514e628aa9ea5c8948214415548e9560411629989326cb3009e3ea3a448998aa644565152da29e2c81f55152428892af224a52469024d1509f54c9b4ec2ed1f2b625a2aa2ed134a469456c950bb494eb15611554c5252f15523a48d1b1514dc9d844b5a11d22513044a565244f8d27a836eaaa522550909f0c544ca78eb06d21e4d8328d21365988982a13e13c318b62141d4ab0833d48f8972e481)
(br 149
(k 9 25 0x48c0c68a92d10f3d49c9624748482ed5352c18c4b15e1ea3ad1b123302328830328811122149b15e3c8424590ce1d462837048c6342458ceb0722249d11a2123ad1d0f20631f41fceb2ec4c83685d9764549c8b50da3193b0f6a98a70de23a3586711a2649b09b1d62749888d0d60cc11840a9226426d372729981e9011d61d46511518a2243a8f520c4744742c4eb18c4e4511121d426c9906309d1f58308d1321d48307d2f63ad0914710626cb98a707547c2c4bb3d51b03a88d3068d93b2b22c44c9232bc9507594e5c82481e4b518a2244688526c1d9370634ec3ac34a3a424578f52e648c14e2249da52454628af2e648cb694f13759c4cd750b13d40cc811940631ec75a96454b907b24651c848bb15e20435a5e1152e4978c520248c9e8af8b910a4b44692327a314a995e4247a9062464cc5885c9233aca795306b4bc9d09d1d62660f2409362bc4192a4f8ab18116725e5647d25214e5c84b13b1a49982764fa2a4944288b0ca2344b8f20b91e44b83e92a8e82543c89f29c7a91f29ea586c4f54f42e49484a916274eb14726c3ac4ea0209613a4a84a93326c3298a30609b2044e9d627c4c8554eb4a429d3b23e2be8e88ea6e58829d092acb3)
(k 9 23 0x13914e27a212538539ea3ac4f0eb0f4265331061d61d42c85f1063c829d2f2e409d5543c9591f49e9290d22e51f0104b92123a89d9ea1dd1514f23620425494a5e6285592926e2750103ca5214c328f113a454998f523e4744bca7972258b291d0f493236124188472722e2a38651562e42549d25218acb9310ab0f280855b061264f93629e2ba5549698d24a9484e81fcb93146529655c8e813e32b0aa881b4c54f48082beaaa527584f90126c1d4af9692ae20c8e9ea8981e95d0992543292502987b2261954f1021e48087727a1a414cc524a2c8758964a44747583f8d2252538971d42541f87513225c4e93e1321324e9593d4b101b90915c3ac9d0c5204258999e209a1e4691331941e42042492a0ce4e9832024d84a8792b24dc1e4f14f42542553d22a7a89c9562ba2023ca5221e4741644a9d62da4d84913323e46dc311a1ea1f4990651e246c790954041949da6e22a25e75a525881fc4f2aa274208531ea0fe1e4a72e549)))))
(br 132
(k 9 27 0x22c4926426c5b1d20da5c85c8e927426c970899723f89782746313274897236a485445123a20c7895928c0465786b07d2cc29e25e0993228e449890aa25c4ec6b1362bc5c4710da4e8294a361422c2bc4fa4651c599531712ae21428c6d4ec296368c68fe5bc630918af2ce4594709b2cd7b1490b34952f12f43cb906914a2648707b0892464e8448a3294b996316628e4c88325412f234b90a227ac282c94a13e348b89326641b48722a9480ec5d8c989712f28e505690f641833254b98b31728da5622a48c4e9420aa29414a9483a8924bcba925292504891262ec27c8508512327ca093b25e5d43b91a0d628824a3a46c2349509f0ae15e8d89b1294ec43a7a1372a64a92b2761729296d1764a497a3e11315c6113d0498ae4f8b92841463a88d23e598448b925a1b48f9d29082643a49d11b2249792620c22c4385f106b183710f1325985d91b13a13c358af12446d2109d28427446d3d1d289843c9914221ca3049b0654c438a308927489846ae20c48d9152aa2cc0d25c45926529059a5e2c25199d09d5c4448a58d64541e83a91658c60c8fa265c8144b92760fc12620c6d22628c528388c6d68afb3221c2e4750448dac282e48d09428c388375c41b41449d0f42e44686225e2e5210349121465c893154164b78c21124a8a60da18d0f16625e4f8490ea29c2f89731a55c51a7a0c4b6834a5a25a28caf12d28405a4aa2a25a4f49b9612da10f4f469142494450bb16918d490e912e2ae578a125ec284e90f07528d7107493b494948a10e25283a9721534b42bc5288547c254590951844f95f272494949492e2275553c4ef)
(br 137
(k 9 30 0x1415544dd29296af89e9252cecc93e27a4a8af9021123098715b46d2125a58c8e96520247c12927d2126e474808830fe1844091b4cc27c27c4dca326647cba87892a9091b23a4040da4f98f09228c8f9570aa5d963056cf11361d29ba42242b48baa3e1628d8691352e48e96313255c8b5dc484af95526e09f4853d30647c5c5332ae4053b1214e49784f43a45c8da52c969372b210211625a4993727c4189697629e8da522820da4593d0fa4d49d94d47c3c4748c29085554f27a53430923236264b292d25e9c9572c647480aa6242a881d4af1324744e4890d22423284048112a3e8ca8a146cb5036a5a08b2423c48d972294a68690ea24c650f118422c9b24a0908da2342f2a2272308712b6aa83a8611621a4b1878aa62084da7a1628e9011325984749714209f10e20459895484468833c43e89b25e1a45a8992024285cc9786b1262ccaf8b515e5a4439374d44a8409364f42a8bb1d246c508f11124e827cb294246cbc94b09b4cc1d4a532a2b6a68b28c62724389c9375444842ed2d4a456ca98f129a2664f84b539116204a591b242534a8a9e214b90909764b5230f10ea5fc598590f625c458509721a4428b508921c2e4835dc4e4579512da55c4387119454c9197126406921452a5a4e4ac8c096a808485372da5949792529a504a593525210abf98713a2944386910613e5a95713246d5f1392361551d43408d926554b184321c508e92ae52c9d89f2d446caf14613e9084c90a29427c9c95123a5c88da3e0e914657c50a42554b48890a1214b8a5206713e1a4a9a72284288a51023a4b193a132294909294f45cc2424f9690d24944489310e48d7f23654409f4b4b4afe94892ac6296b889692361420c4fa7a2528f84f887106978a689790e4ec909234e4f115312d23e4f4ab9e24e4978b52ecef)
(br 142
(k 7 22 0x5793e554550f68d96a0fa408592c43388d93208927227cb520c2647f0b528c2248b17616a24815490a2a2343a88317628c4c93526c4ec5389b2422bc519d22cc292748749361164388da7a1de26cb51462ec26e0dce91764f4338b52a24e5210b1246578c223621c4d8650b31324084a9121c45792121404e908908fe1de2cd2f0631de1a48b2e420226c918a318c5d98124225e1a4854344f4a5)
(br 157
(k 9 26 0xb314a24c9189526616627d6303aa42184b894706d4d4808994b44555112117c2b93909c92a5645bc9f254409530aa5843b97513922c4d9491292248794a29a9185296624cf109b21c0a6a98a5029a2ab184d94648c9ca561e2428448969d21ac4289312a2849d101132266604ab89910e7484e88a9d21b443cf110e24c91916166428d212b2a652c9993713e4bc9b24248c498b32722421b4b112e214214991f410a1f49f2524bc5195913a2249096a2b24b4909de1211e2949550ce13e5a890a560693c49510a16215c95a2a046a563c477a5210c91885194484958f12aa16a484aaa2a4489aa660924b4789330b693e328958d255ca48ef4e404fa42299e252819cf12744ac74a020a527ca12bc0a34a46d1593c456c4a4468752a22952113a51c4857314e14b154539730d24bca389d18c29c9b27c26a4f9020650a651ac619c484a39511534544555714e2a64d84e84f9211b4338c62a687a5621e3c4430a3102294154af13a99808d2b2142743389711a1462648b2420970b248c3d86922c538a51324cca889f06d28cb11551d425c810a3214b30f112d484428870d610ea99233bcb9)
(k 9 33 0x17f03d92948cf112e1e24184490e47c8d8931463065649b886a6647cc087d1269c854c95106aa8458c229a3c4c488707515b4dc8b14d0fc8d9621334348f8a9aaa24d6709f0974cc5d94b23e4bd350c09294349e893162348bf94d12a0aa1a4bb1464e5491353a4b18284b522a3a5011230aa8eec489b10640455cbb2663a420c4593325d2b0bf92927cb89630574aca993923619c294aa94b2564187897625654ce93bc4bc9184930608a27cf110225226cb987d10225c3f8870c65352123e1362bd2b13209b11215caf855634bd95b0f655c8f92f05f1fc578430d62584852b1644ac4484923e57cab9412ca524a694727258d3310d54431a4cc908a34ac57c7f30e56c9195723e21d1503c46d22c2191f25e598868a6a56614a491512b1169090a2c62cc26c528598f6908908d621c67027d2133628c9f10a5249795b28e77a4625c5c5630a35ec4395703d10c8d84dca34e428d2b0a35cc11d5323e1fc3390f0a307b13e86a6608d25c448a50fa58c18c1463f9e24f87892922c21a90a5621c12d1e23f80f2524e47481b15e4f8a111a25ca987b2740d29988d45454c4847b12c484368510d251c998ef43c338a607f1b43a8672a22844289912e0a6998632044e41d46d07518c5f0a3a564cc4b49999510e534af97127243cb995122a2e6ac8a310a9085101450d1b4672c64d85c4a493521a3bc9d0be26ca5897132234ac84e8ce4548d88108b4844848509d4bc4b44a49713a01e5192f1b4132428ea13a0fa1b4a30ea1461d48b4e425ca68a51321d4124a30fa27ca896259a9e10d10a51855272264af92921e1469095313645428d2b0c64bc144358da46c408348f121c2cce920cb9)))))))))))
(br 85
(br 119
(br 104
(k 8 27 0x126524448990bb0dc11ca32aa8a92f2765642422c68ea2a4bc9d89591d40c27631895a0633e91a721169f881ace0da364a32e4224b511d48d391264595313e4d4ab8a12764bc81a8e23cb382711528c1b88a9031fc23cb52427583ea3607d2b22b8918d91d41f8890f61a72a658d152763646d0932d4518c989baa62766c92b16a3063a96355cdf98f04727c47c2730e59caf0931d658cc396707d51c4f93a23e07551c5c93148c1d53b13e65cb392f0fe0aa27c4e515206518518932d415ec3a562464849589092b23e28d8725e56412cb505527d1d03a9d64e90e05a8751268190e2743193624240c46d1d0b227a5788d9032767581248d89d54c4545f27e484458a607147493081a3a5185786327c97)
(k 9 37 0x3a9b24dc4695306a19437818d15146075454469b22a848848848915154949ae1b278a720260ea378a32ae0aaa987b0911b24f8da031a563aca094f35cac92908f4c44ac4acd91424a449a724bc25e0624986335c2597329e3ac2e46f4fc4f51f2ec0ae3ac9d82aa6e9fa420d923e154b78574fc9708f40c4a46c85844492913f4bc2552b35cbb12e4ec8188613b2443a96524a2643884e44ac8a8c648891a7e55c14cbb14208c949250666b83e92617224807cd748426a5c8a78eb2b224c4c9b226a555212ca4940fc5da2a25ca31e20552ca1c43d9464bc378d926a4943293b0ae24c4307d18424c955440b9244d729e25c4a8612be59c48cb7aa640c49a3609aa56164ab93f24428c6d27617c8d9720cc2192527a13cd723e0fa2342f84f2b22ec9da6e28435d6713223c1f49308f0fa4a81385725c8195e2b225c9b0651362044488f0861ec3a83312b40ca704da7e59895821a9e11a18c650d611e3889a94e4f417240d754c45649b16646c928931fc0b21034ac5712311c1b47109a8ae298aa8590e214cb3957154234971465c88f0ba4949e8951264589d05249ca62574ca985244449572ca27a5995124240c128650d211229c12f53c2a697a7aa38a70d94c45d8ae9575545552901994e8f859ace2ba8d8aaa42204751367582b89084daaa9b9672bc06c9368193f23e9d88195e5ec3e92928e11cb29512462cd2512b08189b1664f4914c412923059124948919b2485153042ec8a890897132234928650c224ca347430425c3ac4f2249a8810fe1c41364489d15e1fc7d01b936a78951460c6146b18eb29e4c4af84091e54cd71754744996a09e5441161a49887f09eac8590821b49a9b24bc8f91b20619487))
(br 154
(br 104
(k 9 28 0x1370a656c9e8a1136234ae8a32924fc95939334978860fa908bb01d5472aa5c828ccd05d51528c7d07d5fd3912a2ec94813e518766c81da623d44d8aa0630766c851ca793b27a284cd10e8a84912a1462765c88aa424f44e52912a1722481d8633645507d4c47a91619a0d211e6c8711422551512e484aa93f1360baa2a8ea724a45d8c204f08f0ec409291d44f91d2d44dc3347d0c23644b9c709c85729258c9585190e3e86907d474508999761764cc3593e266364950710ea4b8aa09f1163e89914621c73136578059154af2c24dc9f96926251c3f8b51f46c84b820e9c8b23e83ea922ae6c9373342623e8f54a44d93a2c64cd1b15305909b99ab4a565e4275292aa2d44a8a98d92665aca392f12910e5188a8fe2cc318a127c51c4c8cd1724d8998b92ec8ea5a2762ea4a54727e13314d5b26228e8f92f14727eaa851c491764b4c993b11ab084f95b176be89092f61c2a65cc9d88b27c4cd392fa554ad91f59c54d6313b4f48d84f4750aa2cc695390a9b4a3984f92d28c4bc5325c2ec57d332c626c969470b2ab84f87d28e60c3494911e58c2595312a26c2983992f1d48717d13211b45549474eb08d8fa0fe5d85aa3a1764e88d0993347a89b24c2742d47d0d247501)
(br 102
(k 8 22 0x9f93332e4ac972be2662a696a8e12d4acadace13925d1b1152369b83a94e4f44e44f51512d4ac4891b06e29cd912b4942e4f5029ca390718c1352d16695848a3623c7589304127a9f91614f4e49b90716a47c9e8f51029083654f1365b47a91d2d26b85cc9706365c538f52624ac438af1ae4fd2f0488ba8ea25a4d895a2a284244690694744fc8a8b25989327a1667a8af1ae28c83ad611a23c4582458509d1f4838c60de21d1b0872044d88d926063244eb09308f22d1d1aea489907d08d2441d43b0965fc66c591264b453c9e8399222848b0a3a0e5449792526646c24d3d10752424c5509926d1d03f88208e4d96614e21c3648b2662bd2b095a0e24c7594f11e58c1bc3a82f11e164a789d89b25a3ac8db4a1329e92b51c29cd918d03)
(k 9 31 0x3689105189f9220c66c83e0751c52d06a2a23293e1ae244f10d72ec4743e81a5c8930bb10c195030d746c35c5189912623caf0a891b1b25ac9d97f484b18e92924e45793100e2ba91e1b41ec97174531f43290726215d14c4d0810fc910911465789b9761ccb920629c9f1212848e8871262a89c831a9247446c7125420e4a96a087254979331e22448391d2361d4749212524053d06b8653648d13a1b22c653c578530b52365cd1d0ea0554743588f14e2a66b873236488a993a14f1f53108395e14c5391d13a99899a7a4a8a30d913a244932021b21f4378a10f614c154998a71028e81f4911394fc408d927a3689995e1464384384395e14c3193d2a638828c6b2744544547d4c413a31a024f86c89d12212a3e91a09151c9f91b19b4c4999371b281996196122274ae9690c69991f26e23490848a3624cab8eb12e2625d9ea1ae454d187325264ca79532c60fa9984c95e21c1b221d850fa5d8a10d92344e84896a40c808a74ac0e63192d0862344dc9d0c255cb311d0fa5449699f2ae196978932720b332c0ca5ca5aa78369d647c99839a0e2a27a90117612d53c8ea42063244b514f4ac7f011d472443f89726c0632443892d24228e0e6a787f2361048191f2563a85391a5c8c2890a762448d92b2ce17caf8730ba57895937236988a792a0e229cb31264f48b)))
(br 168
(k 9 30 0x11d40c1d856426c814747a9124fc4389d0813ac224391321ea598e925222a305391031663a8929b22bc13659903272234b905503fa2a494c11ea1f45244c8811ea564cb13a4f89b8579031661fc4e8731d64f49289b12e4e4d91ea3889d8484891291f43f9330ea1045995d16b13e2ccf51b26088395e15c1d47110e958658759365a87a8a488ea424dc4b45989d0ea1123287d3044850309d21c484eb1423f93b11d1c49f8b90554b91d48188714e4f44e8cb122494d907d2bc590908ea5cc9584d0aa25627c59aaa3041fc59a3a2aa7a91609d164494164912cc8e87f1664751527e46c498a31d64cd4903f97240832aca0fe0a85385c8474ac55059a3a2449b0b927ac485caf2166b48489b229e4ac40cd91224742ccb91d41641fc475490ea0c4a0a2a292b28714e441c991151d63643a82051504a388489575240944d11523c495651031661d47f22c5242d659a561c49b92f0b946cf5024440c5982516b1fc5916f4744da2a35ab492d09fa2aac8578ea134564f54ac6ca422d4cd12113e58c3a89d14e2cca38631223d49504a89092b1c4489250fe574318b512b51cd920e4747a9761960ea3347a85ca2a594498991122d44846685924a1d48a9964b49c8f128c485530d92ec8d8908cd0ea194969391322242c8470c646c7311513e4b84b95e0c4c286102d46c8e25d8a70de23c4989595e1844f89912e4a891136524d7)
(br 175
(br 107
(k 5 18 0x1764f4c185925251c998630a61ec0f8a70de10c518b519a9589f)
(k 9 28 0x202202328398aa224ab859a3a24c3e89da063ac2ccf53041829b91e14927caf1e21223ad0704083293e494c10811f4ab8aa8da2cc3aa4207d474610cb93e57427d471b255c5396a27441c5987d2ce3649c86d25e46c498204598de1b8475030c123c7a8b551c5795d25629ccd0368d92726690e254154368630e62741f41249d12a24c808de0ea24caf1374ac0fa2bd332e618c5993e6885544cd151490dc81966574554f50aa14f3042cd4913725eb585525666866a0e182788870959390572668e98221c94a4219a5549492b14e26c7a9311825a93d304809470da2d47895d2524c45192f094966224909814cc30490a722843e8872064f866881364246609630a71ea599d61b22ea19a4ad032623d4949072922a97223a3044dcf526208129ceb0c14ac204b514224243a3611e1723344989620e758478d940c4ad2910e4583e92b2ec4744dcba9ea59c1f44ccf51421ac9d09b9ea8d8256574a9ac60faba92f1662391b09d4044993609b16627d3725e0752aa9b96529a4c57523a4acb908da8ec382a9292367584e4552522e43589b096404a39531263ac9087512b40c8712b23a22a7a92941c0a34547d2b25bc809412624f45cc9593126e5c85c99a24c4e8a116610311ca3ac63ac8d916688fe10e1366c8cb0572cc10e3f8f52661bc4fa561162747593b2528389097608703352b40c4ad072a624c948b322c398999d61945a875939274564949693d44d89b9012b240c998eb2ba61ca3ac63f81f2366885ca7e254578e22ca1014dc22c2995b21c6899a244136819b21222bccb1ea2061d47a9151b22447f13f1b23d48f06687f23c4e837116318694c38fe22c810cb2543448e8551ea274928af0d1254bb08b08b40cc11213c43344dd4f0e612c4d93b1d6182ab8d10eb22c9f96610708a9164843589b2669588f06d494cd1ea32c2c6668fe2547888129c8d))
(k 9 28 0x4a5011014ccb7899b062e45ac6b0b302cc9124a1943e9821842066096a57427cf512a053154d111c29e2393a2e440ceb10146d470d10cd4fc398c115e484d90f523a4cc989a351cd115e1ac1a4951b2244079851724acab89785c8f524a4754712aac9210124d14bc9ba062b251d6b08e9664843292530603cb586b3040af4cc9f94f344908c126eb792e182206a38819728383448924c3ac4990e2a66b832896a062448e93b2ea5741944e9391322843887d0c112c2446d0971b246c988eb2045251d2028a8599ea06e3a8328f50c127c8d8b325a1d5210811ea1028a8990fa1d4a710e0819b23a8910915242a8959ea22a80895a72206908993344a8574948ea1151d498a6612a554668934bc908a995e1950d24549b92e8d89da5a12e58c8085d13a1f4a386c8aa4b425c5648112d2b12b3d44e41d45c88a8d21e95925e12c4c8af097484808f547440c978932ae438998af27cd10c11ea5d44c87115e27440c40922242aa84c8da24c3a895172838d716f09140c8d8af0b23acd91261f49193d202524598d684e8c62c83f9220744388b5245782a88b1264046d06d3649d93d29e9c961292664ac88f2d654d210839375248113266a2a2562726694f2ae56c9e9292022044ad21292ae83348b196a6828e818914551d09b0409031168a99a24ca094d2ba4e43e8eb0724a45786d1b26081392b28a8993352b25e3ac40ca48d94f44551d1e2b2822d591964042e53b2723ac43907554256458eb15e274789ea1165d805315c47976a791d20641c4389b2763d44b8b325416419a51c5095525626d7512f2366c87593a0fa949850cd594164819723a84e9760bb3649512128e7a84ea022668e9a22b2364d72356d)))))
(br 145
(br 119
(br 104
(k 7 17 0x22a0f628c4993e574898c390e3ac8191b27e2aa4dc8f83aa7e46c1ad391374741ed6f09d11c2b23d8ee15b1dca308ea6e4995e11d21c51b4e08728c9c93f65c5547529a22ab28a11261944a93116a5649b8a525e4f851a3aa384548711528c455470d223a4992f2b622a4e44c94d25e4f9591591394ec9891d25e25e7589355459)
(k 9 29 0xbd4729a4845281b0860a39163ac5287927d6127e2384f9471fc4684f83887d21c9b94617c53c5987b15c2aa5043d93e5344698712257845828c7d2b243ae630e9c84fa560b21742bc208f653818c751942ba0f22243587f26e2051528c5088d0ae0a6478155551e22842851527c27c6c93f2bc4dca088110e4c48d93f0c61464783d94e0a128c7f1d40c418ca727253c2b93f13e09a0aabe903062af85d11a16c8d8af2442445792927258c9f89caaa9d89915128e4dcb19650fe1469f91b1554e54d35c4845945454728d1d0d7081544b794f2764c44e5290d25548192127e46c28e3d89f23c4e8a3875aea4884aa6e0891ec7d027c484d71ec9f8ea254af1312a2928a786b93e58c3f83b454598aaa266081b23587b27c4c93713a3044a8a10c123c3ac8b045ac2598871bc49822cb905329e194172439ae3689094244ca693b23a2944c80c4538550ea4ec4684b0ae10e5785187b2264849d8da5c87f0b91bca992225435c45529036a529c94d1324984ad2120408e51856cb91514a4bd96335c4a88110e29c3f89d8692f640cba82ba7258c4389c84ed374845390314a594b92264589c9325349f099102308b789329e8d8578218af28c21c319721463a8a79162941fc35caf4a44f4c6aca1ae4fd131494942bc92a767887897b2c64fc3191b15929c5556f28e234378651020ec899820470f61fc4f9224a427c6d09f3c4609132ccc503f85190e7891b1023644e88f2d45dd291824e4819612c64fc978572f61fc5a87935c8f96f2a62441ed1b0c52045389796523e5bcb18a34742bc8f0304af1ecad93f27258cbd8790de28c1d87f0d618c5a89310223d3713d4c44e8538d73645548e9030d24fca509f44c77))
(br 98
(br 129
(k 7 22 0x22a0912be4584f8aa268552be1fc508312ea5186b8da1d4578b32e45653d0de24c1512be8a8c64e422a6b8c160c3a8b332e2bc2689c94a2766689e9329b85c97559427657d4949408b29c1b49f2ca294598af0991fcb94b436a9b8a524247429d730d751cb193b53454c1ecd71124545c89f1963348109319a65c6584a9ae6b49f827aa394e4fc9b94f18d1b)
(k 9 29 0x1592264943a86d0ee53c9d92905d2de264a3a2a15e608a39e22d41428a836825035a7215e5f51527dab09f54c468c1045a2a3044c97b14a5452916f1462bc9c9512ae7881464f8da244468ee08a97227e22cf127c8e8b78ee304528cd08f8aa1acaf1644391d14a1f44c8911164f8c127e10c22c6b0ee5bc8f95709f2bc73051972294398a693e96a560b927610eab9162d4948991461dca70f12764a4cb03f8cd28c22c29e959e25343c58d1294b416c731821fc4c8b527c56ca3aa6146538cb1140912e48b2264746092d19a2d46b9571964084dc7891529e2ae5786b8aca5a8e93f4ac8997b254112658990a34a5332362aa0b24dc838c12bcbb8439725cc14a9489d83b4f49984ed152e443821d7f5dc4ed2d29a172838a69075cc9f09ba7e44c5299a17219f20e4891525a2d49f47413e5545c91525a4585190e368312af93f22c948ada765382ba3609b93e4594f1122528388719a4089c9552361168e83294e2528384599a6585248a916244bf86d25e554ad939266ab8284488890c3a9a504bd9332a62a2af8fe1612524dc789461cc438d627612218cf132c1ec8127c8d9ae23a23a8d88d9021024753b13b4e427c390750551129488710246cd71dc22c5384590e1ec408a79e213d4e4d712d0af3c49f255211210a71d446c4753718c23a3d9321323783e8a883d937244789395243a95f51c948408cd1212e53b0a89720f6458c10293349484a87d1e240a562761828e93e08b334488f129426e40a2612229ca395725a1464dccd1822264591b4fc1f43288d9326149689f1461844eca51dcb30c10ca28c528af0e612a22c8908946c7883993b0e22245a93e122a389693b1a44ec5654d0d73c435d472363353f07311308b484668c629a9d831a369c8659611e24383f8a309b8b241c538771661e2544d711a295211822d48d8814a4244e913326493))
(br 70
(k 9 31 0x22cbb0c1254438cd0cd22a2649495525e1dc4994e23a29ca30bb32c46c898c115305b2765c8a129a0f23e91b07924ccd1132ec4c860a525985794711b29c4a8891491d665860d492b2488e90eb4e45648e9662ea6c829c9295b29e204a49650e612c9c89d1222647b15e5ca06474cd13a1cc898f522a3ac4ed2112a19611e2b9a20dc32c930a51dc3352b1031472cc910b31211668e98219a3041dccb22a3ad77022d21266254772524e49595e166244908a51d67883f8af61c1392cc3e9493344c8a39a23ad57065a4213a818f10e655c9590e19a244439721262bc5291527a44c608911724acd90439571645bc21d1d3343c9150b3244344d91e2518478cb1a21dc21c9491654c2452b12a3c4608b941c095484f51224bca8878a3a4e444cc122a10e528af172172254d90872ae7584a8b31a29597619a1669c8910d92e43b85c9024fc9789092a1662549c96f1e24545c92b4742cc9329d5f0751220c62943a8af0da274166328f113a488791d24a44c95d05324256d3b32c32cbb0a544c4a45d91313a438a39573ac0b24793905909256549102264cd1291762cca39631321d4669ea07f2cc788812aa4a43b8598c629c378bb4ac20e3d49995d2261b45787514a6583197654ca68872561824c92a139164ad98519a1d44c8790a31767a8a9aca40c4a9a203c9664847a8319161bc398811a2668f113a256578439225548e8eb14a5cada2da5dc8394f2be304544224c10625346c8a74ac29ccd0952bc18727231831ada658eb28c4dd1b028c6312a1dc99a061965397b1762bc60a7e146498759724a4d7)
(k 9 30 0x2261667a98261c5291d4844e9631210aa4c495a7219683898aae2b25c85999a1962ccd91331767584a83ca424ccf10cb0f12cc8994f1d62ec4989e93135c4eaba096484898eb22c242a9a3626432c4091b2ae43947094af64e45989d2c651c4dd1b24a264aba9228e1666684a9ae2d42a69c8f529e364ac92930418c54ccd14255d4913211643a2a0d71294dc3ad392625242ca6bac628e5d972146998930ee0734dc328539d624c454f13044e844d5914a1f44e9660f65a818d2132c0f66b8cb1164386b9324f858ccd10e1cc9792b2ae2ea9095d0eb4e48a86b93922a27d1d14a0a38ea3644c8912726b88f19a22c4397204e99a32c750ee598128cd2d48d89340c29a66ab235c2d9552da2045648b29e116c18891224543b91d14e28428422ca73352b0d72545a86b86b976364458eb13a2cc669132f224cc115f32c4ac6b8650ee23c5089d1265545a8cb30644d29060cd71462cd2b19a24c8ea9211357c6c9592a646c968a48892b28e94d1554a44a49ba2a12d1d41d4d90ba5c8a093329a4744996f25e2ec658953ac454cd4841ae4bd212be5244e890a521b26690e1d6334990a70c19ae1f49992d2724bc60d1d18512a204750250b2af8a7aba12c378a39d665835d8306328c28c872e422a5947493d25e1149096b12a204438658d90e63a89d57c9f1070cd4dca39571d6a686b92609f23a23c752cd0315505b33429ea384e8cd2725f52b22aae8a10ee2244791308147419aae95e24c05b306518958653645797246cd711319aa9895a520875544080aa15e949726b85d0f28a90725a4f48e87716624d21045881236224478a11d43c98323a2748a9763064c8a992a0bb20421c9513a2649d8af1d65a84fc9f11b26e6b8aaa26206668992a60654844e92d2664e4a39074a45f4b50cd2cc40c90a3a658e2a88d1))))
(br 151
(br 67
(k 9 26 0xa883d4931d64049ca6a102968a70cb31446c910499766c82ecf126c4b8364bb2bc0772ed1318a1534d4d71133acac8f52769f81dcbb15e4e85d8575292a26983b0fe2aa5c91d11d4b4498a8a4a2a29a89f91b0fa4d49691d1726283f9ea1ae7581d63989713618c49aa64a89691b2a625a6999a0d72ec53ae60f12ec2ec3e89312e29c52849a6a06d53c9b1d64085da726c87aa3e9081aeb59510f657c9e9932522426c86b90f346474a398a519130489ae2b8532021f4408cb30e518d913a3c45386b4fc44ceb04e9461e52b0949465a86c92113a4ac5c9472ec4d89681d4f127656c928555644889d94a5b45789fa621fc8991d09b1e21e29f9021513c5350629e23e8a393a2ecd307b12125247459d3b262698948fe1a6af89d1510769a87a8d31f432c5309d40416c4fdb951c3149b09a8fe75838935364364578d72e41dcbb0cb44d5327c4fc668791b2404ba8af04c8d93ac3ac7f14734c499012748e91309b09d57c3c95309d2ec5787123a13a69a72226276698cd2824048791d4b44b52103c8d9272485351a614a948948931c47a91d19426c699532340b21d4519a62bc908519b244c8f8bb2e4d109084f5134e425d3f26a294c52ba52c9891d08e98a35c811363643c89c8628564a73c4528ac8f209a4b8b28fa6989f136344564d92e434c6296a07d3446993a0b5136698b946c13e4e9d677832c32c9c8af0aa4ea6a234274d11360fa44c409a61362358b02b99610c4b92b2762544f86b1a6398699de48414951ca99964ec8784ea56a88544d314732ca70cb364196538af2ee4b4a79312263644ba360b2925614d321e1d44e8810d35643689c8fa344274a51253644f8af2e503)
(br 73
(k 9 36 0x11a3143349d1a20d944c488c54d452c879511029b88ea421964a9031de02f92e8e9a623a5188093604e9662b92114646c818ef1367583b8d309626c759761022249b87918215c5194e0c52aaa88c11d643cb29752721764a9ae23a4845a9490ef3ac609133c432c59889236274788b5149254689ea2ce4cc908d9103166be82baa23444cca895d2aa2ecb69011b23447d11d19634c608b31494850f0cb26e3146093153c0ee40ab223a524879ea2622044f8f118a194299361220ee4f90144c46c3884f0de2024e96f06e34c398a31a240ccd1d60791de184408bb24a788408a78ca3bc5ed3748427c7321e1824a8cd35c35cf111a52cba98709e1cc388bb27215cbb99627e4a87f0de11a57827c9b11a608448e92d42aa90aae242b784752146c4d4a706b95327cd308111329254cf1155474b791b3141dc1252a23b9ae27cf123613c35ca330e29c6985a8ca1aeb39de3343a43ac591b25983347740c364d107309f35c448af29646cab91d0b513e2948d97624a5449098713e2d4ef1d2102629012061b2598d10793356105555148434cef22633444cb30d93444856f20240d370fd5f0275392d234c988cb19a1dd352a236448859a063bc60846cef2266285796a26c4d4628cd29c2cc98a1e3d40f4950cd15e304698971ea3984a9e235c9905851d2042bd6711d2cc4e8a8aaa4fc29d390c5166705010a7254314315671b232c26d611a64f88085a9a66881cd671b23347a90f19671c40c628a31dc474ad90223ab08a48be47c68ade1b2274ef15118a2cc6c95f2da4947a91f2ce3448e859a023bd371250c126c7590f25a2944844498a3bc4a88d1324e4d71251824e4aa93711a43c6c91f27a2424e4ef23a264f14ec44c9b815ca52cca389714e14e6089d92d34c34cd71130d7554b298a2f64c4af8c54fc3ac59880939344878c54f42cc34c3fa629289f9392364ec908b31a27781fc9f3d529)
(br 61
(br 157
(k 8 19 0x25a518753445c84095525c235370b929c1acb50d127c3355112a13614e3996b2aa4a426c810ae274c11960571371dc8d25a1822449b25627c4cd671570bcc389ba3e29cb3052aa64049b896a26524304b30c14ac949751514f492896aaa6288e9372ae544ad96724a4f41f55512213d25256c8f8ae5990321e698518d32ea2bc969390c51b23044d8530c629c9c9732a64f8eb11a44cd70d313e4dc6b92b326294a597523a23a8192527a3acef027d2154c779130629de6991f26613e5189095e32cf1)
(br 148
(k 7 21 0x3a98254453cd90c11462855d0a99ae3293d0862bc4e48791b3442bc688a61ae3047315132c544b50aa9ae5bc9e93134c1829097715e1366994b1726283146993e2de6ba5a15e32c968d3182314a89550c535c78a2629e44c6098d2a25dc629491d6404878a74cc3bd250539722343089d1a6664a48cb1a248460895a6e26eed9312cc484f5)
(br 175
(k 8 22 0xc14c490a6e3ac5c8f109b2d42e4d909f35c5084313329c1722a9461725284d89f0572e47908107f2cc508a50f229ccd09b18a4051b0b30d727c1e21ea8d9822944682547332ca707f1665c8ef1d644c29c9096f4dc4dd030544b935ca3059a4240c5399a3183790316618c2cc572666982449993e5782024e91b1dc9b8af34426c3b8af13a27c9889aa265bcac8b519a1131dd0307712b40c779314dc1b29a9a20e61f4950c54047583147307928c6991335c2ccf52640ca2cc4e8ee29c2387f07f1cc4f8a30c53c41664e99634c29c4f97227a634bb9551515648996924a4c47a91d1512aa90a6e0779e236429c73172a885712a1dc8790135c75)
(k 9 24 0x2cc9990116a3044dd2d1d60fe4dd210b34ac4b8af1ae29c448f10d10da29c968f12421b25c8d72563049f0d315e224808c11ae29d1b1351724ccc50b307929c448748ee1642749f15943c274cb18234451cd30c52b23ac970d1405030d70f224228e698d72e4484c109b12e8d85c93a172758d13bc4dc4dccb25646c6889b254224334910b3404475371ea3ac818951390792e4928f125c2ccd90a58be609130a3097244770a89612aa899a60ee658628cd29c344598d343c1364dcb31461662065c9223d41b2494b316a404608f52744483e9a23ac658224772bc3043ac9d25c2bc34cd118a4d48795525651c318b91ea3ad1b04da061666694e0fa29c2e5853bc5cc950d33c4750a99131de4b8890a60b93bca3046cc11126ac3c8cd09e318531a64d8cb2022bcd760c911f51b27a44ccc87913a364dc85199a4b413a36462b2a328599032345542510159409b99631480a6a36466b2a3047503998a1d45c99519ac285189aa6e5a83a8d319a5242cc658c29823349594906aca86996a3684e4d31365a49684dd2d4d4d106b9822cc6ec6d16a32c6892a0771a21b51d0be55432832a9e2cc6349d16a15e26a68a2623a7784b9d612e6b89560c4d4698609353bcf10cd3d499))))
(br 79
(br 148
(k 7 25 0x1b21b4a393f0f26643587714e274318971a22d452d3b1820d92e4908e61365793109b1471a2599d61366b81fd1318a658495511de2746887f14b2d61d6959724c4314af12d44c2d4658d116644d3b28c314b28a5136242ae8afa7e25a6891313f4953303793115935c8104a4f49292d0c62bc2ca608a30f2294658d10aa2eca5912332344990fe44cd313f2f6344f5)
(br 58
(br 202
(k 7 25 0x35c545131721a6998d90b9274988609ea32c89a6a3bcb787311d3144a8a78fe11c5385c9362d4608d10c12ec4dc4496d1a252c1e51d0fe69823857226598898a7a622e46893a18a5645992e318538d712a274304f52624086b8c101b4d44b89b1a22eceb0a72421ac389330f11026285397232c7795b1a21726c8eb4ec1e21964e96d176518969a6256598c295d56435ceb14b3bc34cd10d94845bcb0a060d73c5135ac30501)
(k 9 25 0x3c4608b32264e48ea6e2644098a3647589a9030b64cc59d6b32c2266296a2d64849d9a227a1fcd39331de11cd31370c50d31a4f11b21e434cb50cb304d716b22634cbb0a313f1d61c4d70e62cc5d8991a25c83147309dad6699331725380328e101274d580fa518d61cc4856f1362cc3fa6e4cc26d4709d3ac314778cb16a304699212766b84ed371ea4cc6b93f1962543f94e1b227e6293b196196304d328e25c909e22665d8c60ae07f26d372264fcc386298229c4b82ccc51822842985516a398af1d60e66b859c5394718c364a38a616ccb04eb4e40cef08e8e61224ccac89d0e21f4630fe16c4ec9b13b54426caf28e698909512ed530f11962566286b97214e3f8bb28e11d4853707f3440eeb089d8c54dca387f40c1a2699031724c84dd5f27432c689211b22e4a38d71c44f44e51d3bc0186b89706ca069b85d92a57435d3f09b344274a392134c4fc4d9212a251cf113d13b4e4b9903296274ef18c2cc26d3714e1cc5a8b91b234416c9709b35c7594715b3bc23aa893d1a2274998af28e6983b976a9b9609b57c5d8971463ac6b83055f1d651c4b8b914e35c274d118c344cb08909d0a32bd9b1c41c429c9b0e69d811c5525a44c608af31427a5553b3322648e874a4a2d44e9a600c6145d8c51a22ea5c8b51024dc1d6908ef5544b5991374c44e4818bb2f6b684d9eab58ae87125a3c4298d926251c7585515e2be8192127e35c688b50c52be4d8599de0d711cae8d12be1cccc8af25a1fc4d87d2da2044e9a62be35cb90772ed530c10af136688a712e51c26c991ae32c968608b31ae2d4958ef242204c513728e5c8aa9370fe4744e9470e62ecd369db9))
(br 49
(k 9 24 0x2cc34ca72a25bc4d852a0653c988f5103272898af8fe0f54d42cc8993357c7787313134c7593a26e15c2cca72de18a9f82ba3994e544d307f26e4b8399ae3ad5314f1aea384cc448fa1e4b78970e23449693b0fe29c4d94709a94651c1e89b0e61b43f98a5c81f4d314a2e44d8a30d6364a38ef13b15f4d44d8d368c9086c8a71723d48e96f0fe1f4a79475cc1a626cd71b23047a8eb23a43ca3a661a63144e9531363accd98d3564744b9392764b4999370fe899e213a54429cc527604412eaca7a899311462944d8971ae4f49683693d1cc758d11944b46289714632c6ba022de0914f462847112698a32263ac4b86b1de1d84d89107f194358d12263ac314a5124264af8d92425441cd1d58427468a6614ea387a92526654462972172304658539a643c968a5a3a29457c7f2661d69084d9b251cf172c3c5330ca51c988571963bc7895d1d6494c11b228e69825c9524a6b8d11252e457c4fcaaaa25b4ae9471727a89d0788eb12e1fc599821c43e85993a28c5c92506532c69afa13f1d63bc699823c4b510313723a9c90f1724cc9292d1662aa9098adc844c5c92125a9a93b16a3bc4ecd118226c5384ed752ca628d310327a4b4a88b91ea35c59d132429b8658eb09118a48499895136146759ae2d44fd131b22e644cc13c5950788ee4ccbb)
(br 202
(k 8 21 0x4ac9b1a64acb98a335c35d770999e23e8cda1e18275875972404b790330e0964853729629c304658474d32263ac6b8c112c304c50c52e412cd104b3d44a9320d73046983c5333142b89bab60363149703c41b314b913a36432c628d33822a2908d11c426e6289097227e788d11a661c484688d32a24fcb3ade1f8ef1030e634ca74ec0189b8779a2304484c51360972e47f12d35c0fe5994e27ab98909a62a24dd4715b44c43c28d3f2964845389b13140c89ade073544ad9471ae5bc9b93d20626a4845a95931407e3e9a644c80ac213d4ec5a95f13630434ccb1ea3ac899e22ed6b)
(br 220
(k 8 28 0x48513365251763143f0ca404b693d2724cc4ed5d25a17d3149909b8ba7a8b513b274264be8b52aab788990313a4a85ab322a227618a488b50fc4c98517643c80ac227243c969212660d726d3f32e2ecf110351c4cc574453562ecb790127a29dc500618a3d4368b515f18a4f45792d13134cb687e44c8180fc7d1721e26294f2621ae7584ea022267a96d5f56b16707a9131fd7d13a4fcae92d2da18ac383eaa20991fc688d9139544554c51744c5471de196758989a613f4ec3f8c51963d4a7031473264999211ea3ac9693b0a632c898ef1726b8bb54c3bc4cc6887d26c518eb1ae32c24aaf889a7643c9698a18228c8193325a275010b351c4fcbb05798a51c989a6d382bc699225d46b92d0da0e65a8790998e634c628892aa51c9b9822e425a3c9a22ed1d)
(br 229
(k 8 22 0x62a5a494952425296b4dc3c4f51a225a4092526651c5d87a9721fc5d13d574e296500606c2261f84b5652645d95b1ea2424ec539030e63ac5da6614e4cca38bb1823d4b312c2649d0609361c49f90307f2e4c3816c6c936538531373444ec9708132c44cd71d651c7782e87f131264d3176a985a8a52ba4949687889b94a4b4b496d0f1264988030363d4e295d0c538ab089d9721f8b592d5942649d0c11b256c5c8531a225c6983b9ae2029983f9d61a6314cb05b1a6a386f176a988a2be4f4a88658b594e25c6884c8b63bc4dc538971fc5caa617235828cc510f2666989d92e35c688a89724b5610d3242788bb0b951d1d)
(k 9 27 0x2e49b8f12de34c1ae9a9593161cc519ae44c12ad65f4314449721e23f90316627440ca8a6e26e1214dd6b5bc172a88fa0735ac5994e2d67584dd6b4055f0f11822745ca6618a34c97089a6e34c758a316632c2e8b913a56c4949710323a11d24496972204959212de6281e41b07934c2e8c51c4137544608b525a628f10f23447583053326cb683993334c26e629732260fa698b08e24ccb3ade1f8699de2061cc6994e1e20ae698ef0b652a762265d80328e12e1665ad370b31373147586b56c44c7f0974cc6084d9a61726b84ecd313653859a8e2ec22640ccb29616c39897172574778d91a226e4d8d716a206758a70811674ec9893d34ca38bb58444c6987f2d661c9b8ef1b32ec958a728e7889615f27e09c578d925a1aed38a50d92e4730d714c35ccb13a344ad85c9d661c89857c758e6b389728e2764fc122629720ae608d105e26cc38a70c11fc26d472cc1cc9989d92d14a1c53d0fe2744b8b7a62544a39a62ed5305c9223646092516a254cc84f53b4dc3f99b14a28e2943ac7787f2a2408359720ca2289bb8a2643f0a338a2ec4d9e22744cc5182765c922274474cb1eaa88b51820fe614b31a22b64ccd316f3645bd3d17626c555010d73ad7d2ca0ca4dc6889d0fe3c41fc819960a66b89b28e2ec5384c89d0a74ecd312c1dca394f1ae3d4898ef04098a304688f126c7584c93a2e44b84a89b12e66c808f51d61fc968a714a598bb54c09)))))))
(k 9 32 0x398c11421946c86693a0ea408608471fcb31121ac28cd112240c778f1051935344608c512a3bca980fc4d8758fec196646c788294d91e24cca892d1821deaa8f519622462a5223a2064d8eb264258e39a6206bba8e05728c3707512228cbb03a9a25780fe4089b1d47a9311a22424e43e89128c344630d12ae2447893944c57c2ba060be1f8284488f520628c7f60c0c251a760732cc609320cb344af12b2264a85189b3bc2cc9094925640c3e8893062446888195e1214744890321e404629460572cc4daa6252136294750754042545909b146c18910a3264258fe06328cef11d3706310109485e264d12a2364958c51de13a5d8f128c5446295e15e4684d982224234388c5176204cb02b95e274950cd08d284969510bb26c1f4c10bb36426c990cd32c184c52cc7702925047a83f2764d48115e5546993726d2111a2849489915915123629492865276a989912a7792d19a10c1820ea5d9392024b46696b1324d8e62e48984c9966b85989b0d9226474b318a668a31e23049f92b09b4848183c8e91cc2a8ef0e9294488ea0c6082598c22244dd5916f0c11d4f5029a5a5c82f84e8b6aa63a86b17240c77861142224eb0c51211d61ac95b066b83bcb90b90b934cd118a1848193230635c7a84d9821362cc689a60e6ca83a97b33492889172dc83a84ca6a9884d8752541ac3449b2bc254699031d6364b78d119a1a69886995e28c254f11de1d66b8989720e628c5795123e5bd370f12253b03293324a4d8b2972314788c10614847a8af4a497)))))
(br 157
(br 79
(br 98
(br 120
(k 8 20 0x1dd355449f89f93643c1552114a4995929e26e5996129a0af24c35d214f453513135554624ac9791534a428d6d3423a49c86912a9689a84cd491d20dab492658c5992d0d74844b4b94942bc598b92262d46096312966c929de2c651c5088112a26cc99531a62cc528b4a7e43c90a5615e266494609290b564489892a9a2529e851a5a6b83b87e15925a9f94d2b6b3858d3f2a667ca598d5dc878455492422044a91316124ca6a6e29a4f4518b92ee1eca7a8e256484929deb784989109114722c472a206d35cd311313645432a522543484595e31a148488de2d428e9a9131660dc9f84da4215c51cd309106b22c1b8690ae9b8950312d4454af0f432c5790e1164cc5795120e51c77883b3e21c8793912a2d45501315e2543d9331cc7d)
(k 9 26 0x2a2136968605851151229a8c134c3180849b40ca38b50ae9588195b28c2ceb484ca6a2541f5492f2564d71354945644d90216918224c969b92828a8e947418296a9611d4d4958e943c454b30b544c40ca89de9b8c0a6616a9f8b689689eb26304598a49a656cac9131135453716a21d2127215111d4548992256c5a52d1ae133454af1370af26c898ef16c2b28a949272c684889b2968784cd151324049c840a3a0945246d1de4ac9690f30456c4493915e2729f86ba264f41b5614841023489b1d221cad8d72265a81f4899552028e83995e21c55489ab61026b89fa661d83988120e4ac35d1322a1368e83b85e0e63a4909392b21b43d92d27e08e4d94e2481b49110e25c448810af1ae5442a97924c9c93f13756ca481091d22690840a660e64746b9371d22644d1955318934a15e2a6908991462e8908495b4bc8c0afa1212da9593f5a48796112b15348443a720552bd5129622a2bca596d102608878934f44f475139136aa8908752da9685646d44c44cb31393bc5a46a43e9152d4878b4836b021252d27a5b44b88991654490a6a9481ecd72fe474878449264d49c947202528358810e62b60da6b93328e544838a70a693328c312569f82453f5fc4d805926e51922359890e63bc4b95e1121d44846d0579463e87a1461d49286d08912e26cad98706a54c348a10e28a8a71022a8948a69550972bd5b2662568383685e51c4555110e29c7b0acaa20da20e8198d23a1221e8312a28a889b3e22a4dc3593510e6ac1cd6714644d2108a8f65386922c4744589c8aa41c9b88ea8e56cbe96d2aa23a128ad93f494242a89591324751526a2484e499a6a43c90815372564d294129a2041e9ad23a294c49514b4b9))
(br 105
(k 9 32 0x2ba0912bc8e8fa2944e92b05714c4091307b0366b87105328e1cc8727a2642668e8b0a26114928a515d51c8a9661022d92d2de4dca38652ce1a4d70c61cc5294b0f6264598ef05e1042d53d13a0f42989ba26948584a99370f61ccb51261b44589708708214c3e95e508a389b94a78812d21cd72025bc524908652de3ca5240c3e83d9262bc4580fcb51cc51c8105e3c42993622411429c990ae0ee26c8112e22c4c4409212664884b89b9229285aa3a136598948ea2425d4328691224aca5832a4a44892a261b34fc959e2274c1090a4a4dc1e51511627e5789d21e2cc9891313f5544081e4ad933484a392d272528b08812024e49983e9333c4204969151e23b89b9672264e92914721c584a10488ca5384cc7721e2cd3d4d4cb04f4774549c92b08e3bc22a3bace24c4549709d51c4a5611694dc4cca393d26eba89492b21e204528930a551c1dd1309d25c1eaba26e4fc879b31122264c9590d296824cb52669084f49a97f56cac98b2c24748090f26651c4089b1e4d1)
(br 119
(k 6 16 0x18225221e6c96635c2988b06b3c458d7324a4749089a86b8fa29cd91ec5e53d1372de54c950bb9d645853a4a0ea2549b09b12e528b09664750309c90f242319a212135d1309b14e54c26d032d44dc93)
(br 154
(k 9 23 0x631ae1461e21e2a48a5a6e31a8e07909e49b7e2924844549356c20447a66113274a39854e41321d63c93a35c408872421b49c8e24cc532ce28cb193f262454a89211ae52c9ea522a23c4e909e88709114c518aa2cc3c847a9e10e1e49b8e26c8a10530ce87a5cc9ba8e23c24c6904710ead8a122645828c4e85756c4cc1330e04426e5187a54c34895083ab6364c39211ae2c69b8a644c328f12bc04751c5329e1e428c23c1d4b0a5a21c369b2294710518a39b2a786b3ac4b428c631942a2454268af28c7d0d726e44ca784b86b8810f21f44796728e239461cc26e818a322c23c6b8ae284550818b351c87a563d418d072e45a85a8a49394cc2b89915e22c23c791721331d643d1516a5548e969296838998318ee0aa4b85708e4f43c89927426625c5512a1e49090127a28459b563641aca987d00e23c2b8b186b22652d290c611c5c90e2b654c838a108e6cc299931665ccb1b0e25225276c632b62547a91d51c45461c634dc2923e88b03d1e49308393a4545dc968a616a14c7d0534041c8a79b225252cc393f1165ccb1a8e2b62da8a9214dc3653d0d90d2484458528c64989e89e97f56c8e8b90c67647906b17216a8a8792a6438e228e959a22c62d49b95320e44c2bc931662446b90326c065154459221264dc318f22e42d89b0e640c26cd71422d4a7)
(k 8 25 0x2eaafaee05aabe9494e44c7888a88aada9b8b315f27e485330773441dc470a73643445992b51c11c5306b21c0a66c89110e674b90b6afe2bca58b926624d070531b241ca39852922ee2529b9072ba4b4c11495544a4b509098251ca495d08e28cc3a56a886093f1cc2995f07a1b4239070d626e7888728e4d8609b206c9821dc731e209126c491d21a44c84710e15c4096a3ac5988f12e2746592a01cd0711e194358478930ca41c771074ccc112b51cb088a88e08e3a8a50969514dc8093f1261f4408472c21d4528b529c438b326c4ea062ee41c59ab65c97327251cac95d25a554b195326644c4d8930c61723c89730a254a48f10da2445a85453308140cb9837aa6262968244650f24790109524c5a4f1304d7)))))
(br 61
(br 119
(k 8 20 0x9b82cd0f05352c529721728186ba9e4944a89b93919147c1d52924a6089494f089a726baa2899611e24dc9591d12a4949e91f2e62cc69a4229e2949c9131034944aade1821aeaa8f116d5dc9091f0c14949a91d14a1a6a3b7a0c11d48f86322651c9488723a22c538a512b494890d35cc5c92e2644a85bd3954c2bc8b15140c6086b9022069b94708b29e304b30871a6239910488b22848912129cc501b52125247c9c98a4744d95d11e1843c90f13a364539262a6242294a994d23a4f44ea06254eb0931a63645bd3928e254d1)
(br 129
(k 9 23 0x2c20a748454d153141ae43cb907310e13c3baa653c3799a24c35c8f2be18a57c9c89c95135c808eb2bc25c2e4d712a294928870ba24c398cd24420426a5c94e1cc479b21350aa3142c85d13624492972224de8a50ee4e4a308f1491dc4089712a11e5396a0af91e6b92b3040ee4983b9361bcc292527a1943984b90e2bcd310f20e57cb78a334419ac889125a53cb30a314f10e8784caae344958afa7210e5c8b7a8e1a24b887a0e3646093a0d716a1b4318c512224ccd13211e5385a9024e423c54d4f30454ce909b364334b31a228c4c455d6134c2cc4c8cd14934c928989d23649d0a79ae23c4588994f2bc6886b9a62b24d92516619a5dcb38d729c36456d351a234c9988e98ac8972be84b8368aa6288099a1595448128c218792c6274459d31822624792508906b57caf0e60628ae3989b29c28ea796628e57cd106ba42698969351493522746092d454a681cc3f12e57c8988f14a9e83684ca6a34d470810af34c1a49b624314950c10c526c4b8a511e318519a25a8448af1bd37)
(k 9 29 0xa987591652c8787318558c838430d6272ad8c528e0e29989311335c1d4a732c54d2b25407a578789ae2644892e0af22cc10cb22624c7a8a50f22444e88f1ae25c578c68a71264ccc523414cb90f126e1bca31a609b9ae32cc516a1a46c90f0f21263888d07712e1cc5288934c18a699e221c30454cb39964586085398a2349e8731d63d4438750b390265a5223a35c8f0a72e429e62a561ae4ac6288d0e61a64494618a56c6095e18510e17caf25618a3b85c94623c5a8439966dc22c4494e35d394842546983d0de51c3a90710e14c54c25a304878c63642792a0ac699ae274518af26c524544d70d21b46c87510e4e49e8a793d2bc28d2b0d624c4aca7040aa23b81e48b22652c499390c63ac3588f1ae32c5391a26c4dc6b8b534c1a53320e22a8794713a6684689a86e2e451848a6e11a66865aa60ae608304c6a8e67c9998a28e12a56c5708d3055715f0ae4e521066a8e4d82fea38de47c9b9a60d903b4cc4759c958c893929e4a42ceaf9962ee4989b0f13145249aa1e25229ead9310d29b92b0d347c2a68a865a6e3c49490f0ca2523a8f5256608ee182294304cd12a1a46c94e5981542a64cc45b6651c958932022982b1462ee294272b39772c641ca38a3164ab83cac25f49bab60af11e2a89914225c398ea0ae1dcb305f0a625c14cb311c4dc51c5318c28d0f14726d3508089b25659caf20e11c8789328e18c11c284971122bc2b87710e61cbe8b928c14c28c3d19615c3698b10e388285352cd9d0a50ee242668668a52746c89b14625c8d0b795e1368e8b309b0e2335010c63481dc899330f21ccaea022e44d94b24247413a3b8a64e42384d5332423344d92d25c484870b3a66ab8475151a4172c588b1661664e96126ea38a38ad9462cc32d3743cd30a38771269a86f254d1)))
(br 67
(k 9 31 0x28c524f12ba2044a48f97257c4a9166cc1b46b0d223ea98a70a734c5a8578518cd2e655d2b2be43c4788916a3ac3589313610269869ab618a5383992a22a65812e8a8af22c3686b23e44ca68b51d624c3b8cb0afa2aa991d1e223d3948428cd90948b9196364334518b90cb34d5127a1512045a86d2724945c93d1466297525a3ad2128e234d711f1223987112623c951212bc258d70d710212cb50f21d41cc8d153274a38a598328e0ac1c91f2fe11c4683bac61e4578498e6788122458af254359470ca6289708126c4f4cd1852e422ca30691726985a4812da4e47a97f18a4f5290cb16a53c8e8af27a43d612020a319a4048b0e629c4d8eb13a204698b51ae95a6a15329c5786b12b22cb094708114f073544b913a26c4d453a8e2ba4b4a9b22668274a39a65a82a66985cb062d4488af4544e95f15324cb0b16494528335531424ac4b94714635c4b49b4f42624749588904726c4d48134c6b8971468085385ca6a6c86c8af02997251cd31ae4680d74d4488755843595311a668c19361dc5791e25503024539129484629a63c44e4aa87727a4ac7895e53c29cb50d71ac4e8579b21a64d88f1d67784e95b02bc534d403bb0658c4ca6a44caf9594e44d52b0da948b26743496123a15e58c7512a23e1d430e2b82c92647cb19960ea4b845a56a982bccb2561c456d6d0d610ca389322625c4b2060774a48992125a55cbf83bac225c499633564c42392b28e47454c4b0be60cd307515509d4e49595e77851cab9a626a519720b28786985186916740c3194f51c0d88f36624c3589526cd1)
(k 9 31 0xb30ee6584a49d2de252a99151353ac369a2154488b21a22586591e0b2628f114e0ee349510a51e20b24e88f2ae4c4b3136166314ef4e43bc4e96a2a6245030899e24a825cd112241c818ef26e26c5a9b228e0c5244758af4e49b88f1e24a4c10812066686582bc7348455d030f226c3288199a28c1cc819a626a454a388925a26cd108d3c47486694f2cc4dcef0cb0793048188a8c11966a4bc8d20ae99848a8e14e1a56104b224788599d21c44a86887a408a490718a28cb68d32264c4998b31de51c8fa7214632c4695116615e608ef23d1d08f18214e14e204cd3224e4d393111651c3788913a5549485f14a6986092e06f2ee819291e223c1e93609b31411e3c99a2a23795d08f364c883ba72272539661372cc484a71a66584c4b30f5136334999312c2264ae94e1669a83d2062ee2b89099653c40d4757c16432c5725434c2d4772ba4e47888f12a51c6c8a73bc15b2ae25d2168c669461033145288f1e22748f9291b252465a0e878344cd11e1661666691a2942a88e96a12e1a29b95e27e16a29535116334a30698cd1dc5793607e0d26694e0ee27e6894732c26e598b508934cc1040a0653c578991034dc2bcb509b3049c98a1352ce9c9693021545389c8f231460a521820ae6292a8080da4093634c46818d370ee2446697d146584c513264412a1b24da9e1822055311214e35215c8112a3345786f076264c517911e18a5744a9355a46c8991944f4204c134c18a33553132c88244891b264492ac281860a52122494ef08f4e409b2252102bd212aa4948389b2664fcc51744a5912ba12e9a8d90ef2443088f1321e4519e2071484224d32ea4b49f97728e1bc4687932cd7))))
(br 79
(br 175
(br 148
(k 9 30 0x13f564b6835c31ac65f4518d14fd590fe67c5d8b1aa274d2b26a1a24fd9113f29e74895a7a0a89ae4f59348426e6c8ad9a65282e46b93d4acb28acaba4049a96712656d3914f52c2c66b8d91423044d8a70e62eceb0c52563acb316f2725a4ae8b939e6dc9299313a22cc39151765ec242455371d657449a9e26ea8853a7e644294c893f58c7494b54c59c34d2b51c146a889b3464ac538d72c67a8bd8cfa72554a496b13f272554a4aa22aa4f45649ea7e5256315348435d5b07aa429b83f8eb2a64989c92153c2924f4538e926e5b4a787f1ea1ed6351d0712b332574cf8eb2b653c4e94d1a254c929350eb52cc98931153a49e84fd2b51d310c98ef3ac399970c11dc26a839462cc53967051a0e21c5997214f2924f4838c158c989671de56c49a8e31469a1e034a7ea39352961b24e9512b628e3accb095936608a7b6e182bb8c50f5484b385d8c11dc698a795e29a3d490a6e15e2d44547f0aa32ca88a9a721e46c8299530da608ac925142ae88a8b52da1266992b1153049b8f5484256cc89314623c4d8eb18c4848a8d92e4d74cc29a6b8d11e24dcaa86d27a30418a614ac99335c2a29baaa534bd80cac29ae2e4bc87b31a26c7a96726e565331a226ea789b9769089a90e3bc9889a96352c26a6b9d63a513)
(br 49
(br 120
(k 8 25 0x1333152126c6987b2da2643c8c14ac92860a3a16a4e499869a7e1f4908d229248493093146839ae04d8a318211c3047b35d2b20e53d5911612a7582451d26e494b31b226a34c4593f29e41c4d97627e27e9099618a2244d94f2ca52c518e90e61e45989d1163647594a2a616524a3c8551151215cc3f35c5993f1360626285189b14c1e46907f2ec0f48b13a5c86b97726e4841ae9fa66898a38aa94f4746ca1e0f21ae0fa75a56484898b512228c4e8b307b32ca384ca6a2e4f5)
(k 9 31 0x11ebba664ac1827a93a0ee2b8344473ac4ac872061d64d4a3a0e13a544ac92113628e759760459a24792b0772ed1d13127e6584e97734c30434c658871a24ea260931a62cc2b88b0da5247794b28e43c959825642388714a32ca70b4a564ccc493f3145244acc122a0fe759610d61e40b554c4a85324a9980f22a2248095920e524778c514e4acb093615c5184899651c699ae0d3484b29470d32d4b18c116624c5d85a9a23bd9f0ae26c5edb50d640415d474745a48096512659caa96f2c68988b26a2429288992b1162ec9a9334fc2aa54d2126a604b192525651c7793929e2ed5103298232c518571132663f93506b2ec9f9ea0ef3048f1252741169fa620fe3bc95921266344d9044892ac628cd714f4cc485530912cc3b8154d31164947d0653d44789d0f52ec154b39a23644fc9aa623a51516311526a2eacf9470f23169e92114d44cd709336426c8f14a2426588b13a81a6e095a2a364a58eb2260d6999312723d4778f21c41e41f26a1cc21cd103c90735cae9412924c4a592b1a21cc5281f07f1f49c80f66ba5644c9bb160fe5383f8a60ca1e4898da23c778aa11e1b444a7e1a25986c8688f25d8344839371124fc9c85d0ca3c8552260dca89030a629c9b02aa2a62807c6b1121d62a21885523a61c3a83d2ba2a27794b262519150f62cc5642a9361ae3786b87b1661181e9b20551947f1130eb35c3f8870f61d48a8d940c4ac9894b27241c9285d16644c9f91d2664d44d8f22ec7a9221de1b29592130e272a58a3206206b793f1d644c8b1152aa524299392ba11c43868a623bc9f9512062ec89925274b9))
(br 58
(k 9 28 0x791423ac2a86b1462bcbb87305515e4ac458f10e61949b07f116389130d121c364439de0d626c81a0e1666087707f29c40c908b526a1ccd70a52aa3bc298af1ae24235d1306528c5a84ca7e3045998a1391b29a89ca6e1c4cb07f0791cc438328ee14c1f44f1153a44e93934c17229d331163044790f1960da518bb1de1722bc530eb2cc6984588f2c28185994f06e2bc398d32744cd130bb1462cc8191325629c6084d9ea11528c6c8f10621ac9f91306a304d71969b89b85316a59c5d8a316640c898d70f5304958959d61ae65835d5929e44cc508127e69895b0e18234ca70d343c1b12b24a83b3618b2e4b78f12423047790315e1a2bb83f996314518730b921c698998f11728986294e0f11b29593127a254188b51963049a95b1a623c909ae296256688c51968385787712b163554ad88f35c58d1d1ea1ac6fcc5a260aa539310552a24ac7886b04e9a2238a716a256608cb12134c98a669b8f60e635c458cb1a62cc8189b0d7294748d7484c389d282574a896324a1ae9589b1665c8ba85ca2a5442a8b52f28e84dd4f266cd899903256475391372c653d0711d4f4454998c293614c458cb17656c689872ee40c9cade1ae4dc4d8e94c456c26d3343c15e9993152c4c421cd34fc5dc439850891964f4d726e17698a2622a5e4609310d335c8990f4042447891518207b1cc898531fc5989b3d429c4ac4383c9ae0e6998fe4fc1ccb5026226388af1161ae818999963bc4d8bb16675aa605ca6e5193d13a474608d7196344b98aa941112344bc8c529a4f48096713a56cac93934c53d5113744c4854b2ba28e8189087aa629f826eb197313a8a93f1ea6cc4d93516a2ec6886b9591822ccd316323a5b4c5078ab24e469a7a29e80851cb79722747492127a1dc6098740d2b0958e64f49f93741d6b)
(br 31
(br 120
(k 7 22 0x4cc5d96b29651c8e887226544cb1fc5984d51d1395944d55510e564528af34c2666b9b2107495490bb26c2ed150539669585d9de26a474cf96f2721511fd2b29641c8793f2a644c2a8bb16626cb90c994641ca39252e61aea9839a7e2724fc909a62ccb7869926242898908a69154fc599354cc8798a09b35c4d47b1263d47591d132364b50c515d26c2e85792a07911c329131fc1e4a98d324aa489996a3bcc1)
(br 92
(k 7 22 0xe604d0f2328eb28ca988a87d2aa3d90727e1de898a50ba07f0d6518a3862284c51150fa15425871454791153acae9070e64fca98454af2ca41c9f98a52c8990f1b460411d5514a44c539160a30a31fc29a2a68828c7310322a4949899321e344a98f24fcd903498a4d82453f2cc43cbb)
(br 169
(k 9 25 0x11312a809131cc6896329657434d392a2364409211d629c204999960731dcbb09b14eb781cc4d8f23a4254a707a2241e4711210a41023c9a22947790f1662ec35cc5139176509264dc898871cc4889509b1c4538470d335c1cc6d0731ec298499b21a45dc699762667588e9130d2628e92d408111c1e8b53147482b85228407334c45a6e3c81cd3721e1dcae94b27e3ac439312266882b9b21a6598fa0f629c748311b22bc688590af4542b8eb0b524c2d44f16632c264c11761b21a48b0cb1a616a4d92b1a22042c8711123bc5d8f208835cb50a611c5447b11613c488b30da29c244a590720644c9c8af116304cb1de16a52c9086ba7e4cc879a623a35c9c92b27e5bcb190f2666286088790e32c5988b1d64ac239760f82b8d314241c8992b21e45434c34c731d641ca59133441ccbb1820aa244c50af3bc23a6983308e14c278eb07321c21d0f07341c5384087314e4996a1d89b92122a58c4d9310d34ac7596f0b529c5d94b03993634c578250ae102758bb4cc53d0f0812cc15c1dcbb1d2594988b52b62a2b394b2de89892185474698cd98535c4d8b326243c7a94b12144c4fca88a726252c8990f1f41fceb0b315c2047a8d713633e758990c14c435cd34cc26d6f0c515e2d4524d32623a4a591321e2cc2bcd124c65)
(k 8 24 0x22a1961ec474c51a435c7911665a66538531160f4818a11de26c388732de5545987d22a4ac62aa2116448bb0b5344748759213641821ac4c4d34fc6b87f0f61c4778998928d3204a89551164aca4a4226644c958af40c3a4cd8699962b88e8d719666d3905aa660774cd9b20644c368572b62cc4e490913256698908e20f69a84b1cc4e48989fa02b58598509a626c3056f0fa22c749311ea8a8c68b514616a9983047b26a908404d74541cc4089616a3e8a48cb0ee15c4493927e1ac598a329e304458da1935ac5f52b0994cc1655124a1ae3d84b116242899222565249093524a4549c88b66c2441b4571a622c3995e0ee1cca531434c4749088b08b44c9298a07a194cb26a066a48731421824e47799926a14a4d5211e41a63c96a23a749261660e64d9b21461ea998d313612a248a52622569f8b313d44c2bcd934537))))
(k 8 25 0x8b4dc3989b20e688d92b213a7584714e244a889b9962668989509d3d46b84dd3130a44c518ef2d42bc565311d644c8e83f9ea09b4dc9509d40c4dcef3041e41cc7f1a628c899351b21a6a98ef1967887791d11326c4a91e0af3447a85d0da3c4b906f0e61ac3486507330420e3996a628628484c519635d130464e42750f2020d75849283f9723ac7311314c3c48a91d34c30e8793914e3653107890134c5c89d14630e5da563464ac808d729e3d4758532e658c478d9a0ea383989f89b13f5acb913a1ac478eb16127e65a0618720e40c7f19656c15d3f12b34ca58d921e29e4fc56d131b25d86b8d3136484a587d11e41c6c82319653aa643893)))))
(br 163
(br 148
(k 8 24 0x13517230443d3108797229c4c8c1292135365150ca26a688f12cc4c48a8a614958ca30f132c1b4c510f24c59cbf9313325acc38ef1826b843ca7a6a838304eb316294788608a635c628b34ac2ccf5054cc524a2945da0e544688b92ee3d44997f16652c98a7e2560a32e4659632a2a78b50f62ec5243dab22a2758659ea1d63d4d10c52563449ab322a23ad4b13f4c44549290f0ea4b43d94b16624a989513053318b0b495530e56d591334c4d714a2b2a88239e23152b08e61cb095514a4c43a8931a24f4459515b4644b496758c3d8788b1ace4f5370ef43c35c870c152c9c89aa5a274d3)
(k 9 28 0x23a14611632c1968393f28c28d374d412d5ccd19634d43c9ae13a4b5030a32d432cbb0ef2064dc6b8b51766c8838d727e3d45a8a60c63448e89a8e2598689031ae4d84e8b913f32c4a8b54cda71b912d22a4747aa6e608a48955441e24b46b8cb0622d499b4e4fc9b8811665442a832982628930328750988475534b4812b64e48714259da70570f659c32ca49e24fc409ae4943c4a513a6986586591d2564b49b865a623a47a820e658f52747f0eb1a23a4a58533325ca6a0d121cef13f1a22a8478a30792e42a8531c421e9a96d2563bcd911d1d62e4b306522a998b51373041126088f166364438d126c2745c8d12ec2e49f88792b21c59881182628475371661329f89b2ba344ac93120611240481063266878b094a4944e9a61a620632c1ecd90d734d3513526c40d3f09d2d43ac5c8f52ec6089a98a1b21ae518d33bc2a240c7b0d626c458aa98a2749f8b517634c7aa563441b2344471de31408c9d1a63048087d1613d47593f12e15cb30cb1a320625c4388f29658c879464f45a8c51823445d8b196626c22a3c4a5a3a69881a7e3ac838f55ac368592e43f85707935c358971354dc538651121c42566b97314e494879de1e26285c96618a5a89b8f5206194529311d6574599961ae4789512b1ea4e83bd033042e4d1058d351664ac544914dc6889d34c631d449b2a0d916326cb6852d2b11658c4c90727e4e4b39254d4b912b2744d5372925bc2746c92d23a6889b96a27277899a1e1612669a99625a818292989364b49594f1ea22c4087513a26e3f91d1d66086b9252c26944396327243c819351352d4608a53142744f4d71025dc928b791d4cc59c40a1e58c23aa8ac221cae93f34c564a783f891296998b31351514aceb133524778ac9a658c928698ef4747a90f3c54d))
(br 148
(k 9 30 0x26eb68d70554b695e4b49ea9e22a5c8b33140ca908b513a4c4ae92544c4844d93324a32c7113734435c8a9de2724855109ba565dc998f51d622c5a94e1de438788aaa42544929331513d5670c512b35ca78eb41c26c604958ef1762cc6889d22a9b8b510e69864496a664dc7493d4fc3ac458d92ba24cb7845a423045d82669aa9e484689363229f9151d229c9593116f0fe2ed551135ec779510929b2073314d73322d44e97b15e24a4988b0b344c44cb697615e658f51153441fc2bccb1a235c7a9014d49886b9de9b8544d72b24ac4ad3316359cb788b12e2bc438ef34c3bc838b3126c3bae08b1ae1ae969633149f8f52623acbd8d904b49b24a4c4d73044fc9309d3444e5670af32c5984b85344ca88959de2ec26c544c115116a6b835cb94d461cd10c11a2594929335ec344f5022c63484cb14f03f89b2c64fc7312124c2bd3335c898b33144d5311de9b84553134d9b0cb1b24cca48af26a3449f82e4c55646996712e21cc396f2563bc75a96172544bd95b1de2d4498bb18a18c698c143cd1345372b22d4478b30c61c47787913a52ca890f0eb32c2ee6c96f2963bc6297259c43c8725658c4cc68875a0e5bc498b51763f8484598ef2b6628629965bc29a2618a3b89f9332562d43f8d14c44fca713734c1369f90718a0b529caa9d6608998f122a2d43c5513d418a998d3126242121314204555b4479314dcc4860a0e0ea4ac7b1370da4c42aa6a36414c15899292574b79072e44d4eb057a6e658b39393bc3acb1a266b8661632a29b95d1ea32c9a87712e25a18a9089b95e6b89d13730441c41c9b3ac4dcef1a6266988b1ade1335650f0791e2274689210ee15c5d8e92ee3acad96f44c6f)
(k 9 26 0x33e6089684b8e64f45a98a5ec9893f1a2364658244c503698a43c9588911e3048b14e11d3144d4d926c26e4d8532266b82647f0ae2cc299a21374c49a90712e3153318a4ccc10ae4d44b8b511e3645c8eb0aa27426cd10d71fc9288b18c2622bd372664949085310244c3650732c43c35cc55bc4ac4d5132ec49b4e2261ae9e91d54412d3141951d13115c7888716a2b21a2244730754cc5088b07326ca584b9e221da72e64c92109b8d74fc4494b1362ec4992b2bc16a4c93a43c4fd6f102294b39a6069b4e95857a6e26e819130a629e5984cab629c5d8932967781fc4b9512e64c89b91359c9297724207f4ad070539323bcae9512423ac838ae1a61ea53a7e2263bd6f0a798a34d0f10f2ec4987793756c2964b8a720e998544969324cc9f92121e4945c8531261545d9b21821aea889b8d734c34d0f20e122658d11810959828e96d11d25a898910608e69e8a4a4227a529750972bcc508093634c34cb51314d44b48793f2666289c869484688ca21e2d45d9de18a748599722665b49b85d8e612e3b87d0eb544d90f51252424f4879a656c6592d1014d46c89b96d22647483aa22b6204ef0872ec5c8f21734d45c84ccc525c898629661ae4d899aba3bc878544f518a6083d96a1de4d4d90b52ec5b4d33c43f0a79312269a8898af0b94b4c507b25625cd70c50aa3989a9312667581fccb2cc122629362425a89989b8fe4c44d97614f2e46294b27a4945a90323a8786291329e3acc10b3a9e44ccc8af30e5bca593f26e6884dd1d34c1e29e8c11b24c4959de3a84fcd725a274459371314044f4970c518b4dc7f1215b45d8759b226e44c9091d5440666b8a79723d48e96d26e4c462a6623a4ccd311d1a62ec6c9033bc4dd2b11d43c5dc6bb0e2961ae9f92b1035b4878c52422428e98b1de5384cca713a52c498bb21e36452d372622789590f21c65ca596f13744d670c51ae14e5c85ca663450718d4d))))
(br 163
(br 67
(k 9 34 0x5d8239293064b4248f52e62e42e4a31d632c6c91624cb180fa8aa564f419a69a5a2a6989291d636447861c96a561d63f94623ab18a792622a8f9a217228c758931961074d469a525446289b14e35c98a7205f0591fca313559cbd9530d61a64d8f5059334478911b225c6295112629d0f0474958a54d454ceb16335c218d921e25c951a67882725192b29e52c318959e24fcb912b1e25945a8812721eca798a14e4588ea3e256298458762746c88f0a523a1c44488f1b268834cb927e22c318950ca23c4e94f1ae256689361a24984e9d67784ac298d91531264b4329964a93f12e4045c8cd1a68d832d1b11b2363f8959462645088b2d255c87a2a23aa988d94a4fca685ca6a26c790aa2544086111b2449e89ca020b935c3c86112a5a44091d20e28c9ea5a1ae59c4d88114625cb511b25a4789310117223c9681369ab0a4b50709699640896a7e1722d4488692da172a785909b22c28c472d29599a25a32c9d0a312d32ceb11b21e41cac9b212206ba6a5eca98499a6d399a4e413a6996a16a6c8479965344aa620b90ea8e93f1d64c49e84b25a2021d49b12623ca98cb34503)
(k 9 26 0x11b13515b40d3727e1bc788a72de3bc87881a0e26e1662b9a2669032928ea364c4cb8bb066a06b084d9a654440c8daf6236ae898a6a3d446ceb03c91a3649689b1a66884cd1b4fc2ec5987f1034dc8f1351ea7881a28e8ae3ac9f90323e778205030bb3bcd70d120683a9a54c0ae758ef24a41c9d16d2be564a89612362c246ca88952be1acb3a6628c5dcd317726e5444793d2be26c75a0626e8389689ca6a6b88d94f2beae83ad1b4fc13635d03146254c58bd9674ccd195d14d4fcb99255bc2cc47ceb3c429c698d73bca985d87f24a2f646ccb13747c8787594629c3044b15315343c9b8890d65bc8d88b25c6989b14f2ce8389b9ae14e778688a88a34cc9684da364dd031511164b49991b20e47c9284b16678b06318b681a29a8ef4e42cd0116a28c5d8a13ac608d313629c6289c9ae272838a88d13d52903d0951a2184329d6274518d916a40c6086899a0be488609ae3bc3bc538d734c344f50a726c99))
(br 148
(k 7 21 0x2ee2cc5a8d14c5213646b8cb2262d4698c11132cd3732e1152ec3bb0e2ee44c998b51422bd1b18a25cb38a720e18a0b24843153553caf93f16a4cc4d8eb20e29c608d31ae9c89f9552b249426cbb13a4b48a8d10d14c45a8eb1ea22c5990216a4d475a0214f4850f)
(br 166
(k 9 27 0x9b8d91de0ca4b9665743048106c9669a8609362d41dcbb1393345784e51d34c23e1e8990b22ecab83ca0268807e598ef1d623c4daaa2bc1b08d0b31dc3f91f1122bc2a8d322c2ec65896aae204458915bc3bc4689b2de34ca70b50d92ec6089d25444c9f92d266304d70b693134c6894f1d644c57a062a21823648d12d1a29a9030731b23a49b1031543d4f10d15bc344d30dc53c9985d9b223687835d335a4ab88d9e252c2448799a2369f91f09ea7289a4227e4cc7a88f26e47c9289d41c32c1542fa6e03a6c90f09508a6089ab0e1a21a259ace22cb788f9334843d4a70bb3bc2cc3493f26a3bc378b50e62947898a23a3bc399a616629cb78d31023641e899116668eb14f02e3ae9b9131226b829cc19ae34cb68ef2364c44e8b51833447591340c44c334194790d2598a52622628186f1de20612240cc535c688669d64b88e8c51ae838c609698ad38488b3262a78eb0ef1668e88e8ef65c7a855469cc50fc809311deb689b89f9ae5d84857b3340fcd116d08e9a234e9887e4fcd30bb1a62cc908f55442424a88f8d726246cef30e26e8187792e32c4c475cd329c7a8538b2aae61c988f529e5982d44890f314538eb1215b4988d31ead388f8eb1a2838ae1695049b8929492422547a97f4cc25d3d27e4c4206a893223a68862a022422a8ae8c55e45449091a1312ec6b8cb364314e915521e474759debb847498a6644c459671d6314578d31ae23a818ef29223a9c89ca1e55435caa94b23a524759251034e489a422424dc485332969f87794e1a2554909031de524879392ce8d887a0eaf85a0cb484255132063d44d8d70a7a366688987f3444fd071211a22ed1f15112a628474b53bc87)
(br 175
(k 9 30 0x315574d48727a2ecc394b11d43cae90703f35c4853719a62c35c6911b4fc98a7218a1486b8bb10e194478770e24481762d43f2249f891202334599021026984e4304bb1a62bc6b88916a2cd211e435c1fca888987e22c538af136235210bb2d42ed3118221e5984fd2111646ccd1226c8244475392662eccb1365a4878c10cd0fe12a5d97518a304d711e11a5781f9a62cc9885a12a56c4393705a274838d321e7484e49e8a8a6e9095511e4949889894f20e4dc8aa6aa48182cb8af14a314d72de41c6994b08746c4e88f27e19a7586ba2681826cab8af11d3c4b397b44c4c4d327223a53862a0629e9b8eb08743c5988f13a7784043f2425249c8d303f4c4aa898a6e41c5249c9031394cca591b11e41d1d3443144746695703a3c4a88c11163145a869a6a0ca488d91dc4750f0259a67789b9872bc32d6f10f21c538688c118a4a88e8d340c3bc819ae41c9907aaa20eb32c8d92a45432d2520211b296658eb2cc4d8475250aa25415cf52623ac254d73041226596a1ae11b32c47a424382ccc143c2249a8b331421c8b13518a2cca713710e778998651773bc449252626982049c84f11e5984e8ca1fc2b87316a1bc1e86d11635c4c8d310e668075370cb59c598bb10e68887823d2114a1e423d0f0ae21c9f87f35c89a061ea52c52d0f41c63)
(k 9 29 0xaf1ae3344748f8bb13353c878a51ea3ac16635c43913314478b51372a22348393323e658af13933426e318f12ed2113714e41c5a8c52722bc3786519a1b25991b26c22a4cc758cd30e22ca58af2b6544b7899a0e9089d2ae4942cd1f236a4b060879762d49519a0d91aea786b8d94dc4d8a712e2cc5783191333432d670d94cc8d843a3e19aab843a0ec18a791d2923a4668b331498a6a0bea6e0c63b89713a41cab91f60c9f8af236688ac9390c14746b91f10e318a51b22748d8eb1ea1c44844391b32c578b519a26e5d83c46322c4dc8991b10e4db0634444c6893720e55c6b9515b49893f6e406089760c334c518c899310e64b4d713a46c5793f40c4dc8e9132ae47c53d1b27e4c49c9de035d3315140c5650f4845295723e10e688cd2361514748f9de2744db064fc4fd3115e69826e26ec18872266891b47432c59136544538759663c46c89113911d34c539132a2364489de43c1fcc10af1de25c838d92a2554878cd3065a89a9ea23612e5992d0e633434d03314069a5a5bc47b4e4746c8ef40c988bab723d4d70cb1b20fe608d125499))))))))))))
(br 91
(br 132
(br 123
(k 9 25 0x4486d12731e55c4ad1f292674b92b23a44985507784a47d54c528a895654ca4a8a3189922415c6d08d3a42d8d316628c25c1d44394654c5386992314645828d2910422c519321162acad06b12322c2986d2242ac9781792e19c1e81d0a65997224618c4a87d2ce25ca486d0f655c2d8d316628a748d20544a34a4b92922244c8f215634c598932465442bd571461e58118423e544544bd8b90d316c33a5659c2ecef0b952412618c5285718a25c892921d8528a71661ec3c8d30ae1b83c946254611d2155711570d22b49e8a50aa504a914f4344bcd09492462ea504a4a562b4b89610a98934bc51431a564f42ad3b2242142e4751b42a84283925e4a84b9231a4276baa4e0630d22b485246548968f20ea2ec9783d24e65424855146294548793a41844b5454a411628cb92464b49d9412b24f4c498a908234a984a4929472763e92655849a1a21a4f8d30559265989903ea8a4b8948b316c0f65594e07d4a4b38bb0c627c868a71244a9820492545448516628c5847d1512e42cc3e89514eb285682b92a1f52108b12e2544383f30229ca58892948a8a28ef23eb38428bd94a514909154a42e49d8a716623e9489d9d2674909632c2a08a793b22aa382e5610d21f44ec8b0854845299725a9182d8a30da9288a8850b247c5254f0ea294948ad12a9384b87b0ea22c4394b12625429e978821acb39250b3584538892828689d84716649c3483d12a19c16c5f14e166458518d611a5448a9290da29c164852ac3d8459121125d89195a15625c1b82c94617c5d9250aa298208518a62642e4ad34c2b4529212a414c4a85d91a224c14ac8113b0a0829a3e4a8a2a7a55c499471575b5530da25e53829ac21165c849ace1ac53c9689f2824a4b194605e86851a4e29e4f4779472c224cb308748cf1)
(br 93
(br 104
(k 7 24 0x5684592a2b49093725a59ca59492ea58461182225450f216c13d1841a8a78d23049692a12a8f90d075224af0254ab29659cbaa8a4349388106ab2856887069115471470c12549f25215a16c0d25592a2042f87915427aa2a2a0692b4409712924a4a8989175234259651121f460a1e15153c2485313e24cbb8630ae1acb19750be5341249522a0c4a3)
(k 9 37 0x4698e4a456828c612ac45ac224c4281a5413a44f842812f115612d228ea9979292a292914a18e25e55a4a5c46121e4481d2449561684282248da8a4f4428d314a39451a82248570a79523c84aa1a16121c3a89509514a6ccb09812e22244944a8ea748b0a1a21424ab89615941cab085510a50ca792d52c514919690375c44a8751121247594324e43d2f03e88553c928ad1125a52909546c810870ab1411611564954514a6948904b3ac5151f2e2308570b643c5190d6442942c2419022b44f88512a644a08548309d643c3c91218851c490438791028f89f0d6748a914e4f4a6852ac22464f4e50794a45141e44394a25431c611d64f4ad053434f108d8c20c27498a1373ac6387d292214578ab1464ac624814542521a550d754f4b9853184498871d22b40083924e4346388d05a1f41e87508a1e4891a5294ca8e518a0949124acb98a1a4e2349b8934f4224c51ca1086286228c5d44f5451d25ec4f90d2a4584811a648d210e90e924c4088b11a2142ac6b1531024a89287512a2149486b47c594514e95c42d648d4525e16c468eb0ea29c4f8954ac5145153d45451c48ca28d63ad0d04aae62043ea426087294b32a1141046b90a31c448f10872b4394449615d41a8a28921d41d47913d45462810a54c868ab23648c9397518eb0949112114a95945146743c9752241c89f146524c485510a1f4950409123c41084b3ac15a1095e112134a084915235c428c522a394518551022423e8620e52a5250ad04f5456844a941171494ba8c5224048728ad62431c390c7124539290ae1ca408790793c41f4a318551))
(br 98
(k 8 25 0x1451452e4b696133a48cac8e509a0b690a5152927a27c1724f453a52504b894506a5442105a31c22858529394748b089b9d248cac8926252109910a3485524a12e224514b1953112638af10a22a17228a74a862bcb98b324e28c51d2f2a665c53ac22ca505810a712e0b65c90f15e31c51844a869b8b385c94b25e5ad615c410e2249e877264538955441724b8458d64bc3e96f0993ac3d8b315e2944a85853d28aa084c94e8d8a2844aa229c518e949422c5848518e46d230b90d648c298e912a0dc0848914a248d0971312908c228ab292504a53c1984f0ae1d42a849096885184790613a42651b5845944105193265c5789f0b21241b84d11a1e48d9a124a0c263aa24dc8a91f12608228a448934a4348908e90991848f89515e2945185522aa086228224233a5ca5229ca39252ca1550d)
(br 144
(k 5 13 0xeb65d2f29e1125296d25658428a9b9290e929463a7a156ca8214109450c246c5987d4a4e51a20724a923)
(br 83
(k 8 24 0x1d22a40ea3190d2562a440899304a09711e2322434d68f114521a318aa182c0822c813941024389e9e2428878691d221c4087d2543044984a9121567488706119d204a90e50ea254429e21d25986e0c08e510486a8e10a3089e9e22642cc418632e4214955442ca4ac568950ea3948127a27c2f8eb0da124318754f4438e524649c968b915a788438ee092868892e23c843d3d25a49ca092326e514b889521a1dc544a2a56518458811433c4a50751560c64a8979ca24a1b81b90a15aa283b9461022247d0a091643ca51828f83188310224c598514810926442789f0d24f43b916165204a31121462e41e2a989e96618c958429464944716306c092b08ac8a928c9e8ab1e21dc5987d3945049f11220854cb91564f44184c96610a448f10b92a46109e8d62ccc14a430421d3d0f2182458b289f23e49cf104c8f2418558a187d22c60ac60851e4b30991ca5185989918246d230a32e515)
(k 9 29 0x4490a2ca3a8112978c71721d4611a692821c855049e8409ca15a788b314524a2cc4bc4993b28e1dc698c72c63581504f0d454c55304528598991723c8a30428ab27a5d463845544748691520ae09a06e4a88525244a8210e2a89e8c71d2928a994512531c4292b12a608a99e21e21f4e508910e12e504e90ee102569510c21e44a8af1e23a8569a62cc2965144590f544ba9910ea10ea0972246204a51468f81ad2f0f221cb185984293d26e605531821123a90d24c1d6305854b4c68c714a29aa38608aa0d6a084c9ca28d610ad25216c8784a4891060cc2088111a1f4c113e13c3c8a314a154d118e1249391f0f62ac3b8d3116438af0612149183113e15cac8f108520418e4393235c31cc10fa2cc28a448eb0fa0924c9670aa3c45143e98256424c810c131c950eb2c2112308d10da124568f21262829e89515e0823484f0c118c4f5ad0873c4304349a20954f4608b310a2346109328e948ab8ab95a4a41aceb1025a4598f23a84b9720f23449588328d15))))))
(br 135
(br 120
(k 8 25 0x3c82a42b41b21c458c110a28c5980aa949667584392a1325a83121a498948ae182348d114a28e1467a8ad2a6296948a39d2286908748960a288e1063489521c2a89f06e49c0d8b51829e8529472be5ac939450f64c454c9f15311c9a8499de0b25185196a15aa19d611b21c24d532425ec7a93713e9790d29c18c56852aa615ab59b34f4979572d24c49b91b1dec58438ad5dc24220ca194aa785391311a1184694615a4349313e29e21c9504990e1b84a88d9527a82eaa990e28c4f8955441463c8538ad15452969252758519a214e608528965d88691f1592965347497125e294750a728c598972e425458ca72764f48f8931d245533)
(br 116
(k 7 20 0x1ca28618a20c8f87728629ce51692a48104494325e51c9992e608304538fa4dc6286527a102c0a92182394690a91764f47298e129176a79631665cc569134c4204a51ca3e8831665b4224c514a4f424d7912a2a41525d98e4c4254ad0c9a52cb85194e0fa9b9734844dc1e4b899730a949632ea5a4b29471532422b47797120414e949822a4eb0b89331066286115a4c4b9)
(k 9 32 0xcb916539891ea5643e95112e2242148128e21ca4a2a5349294b25e604b89132665944c45454f0a7aa6568a31260a72a49794510e54c72875146525250ad0d448453892292554928e5262a6854ae20ad29e14d5324a34c598a32e265da90e52924b4ac8852aa53cc494d0ea6448a92f615291292d2294b29591de3949a97129257c9d94726e31cab92f24a9e89d931024c928ca6b87b13e13c9e9470d21f46ac871722940ca594529523089096a10c7291516628c3aa52075454571c44a81d5150408fa5385500f2598894a4298fa2d44b8390b20f2549260a62cd472e623650d3d08da7a4a829686a6229c2498511a4bc9e8a911299829e59a5212654a2614e09e448d227c51c0ea4f84494e2cd293ac4544f5592a252c598592ca51c9796915246cf53040da898214329523ac2b46913d3d4ba9350ea10653a420893049f2ca51c2a4790a90c428a9089095a154b8844982214611512d41214f4a188d8a7a5255d4524a082b292f2a42a4792f61529b8b89de4d4ac857143434a388d1c4124a194a2e2518328c48c124a4bca69a910a9489295a29ea39022542422149295244c639351de152484ba89514e86a620c126254456a521823ea661ea8a9760891de51c9d94b262948a99ca4d425a53ca6a522e54906610ec885caea28c9e89547c4a42523e95325a1b43a9590d220c21c712ec4689509f2241f4c11662b45c8a534409753cb987109765c5289f484535890a352427d7124a6288685c54f1314f52923e1268a9731163ac568279123d452859972344698a314f31499)))
(br 134
(k 9 36 0x1820853052f2a234caf92b14ac798105507d1ae1ae2ac2a98210290a52182a093512125452a661822485498e52451815660a522424087133a5ccac9352925a854aae2664949a96510e988a082247d4a452a8e2261269493215f28e3da8e4dc930a94ac3b94352c4b8a515622c598873225644ca522545184cc93484a484a9654c459d572467586086514a22c4ca4e04d2e2594dc982ba82252146c2a545042b327883ac2145a8554a4c12423c4a49790999e232894860a666b890821529304a2894a8e4489483ba4e256484194a9121106449794cc78878946a88908eb2ae5149394323648c32828cf12648714a5385e4ac9651e24d4439266882a246cb48e251cb29250520b4789520e4a4830e948b2aa2494168f12a44111a10a408948f21342281c48911a22c6395714649c8d88714a5249087d1949a8950411e212890a621675449a8aa0412149987126e0d4a694b0aa4bc9a96528e254b8aea0c4a565247591b22659c7792708a4d492842a82204a3aa24bca596504a4cc4aa8a11610a5784287d28210aa7925544156359121132429484a13e225470759312156509f0d414322489965624450b493e624539650821547892a60825654c9a93124644c6b894a66a88a50923aca291b2922a2a38f124a548952d42d4609470554a4d12ec07d344930329e2124791d41d41129095124a4c4b28752149a9852e6124689451e25c85247d14a594598594850bb16649c458a353cc29250bb4ac2cd1310e2943294114e9487508515712e13c9086709260975102252328750999825a854d21226a283d94a1a42d49090e22c8905d95e44c9501e9290ea1ac338a914e4cc598d3214b89250a65c85c93201d4b91044587b0ca5054f1761ac498af0b914c9a8529662b28996111b29cf13dc12e2b29595128a594c288924a504c8899214c5)
(br 141
(br 120
(k 8 28 0x9e9322d410e9e87b2622d29789389e90e5a4989d60da194b89312a2204b52a4568a721cb79b33461a4a384997754c6989eac62cc938539d6345290a385aa7a53a9653c2ca0e25a86921c4598d29e2343c9760872649894f2528a8758388a72649501b9061d6568b312f3d49b8d10d2898498b511a1dc348791d65783bd2910644c9a8d105b2bc1c4b51293ac4a8ea10e3d44bca712e24c75a421694a41c5212263ac688a929429c52834a5253d33050d150874bca72425c8a9859a424b4559630b31b44b46314e49c2a53525e1521ea34a7a2262a64f4c987122651ca590e4985399948c53c52a66182214b51132465784f44c8ad2a225c608af2aa24d6925a44cc4921254f7)
(br 104
(k 6 19 0x2ac948970f51d47d02ac7d1ac4a912126598a48f22b40fa608792641267a9151ac13d132245a8770b2124348498660d3126c492a12f1ac971331e424cad01d926194992bc0fa5d8aa22a5c8a5)
(br 138
(k 6 26 0x823a9661b4568af16a7b89335a166c885390634c31d431431ee24c6b0579ee3c8a2b020ae1ac5d8ef44cb88584539ee1acc88ef0ee524498ad505291294cc9a93726248c9e975)
(br 96
(k 8 25 0x8b0b3106a787514e2d5292460e42c8a928214e7593724c2bc1d44c8ab1d61ac1e88324e94897a5629c4a9120a8a9e2ac579812c650c9992b4a424d4b2429880f2a791324e948af1521d4b992b12a2a84981d9063953d0a9a5234c899370a74ccd70948fa112909130a73ac4b8af1a426e2423e9520924489092a11aa084195e15e8985792612b0e510449a425597614e2ac4594b1660f24c89714b1ca4989551c1261d82f1564cc918470358470b61bc198634a4918811324947285905e3e8538d211224cbb0af2544a4b308908ea084a4634acf70f71211692ed3d10216434981132594a38e53d444cc7)
(k 9 37 0x9794f2921262a2a98d32262a6112555332824d463d3d5a44f44715148c5cd493025d85d86ba4644ca192f29257d3701f48918c5786b06b4cc2bd2314144c215493dc27a4bc539ee29e504c099d25a4d4a292f2c25bcb492b336524af96b26e0ee4997626e69b12083104494408da2d4a08770af1547286724c558eb1161ec121204931841dcef0711ea204ad34611c4290e0651024986313c51c7585e10e6b824c650ee3c8568993021941296925a594428e524a2d410ca52821a457ade05e3e85594558c544584ef1024f4978851322b43bd410e225e728aaa424ac938d61492bc439a607b224224830d6494728a29251ca5a4a9955282779474cc11c448b52f650c21d210893ac35c30a7a2ce778a2a4e1269793329c09453ca88a594950441092ad2b08b09ca4b41b5ad1ad2d4226a2844ad23884287115131c7907129216ab0a7a126998a595527a5249994119354caf94514f5bc5b58148448431890856b0aa986b0d734c938a9a2697976044d531ec999120bc5788d12e2641f48b15a2ec2b452c9795e498a984990e5382a6b488512e31ac62822d4e53dd2918d08b504558a70a74ccb587b92d30e5ad550d6266918a99335bc315491ea1669594b2864d41d462862912979370538449251ee2644587510a1ee728dab49a529250c39452ca48539ca36b1a1253dc95a662d2638a0949125286594a494b185451a625a6343c8c72668987292f18e62823822d532ee5c433a9e10cd19933564aca596b16750c4186b8435bc9787b1a62cc2253309731450c7b94e90a520872242a425cb33dc3a82d98a1ee3c877a263d4a58a4842aaa5d495842a6663ca1844ade1ee4cd4f06b971292aa8f21ee7a93519d03d3dc9798a908a094b2426387b8a290e24aa25c84f4bb14e44caf84d31a5941ca3ac959492a4a88a718e4ccc09134a44f47285b18e1b4969162264f4ef12e1264c9370ea98895)))))
(br 138
(br 120
(k 8 28 0x3c8698c22ec1d88728a1761e44926614722ceb18e3bcad14f1a411a569ea09a17c358f520434cba8b50f64f43588508513e17c3088b18c998392c225c51ad21a6578f510e5049888b0da27cad1752c23893b0f6514429690d22d4308a31dc10e568812ae6143b97510a4f49a85f072584930770ef2b49905313217c2083cae2504c48392d21c47a849a521324092707a8ea3493320c2647a8850d210a4096611621c394a31612ec20969069204948b50813d450c8f927266184ad29c1d44a4af3044844a4810932b4b08a327a5d4204908f20aa4a83a8d268858c9f09095922ca704590e558a79ee15a8984596615a5781343191616cab8610d27a8d309f31c4b49707290a07aa793112e4b4ac9351565183584388d0a31e47518e3bc9a88992e184530b31a628c1e9350d64c8458ab344b9)
(br 99
(k 6 28 0x2e483116948a991316f2149d9726249a84b0aa1dc8b2462d422cad37e6acaf84b8b515a999274847584b90e2ac3148d0609124f8184b92648f889a622549e8bb)
(br 104
(k 7 24 0x93224870f61f4998831291ac19956156568390d22045984118914f484b093725c2d44493e04921c7a8d31162bca302ad49624951672f23c84a9320ae0ae24c21c8115a0aa4f849946948448af2642247944c2645596525a4d4265611464c4254795d425c1ad2113e5c8c496102e304519351662b40f29084ca922cd372264c53d)
(k 9 29 0x6245985384ccbd9532a226693ac265c5981e5b553c95a4294890b3e3dcc884983e897484418a71660cc2788b2ac04f1ee558634844f8b30661043b8791aeb386b87b95625c3c9021332a63dcaf092614b08810bb29c59a82292149484810622cc7b92a0d212a448a4a6e0e4f51290794853114f09991255a7a2b213b4844084849992e59caf8711662ec988771f52927a3d513051497214939372864cc3c8710999ca6149d9490c22769594528c584f50ab2b41e48d07927c0da309122c2564c513713739454d13292235410a30a793b2564dc3e946408871126d4cb8558cbac24cc9d88725c224ce84ba9e48c4388d1ae14c40851ac26ac9998a0ce8d6388c527c5a422d613d425cac88735649c419132662bc9193508b0f24f8d30458f24695a0359464288995a15a4f85992e32a33aa2ac27ba4214624255a620f71464dc9d94124e4c5292261ee448f512b2b49a8492ae565890e2ace4c45a4469511493dc9a95728a4dc91ac212454c15150d9d0fa459592d24d448d970411ec9589d9664cc2cc2059d28d210a315a27c10849112c48518ad3d4a72e4055a42aa96126a35c14e458871462354116f5442683107227c4b9131ee2821e80f44689095628d413926a414db9256584188d730e368b08f25c88d15659c4f8f523e63c29d532d64ec48446a82394b284b8214d4214310ab1c47b92d28e5c93d1a4c48bb1265c44c42464ccbf935664959532de246ab8f713549cc0a4262d5912aba834c4acb33dc53931129564ab93314528c6287b9822d43dc7912a0673dc728871a628c3c8931122d44a87715a3d4810c15d49e8a08923ac99))))
(br 98
(k 6 19 0x25a50451844a665c8bb0f72944089513e24c5553701e54f10abb98e29a29e749672be2ec2a84092627d29129625210711024a4a688d15e4949a95316627c44aa26144c93d)
(br 123
(k 8 22 0x4a5611512be63cb58a7a5a166bb9725645d49493b4cc2be2a4ac972a08675750d5a9eaa8f528acc8a7a7a2c24ed2312a1411949493b0ad1543c85caaa4cc4a8a515274857896972234498f52b26d4408790d22b40d65cb2e14553d2927a29e54852a66788555291ea608498a925a5444285484b9e2578a914c14c811ea1a4ad08111c1a4630811d22f8b50548a65d44289f2465147d0811e25147b13214513e9498228a1264b5211821f4428b527a5444c92a0e23047496629e0329169092d14b25d412c661c12c4849698525cb98ad0a62bc4fa8a1021d45690e30a9d972a984c8e910e1b4428a90a8a52448b30fa1515049693315a2249d9722d4ef03c8a92049e8b316a26535)
(k 9 29 0x2a48f8c14a4484484b924a48cab92f25a2548313214a544a29de06120c27879344514242a98994a49195f276458458c124a5944b51f3a42a43d5213ac4a45a97524a2a4609371294bc9d99b041a52b59236ac1ac77a7a1230271065788b14615e779e24cc28c99a6e2ae408688fa13128a59c4c88b3c49d94f11252c4b4a3266585510993d46b85a8a91d27583447d15e35c7898f484514ac94b1662644b84316a36e5193311618275a7a0813d49e9410f227d211ae5146088524a4dc579523024b49d9372ca6ac609d212d4dceb0813a6978a326615115ea29551461e4ef15347c2ca3695129a09621cb511a2646085a8ea3d4d10a78aa2bc4c8891d2106428ad15f194688a31ea2b82bc458790e20c5650873449089f1213d4344b508728c758b326678a524983d54f2a63bc3a51f1d66381b5451523453504cca515e252548f52e655d211de2c2978978c74d42667492d514485310a2abe6884852d1a25d46392f2623bcb50949a226a2d4a95941529489f12a2143c8891de2d4988c715f63c979594f4204485293045ec25a14a74a5290959022d2d2a46099726a57cb997b61c4b5630a955c252909252b24b54b13516a688952ea242bc8968d116a55cbaaca4c5531452829182a44d4d14b49792315331c428c10928f82a6409892be31ccc9591ea908a98a7a4228c584eb18e948570af305510608075290ee5645ab7a252aa9a32f228a9eaa61532eea79612e659c5a95f2ae908469de1292b4d10832525189f0779d2124a292a14a10656a6605486ea98499de082b8856a463d42bc5a8f5345513c4bb))))))))
(br 145
(br 132
(br 98
(k 9 27 0x1f84cab23a43946b19151c1959d147584172a28892e255c399ee25428a328a98e61d27293b1720e6358428730bb28c63aa2254510c72c21ac428b91e433a7b8a30990a72e42e4a30f740c8a84c98e2f6a9ac22542652f2f235a92854851932a88318a312433ea8840d615142e5411ca1ac92b2233a1942a45193231c148955c40fc1acbb16629c176b98b90fa20c6b88904c9b8c71cc611b11465c451c5c9d21463a41ee538b306128cb93220f29b829c6118c1843b06131c4dc96aa640d61031a822883d8754bc2e5250a30c62484c8c7544144930840c2c18932f21a4b793724a4bc545410990790c2224349272deb092f2a44bcacae225e5ca1a2a22a22a25846f11225449830916a38a89ae172b887315e12c22c49cb09461165d83796635c418730978c25787e10a3a40f52f27c194a28309727b83a56d0a42ec518cb16649c49d0d5cc3108b14325653c1f87723e41cb98299ee1ee819271265183dca394650c1d8890521ac499530d24385194526e394a99430d264486a4a1912f286a8aa2b3a58ca49411454acb692729e694728852062cd4726e14a8f8a3ade1328a8f756424aa38af17154449cf71261dd2f09f25414618c4585312a5bc598790d655d7308e1ec3dc9f10e4dc638e648831ce915928a3a49dac22b2a88aca5e4547b873154594748a48af544b193722a5bc9294146c1724285c9511ac55d7129e6d4125612b21263989baa62a222c528910f65c49399d2da564a096f0f70e95249d95f4ac4994329eb98548e90a40f2748aa2c2868c716146d21)
(br 70
(k 9 22 0xf249425451a8a22cac90d1a2244a092708f0978ca5d9250a721aac8ac8f229a2044c8c11264a8a89a224aa48638a315281a8e24a368b0848aea2b4a086536a694ca9270f2344bb544608aa0c2122095510f128c2e4788c159428c932141273c4a0aea594928599223046893727640c5c8ea31e08c489c31165045044d0ea304c885c95328a40d7515922410a978a9a4a2649b93b2925046095212b292a89450a3264688c12544dca48c11a2534c793b58c38653b068f82ec8929a1e44889939451c2052b147254514a31433948f93b26e504c7971352143565491492c2938a88b940d150bba5e2eaa78c71ca49d210a091f0ee28c448a92e24bca72ca6947294f27657c9392b292494e91532daab94516f5ac978b5b16304b1851a763a52b16d5345b4c592f48451d7f12141cbc83a94d4dc1444094111224549090a6eaf8c797526e50515040d732c65e54528e524e187911e6046086d2764dd250b911e3c49b9532924842a9411125488a96549cf7)
(k 9 29 0xba8519464a956524b887325e394a28f10872b451ca72365d85192610e908b90a715a638a391b29e27c499ae12f29d6f065265511494b4839370a2a56524b28928b08f2ac91b103194608e912528a5c47894926e5acb081f45388f51c5697126e524a320e5bc6092d1253a48d97613212b615411822b42eca99166ccd29970f2292a394f1754dcbc816369571362614b2af69292d2768f80995945951f544728a52041268f8a719729e50d71196288b8829c65544748c24dc51cb921a15917c585513c447c29c55aea2ea5d88131e2948691224a6091b25a978a2a42548198204852421155126e5044dce500e449aa2428aa12a2a22a24a84aaea31c204e51825d8488ea2ca2151f20e46c50ce926e122b1897a42319850850872548f9372c655cc28e511b3a4908c2b681aea396b3166344caa2304a986d0855b47888f2822a2595631511542259714a484294a495924a9b842a764b4f707b89592f286305252ca1e25bca99766345291b0ba9ee90825ea4976a28749ca1d6659522543aabe292544c184892f5d4638244609764a92d2765047482250d484524a0af64dcc2857d65156654a88892da67c62d470aa5accb8b0ae62ca5c9b5085694568694b2a92838f10ea5d4f714734a528a89ca2f668a4e33e1660ab22cb293b3267b8af1e2304638952a228c688ad49c8d85655330a504bd96f2ae47c9b8a1abe5c4818f75d515)))
(br 116
(k 9 29 0x2ecf754c548a3177584aa95916f514c3890abe50c9794f08d2a6534a18c529e56537090a8a2a6969851322a4a194f3027293112d58c54cb11592c2b28af89f28a2ecb294f2867889b92d0de4949d92f16253c3b96623e6584493d0c79732be4dcf725e53d2117b68429c5298a04a9769084a28a314b30871565c854ca728614e528b614a658b114551c4bcaf93724e50c9294728a53c484bb31a0ea448991622cc6d0f714ab789392f26e50ca78752de2c2909312e23e82f67b82d98a5bc588790ea54ca3ac24c41b8e524a4b56546c22cc524a604a493d0e224c3a9712622c51b2ea5e43c96f0938ef25e264af93146c4a8a525a514f12562da9089f1462ec8f9d618a23e969471ca484b789f1e26382a57126258463843a42234a1aae27a3dc50d1324e27cc111b0d21c4728558b094f46cb18c3a4e236388908be254ab89e91e4dcbb1453142ac8fade2045156516223e9685852d2e43147d05188731455d3511a49cb1821c348b9484b2a8a15f2aebcb4a0934843e92d6642f29a8a911a4f45c8da29a18aa2b1a24257c9ab2228ab88a496228a15290b0224e24e9a8b12822425c9632b24ec4d52d256ba89e93724e27a9a89a8ea58c4852b276564a50ab17227c3489394a102628bb0a92249d85c8be2425247d394f71273044ec4acf70ea46c54da951c0fa394c531d07058b264d424ceb1ee494628ef07d31c5c83a9660851d4468f12be514608a929d33)
(br 120
(k 9 27 0x87151049aae1022b4872a4bb1321d4778a88a98ef21cb194129a588b9057d451ca5d53d0f24b43bd3b13d2a42e45195f29a4ecb0aae7b8af8b69529b8234b112a1d4778598ad15658c9b95f3dc98a361522e53301253d1162944aaa658c9985ab321d44695f26e538778a726e0a954d4750c32c56455cac93128a54a26534cc83a9724cc5394348450c5392f2be51c9b94f49c1e4544a931c47c564bb34454c2a24bcb993724e4853d176cc9652661d4af8b926250d352561161591592c2549763055112b264308752361644bd330ba88b194978952b2938548d24845ca1a17927a2d55328e151093265791464cc2b56314e1d4a394f156514ef15309929d4312d157264490b0aa65d5511d63d53d32653c4095728e4dc9993b2ca5155f0751473dd2718e07912a3ba6a1321323b87d1221047a9430ea14ca78ab1767292b0c388150c9993b2ae2344a9a12e2908609130f21f4758951ea5885a9331a231cc98a71a45ac9a8d4a7a51c428c10ef5d45bca394f242b093316155c322a3a8627aaf85853d0fa21c35821a9e93857c5d4aba9e9a833a860d69389e9de29e9983bade077ac24f44a8d230456879256588958519de4c8ab926176638a99413dd9313d14f4d429ca38930e23942492108714e3c97b50c4ad6f15f3dc8f850d212c6938ba9476a4484a094f28a54d7922c2f22a6a0999071644ab94f5ac5bd752861f49694724e4d4b2aa2ac8226a08a730ec28393826d438899b220e2ce8bd92b2a6a88aca6a0ea44c3c9530d62444c935184644c282b5513bccc89909915a4d4a88ef23e4ccc8ab2588ac87148426e5194f2de51cab851a6644c44cc712b29c5d55315f26a0d29392b26e4cca7a420ef53ca38ab97b50c3bd6f26624e358a1a26acac205330e7797b05330e2b2b0a423d4484d1075156a9af224e48445a8a2b25443bd412ca4b49d9212be49cf72e515)
(br 104
(k 8 25 0x589272361b424c18c3c8598cb2ae4c83c9462554915a0951e4714545bc568711545bd590a68891462944a95925ea491f2d42f22e5155141553bc9e8f528a524b68da4d4a895950423e96a622345444984992712712628c978d61dca991b26e26eb79072c4a6889ab29083c9270790610f22cca391328227cb94540ce4496a5641c4932622a28f94d1d407915abc9491c49394f26e46c7796f1022b451ac247d1511b51c4692f33256410e2251524e51ccc8a2ab24348daa22364c94d26248890959304454286a08485791e56110d6c444c8f9471a41a8a0a9a4c48391b04845cc8f1022bc3989ab228aac246c4689525e5645853d23ea48092359560cc408791262543a9131512bc5987a8e26088a890ab25697611a3bc9a8b924e26a264bca2a47c544bb2b24c533)
(br 76
(k 7 30 0x1521529e91f18e1d62d42d49510a55c4892d18e4cc31d592264355108d224409471ea41c728cb1262a2538b31515c45450318e2069598249c869351de1c443a822269d82ae4549691f10225463a82106bd9a52be50cc126a3bc869452a24bd4914610312a588c71463dc8a9162264b5790be10a5c8c5)
(br 188
(br 146
(k 4 12 0x72aa24ccb29992924dcaf94321a3aca38bb)
(br 164
(k 5 17 0x8394526a3bc449432764b4ce8e522a314a096525e51c8f8b1)
(k 9 28 0xa8a2a1020ecc520e2aa2764dd452667b88a88ab3641d27052b369a8ab94f16f4cd2d09f15665c6b8c70c728c5397120e295432620bb17564c989bf2669e81246522c5388125a0c5204558b924e55c0fcd5a6e4bc9992d3dc5d4a28f74ec24d0d1610ca2141dc584d711a5bc759272044493d15728a8989ea8618ab592f13322640d751135c4204f7544a9484a385182349a8aa84590249d430a7544388891525c4b925e0d64996d25a4c49e8ab8b922a7b84d43496b24e2acf72ae53ca192d41c4dcbb4842147b9071264f44a8a529e2ed451de56814640838a864f8d64d481a2a31c1ac3125a4bc7b9371034ccb92621122049317629c3dcf50811dc4c50d0c507126e49c9695283893a862a4b934e2cca998b18e5b4a796f2664dc499511761549792d26256a422a2314c294328a714b086d14329e24890a662545a8f533a2b4b294727a47c1a87522a28ab212726e8a97253c7a8770c52e6b78c710241c9e8cf9732662a423c810532ccf706d1073dcbb26225e40c339071ee4982242f19d14c3b84bd733dc3dc9990d25e5149daea26e8393d0f724c98857976428951610e23c8455331ee6fdc50b910a2944a8c70f7454ad04dc8f3dc694848f94724414333a5ac1ac672a63dd152de3949690304790a2344890304353c53aa25b49985bca1aea4cca90389ee2e50705393314a224b688d12244c838a925a5c8f718a2ec814844850d2c225541049aea35c999571d64dcaf94315a2c255cac9c533a2c2af84391a262b78ab14e4bc839370e5a86ba8b09ee1ea56824c539071662e49b8f25547b8cea261ee248eb28631460489ab22ad3514f4cc41cbd943266394b789511234a42286938d29652da61497903089ac29a91f28e49cba9074b44d42e47ba42a084d56124e4f4ac94f2864b4ab89eade2ec6282aab091e40c55aa24bc6d5371534cc98890a82394a92c44cd4d)))
(br 72
(k 8 29 0x374cc31c93a2a3723720fa4f98a23c438672362ac6848d24e7b8811991413dc2354d2c44545191b24ea18684c52a49885895a9091f28e5c8a887b8314b99ee5c98d1121ac498bb24e50c608b51432c2694b898d26a55c4d4794542deceaa2908a691322a6149e99139449c591130f7584a911547c55d3124a3bc2667b8c720e5048f93d28e394d894d1821ee92a0617686ab209a9453dc4851526640c9e91f0ba9629890d5640a4790be4947793b18a3489386088b10e358b918e19c579bf0af24c7bac255417c8545453d3d161102694aa9452a45845ed9346c554bb95f27a49c5496d25ea8860a761271ee6082549e982674518b310a184a78931628a8a918aa08728c52864ecaba9a4c404920e24c7b8c5152458b95054724a4d4778a2a1a47d49)
(br 144
(br 92
(k 8 28 0x8d89998a4d4ab838a625242154f28618a1c50d0c544c314e50c54dc83886a4e162368a28aa823d83674d69a53422e6af8c750c1e5611122bcc599f326654c8b326a49a913292b59531514aca093b0c52fea7933177276b786ad773725fcaa8af2d64acaf94f2a64cc6756f3426a49d9414dc584585352be56826e38ac24cc538a491a694729a155c08e558a70a718c2e65387e0af1b43987914e4f8c7053ae651838b6a14e50429c558c20c23593315e224188690611e4ad09f14e15a478458f62cc49ca311a58aea8a85643388a9072366294e2241e4710b99165888108d2b4234578610ce22c839ad0c65584691e07e52827cc510e23ca30564a31c4a48409133146f0cda6e939ee26e5444ac9794f2865bc9db6220c558a526a3d4448d89954cc4cdc502f93b224a8aea0873dcad262524a9)
(k 9 37 0x25e149544b793d2763ac4dc1f54957c1e422a60a922367a8e52c4524b68d24689b89eabe55c63828a1f49b97b38a634ce9815243c9752aa53cda8ad2d63ad614549793b21a938304112a4a8a32a57c1243486308b06b64ca7a4e515590408d69bac264424e5895128a3888998e8a90721a46cb793d50c64c9395126e4c53306d1764dc569330979573dc9b9151e4454569564c417cb51ca545350969515243888131428a7055109db2a14e3150309346c8992725a2d69aac21c55104a10ad28692b22a2b88215b125a2949a8b55b4c08b0aea6849bb523d421a584a2b625d4110524c41eeb0895a8a2ea868a894f21a5056f2861d69d8f522431a7b8c5282514d29a118e43498838b62268a889d98d2a2b08f572444c868c53623dc7ab7216d46cd295520e3d5490c0a36e28d489b9ee134ad0685372765049a8b08452da5255115540c17d071613143158d1754342b5c56a4611132aa49c01e8d713e2a973584acb5250415341d771c46286511a7b8b0b1a1d6b794313710246c449b10a993b26ed4a6a5cc9592725e724dc9ea2ea988b0b8a524b10850b9a8a524c690d04a5d4589310cb0fa428eb18ea88690aab0649ca999731a7a83d58310231c4594f28aac9822de0af6a41ae29d7b46ca9a6e6e4939731872de514568a557c3565d89328a28235a262d621d2b1071622f9430bab525bd4f11b5445ad3b0f52de19c418ad10a2aca08a52aa5146388940c46c49d613141ae44ca8823d7b18a6e4a885f5dc81aa611315aa98bdaaa9b8b0a7649cb9832abe7ba7a2a63dc638a74cca9))
(k 8 28 0x15940c1ee4f4a78a89522a23acab14f2041d4a0ada152c597b564409071ee1d4448490e6b08c740c55d130ccaa61f47a8c746cc106a5312a52d08d94726e2549596244cb521a24a1ae54503226778539720b91564ccb1176234b786725a1dc9b84c4a946c7b8c720e224e513d4544bc8994727a5655f11b063ab22a4ab92d21a21c51a82a185d5612361b45a93d26e31c869133722b53524e16d24e694b291f1ca55c8a8ab8c72ca41d433045c95f26a3bc518b521a54497a9222aa28c5)))))))))
(br 85
(br 163
(br 132
(k 9 29 0x15925e1a25193d1154a4638e914e09e92229d2b09e6dc1b89f09212a31841aae2d2b982b25e10e868b30478c67b85d8a491e25a6888713e47c949460b9a56204598f71e28a8c114a5345513d13d4acc749c3a44aaa60a312254c278e92aea18871667283580be6392f26e41c6b87d25a3ac4fb0622c479732ec2c91f18214a24e4357758c494a8885116a18a2a522c224a978c114a3a445aa62a2292748948f73024ac838a54957b0a9976729520da244524b294127a5cc609430ce23c8d92d2ae1b4358a32525484a4a941c41c33a3e236af8d112a4ec5988b24c3dc9d92f1d621c7285f0a314e254498b914a21c97a868185d8a30a9146498b90891e22a4f71614547488a84f1ee6082a48935c3485985f2443a45d94e12a24e8a9292a63943050d159494504e911640818cf72a617214c870f75141d4a289e1ee4ec8fa0610e6882a2a29ee8688193d2b254c928b30dc2e454cf7124564c71413a42aea99033ac204e512c8d0b908f11e5c90e154a316620c4689f1ae3ac448952b24f42151f0d24ec9285f07b8c62568193d2de3ac97843a8620c5987b94611e4548111f14522a50c7591f40c4388316627a51ad6488448569226384a8810b08de2b44f85191e25e4493d12a27a259225d84488712b29e4dcf706131ca493b24a748a8925091282256b08e92ec5152908540c2ece5276548328910e9254598b912723c4393b0872c23a44291252842821d452a475857087244930890488de6fc4097609c185a907521c948a527624c369a21d20eaa09511e20ac4bcb90c62ec2a95929cef)
(br 129
(k 7 19 0xb1305591592e42c52d2765e45a8449ca4bc0d1244a09331c4608b15444ec5a8b08d1454ef0839622a84484ed312c4528d2077962305315a41165c8914d43048d01f43688e11e4393d12217c3391f14a194868c71962e5312a42e4528eb10e224468ef29c244f7)
(br 152
(k 6 20 0x11626a45951095ac2b49626e4b935224c4a86654356417251b122a2a98a1982344564a9a52525151752a4978e9)
(br 119
(k 6 23 0x27a9490e2c88f0873c52b2e4418eb23e4f4a31262ec4485888727a5d45c9a225a4acb505caeab382c98e1a24ac5c831244345370f14344a4a925e4949d8e9)
(k 9 31 0x224d15245c95927a4cc50c4199d10aa497b60c569890d65d4518952b23dca28752769387108331ca992b0a496259c7292d16624c5253b05c9a22c85d8aa3dcacaa25a424c4ac8709dade13b3026947589316654c71544545492664b472962286ac8459ee1623dcac87115a4cc63a4e305290f70e21ae21c7a8eb10a625291724685c8911891549e8b52665144a8934d454428c305432a22a255cb91660a25a56b2662aa605611762a294a5624c172959332525a49d9ca2aa565530bb3445849985d42cc711a499ad224c409851a29a9e212949cdc9992ce31c4595f09e3ac9788a9a250c438182665432563945988b4a4524a88c123411a4b9a225293962294494a889325e48825c368c711a9486710a244938b21274a449b520e225e688eb10ec4849d295a41120e2a9943106112358e505322ca28439265043dcc0a4a3ac5153d0b7aa6394b10f712e31c9e98230a39495a5e9495216725e544a2a523944cd2d2ca12949c1b8b311a545491221cad597211562495025a522e420d690e21169385c8d66a4a88588f74ac9782448d0dc5a4eb1270b520c2c4531963dc4990e25e688953c42a4b48c089e95251430ac2266b285d4a95443c4590495245459d0589723a8ad24a9a83dca514e394af8b10d21f44389325620c598750a93ac4ad330eb50c254c70f1234515250c724a608758e54a40c6b4a9274a360911727b8693525642f88b1512ec3092f1551d45454d0f71642567b8a8a6a644979610911a432aea1a2a0809a5d8f7172788610ca1ee428a8ad250434a8a49432c3a8d12d4448b499d4a41ee789822525383492a5250d0b3aa61ca608e90429d239450cc14b43aca7abe1461823893b4545bc8d13b25aab83a4a35141155d45256f0eb46caba862d4ac945182688749452d25ecc086d12222c25a749622d45c9254d507)))))
(br 181
(br 138
(br 119
(k 8 24 0xac8b889e89e9ee2cc9115a1ee47c2148924e50c9b869252122b88de1495448142422456962106584a49a94f4949371462cc4a8271532e4a78a790212a56a1259c224b1504042448519222b49302c946224710ce88197247c499292c4a493710a98850c9594f2ee25c5c85521cab92913d086938bb0661f4989370388de518b39022b415e5c87d0e2588848930e24a9a21462549e81a5310912e4b115a3dd350b30fa109244a31612c44c4b912b53c4ac8110e10e172319452b4244830a725657cb99351652054303aa126889490924cf1)
(k 9 29 0x61cac95321cb383a8ce2c60862ce35a0e0962b88389e92b25a4c47140c5244393d28a554b29632ee9d95104b10ea78488951461a21cc6b8951463c4a98e25da860fa2e4a70b910322451aae08f4a4819792825649e9ee0ae1c418cb19769b809635a7a25651857424162448004710b11c56712e5ec2f8250ea2545a885292564728589824493114627618c4a94916428d09103545431e22cc93048a568d84c4a312227a688eb16a4ed1f0b9092204c492113112b1a4ce9452c2124b390327635c8d99931250c909370b12e4712f20912e4968f70aa5685ca0e3441022443e93b23e1844952535063102154a789f1760b3895224948b1344478a70910de0cc478a704b20c4095917290818c6b17672a8647c212958951ad54417d7b58c12d0ea418d6c98c28633dc0de4a83194e2181cc378c60c6acae615906f58458a561a290823972518394570c12c4b303a92206b1bc3181505647c948872245398e10e2124a86891208e5c84aae61622545511e12c608b305527c28cc7063394270b4a7a614ce95131228cbc89097216268a6a0a8af24a458ace58c598f12d25642ccf733223c0c120c6f0589764acc99592ae4ec408962ccb48431e22527ba4228c4ac7b8b22b21ac5d8b14d43dc438810f728c4f8b30612c4b91c52705845da52588852ea4f4c497929208924c579821a42f2409221625c8bd8811664a4608f717249c95a1227c4385c8568b22144085c8e231c2c4bb1212442e4c4a921ca184890b14f434813e35a7a8481f469061224588493044ec5652b28247cba884a7a2a27893709149cf712c2c26445c9432766248d9e224ca49074d48d))
(br 123
(k 9 24 0x1451520e50755a43bd450712d51b23e4dd292ae2a24888d92949c51893a1a4d41625c96f3124f42bd2906b24c9a8890b685ca5e27c37a0608940d1b1031f49a8cb15323c9b8b39265483794f0870a7a06958b12fe2596f1262a6bb886aae57c53d2f26a27a4d5875442c41f45895921a4695725a2a29793726a3a82e4a316693a4217325a1a5412b2544ab8938b35147a8ad14f4bc1a53508f28c9e85194127a54ca90a9a364991f3c409eaee23c631211ccb184b9668d91f2ae28ce9053aa2c3a4230ec494d2f25549b9610d20d48f85e5215b428a8186923ea096326a3a4a48f124e3bc18d734ec0c2a28f125e0b313e48995091614614b92ca5342e50d49c0cc6912710a448499271462043796130a2953b13b13e12281abe2a2564a795729a57ca49032a6594245451242144b10e206c2959103124890691946b8f115723e4bc47847842922319720961985c9462063c45186926e3e818cb90651f4449020aa4ec438351463c49308903a4dc4b8af14a1d43494d0a51243e92a0de1028195a0ae599de2c6234184a30d22cc399213a4214ab97111e4ec909492a640c499820da1d41d4c130a4b45cd2714624e55c3e95938a5e4da98d34a524468a895723e4bc9e8955d42492209632ada047a765445c8d7214528bb1651f4308ba8371de2a24886d10e1844b8812244ecc12a509)
(k 9 30 0x2c262ca294930e4bca996f12f5dc224d709624c5bc9794f3461acd995f30614e3992718e1ae49c832c617259a3628249c9794529aac9570e90b306f2ed210e9514988a49a23c4ab8a095142450c83ade20e1763792f26ed48b38439de2ccab9371ae2a28492618525637943152394589212ce176839351663c52711b1073a46094e1512a4398a316a234488951273442a5350632c4988f11662f860909564236124a19bf0ea5cd210e64bc84963166254519311a252a7a02fa12978b112b19c4b9632be31c4f8849de28c3bc8d8cb28a9b95708d906838349512cc46d2764c344244a0952534b49592ca10a848932a63c4779312924d50d0a74ec4dc1ca4497725e4dd212c6346499530a928a438a505d97b394529851822b468a4e27a102549410935647896f0893449b8632a62ec5c9de0a90f64191235c4788504e2e43a8bb21c338c712e18cb78a709314e588468e625629c4689718e18cbb8d70e6358afac62ce58d2746c49c0c11761ad2110a3183047520c638671874f4958b390e25627caf0a2b7e84a862568d84247554c04367d670d64989396f236d48a19274ec2249592d28251449b26838c084689da5a295070eb3bc788732c674825e4b96313e57c8d24e17c9d93716a598548499494849b9090b54bc538b32c686852893a1a5342b8ad081109164d112e31cb38490ea3c4b78e92762e4a34a429a0973048926a0b50d61ea9a86125a5047290e32c60952112bc8979571a4b78bca0e16a53890972594b113d34484a0606d151214638428a52aa2e4913bc6096d2623c43047116a4b421ca905f2767489493749c49c84a0e2cc5a48194613d58c2a5532924bc74868a5a4c46086d16a3ac789572ce5d8a88a8982588a71514d51f)))
(br 175
(br 154
(k 7 27 0x55c7b8e232cb98f50826a4a78b30c2594538bc8711e22cc729622361ee1ee8d8e2394a2959276548b4aa226622a909452a22a4529721591c45909385da565949da2a31c2c4a71022947b8aca9e266b68f5352554351510b12e59d0b122a568b49592425949e9a92765e497893152988dc9332a25145a91b27a2ecd49a21151254924a1671333dd1b10e4ec458c71464843dd57107152a29793a421c2c4f714341c63a061515850d)
(k 9 28 0x21c161184498a321254a5210a408570c66445c8d11e229c988949313a42ec7112a1e22e4484a94cc24c518912c62e43445da8a3c45a9312ae778605294341244f53b2aa58c929272ce4dc38884b024848d93316a29e424ab93b27a548789ca242749073dc28a2e4449ee81831ca91071634a4e90e624418c8392529a2d4b39453dc599310f7434478732443897b1661f47484118e3945a8a917620c9894325623c8d9de24e50c3dc9125421a7b9e211b2a5330b19ee31ca1933107434a306740c6887b884822ac0a42459670c15141ee608eb24a468a31433c450cd121a26ebda5208d26e848b14f49884248d54411a6097316a254518a71a22ec988f116246da90838e2234e9053a861ca4545391a35c9da66212244b388486b1432c4891e23a4bd92521a4cc98af21ee81844ad2091276424f714e4f45d8a320650c5a8d73bc13326e4ecf72bca190330e41c478479ae32c3388690923640c45ada3ac4cc832a4936cc64c525292d2212c096f33a1a24254550c6594126e5e4a799d12a1d4928e52ea5a4b792b41c7a8a2ae624e3c55710925ea89030a1a42588b98212349494dcb98b91623a45a8f11ea394a8ac62129794f08d40cc38579462125cc8197f3661c4c19265b4839ee1262c27ba660e249cc49852e2394ab93d0c09e2958788f7204a4895a520f759c6317524c4a47ba0e4c423453d271266fcba87514341c98848a562567a9822860ea93a1228260c9596327a4242c4c112b3c49897314953cb78f712645818e99a42424458f740c2ae95aa225655cef45559))
(br 157
(k 9 31 0x4b41d215720424c971222bcf718e778d1146849210e21268187791f1031227b92120e9e84a481953262524b294328a1293dd0909a0873dd3d68424d1f13e5484b4935b45ccb28951e23445988494693884860529146554a48b926229c6090916f4f5431a15d47ba2a4bc3bc94818c39922194a78af1d21f4f710e594408971d631c538b91e224c689de10e184a94243dc778e21263a56d12912b3dcb38f11a22cd270ba82056329a6acf725e3a4b28a91e2344a494f16628d0924e2d4389312da8f94a0d1454b28e527a31cb08b525a3dc548349e240d350469ee22a584a98b929229ca183dc933bc6b8c729a5fc3dcb69152aa304988d1172ab927051a2a94b420f729a49a3e27c5253525ea885c8892fe31cb792f2ae4c46891514e3c4468e925249d330548b09314d4b79b324a534448c12ce41ca08d140c55c9326e26a7488d1e247c5a45a499891146318c120e8a8a890722aa18b0a4e20ea48ef2524bcb1)
(br 169
(br 154
(k 7 24 0x27a83a6e50c7888d827c47a422ec71106548ad0ba9671523494f4ac55cbc9691763c4b992d28a74874aca2562ae7894f4cc23c999972ca294548871d25c854aa20693c51f24a177565310a9172484638589ee46c5a50712124d035a4909452ae5ecba9732ce50c9b94f2b22e4bc93d0b94c4498b09514cc9291f4bc2367b93d22a544bc874a62262928ad1642ae514e95240e25895934425e7b84886a2e50d)
(br 172
(k 8 25 0x2521c4b796d0e658cbd94112b4f40fceb1e22127b93117607b2822d492aa25eca493112a8694f1091091d646a5e0a8962a1a06025aae4f4b4ada9b92d0a891a998d688d2ea31c3694f2aa1226885444b4247490725a3c45aa3e0c63c4a514927a584ab8b9af64c4978b3a9e25e2692d1624cc59c9e8f517253cb688311617c9293106612e5888740c4f5371092568388394f162304ba93720625ea8a865480dd2b12650461c21d2941c608bb1ee1768f87ba12282a784b907107714b196f0f669c638f718c69d7b2668a82a25d4929224b50914522a4084892b5044254f1750da38838a6222aa1892a062d424a8495223e5c8439a21a253c3c52b2c447c47cad0e294897a1a30a244928e51a21c4aa9652622e45a8b14dcef)
(k 9 26 0x14e7793709091a5a44490925a5143783a9de7b96714340c4251f03dd374a43bd094545bc2bc3e8911ae4dc5aa8640c4a87ba121628a92523e5a5070478892a453ce912a1bd330d11ae3bc494548f71ae589311e211e748951c4504609291a24c41c4b12423acc392528635d5105dd2121226258a8647c48438846aeea88a19d211e25cb996125a4acf70711d24cc8f9371bc2865d88521c2a238929292504b294501a3c4848610923943acc11433a4429520f726654b4e0f750407e8dade55c162a0a3e50c2cd3715145440d670f112a40c7121a7787492122a1823a4f721a35cab8ab8f722a252a1a12112a8854448a12254948b51d28f8588969ee8183ac631ae3781b48906525c7583719610a6b8832a44f45152912a344589250954548fa0e2da08359c9b8d72a5330ef286214838e921c10e3bc2ba364cc21c9987e17c8f9571d64540f7485412d255ca291523e3ad070ef22a9b8839ae38926d092f0094999ee55d7707d0fd2128a4b441d370bb4ac4852f262494a18872a4a48a1a122667884397234407e498bb11b4bc3a846ca929a49456912344788e907b89092654a0e10e84a521254251f11b29c34212f3c56946c7589126231c5a95726e47c2fe584baa565ec9b89320646ca49431d655c6383a88947c9e89e92f2443dca90bb17c92a122124a50d1a2778a08a09ee3a4b2884a3e4c49696d24252468933254a5)))
(k 8 21 0xc9a9e5845d937152554a49311a25b4b38712422a21269083181b92629e24ca51513449ba12197544b110929c256b9976ac82496746c0a8ab290a0699829d511214cd431212ae59c688b12a24cd270930aaace294a2854a9e5e5212b24ac55d311333a4a189895914a9e91f24a344a4a6aac98d28a5a4b08bb1521e2bc88926e60c2f9672861252da7bb8a0f73c565292344988c143459492832d7b1ee29c7a91f292494aa98b26e5a5591592d295890ace4b4b78938ef46c212ac9664cd29))))))
(br 79
(br 163
(br 132
(k 9 28 0xf712a0dc418b31461b4758b90b9124454438f718a40c890831165383297607b224568ea0b93dc3dc891a62a21325198a2a41121c94e4f42a8598a91a40d6549d62825d8a213d172248b328a169584a296711654c95893a1a34c4490310d4bc839ee085434b18691661d469853d0d27aa991528a5d8869491ca2543aa6e0970a21e43e8c62a44698e1455854d085166514269320491ac28c3709a34c5985986b1610ea5d8d30e40723183a9661eca09720a35442ec2b83e94649d6106f504598d35acc524423c43551151122b08329d62b450537252498628b918e234778a724e5249e93711e24e728493a423411a7b91e434b490f06d4a4a284dcf725620cd31431a64a8a295228a7584a4938ea4942595331c1a4479d26083c9452522249393b21a1d409222d455944997517209227647929454569a26749282f2764f4a490308e28cc88c70a620e4789518a286a6922344748650fa20c3dcb9141604948a715a5282e43a82992a0ae598834ac2cca714a58c23c5da9e176879451272a61769786b2c22e47baca28253d2d0f72c64b4a296529a3a4549792c22cc77a7627a4ec302b19ee29d3709da8a9489e8a71767283ac9798f12a34d3d2a23943e96124c53c958c128a22c878531a250449937434f1)
(br 129
(k 6 24 0x31c4f5072563ac36972438eb26615c264912a635c4b8652c4538c716a24c4283898234c4cc87858a761826392f2a53104b22424d0d13d3dc62945)
(k 9 29 0xeb2d234cb113228cb18ef08d2e468a520aeba93d1264d428694a6626e1621d4b91a624c4a93d4c422d4513726a3046895910e478949451a29d80c62488d28a344608c54a56705c8eb33e2ec2d4493125d4518851223452b19d59ca28c12b2254a088f5441a2248f716a28cba89128a4d44a8999824f49d8baaa24acb4a4e1824c4c714118127619d3527a5541f4ef10e3ac969312a21323c8932b21722d226a4f5751a47b8a306b514b7a5628a276b18b3146938c29454a43ac948b90d61695845c9752c454c150d356449c8315909c4dc9361c5141e49a8d32d239451945585330bb0ea0faac93d0933d4568870923444892a304f101949789530a1d4ac8c129cf11a22a210e548d0a662f29388b24a1d4a09760958fa254599ab3c4b28a51ae5e4f71511343c4b99721a23dc97927172564890958eb14e58ca1927112c799d141614104a51323445ca5224e62a1a04c8da3dcac89527a28c488b7a8259d150ca31c244b92d22b29889d9d62a40691ae2ccb1182948a312a31cce8853125a49e8a91729394d24a4bd491d20ca2e4568f52962143d4b51d629426254475a52548499121ea524c112217229945093a523d44c4eb4bc2c460a7a0e20ad4a4b10d2434639451224384dcb127a31c7792a1622929b92f2a61828685da8a1065c84544bad6305293444b45882a4b1394609d21620c14f47a8a52d6b4868aa22aa948555156241de49a621ea1de9893d1d210e9794e0b326aba93108720c52929276624254a353c99853ca2a524cc4887d172194ac8f525e14c608c72d25454d0934343a4978a727a2cc0f27792f5d45d48d26a4cca688b2ecf10b91621f44898a8783a89ba5a4ec92874a5620c2e54916a3ac2a462a5228a468a1a2a152878a2a1a2444b43a95918243c588a18e25145a94b3445141d52d0aa22ca18833021e48a94921a43c5a8914d507)))
(br 175
(br 154
(k 8 30 0x22a1fae61223146b07589991530eacac22e41e45c93722a358818b954c54d692c44bcba85654f2e661443d9d1371725956927624c9ea2a2b27b8a8a1a788438b90523dc758d318e514498692665684bc3a9510d65c47913d3c4a283c9264342eda93444dc8388320614e1aca192710628ce49b92b23c4998aa19c458d34849b945176478c7172314b28a8a1a5484545725e4eca5858a660ae29d6113d5043594322640c839371525148684ec7721a7b8c70359e25c97909a2b4629320459511728aac2a489391313b484e924a2a6242bc8a912f152879490eb26454cd711529c63824438a2a22a4dd9718e5949790f1462a4b909ea1ea59251d243531)
(br 172
(br 37
(k 8 25 0x1094f48a8b90bb60c628d328a64c98883a8628a8788a8f12a2bc863b2e28643d4f2962c2998398f122a4c45c93d44c1ad0324e8a9cab092b1ea50c688e929252c818b908f41cd490f24a62c3c495aa2314b113318a2c4538359763bc848571d244899881ac22ce8988924a5447494f18a62c931812ea5a4bc96324a22ca499f24e42537145434e560cef10e3a4bf96b24e53cb190927a226a193720e31cbd8495094ac29d311314345e52118122a2148498a0d620e5391524e24c878a6a661ae89b1e33e4ac9b8d124e43c868ef5241caa193120e7aa5221a1de99899951484849272922c68a90720661cf7)
(br 73
(k 7 24 0x27a949824dc628eb44ca48a1a0e4bc5bd0f1de40c1447ba1a0a430e948f71642a54110d5143149e92922a8482150d18223c891371de3ac8391321e50c8a9332622a4658b32445149b90721a68841d292a234c758759de50468937152588548e53a40d14ccbd8e915213d1316222c538899ee52c5b50904f43cc38999d6454f1)
(k 9 28 0x27a4c4214788d34a43dc890f71de1ec2c8d32422cc478712624887b9723062ed331212821124a4bb1e254844890892095424913146888a91314d3c45853d20e18ea18c51075149b90d1430c10751ad1511543c14913172434818d720e36a9b8388bb0a22aa488951d244cc506b2263ac418d122415478868a5258847915172b983c8b91ae24e448d11625689b8d72ce77b0611212b0ccc50d72c44acd30c72eca890f5bc4f52f1831834cc8192f3dc2ec8aa6214558c8989526250c959331772c48184712745449ceb0ce18220c3ac8910a454989ae1d60586b9af25e7b87b87bac650d07075a2a4dc8790d2cc630909760d68a90318e226a888920e112418939d60d31a415c8331435c899375bc7b96d5ac5449485446b3dc4187316634c4ad7322a1ee938b99034cc8781ee89a6635cef043cb1094b390728a4346384d2924a408e41cb125235909106214458d11544ac9ba623d8de0eb2ec2ed150992c43b8352da4c44853709b9de4785197214e418b998a4342ccf71093447482a48487d12a1aca324e42483943292252548d33123bc032ec4193d02b4834a49994e1c44cc9921a15e2a4b905c9092443898a0533c49b96214e2c4789d206b4cc00d293445b48194b2264ccf760c11e15d210d2424758cb18a3bc818b91a2448544a1893a2a5d93d1ae25244887ade4dc4551321a1128389ea062cc4244f49131449c3c451a2a40c8396220e5388991521a26e699070665444bd873dd6b1371372ec2cea19454544958f1a94f4868448eb26e2b89b85e24a43c28d7321a9385881622a2e494a0e1aeb7823c8a9823c45c8e90ce2c4711512525489e90f20e538589031292ec41996176454a29371060bc9288f35e40c868d734c49c43d332564bcb78ef14e44c9b90d2cc6644a4b31216a4a898710d4bc439250a70fa16869afe52c449ee24a4f48994b0e22e499890a523a4c518c39)))
(br 82
(k 8 22 0x434999070ea52415489a7a1cc63965077a822261524287b8aa34c41cbb15a3d5214a424a5ad295a441ce516a1de24c4a4d32d22a4f1099a421de78a620f7484519721e23a4a70f121a5249097315a1d477849d293a449c5a85915c3a4890a2152a1898a6634c2a4b943c3dd030f10f71a62a5210f14a4929654241262bc5d8c72921f4448f721221c928251d25483d01252121220ca922c348909721ccc50494c54242127b9271d65242b9125cc998f10e232c988b311e488d1)
(br 73
(k 8 24 0x839525a5210b49794cc7b90f286594779714345d91510327643ca79432ca26e9e89b95a4545d886982848a08c51de1c4730b2a1a9885a4d72a24245187323c59c8390f22a11ea88eb2c4254e89870bb1ee548548b21d42b5091092f2b886707321e5381cad20e28a8b13c43c4a89093441eea2857a4250c9893d1d62c43ad0f11e7489d9211153c435d091093dc59cd10f14c41e4448a6a1229cb48a91ee5b5370549ee74861d453143dd0d0351ae3dc1de1a9674ecc3841a8629c59d0f14341c3d5370275b468a52b583c5330f11e2778a9242899ee2262b899a9e266688e908b6dca48a99211534553b1d6182539310999e287887b0e13d3dc758d132e5248694f424a18a593b24a3bcc394f2ea5448a9492f65a4869ae21a818818a70d72c45d87d1462d4868d11d23c4cb93321247823d3b41d8f)
(k 9 27 0xc18bb09b976248830491ac4496711529c4f4a4a9641c818b39492264c50f13d4ac58c2a52b10f34c59853a1a2828191354430a5ec491714847794930e5142a5512ce41c819ee0c531269889206344df8ad1d64c4658b08a718c598574ec2429493d10652c898cb1d64ecc18a721ea181465da4e19f4543153317644c6b1271d2534290bb50c4cc3c95a3ac0fa35a424f43c98e3442996712711c748bb2261dc89099a4e58859c928b11d244c95b6acb89493b256524868c5212838a88bb24e44ccb85dacec488385693349c2248d10931449cbb0c765c898ae0a0b069393320e4ed7313317643c819935bc106939130e64ec0da898d321a5a4929492564256f32e6b8cb9de27618caa87d2665344254914129a5ec6b9852c63bd131515bc146ba9271de8a886a06252839ee035a12484c51e20792252906b1d2b98398d72da1a4ad1512ce22a939071a23acb103498a30420e4791532e3ac398952c434cf11542143590925e43c758892e60a4bb07727635cef09393b10d44ca30d26ac319732f63046b8d328a1a65d831a5e15a3990320e7bad60d34548792111563c3a4c74c46f)))))
(br 157
(br 154
(k 7 25 0x8aada58d532ca22aa195529631c6297124e4b4e488aad2544a28819312e658c938a72d2595611612a249caa94f28ac48991510ea22a589e241c928939451133dce91315240f224d791de59c939072ca5c4c49452623c44c9490d6688a9927132554a292512154533)
(br 82
(k 7 21 0x4982b83bca928625a8992649c1c4c54a44893116a3c51336658c698972ea6045a9450a25a49393128224478a66344818948d115a594748791e28482b47928a1642687a91e1c47481e9522248380ed21314484519720a94a4d70ef242819ee1313a4a7)
(k 9 27 0x2c448435c4dd0934c424ef12718cb38b93dc6594326229c14e25c5715a4c4398ef2c667cbb9672cc52c6b07b296449072062067583591312a554a188910954cb993108e0d24b83ba5e5fc6b834d0918a778b11d60f74a4a9a2a2522ccb191510959c448a91624c4b68472865cc6b86294344d6f0f74cc28247a06146638938a892b2c4a69452921629083191259c779030a310934c4b5211ca5cc485130524a306cb19271a6548a8ada10934cef0e6152818893dc1465c8731665343884892a484448b11413a4685131632de6388a86a5b431d033156b1292a2224c79771294cd0f0949a72d25cd8f0968694a4728d11722556331654c4250326e515071bc9128611e698d714e41c328d11291ae3dcc59072c4748899095844a49086a312292a1929614244a883539435c1dd21122388948a70c12868aa6e20e455671d624252487ada2a222a699e2212818879091ae77818c551ae3bc749091ee252578912a4244399031a65443a4651622a4c51690f70ca304539151d68486b91e4c44c44c48f2c415a7b8c51cc688999210c145435d511373dc79133153424589153c42a43c4ef28623c588c50fa74b660ef5dca593330e5fcb78524ef2da4cca88478d3454f71d62a64f498975296544758511623c499a5e2d20eb4552935c3aca706094f1464ccbf91e8183ad2926650c2880687b1a658a1e25283b1e28a424b68f52965442354f15261c7596512214e878789372c426e898910fa3889b9ae27a818a2a0e212698788910fa1c434ca49825b45b4e91ea35c1c4b10652a44f50320e7b8b08b7a42544a98911a65a4588f12069986086b1e22149886895a06a488b145424448474895424588549ae5ccc568493)))
(br 169
(br 73
(k 9 29 0x48411e1f4538d31e4568952c42d4608b25044b86095e1252bc8915135c758a50f740c304910890c11043c89142413c6b8c522a40c999130c13dd45056a423dc84931162304578eb3a43bc4792934408f424b78b528a4943e9a6145304a493125a1e43894329e3acbd9ae40c9989e9412625249990928640d5109743c538a19d21d2165350773141f49108f14f1dcd10911d2778e614a40c848a89ee12540c42929226544d71d254812c628ae4d4688e91525cc6b8eb15e25c7ba0e20e2147296112a2bc7591325e1ca514b686d11a3acb48b510f25a5845695221e778d34a41622a5133dc294a28e959426e298d71de254b796928a3ac72a8210f2a5030a09ee314879711d61cc9496524a848a285895e3d4a190312f35ca085885116a4d44a9de26a39aa224298881a66344651ae2bc838971ee29ca924a43c398eb0ca2d43e891121344ba8951210ca1443895909a164928912f24682ca8a1d44494313321ea893504f2a2628948791613dca8a122524bc8987b8e22d4989de8685b50f0ea2c48a88789ba664bcef32e4340f2898953dc2a5690ac9ee43c9793354459cb6896aa250444d372624f4a59330c127a87a520b14a41cc8d3a44dc5450d25e6982453d13d2d29ba121523d48792f0e62945894e10d5949889714e2c49e9154d4f1)
(br 82
(k 7 17 0xa090d25a449521de78894a1e072976548f74f4839031721723a4a7086a525d4289650aa2d4818b7a5aa184a54303c97677a121524ccd30490490a93a4a68388aa1d52125a1cc2889531412b4241d4f13dc4590f24a2121cd3d109524254972e64888990325a988d1)
(k 9 27 0x1d218a89ade40c4788718e4dc166588ae43c44844871129304688f12624186289990f454750573ac83894907152162629960f120c6b92b2624dc818732ee41c758b321a314a709b8e62ce4dc0c5511de598868748b92cd2f08f35c4389ba265dc819072667b8a78b982a90e978a49ee4c48a8b397744c5d421d5150c6384a4d31de9b8245093145d5332ec16a3142241668498a22ca494b59cbd8ef1612ecf730e15c699250730bb0e61ec490c522cbd8a90ad1161ee5d8b134c244b3077ae2198459ae1de2983156b44c92a6e36a25c749650972c44483f15a3bcb3a9e18a838a7a0608326e206a7ab23bc968bb2a2256b3a8617740c53a6625226e06694ad652c2ed3d12927a1dec1aa21de244c512e24a99a1e1764dd3112c59ccb8e918a494a69330c50af4cc544ef15a5cc9693d4bcbb82b52124a58d1312f40c988969032c444c62a2a5fc4bc99a1e0aea18c70848733dc589430d715cb99772625fc2424b5971529b89b97631c34c9ba2a2264dcef0bb0e6b3897a060634dd0f5ac2e62ed4526267cb196137e59cc19752fe524a092b18e21e1ca968d72f244cb19752ca9b90314927a0c54a51328240c639775bc43d3310f4545ac4252f07b4dc3191322a15ab39032ee4ccf7137176a1ab2206838de0478d215c1a44921e5455912e2b2959331065144a9b133a4dd1521a7884884bcf727a4cc791340e2348911d43bc22cb12e441c5894e14f2862e4979624cc4b8ba8712444a9695e41623c8d314e568588b20924cc5e41c497aa22a2249071723c4793444dc979512264acb194b28a5d42c90d21e11e2ec7126625c5c9652a414e1629b92f2aa789411064cc3dd0d1522e4a191320641c5684d2f24c845499972628a8a922ea29c5892f18e3acb19691e24b4a292b0f1594e924a169454788d3152264749252563bcb29632964bc40d514c535)))
(k 9 28 0x1330988f144cc5ade5249090d21e49cd58f70a34ac8197305150918239913152224988d11622e47890d16f2967b81c8539e299b6653c0eb25a2c5832265cc50cb92ee252b79030e621a998c19ee24e788de72c5394b0378c54cc1bd510f12c4749311511ec176379ee14e43d3d6cca7b1e4250d1bc878d11ae2b45c87b16f25c4c83b90e3a5290a28de7b8435590544a41d487848976378c115aa88a18990de358378d32c4544879060e51bc6890d44c30417660a8a1c4689272ea4c4a887b9e29e8226949064dcb48358de2263d9731ee2ec8914e2a24f41bcf740d6b09e8b1132584f11ee40c568c50b128a3c49b8bb1ee909491514c4928e94d44a4484f72865241ec225292a44a4e90a94f45c8548711126289b993044a128696721e5241cd3d2443c42a94e252988d12942c2344988f14f4a88388c1152344789372e65d852b1e40c544b906f2c416628d4520652c9b9ee1729982c55125653ca185c98a2ce9e94913d4dc928e91ee9a8788e52ea40c39815152514608892623a452a260539ee7887b9722de9290f0909ee2649a94d3144854918234498a1a1430e410ea193310a5d80b1d64c43d8970a33dc5981e21cab2295a30bb34c1c4c50378eb2a2a1835a6652c3d91218234486a262c41091246087b4847485da1e29ca78390bb3c492895933172a89311a244c5894b00d2918c122849131123449a8688ca12e748758f512e54854494a121c48998a21e252909611225883452926264c389612d24f49a8bb2e65bca59870ce424699372427885cc25cd11ea5d4608910f139457a264d43c4730ce485330b12124c4909ae0ca1cc9a94e2425d460894a12152789491a24c50d0c114b424bd94527a3a4729491de212928b126a7b81cc7594f42443d2140c93)))))
(br 151
(br 73
(br 120
(k 8 21 0x7b890ace57d0d13764ca90ea47c9e9512760abaa25495f31e5355112e1b4489372ae5ed6725a4ccc4a2615e6885a98f2a64b42b8a515e21c8d8b114e51c3e9ca0a91623dc3e8ee25c9b93b16a24429d0d10e51cef0711762c49b933296484778a70ce51d430af15518351c998f708715e64c5d8f506e3455146c4cceb0af17c3a95923e9a8711de1c4cb3941f43115e43513179252594868e51e425ca891a5a4394a926e52c909471ee29c9a9460c61525394d09e94e4c4e50a725c26a4c8a910a519791d24a43889a8a99622d4519761794cd0d0bb15256854a42878a388d8ea4ec4c8f734c55c2b48d03c92ea985290e1a67b8338ad2a42340f4a929c2a4528ee27a3949d98514a5c4a3ac20569a62555328a624b38a72be50d370bc94326e5ccb091b28ea9854ca92c2254aca7a2a84a8519a2204b288327612221cd30912947489907baf65489e91f29cef0d30832a47794343509)
(br 132
(k 9 27 0xb323e1dcaf8acaae22465887046922568949ae2641e4af26e0912ed1b0329292344ca7a11a19423481132214608a310e32c2a94e176528948791461048f8eb18f54c1548f86712e29c2a6b09791469495725a2a6a290228a9b8910a9ac25c51b11f40c15a94ab20c25289298225290952029d4325c658a34a43b8e91222862443c8c124a3a4b28e507228c2a9765248191f15e398609611ae5c4af90f2425a50d16115abb9532ec9e9910d63a43e89529a30450ca52062645185dca91ae2861b4878551465cc9e8ad184608a529c28c469a21767585486547c25c494572ccb4a8e14d514538a3152254c29252061528685d49528a908548ca294564a298f5c4204928ad14a0da32842a42b09ee1520c63445786520c5ecad1471ae13c4395754c4a45db1e40c344950911f4081244ad0fa4843a85f12a7b846c2b91f122204339252b48190d31a5946887d132609a60a926e2b42b8e90f24b85123609446c40976294264b30a934c2b4a30611766886b8d310a1542f8eb0fa47c598a31b41cc3e991085204448d10ea0f6a891b2440915e42448912a5942d9ee2e294894ace1d48da1a7786fc87a8e0668d92507b1ccd897107347cb286518f0510f42b8a31664941ec4494b152312579252a648aa21612d242a523a4c5)
(k 9 36 0x1e899b1e54d5126a3d4c98ad1963ac9b8a70f510e0ad242578318af1c4408b50b534c21ca71961de898eb46c21d3b13325a6b8525511ca515474a41d6328be0ad27a948205211ca4d4a493d10aa8a1e26643cc29792d27147b94b28e52443d7149414f675295641ee4d46587714e43c75a36634bc9376a44a42bc652265249285110a3dcac89129410e409331d61a6a78af14a51503094a363948191f4c42367baea262242aa94926a50cba81b4538bb1ca2cca59b3266296c983516a34c52da94a4488f70c514e2549a8b505e3bc7590f122164a39532920d55127a0a726a2a5510e2988152a8ac22257546c3d4ad0e52a66cc9a8912ea92890af21ca48496931292534ba94326aac843c18a1e89129a9095924a3c8a9112818315214dc0da2d6878a31d64cc5aa521b3395a915a2524cd5926e5e4779352ae40d132c434c9488705f1a9584f72363149a9252ca51c879452628688d8729131252aaa88b54a41cd6911b15ea483ca622261ca524d750c62459a0629c2cd0d0ad34c5642c453aa22c809763caf0be4948793b2261dc3b1212042a6879612921ac9b90d28a4f47b9ae102a38b4ab20be75952608608910b512e948a88b5112779752621228d9490c123446c94a4213746cd304496a564a3945434d111234cb496115a3ac3e9470c25547a86d10a2d4a2862a861c4528af0af2a4a59311de949351ee2444a459caf1514d4598851ca34c778f70663051b1354dc2a48d8a31224d44a50f2044c4728949a6314778f75642ce3147b94721e2449aa36a4829c7310281860949236244d10d1434990b317626627a8da6a25a878b098a166778778311824289a8e5182b485d94a10e0b890e5d8e24b41c4af14a3dc608a72a44f46091f28e50d3109508515e394b998a2a49a8549ee5e498943484e9)))
(br 55
(br 93
(k 9 27 0x832863143090e4d4779332261e4728958e26cca525a1ae2264245851b1a62128690e0269082d08724434cf708690ed889090a09e3295212212246c8726a44d5126e0a920c999510623dc658673c44942449095a3dc388cb18a1f43c88923429420c871092246287d1cc48487a621222a4c107884f030a8a4d49090e4dc485492a420d310832b2848439d2102434309091223c47b8570ca528528d704c24a17c7590d2a4530631212a4938655cc244c11dc252439a214a09e106448f728a4dca90795ac358b588d94a7484a4a90d652474ab228621246aa21d22b4ab8570e6435132620fa788d10770553dc899571434dcb59222262a53507714a1225ec868e91a24186b1ee1cc6990e5789982249146c9290f1292b4398d12c41a220c3693528e4c4968650ce568811473a4589662ee67cd98a897549c3993703baeec98489d61c4514568910e25d43c9e21b3244938eb26a1c4948a95a4b795726610a968e5094a12909311620914349483b9021cc588f126e15c278b32668784393744c0a247cb692d152848b13dca3)
(k 9 31 0x43448475aca4dc9e8309521acac88693724439854ade1a56107347c1ccb2ae28487110204c9660be3acac88724e4f4399462f654a125548787710244d5112135c21e44ca308125c44cd74a4484e91122b4212308ad12a1445182cc868a33148997218aac84494a0a544c8d9031a62cc2b88d12a28c71132165266629d214a4a4751212d649c5287727a4dc91084aa22443a94947caf0651122a621e424c51225490d11f65c47c470a935c8d851a8e15c2253305314a7487496613328c8310921c3147532c21a5489112a204819470c632cc10cb344789311214d40f64b83daae05c862899532564949d8af16551c818730be6988da6e49c3b8948999e25181dc438912423c45c9461cd0f0871de1ca8794724e146a187312a3ac909532063044708d132102968d30a3484608968c12b44849511b40cb30d3226234878710fa1dc439471d62a44a9ae03da36578e91a21b4890a31223c46b887112254a987b18246ccb2c40c52a43e851972594485290ce86854a922544489495e15e6083c4429294345793d1ca4b475276494a88ad052a7632cb59031512a4514af0d321c3b9372be55ca383bd57129544a494536606cac9272be51c1448fb6e256b083ea1a0ee9081aa061212c2a494d2064f4949655b4a30949455ac5795f16b4dc9397328e28e298895ec18c219930f636648429a7665c9b85b15e1dcc588728ea9a122c4484788b9086524778632e640c9387510e8d834cad0f61cc5786310e4d4528b10cb46c2524ba666b826aa985f2bc5c8ad24e4ec318873a4f7))
(br 67
(br 82
(k 9 33 0x1f43a9465b4418e915e35ca18948249525c4748f109134cbb07524a3bcb3b2e102244848613142ec77a3e1092047894e104a992d0861342b84712b35c3a87715a3bca19971a6948549ee29c848628c21ee4c89095e0c614c4d4731466ec4a8832863acf10f147c314910a3176658660acac2a29531324a49a8b52e22a53d0910ef23e788a7206a385d81995247c484e94c415c1cc18ac38a925a564a396d28cf70f747c538e9262224b9057131129584909090ce15c488f112a2b432873153242a197624e5385da6a40c29d1f1de152698b912e1094a41e8911522c22a5473144240c51d4488ad61ca31ae2a65d8788ee2bc538449961a6dd8e90f12561dc778d31cc9a8318cb46c4848dada1528183da3e7bb362e21574256129a5541d45da42176a49970a95946b8489a62642525495e2ca3dce90a90ee11c778531d6788938ef1ee5384acbb16d3dc53ab229698890884a5265878a6a2c224454a7aaf8d1)
(br 64
(k 9 35 0xee5395a42a52434278ca3d45a8551523949a9311510ee87854a3e1c41de538572861c4b28a3a628194624e2d95309090929c9a85536e43c388e619c086265291e2152849060c1a125193126a4eca99211961545a8711d4748d101c4b940c348f12923a4948ef1292a48f9532365883a8b92444a91303e8b93dc219311324243a8e91a217c5488325c20cd705a906448518ad2122144889513220c548d73ac242418cb31432c6b0b105728e43c3a9462426287312a244418990d66985847295252446d31386152908850e22542b4d1054a36748af9622a251820d1b64c43d730a30853943592142410d60c7b9462244a8e916b20c5891b068b06bd95918f51c2c5c349c20cc51452d615a879472c24349a96550c2c4d30a32b22451310f0a2a86434631ca5548991b1352c4908850e2286748a8a4e14e44c869530633a444a5203887a9484d0aa4c4789090f2212928e910a2b4a909534c244c5018d5346c34ca92122b4928a33dc4d51f66cbb)
(k 9 27 0x29c788c51a218a658b11d614e3c4214a918a2448f9761132eca30d18d326457a7a1a62da518849767b8908e92c25145c8f70f723e848c50d11e294854a1a29c4a4698f543d6b0d10bb4343dc8f9091a222465a06162538e90a73c422451a261ea4f50f18c1ee29c488a9112848629ca3ac4b8e91432ec2e484a9217629d2b0a754c358bb90f12e699310488d3112554468712e468a061726b8788a71323444ba1a1431722243da1243442444a061652ca7ba1a4b46994316a788e52ce4944c896a5252487951262212818eb0f12ec43cb10b5344a309c0e4cb51c1962ee5d8721ec1e21c48312e3dc3d89116232c18cd360cd190346c2a22e4a389e9ca51496a361691221c8b91d234c4b8538b92c44a8990eb09cf10f127a5189eab21323a5492f21553a4f718a0a32c4a79792863a521069aa228c658a716a26454943306554a296527a51d030b947c1622d53114643cba94518a89851c54aca5649290f1225e45a9492d23150d10d34535)))
(k 9 32 0x2e47b8b10b521a08ca70ef1623045a89718a9593d1a2254218531ea172698818d220665829cb929e21a608f516a46c698d12cc182598ce196758d7092a664c45445c93329e2d46b8eb0e22bc3e92d14f484658b309725440c8d2c423678a7a1e24dcf70cb96243c910532ae6285ca3e172868cba262a2a48578a711a52cd4857b26254929d2172484d14d4484314b920c264628b909118249cb10e20f4728219470fa254a290918244cd70b3234254b509e1ee0d32e4971665185a8b132c1f4748851321c4244c52a42127b8ce097424349831664cc26272a0612e3383d11b3d48790d0a321a938424730be234790f7151424588c54ec2a4c107d2d411a2f8958e61dc851092542364248794b11aa98851826b94e0c540c28d090d235c4890d22634c688d62663946b92106211c788990a349c608b323e2d4898eb25653c698cb0be2446889520c8106090244c6887118a244082408409d2549120ea399e243c8191f0f1172485090a620caf93d121314928849221dc7585f24e24e1ee7890a2d43883a84a8772521c4c528c898198a98f228c3e84892a29e41812a4e3ae3b91b0ca2045c828c911849984ca52214728b526a1c42e4a72cc484d7093902658484a71e21c4658c53a42448f9350e23c4af04888d848b1290913102628e910a3c4a90a90a94848989123e264388470c61044a9471022e4778d719644874a62344a5))))
(br 157
(br 61
(br 73
(k 9 24 0xfa7b88129e51c264a31122d441ca907331420ed0a6e12a3381b8b32ce424c796116d3dc4c90716a6583e92e3121ac2047595315e548b691e2542125490712a1cca293729c31e54a063443a4494748f12a53518f2cc4c459d29212a385787d28c0ee52d8f17f1bc4d50f28e0f281874a0e45430ec794712a1f4488b354429509053a6a1f4a3154424a986b1622049a874a2641c424e528e28e8198a0c51a25188d2a62245887918211321e658f11225490311e2da31e9a8c52bc63ca396620651c51aa238b66ab9670e66acb79373047494b2422bca49ee19c538eb28e196879151291ee8483a4550e25182b8a70a932c1e4811461023998a2a63d4519211154d4f11351d2304b30b334453ca38f70d6344b38810911dc538a912941c29d0905789e478929ea0ae518448e646815cb315e81abe14529e5795131a5243b93728e5a4758a72ae2522343c8851520fa7488f14a1dc2649710211e78840966848789224c425cd11691e22ccb10e943c4a9de2a640c459490aa0ee22c8191a4d47788514a6b85790914a3dc518488ee2428783e96a21e4a44c90330425c848772a4d3)
(br 82
(k 7 21 0xea122242748952d2524c5032873315091353c418a849a60ef2bc6591e0a934cb91ae2126385190931c0f4a30d232c48871102629330cb4a4578f11ae3082e4748ae51c8f9332cc10e848f70aa104908849d22d49993529c34c5c88498a818c0a1e0532047781ee849de0a45495e51c9987791e40c21c5a87929c5c840840952908d7224988d1)
(k 9 30 0xb11de1ac41cc50f718a4b84b8f12542c49111335c5c43981ccc54a49890328c24e398972e44542c4cb20e49c6991e2de1332bc93873116948ef2241ac749292a64c47793311e2644b98e1ee206588ab94f1ee579270b135c44c579071d652c3588f74c40d630e618a6386999647c26415cb12ccaf88d2543dcc50d24c4c89290761cc609731a2146588314992cc778ab8f734c8182b8731de4a4598eb514314b29720911e22cca294618a548d10b32c45c9030ce1cc244d326241c7788e2526b8548b931c31ccb09723c6f037a063124c9731622d4938950c632c895ac1cca70a912928c3a8e92662d428d032623444dcb10b912c6b8cb0b923c778344244472c46291f28a4a4748370ce254b3115163424c704788731c8902726204e8490713140c5194e22a0b34acb13c5470589e231c0fa98823a4229e1c448489ac25888d2e42e4a38711e45a444d611242a28ab1224243c5c9032a4928588f12ce35c4a8a30a31bcb090318e6248993212d132584b1344a282c25dc39a26588a716940c929453dc0ea909d231258434925132514c5131524514a493d23e2548a8b512232c4b88f18e54d074d40ee2c42b8950710ae3451528c2f86718a23c1ee25c938670ee4cca916a0a89ee898e923c2b84d0d651ca49071a2424cb0949622544c84b91e5142b86b35c28e728ca2443e92e3bc4591f0ce17c939890e2494749452124544288d0d6264478a92e428c479270da2145a9451a23c43486122a144968951d2424338992525983aca912a4486298e2a214643c838b54a4c88731ee1524c8ef26624a8192126a2969889508d2527489a8395073a44d04107d3a4891213d4484c50f7454484d713129a4d44a9b12be4544c5251d2588548850aa42439844a2a35cc129c81)))
(br 73
(br 120
(k 8 21 0x7150c4c5352644694b2422c42a83b9523a443d331353dc43c7b8651ca4c48f9470ee2a26893d4a4779610951a224259d290ee5442942bd2954c4a45a9ca15a28ce91967b85f0ca0c4588b52865449488f0a3266484f50af5942d48714a548949510f2264b315f31e1dc879332ee1eeab9de89996304b695f266454b39572a62cc7794d2422b42a4e92522bc5a9615a42bc7a8ad0ee6982b43b9ee52c3e88713d11e5c4af1522cc54d6511f32c1ee77ace51c55d1513750c3bc599a227a948a194639459c1f55358509)
(br 64
(k 9 28 0x3d428c6091310e1c4998c50c1264548484a73a43a5350c151d4516a1a69888a9092666889094535c31e518791ea5884a9131623d4b310928611a688b10d14d450ce911526a34cb69431629083a5352cc628ef4dc0ad484818eb11a50c458e5182224659522cc53899a8241c166899d21d2a39491431ee5450907ba1225c4891325a544998b126235cef0b2a12698a89a21a62ccc55842c244d212864942a5310b245441d490484c11a6108988a62b4b10ef2f2a6844d21714488991132cc2a4839962be3bc21cd322a8485387d21e4cc588ad166748438b122a68aa66cca9897296425d723e344a4945312544728b51b329ce28609ae2a42a4f711559c29c425210c1454689492a63ac878539ae1d659abe28a50c59987326bb8d98d73bc314a1a0e087b6e2b46890932252c7aad66985a8549963a46285494e50c778d31131826b8f511334429c69a2a18a4b50768428a728d1292a3853d1510e28c428ad1a211a898e90e931450d611de21e758729524943949295318248468a1222a7a90763d29)
(br 71
(k 8 27 0xa72da1644c8b5304528850f20ee196c79072a41445887928c484af12110963cd31090a9484579d21d232c4a50f22a389212bcab93321e4b4bc9691430aa545090af3a41e4851ea21c4c8b51512be29c305092a4154d708d1526588399f2be4cca889922a43c710c1152698094551d252896874a4298aa615e2d4998630a914e908608e206329d310c1242698608a962c3dc9891528c1ee84a8a8181dc338a726e609660a5424424852665a4968d71a64a43a4710a94c45a9de30e14652cba86d44c538ef21e51c264b50b14dc698549ee1649298923e3a4a490728a455350870711e4568c116629434cb507141cd1)
(k 9 23 0x3d48d15a2ca538b794a2d432cc1153116578388bb95e29cc514714e41c528c51132bcd71472125983b8c118543cd30a30908c6d188d3046cd1525a5144886291226434690a12342c29161c46884890934c2126296624234c598a72ae2d455d430954243dca50b13142b55f262a98c196951c4c4908e94d53704dd454242bcf71222cc389311624cc515131ae2d4ef20611517928cd11430c694894ad21a2a48551513043dce90e91121d25791a0714a428d213141466286596287858858932304a71292d216a608af14a698a29de12e2bc0ce448913142bcad0ef344608629960753048d0ad1541a2568609ee17c439a6122252a18d118a154a542414e779311a63443587b9821a23dca30a7625031cc548848990848c234c3c86b9521a69096d145544f713743c41c710c3a6e1d2a2839aa222621c4c8d71c4a68a29515848398a212302a8aca0c2525471412125451f16a17520e9b96224243d311451d6584ab9070e24b43c86d24251c4c9a22824c53308d28a0c528cb115e22453851ce50da514428af264b68b50ad1ee3d43395226692846a0e2a2688968a32a232cc98a72dea187b9de04490a9089e9de1527b8a316641c3bcd124a848484cb28a5944487293d43c838a728e6b85487734d290c528a212b587916a1c4999310a72c41e53528e6244cca940c65))))
(k 9 27 0x1464241de9489ea424c428d1510f1d23bd650d641cb0890a0628e47ca991512950c9e8524a2902b2971127294468949de28ea88a3b224850916a538518813c4454cb12e172638789a60814a474817cb931c2bcd30e9116538a48959724244888498e1cc5393528c28c2c2a792e31c538eb0851cc8aa420732bc214a71ac1ac74996628698cb344584344908e92525a94329a2444b8a943c778c51a644c1c51520434c4589604728e5196122640c3b8651bc2520f4a347c16ab08d60a651cf112a1d66b89088132c4543c9132062e4788d71de47825c569071e253c8b08132d530472d628caf12d2d2103585210a328e47cad1321a678883996524928e94d4b10a549ca29870a65c44696d14a2a4628c398f162584ce9633466145b50751c514409ca2c29a9462542564d4a292128c3984b12a19454d092d6294a71352421455243c535204848ad23c1092e4c51524d4b689510754c971de21228a212b0946818a885895212c6293528a54c788ef12e47ca595744c18417c5180b2b4a9e244a292124e55c472e43a8b504ca2a4d4a98ef20658828d092263bcc50e22543b88f34c212818d61de33844cb90b922a699ae0fa18a4088494a49c19d6b033a12a48529ca51c4853514541ccb3dc2d4548e91a20cb424c71722bc89)))
(br 163
(br 73
(k 9 29 0x8f1522b46593535222c21d1f025d3340c286819ea4f47b96731647c75982494a4869a0e1829b945057cb10eb264569591ca3bc5188728a1d4a8a2a948988ca14e4dc9a80f45a8c12c421ca94a434ca89670a62cc5693d54c10243a8a8780f42ec5843d282544838ad12e438cb26607a7584389711e298a8a8a2cc1bcc14a44a9352068d898961294c6a52534bc94f26e41c8195929243c538a314a21ca193512a4c4ba8b528a46d0d0c10c11763ac7920e1944389721a12e4d4cb10a3940c65896a0ca1c94514318a448d31ae1123048394512a0e4868c529c528699323e82c84098219ca290d1ee21c3c8891524885d8c514e28c4f54925a34a282a9a6e13d46d651453dc54c4c89534c6a4a589914622cb3af614154d1f0912f68788d9432922528faa20995442a541081244b089b91250c6b9de2c228651541236818a98b314e6088394f13229c60892a864a44956111b5050d4242ec388d30912b4868a50be3bc8484d45720e50c4b8d310e5188a92d16a1a64ba0615a3a84791a15a608468a5a6a599a21de102438b3a8223643c469432923bc531494c44c4408fa2c4236494871d63dc3a8a53465cca99352c255ca5887a8ac384c4eb25446c92850d2d2049b8968fa2950914506311a3e98274859cef2a66447b9b329a5843a951109151264699372c20f43ca2a4a4a18848a9862544988cb43c55ca1a6613d50d1b11b2821d42087d122454a88d11ea584548794d40a343c1b01b4d4459152c225c26aa98ef3069b9430992d44b4b2a3610e698519a217619c310873dc1168d90f2b265b0e27a3d4599670651ea8f98b2c24cce51452668682f8ef23657c528b51523943394310f32c0faa992e34421e8da6a2b22cd0d087ae6438c391f23643c5688492a5d8a619629c75846c7a8ad1eea99521ee5990921a0fa434548ad1ee468d3304f1)
(br 120
(k 9 27 0x1464f4368f50f25391b1451a46249a8528a70951a2348c612aaa8a91617244aca32ec2b48f09890d2c25392b1450542588f1ec2b429c7488f50c6b09531c4b87489925223ca199609546cf712b212514d314522a14e4a8d325231c58cf749c27a5188b29e25c6583a4a90d25d8548ef1acab97f47c43c9e8d12824d49892d0d64ac9388f0a728c3d85954501c54c5f054a8a2b4c719614e8d89728634c4a9060a332c530a708634c75045a8620c54ca8a564b4258a52ae2d468a864d4bb1ca21e5d50d0eb29e14ea1a3611b2864b46891653d630833bc0c6234bb09120cc711b2a612c7b12b34c43c8f0ad25c12a5d9ee22a29818d6932c29c548a5352514878b511e214218910ea3dc69a4e0a718cba85312e31cb98751632ed1f07d24e5647292d0ea0f67796330623c9488326210d3ac9394e34ca190f0bb2e623c4187b2c650c87a9e30a5ad1f10f26a3dcb588f4f428a958752b44d42b4ef2c46885328d87)
(br 116
(k 6 18 0x15a25a2b4bb092a36419123dc8384194e106879521072ece50a921eb988508925c4b4b10bd92b2c62128fa8a2c2c3830a4e4948784f5872c4a30c50ea2b45286b11e584588959ee2985da622ca1725050950c4b4cb)
(k 9 30 0x9a86911e2ec5692d50d6328c5d94f0d223c455651eec389719634c28c2a28793111e1e91f2ca3dc61d2b2e41a54114a1465a88a8693444a45c8d321e2984292a12a6b85184914a2b43288525a8a8a71ca4d4b28a52a61acab8d71065044b92b11a22a58c4788d584699721625a8f740c254528a717244814681a622246594b30a19c7594928249c628f708791e344418c51ee2251524411530e47c7aa525c8ad1062446886b0d2254a982c4878832e4971ee23c6588916a35c9919d1a235c604b4a5a5d4ab94b1ca40d070a892711a6882e4a33bc4890326a395450bb43411632ca71a62240d7314b925c5da360c6132628a321a40c3588d1226380f4bb59c9585f11e2c2494a8a3617ca0ace41895b0e3947595910d49c8f9311311535450f0692825850713128a9e80e2208852ec3d90718e62846c6318e41cd70d725c1121028791f262638a61767b8538bb2c5292e60ceace9490727a5d54310f11e6982ecb28b50f655ca18913022c49ea1e5844a52b20e519032a425a4a4959272a615c4729e1a42a88312e31c548890de34c29cbb21a1527b84c92a152564e50c18a924e22c258518a918c1e48196126428c8329ca789518e12a448939ee25c3dcd3028d2b5849492d23e46c638d72b243c458b2a4a23c358f715a152449764081ac9907b35c6987512a2242a98a15a25647c8305d95a3488692a1ec2ec8b0c525c298b9206172698750b93dc478639321a62b43d88f1322e5270a298a2ec3d9270ea5192218e1722ce639751024a4a914118a244419461528f8419761152e47505c8c72063dd610f6448224c51ca194819150894a58101695212b434b907b224a712a18a18a518a70892ec20491294610bb15a2542551534509))))
(br 105
(k 8 29 0x1325a8af0af55c455371ae1a28387aa520b146c870b13dc2644a4f72b445453d1b4cc0ee35cb11a23c44188f12a1622f8752662b455c6b9452bd2104b90720658895099344a08ad1ea35c2c4870b13dc21c544b12ae17cf1164254a502c4ad4a44384f0be20c4787d0b23d44a8a543c4848d8f71169088da8620e5a8832ca5056119d4344c9331ca4b446d5123e0714f50f0658e20f4b108f2d2928908b127a9888510f09146d4508f40c085434d712943c818b123e5148d982020a423bc8191f1064c45f29e23c35c7715e294a484f12e0f24c8868cb4947b8ca09e104ad1e2548418d70ee4844089718a4a43e85f0af2645284108f18252ca494126e35c3e85b0be25c909070f27b9251251ee488204208612b44c89e2062648704895a878a092d26e5949e92115a3047b91f2a509)
(br 101
(k 8 36 0x12e3047891a29ea18469d2244758a52d22929aa3655c3c468a3e35c5a494a6e2be609152a23944291a2548d86511e1dc4387312e0e40b2468873c48f9312ae1b421c3e8d71020f42a87712a1cc459431621b47108d24425d7916d1d655c589790da22c4895f3443442c4c112e448599d21d2528b50e94d5131211ee86894a0e2a226a8d8a70514dc7b871053a6a8f8245435547488512e41c999321228483b889a6e2524957721204aa183f26609144cb298746c5a5070abaee2f82791e20e4b8c791b29c8f85049126a18f4849a94b44c9685aa525244cc4889746c8391f09712123c3294a2ca849ee2621bca58372ae50c5dca720e4dc2d48f24a4b44c5332823c48f96223e3ac46d093a4a90891621164248d8972a48a846d212445448da1a0e241c4884f22a2543108915c3947313309e15274913214c5)
(br 93
(k 9 24 0x3a9292124947489510d1290379de3c8c51d29b81e51518a5451316a2b4571331511122a5130a94a46289b9de0c10e255c5718a2251503caaea18494792524258723e5789aace2caa291b01d95204f0ad154835145ac56840a36a8aee56a8a1f4688b116a3ac630ad5b420c1bc1943b5143f0548e22f84a54557c4a93507914527a549151214248f8898be6283889518a244350c51ea0714a48926a0829894515e2945a8912ea454a688f9e22541a9090f418a748791524284a46d0aa1452e23d48d95f32e548a29d21d8952123448f21c4a43c8c511e5244695121a20459ca8887841aca789250ca0a520ce926e236628544b292520c6291b20447855d5126e869520f2434af8c507a53cb300f4c51ea47cab9372a43bcbaa1a23c2a4ad11a1cc8922a18a514b688f1025444688791f10223c328eb26e494a90911e259a120711e4d10f12124a84cca926a4dc1a94d25a254318791a25a8484792a255c1a8ad2ce17c448710e621c748a921e5885883e8f23ac234af966424748a7952608ee1e20a29d28da6a2246080a656a36204a903b08d1525785710e1985a94f292478449351d40fc9488117c1529e8b112a2cc3c8b513d4d44a54b2d2252788afa92a88949354341bc2b9354dc44c5849e9491e2a88b5454294a88a910e22c2f8c605f2524d51316615ec98752a22b4548a51222d4ef0a91d24d4a88b52d252494a3e15f1229ba127b8878369022265687318253c2a53712d1542a48d10f0f5484b126a25a514ef1212526285692a0f24dc7581329e3bcaf12126a18ca68ef28a64cb596929e524f71412521e44a854a6e4d50d1211d69882c50f2429983890d294d7)
(br 89
(k 8 26 0x2bc4f5593dc488770e51ca2b8972a243c42879097434328810790fa78a5215e34414c7916422cf512228a0f243c5309ebc8488d113d1e5090c12548d1295a42da298c10795641e96912a164b10388f24345a94515a34492a6a1823ac578a51372441e8952825141c9092623454914507887a9a8952e2214538c12124c826e8791b1ca468899ee424e902a8ae2048d831090a120f27492e1d25390d3143c4212489ee53c758a7a1e4cc0f5130ac9224cc9294f292a28cea620f22122988121e0a64b9d21e210a4c93127a2048792a132214b50f72c4ef)
(br 87
(k 9 22 0x24228a748a8890a6a2a28f8912661d28d88b21a1d24a50708f344418bc8a891215c4c9311d22446888f1064947911b12c3b0fa1bc5688321a23c4c8d10f12447590e35c1e4988439a281820d132662a28191b1163a483937304712120c13dc2a88512a0ae14cc11d24dcf714529c839330a2278309e25b422a728928265885687d22c04c224c11d23883a8590e21cc6b8f22124347b87940c48478a6a121424912342be9b97b2ca244a295113748499899825d333dca184f01f90a6097326a5150d1334c42663c93140c588a19d211e4384f5212820f70ec595674a459d5f1624c416c2146526220ca716d14e4d4279452e29981b52921c478838ad03b11e22cf70cc21d251b31eea88485334351b15526e4c4869e21ee2243dc650f71c49281d9624344a4a891e12e2f8a7906898ce92526a4dc9486520e1bcd9969043a2649484a8a11ea58911164cc81a3e5481c51b12133a8d9914a50722a544b28548a215c8f95714e4cc4a4d719f4dc35c7317320e40c40d9f14f46c8f92526658821d1b2444a48489129a40c9a89526629d0d1090d70269082ba36112a29030591cc5490d25cc50d122661cb389e9290f28486892e1527b88991b1c44889486cd292d28d9621526b90d09491512ac989716a59cafa6e2f2565351511223a83ad291ee5843dc53a7a1eeab85f26a22a9b91f1224345a9e2122282a29691622d49a8eb40c162949592062d4729451ae6fc9e8950ea544aba661622145689111b26e9e94114544c5aa4a10e5a44f51f24a1a2ab93314e35c9ba6210e494ab84ba6639425d672124dc44c78a3e252c388992a0533dc5f3a4ef)
(k 8 28 0x7b898882548c503dd134a44a50f1825d4929031214cc9b8ad26a2269896218a30456a122624cc9a93720e2250d0908eb2965049298a18a548ef26a4c43e88521c12d242948ca528428778f210a254f103290a2b4ac93d1549893724a484314e90ef2c412e749161ea1d25891a1313c462a1a1de2b47487b11e21caf8852240963e8971ea1cc7787b9ae133264790993141955f10e23c630f124225441ce94d45249288911e4a4a28852d41e4868b513d1ccc127a57d1b03a0cc4586515f524989252de55c9b98b06e0f221c929352ea5647ba1a1166b86b8be23655c6b8991824b49b93321a6cd0f10f0be21c77b1e21a46cbba8610e2ae84a3e11b21c434eb41c314998f70b61ec7a8eb10947c8da065494e244388d1))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x802200c000000000000000000000000000, 0x40d50b0000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x202000c000400000000000000000000000, 0x4d20b0490000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x202000c000000000000000000000000000, 0x4d20b0490410000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x2000c000000000000000000000000000, 0x24d20b0490000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, true), (135, true), (134, false), (122, false), (120, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, false), (106, false), (103, false), (100, false), (133, true), (94, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, false), (106, false), (103, false), (100, false), (133, true), (94, false), (88, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, false), (106, false), (103, false), (100, false), (133, false)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2.result
