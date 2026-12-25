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

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2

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
    ClosedState 0 238 (0x20010040014000000000000000000000000000, 0x8008671b5028000200000000000000000000000) ∧
    ClosedState 0 238 (0x10040014000000000000000000000000000, 0x8208251b5028000000000000000000000000000) ∧
    ClosedState 0 238 (0x200040014000000000000000000000000000, 0x58bd0b1028000000000000000000000000000) :=
  ⟨(br 83
(br 148
(br 121
(k 7 19 0x2de27ccc8524b2a661168b88b8fe5bcc2982266a883f88b61c2d452c8b13a03ca9648cb494317e60a2e1d63396f1b6a782fc32521186738cb1d618c3b8429b62629193d0855bcaf0bf22e4f4b385f88552cb7a8e0af484b297310e36c9e9ae2861a4a493e1bc3f8a11ae8b8af0ee10e4593b262116a394d1432ae4c4b3947246534458af1b69e92134c53ca3)
(k 9 31 0x1a6a498126a4c455d5f32213e9d9330a12ce66819cd35343e85092619a6584f97e25ec194f2b652c918b086aada6146596d5cc648c31663544289519a4d4ab963574ad86b8d34cc50d910999b658cab88d13ebe9692461b657cc296926a56c36d3960425e408ad2922554b0c316635c5f92319652d4f18216317e69891ace87a2e0d345c5f92313a334a593b22c334b298b30653c9194b17e25e2fca58cd24663a7e266a381cc618b910654412a6193a8789f09a98245842a7e21e579210c12cc43d8516a01cd9543c950fe22c30c9334a2cc6085ab0a20d2312f0ea0646586116e1a4468b91ae20c2c89f11224c5f87710a43cd50c313a4d9ce0c3254428cd17e2d46a94b10e1a69786aa46518ab09f28e48c5749f89f14352450d5f16336c36d4f31c5187b09d1aa19c498cb0f621c518db19a3825088d18256cc31314cc05b36c9f09f1b6358a362c3044f96e16a079584a488b1464a8c114a4c4b28fa2bace85796616a0d2668b198e354284cb11a30c5c83f86f0c25b4a786d8fa4e85095e304524a5866a9e36cb314b0c8b16b18db2542049a88b26633aa48950b31725bcc115e4e437b06296a38a58d330a604b695d16a5fc4a95b1822bc9ca7a8b84f94f15e22cbf931286484668bf1464186099509f06524c26a3c8e614c9196a182ce89a9950aea182496629e4d48107f0f2b284a8cd32c16a1acc10f26443d93d0ae1dc5f89b0c122c1e4cb184579390b50792fcb68af2141f4891471644188d14b27427e669420fa60c2c885322c285f86b2e43340ae4a8816546098514b2744198614b574224953540cd6549515d3552139ceb))
(br 153
(k 9 25 0x275351b61ce5bc6a8c145c5fd270d5254c1873a9e33490849d7d36c13a664ce8c145d6f0e72bceb0829b652cd30e751c9f873a0627e558939e61e66b87997e20a87a920619b632cc58d115a1cc5a8cd45c58cb70d13ccc086aa9e1aa8787394d4c42d4d717e1e6535270e72ac06743c528770fa2d49d1ce81a7217d2746b90f1ce2944a85984589392224ecc9d6184174c10db53ca892110531e1846192139ca38a316140c34cd71054fc52d0f1562c279a924084152719a52c9696d0ea24c9f8e727a36c5b857cb0a4e39cf31652cc5f8a51ae648b28d732a2945a86f15e34c5f857cf32e630c6083b93a63cbe89313658c96a2e1ae8184fa1e48434d0511735435c6a9662065953f0b304fa2ea597f29a4b4578a493d2ae284458af17e828a48bf63c7995f29e50c594b0a8e17e4486aa424c4a88c1a7e7589a9930320ac559612ba3ccd29951055945a8a8a4213c528399aa3026188284f1861e54b0a5a066483b8b54e413e5a97e1aa4290f39cb9)
(br 135
(k 0 0 0x0)
(br 190
(k 0 0 0x0)
(br 163
(k 9 31 0x24e1211aeb793d2ce1dc2d2a596712a8b86b916242bf94f1272bcf314f18449d9b14b5dc34cbf0d327c4f52308b39c9f8d513d31c082aee59498983524c710e6245096727a28c31d4b0692dc624499051463cc438ad16e45cda9690fa44820d21024a42b49892ce2d45193d29604931c44b16292224b714912a30cb896920a8b9aa2ce414c48a32a224422e5b912b089e8b72ced38b2863863a0a45c6905628c249516642ba2d420c893546594b39c28415c938a31e624e6184e96e45d690c169c53d8b1ce3c812c1993e5f852863982344438ad16e18e9384f97e39c5193210510a30cb282d90549c4d0933445954b0990c349c9d06198ea783c95d4f45749a93d45c28c22d2722450c5faa209e739727581fcc311629a3c85b24645ccd14b27e19c639232ac978524cd89512660cae93f554b29515bc5a98933269d872d24b413a595272c24fca30b098620a6bae62c26985cace48c4184e9ce0af5844c8c11a232d3d29633410e5c84e98697832c988c15245286f1e6734458b536e34c4189925e2e4ab0249420a58b66649f15c26d2f2ca376a196708a0ae4e8ae8d60ae352a48b228690832c5735c32c4d92d29660ca78a324613e908ea08915c4e9923320ae6489d6d450c6bac213229eb58fe13e16f2844e97f1d626c19cc309f2e41bcd115c15c4f99210a13e2b9ae32a3fb420b21055a49f2e652c2f8ab192264b387f25e2d44154f2465282d85bc829263ad870a64c4ab97307e67c6994b19626c3f8ab6dc28c8294f49c52c9e94f24228c6cd2f0fe418498c32622644485916f35c0f9231720ae30cc924e20caf31d03)
(k 9 26 0x1491ce186609729f8991635244589d0fe15e619ce34c668cb40c39d5f0b52dc518608c33ac40c73a723441d64f8952fc1ce608a312a344668d31963ccaf8ab2de9182d427cb913a2c2919a939cca9491a25acc993b1565bc618a31a635cd50b92fe224a182e53f55c2ba9f89f4e448c2bb8612361c5794a13e458c597e1ec4c96b1564ecc704e4aa95d2de4ec1ec619722e6a498e50cc78304b939d031aa56c5b8bf1ae9780f8e73244fc4e8cd246264648ab25e6d89c8d5092224738598d335457c7f1824b440857912122b08308509124e9d64bcc78bf0d539d8b0255392e259cad9d6274790c72644e4f31920d30d32bc648c318e1666087f17e4bd8b059982739432e43cc638b78911aa4bcb59a659c3ac8b3261d6969431920c94e4489b61e660856ceb18455c5556f048a9250caa8d14e49d09d171554a18b3292244304d5192174ad98f1162fd4b13915d296759ce33577055cb92de798d51b631c1663c9d618415e31c3255525ac4943172448cd6542742748288731e264579723245f8698b931c2e5430b939d810b91b6524308c94ec2c22c22e56f34cad92d35d17))))))
(br 148
(br 73
(k 9 27 0x55c11628cd713f2ee55c90a662ba3e8cd1432d455c7b16546cf30f332c4e822d3f34c32cc72be26227a508850a168cce8afaca4d4ca94f1b6484eb09f89fb2a638a50fa16a799572664d54b0c298e2bd231b6578a51922e4c98a116e27c5b4bb8b914a1fc4f8d734c6097b2de27235d3d0db46c27c6d96f52c46d4f14b05b34c8b0c12366589e8c31725243e8a10d352c9d06b93d604a497f29e5bc8d97b16e55c508cb2966388d8db11634c4387d1962dc509531866046399a2be6042b4d72665dca988d0fa2dc4fac60b733452c2dccd10a20cc305c966608a5996142698ce8a4942638af8de07f2dc871232bc2bcdb3ad170a117e4e4329b10ea2143086f15e614b28c18c115e6b85096a19663829a618ad0ad0e44494657cab85b10e26c3791715e3049508706692a2745696f19657c26d9b0c29895b17e6749998702a95a2fc2b49506f2bc609ae1826251710a6d898a961b62e42b95722e20c4f8770ca26c428c916a334988a513a52c5f8cb1f50f13114216335d0f2426a814235d3d1663ccb987d26658c62d471472ae91875a9eae86b9216042ba5789f45c27eb2a7227e4289fad227ebe82cc5096d22eae9d30e6674a193129e1f4c091b1ae4d499885156af8908c09864cc8bb2215e46c46cf31962ac1c44595a18e6485b8cb0e22245c9aa03992a798ae9662acc12fc87830c45ccb1aa4e861982172638ab04f0be22cb318b21431c8b93618246c6a97e0d49d62849f18650c6a88b17e2b4918f315646c3cc618c753c3f90f09f0c75249b2d54b06d13e214254428b71e4458569021020c83a84fa6221e4d8ad10204455835a92284b511a0f2608525a50f318b3acc09c10ea32a3c88da86235610a11041ac50b522c2da8a190a16cb683ab3a348a4a4213e284c9334e7)
(br 68
(k 9 29 0x1964594f09787d17e378b72a61cc4e89f89f13a294508c722ceb0cb35c1823e8eb15e6d836cd715a2e4a399515e31c4bceb28c4bc6095614f36d6b1a609a8852bc3f9471423ad4f0c22745187d1a65cc73873296798578a11b66488d0f6694a58cb15e519212ee39c5f8b911655c39cab1650af39cf309f09f39c9d0db17e699470f316539d951772ba58d3f10f17e34c8510f2942fc4a9d69983e9331962fcb390f10f34c28cd70cb5acd50eb16339ca58738d5574878ab1a627e6da461472a64f55d1ce3cc6d9b1063a6a6486995a1695749513327421e4bcd3184a48b198130442834d5d10a236a38a49b64f4a197b08539c79b0a2ba4f4324a13ac294524d329e25e75852aba1d64f90f12f39c574a393d35c5749e9961e62b46b94311a39c658c2c986b8ae9d66dcd506d95e1e64e9571d62d25087593e1ae8789e98e28e998ae9494bc1b64e8eb1f56f07586b2dc6d8759a62fc878e71631822e4c752d17)
(k 9 27 0xb792f2721335b4b594f18627c45cc72964e42bd8117d22e22e19c60aca4c45191b10627da50b52ac2552306196a1c1204c72461543a9d515e0f26c4c49693025f43a8d68d24a843d6d12acc9216541f4c90b71462789f0fa254648c115e56c158b29511848dade15ec0826d1752c9c8ab4d4db08b9864fc609661312ca2ca204b38c11f4308952ee878c7246484459962ce528d528e098ade45cc72661fc284979431b61ec4d8cb2c6604d89a329e16620c6d8871361fc50a2e0c29f8de8d31cd4b10a28c4f49781ac9f25e32c9997f52c32c97a9e2964bc4594f2a25349093351c5953f035a9663831d4b4c44d4c92dc2546d9212bceb16714f16127cc68db52cbb9392da2fe27d3d039942579e60e630c6394729e43c6a93f10f4e430c31cb310e0c71a4ad9360d6799471560d25686397227c2ee3598209b4d44f99207930c4591718e2cccb0a494f594d552c26abb963302296c994f2ca4e54d0b2a72b6852cc31922ac594c74bc165204c31aa45c5b52f15a3245c90a0c328e16a9f91752c3ad5f25e2bc6a96d2729e802153591654b68c931a4e4a493d484e7)))
(br 180
(k 0 0 0x0)
(br 78
(k 9 28 0x1b618652cf30b9584584cb1a23540cb9b6bea9257ca98a4a96272b6834d492dc1869c9e6332b08a9a5a8b86994924252d4704d5171e6654a892d29a594c88c136c5294b1564845188318620a6596d324664759492424e54f0988ee2dc52426214d491f442848942196344d28912b64d4b296d2a69c95114f2a6b386091224e15eb3917324db15316ec185ba9620a5ca1e2ae1b65449094729e4c54946c9f865851c82887ace579863ad03090890a0a9c88782649f52cab94727e53c418770d5485492c20939865995f27243c3f9171a927c4296d14a58457972296172829122424b4a695129662c8d88112a2244c9912c235479121324e701723988927c978a115e185171461723c830a8e13958cb696516d524a18b7aae18e5bc698570be4f8b19d61dc4e4b50b526a254688d5242525470775844593340c112a399615e32c6984cc9f26a304699727983028198e50c988f346c27c638ab2721ccc90d627c798c12ae46c0be359a611c978cb1362bc524b3276285170f31bc1fc8b06b13c604992620f328e2bc6b2ae1bc4d89925e6184aa721d65a96e24607735e4ec759331865fcb38b7182b7864b0246c599430b71851729627cdb1032925dc3085ca963249c8a48891925b9612361d652cdb19622c998f34fc6a4599030f2725712a65c96b2c6584509b734a2a29a88112a1bc45861052ceb1865ac50b165449089912158cbba9216531d390c715f52d170c13165dc5b86129645c449aa2ee4cca49962964d4978a515e1dc3acc73241fc1174e46b09e22cc70c2204484890b926430d8f19622e22e4f9922558139d3d)
(k 8 22 0x5a9721825b84099a22c204d30de50c6742fcb2aee8786189517e1944d8a522e22e699ae2c643ca995e15317258c45a2e5acaf9432621fc57aae0b935d4f0b951c204cb0be8c92de8b94f19a36c9094725a52c4a8b53cc14a798bf262484b796312a32c6d8b3316414668eb4fc27a524a395316a58c96a2e53c3b8b7146284658b906995e5fc3b8cd3ac87a361ae558699493543246194d16651cab851cb91865f52120a52c668b51d62ad0306093e5c88b3cc2bd0321e1828d8810389326185f89f5842ac4f8fa17e9c8a1057a066b887aa615e6a81e46086f142294284b52e4488611562a29c8c316e2fcb313532c40c484b9324172408b28f24e45b89c8af24222cce8950f6166a486b16e6a8890b332c524cc8c358427ea4a3620a46c990b914a649d618b46c5589c8fa6443894f1394c4a19610f206b46cc9334e7))))),
(br 158
(br 139
(br 107
(k 9 28 0xb914a40c4a9a72de54c27e0ea65921336644b798126a69860a361264a82a644ae650c658c316636cc70b9926284b68950d346c5994361c24ca989b18636c7f0892ba57a520af266499ce0568ca061614b095916656ca54a52d2ea354829550a52764ed6f1554852d18b2ccae833a6a3169c87f25e18e6d87328657c36c81a7e2926a8579e626a458458399aa998aa92d5842bd291610b2b26234c095525ea189d92d40c30cf31394ccd30db2068294e06195f25e5ac498b32863cc4d88b1a64cca73042bd6123654c910578c14ec5cca713e51cc382ee82af22e53514214269863ab225eaf862cd34cc2356108917214e579aa2367389faaa4e414331c9d91235a5c8c30a7244998d30da1826a8e74843049a844a364ccb09592551501ec4f8872e4a70ea56c5844f818a5a6144a8915645b89c9592be21cbd95b0ea4789c9033540b9554ac92d29da91036242e44bc4952414e3d8752be3483487926c4541165ca424b4f30b930c3cd291492724a4bd8912666d8acb0e54c8d8992d40b913214c5b8e722d332521225e46484f2da604b78b711223c528e746caa8286578891666a9592de2b4bd8b78f616ab08968d60af4b4ac8991025d4c59494ec5cd1b40c2526a9962064989493615d46c8a93911e554db12f414cf0b910357cb696b0b954cb78908ea414508b705ca42d48aea5e56c485490ae915172af90530ec48a495b2a6584c39472866051b0694cd8c730ecb9812a651cc595b26aae8b32fe5546794f2f66a490a760a54853909106d2252d15d5640ea1249c88d294408b526a50caea522be172bc9392b25848d85b29299861c408b932e5bc5086b4cc9095512d53c20461d491d44cd5f15b32c4cd2f13950c5bd2939cbb)
(br 117
(br 101
(k 9 30 0x1211152661c45b88f3cc6186508e46c38857266bc8810823c93a08c12a59cc991b5e499949344564490d51229c84e88f24c255290af16e4482f21488923ca510308f30c1d4b733429c3c92125a14e4493336a54c8d92930413e4e4472b462c48d292424ecac91525a4cc9c9762aa27c29230c4fade2949a91e0734549f9a24b45b5610b746c9989aa526482545793b25a4849a9492741c8cd11b24c408638af236334409a22ea4689d8af2942ee3495a1672744905b853274c9034caf274bf84f23631c408d50be1bc479122be23c9f86f14ead8b395904facebc86d12220c16f48c9d1aa4e4488d332e57a2a16e5fd2905f0952dc29c29c9d27c9c85b91616e1c88306926a5683389211e27c890ad34413e5b88f2942dcd30a715a51c8d84f07a344af0af1164a4c90a7192294e70a712626a5b98e23656c999530be31cb994b1ce22c6689311a5fc5ba2ac5813e8193a2941989996e56c568c595e48c6693b14b2aa57c9c93b246cf86f2ec6b04f8f229422ca735223c6384929e62427cc904384aaf25391513a2b42dc890923252304f9929d8999764b4408e489152413929c95092204448bb1925252928429ea59811834fc9d92d12d564ae8a9a6634c489492721293cc9c97f29c1e4d509d5544e4b09591394cd1509a8f26391b15a11b454c918b26a32427d292ecb3)
(br 89
(k 8 25 0x910e652cc30925541e4d11b6294408b71824e85915a1849c84f97518255c9d9a712a2bca702494e2546089d35452cac939159124751332bea485b87f3248d85c85c97f25ed4890a92204c482e4969892ecd5099a92a98c48f213a61d1b12d2fe52c64a522fe2e4aaab2ad88d8c92523cd3f1931550de244568c32a62dc79b0624c5392906f25254c568815accd85ca7656c4854b09da5e0b754cd193b2b640cc989d48494b4e2beac86952918e5d49c9212b6324569571226d4a9a7e1aa242529650f230cba9591b62b52d064a6a4e5050f346d4f0c90972742ae4eaa640c9d86092952c55c96b3e2fe27caca2a13a554d511531c4b48aa7225231d1b024c3ab3e56c792722924e57f1922b48da662525844cd8b4fc62c4fd4b2764ccbf899b4e2043046689527c3549d04a8f25d4458972922d455449584ad89088b2ea1843f8972b24e4969e627e3345a89d2b60f26097f4a45e49129d73)
(k 9 25 0xa116aaa97113e5d4669792ec304554c308d354638db20a2545a95e1e44593f0918d2a5a5d8792e622c9fafe2ea4b4f309317664864a3659c2ae828790d10f2aa8aa92a2524f9211035b42543a8830971e4a49291ec3246d8ca1b67989a97613e4893a1061765c85795313a27c6194b2e6648f32b24e515022c9d3242ec479aa3aa6885b87b2726383a92312abc8cd0d516eb391b16e1bc5c8b52b26ac9c8d5b3618e4ba9e8a84089d0da574a488719a5084e9151ac1766392d27e1acb09672a6a58968b74cc2b6979231764cd0514b1e64f85c91b0af2749f97f0cd2ec3586f13e4cc930c915531c5a91b10222a4f8a50bb2e4568cd0d659ce709d15b324db0b51aa29ea58731060fe91891af22552908f1122b61b65093a1824f823cb71ac998e72aa16eb389122ab98d326c2e45248f08f27e9485caae25a9d857a6613a4a4a118b1e41a2304bb2242dc47ab224213512e22caf9235c45c58b3361825d91e51c799570cd4e45ad2912313f2bebc93527655c9c9052bc524bcaea20648c8289d2ae4fca58ba97611e9c8b8a6a4ecc70aea46244a11290d1594aca5aa782845b88b53c249b50b7624398bc831d212e4699576a42dc4f8d310e55c618a13549d85ca5a2be9c9592c2aa84f85545c5213045c8baa6a1ce55dab5bcaf89715e1dc459390b71491126097508927430c873541aa90a5a1865e41e491584354b50c30ae6acba88196a6885d4b09866d82dcd529252c2e46a96b62c27d612ae4ec578f334c484cd59ca7)))
(br 121
(k 9 28 0x8a912819a12d6644a48a513e2cc5f8530f613aad8c30fe5c43125255f54c40ca48d35cc5bc658bf14723d391534b44cc9c9495941864e92a0fe0fe56ca512a948a4ac22ca3441d55534a6449c8a72e65e4b38c2a4650c69496aae2ca5c8a9aba25a59d3309189d39d1505cb12614a1abeac82552914a4545c97929252cb7a3614b0c134c378c92422949c88f4a42ed2d0d3584ba8a997f22c8a89c89940c29c609721974a47f1350bb5ec9195e1a62522ed4b2062bd9317317212a4d42c8af322554c12ea54d570b515e324669731023044a4d308f2e56f12d14b2e53308f1361bcd78d326655ccf84a88b1a65ac9994e0cb40c459931a64cccf89f1ac11eb7a46121252478992665858f0951724a49a8d326655c485232bc19639c8f0cb27c11e6595e2b64d95721c1364786f2ae34c1aae62964ccab96736c02295eb799f2fe34c9999613e5d8351863445a8c11322e41108f2462bca5a8615529c7f14b1725993a0892fc11e63d892aead8c3372694c897f05297e2ecbf9ce54ccd8949351ce275730bb5bc294ada5a8db0209d2bc57ccb12d52c4f97f2ae1969993f1822fca4869824ab65c861a7209e585671615cc584b3133296a1852c458bb2aec5823cbb1862e55b2e62bea18b312a4fd210c92f222a9996f0c925a5d8aaab256ca48b3a722f6a1aa604ba965bc951766145298b07f34c9f86d0a52bc56ca59594b4a486054b2925bc57836a5ab2a5213a166ad8bb1a60bb2cc739532bd1b5dc11a8d85c9824d4b29750579231a23045bade1a23f88b17e17e8d85c976334abaf231227e13a8d86f2bcbd95714e172a58ba96e5cc738c3324af92d15d1723445f8b709d4b45994311655d5914b52430c5f85f8fe0fe4f8c19ce294c288d96a1265accf859286284c995e08752ca70c12465d8c2a5a948c28d11854a5530cd39e57c4b49d4e54f)
(br 115
(k 9 25 0x1d4c7252649022e49799f0e64a46397b2de52c52d4f0af62c4d9432ec668649420a1a966491e22a4a56709f8d52bd3319e5987f14e15e9785da522464985997e23c4d87725a5ecb797f29e9c8204a986729e26c479431662843097b2b4638bb133176458458c72862b450992618bc864a861dc31c8f1860bf50cad049284274b6ace17eb994946c0c752c3d8ad2b25ec508a70b52e46a96115e2ce28440ade9183fa7261cab92f26aaa8ac96d2ee284568af1922ec6697b1164f8266a9a722a6608948c12b42849499215a3056f0aaa966a84a4bf31c2cc608c71393344fd3319e5bd231432ce23c5f8a118e3351b15314f2f29193309d2523254309f29e508c38c918e274b32eccb0b92da09197659859a2a16c2e48f18633c25a479391ec62c9c92d2e64fcd3ad6272a5826cb929d4f2c246c284608b937e26c8d95313931c284bb132a18d4ab20a49765991613229ccd08919a50c5c94926aad85bccf05aa72224d50a73048d8cd59c14e608c325e4d467933236584599392b503)
(br 109
(k 9 36 0x9710322464955142524b29035bc25d3f2e62de21cc329624ccb11550c3792f0fe22c9d0af304668d30932c25d84e8cb20c23c32d232e61fc4c9652661946996125e5b8b503a99211e6492325e19c999792aa5d8349861041243528609268830c8f1842bc9915f11c9d05d9922e8950a48d12742e9333621ec19248ac222c9689912a5089f93329611e61a7218632c9693f2b216468883132254b709c95e6686690312e08730c0d630d6f3249d08e164418ca10e1865784ec892725d84b99a5cc6596128622cad0b79a25a84c9a65384b4bb0bb584698af1612dc5a92f33c15f5bd332963981228aade16a2b415a479551862bc4bd3925a1921a4618b748c2b5031a6b7847286564554892744c9360992b45a8cd182164a788f08f2c25d8a128640830c912cc2ecbf15b0bb2d4918bc982224328a12721434e4951734d42ec2ec60a9e17c398b71266cc4389b186634d289552c53cc94a426c20a64850cc90f6584408952b264d711234e49492d14b10664cb58fe4bca70a72fc5c420c53a864b43f92f0b24143588119a2fcbb0578670965844489b29230c9d40c454c113914326cc488a97e0d2359a91025bcb094914e4a4b503393a06a1acc89612d450c8f13933425e6488916460ae613a5b85b4c5a725089c89a9762fc5a92916e414b79615fc2ec5c54b15550d3b1212524544093b17e524538cd1126598e09133c12e4e83297933c99106124449151052465d856ace1735258d1791a22dc8a9671825f85b49d19e2cc8a99619e2eca5a521654a5810bb24232c244b35dc2ea17ebf97632cb3b1209d2bca592925e194a78cf11216632ca7a0a31c418a10bba0a5d8ba8c0a0a5f8c293b19e4bcad3251b)
(k 9 25 0x539364e95b0961ecb08d52a61dc4991b116122608b5025cb956ca49761222ec9c99b29214eb39872bc15e8d959172354b314f17629e2ecb9116284a98b3236568c58b096629e4d93e12d4e44e49aa8646c5d8aa97360461829648c3daf22cad4aaa2e2c48aaaf65645552f0a74b4a4847a8e2f6bf8285752924b4bb14714748d1b0a9a5a9ca9e63829c5c8ac8670b661d6f29217c639864bc5bc5d8af091aaa52cb791b2924bc3d98e54c5549706759d4f1592cc2cc6f15512e4f9434ec4b416c12d59d3b0b95549796b14b5e56f29c9c9a707958431c4b1750b64fc498d609d2765c8c729e2425793f2b63354304e92d5842c8af18645823cb915e4eca48c70ee224619aa28e18656a3611e30e9d8cd20a4b4bb2546885d2b65645c92f0de6d46187b0b92042e56114f2864ec9f1052ec1e427c9516427c6a8c58bb0d653d3915e31c9694a06b2e44a9321891e4918bb244668ad0912922ed1b2cccf15513555ca589f15e2c2a38992da28e9195927e4bc4bd6f0abade24c5d82bd673544c94918e286c589f4ec5645b4c0b724e5530b32924ed1b34c16d2a631c8909130c468bb352204678b348c9c8b88814b428e9c95b2866444f9710a113a999a917922a5c54f35414e608ad11532a6a453c891795545693a13a678bb08922c4089c9aa2da5544919a9096102ce4e95e919392ba15e608970c31ac4f943166594398aaa5a13a5288a9bf31c66ab22b25c45093f28e176af8c2a72a48b98972be18eaa8af8b3182488ad1762aaa38bcb529a829ea395e454608ad25a2ccb28bb2924d51b04e8a718222c8f05393a358274af20c1a43448926a46c969711d41accf022c9d22434d8b046294a18d12ec2aa6889514a304bc86a17633c4715330c598cd604cb))))))
(br 129
(br 115
(k 9 30 0x1512ecb793933c3691b13a4184e4bb1bcd496712a28427cb515616a53ccd3120de2648d88f13a59c5a8ab352624c10eb0bb1424c44a8c129642c528ab1722d543236638528bb266266559891841ecc3061a9e1bc448799721431d44c95e1fc558ad0c316a5d88a99a4d852c9b5244fc619160b953c48d592ce57cab93927e42c6251b2664d4a4ab62be23c2ecaf0c1264678c598e22c1ecc32923585d8a78bb4544f8cf0f62ac859332363b85c89f16a2ac59c730b928c53c5f0a32467987f15908f2e420c9f0c150c2645f14f3cc9d12e22c3ac4e8ea1723ccb58731362744595e0ad26ab78a312e2bc4a8792b25e4c314205cb16619432ec30c27cb51422ed6107908f564cd12f5249c94e0d54e40ead396102054f354792d407953cb92c22980752d4c727ed38c217231c590c716a5855914b14f4bcaca9207926617cb38f32aa2b4298b953c5a9821764e4508ad13a2aca493125a0b2da91625e4c85c94e0ce618414174b52e4bc8450cf2ec5289508d2744b4829321d4308a111616a16aa78999166a827c4188b2664c956083264c71862b44bd4962cb30b794e14a9f89526a186909492722a64c42e52d4cc6788591e0f2255610bb1735244b4891328d850a2a1664cc9a9a91764e4b593f2da1474854922a5645652d11a2e4509aa0b19471e49faf2284d49332aa4d44084925a2ce29c9887f13e2662f8539425c8538b95642044793524246d1518714e62cc09652a6104288611824541c95f2661a4248a12aa4b49a8813523a8bb11b5244cd392d4d7)
(br 107
(k 8 30 0x2661e44ccb90a9af242d4f26a224538db18e3cccd98109f0afa726aa8e09f57c4990b1e634ccdb160bb604de9512b65bcb395f54ca6a8632ab68c306a8cb1b656d5f31a684e498127230cc589cae2534cda669086a9336a45cd890a7a8ea486086aa9eac899ac226414323c9994f5cc5bcb917354c9c8c735262531017553cc58ad1125b4ae96f484ab9721845c5530b5524638638deaf9591864c45385cac22653b0b90a1ade2c25c9392a698a0a1712625bd7329a6a4a48871e6454b2879a6a30c9d94746c2ca0c57124217229c6395528654c6a8b5262a78909862e24c853b822ca54d391516b41946d1534ccaca5a25a2eac49a9306534b28892be26c5845c52d266ac8ac996262bc8b9a9e2666a8db08f62c225350c4a628d9392a65253f)
(br 103
(k 9 34 0x13e564a88490b25953f19a2945a90b1062b41a4891322ec264ab0b1931584b29660792e6ac8894b430d39159132ad8568b7a8e1ec4f95117620cb90b355c554ada6a48456465a662ce9d89d98e26605c5614fc5792d27cb78831762b4639674c49c93b0f64854303ca4607748cc30b22044f8a51122ec438970cb56c6391517212a4b4b326a2865a8a1a42122859330b355c9d9aa2c64fca18b318b4e442d1518e1729a9570d548466d3b14326499abe5242da58d793165cd1b04e56710e27c478db31c9997b09d16a1d4488cd15e28c4e49986385596a42c478ad146334489490ab2922e49d59c20a4e8750f23342acc713e28c57b3616cb31332722e4578875ec554db04e95620d6f62c36c7b1932ec1e42de3c96758ca8947133244e48cb85db4e25ca39333865455950c50cab94725a5545ac9cac60dc998a4ada16ab78c38a66a4a88c335405caaa5945695f2a2c589159ca392d1aa50ce496f0a76a444b6a2de2dea195731225ca4a760f28da5e1861860c71a4a38b65384b1492ec30d3f08936c9c93303398e36c4eca725a5ac48a5e12d2aa9d93315e0ce6184b10e57c36d2f0b91dc4b9471764f85e49896f31c968ad27252cdf8438bb2e54308f14e458b189f1ec17227c9d8a327ec588b25a56c3d96625e3166d95b27eb28539672ae8585789f28e50ccb0b1a5e554c98490d256c3d86f116624a48891964ec58d2312f5fc48d6f0cb51c48c9789512232db51514e42aa908a598b5e4c09511124ec6595950c9f85d93935228c6587513a24444868947564c4a5a047a42454b91961bc44a6a16625e9c9672de2ecb8a666a85c8b51492b4578992fe21c5c45ed2f29abc848b162922e65c966296ab93146d4f)
(k 9 35 0xeb04e9d68a9492d4379b53162ac8d96f172334608598fe2865d8a7a661663349905d92e1cc8d9472de34c5593330c50cc596f36c59c5c89191e5249c8a516653c8294e13a1d45d93b37e0712ec5c86a8a50f22545789b14668c5c87b4e45444e4bb2763046103fa72df88a9a92fe36ca4b5611b1bc6a8871822545785094636c338631363b8172a89761849d8cd16a59c608af12a1e4c309182c9665fcbb37e554d58db15c1b69c932a783f9b534e3584b89c9422e46089514f1724e8af1561e4df8992ce13a3f906176448619390f21244b88913215c4193e5bc186c59a719a2545a9af0d66ac9b12e34c51ace23c5097f14a1bc264274832ac2d87b09d15920c5a8cd2926d84c539336224ae83da4629eb9b6a0ea2c8c58c2a5a4f8565554ec48cd78c493b2a2555851364c49697627627230d8b29e2ec3d9665386696742c55410c27d0b0acae653ac6724184bb0c12aa8a85daf630ea8832a5aa18759bb2764e4979552f606f18612c69a464bc4e4ab2ca5ec7596b59c299530b1a9e554bd95326a5e45555d1425249c95708f484cd90525a52c9b13b25e194509153542aa4c54f5fc30c9c8d61868589a8c2a725e4538a119a4ec978a99795bc2e5151154c45555950c4c4146538c32d65fcaf853a16b39495846246a8b922a50c3594920a8d8988539124841e84b26a4b419d0b1aa2ac2165393e246da95323620c29d150691425d9491534e4cb51cc718b0c336c558eb2369f95b))))
(br 133
(br 115
(k 8 34 0x4544cd2d13152c478a4a521534a55d15353c5ed2319e1bc5389484a8b561c398948ca0a74a44a4b552c2625a9561664e8a52ea5542cd2d12948c29d6109f4541e46494919a62d3314b2e46aa7e46c1546094a28c6087f2860e44988f1362fcb52f257436875092164c485a8f21631d440a520f24685c93a2525744685f0ea2946a9532544485a8d5112294658c22a66487585a97e1ae5d89d1963244515714362ca59490b50f29489492a1aa2e5470bf1dc4a45a93e17653c25c4187f11a2fcbc89d12a6a8754cc62d3f29c28e2ecd52923784a93346c23429c9514a66827c5fa52354164bb12922413ab3992554266a99ae28e604a589713a28c6693f19233d1b22d210918bf30227e2fca18d74cca494b2cc9904c8b527c9692923648c1d64f95d24217e26c75292a384dac614625827c8b1641d4518ee16a5d8af96614a45427eb39324b4b0851a36246c59432521bcb199232cc7)
(br 107
(k 9 27 0x8d94f13e3cc5f9711834c42944089982553328e6a8f217244844b1214f1e4558bf46c354a3b5214a34cc98b5157574b18ababe948949954b464a424bc11b1aa6e4568a718624d4f17e58ca69771a657d7326602fc492ec2ecd52369d83714e1fce192e2da5c8ab1574a4358a688da769096114f54caf8d35cc279661a6176b9a8e2424f89792923656c9d9512ea58c3f88b0d213ca994764c304d59212c21fc4851b11b34c27b22097156584ad96731654c4195f2b234cb32c639a921212ecac93b2624bc64aaa09509929e5a86530e604c49a91928d8ababe31a57c5cd5d14f484c092d4a48a9552c26d84a44a5792926fcba9592aa544b3890a76ab89494734c5f8aea365ecd88992d60d52b22857315d58c5cd6717b54458caeafe2ea30d150afac69482d57334c0d65a8bb46c57453a8697812e9d91555cc09591b655450d772d630cb389917e46d8705cd5d58cbd8b928e50caa9872a698859d8123662c6d97f2be6dc9d8619762ce9786d4b4c7)
(br 103
(k 8 25 0x16316328cb88912ea5444e86249d2c24f9631b62b4c58c9a4253ca70a732448429d293341a69485694e2e4874fc4a4294c90ea4c57718b08f2d44e9812763b8949761924b85dcbaa42a4853c599772b45d8c908f5cca496325a8d85591b34457452c29c7312e28c9f2466382ca9496727e5d4c59511954854f2c6564af98527612e96aae18e2beb08832e62ec53d1b454454a78b3b266d458da72a24842745a8d32e41929faba60450c970d355c5d85aa5a4ed550811664fc688891722ac484a51a62aa4a8a792e1755249118e6a836a4f8274a7324264b531cad8bf1760972d429c4a98e94827cc71765c89f9515242ec64a361464a54f14927e998b995530c266599aa29259c6385aaba6883243a864966638d30c993e9488d9a23348a8d51063c84c9492c659c539592be4b4a195513e2369f8d52452f)
(k 9 31 0x15d3acbb9551723541a22ba758d50ee338970db23607a7590e51c5386aaee1e6c99151151b66589499a9f8b3a921e69097312329614e28691a8e2bab687b0a736c5d85f8675ccc78a99732be5b57f05fa8e36cb98d13162ed2d023d2314958c96a8e65850ccb4ec48ccf8a111e57cbd94b1820c929d3f0c95e4618b51325b451d592768a827c991820974fc16a2953f5e44c8f222a5c8bb4c40eb2fd4746c36d29029c51acec597f2c61cc609492f62ec758ae9552e251c8a9651723445c52d0eb6d45748a93136a2e53f2b215125a6db16a18329aa1d68da5e638ae8db296544c08971965dc4592156c17956468a46335471222b45d89f0bf4c4b994913a2e432cab62c18e3353f58413e5fa9618e32c558ad0cb242a38b92e657ca4aa60bf48d1b276176969331672b25244fa5e15a9486593f2664bc4986d1b61dc97147242ad8aa9066984a4a727646ca597309f34ca3aae0db14610e758774fc998bb23635430c8a8b531c2ed2309118e2644192917627cad93b17269896aae1d6539731965986d8972a661c618d11d62ea908b8ae632caa8d517251d4f))))
(br 121
(k 7 25 0x12150d332da1dcb095b39c52c9f0b522c6189912953c6053512162c39d5718354c18b54ce729e8a94904c9ce20455d4f2664b44589d46c2668a8b529254c948c3132554599ae16f24623c3b8bf166565672624b4a795f2c2524a708aa362a652ca792311e0de9497e22a4f8a713a6d817e918cb2b650ca992d2be5ac61a424fd47131344454a7a762be46cbb)
(br 79
(k 0 0 0x0)
(br 157
(k 7 23 0x9184614e2c893115285470c71acaf8b735e28e988acaaa1dc4b88f2ae524a995b05b52912f5254f192132ab91520a26cac95514e57cdb12334c2e66ba661d635ca48b71152643c875a66554b08d52b22e45395f18e59935)
(br 141
(k 8 23 0x6d80db324af05fa5ebc8b916e8a86399e14351c9fa5228e4985d54f2ed232ae1969a859ca3a9e908a79310c214c9488b14f2d46395714220c61a960b531c53cdb4b4ad8a78b52664fc8a9ae0c5aae3ac4e97714658c23cbb0bb31c418a10c959c58c5d96e26a182a490512a2664bcb5056a9e1765a85d946285292ce1129f8679921928a85a9326b8a785b99e659b6b985c98e2524a95d19ea1820d2922c1e4d705d97eb984eace17e15e949121ae2bab1a921ae9786ba7e0bb60c2ecc71561948a8a113a4d4cb0d75ac2ce908a49761ae5ca6617e4cc304d719655cad09097e4549989714a30c318b915a2745086d13550c6599230e2255b0cf1364c9ce1b60bb16a344db2fcd3025e67ae63244e8af36c969232962924386b92e59c5b82d4bb2fc33c930eb24635c9fa2a0cf0d64c9a609d1264d4509b64fc658509ae16aa58a799248c6988b4a43247917231cb3)
(k 9 29 0x689831225d8339471aa53c4a87f0bf1dd1503488917253a7e2045b8a3a5232c4981725784697ea38b794315615e58d3f14759c62c5296f1822248a84f24c4e4db0f65384e4a714314e2dd4712645858d3f4a411a9c9151262bc5d9864a46694e5bca596b1962048a8b71762d45289d13628e5e54314758cb88a395515e2dc51c9d1e429cb908e1c951c8a9424c447a9e22a0f6688bf14a6486487908e68c44851d434546a84488f54c54d8b27e22ab38ae8a61363b9390559765f87f4bcc704fc23cb31631cc40a2a1fc2954728622a29e99ada1725daa6166678a70b903f8cb28e6d5214e4408bb12a564449aa14f08358c3ac8f2864a8b916a27e599592a6072568c917b2ed290891062ce06692a538c316aa3a5219e5c8bb27232499ade22a1e56113f1769786183348d050a2a4bc9d312204ac9631aa1e4274950ea294378b911211658ccb53c3f85988333c51cb50cf27e5dc3f96f28e9c852c6592953c348cf0b5484cb8c30fe5d8aa93909d51c9f96711232c2d4cf192a184d81d4b345450cc309b54c3f89d0aa94630cac939126274a997728e2243f91622a3d9322aa32453d4725e1165d8bd8529d62cd7315150c3f85d99629eb597e639ce1394cd5b))))))))
(br 133
(br 99
(k 9 28 0xa719648c9d95f2e6524b684f0f602fc673ad672c64fc4984caa62fe8186991e07545458d0350c1a29f84ba5a454608ab32c4fd4912f1365e4b78c11462d46a986a3829d3f2cc0a74fc4c8b559ccf059ceb344b596322a2465accb2ba5e5272522e4454b385744fd71654a58b7a2a58461d4729a4b4a4a861d659da51675d4518b987f11a584498a3a2a698a509b28e818bf82d4a722a9f94d33c45430c4549d20653aaa1a254c29947146938ae94330e5bca39792c21b4ba8392be14c94ac61a2454a4881a4e4a4cb27c29228cb6943072534bf22a2ac508b9093286027ae25f9152d49f2c21463b88a8a3172aa8a496658c659ce1d60bf3452f0b313613ce714632c669291b61166785fcbf196274519031b6939760f2688a12922645c929159454498d529c528c116a5fcb984e94325a2545293b04a91550c9d92d292554ba99e28450c4b4992925a8b39824a49b17607526ca49ce28624c678ca0b503c99e35ace28c468a117221c498991763048b12d1824bcd3053a7e4bc9197e1732d4699b609b4bcb59872f65bcbb8872be62c6d9272fe24c8d869a7e23c5d93b1dc14a103564bf8932ba2ea9f94d0575547929234a948aca862b28a8d529c3348d89d2ec1423542488129c4e8bb18236c6932c0855644554309d3546688d29c3888f14213a8186a8ca30450cb912636c5d8b530d0f15315917e4b54729a0e44b44d14d5745252914d46c6d82d4538a15245d8753766a4b1a5e0f258c4591b30e534be92d50c50d1504daba46caf92d4ec18693ac216a29c499151763045c8ae943564af8b3a5a5ec265632ea2ea5e54912f5542fd2714346c2d494a9a16a4bcdb43cd7)
(br 129
(k 9 31 0x598b51a2724c6979564b494919a2ec5686913204393a2ec56a9e5c8a50a702cd595556117219e5a856466a9e4f8a549c49c49cad2e655859a3654c23c15a4190e49d6f079a4e27c668a11822ecbc8ab2925bca18ad14a46c2c9152a6658284c351c4d82d88d99e2ec5085a9b60cf2d44f8792ce4b8a98e609b29eb789316629c5686da366088a8872e4b08bf96f34cd7062cb90b92922b42c86727e57469ace5bc6687512e1668d99e51c4da5e09733c4f89511a2847996929e5846d8275712aa22c4bab2574688952c6a79b5342284c68611825244556f30c2d4d702351513e3043898d564b48691a6658cd14a09d5649797614a2c85bcc314e25ca4859176bc86095a0d7564b894904096a27c67afa2fa2e9611761152d45d90a22a518619e609d19e3caaa09310e48c568d72924b4a734c50c4d8d14bc5297217259c6b95b0ea50c5285399e254458970b928c698db19a4ca1e236182559532c22866689b0c12cc2e25544d2e4e7)
(br 109
(k 8 27 0xba91e554618cd19e46d0f0c332c3294309b2d450c61a5e23659853d1b10e50cad91506525e8d95d2da534358d311a4550f19eb39691765dcac9551365f8678b31cc19625c9d0ad23c8a9020b325e6784ea1e4f8d794e17f21ea793f2ba2b48a8d11325542756f0bb2fd2704c975186234508953065f49999546c4096d16f50c969270b55348a95b2b257caa9ae13f03c94e9390f2864e97919a2846b8bf1762b56114d08d9ae20451a4e2744793f54c45443cc318235c0a4bf2a65240c335c538c12c6a790f14d2ba4d84383d93e12a8784aa924fc6983a93f29a50ca4b3224c5397e5a81aea790f36e16436b4a654669432a623cbd8c12c214e5f97612a304b68192b529)
(k 9 32 0x2b4cb142264a18938a70ca2d4c312622c2b4972a613a5c83c99a19a7389493619529ca392d32e2e4559432a626cc10b91827992f0e73ac304329a616a4a4999532ea5844c8aa95a252528679560eb1e69499a22a5c859d2934cbf18d14e2a65f8d308d97e2ec21cc11492526a96d0c14bc96841aea34cd70c130629ca586095339cb696125a5649781caea32c33c9d04ea922549696136a354eb1a63357f0750612da5295a65434d1514b0e7524f311529e15d5252755453c294bf0d74bc33c650d72a63a85a92a1ae6a8308992b435db51e66548a8a9aaabd826428ca78ad2d24b42648b2922ed530bf1962547939c2fd1b1a633c4e88da5eb88284790609ce1d65f8b887f33c2d55516726c9f09960c294aa8b216a294aa95a22a30656a5e1752fa13e3aafe6d48a8970cf19a2e460ae2354650a49ce32cba8a514f3346187f172274f30ad34d3f2ccacac264ca3927092634598b3a2a234ae8a10519591e4cb25e2d2b7847a3622c33d791aa14ea486913254c2647995619e5d84c95a19e3548a9720f208f2544ca2a1a4308850921946a88d1161d4bf09d11b2fc22a539711aa4fcb91422b4558bb0bf21ceb0bf33415950c538750cc9725984933c22a3c97e2b4ae91b1aa54c558bb033c9d1765544931a0a4bc8bf5241761d4a72a62365f89514224c4d8d251cb5008aaaa1e5397916a13413e5fa2a0bf27e27d154bc658b334cd1))))
(br 138
(br 129
(k 9 30 0x4144d8c58af31669cbc8b953ca98acaba28e54d0526a4e4c71561a2b7831c5d8b30bc98e53ad22e4b189d50d2f0aca9e2deb3aae1a630c638b32de55c53b2e25e4e54b2fa29e20a5d86b1d626c2ecb31431ec3355312a09f1329792e0f6b38a18b3176558db5cc2bd1b2c24cc9f8bb96328e55c20c5dc578591391065c89d98e53ace1763d83a88326646c3d8bb11eb08c30b52ee254b08cd16330c27ca31060ce274a398e1322765c9394bc51c30c7b1165785c9432ec8da9e1723164e4830b927c34c590ea0b593e9fac20f652c9d94331c4bcbb2365999e15914f2b24cccea725542493528e4e89b0b2334a991b1822345096932cad826650cb55644693b07709aa0ab587b1474cc584ae955186a797b17629e9d97218923d690aca7e2e4829352d2554731730d230c2e54731c5c45c96915e2eca7a361470da5c96d2aa55cb8a726b823c9c97d12658467a9e4cc284b30608c72ccab13f15666840ab62666b86ba3673829d5914616a1ae4ec979431b656d6f196214468991a21965091e19a305890e72bc60c6995b3126fcd99691324bc6d93f0792bd792721962646d82b253afa6196114216126a51ccf097a865a88d29e3cc5549d8d117932ca39993122f69c89f30c186539321965e46797f0ee55c9793b2ce56ca18ad9a6b78658c336c79274274bb12f17350ccd97704cae64f88d27624c3b8c12b623c4d84bca71e61ec29ccf2ee698a308299e21cd709328e27d4f13b0ba9464154f30cb90a597b2ea51c5798304294e13649a761d430cbb0ee13e4196b1ae50c14e4f8c30495dc7b53cb38cf1b613673863d432e651cac9753521dcaa9394bc51ccb31d0f)
(k 9 30 0x538eb05ba521827399b1322fcaaaa651c5a41535754f2c25a41829499615727d733cc4a43f8b539c0924f9761d65f8799b69a82fd5d1aa29cba879a6a2c8538eb1b61cc9995b10623c52cad9691b65b8a7aa62d4a18e71aa554690f335d272e22c22fc2dd4b136264a786b9e61ae73a3617d36c4e8d32c66a44f92911b060a369486910a19a34ca1066a4e4c9710bf4cc156156b88692966549a9751026092736c17e8d8ab09f4a4931352be4e9e607924e79b124bc539554fc554a59e66a4aa88f0b26b4b989b11a2645f9b6574608d52de57c49ce72e216635c738db13624e658d32aa354538b54fc3ad2f28eac814e584578d713a79a6a4fc8d8d313651c5f92f2e40a19b66ba3652c9a87713651ca78cb2ce554ac8d310a2e44e99e17f16629ca794749c14e2a6458a393a59d2711b4bc3084eaaa5c4eb1ae2369f8d331c1b629cf32aa54ca3875a5e9d8b181322e43c89d5fcb395349c53ca5aaa14e9a8930b92ec265332e258c579d64ec9f8cf1a66882f26194310623c3b87b2ce2d49793a30416e2bccb2d226429cc30b765c9d865ae62d4266b39a616a3044c8af27632c4da862c2ae869ade1a63ccbf27c34cd50c317e1b4519720811292d25ac5799a33c32cc34d44c8b539c2c234ca5867b061a6978c128e57c4bd6715d4ec6aa8623c7394f0ee2fc948ae8e732cc704f8cd4d45f8b50cb39c50cd311a304b8867ab24ccbb2b614e19e27e539472665f4b08cd306a188f0b92ecab8a197e55428d4b09f59c5c4aa8d332c6a94f34416957430d3f2e259cc735c0c35842dcd1079334b387113e124cb2e62d45d827ea596a5f85652930430c8d0658c126c4f9731764d4af9572ba554688d211a4084ed291826b8b78b22642fcc736d0f0c58db17e59c4ecc71422e42bea18bf1b6554a39a633261c538af1162ec9fab61671b6bea662e26a94f04998e6b853c5d98b14e26caa93a79a1e39c598ab2a63ad39))
(br 103
(br 129
(k 9 25 0x1275cc2ce5585588713e5c8b09164e42985b1354eca708328669d7f13925a568938ad2f64e496896972554d3a9e12359c6386b2765ec5d8ee05247b43c1ec9393f15a264ab8525052e59b1054e42c94e17613ac48cd53c30cbe96617349c2b4a719951d7708796a2bce756c0f22f23493a4e4528ab32c2742750f18953c9f9472720f24f8b398e2b673841a5e13a2bca493914627c529963a847a36079087134b514a2bc5d51b35cbe97918669c3294f1a220cca92f26a4e8b319a6d452849236236b48ad8b325e35c9902ec9d56ca792d0ce43c2c8d760c9c8a198e308598599a220a5699513f14c3441949d0b96542e44e92d2b5430ad27655c418d12722cd5b13b2722ec879472b63b8a3b6a0b314e2b29cafa51c9695d53c2ee5644f96d414ba8a51a251ccb0b905c93e56429d0f1066b4254c310a4e8bb19a2b424ac235d330d094e092a485a8b98d228e4c89f2c20db6641248353c2eaa48d17242887112f2e410e4c8b91462543491e09f32cc484bc8312f554a38ada1e32c3b94e3c85249f50c9d15935c0bb07b5cc618d125e4e9431ae57549146164da8791842bc518a50991c42d8bb5a451c5254b0a397127eb395d29a2bcbb9a262cbd8a3ad627c52c50d6b53c18e50d6321e6d8a78ee46c43c9aab62865d84a8772362ecd70ab10f344cb5e435c5a853947246b985c995574a18ae88158435cb08b917650c8f0a71892d4aa977176688a4996c68ca9490a7ae25b4228d13421c5052aa4d45284e8ea2d216aaa93518466c978950ea294698a799a4d4999320611a4cb2b56f)
(k 9 27 0x13258c49857d732fc9194326632c668518f20a3056946688d71b62ec4286ba9253461ade4ec518632865a85a90222c9f82d4d14cc268a546c0ea689aa09a5ca1e1a23542b51b10623c2b44c9ae2369a94727e938569432464bcd31231460c30c32545c84196a295790b56341ec7535a5dd430ee53c4798e0269862ad4316f46c568bb2662ce919ce09b026c7b1aa2549c9055bd432920b6698a4a7612a45853a661dc50d5b16f36c8d85bc791aa124408931165d4828b70d229434461a920db1e535176658978c30974cd3f43c4794f2745ab4a9789b1966251b2ee30cb386dab629c1b61b665a1ea58a7b6a26a6696d0b550c6a8c71a64cc42834a4623631c878a71764cce70792e415ca54a436c1464fcad1332bc4cc7d16f36c4589a94a2fccb0a59965389917226c638ab0d12ec2fcd332e23c9784598e2fd0f1a60945796d0c71a61c92d0689964e8bb0c31a6ae89a9472da534ae93917e39c97a9208317e2bc6994b36a1ec9687543d971594ec3458d0754cc55865a7e4a46da865fca78d727c52448c9a8b72ce3352914a0924e8d10e72643c8b92724ec2752f18e34cb3))
(br 153
(k 9 36 0x7993a2925997b0a493a0c31e429d3931a234a48a6aea658a495a2945a8c119a818a49721d61d4d12ba09c84d8f26d8a734a234d68b95644c94909b66d7d2741865b8772b63042066592a1ccb386193eb7830c9d62cae8cd07534452814e4a8d12749c95d292798ba8b52ba0ea689a514d16a2e4429c9352574d28d11a4248cd14ab0881a861b64fcd343c1d4e706897140c29c7396a0db0b732c9d0cb4fc27c8519958440cd11ce5750f1e64b43a89a35c29436c758c329c584a48a1132214518a516a334a38d12dc2864e9a627e134688cd182524f30a71a2634b095d2ace4853b6a2e42e4e71ae40865aa61ce27e879aa0ea4fcbf05a8eb1ce2cc698b79a22dc4094e26c6a8bf1ae0ad272574688cd1461bccb0a494e2dcc314a1964e4528b51aa3a9431393cc698991ce35c5f87f43ca98c21b68d8565952ce6b4e288531a46cda9471a62fc5296d2ba35c758e71aa52414e2950f1e69fa520db2742e50310a17230ce70db4a427cbf0bf1ce528698db2d440cab0b9252758a796654c0e67389b1962dc5f92948c34cd505f9b68d8d124c0b956c65a064e4ae94f2c246c34cb516629453d5316e1e65f8564a717e24e9c9b607528c54cdb35c36c2366d9ae39d290ab9ce5244e8b71ae5b4bd97128e34c8d90f354bb)
(br 148
(k 9 26 0x1352544f9e6524c68bb14b1362b4e710a13e39cb387f15a5a863a4623648cbf0e724650cca93f354b682b4e72de57c658852d63ac6a8bb24653c9318d0b598f27c5783b9d6524f32c226c5f8c709f2b4a196d27e538d30538274a7312334ae9e614e3ccbb0b52fd272da24cdb0bb27e5284d44f9531aa758f3312564c69671a65b54727608115a26c478d346c2d4db0b550ca695b1368d977172204a793b4d4b38f313e5642bc9514a24ca393f1aa57cd7024ccb0cb1862bc459ce9a89a98e13a2ae31d272e66649f9572d24ea6a13e3a80ea3493a4598936c60c8d8a596953c9198d17222d672da0fa5f8d30c729a274918c49352ee8d88f2ce39cb506a4b4982b389b1721964ed4f15e798b50c1335352b213e5f8d318e5b49194e14f3ccac8d31b613e31c4697e5b4bb05a98e4284f8d30a72fca518956c1469a846d3536c6995924e5b4b386d935654d70498bf0bb0cd4ecf353c5388d28e39c698b68db35c918aeab659db505399627e564d72f659c4e95b3550f08d96a39ca196713e254528eb27e29d2f)
(k 9 28 0xb387996f2ea4149c84d1aa6886693b4d4a583c92a2963545c9ce878ab0c30bf29eb39d62463a8ada7e1d60ad56cc315e27e6586331e2eaa588334662cb784198e1a23cd492c643ca192349c2aa68a5e35c43ccb274cf8af29e6d4e58b0ad624c53ceb2fe11aad8b3a7650c196bcb3608793e6395b0c748ca199b1d413e6381a49d18e618b920a50ccda4e15b2866594b5dc2c29a8b38879724e8751269f8bc95617231c9f8cb2766b83356139c31cbb8c31ae39c5d45a9392e49695563430c6116b29624ea1a5e0b588f136344795e431d490751244084b4a48d2c68a48b21d632d590c72765ac738d72642765acb098e292658669ce55831d792d62049d9692aaa78bc95504d4d4b908d18e196618ad1062645c863ace2ac30c569d629e9d84f9a65dc27d4327e4bc9d5bd0305a86d93a29e3aa1e32c6b9610db41455829cdb49c529351aa54c598a49ce13a79868a362c22e43f8af0b911e6b8cd14a13a23ca78b921c498478af50c4ecaa9051465ac5c8a519629c9394313b1ed0f1613cc1aea7aa61729185c8af1791343a9ce3324ec6ba7219a8da060eb2b69389a9532fc30675a5e5c4b182e497a6a58c9695350c4d53b05c4b9345230d14e44d4aa9e635c1a635c458c316a4b45796310e204368269a25c813ebc98d6642e4c694654d490409052744917933422c21d5919a28c31c608b24b4b08ea0811a5691050b1b3260c559a932e5fcda9574d4aa9534bc334828414692eab493536a4b4611054e50351cbb))))))),
(br 152
(br 121
(br 107
(k 9 35 0x2a4a094f10a544b715a54ca693b0c328249cab93aa597334220c2758f1ce2844ad9b4a44ac6da661b64c93707a93a4cc6b04e96e5ccab9371324d8c4a5a252529490eea48a10aa1949693b0ea31254cad8a11467a83fb1e1cc8a92718627ec185ba7a2144684fcd293d24e5aca493b2dc991361525294b40422a81afe0d896e574c7a521869e86b14a26449d013564b44d57f29222a404a926e59828461a7e55856a5e2522cc1fca910336c2a52f09d5445696909d4f44549b18612f66c9925a524c10a925a5d47a8e710a2845288f26a40c3394925c304b58811562a44c86b14a524999013540ec22a4a8e70ea32e1fc9d266312b38a0946116bb9532dc4aca492d146ad8d52060fe5992f2bc0b3524a989b25a60897342284558a511e8588184e96e4ec9b92f14a5248593534c1ac59854a066c48a8d52e40a0aae106b995e63c4bc611354ecc113528217cba87b15a1d45588112a348a5095152294ba91513652d4f10a2849688b11e7b87b83596d2a62aea096b2fa2bc968a4aba5345f4b3a662a64dc97a161667b92b14145450535030a023dc7a9152ba1ac9aa525486f49522a214d51a60ea0dc505891a61ac348f52d636c969822564a4ad1862e4bf)
(br 123
(k 9 30 0x55c5cc77093524132978952be27447a6a25e509232cc528ad12b2be5b86f10a3466245284c96e1444295e0c1256549ce1352cc5b8af1ce5182829a9825d4a28a51ce214579761325c82a49b0b24a4589672a61f45c860a562044c9aa0af2cc4b987176949412ea6685d4cd10a548ab296292af86f14923cb48490d219a4c8669ce48c9a87f14f2e48b15f0831ce3ac5c95f2bd3325a13723ca489d29e2545285290e1624b8b98d628c254ad13214925e4d4b315a608b99490e62a45289d1461143485315a1bc4b9060fa3f85cd5d1735052b0692dc264af14522c2bd3325a6d83b8265355e42d95d2562dc6a89a92b24c528b10f22e4254524959261bc758c49522e425485246ab8255494cc28c4284d9525042a55f1722564c9ce18f4ac1ad351a417d2d2a79732ce958b32464d41b8b1172578a7a5a5f82fd751571572fd450852ec12a499b62ae9584cace42ca983ad45524524524bf4d419a6d95b0de152214bb0b91a4958b112a9782929a9762dca10ae875932ba9232a61329a84999a1643c89d10a3a82c59913a2ec549494b426c5184c8955249689d2563ac508a9354d11691aa2e436c5ca922a4428a51820f69a8eb10639c23caf2a64553b)
(k 9 39 0x505752ce48c0ee40557254528a69493d40db1aaa4a822e63350131a5d4c18db504be87d0db4cc5895114a4f40b6aba2a1372a50b4fc5cc4fca4a6e53cbe93322aaf83acb19892ae53cbaa92b38404a4a82354be87d2661268a93d2ce2e45298f5c42a4858792b65445883092aa6857c9f8d62dcab94f2f22c4c48db2f62cc949ea1529183a8b106692610b2c4f51670eea48549661d46d866a821ea9fa6e4f4d12fc1412a4a692910b10129a9ba9226e4a8610ea132498549d65ec918309a65f88113a3344b90a123344a1053cb72d27a8d1216a984ca5a1b69d84c8b58a09b6ab9672bc3d4579861aa254a8879152524544d11864f49489d4d44582525d89d18652496857a022e43e899162599832161ac6893749c304830a0a028181aaa48af186454cb97714a59cab95f14240c7aa7e15ea989d0c34d44d53d1a216ea893329a95821654a9229e7a8db0db4549e8548db2649185da6a4ac17c950a926a3480fa264772cc7513530c16636c4c8831bcc188712e684af95b1694d4529232bc2ec1452a64c96d2d2454a6af248ca5987146354378cd1764ac176548af0ea3549e9152a63d491a9e5f93f16740c4087d40448c5d8549492b65790b1012164a88f27640c95987252a082acbb12e36c349a215e4ac3e8a127e4ec8195b16626cc3937172354438d114a5882ccbb1864e86daee0bb19a598c316220c5c9ab30693a5e22a1cc5a4266589521529f8d50b12fc4a54108b21ca592f0b115e1444284298922a5f84995622a6194b14d14a6692f2545a49492f4f413d2dc951ad2b04a8a92ce5e44b941455350cd13217e5486696222a97894a7a5446a9360932dc609022662a54907d25622a97a062669b81845895226a40d371865d856d0326a4785f94110a40c558a3126294998631421364a88311e25c408d519a22d0b0a92e4e7)))
(br 107
(br 133
(br 109
(k 8 26 0x3f8cf0a11531062de818a1524999430cf2a42da9e1af2ecf708199ea585254523c9783b89516623c2d45995a284da94532a50cc313320650d370bb584638a297514a5bc2f8650e216a568cf2c25ec2d841a921fcbb2ee59c7b879116264a9851101284529331dc27441b2a31c28aa78792525fcbb8f72de16c978691322845291e19e2a4955cc2644a8418d24cc4795311a2a42d8a52da31ca694526e50cbf0c745433213cbb8992e25ac328a915a29a47841aa6a782ec4b84c952a78b8a9607b13208ca888f0ea5ac5683953c61ace5f85495d33297869cbf60c54cc712f45453c2ec6f0e64bc4c9331667b85da6e7a86556f22a29e30c9e88d18e23c978d22ec5994530424e5f85a9662ec33c9d1161b46097108b4cc508938fe31c6188f4b421c2740fea2982a785f1152a21d44387f33c478a114a31ccb)
(br 129
(k 8 24 0x3a57d1bc5c8a4aa633c438524e929a2e29e96a30cd98b88871b434c991152de6d5410c31721722e8cf2ee5744387f28a6554b0bb19e20c288d328252c6182a4bb19c515490e90f22644a94b4056b2746188f29a25c4d98f15a2ec3d8cb1492e42eca90a92761ec5a4bb13a6783ab322d6664bc8794542e44f0348a91164a8a531e2ec2753d276a08b593b30e21c4a85b11a264a58598bb34c21c4a8960de4ec9b06f186c786192e176478b997232ce95d41fc3054129254c29e3792a16a27a548c117454c5f0c713c3583787f1e428a54ce91754f4810a7a7a654ad9992ba584a497d2a66789ea9a93818c4f5152ee664a483caea296748cb53cae8b9aa6bf85a94118e2ec13aa08812ee7486d17218e4c8655416cc5354b09b5fd3716b276d085bce92962645c89508b33ce7)
(k 9 29 0xd512714f3dcbb0bb2f225ca796a25420c3546f304a0850c4f26e2d4749412525f8298831aa1acd492715a6583dcbb06f2fc4b8ab26e5ac659ea548a128630ca58c12f60ee3a4618c1172264832ea5c49d9692d617d53c619330d6534a58a12744ed410a5684284f72da31e3dc3f81ee5f8ae2544589d20217c6994a2ac14aa790e1343d45087e12e9daa60c32825d54f2662743c93d32c2e63f820d4f0f652cb6a924541fc938f73d481014aa48ee1bca5a9e6789e89399e9689d941167285372cc13c408a79d20e418c5d2864dc20d410b51cc8f0694bb1515d46796b09a176a2966214c18bf0b90612cc8318268450417e339511362847b89709a354b329a5a8509862e65046192a26e7a8359a697817559c2096a50c5c8aea76598530da2761fc990b98bf4bc7a8f75244bc429611ea4eca0a6e60c6585f91e24e458a088f12a21c3f88b1964b4b594935e61ca58bf58c2ec4086324ea985f961040a92979712a6698a48bc9952d625a6a945264478cb0e41369792d1ea59cc331c32c22c5592d2ba5c4a68bb1674a4bf10252cba8e92827382022f2c185da6632c4e8d09d21d2b58438722865ad4113333d492a420d2f09797e6984c94f25a5c49d9410ba93d2a4b505fa9253d5d07f39c6793719626ea192f63c136a492d30c4b)))
(br 123
(k 9 23 0x548bb10e1532acc70fe2fc5985d8a52923d4568970ba0a91bc7aa6a04394a5a9660d5574575730de58c9b90213a2349aa560872d45d9731822049b14926a398b494128c2d4608b32552f05f8a91665587a90e5dc9d81525aa5e3785797225e32a2941945726a4b45f956292438750979063788f31c3f93218e3d4ab8830815249694d28218eb99432ce0f6a9a9e15e0af2942b49d9b737e9aaa62e4408c78de1fc4d8b329e4589d10e52cbb86f11e25c2cc9507722c3198328628d350579292ee49ca586325e5994a0ba348a48b312f264a18a3116408578b6282428548b50ee50455a761669699e2822d44ec5999e99857a6a4ec31a8233c4c94f0775143a83194a2c65a82645a99e524950ab2de1cc4b84e88f2ec5494612a0691bcb509e1fcb788d0672741f8a512e28c8305a97628c1162995e568d193b4cc1cc1dcb51064cc568b61060b54a5530c65dc9d88d0714bc398991464ccf5173296184558b99762a42d9330fe3d4b30678a90d2a09330da5252d0294af11e0fcbb2de102978790ea1ea2acae87a91621c3c84695e1d44a84196a2b44b8731bc1c47f07f26455cb3266508524a329e31c598b7ae623cca87f1520b525c2349522a578caa661412bd45304db)
(br 115
(k 8 24 0x5482fca92de28c9b84593625c5b9762144785ba7e0bf4cc8d057a6a52842a5e26a9d8608ea1ac1525b8cb2662345592b2542eca486b2a223c4d92b27e32ca18832664082849530c26e31e9387113721ca69792a60a95bd410af59cbb29215ea889511e1766093f0c31e45ca060a3524548690f24a96a1d4428770b51521d43b8ab2b446849cb526a8189a8a34bc1e41e4c31bc1bc9b1aa16a22ca50ad186658b913726a26c5c87725e30ca897613640c5a95e2764a41462fcb54d4a887768427e4ed414cccf179061aae1aca88b915a28d031414fc99)
(br 155
(k 7 26 0x4042d53b061504388c10ad182284978f51a44ed0336c16a6d8f216a4ec7a88d1363545094f45412e173454690bb2bc6592f14222a9d8f514a2d4db0db684a90db59c32c508751015253f0a1292998b910114a2d49d897aa221c478a30a6678bf206284db26616e7a8d5172304698c71364c833c4054f17e3d4db2662e54d06da06284a4874aa22fc5c8811323d44d8d54d43f95b)
(br 109
(br 151
(k 8 24 0x5b9422526a56f1524d4a10a123c4685a94a3a4bb12928c0ae508a60dece85096f4041425a8ea0ae96a949351415d54910126428480a9636217eb793530c4d4a492913252d511012523581d4b54540e64e9530f253c23cbb11a25ca88a914f58c5199e05daba4fc5696a5d4ab854a9e65c08d574a7976a086b141534a488aa96264a885185d966679014ec0950991dd732a20ec9d99e53c318570a62845f9010de0e65d85486f17e2ec4e8972cc4795e15314d5bd792c65acae85a89952cf5)
(br 148
(k 8 19 0x8319e14c1763b8f51422749d8af2d4d685cd4536a4f5410b997f33cc78af2f24045faba0b70971665d93b2822bcb50caaa62cca495d34a679430bb3d480ade0b59ad2ec3a93d0b4acebe8f61960f6574bb54c2ba3d9534041ec749612a2294a28a29955f49593aa999512a21c3a83d8fe4f4548a999e5a49db221ea1a54b16f0af514aba82a78a59412765e41b4bc881625150d6a9e296524958812ba35a9d89a94b55cbb0514be897274f51fc55ccb1955045fd150d793a808bf30c256be8a49730d2644959672a6404a88790ea204b6aae275330951491966790106791652865a825f4a48bf22d4508733632d351ea2828a82b4a318c2752b2ce146a78438b52cca18285411732dc3a8814cc0a309e7a95716e5bc32c8f28254c9d93a61a7e0771425d83fa960f67a83daba17c53d5315d5049f86199632e8a85697e1966785d87f0de25c598bf2bd27)
(k 9 31 0x1492d2624a18e925a52d4f0992bc4053f19e2faba8b895d099294b68b8aea3042cd6b5bc2e6b48e93122a4b50be93a4cc7496d27e5d4c317d17533cd69432da4b499aa22ee194b99bf19e304d8993146d79c31565d4106a7a96c4963286584a88390d7ae25444f2da60ca995d1893a499a7a2ba152b997d2868a8ae93368432a4a9992ba31c6188b1822843f93d08d4545f4ab8bf13a2ae2ba9d90345423c14ccb2064ec568a14fc266ca9151425b92b13b19e4f422a9e19e454870cf2065a9522061573325a97908d10e184a90bf404cf17d49c6089d1424b4990b509d91e52ca992b15a2fcb794f25a284a92ec1848085d2662354904e99e152809d227a25a808b51765f44e8a10615244b4524cc9691d206620c439522b4388a127a5ed752baab83f88b0e2574958a14fc574308bb2929394a1792ae40c74952574a992d0ee2844c820d571864cca58a14044b4bf15a3463a54f095624574508995a455c568a51425d927256a2a8213d2a4a4840440c7f2a40c5b12ba2decc8711423042a49d0b52eca4a82296b385d9ea202a28792a2a682ac132b7845a2a5fc1b9912bab493b55c55ce913d54c5bd9913d5e44f5670ae99615e4c8b30c22fc7a93b1429f8ae9793362fc8a8bb5442ae684cd9672f2b793f0d4aae13aa9867a969e8b78a9454ce8ab9424ec1fce92d449cb485bc5bd1537a4ec9fad2ab8bf30c184bf8cf52535)))
(k 8 27 0x14b27e1769e85128666c549730e916b4045a4611a56910a25c658b495e1d41c92a6645f4ad09513c5d8a794612421c26a4c8871664a88d28a214a59521accf14f2ae5149a93d17433c9a8b315e32c698c11d29fa822fa33d5105a4c333c8104d53f33c6554f14f4f4a68f51512f240441aaea983496b0f2234cc989306284608a31414fc5c89f9d28a9671510ba2d22a5152ce1a533c9f8b34042d41ed013a4d08584ae94d52c5456955c55c8a8aba02c18ae8d62ae9a86259728625cb796730615ca092d15e1ad3d10118c14f63d6925a524be8a915e5d85acbe9010e92ec2cca918f6ac96a9e2927a9833421ac9a8de9d8519010de2b6938ae854aae4fd3d1a631c54cb91571e44e85c8ad21c2826789d53427a4eca599e5ac2a5531a62743c8c71725454f1d21461d29d97659ca5))))))
(br 128
(br 123
(k 9 27 0x524668bc8519b663859aa615e4195b16e13d2d4bb08126c19a5a94d4ac36c33c19eb98e954c939661b6348a986da5a66cc1a8605f36d3710a28a264598b519a50855c8f2dc2dc9b0c731e2dcba9370d260cbf0b794f54c6685ab6a9585f8b314636c2e86d0fa2642a89d2862ec508b552428c4dc6d9429784d9451624bc508e909b524478830cf2cc36ccd14a2ec5f89391657a8219a9982eea98cf176639aa07f31e59aa621c9786f38a2bc2a4db16ea096935e0db2cc2e6295411dd370ca62c2cd5b0cf50c2fd4f0b32b450d491eaaf96706d96618e478b98ee14253d2b0bb28c55c9b0a12ac1662ac4598e57cb70c729e50c8505ed733164f4b31366782dd572fa1bcb38a919e5f831d4f2ce2eca18bf16633c6d95e25ea4836ca4a9e57c5f88b3062ac4d92f2a61f4599ea1b615eafa660de256978cf2be16a5f9aa94850c2ee5aae656d5336a1632fd670d228428caf0a9b2a428b39775d40ea578831426a80875bd532ee49c9794b2c63345095b2cc2d5c52eaa085055b1795dca19362ba9b82bcb30a51dc969b606395b2865a89554ce90db4cc17e1323d9662bc4d8d526e7aa4619e0b8a9e4bca091e2ac4c88a94f4dc4a8752662dc669b62953b)
(br 117
(k 8 24 0x4a41a5492a65f9572562929494d51442c7516315e25ca98b74bc4bd1513a16b2162545b97e2a4588ab1025a85aca91152dc4e89724e4285487548c5242d4b31b625c5889d15e6186544b830a825f858a2a2742a4b524e292a98b390a17e9594d246b984a4a08ee57c91830a922c43599a16e16e5994224c2be5cd0b0b5216a08a0a8a2e6a98a08a4a16938949861664ac9e9512a657ca29374bc2ae97a9a2ae4dd23054a7e5243a95d1265f42a4db0931ec5752311630caf0a9a5e36d1531c36c49d494b44fcaf97532c4dd3b)
(br 149
(k 6 16 0x18e2d22d20fe619b65cc18ea2a820bb4f4b51360ee5fa5e0db4bc979b62fd411412645a85d96e2aea788b19a4b4be95e28265857a4e3542acd3)
(br 129
(k 9 35 0x28c49d0b2de2bc438cd23c40893296684d98772fe33c5196d2de52ca914f30c5684a8d254449cab94d14a3c8a09d25fc53caf1ea919a71415cccd9832ee5ac5586b1060b11420ec568f548c378a69572d2334569872965bca084c98733cb30cf28c59c6b17312e5d8a79bf20d2f10b24e55cbf8770d6204b39a115e24c5d9a72d60a6aea5c4b993d2965b4a095133c5786b1ea59c74a4660cbb88356c50424e5d4a5292282a2a9e59c8a8ab1863d4cb02c48f10e69cb396f53c5d8379861ac4196b2e65dcdb0bb1231632d259d2f1320eead891b2e63c0bb48d4f1464785058924cc18bfa162ba7a98e9b84bcb48db196144b786dccf61c7494953cbb97f12f59cab8f554c11e166938ab27a42d411d2524b388326ea180b32652f0a523cbe8af2b663842d2f18613257a4608131cbb2a650cb78cb26c1d233d232165acd3063ccb14556c499832ee1966d95d2a2679b30db54c2bd6b17734cb39431364dd3f0316b499e4fcae96f12648ca696b53c568ab1b669c698cd1ea5dc5989b2ce4dd3b)
(k 9 36 0x18e5f8cd0f25e4a595129a2a55d24c5989d27e5bca188336cb3826467a6e684be8bb15a5c42543b9b62cc4e8d31424fc6aaea52ca19872b657d410bf26c2954552431c850d33d45352d14319eab830ea0a1633ccb0a48cf5052909330e5dca098f1421261749f8cf4dc419631365a852450a825143a8a322a20c9e8f525a59c504cb2dc4fc1734dd1536c574f54ec31c1dcb72763d46a96b1362d45fa4628219a176678c71734ec2a48a97e6d89d9362145cd9504b3d45d55b2ce61c5aa5e09b8a4a824b44997e5dc508a319a50c948cb36cc588327626d3305f92f09511aa083c87b6a44385f92626648c52976282248a88ea4fd370a8a5e5055713a1324bc971422dc4cccd15d266b381dd154ec0bf5046f4a417e9b91e26e638a2a862826595e0504cb0c617c3fae624c999b62944e8b519a354478c70ee56ca189b2762cc8b0579b66180cd1dcca9631269b93f17611e5785d8525890a22ec57a5e1626997e4b434c2894b18e68cbe94d2162a5451966d857c5d9772765c4db4cc2a4479231424544289795e4b46597d2de4ec99ace048d371261fc578cb18e6d97e2dc3a9572525c49d88522a35441aba2d413a3f8bb30c4cc8b2860a91a650c6689199624c5d8af0991c4348498b115e4a8ae8811464a45492312a2949d95a6d88522a3542dcb9a7e2d42545497e61c6199e2764da9e27e3d41764fca50ca27466819652a7e534918772ae6387512a5242fd2f2ce17e418978c73d4998c30cf25e3d4b336c9d8a490a0bf50461a2a2666a8ca9152524ec859332ce30cd3099a7e4d8b554c29e659730832fcb593d13d4b4b38c31ea28527)))))
(br 93
(br 123
(br 104
(k 9 32 0x14326e19e5cc4596711a2860855c49b26a17c3594b48c2e27a9b657ca986d87720c50d2d16e548ad9435242c6d49511066e4ce9710f52c66744dca335263c979735a466d894ec22ca996919e6a42f95f25e31c3ba162fa2dcae8af362584d494b2a4349732a24f4c49574ecad9452c619b23cb1a5e17126c770b891e58c588db28a4f45e5435349689dabe1955753753c0f52be4bd0b2a4679572c62bc23c468cf25e2bd231494d4a2875102598918a127a2142bca792626cab8d52b62465189199e4dc24d491954bc24c6dad22923a897902152525355fc1494bcb729a2144e88b11a24cbe92d4ac26c1bca926a4f4368af13511a1b45192d3121ea5aa465148a9511231d49588519a5f8588b51022342beb994b2c656c9b84997155c1aa37ace9186312312322ccf05d2bc24d75083454978b89374ec5d45e4d089d2d4b494525a5749da924acb90b485a54342c4b8d21945689d2f2694d89952a22e44685ca9a1724285c9661422dce48393621944295113a234f525656d8d1712fa0ba5a8bf0ca65422c24c8f29a5742e6498ce28c3e8508f6171455751714b40fa5a99e16a9e8b72a40d296a5615406f5a55719e2dc959b916625c51a6a1156a49d03952408f5a4931d422a276da88b17e4985496e124668a125a4acc689d21426c679532464d45b92b27a25c5f8750fa6a85491a51541)
(k 9 29 0x49aa65f9272c61a43187b10e56c549430ab9355fcad8c698e918ab8de59c2e4af1562dc4d52b12b4bc2de5484ad2922c5c94339c4d44287b12625c5b95128622c379420bf2a657c6384d1262845791527a2b4429527a8a68b32e62e4b1a6e03e9669485110a2de548e926e858458d552450c9b8b311a2de5492f07d524579b60db50cb49a93364a4b8a762ea0fabb94d2ce57c2999b1b30b322c408b7256a985354942c24d7106a95231c6f15308b524579710a942ccf0b375c0f542cad99b22c578b7256be92d08a89b1ea4b45498e50c528d51824dccda762521eaa484195f59cbb847ae2276548af94554c42cb30a95345152f1af4ac1f45494a6da9e19528a4986f16e256578e72ea19e23c958e908b2fc598cd3729a854a5a1a93924ac66a6aa489592f0471164d8bf0ea1c43e9373549d85bc978af1d2514368714ac6690a28416e9a88b22a3482846d12b2940f4a91455c44a439d2b25a5c4d52ea2f222caba6a0fa2a4be86f29e4acae94d11a2849498d17e2154919a0d27498e11e2cc9a8a10a9294a28418ee524294b7a5614aa79b6a081f4a90935249d8b726a2845892f0d226a6a8678de1661d82cda12a2164a989710a454348a113a20c2cd29204354478bf2e4354a795311eb38a992f1ce2045089d4ac4a4858933342a42a52325642c5586f06f2fc8b0bf0a94d59b06696633d8d1530812cc738ab25e17e5c8b714125e5dc5c8b34ac26a5486948c4d53b19ab884b89d0d218c9d92f15621c459d212623c48ca510221c5fc49a1626e678b729e29e9d823c9b5dc2fd5307d05c94a5f8a157c48c4d8a497ec684d8c624623c5f9060ee102498b915242c2a49b0b929424cf5142598ab1834ac28453c9b09b4ac9d9374bcc714d2561af4ac6f1560fcbc8291492cc12e5084ba924ed2f13533c18e4189327622ca90b18d215c3d90b16266d3736cb5))
(br 115
(k 9 36 0x499635742fc2fc438a20de249770d668d35085142294ca95e0e228abea66092a6824d291422bc528872d62c874a4e6242be9496b266a485a8d527a6343789b14a51499a823d416a2ce5f8a999e2bc5693624c4d43e90616acd85a84d8b52fd2b1352826084990a2345086785f16e2fc4dd4115a234428a08811d22354932c282608cb1352825f8ad97357c28294a924ec2fccf2164582fc42a5217cbb9a92e25d47493d2de66c4a50b26e48c9d8cf4cca90ae8a32d654cb896132e61c7a97f5744988356c7d03ea5e294408ab15225c5096a2ce1ec2387716e2ac509a3102234bf893106cf81f52f4ac16a20c52a5e3585349b33e25c26d7f14c25e51b1614a3a424ca90b52e42048311a25c508184bf11a66aae0bf1f44f05197e25e11a5fac642d5f2ee4ec2fc51a4e1562945b881152284418be152678ad88d12e2ce518de09b2d4a084d2ae1729e86b09e4ac2f9232ee49c9d82fcb54a4a88a10b920c67a8614a14ab197114610e19e518b725e5488d08d3341524d9421672a24f4b52e4164294a8a922923f826cb511a188cf635791490b542c2d55b14950435a6e16e0a92fca51426582d4bf15628452916638c6812c2f1421ec5b8970fe1bc278930be2ac9694319e6392715e25eaf8a32de618bf93515d4bc3e8832a6334a694912b504938c12864ec1bcaf09b4dc26d5107f42c59c9391633d03)
(br 92
(k 6 23 0x14f05d19e5a88b48c4189313b11ca989b1568188598624ead8a7a9a4a44bd3509b34c33cbf10324ea1933063a1633ccd94d4dc42c9b88599e4cc970834ac174af)
(k 9 32 0x2165ccb310b4dd2f0a5544be8b9ad656c66a06146af8bf9432fc31c9313d4d4a989b8479964d52713d25e4dd231511024dc4584ea4e334998c115a2c4529d228a2cd2912f2ac32e28a85ae65c4bf8c70ee2462922a5275d4b58b9b165449da064a4af89793d54c4ec9196b12662ca8aae10e6384799a52d4f14f2821a4428752a2334b4ab624e2ccbf05a54f40c9d98319a52c5f9232be4a5431493a453c9b2661960ee4bc2a4cb2961a4a28c7524344548c7204292aeb5217eb58544b5a92b492d2469b897a6a6782952f26e66c2ea8193726a1a2a499e3049705489b10625c498e9276a79972ce4dc9a92f2bc06933c979a12d666c558af40c9192926a20ca19860a78e94bca094d1366389329256c65a5608319e55c4798315654c85a064dc688bf27648c9a92934c5b84a4a9a9e4ecb883b8468459522523449a9415243d4970a92d49683988d28225ca549c498a4ae65c4bf14f126bb82925f91a978a104595225c4e89314a28455d331a230caf048c8599e2aea494d53c5a5410bf4d4a189795229e948a08ce2ae43891ace28457874a2a30c7a91e17e13a3a8ab1422947a91516a1ac93852a86638234348ab18e50cbf26a4a48a83f09a5cc5189d14224c8182b52922a1349690313a24c50aae11624e5a9490fa334688c11462944e88120624c508b31864b88f2765448317525230cb713b2824bc276a887509d2949198328a504e91515e45483a4931462745788d1a28a92d1ea28413aba9151d24d4918a11523484692f59c524504cf4cc455270b48e92a2504a697e33a5ac7a94d282a492d1824bc938a142c2a50305917f2ba478cd14a1ac748b517e63866d51043ac66785f12e11e8a96e9b86d4ca94526a97850a7a0a14bd6f14a05b94229461a5e3f88d09d454598bf15e21c4f5411ea24c9992d4acdb))))
(br 149
(br 123
(k 9 24 0x16a5cc16a5785fa5a17e4594526a21c508b99821aaa485099a29263a823d44d557135366264a694b2fa49ca094f1eaae829e55cb99a14a426caf2dc558b90b73341d57f06f4d456aee0bf94d26caf0c71f426a60c529b33265c4a1aba49cbf16367c6558f03f96aa985f86395e6dc609491d6a08254751064c9ce2ba15e9a8a2a8231cd398332a2fe53c5cd4132a2e62ac8325a52d531730b51623d4c1a524d4a592d0faa69b629e2a65785b93524c1ea359572964b4c797329a292a79b62824d85b98e07924cbf1726883d46a8a12dcbf99514a524d52a214ca987310e2d49514953c5cd570b72c4598ad14f1dc55ccd0d526c2cca08b115a2144d9d61822dc528ad16a16a4d8608ee73859858ceb504a88cd95d1b654ca294f15a455691ce152ca8532bc2ee2523a5631d621c5794f3662ccbfaba16e39d411572d29a8ab94f2942ccb195328253c6d8e72e6294b531c1ce638a51aa5c828d731663344e8a91993d4d985ba9215215e4da6a1062cc5788d19a1bc3d4a336c16363c6d9572bceb3452f0b99414a49e9452f65c4c197d06b5dca78f525a34533)
(k 9 28 0x18e5045b8a32bc7a8a14a475854d5702b0b70af2fc7f19a3444e9b60bc2189e90e2145bcaf94d15661ca094b0866186d94231c13a5acc70ae294cba0611514a8186090317e21c7716e35834431ca91894f4db10e7a98e52c5299d2d621c7a8c32c6534a096f2a657cc78832522fd8316d5252f0db32a1774f4a294129a5f4c79734d48194949c25214149d3d2e26d8eb29e5246e5532be534cb0db16f3446d96b2c61b661ad2979b70b564c6394929e334be95d12f3d44287aa962bab992d0db32c2d663a065355109e95106706b0f29e8c310a26c419512bc43a5e162a685797225e7594129225e1152d4338a328220ca487710e6d9774a4252978eb25aa79a61665045f92618f1b355cc39452fa5cc969d618c3d94d1265046592727a292a98979a65acbb8ab56c55ca49874cc4fc2fc548cb2662666a85fb2a3d45c80be3b9565a82f87f0da1dc5c8b719612ac39362be4fc574af10613c5f98e32a3ac5a8af27a3a466a8227e4d42d5951723ac6085f99a10c6587730d291350c168ca897715d57cc1854a6664c2a53f19a057ada15a116658af96eae99319a289692825f430c668af2fa1aa68ca2b1e3d53f14b15233461b7a9482ce5f95f186346b69772825f52927a6a54d13214d57c9e861aae16ab387528a3d4528992d6c485f8528a129a2647f49c30c5a8c11d62ba4a45b9523352f04189b17e458d62e4b109526626c3e8e913522c5c8d518e264b590215227eb586f28a544408588288752d46a8b71822843a5a31731ac1d2af9261c5144a94d431c684372642d4608bf6242fccb13f17e18c398813061ac17caf11a16a342ae8af26c57c6186f15e6c49f8ae9364982c9520ae6586195f20d290a908b1aa31cb52d616a9782e932204126c58b115220c6a8eb1f454ccb654574b395f2ae60ca9a668a8bf83f8b110229466a5e60cad94d12f504a48b940ce7))
(br 86
(br 191
(k 9 39 0x4bcb11525f9b63448189d14913525c5988f2ee6c47489d1dc339b656ca186d97e30c4d88d0fe254518cb2522e436ca9094996ca83b89a5140ce25c991525782de4c9b652c4b8b913615e5492f1864382342747736c3a8870fe1525f88f18626c690479b617e26e5a95327e2747729611c3f85f8af25cbb86717256ca189b34c6548525a2ee50c276a7aae56c8592d40c32c9d95761ccf05a94526a15c4e9b625d2701bd291572ee2de9b8cd0ea5aca295f2a226e9a95313b4a4cf13715c4d4b12166d92320630cc39261a5524a998724e5049e8a110a514659572b64cc6893b10225c4989d3ac1292a49305189b196548af33c33c9931a1d4a89031620bf12924d350ce3ac5788511659cc339c4d45794910e24c5a88b2ce4a4bb9531061b62a694852a5e2eaa486d9574d44a5770af19ab384c9572844388b2cc2c45f92f2eead8a4855c512de6d8bf53c54cb98654b54a4468b110a285430932924d85252f3ac11e4bd491364a45c8cd10a2ac5f92314a858ba9234b41525f9353d41a45489939cf7)
(br 177
(k 8 31 0x1b61668187712353c2a4cb30e5dca892d3422929d9532e226e97ade60cab874a8a25e282a79432a64ed3d14f56c50d0b136678858a926e3346088b10a1fcb38b125e2bcbf09b8baa825444d97127654ccf4cc19ea2a5224e32c9b8b13d442ceb0679411494ccb38bf2d22e29e9b649c948c310626c4584e8969524a4528f511659867a7619ea989a8af16a6886793b1ea9787f17256cb709987531a30cad8b1504918b71d642c9a92924c29232c5799e2c42548b0cf40c1dc58a6e1d6b395326615254cb3a1673856c2e24c8b72cc428a34bcb38b98a931e9193b0eb3a4234b91353042cc4da66276a18679ce26aa490b1571665254f0db0de4d5290a1b3642cbf0146c3a6a5dc7390b59c9793b54c2cc9a9333d4f7)
(k 9 27 0xb55bd950b16659535a56c968eb13a4c9512663a43a523081979654b388112628465a164ec42d4901031a59533d412d66945a53b0995449996713315342cbf0932a6204b39d21d291afa1491d4ca99968449c979ea19e5c85f89384a86599e2ba5789312717e3a8f50b71ea40b2a6da52091aba1244094b04aa526db2a25ee28478d2284968cd2ea34aa484c9ea4ec5c9ee16a42836cbeaea1a4658d316e234b38eb1693dc5a5533421645c88534a48cd101dcdb04932aa092933c588b70b33dc6948199a166264e90db1ee2dc428974cc32c8b172528559671062c4e706d86142d3f0ce1dc528b72fc9e8851424b4ab92327612321655c54a9e4b42a45b99668436d3d16f4bccf0cf56c061524bf3ac19ebc8b525e28c5f8b72464ec50da139c16625c5199e688738d319630cf50549ce2e432cb11829a8618b31963a46d9a125e2c42c4d30e724c608832ce27a4da0609e9b667854996684ad8b70fe59c5c8c11d639caf02eabe9522645c92d179514b48b526a1529e99e59c40d5b1863047593a1660ee678654b311e33d3511628655d5d0b356c55867a5e16a7386896e19e9d8b90db3042cc2cd0b14659c2cc669d62e42ccbc8b913a5b86d982a78a989ab365f86789a88b2cc558bf19a28c5c8c12c42cca1a662de2dc2cc1d6bc9525f8549a23342fc96b522149d8b948c27648ccf1674d4458eb0cd39c5150b1824d9eeb8937)))
(k 9 29 0x5cc2fe2d4f52fc9683f8a332c4388f36c5795b13a5248185998e16e4d85f85f96e2521162b62fd412f253413d292765484aaa25885f9860bf254518810863a83fad660c4c94918e738a495d15f54c918812a25acb790313530c930e70b14d54307a96f32e514519731424b4479b654443915206206639492b624d4f29e214ad9732ce524668a31ce1b65297e1ac508a495624656cb394f2e24ec508ab1bc5c8c310e274498eb13623cc392f28640d0b1674cc2c413555ca595129a5fc2a4f531297ab612f5c494a9e1bc53ceb12f26a4789a868a462acaf12f60c4a55315316ea4891ace42c2ae24c7597f24e0deb3a461262c451a1612659d491531d626cc71351353d4a68518f54a43795b15e246b990b2ac4a42c5730d226c9a9832ce5b97e4ec35e9d95f50c16e2ac1f84f182ad87f15e57ca993305bd352a4468b91321322aea098e0ee5890b2fc31c8139c1611fc5bae65249a86f11e1a4152a798e1524d4a18c70ee7a87595629eb393b36cf7)))))))
(br 128
(br 138
(br 160
(br 100
(k 7 25 0x35a2142bc750c30bf3ac514f731c468b1aa653c2ae7bae220e998aba5e1ee1eea9a7617eb28ad9964fc41cd714f2764f4f30ab91e41c09aae9521525199d19a634b291e1465985490a30c594b89762e24e841cab2253b1572fc1b4b88d715d2cc6686513a2c65f95e17b4ec5f92332c654bea8a1662ca478830ab41c3f8579ae15ebf94525e32cb8b3226e2fd7913d14341d531454fcdb05993620cb796329e50c9f93b0b335c798c319e32d03)
(k 9 25 0x1654dc0fa4ca7e40c9393b2fa634ae91e6740b755c5786b3456112718e6585f4bab16b9b122ba9e8baa9e20636d43041d033443dd5d19649c63ad218e56c5b8938a8932a183529e2fc478591220c43e92a1435a4b08cf2fe1649f92327a11ec495b26627681aa636a11e4882863a87d0db1b49798b16140c69ad24fc489622344e83098e16916940c4d95e5ec798a19a61f45a58b1036c450cc713227453d5327e1849519a34840c2654f31c619430cd33c5f95b1e63ac7b84ca0e49c50d530eb4cc65af225e35a20ecc98e20e588b51163346592716e18ea98eb1e63dc9f891062508758a8a5e17953d0314225456d5d2a61ee9d82854f41c41dc10f34fc41cdb26632cce9615c436c449612b653c488390925e4819272666649f8d516a164d70588979ee6895314641c9d868a861454ecae95b24c41ca12660cd2dc999965944ed3f0344f70fa234b28bf16eae8ab13d3acce89da865e466a6e2766b86b9a923c55cd719a62423cb993d5dcc7a6e20c6586ba7e13335d4519727a5fcb98af27e32c419b92be9d89ba862ba11e9d95717e20c65ad213f16e9b8bb29657c418cb5e44ec32cab94719e23c4388335d712a62861123453718e2dcf70852ae97832ccf18e839b627e4ec5f9e61471b660c978b519a2ed3713656ca9857a464f4b1866a764fc07d4ed4f15e674b999e26ea188309d9b631cd71e632d032a41375cc9e8d310e5a46399e3ac1652f16e1322f6758d32fc2bcd713332c4bd5b047a6e31d432a63cc31ca1a4e13a19e36ca909254c5b96514231c55d453dcb3))
(br 158
(k 9 32 0x688b1ad661c1b15a475a5ec48cb28635c9f9071031d69b8c398b362264a19456849388b30257409d15e838f70c3a06678d12e6b499f1575fc5c5511365bc599271734bc0c957458cf7344dc86daa226ca29071d640c6ba6e33649c819073726445998f50ca9a7613731632ca18d71d230cab87f36c6a99b37206788f41d3b40c5f9272a64fc6392b1694bd471670d719e5cc6a9ad2eeae9370b3344748992a254c838c727e2fc9392b52c0af1a441c791d2334698991920a940ccf2e63ac7ba762dc4a9531962fc9f8c753c1035ccdc8f52ae694c394734230cc8a5e54cc0b2a15e25e6895e599532fe5cc34b12764dc8aeb5236cf70f54fc508c496a3a4678931864ec4bd0313b2ee604508e918e658a89a649c4bceb15d102254c696d16a2a49fa8631202c4d11b6c4aba56cb7857a06615813b2206d496b0f258c749b935a2d45093f1529b8748bf19e206d68d153c1ee5494f1164fc93b2225e3dcad9e6918b989f8f348d33062d895cc818f519635c839570e920632c9ba8e1524dda10755744fd2711a4ac2a5331865a561)
(k 9 33 0x20e36d6719e589ee55ca5836d7d4dc6984e88a32cb9899344748b332235c41cc325e9d8b4aca186dc99929e1a2958a785d90759c2ece91621d629e6395e29e4389312f2dc344b31a61926d8cb17e11e678d716922c4acc32bab8840c2748f16635d692ca334ab8a79d2ca897a7e0af3dc9793b3cc34497a4e2fa998508a7ace1ac7995312634c6784c9b63dc4a96d2e24fc658d711630c9395d2665f4839435e4ad8b4ac2a78d11562fc619b933215eb883a54f5a43a5cd1376d4574b316a5ac3a56d2ea674a293f2865e4b095b2ce31cca92b2a616753cb29531b6136818a296d2062d23dc79a9e624a58649ea958d70e93123ac9d9652c61a22fcdb1ee29e36d2b14218e5a86896e33c6ba6e97840d4f27e6e46889531256cb09792ba50d911375cc1323455d19635c4597f0648cf40ca38cd36a6e4ba8f716ea7874ae61d2b8859ada65440d6b16a54c5f95b2c2664bc8c7256be8136818ae86552f344668d5372578b54dc225612da1a34bd4f1855cc16697b5a17531d7d12f2dc40cd315d33c344ae88d1365ecb59ad3725f4b99772da584f70f73a4354668bf19e2d4688f724c508cb29619e199654f750c3ac7ba7614750d531e60cb36d3f0c71d2574a98d316632cb98eb1ee4fd7148d51)))
(br 148
(br 109
(br 122
(k 8 38 0xc08a99ae2843d8a527662cbc9852f65f4459060facd8b792d2764fcd58f72f64bc85ae6548530c396e5184790a2bc51d5f24624ca586392e0de41c4b8a39166484795aa79331560b71bc528a791624c558970932b42dc498a50f623c9e8c71acbf06f1165885f96607d08f07d1425289713a6b8ad0de2c4ab822cd759c99a9e2cc578a78f72d261c5594b5ac5f95f2ec1bcd302dc6390754cb29522ac4cd0b1662bc568bf14f2c4cb0a28cf8a91926b93327ea78af28e2c4358a99965ec69851a0e2ac4a949166a18b48bb0fa5ac358b31565cca595f1a641c9fa5614b274638cb12e34c4983984a8c224c9595f0f231c59c9741c1fc6bb322cc204254568a318e1fc3e8c2665490838cb30a1e43087f292519920fe23cbb1992c44bcaf0af2fcc3)
(br 58
(k 7 19 0xb28d728652442c658b295e2844e83796e20e58848d3f2fd4f28e2cc106a489516232ca5097292334a1893196324598fa35d3d2a648caf92b2866649694b1665244ecad0fe2745794730c16f17e618b15944289d14a9785f92f14935d33)
(br 162
(k 9 29 0x358e92661dc419792ae57c6b967063a5659cbc94b30a3352f2ec5b88714a504348930a918e6585d88a20e428509ee52c41ccd06f3a42dcad1a63245881bcd72bc30237a5620ec5a9e2d64bd3d05f28267828259c28d2f1625fc9e8d727e2ad9b1a35ec35cf327660c6f23c292b38951a61eca595d15e1e44189310e23caf95719e598b38c712f2662bca08ab9e625c6598b1d24fc6989353c1854720e5f89f93b2be23c4189fa0e3cc5185721652c57cf715720e33d5308532ca385f9071765e47b9624cc04f54c5786b91e5d95d19a2146593f28e16e6789515a2fc2166b8ad0f623c509522d219e4a86d152588588cf0f72b463a0ea789f99319a4b43cd653922ec7b8bcada5f4a58e95048b0324678bb66441ca90a935c23caf27e1ae33ccb0d720e3093353c53d2b3825254305889328e4ad7d16e14224c9d8cb2564e87f25a38a228bb1664bca086497e2922fcaf05f5072541e52d196ca820445594c3)
(k 9 32 0x58c9524c254664c288395235d4f0a93ac5056d0932ec2a5a51021521264aa92195255810931665249d09715e524551bc32a5246f5742dc57a660de20e4ac4e8a31a62fc559492545998b1ae1dc530af156648a089519a324a185513a2ccaea762ce9686b8ab20e324cb0c72842ca5f8ab2864aca38871963dc638b719a1749689d0a4a0e2ca6544b5672160d26587b1d22ec5786797e08361474a5ea785f8d6141284749814ac4ec41c65a9ea18de4cc850af0cf0cf62c11ea7aca6749e9672a45185495a2ca7b87710631c33c8596541c32c8399a15a2a814d4f28441c9d0ad0b741c10aca8690ee1fc4997e4ec95054d4f5945d949106a182ca5492d19625cd290b0f65043b8ca174ca89d142154d7266458b29571eea787f0d651cb99671561766b8cd12e224658329490ba4b4b7165694b592b2a44aca116541c53c23d6d1162849189316d25e52cd29812ac5958d1964b46b98e0652ae5b4bd92b12f284d28b2ad652483952a682ca6390a53c3b84a99a25c53cbb28e35d5d05d8cb2a46682d0ba2046b9464cc4e8551663e8458cf2c455c3d83e8cb2ca4bc5f832c67ae62bcd707d57c4fd232960d711e2fda52ca19535d534b41f4e953c2a419635da528e2caca8930ee2cc7b9071d25ac7d19ab08299331424ed431332d2959c10b694f32c32c50d8d674a494f2da5e42f98d38241c7d1d22c56519524c3b85db5214f654ce9a9276969d505905bac6549a933acc8ca99a2bc2a533142a085d9952d25349687715a2ac588b319a29e658bf1422bd671490614cd7d0c71991dc678a105ba9e6587919a4083e8548af07d4cd952764a8a79654f4c281626787d296284b390b53cb589d19231c578a0b3a20e7b8838fe20c558bb1670a120c3b96b0b728c63883956282578b9a7e08a799ae19e35c2a56727e41c558ad102255430d72a6999165281ae9d8af254ca8cd18e1fc648a11762c4c3))))
(br 99
(br 117
(k 8 18 0x2a441ca50a52fc54c9d0aa29e5349514f4bc9e854a860cd2ace91411ee4bcb30b716650d2b10b0d24bc5b8a906692f2154112f694a10e91562bc3a4a119530a5484ab5a08a9eaba08b16e2cc3e881294d692b095574504a11d420e4e8b32ca2bcc308f1075749793f13f4f477504611d22acb089b1522056515f1d2958af9412cc4fc55a861ee2ae58d4916e4f4a7ae60a5214bf15748c1ee838ab06f4ac5994317ebe854c4924e968478a50f24b49e949095284599432bcb5)
(k 9 31 0x23d3d0cd1d2af97f0fe4f54904a87f524ab0c35a42ad731468388397e2c6604c899f32a5dcb495d24ea987493d4ac30caf04eabea78478e92d22cccf0bf254ab8a499e224a985d2ca15630ca11363542ad0b12629e528aea7a2fd070d732454a8a1d20934f4ab8bf10a2cc9595f2da3555d12727aa48a4a9e2baa297b19aa08d78a7ace214ce9791d22ccaf9572a62fd2310715f19e504669815244a8d51ea48cb48fa1362fc3354f10b33cd088315e2ec55857a5629eaf8af8d730c282838fa2cd4d059cb541c9e92712621c518e90932bc41d410c34acbf94f50c1ae93a5a0b349c4495d14218c918a3136214499432be24e47a9612d18651549192504bd8a34bca38504549435949189332a0de7a8551432944b4b28f517e52c4987528aa981f54125441c5f8d7614254b307d59c2842fca912a2cc2a9855744bc5f8ab20e35c5d9aa0fa254254d514a41ca185299e48c2f88f17e2bc9b05992a2244d98129259c508a78fa2bccd08509b2946a8751662543b8f515e2285f8ae95e15ea78d713612a348a79830f65b4a18bb0c26a89599528aa08a78b73d48b05d9412964ad4f11616e3787f15e57c1f4549791ae5584796648c23d6727411ea386f05d96e18d2f17e2ccaf8b999e48cb38af9671ae5583f8cf14357c97aee29e525070831ae50c499671162ccaf2d4f709e8cd29e49d412863a4a59670fa35ccb06b4a28e927a83aa62ca36885a922cc41c9328e4bc438a199e16a7a85ba9e5dc50cd724652c57a7e2ba0b5186b389b06b1d25785a95629e9f84e91210aa08c094629e3029e85d1d22aca10b52fd070a31566b94b19e51cd3))
(br 105
(k 6 26 0x618e91422b4519331664a9772d6be8e931e2cc668852825cc5d95f2bc57d530bf1fc408334c316624c5a88114255cb72969593b11e25c7994f1ae102858cf)
(br 149
(k 8 21 0x5f40d65f96a2cc3e8810b517e59cb70eb20e15e599925ac3cd3302dcbf1667591624c2fcab1761161f42bc2ac8b59c74943054992508578a991626cbb0bf2cc614598931dc15e5a8c910a9784bccd204bf184b328e2c44e8cfaa616eb48a38ee17e5d8a3a961164085f8de5dc978a7a82a285b9ea2824bcb48eb14616e5992a7b85d8bf126524998a38f362c9f92f282284a185fa962ccaf9aa16f41caf95d0e65ac4994129e26c3f8ab1ea52c5988b17e6182a64595f2ee0d5070fa2cccb)
(k 9 30 0x41c3ac8f15e284a190b16230619a53cb6a8a50cae87d142658574eb61428cd70cb216b388596b3d42a65f90b59454d2f2961612dc5896715624c4585b99a1165792f1362ce999e62d241c32d0b2e652d3d042c6b2fc518cd2962b44fcf312a17e4d8a78529d63cc3ccb728e478a08a2af2ce85287591652ca392f62c3ccaf19314f534de9ee11633ea2a0e27e1ee45ace0bf2dc558cf20e2ec25cab8ab13624d0b2ce17e7992d2d451465942282a1833c858b7196b290725a3e8528bea8a4b533059cbf0a6798a2a0e2d69e8a7a5e52c2963cd455742fd8712f0d45947d12f5041dc3e96a2c2968b29ee6b87b84596e1ac3b8ad14f2ec3dc3dd332fc498338851021ec358ad12628c5593f14f4bd0b0bf26c3cd5b10b17d5ad0716514a24c9e8bb2d435d430bf57c1aebe92d2be52ccb3d41ec838cfa1629e7989b3064bc238518f308b16a60ca99ee4797f10756c5759d0ad99ec582fc278f322c978b519e1ea294390f32dcd704a9ee2ac9d95b27e1ee9385ab0616a9799d2d64f4579d620e254a108b32d85524ab0b620c4e8cd2c649c2fc6796a57435ca115324c2d48f0b556c35d3b16e0bf35cf30d71572d44e89719a2dc6a8de15355ceb0b51ee66c6a8bf2b633c498eb2bc33d770d510b0b29e6ab9772762bcd719eb7859493a92296b596716e3aca688f1f4355430ae92d1267b8f515e5b43794d27656c6a94357c6580c2b28a53325ec968952ba4f4919692d6938b2aae50cb6893b6a5dc16a7babe56ca2a820eb1aea990b4cc03e89d42c998812d62546a8f535ca2a923ac578cd16e16a7b86b99e5a52f0459e62044b8b70eb28a2dc6b8d5504c595f29617eb38b0a461494bc309852ce4f4c91491f42d4f507924c25d0b0af4cc334cb0cb33ca18e94fcb30d70a10611d22fc4e96a2dc254eb302a49432be32c588cf24624cc3)))))
(br 150
(br 129
(k 9 31 0x14714a324938ab19622cb086f2e61a2918a390624c5d55b15b3cca185945454350450cd13165cc48c991762cca68afa165fc29e224428bb306478533163d43e9730d63245597f08f3452f08f28e1322cc9d2ca618bf8c329e57c7494b2a2ad98e28e32c528b3286c384e8a134c16253ca527a658492a2584da847aca15e648578b11d43b8caab624eb9a82694c294521629e9d8505453444c8b29864bc4f4a48cb126544a693b2965fc438c72865999e28e171332a387b14a5dcad8ab504d48a785490e15cd098f33a56cbf8991661e4cf14720415e2cd4148c29e9796159c18e93a161669d82469791e28ea097130c79833d4734cb50d129258442d5b5ac1861493a5475045d85795634ca596729a2cd2b0c70b51d22bcb28810a11ea548a8a861bc8594b1435fd4714a2b4559730ab4ac142639762c42bccb1164ec7996f1664d81d22a44bcb55a453d491492644986b31c5885a96625e2ccb2992584c093b24e34c79a6e0f614a2bccf1421466489b0bb9b6658d314931c5045787519e1bc6995b51c56c6b13d2cc1f49d9770ba5a86d8f224eb384c8c912256ccc864a92618b58a0a8e594ca84f0f268cbb9870d65bc64a1605496aa08cf0bb36c658c914130cb38b321c6244ecb52a62d68587b16619e6194952c1522ecb98992ce1ecdb18e52c6197116629ea4a9a186292a58db14a2a436caf11e34cf30c319265418e5490e7485d90b4dcd7)
(br 109
(br 149
(k 5 20 0x1422cc5687d26663ca69631a652cc388308318e3454f2be32ca99572ce4dc5f8c3)
(br 164
(k 8 27 0x618cf11e25c6385991e2ccf508a2945d8ba94f5cc19e59b961942648517329ec382656b2fc1867ab7a1667596916b1865cd8514f1bc326b59a55141931424c9695ada11454dd2f17117b2e630cd695129e5d52f4cc20c9996b2c65a4c08c353429e4c9712966b4c386ba8a1932de61d9768459cc318953453d472c6132c08cb286a98999160bf3d42cd3729e674659433441572a5530d65ccc58a11262acaf8ad12e34c5d8af133316978979a229e7b945166798978cc8991766b8a799e0b23b86bb3a2b4164a116650d41)
(k 9 27 0x286b893327a3cca685a5431415ccc58792ce4ccf71a62de618a2854a4668850d711ea30c6893351c584a38c3102344cc8f72dc30c3babe13d504af857a8e48cc7050cb087aade6b95f15a2c5711a2658b58c961468ca18d3246a788595f29e5f93713b3a42a24dd672ea5b43e97316261c5342154f0fa595691715ac488a6937342594c4952294998a3a829786b9710f62c4af8b317e48c6390b29a1925445b5894bc35d43064d2f53d9919e312664d4a82123544e90c2b023dc6394d3129b9321a23d49e841ad65946189e98e2dc3f98516b13335c74ace0f71ae214b299eb9867ac2286af8979412ae2e2a295f1a2664b49812fc51c6899628225c294504529521d4d70a5664b38f3020cf314657c2d8ad17e4ccb395225cb718716e9183f8bb1ae6385f8a94bc64c5d90235e6889d8a2a8259cf753d531eaa78a528a534ab96d2ce4dc40891322164db8c2aa2326cc8c49661aeb896114526e2fccc8b595f33a58cb896d2e654d0b29a48cb0b022d264cdb8d72c25c47914f26e3dc678a108b14f604c39572e25849992f0a52ca29e4287d142a09ae1ea584529332cc312a098e548a382a4d753ccb0c31415bcc78d30cb1666794526e31cdba8616b2a4b882650b6649192f69417e53d2f13d50453ca12e2694c087d33a584678b7a86146504b396629e658a889e94a14aa196126e4ec58565199514585a513b332c089d8a529ac28508b330cd70af18d2824795f25e166b984b8b30fa20c25ca935c2bcd298e28255834ace2769b9ee6489d98529e2a2ca85494f504919753a57b)))
(br 121
(k 8 28 0x2ea5f94d14207516aa09662bc9595f04f4c9264505490b79472fcb50991dcb09ee1ee4ac9393d1bc192598fac98b710e62c938530a316ca58633225dcb287d15e26c3d893276a788586baa6515331620bf1661245a8eb14617ca887524e5047ba92978549021662dcbb17f0b755ca38bb06494135c3c99127aa795f1622d48b05a9ae1ae9798634c152a38b995b1262a4a49751625849593b3dc2fd8b2ae2565b85496a166938a9a9e1463dc7d34435c598d116a57c3b9952ee59435c95a8e49c9d8d30bf2dd37)
(k 9 37 0xe606b2fca08ad91e166cb9830f6584b993731e9386f34a5c44089b29a25e12731c359332be5992e22ca198115125e1325986110a2ec604a926658d6b18925c4792714622c9e92f296584d5a4e26c9998b2d65bccf9432daa0a9260c4bd770a4ad650461a9a2c2b28979022825ac9e8b5ab650c9988154c2145fabe02ccabad62d65488b524b094329a504a99ae204afae20c72aea48a9061a92a288b19258cd897730e65465c6193749ccf0b390a2824bcb53442d6638d717e69a1624c052d532d4c714634c55a1650c23d5f2661ea5ac638792965496f0bf21658c99a5e216498ad1621ae6189790233d4712f0bf3ad2309797e30ca193753c35c6387a9a20ea6788b29e4cccb0c726e584588a31362d4429470c926e25e4d8b156cb989796753c698cb17e22cc089ea465b8978d14ec4dc358c719648c9d88b28617e5995e2ee5a4b79c11d235c4288b1a249c4cca595b28249c508e90e95dcc4868927282678bb98e918caa8a2e256ca0933296978b4a9a0b30a12a499a5e5bc4bcb70d1514d68a0a4e25eaf95b126604a6a921a219e978a998ea385b8d72462fd8b02cccf48c294c90de1667a94d1d651ca293315e35c51d4950c16d4bcc5a920b74bca2ab62c4bb86f1265845052312350c18e979ae2923d4589891ae5154714a4d87aa6e1760b99a32a52f0ea20454d4d1165154918b3445149326650c75a9e18e4f5650b89ea53d3b0bf2863442cc4f4bf0b35ac4ed5f1534cc758ab1ec3246f0bf2dca396928a5349b8d72ca53ca4ace7b8a78bb1d65c4598ab31e49c5787b97e2dab795f19630ca487b9a234d2b))))
(br 160
(br 106
(k 8 28 0x34c7d1863445d8b31261d4344574910ea664188a31660e417e489c91742093d2d43684899929a4289e84923416a2caca0a42eca513a0cf244950b30922fc344f727a2944a9375d44bd4929e4ec2c9ee34c5586b0fa62c3dcd7057aa26649786b99e8185aaa61469f8979992a61567ba56032528818d714648826d4b2ea13697849286618578b59ae798839621e61ae7b92b2fc30c50ccf12625e5f85f9ae294699664c86587b9764fc5b82aca131c41d8b0a334c4a84aa8602131c990cf18e6b8f30d32fc890ea9326e42a84d041c99284b28ba9661326bb32274264f70b69663699d062d8855d5d17527e53c4889d1762d49794b40c658c20773dc0ae8f71244298e559421765887110333c578a509b2d40fa449a619e4a883b1630c5f9790892066b8449033cc294818c22cd69050cc71862cc678d71e620697850a76524990625a571)
(br 162
(br 116
(k 8 24 0x5ac2298321635d711ee185b119e57c9b9572a6124256a39072ae284be92706119236c36d33132284bea6e2fae68d8ae210ada8d8ac2ae8528b25b45c52f0db25e4fcb29573225e4b69032a6265d51715445c4bc99153c2fd032be2fc9f98e24cb095b19a29424c4dcaf3aca7817c499372ae5b4ad932428639421b653cb69612b66b95326612635ccb11625e9389b8a99b6858578772e2584668c72da54c938cb2b622ccf0c727e4cc6d92b1332fd072a436cd89370d740c839512a63dd3b)
(br 157
(k 5 24 0x234cba6e40c6b8b7322ce94d14ae492f2a20a95cd652fe254be9d927e704b890737254c4c96d)
(k 9 31 0x4fc5945946daf611ea78cb0cb2849997d1bc7044dd3f18e12436893aca5f4c89321612fc2ecd7196458f713f28e4cd071860998850c4a786d2a4c8819072124448592fa6889baa2093b32ab9652c641cc986113719e818d6206498a12ae20624c5d8a10741bc851a232ca78baa0e26e5f8b9a6609b86792628c458a12064cd754fd6b06d8d740d635cc638a333a594d79632ee51cc79270c740c7584299e5fc65b0654893893a8e55c819512c6dd9911ee52d790c727e33240d9f2663dca599156c10a6d8d718e40cce9273062cc669910a39b64dd610b21555d17f1795cd53083a7e57ca3ae220613213636d3710620655c8f1652e26baf26c440c5e4ab9032a2264db186c884c858a6e35c5fb6a206ce8819664fd2f18f132b68b289795e0b34bcc72a649c31d830db2ec40ccd1863cc15eb988919a2ec3788b1865f850b1e20e658f74ac2dc64cb28bb05492a2b4588af40c7b85faba9b9510af0bb40c8b0379034dca98922f65c52f04a8a923c63cdb1ee52c2064fcb8b2a97823caf6645f97f112674b99a22ba4fc459bb2a652c5b92f2cc5e56d15d56c4bc22d651a62cc7b98f2069581745b83528e254db27e41c2064ac8393f1ae28c6f2ba6383791256c7594b06f3dc18e37a4e1b6b28a51622cc6994220e12a9598624e52c2a57532d69165047a7e2cc594992fa6d4ce95d09327e30a6e1794dcd105f8d75cd3313713728d030d1099574f72960db23c28cbf36a2ec4d8c310624c35cbc86ea78528549ae2dc9999115a49c5988b1865083069fa6e40d5b0cd16136c5094f2fa674da8f72966444dd0355c32e5988f19e3dc53cd716e2fc9fa5e206a985788f2d22f2ab9bd0d624ca98b32064fd7115b1d66585993719a724d794f31e49ca98308579666d85b9ee30c62c36d9d1662641a8c3392294a10b334429a5089795e4fd0305f8d6798cb4acc9)))
(br 178
(br 149
(k 8 26 0x2a431c51c639b6428930db1dc5788b0db0ea5998e294558b129656c31c9b9765f4498b6a8e6fcc796f0be53d0319616657d270cb2069f8639a650c2642acc91161dc8189399628657a0e15e1321bc9b9071164fc938a3126316698ab1ac2ac7719653cbf16d17e0db2146987518622c8187d62c264af29e7989781f4c71662bc58b3a2dc15e524b6b3a194bb24e382b78bf29e7b834cdb2061262fa2a499054a6e1c4439124fc518c931c40c6da0e17e32c638b49922d4a48cd2bc598428f71b640ca51162ba5dc264c730c29297863a8e3a9d207ba8e6389315a294588759660fa798214c733431c8b1762442a46397713274c7493f2be50c5995618e618a18a32c62447594716a12661a0e20e658749a616916326e094a3b32332a1863b1616ea78cd1d2429d105a5f4b68c336ca1)
(br 129
(k 8 25 0xc753ca9192978d70b797553ca38af2be58d490a958453d430668c5a9e638c59b66f418e549832ee24c5a55f58c2a45dade1769d8478b313b35c5d95e3cc31cd34dc21654ab626e34d3f1961861626da0e15f5dcb493d1b627a9daba27629e6d86b952164ae86b2f629ea198f0893249f87716651c1dd732f256c6599933d8b33d4312e5cc3d8bb0ee20c5990b0a531cc89830a54f410628e67a86378afa6e4ec798c306794716631cae885186519ae166b58a493d16257d070712c22a44688906a1149d87d10a20c839910ca60cc90c92d651d2f49c55c1aea791e41c9f8e9192192334830d726c35cb30cf20e5858b0b35ccc784798e5e4cc8cb2b651d71)
(br 109
(k 9 36 0x428bb53c58c97943306114b58eb1692dd9933a5e4bd8de99a534ba82d2faa49953625443346d17d6dcae865c3a55d19a2b4851665e4a7aee9b82b45290a53c228b141c5256d1992c63ccd895107a1b4b78cd3265b459ae201f55d4dc62d4f1ee41d6931a644b682a53729e41c699d22a2dc8168771224bcc38f72e62ccc68cb18b53c2a4d720ea497d4ec15d16e524bb95a2444c8a519a9b96d0c92923354f1661d23b8b885a1a9214978d73721643694f2e20b7674b898b1ee53c6bad2264324e91669d8da95229e6582a53b5f4610a4a9e41c8b0bf99335cbc8cd1664bcc896d0a31e6a78c198e19e6585253b2f264d071a69f89d94927e05988311e14c498af2be3241e9b91765249b9529d81919a244a51b129e3a459a96634baac213b35c3f9932962ecb883b9ee16ea783a4bb20c4dd2f27e0f72ec35cb72f6798b193731c5241ccc5a6e5f8a792f1121dc23d433348386b94f20e65823d373662fc418cb2861fcb888b13b3dc838e924c6513b0bb92f29e9d95216453ce928e41cab97531e3529b8a793b26e5d4458cd1421bd4916d292228b48da654c895d4f42dcc3)
(k 9 30 0x18b24e5ccc994d2d235cbb8eb1ee214be85494a93893a965aca389b346166a186792f136574a198e16b3ac17e75a8e2ecae8d73064bc859610a349d370eb26ea784dca7b5a6354d0b356c33e7585487590a31c5b8c91861a4678af1422b4a1a4e16f10a4bcbe9521b43a88d12630d4f5a44bc5986d17633c33d0b19935c6687531a19e3b88a19e42c2fceb28e19ea18871861d41d4b314a45859848a16b6a920979d655c6496617f49cb09935e44d8bf9162bc49866aee3a4ad854a9e35d3f054a162165999616a6987b84297e1925785999a2ec698c31162922dc458691121dc698c317e6b9e631626e5f8f71370832fd2718b56c3dce910b50c27e9b92f10625e7b8bf31c524cb0b735c6505a450946938679d22949fa0e1923a4092195691d2744b08915246a56d4f435c14a648af96632c6192f1a642c5a442ca935c67dd517d0eaae8518b31861eea18cb29e24c698b733c2dd3f065b7a35c9380927a488b0b1aa49074ec3dc13b62dbd2e6654bb9633aa6c4da94f4bcc68a7aea34c2a46b8f73cc8395133257571))))
(br 186
(br 58
(k 8 21 0x2bc688c90d134c74859a1650c2dd071273dc618344af33c3cc859ae1ee1325b942166166a4a7a3162ee2eeae8cd4dc8395311652c930af19e41ccb0b71e62847b8a4a6635c9513f48c3cc9b94f16e3dcb196d0914f52f061a9e1667bae229219a574933325a4254311421d22fc518cf0e92552715335cb883b83ba4e9786689d1a42ba9b96128658ca496d29e34cbc8d72d24bc689272bc48d4b1072166598e0c311e1ac748b50c3524418b30e957cc71ae3cc29e9199e19e6589e9372c22c468969292125070cb4fc2d46398b0b25cc2cca50b33244c8578ae96a6b82bcc74dc192579e619a1ae5186495e674599860a131c4a9d21122c45a4af0922844b89d16a35d0749c41c9b8b11322d44d8831ae2cc3d95f1265449e8d350c2d6a48e95b503)
(br 90
(k 8 24 0x14224c3dc5dc932cc2cd712fa17948c3ad7310b4fc2852725e6383a4c767424eab93d26eb484dc5f8ba50c1ca4e41c5593f2860e4c72da18e978f31a625e618509614f417450a6625e2883f8be8de598cf0998ee22c558f319a0ba618cf0b41d631c5087325e3b861176334a1854a0e33ca50b31634dc9307996e42d8b52433431c38aba3ccaf0be8be86274849127146246838ab17620c4d8b30ba2849b8918bba6e5cca595f31c799521d2ae8334c719e5f5610a91b553d7109924e1524a96319a3a4ea95d4f414f42c2543e9c5166679073069393f1a624c49cf32d6a4874ada13731c26467a9e19e618f34bc49ca48992bd0306388392a3dc758b317e33ca92a26744882a45b8ba2062c8550a20a89d15e1c4d1)
(br 74
(k 8 21 0x2c65485d0d25e44c8a117e1ae5e483a66624b48678b71423ccb595f0ae96e2fc4e8819a2b185d15d2c2174b599917b05495e81ac6332b4840d631f44b98e2baa8881aae9b858d2317e624b48d71425e55303e98e2fc6189b9071e65b8f713aa4858d692669e840d37292a686da7e2065dcb98c317e2ae30c6699517e5253d4bc918d327e2928390b1e619a55c934dc42ca48509e63dc4dd071dca58c312309195e1f4a398e30d030a31491472a25acb4b165cc31ca136c5a44c9869788190717e5248309793f55ca8969292b886390317e2bc9b2861e630cab86394234c819ae1075a414a175031125ec27549624a19954f423c83aa6a786b8bf19e2928585f8cd19e518c30858cf19a1f44c81514a28c5092f28e1dd491074fc30d5731c2bcb305f06f20e2ac41863a46be86199a5e4c593d1435ccb586394a1432c26796613d2cc619ae14a2ac5d05d106688638c7abe9b8f340d27)
(k 9 28 0x9994919a2742cc52440d7d2f22664585f8b30e6244678cb0e2c99071ee309b114213336c598c70facc8b10892dc4f5510f712640c008a11d6544991645c4388993a41bc534839163dc638b71b622ccb07e16c9b85b8ee1b66487b2964bc7b8bf18e328328720d432c0c54f19250c49cb31272ec28cd712e3ac1dcc7081a929b85896e2be998f714f4bc7d13312722c838db0f64dc638f717e4bc32cb755c4cc1bc6d8ca40c1c8355f44dc8388397e4bc1c8351ee36c910cf12725e4dc21cc740c7589108336c7b8b7264324194cf19631c1a92608f28c8387b3264cc9793d0ee1ae858599b60fa4b89e8c48be36c9798e2fc5b85193d29e15c4784109e31cc98b72862fc48cdb32c7b8c208f1d24bc23cdb26620c758ca2fc488f733420e35ccb16e2c4a58872ae11e5f8a4a7a29297883a6e50c35c759662666d8f70378be334588bb11632c4b8d740c264668cb12e498ba54835ca888b0a92446584c99e41c5d8b249c2a44c9510628181eae23344e86d86d8169161168186599a2645f87b2a4a883788b122188298cb116758ca1d240c711993dc0b24c8cb11664c6b8f71b61443895119a6395e29226e32c998930e912631ceb0cf1261ae659571622fd071794bca90d75c4508f709908322c388932d26d86b89198e0d648ccf0e22b4b892f40c13d2645b8bf136104a90b6144508db2c21544e8712d217e748cb2cc1d))))
(br 164
(k 0 0 0x0)
(br 68
(k 7 25 0x4a897ad26741b62fd692c6ae98f0d6b08f73921743b903092184d884d2fa6f4a90951643e88f1322ba15e429d212a244750954f46584ab720c74aca18e915e22c5f8f720e3349e8d72fa4cd6d19200caba6a48192a58599)
(br 202
(k 9 39 0xe92065346695b29e6f4c689d02a435d4d0e91f49527e644d6b52234268510e2764de98d58440c23d831ae55c5799109a17441ca929e1446b8d30d230c951033345d8bf15720636c770952b4268469621c44e84dcdb28e30caf3a4255335f43624aa7a27e3a4cb0925446a4c90254310b260c2499f18635d7d36a1f4c69512c2cc8de8af0af23cd10e96e41043085d09a674689710b26f40d240cae9529e951192664c6849196c4824cab8e90a18592e2344ccb7a56ca790740c5c533068952185375f4a898d199324bd93f25ebc818e4a9524fcae8710b232ccc8c92e20459524a9d9392134dc94d3120f438999192578d1092634bc88a0db0818d248c5f933256574578e903492a2c8ad11abe8c93120412559927a549510a50f44e84a88a244249b92641075c47b95f0a94fc978716c4a8ada0cd0c4344952ba1a44e8491223a84ad711ee49ca693d08d574550950578d72ae15e9389d254a192f3726f48195212abc94f1d22ec668cb1925b4850770f76643a423c55cde9523449982eb32be8450aa1f4528710ea4f44e891092188abb2262416640c40c937042647bb524bc2645487d3a44e8678b71529e8489a22686d55d25e0e924ca91a250cc4b3a0b99bd174a9584a8824433d032a56d0268b212a749990930c4af16d2a2dc817e3a55704540d5d0ab33455c8b0452bc2a4b704c9d208a5487b25e2c8ccae20eb2a5610dab323a85d14a6f4575511a2428de94f2a26346b9072be214bd8af1032642a4b0a4e4dc9993f5e4b509baba31e4ac9b95e2baab8959d226e4acb51273068189589baba36ca997b2e266593034aba2ba549991d62146d96322c4ac9d2a20e909388340c5b8f31ae2fca9254268710aa4ac7b89d026e549b630c344551e63dc1c99916a4a8e909a579715f43a823c74a0655c2285495e6b49398d3321c4a5042a066b49f8f70712bc491035b42065487108a214c90bf32c254b88694bd69)
(k 8 24 0x6396d09913d3a5033221371527485929e18e958bf1573dc99afa137254b085519e2455d15d16f40c4c97119e644c498d2be544b696129e4f5a9063952544959690588faae9472ae5f44e8911326e42d16d2061526e53d16e2ae5f85fa56528ae8bf4fc5a42c9b92ae644ce87d35257423d7d3441223a49b94f5f4b889910a6749992f27ebc99909e9d2142ae8912c21d2be881ad25e4ce8d11d44a9472e24bce92be55cc89b910a2443a83a92b664c499d31a5e49f94f2da5849e84c94a344af))))))))
(br 145
(k 9 35 0x2064bcbb98112a4ec659910b55847a8caaba2e29985a9421b6d082eaa794a3d453c8386781ec9531cc19521eae08a7b5a24e5997b6042553f0c7206a885c4a111e27459927102614c30639071ee2344a8cf17e694c28da2a55d0604b3574c286b3542e629e819525a84e8c089d37a694ae9521d4408551aa5445a9a2023d4f2a4698f32ba5b4938c340c6a8bf1ee308549812a23dd3b015e7a85d29e23d813448386514a2043d4a90d21aa6189516a284c292207516d3d46d86d11a1ee33c638b111aae9a50caaba2757535a1542a465276c08b51812843546912431ccb14f2762540cb36cf529a40c2646a94d0ba1944eaea1b6528a78d125462d6b05792a344c706f285811676142a468aa62ee53d3f2242a4348f51731ea08e448cb1666882e96a1521966886919e31c9f87512461ac2c49430eb09997e61cb08b328641c6782644695eae9b65ac41cc309f8b75c4c695d2862bc3a89fac232cd11811ee49859c9793f19eed94720ea985285495d2bcc70619b631c6047a95327e534c18a507ad783a86227436d330922e24588135a2a4659c528423d3b14f0db1a2574f529a32ce2b4a29e24ca88ab27656c97850aa6c299229e05923c751812c4648ad0ca7144c84511a2ad7135a362c29951528397f2e64bca18bb26e2cc9393b27e294758cf1961b65f9331533dce9)
(br 169
(k 5 18 0x29e3dccf1d642c53d4920611e839951a25ac3f8bf18e1ae59c7a93b1b6514c89031923a52f27e30ca3933)
(br 133
(k 8 29 0x55c35c2cc658a5186b2a4e0d153d2f362192ca8aeb222ba52cd18d131c34493b0e16629e16a0c353c63d670b5106c585d9aa29ebf85a9a6b48991572ccd74ec978cb1a215b5a4a194b31d031492ae524a29665dc798eb10626c5a54f5cc514a78a318620c5f8eb2c6655af15b1aec88b3ac2534a897b2e225ec3855d691923d55d1a652d6b1260792d45a4c712620c748c915a2c4518cd1d62fc6598b1a234ca1a8e16d2ea97a6616b09753cb89772c664d2f1a213ab48d319a40c5189311e22c35cc319661ca395d10e31ca194b36c24eb4a7e2ca4ed0704eca90cf2cc83a9236ccf831c9924e36c7a95b2fc524548eb13ab48d0a5e1b62d5871651572d53f0992543d54d06da0e34d4f05496a2cc53cbb19a818a7aa22ca5acd492f12a5349f881a9eca8c78d31b660cb99571925ac3b97735e0ea5992f0b333c2cd3b24e68823cf52eab08b58b31b6544bb9074cd37)
(br 153
(k 6 20 0xc90ab94aa6ada5c46a945362978eb196654a88d32c24dcd48d69712a26c4dc9953522c46a8d3196584c3a7e6448392b)
(br 97
(k 7 25 0x16b30e53c5d90328a2d4594819d22de3c8970f22d457a0e11e4e8eb29620c51cb71662ecb797f1a29d849a8632d691a63cc2c8991a12d60d2274db1633a44c8d512a4bc51cc91661327986db226544ed4d17e31c3f9ae1ae14634d692863a46399e0a129ea38830b256c7496732261c5992f1d650c5f8cb19e2ca838c713265527)
(k 9 33 0x588d51675344189b2ee24cd11375acb28d72f6284818b5116644b997115e2cc19e4c86b9070b1574c88f52e2544a197650c748c928e4dc3a8ad15e34c678c083bad2b28cd1372c428ccb1431ea83a9e6d8b48952a22345d8ab0ad0a9264ae9511765a4c285512aa49022e6528595370db525450c91ea25469a9604a99e2c4db1ea5c4b3028620c9b9bb28e34d6935c4989b53c8399b28a2ac938b319a52d031aa07baca33c2dcf51962caa19570a79eaae9b619a838aea8a29e3d92716514a614b195d28a49ca585799e8185b87b15a2846692a20653d9b02554f36cae8eb1e65cc7a9272c43acab9660bb40cd522c08a0d7204b58f61c4398b32866d44a847962678af2ce4dcb9977035d03524d5126292698e91e62dc758679ee5a8b18254f32dc648ad0ea26c578ab28a33c23cb50535fc23d271aa5cc35853c8f24ea18b305aad24dd031a632c759a29d8a78bf4fc6382854729628e9b8b31472fd2b08f2061e4d48d70d1206a3b2a05aa92b9977036d57206b69272ee4ec524b6ad25986897e0b361ceb02a5650db5a4c18a12eaa49571d6a29b114530eb185aa8e1693554d1731275ad5b1b116a3a4ab93b312a8836d7320631c6796353c14536cd698d14a324a696517e26c51a9e1bc7588196660cad8f723c1766d9450b29b6a795b0af5ac4eca79ee0d12ccb717e13b26473062cb329ea49d658c29e819932d63dcb19830d14ac53cd51921665f86d99e1cd694dc2cc53c36c678a29567b96f2f6b99630bb2deb395127e60cd705ad031562ec1e4cf1d61d69f8bf1ae63d691b616b40c9588199e2fc6b8db29a2547a9521643d4c91456e4d48c1932c8853cd11674dc5bcb327e4acd892716a40c578d73cc40cc298f0a2a06b99a5342644c38f56552f))))))))))
(br 148
(br 149
(br 123
(br 90
(k 8 20 0x10731c0de31c5ba5e62ca19b64cd630be4bca494d2feb99472fa59c99941286b684bcb71d650cd50ccada6686bd2f1d226c7998b26631ea48798a317c5a56b28e54c5954153c17631cdb28e2967985f12f5cc4bd6306f2acca98b20e4ccd7097aca2cc5c89b39a3044a87f14f0fe50ca398f12ac58c70d71762dc5586f55c99aee27a286378a9a8e5acbb87b16229ea58b90b30a120d2f2667a8638639062b43b84996e254b78cd0c70ad334db0b492620c798a35f458cb488b1ea5dcd78f31ae558639723365981624aaba2acc12bc26c2864d98e204548770fe12a7983b9162ec999ce2ae294be93d296296a396715e6bc28d432a62ce62ca394953c2a5631d22da6387714f14f3cc6096635cbf)
(br 153
(k 7 20 0xb935c9a8c128e1d2498a085f956738ab9661ec39c599412dc5046b9e653c4097e35cc79450bf254a38578a2ace1bc609562cebf86ba923ac59ce710224c0fe4594217e28d430b72cc7aafa29e1bc324d736c3ac518db1622eeb98d52822a66689b30e156bf86b9662e45301aaabae6282a39672fcbb8f529e36c7d)
(k 9 30 0xa39830e2324528811b6594b39532eec3963166544a7aba0c72846a8a78bfaeeab82ce5996353d650c6acac787999530654ca392f544594f512f1ea54cb087f1b66b85b9ce29e39ca88b31265f8ab98f5254b1462965cd4d2861ce2c65fa6a28e378fa29e50c9e93528e1dd6f15e25e6042ca2e43199d4bcc09773363127a84d9262bc5194d28a31264cf32de2eed19430a19061fc3b8d716e5bd531811ea1523e95d0f359c3d4d70c2a3a9e25eb985b9ce0fa2baa98f32fd690d71b6336b38c71d2126a184daee58d7d0a483e9423ccb38de1d259c398ab2fcb98b35ac2cc2a5530f305b2bcd398310a59ca38b70af20c2cc5b883306638324af39c4daba17326a54cf31ce51ccd16735453c758e918e378419532e65dc3587d3222cc1bd872ec306a397314f54c5997e2a6a18b9857afe126d783f8cd3cd6b1832a617e3fa961472fc7496720e26c418e767c2bcb589b35c09e16d4f29628c638cd95e1e62f86f14b35c8390e3065242e61f4b48272fc638d70af51c4989d5ac2847f1662fe2b8b719f3cc2bce70a98b114624cbf95e2ec7387d166bb85fa9617ec38872ac2146b9471362c43cccd1aa2ec499832a616919a579531aa61cd1b3630a5585d8b7152b985b8932fc26d4b1cec79160a50a119242a5e3cc5f9b51265bc20c6b9aa22c58d0717354ca389786d18e53d771776bc1426a8509165786b835d2f15e638eb17e22c8396f14951c2a4f31dc31c2bcc117e2923e97d0612946692a14ac084a849aca7485f54750c2ca53c4a9262d6579662fe4bce999f35e6d4499472862965a4d7a9e35c579b612a1634bcc711650c6bcbf39c22c7585797641c5f8b70a108b2ba578bb29e19a978b731c184ae9b6192284b351541)))
(br 115
(br 69
(k 9 29 0xe909d5fc2f9d2af8811351741fd4b0f21625482a47f25430ceb0499865cc4e8eb4f46a8419921626683f849b0e438618de0fa3241d6ae9964d81fcbb09d0931fcab31c57c5853332a2be74b3e2be30d0716763c51c1d252c5f57c66a821625b82847f18e3585582c4ab3a451cf32d20a2618eb15d24c2fa74a0e0d6a08648e926c334798eb16231c618d5284af0bb12a454d708928e1aa35c65a662b6d7858a8226674857b161421cceb18e16e274a3949296618d782799a2a4558c715e4986a93d2ce31cf54fc1d26083794d13a60ca387f0a14f4b38cd2966183b9aa2ce5b8668d61266385fc771423a44d97610a52c5d9493d45249990715e52d630bb1866b96a0e61351f45497d15e354b688716e11cab15a1d4214574e915e0ea5693f24c3a42a53351424c9506a8fa59ccb147316134838e95040892a4569561ccd703306f2fa4189531e4fca38b726c35cb50e915a2ac589671ae6184d8d61522c42dc9b3acbf)
(k 9 30 0x21ca396716220c648c21ecc784497221425410a9984489561c2ed492fc648fa17e4385fa9612aa083369995f2fca393519252d430a3a822148a93526c32ca102f9351f4c997d28667cc89675fc50d3d0504891f4508d50c935c8aa5e548608c92663a46b83790e3ac4d93a0fa254608d71923ac5305b93a2ce9798609d30cbf9430d63245c8d71125745583e9764081f4a911a2844389b1562c45d8c32826681fcc31364cc5c8d51671625245697e16475855a863a4358cd095214254a10ea10e5d96a25e097945284830f63041f4a49450f24f42393a1065b94b0408fa2845b9352fa17c2ece926cc30e912f2754114132c2743e8d608a90621c3594217c548950fe504608a60ab1822e45312a44826cc32d41f4bf1410c32eeafa8663867c7d0954cc668b51d23ac59cbf3161bc2dc6b1411412a49b0ab50c1363f88a93a50c508cd1561bc399861863ccc58d71565048713310a21c618eb2ba2344d8b919a2248109d3242864e8eb1522fc65973282224c74fc30c2844e94131e2c47d0589429f84ea0e27eca8638b2282358668bb2fc17ea0a862a43a426cc715218c2c98f0d60d65b8ab06f50c254a197e5a83e8af8be334c78a920417e62c254eb4fcaf8670fe3a45da6649851c609a53264fcb991513a31c4d8c93a43a46b17212a9e83cc6192a4fc2c90722a224cd1760de548618b122a2ec5495d1d25f861a5e1412ec2a49b35c2d44985fa862c435d5d5a450c454e92662a45dabe13a162618b915a26c448a9176b383a46398615c3f8730f6354148b916a2ac358cd11235c4d8bb284af))
(br 131
(k 9 24 0x4a88b0d72fc2fc28c9519617d4cd670bf5acb70d70bf32c6496b1a63f8a093f2ce2fc2fd6b31c065ac631c45a825b8a31a654c5f857a865fcb393f4f41ccb50a310a6949e8830ce1963c89b16b1cc6953f11635cc30c3136282304d32fe2826588116a16e7588b0c35f45195f0952fc870d717e08b2ad412662d4b18eb0ea30ce908b08b594b599a13a16a5b9870b75aca18a198613a224e90bf2be59c5a8e930e5cc750c19861865b8d52ca5acc387b1d254d330d317e66830cd31d6594af8f5196224874542be748bf29a604e91863d4a69810bf31cd30c322c6a53d1872840fe2bc5f94d27e6396d574286504c76743a45f8fa17e21d8b0c627e30c771772e69988116e13d2dc2d4e928218631caf2667589e952142659260de10e398bf2be2be458a315f2d432c609732be34d1530e0e6b585f8f615e186698b517e5582de6195e1f4af9732ca28c558da16a5ac699330b25cc9e9410e65b8a385b9a617d32c69a2ac98508b50b21f4770749a63085b99a17e2aca92c4182568a51921d47582b8cb28c3d85698609328ca116e13f28cd70891ae3ac2544997e30cc70a28de1f4499522be668428549828a8498b784aa2aa187f0ee3a417ca519a2a4b38b714928c6b8a12d433a254932863343f8399425885184198661cb999315616e20c509a62142acc913f2822d4cf99314a2dc5598e0fe65860c6f0fe5ccb599322a67cc795335c504bf96f1921d4b58399066948a8d70fc514a9274db)
(br 69
(k 5 22 0x454ab59d3f29e1ccae87f04f52cd70d75242bcc314b55c5ad3d2fe2146595f19a0fa498bf1d2196588bb)
(br 117
(k 7 24 0xd30a09d234c932a658cb284e98615e32d152ae1d25a98e62c1ac5b97e304418d51f4409772ae21c4d89508331c6984495e112748b50afa9e31c74a2a22a36cc30a12c52f05044490e13a6198e28c3d96f50c62c49ae616e0ea31d1527a3345f8871622d4658932cc3cd33)
(k 9 28 0x59c59d2f10228428222a5a96e4bc648b93421351fc9783392f2ccc30ee22453d3307752428c8a97e1571dc4e9826b82552f2144ccb107f24c5941765742d557214348d785f284cf8595633566bca999d1d2a78aba92282a28b30894542249504182f17e2b4599492dcc30a351d2f10e1665cca19266047a84999633a0fa0931f48317ea785fb8216ac186b1473a4a29b32e61bc20c74ac629eab82d48359c24d3f0b514753d4304996a8a828c6f1d26bccd8870b516e4548330cc70bb0ee09790632cafa9e5cc3596307f30cc70c350c5993327405752f14b53ca10c23045489794630c1f94720452cf52ec25e3cc398772d64cc7d3362966097d12f5cc648ab15a142379121ea2845996929630ca7a7e16a1bc95053d4b2dc648c714b2ec06952ca193353d8715660c5bd6b2e61464cc5a8c94fc52ccb28e296a984fca78b32a6a58bb0e219c398b78661bcc30c70de296a78399862a52f274524518771661ecc383e9492ac358658de2d4978a1176a08638bb2fcd705f85d942304668a94bcb136c17e2d42254135c2986ba8e4f4d59c12ee62cb299d5a45999b342294aea5e3246689798617e5885aae627a5b89304e8a91762545b8631564fcd728654c528a316619a1fc7710a30c2d46199b2be13a8a96b1355f444ace0b5454a18bb11257d4710e24cdb05491263c5988d13609d36c6f10a1ec498b72ee0892fc9510657d3305f92617cc08cd1124546b98e1532245f996578528db0578d7254d096b4bc508810b39b653c6b96e24c65853cd71dc454b3a8a25e6386daa625eaf8a18b3a9e2d26b8a128a52c65a8e16d31ca78a60d71bd810b113f24cb28bb1366046b98605b93a28c5092f14a2ac5a9ae2bca688329225e284db11224c5d9ea1862fd3305a95e1fc338d50ba294998890a62c449aee2ccd3))))))
(br 131
(br 109
(br 107
(k 8 18 0x29e11e2dc43aa60ba378ad0c118e58c53ccb59425cc915333c1dc53cf51ec20ca9ad60d228632d5311e558bf13f4fc8a96a57422cca8974d428caeace2923d8aea8a0e64ec630de58c14d4315d2763dc4490613a33c518b50cf3dc50cc708325d4f5cc28653cab8b72c65aca29470b60fc6582ba7e4ec9d30c17e6388719230c608cf196858b78a90c32865a91511216a7b89f8fe28667d470e933eb585a8478b5275831ad58c23c6185a8fe17c5f8f759c2de2b49716e2acb588b28a5fc336b7a9e2fc9d8cf152378938b512e304638bf19685afa09532c53c3ba9217c196b093d2ca2925a99e0ee479430c3284574a9a762ca30644a7e32a5745516519454d4522a2fd41)
(br 100
(k 7 20 0x2b42acb0a822ba55aca17463881216478574a90f6061525412941bc3e94934a2a41f58524c11e10a558fa1bc658a327a1ec7f0cb08331c4997e11e32814c9d07a6180fa5588129eb281f4a9156c28ad27a24ca10c32822a8c1056828cc130d6510a2843043d0fe2fc750299422b45f8ab112294548cf4d48a8568c30fa09c448a51562fcf5)
(k 9 27 0x11e2f65149e8668c1196a39ad2fea78d30ce1263043f8a561455861b0e59451d6b0c32fc3d41eab19061bcbf893276594b505f87f29e41945142594a6aa60eb13a3346096b2fe618b54d416719a2fd6b2da58c514c2a9ea387b216594d89872a6af8be85b8a31472d4c314a2daa999130e51428d650bf1ec10631cb38971565ad5f3dc0f6af9120a55e50b5242ae3385a8f52f61bc4f4a3986418a390a29e9d93548c4ec1eea788a8751f41fcb513d2fd4718161c6055f08aa8eb390b0752165f5490a90c351c428bf1121d4518a5216338a48f6292b2aba0f62a45b8a516232c4596f21616a5fae62922c62de53d6527623c58c65b2a67451d1520c5254328aa08588499952f25249e94530c459932a65053f0bf1a628c668b50b52c4cf16751ca323c93957276a798735e2a62f9731ee14753cb714314f51d8f15625c6984597e3362fcb51472ae2545a95f0c34d4659730deb78b19652ba678ae82faceb589e84d4be95d51d676a430d3f0508952ba3d4a38bc9673523d48737e55d5f15667461467a8a28ac88a51855f49e8bea6a2c6b5a922ca184db89514a2a4e29512d2674d497d27e57458d955045f4c383ba9e16abea9255c9f9435942faa49ad28ed18c3b6230ac081a4611d45f5792d65445441847519e6b47492a2ce1124aad22ca5acab085332a08b285a99d15655c3aa9258c9d9412da254bc94757410ea49792d64eca39412465f4ab9822fa16a7ab6a0c2334a50a095d5b4c09ad2ca5e5950452925041964ab2a9eb1a0bf19eb28a4a8218c9194f0f542c2ca6094629e574cb0975cc1accd0871262943a942282588858bf59c20c6596f0ce1641bcb53162fc668b130c33cf75fcad)))
(k 9 27 0x1ac8b025cc31462ba9e9ce54cc18b49a6112668e91953acafa8e196338275691f430d870b49d659d6b0c31a65a85b9ee04f2b4528b72d654c6453333c3d86196b35413a5587396e21c3d9530c161c679691d24f454d6b0cf27e60c398970b25748a8e917e618186ad98f15e4e9a6127274c197315e20c608870292dc4d86911534c34c67a7a2fcb50ab1367b9ae2ce2ba51c499ce2ce5f8a397312622cc88e72cea98a38ce0aea193d0669ce54c5f96a09b2042fca1a662dc6495a1161ce112559ae1ae998c92862759b0559ee24c6915304495633c9e98335d6b01e95632c4995f13d33c2c9aa1927584e8f615d33ea396314526630ab185d5e4146b1856996b9867ad628a33d4f0cf08939c7b99a16e33d870bf1ce59ca78cd26a54cc91630a5324a18b51aa514eb02bd830692a65fa660de5f4f70f727422d0b0cf07742cb196d1ce61d5d08b26c43845a9e29e1fc5788b2a633ccb35c2d53d52451c9e89eabaa086b85b9ce519412be5aca985929e2bc6a8730ab2fc890cb2b49e90b28629e1968599227a4ec4388f15e498529d616e4e84499a9f95263409d5046f11e24c50ceb15d136618a097e0a0a925ec5f8ce886292749432c22b6a98a4a7ab28595416542a8428a49865a4a18bf27ac286195d1d28a8304c359c284284e91522825284da9a59ca19951863342a8751f430c4543dc7d57c678bf4d414654cb39867a9920af26c6187f13a5a8ad91605a91e11e45a162bc5f8a308916a18c698a928610c3e8970ae1848595653c53cc335c15e35cc31562dc59c6997316e1aca78b512e3a49e8a92743f86b9122923a5411262865f8cd2be9f98e09d0b088f106618cd075152998618b22be5a8beb52266568a29d216b2553d51cb299104f5e4919734d4b194129e634b1))
(br 122
(br 167
(br 101
(k 6 19 0x6385b8ad35c618a30532bc1fd3f0a91bc998579921868589317e24e589b6184519990b258c5488f10e3245893f36c3788b12631cb30d72ec8a8d3)
(k 9 29 0x3248d1e62546a86942c4088935c4e8bf98d2c67b86b96e17e4995f18ea49432460d71ee598a494542c5a5430b34ec2ccc708b06d2fc4a96f2c64985babe48d5315304797657c4aa92a38798599ee9781927b9661925b88913a2c442c63ac6354979475ec0bb0d72fd0b1e6a48b12869983245485997e354a490b2667989312e31d3f0f70bb13c458b513a25c31ca328e52c328b12161523243dd5328e2c4938c72fc3cc859ae1e642d5712f0892a44e8d524e52cb38a112e2163244b9ae2c42ccb71ec3cca3863992bd85f9674541665f85f9ae9f86b8bf2c252caf8b10ea5a44e95128e4a8fa08b35c639860ad06717e1e45085d35c9196669828693875054976524568952ce0ec57aa65cc4993316228e9797e30c5182946198e3248f12f5fc1265f864a8ebd8a39a617e2ecb303a89d0d221c529762c45697b12e2bc51847ac6176598d78de1661bca3ace12e9981f58712e2044a93316257c418ee1665a9ee0a50932b4bf1629f8598b397e7985d863a8e28c9393f1862fc698b51e65b8c48db9472fe5acb196f1690bb6644a90625a5a8af2662fd530ca5e4448cd9730c306915a6b4c39893322249d9762a54932216e21c3d8af5a4998bf5b46254b16d2a69783252d5441422ea8a2d22a49d9512666044b94b2deb282ec7116e1e440895149224998b99922fc3789725e30d4d16b1276347997f55c17e2ed492d2204438c312e2aea5a160c62cca393306130c978b987a0de578c3a4e2e664847a16c98b72c6534d788907e1fcb98630b22d4a48b32a64cc518599520ca5281f15e51cbb0bb2662cc1769687f166618c925c2ecb485d96630cbf59c524b79572964ec799633265a45345b58515264d4517e1862a44096114649cab8af50c42c5247f1492ec578f72d453533149326b2afa16d594be96b18e2fcc79572a66653f35cdb))
(k 9 30 0x4597642cd705f96a7b89b05792a638810bb23c35d2f0b528e9f85f8bfa8ebd85f99210b1765a89b28e378578da16624c4e8832e64fc58a6a34c2ec2c45d96a79849dad56c31ce705fc9f9b651cad8d525a54c648bf35c498d317612a25c418b32741c8d515628cca8bf35c699810b21c4918791023245c8af1629a8c70d739c979860d736c739960b504996a5f8aba664ec6d9ee043afe5cc5192f16e5fa4e1929f8979a61ee4787b93617e4bcf30c2a5aa38b398625e14b25e6187b98e0c2478a50d62a4458af17e324db0c917e5bc9f8d318699804625cc30f65ccdb1162944d88d1923545f8d315e3a84e9331fc798ab88115222c7b8d50f73242d4db0b531c4785aa9613a618b798f1a65ac5fafa49d0b08712e274618a314723c1f49692742c2d4479ee216998af2ec36c36cb295e4fc548b711e4bca58d318e449ae0fe49ca396b13a2ec5b93530e57c9f8d356c57c2fc6198e124a89733164cc167324be8d728e9989d2fe3cc4d8891263546395218e9f86b0d7152479ce0e728e54c968c34cc4cd350999ae55c5b89336c54caf2be34c938c732d490a914931caf88b1aa32439caf0e72c65eca38a510e544a98c716324c459230ea2c4bf0f749c3dd351470b50d704225c34852a8e5cc3786d15a1d4558932fc5090b16257c1bcf726a5d8c915e23cdb021cad36c2fcd74fc16f0a3274db1566b92319222c18e4793d33e48c5c8ab2a6a38a392618eaf85695e1265f8739622de4d85fa161ae599860a928e4b46188b1622bcafa6609d30d350998af11e6b9b649c6399634d43))
(br 158
(br 97
(k 8 27 0x2d453461d5710b574a494b143116a38b78fe13aa09b60da1426d92d31c36ca5a8a6b849d672a625a5a9690ee504d72f630aa285aaba282858b336d4f14926c1fca19ce2926a828c37a6a1645692f29e2cc28623c284b32743f9b61dc9506d91e57831cdb286698a790b15e51ceb0102608b735c5189a95e48cdb19a3acae8e732c06593ab48d325e31cdb1aa4d45b89b0ee15e738eb0cb48d3f0e715e5bc9f94f1d622c858b324c35c2045b95d0ee334275272ccf30db1d63cc9792d2ae6046b88d1723027397e15e1ce2b44b8b51361ec3ac8308f36ca28c11a64a847a5e2cc858bb1e658850cbb0f232c6b90b1a62bccf)
(br 69
(k 9 28 0x418739ae56c608a1173164588811561455244aaba074e72764b4294af0a49763585d9420f62ac588c914a4786b8bf19233c9b0d728e48d6b2a44985b9e608f4d4eb0f725aa78758549ae284b39230e71d46494f12623c79a7e0934d5431d225a60452a8203995d55ca092727e325490d756c5586b97e1ce519230a797e4189686b906b386b8d624c254a11733dc7594342c04b4bb1522d460a9261c54da142c1dc5daba5a46485b15e6b93f16e4d4758b68b729a192ab86689699e51424cad1023cc2b4b715732453c7b54c5dcc097b58430aa78ab2f65dd650a2b666854324e16e42c42d7359c59454c585771563cc5b9653266bd731531dd5d17748c59d3517f1e6b49ee2ae2a6a787b95e2fcb49632f662ce28eb0da59493a825985982555d1622844986ba6a1ac748d539ccb0b30d70439ae3f89a8cf2ec4984a8b52fc2fca199a7b84988325a2fc4d967142648970d749c49d631961422f226cbf1563a426cb519e7386ba7e1665e45e4bf29e32ca187b1d229eb19d612a49cc29451aa234508b503d1ae0c4d888f2d264cbb93b29e1ecf725a50c758b319633caf31c1ee3cc518950bb334d7897162304ab93f196a782a53f0a92b4bf0cf1dc2fca298349c5ccd78f72d235823c5ba9e2c43f8cb20c6bc3d8cf4d4254508a51920f6a18cb31c49c32ccf3a42a49f873106b58ca8bf127194254cb292575410691062dc748af1262845693f2763cc204f72d455cb582dc6b0a21454fc418a318e304408a10dec49355cc55d670f33dc54d3b13f15cb1852d6549c2caaead20bf62c7b28619e49c0d26797e4fc5793b2d41dc508bf11e85854cc08812866b4c898712d5956d1d249c4a85cc43aa6a294d0bf4fcae8605734ec594a1a965a43a50b10b312ab85cc512963d84489d3cd4f12d14f35e61cb097919660c2d5572baa9a8e157654b693b25a15eae8bf29e5a4b2893a921954135cdb)
(br 90
(k 9 25 0x7b9433dc3c92312a3344b8cf14a2dc5f849ca08d525a294d717e4d4a31625485492609a9ee6b95615224d3f0d71424ed0b0a93ac69854cd73cc2c642c5ba923ac5254b2d254c91947282a781026789698742c771534ecbd95d12d1bcb18528b625a798a4a9610b35ca10c11492fc5093b2ee4985d95d2f662c5693b15355c978d524e1bc79a825a43dd230a11269a83b8cf34c29e799d617e9f96615d2ae61cb494b17e50cd71572eca78b724658c26c21cd714a1fc42cb313b2ac20cb728648c5f9ee16650c8587591e498254d72c6938a48574d41265f9ce25e15cd30b333c9f98e0a52cc3dcc727e3ac19a7b87a4bc698b10fe274678639ae166c287b8e749c0ea7b8cd24e3b8738e6182a495e0bf0492ec9712a2ac408a313a09d1dcf71260be2bccd04b87f3dca104baa663c9a89a95ea18d309d1491d53f0831262845798e1ee9d82ec254a92cccf0b12dc31c5f95d10e12a1fca936a0d22c8da86213a248a30b730425454b2a5342b4ae93b0b23a83a94a182578c2ad22ca10e549420a495d2d62a4b29836157315d2ca534c49612966442481bd4953c508a969453c3790b24e51d870a933c6bdb1034aba614678ad5a4575952042744ec9514216432a8224e5253f07b29651ca48cf2e64fd3535cdb)
(k 8 28 0xc9a8a4ecd796714226c4184796e2bc36ccb2861d436d2714534c798b386d89d12e2a43289516e10d730419b6b48f313634cd70cf2946a94718532a1d44b84198e24c59cae87b126b286ba5a1526a8a30db216a1850936176748bf14a7b86d86598e58c798d513650ceb36c4388f1721e63289b12e2dc5085092a5dc468b10db32a3a8cb18d34c5281aea49672ee23cc38972765ec938f319ab9a161e66a86d97e2c6758c71265986da46077594c698114a56c35432c2bcd72761d6ad8cf31c2a435cd52b61342a8cd1922c4568598da0db8ae6394a5bc611d2ae8604a39aa634478e935a72485a9e2dac59430a19ee3525f8b731633c64cd70954bc574af25a0e2b294917b19ea793b1426d82862a44bd7317b32c678f317653cdb5947389528e35cda8caa0855c32d470cb35c968e70c7355952924ed5316519215d2fcf32169f935))))
(k 9 25 0x649471465e44a935106a993b1452ca4d4a88c11624ecbb1362046b8134b333c37891ace7b93315630c8593f05f8af4fca386499618554c28d9b2962de9f9832ae51c9a8a7986454858cf1474ccd70b79ae418b093f2ce2a66b8b549cdb1470379866393f1ae4cce7051d952cab6a820a78ab2827b8bf2cca38e707397e57c3b8a9a9e2be518eb1662d6558a185f9ce3243a88551c6f5410bf49cc70b51ee9784cd5312a5744e94125e568a19411165bc5692725e2fca798615a324c089713a1bc3e8851bd514738274bb31ccd94718650cad99e18e3accb15d2d618e9794f06397653c6f0fe26a67859a6618ea08c335c528d303b8b50b5594308c32826b86b89a57c4785a97e3042fc931923ac294cb0f72542e62fd4f1ee30ca589311e4bcafa8a28a28ccf42c35c64a7e19e18449c528a12cc358b50ea3042d4bf899976294578ab2c633cbf0a520c23c6798e15e6582fd2719ea18a78c68a78d2b0ec99bd5941cc9503e976ae8b6b02296b185696533c64c97a8a0fa1162d4a293a2fc61a7e1455cd670d7ae6ab85298149c1865a8bb2ca1d49d9672ae294c094519ebe8174b54b46354135c5745f9432fa30d4708f15a20c2e8a116650cab8b50ea294931570d724e618952ca33d3536d49)))))
(br 160
(br 158
(br 116
(br 154
(k 8 22 0x49858a0e3245d92f1ae5bc758d49ee50d690f728666c9596f25e63cb310712b2a46b92f1d666c6596f2863057114b5e4b9839cad0c22ae3a8269120eab089914a0891562697111635c529c92ea264a90eb5ccbcb2abb9ad2066e4d88b28c72fe16b6a4e7292584758ca9b60f7654a18db1964dcb2aee1ee2a4b09a336a336619331963ac598db5c419eb8973195152738cb2921eeb2ade17664c658d71ce544b08cd2064bd7911617f1ce2a5691d63dc66aae18e2fc2ed73286324124d71d636c658cf0cb4cc6188b5d5630c116f1ae5dc9b8bc9b61ae4b97615265854a462064792f08f2fc1966b99e176599071d61467b85d4cf1eea485d9031862647590731d27)
(br 130
(k 7 21 0x51ceb29e4bcd98891322b45889598263c176378509262649d895916176a4863946738a50c71622745293b0a649ca988b29e2bccb13742c2ec6398610764cd49510ea30ccf1a635c32c9d96f2ee58c5792b24e31c499660a3a6e638991814ac2bd431162cca494f06f30c4acd314a18e658528af35c53d7140c2a44dcbf18e1c4a79491422348386385d95e54ca394f1664e83799e0bf5249b9ae1965284e8d726461857a665c4db)
(br 164
(k 8 31 0x1e8990c21524e9532ca3ac2883196aba9ad0751a41d4a12663257925e14a2a53b026eba85f26666cb89ad6e466af2725c11755b4b092d06396a4ec2eca506135c668a116b324b8b12304249810265895d55d1bf2764ccb7833c2c8ea14a549651d615273aea5c435d2f0b33dc1d4b899615236d070cf20e32c6b82d1b63ac548af2ca5c41d4bf0ba4bc58dad31cadb7a1271d4839031b624cb59530b34cc6254f1ee5945d5c11076b4969160ea018b0233cb099f2e2deaea17424845050b022a9c175425a818308a10c418451192024348248b24cc6d88d6343052b)
(k 9 30 0x36c40cd70db28e32c0bb194a79b626e8193b1826b8eb0a53dc2244aca535a5d4bc96d29e42cbf0e7264294cd16128e67aca1760bb16f40c838b33825b4b08923dce29b1132274678cd35222b2a1966a4d88310bb40c5d099a561a853cbb2f6334968b132a184b50bc836c9d09b8ca818e71aed498f0ab17c194f75942c9b510e13a4692319a33c2e99531c4cc16636c3989d10e264259ae184b58e75d47b87ba4651c638c0a564b55318233ca787b24e7157b24651c4187710e1fc7589320e6d47392b176334449952a6568a11071ce40c6b8bb1ee2ca548388598b21bc3dcb520e39c1c5032c23720d7256998870c642c9d845a0641c7b8eb12414c710872fc4ac5914234c648cd1324494a1326382c8d2ae80db6d471294ca899b02114738ad1ae51c818892a25a4e28679690622846691630c608610d231cb08aa1d41b148c51d03192188db0ba4ac4682c5070b151c7b94a7242748186d8b2235510a5714b48458bb98e0a551d031b12740496912eda84e94f1ee1c4c10ba9323dcca89d15a2346684d14231ca90a914740ca78c711431c5a8db16f40c5d90b06d8626185a8c71b640c6f10322c4794f14f33d650cd2a253cad8e72064ec31c754bc54c2a5074cc0ee21d4f2563ac658971262fc2e6579ee31c4bd032cc3621692d48388b19616a818b11c4648690b55440488d6d4668c108a2a42649985a15263abab88b093b1963dc6d))))
(br 100
(br 138
(k 8 27 0xae8688c74ec5b91e1a24d8c7ae220ead87f25e53c58ca797e1b62467b90b25e49c799660b306b2a4db35d8b24e2bab19332761b6ab8832b62dc618b8a5e17e4d875a9e1eea186d9471ee50c9394f31c2ba6d8d133c30d070b33cc1126d9ae1364e8652bc3522a55d15d3443a89d2e22dc575071d653ccb0938f736c998b71ae31cbb9072964bca7af212f012b6a7b9373446685793a124bc8f335250831611e6d95e344598839965bc4e933604548b19373aca595b17f1b632c9b86da0e5ac5996f34eab835ab1b02bc92f1071a222c4187b97e30ca198b19658d8f0ae95e41c639471d62852709109d36c41ca90ea63c5b8599426b86b9692e2284bc9275cc2642647594b2ccad8933cd350478eb1362a4b88c331c3588319641c41d791ae174e7055cb99eebc90729e4ed53)
(br 104
(k 6 17 0xf308f0f4488ba95e5989d3dc85875a762e24d54307595eca8a4af23a85788a62442ccb04d4753dc8586d2a62ac5b8ad1e6174968a11246d8a9)
(br 154
(k 8 22 0x50c17e39c959ee2861bc5f83795e4aceb0bf62c5e4bb06b286458a1996548839420872a4508590ea224978e735c1ac28ce71960d44e99e0419265493230c1ee524bf0931ce478b1a5e20e6785f9321ce61839d2f3ac19abc9732b655c979772562645089b31630c4789d2bc3ad270f735cc750ca992b11e1fcad937156302918a11461429798b24e5cc33cd715a1bc658c32cc173194c08a10af16e3a8d71d6114b31ce2b49989d3cc35c3094311624c939330e220c5981bc3532a1fcc08d70ca1ae2ccaf3dc35ccb06517326e274af19622ccf09d142194c70c706b9662742748f2bc418459961fc5086129418e33c9332a49c65845186838758cb0f704535c6588b2bc35d2718e196838528c233450cc11424489397e1ee26e5f85fa5e2de9588b18649ca18a12ecdb)
(br 82
(k 9 33 0xa3a5614f5c4ae9b6224a68224c9b92544668a960409d48d715e4b081ce638cf266c588b29e604968a12862cc28cd70a93dc838276a48910e2165a93026d4a190712f1eeb88bf0fe28432d0b17622c1cc4589d25e1c43f88933c938bdb2a2e2958b8a66092969b619e4ec6d8931221325484c91e1763dc8392711e42c9793b184738679ae2fe458388db28416489045b2a089495756503289d8db0614dcab9795a4a7b5250c25649d69116d6832852284194890a916425e3dd7124e114bd89111a52444aba0ca248b8a5a1b6ca896b1a625c515d06d99639ca8af2a9806f2446520e39c6b89d312a49370b21745f94f20e35d49382084128858db20e624e29c11762742d2a60e41a9332a4508598821223a8890e22660bf35cdb2862b45998d19a2ec2a4f71ce30816549744249510db5a462454b920932764788911626c598859ae50ce496525a0e2b48a19ce2842495131c2a4e4b2a5841ee2a4ab92726e41c449b6da8c0842d89524669511ce124508751221c4ca96119654c6d83157575)
(k 9 25 0x1ee9580ed2b20e1668597362c5cc8f058c999b623c5b89b18615e7998f0db5ec598c717ed490b1ce6b8bbac22c2534b892729e41c5edad5e44489b9731e63dc48849d6958cad92b1ce41cea9612e251ca7a9207115a51c148913921644e8cd1122a5811cea184edb52d2224bc97b5d41d641caf12624e41ccb3b26d4d49ad1ce35ca1961054ae2e4b220ab92f2b65fcb1b226a4592d25840c2798f709318465849a16598169ae0624e86ba0eba9610d76a4594599732b632c759071ae5bce695d5a42ccc15241d6c592f1ee6bc6bb6a13235c5982937a5ec329d52c2244b88a10746a4450b312f17e6ba560c4a9e59aa6053c311aea498e5bc568893aa334e89912c2624e49511221258d0b309331cba95115a6bcb09892a627595033d7531ca9a8615718f4dca9830b125a4c68a7a5e2ea45933524b081d08a6a4caaf20e710cb89c91d66548384ac7398e27414b02346ab96119b122bc8b7a8624e9694f6b475)))))
(br 164
(br 130
(k 9 26 0x5bd2b3164ecb98b318b4dc12b3dd6f0b58e758c8198912b64c858a39d69b84792b41cb894b5b40916a56d266bf868ac20c79332965cd5d5b4bf9077242cc26eb6b5e3546b95b4bca68548b79664bc478d513a62c6f48b13231630897a76b295700a161cdb93b2f67babab196129a724b28ad3822c66b92f12b62c67b220838d15bc6797b266c886ba5e4dcab947754a7831d4f1d624c5694716f2ecab8549ee5c4679630d74d56902dd6312e3448185bb2652ca99716f49799b2fe644184419d6624509d519353c459355e42ec41c33cb9af2b1860d630b766c63d932160cb5e50729a9b856a9e1834dda9216d78cf10632ce68d3116344e49532d256ca795751c4d5711330bcac683b22336c482fe2cd372ec618cb18e53d3b07ba0e66c439531ce0b318ed78e74dca38bf4ac26aa384ecd497611eb18eb326176a6a6e152b8903312644ad867a9ec585b89b8f718e1fc738b319634c5b85b8ea26440d0b124618d509a9861b637851a6e1b6a785692a2065789d916132598378f726e958d52744d4cf35d81)
(br 106
(k 8 25 0xa117630eae9890f35d4244950f7142534d10a110641c33d030cf32c738eb2a462cc104d94262c5d8c125a3cc2e8c5a6ac88c897928e6a4529356044ec5799e4ed0310349c50851d2d32c3dc950a14dc51cc10af4ac5f8578bf31c5cd2f0a90a540c4a9ce3029a85496e20651c5b8ab10654d070953cc254c335c05788735d031ee3adc529a2d435cc71c52846885096e60458c838f7142604638d175431d796341c13729b8dcad2304c8af240cae98d25a4ec959260cf16b2341c92b0ea2d64c8a115630c79a063ac60966075574c093b3163cc5d92f1754d468895b1a2cd3304513230c1c8658c71245b92b1754d4265790c73dc688264318923445195e0e716e19c8918e344659710738de5d8af1325488199e206598a78638e735c9b92b1032cd2f0a92549d)
(br 154
(k 9 36 0x818adae23cc7b8b36f4c79332964ac58d3707360c699c96a4b78c1af25fc839d51472fed69d939623cd997130632cdd8e732e63cd3ac634c4dd031a33366accb99f1a65ecec98f34e5997306b8d7a6e65c9d36e34c639a919e69ccf8db8a38cf1564ddbd19a24c639a940cbf8549af26ec78bf306ab86d99b16b6f4c79474ac6f4f30dea6e2c6a3868d873565ecdd99f4accb8e71e67b82ec5bac63cc7b8cf5e44ac7b9d617634c618cf31669c798e73763acc792b19660cb89794cc6f4b48cf1e65acb99832e24acb1a9635e51cc18d318636cdd8cb33e5c4bd93332e52cc597f2e6c98679b72e639c958bf35668ce796b3a251ccf9bb2fe64d5319b0cf54c13a6b8f70db0debf8bc92664cd186b9861ae2c88f6b49b8254d7352725330b59aea38d1ae283b022f251dcd0cf2b6316de92b31e3dcbf9d539252c839332deb28c582ec5b9b634c659a70e740c638bf30e13aa58cb99e54d812e22aec79cd38a206c984dd935a439cf30e73ac13acda662d254cd59b330e63c6bb8237268cf70b48d36e45996b2e2584d19532e655ce29bd67c52d072feba895a5e0b78af17f33ca58bf35ccb98b60454ce71962ec5981aecd81d49d54c738931d6c08c70d72ece08cd96660cd385dad620ed485d97e3527baae2ae62d7b0264d734664cc7ade31ccb98730639cbd9333922cce68cb366bc84eae617f2e6c09e667ce29712c256cb292f64411e738739422de819731475d452d9110331c9786599e30630c6a50331e5cc2896f0cf2065cc5d99b30637a5fcdb60440d9135c1b6b197e28e758f310334664cd39bb10e28c5b93725659450a0e14235cf70d79b633cd398f2e62c6b28d7937186818f31d641c7b92f29614b20e33cb7ad232e66d633924bc75b5a645790f32cd27)
(br 186
(br 58
(k 8 19 0x1a27b84eb022dc458952f21a2698eb1631d66387b85d98e30c698c20692eccf0eb12a2b4cb05f91e32ce7073ad25082cc79892294b089d2d239c0f49516e6b89da0e14f5a45a4b337a26e35c610bb16a344578cf14a4e84ddbd3162cc968496044bcb59531e6b9830cd732c4dc9da0e819811462b439cbf1e64c8cd18d3dc838cb0d62545d8510c70d6334498bf16a15e4a8d20c224c5a8f719e12459181284634a38f725e4dc63dbd0a15ac1c9a2188c78a51ae41c7b8eb0d126491)
(br 42
(k 6 22 0xbb126528eb1e65f89d1ee39c5b8cd18e1b44a8892d230c16e6d8a398e3dc4e8c21a68382bc5b9b627463895186184738f735c36c508d20a12944e88912a42d0306392a224838c31660b45f8ba26e2fcd1)
(br 196
(k 7 19 0x12285a8e528e719e0da5f82491a1526584e86a1535cc14a5d852922a78c30b332c2ece7194634f709d2542957114710b2ec5b85d9ce16a7b90614a758a785a1472450706d8cb0818449162497116a5482c93216e0b4610c716e2846786a13ac085491a0858cb2ec308922645195311a41c5d2942fcf712a6b835d8d083b1e6cc49b6e2aec893b30253ccda9a0a2254f3)
(k 9 30 0xb1835c590f42e88f2c241c5d89d15a1d63dc798244a533cb30bb0922dcbf19342c3f84c9ee19e4985791e6d83dc4931c36c690bb0ca448528b358436ccd0890b31949d01d1b6658244998bf35d07634174224558c30d23345989315a1644696163429e2cd8d1946593740c2dca799b0bb2165f8930913ace084499639c7b8d720eb2852867852899926089030a531c592d217e3485996e0b2568cd0da274c6849c4bcbf64c6582fa6e1965b82fd9317625c658ee1b41762b52f2cc5bc49a062c69982cc83a4e31ca790322c3dccd1957901bc308bf1961dc1848b2d2448b52942fc2d45f85d294b28f326e30c990d20c2c886d11a18e3cc594db1942509113a3cc7b8488309665a8cd14a31c189690d41222494d26e2b431a5bc3f8d316e1bc659765283513a1651244cb2216a5e46593720e0d449a061b4a104bc650bb74d6538232c758e735e1748385a86382c86b0db1065ad93194738b708b1746685a9ee54c4dcb36e42caa3a5e0bb195330294656e49d5e41b6b294f26e2942504896a28e529330d406b1d640c66b7242c194194b199e4cd931ce705652b41325aae20308592164ccb683d2945b85d0d24ec1ab7216e248ad35c5095260455c979270af2664bc2761299e0b4d59a30d73dcdb19a27428e2499617e8386d0c79ae4bc4198e196b2875863b021632f22d4a51ae6d9692c23cd3707b96614ac68e72e241c2c69b9710a532c979b62e6c88ca16a1b6529910d425e528892ca8189b82ed270b28de9b90b2c23021089d29451cad0a50d45a99119b4bcb8952de8124bc991174d1169132224c08489071ce31cbc98113b1640cac89075c4a906533c6885986795e5a4688c31e628c6988b20e568a108d35c15a1b64899e42c508d72946042c861061294839c5191534b492f7442cc2a48327495))))
(k 8 28 0x13719f24e34e42ccf93333cc7af22844792f12752cb895b0979b65847b8a11ce40c839712d649d6f2f62c613732630cdd8f72e23ccb199b0f731e95af626e999a35b44bd5b20e52c93b5216d25e5ad6f35231ccf94b12f26e42cb19a337e67ccdaf632c939074edbd29e3265fcd38c31e642c738f70ea3366394734667d632f652cc796b1d6bc92f12740c64c938a92dea7853cd74ec958491372fe2fe28c66d032562dc40cbd8b325e63d271d6c585d9ce13a508599632e24bc3aa1616636cf320e24ea38308a90a398e2cc6d8891524e9ae1e613a6b9eed4ad22b664c6b86b8ea62d91)))))
(br 84
(br 180
(k 9 31 0x1bc5785745c4354af2ecf73444ed6314a1a25b97935218e658ad15eb19b535e68cc796f1a2254bf8a1a8e584a5820a9e29a9b834aea06935d5d068ae25d89daae2e2498c08b8b526d4b08d11125742295a1265a85ed2728e50d050d7284db0194d736ca3a0e3525c52d14715a7586d8bf1461422bcf718120e4983596620ec786d8f716658cb29ae1b6978df8b75bc4bd7314709d35c838c09a220e5698f32c52ca39735d40d6b19d60d72843dd433163445992f2de5cd710578b322cc99731422dc498c71965da6a286286285a327673850cc730662c529272d62bc4c88b1a226e4d4359272865bca78a5132254458a136c4b8ad0bb24c55826a5d9710821345186d1bc3b89912e52c4a8ab07712a5795b1a26786d83499e3445087b15618e499711065a8c10a788f14256c9b88363c35a1614f31d2f0d72761aeb59711062acb305a8ab33c63a0e17620c8293516a3546095b26e2cc8396218e35435ccf1424148a8639761071bd350db2b442d7132c33c35cbb11e162609431635c4979ce28e19e51c858a32c252ca188722a6b9932da4b49d8a19475ecb892f166cda061ae0c2598d10ee28c458ab1264b4819471ce41cb68979b96242fe51ccf96f1cec096d2c2a18379420bb5bcbf8e717e3448194320e2c4b50bb18e32c1bcb728e28c8186112662c5a8991a22c4599433552b)
(br 212
(k 9 26 0x41cd79ce2849d4d4ab16224cc594d2bc2c96510732c2ac911af1aee08ad08f2ec35c7b8bb19a15e5f85098e51c3dca316224c65a560d62666b99e11e4cc354a1196758658bf1d64dcb08839ae4cd791231428583dd2f17e2ec918cf216599336047594717e21c8593732a4bc9394d2ca5ec599a32de624bc8bb2c6ab85d8d74eca782c6678bb15e48c5758f266535371372fc0f75c4ab94b2bab291516a176508c0a6a41c519ae15a2cc5d9262760d26b90614211657a8e15e5954f0508de3dc5a8951823346388320e2fd2b10708b49cab8aea6e14c9d8af13b26a4dc579ae2cc5083fa662b455c999a32e220c359072762848294d1bc24d2b12353ccb36c16ac59af17e1b658d2b26632c6790b25e55cad8509aa5fca78e74b42de55cde92d28e68ce097b26a47820c47a8e41cb790b29e0db33d270db4ecbd8a3065304d71351ce4d89399a21633c5d9a326a584ad90731c22c53d2d15649ccb16526a654b08d51bd29a5845da46bc84a8cb16a0f65d9420a325a6b8d1a4e5992f0b69761ce6b9611651ae6d86b96a6542ed3513524c6685d99628e5889aa0e9b82eca119635c59a562b61aea789a9375849798945503)
(k 9 28 0x2ea16636ce28e7a2a50c49ccb2e6b189392f26e715470bf16e304659733ac33cbb15334408349c9bb0219ce48bb414b2854d7532a4543b8b535c738c09950a16b4b285bd8150c595c91473ac49d7722a5cc97864c5b8cb176734cb9a736663cc19a332adca6e9a8689753541332dea99432da53c6d96329a55d8119683858c58d372ea2d48a8a3aca3ac6888312239c6aaf614354cb996b48ca592f176de8cf8d720e9a9232daa394d16d61c51ce7123074bd8b5b1e28ea581449396522c8294b18e5ed4f135346b782de9396d51c5f0c0a8e53cd516324e50c738bb1ae2f6b294b6f46dc39c8b55c58c6ba6e0af2eca10598ca668638cf29a53d2f1351574bd1540c49c6b9651730b9a4e28e4dc7b8a19ce65cbf9d50b560d635d4999072d65953529a2c6de9770831aea9881b92346d697b5844bca39071ae5b46a94f1614d49994d2ca725710b98d88693028185aaea20cd719a3445b9230cf24c5c4b08bf19a2dce09a31a255db906b20663828e35d7519a5c5035e435d5d05914735d5305794d35c688930b52445f8831814ac5d84189a574229b61221ae4a97f0dcb22d897b2ba3ac5c46b9aa604b302ec5f8ba2dc738c72d4348652160b4228cb0da1ae4489d4b424c164da9712b6362ca9912c24a8baaf612abf84913a5741684516622451c228593445d91e10624436cd71ce6b4ae9030c71ae5d90b2565086b92b16f2ee6f4739572da4a92f18f49c2686aaf6206a58a7a5a1aabc95d7142ba6b84399b29651c6689111e05aae95b0d754c35cd522454d7f0d72cc4dd7b0821aab886a9322e65a88192725e14f54cbd9713462fc6d8cb51cc59572fe9684dd9558417f1848929a4bcb0a561572a6ba8d52fe585792942b6b894b0d71b62cc1a899122344128950d26543458b16a3555d14b5cc5e55314739c35d03454302574608cb1622fcc58db4ac42c739732eca593b2065344ad5315355cbc94f41589)))
(br 76
(br 188
(k 8 25 0x29e2867b9372bc9386da9e354912d22542854b29a2fe53ca189b54c4dc7517320c4dcd306516a4144bc93a6a54cad0f719e53ca99c12965c479a8e28e638b789a99e15eb98f31732dc458c317e1ee6a8d329631cd708294285863a0e20e42c51ca58751aa678c733e5d49992f24e6f4c783269a92751d7b29a53d6512f24e4dc698a12163dc6b8d520e24e63aae39c4d42cc9b95313624caf1ae25435c5a96526a52ca9923122544b992f2ae35aa784a9a2354cf06b92a7389a9e616635c9b9572a616a32965286858678caa8e838979355c458c978f345503)
(k 9 29 0x51c83a6a18626e5098b35aae850a561424ac49c95abac680cf5746b62c2748f3822d4ad0952564144120e2bcc796f29649c8591e28430c829832c6d7847b5a4ec73879b824b423c4d5375ec2c68391626e33c3cd6340c13740d631165bc96ab61822fc239ad1ee30c1032c58b34c63a56206a7b5210540c5f89526a1b419c3d31634c569c11aa3ccd115d2562856d1070519ee2ba58c959b622ac6b024b4574e727642c302a39a740c4b56d12b2ca40c9a90b6b4a78a791537abd853d8126ad8a86089604698d69a914634c8395e3529d84d0d52847998d0bf16a858e725a1aa2c69a8c11428187b95d0c72852b35c3446b9b517e206a19355d40d751d7706db2eb796b2962eeb988322a1475fcc58e729a5cc8ab0220e9d883895a8e8189aab633640d4f1a20da2d45b8d127630c40d4f21615e2c45b8e70e62549690b4bc6786b8c23049b10729e5f8b198127653c6b8db0d7274688c125a4787b851c839872de40d814d45a8c0b5a634ad8bbb165cca797525a2ee73856a761426b89da16a1ae21ee20c5283ccf7274588ad15d2a22dc4694b24e6786194224e818819aa3046384ec7114240cd31a91ee33c63981296574819ae0c71b66b88325a1b4478711262fc688f742cb31151031b64793720e13a328b898e54ca792b1ae4b453c40d711ce55c969375d42566b9aa1aa3dc699071ae36c668c728431ca78bf29a6b4b693b1af6d40e9750d736c5096a1a28283448f11531cba83163a8b78d34542691e2165097f1229b848a0e2066b8579b637226e818db0d25a857a0a0a117e36cb14ad5d0db08f40c40d472f618eae8818d5284454c08f354c35432a56334950124cf2945086d44ab7232aae96a2741644d049114368d1091206828d522a1a22e2ca9031aa454f317514f5c435d0513a1e68a8d56041b52d2cd89))
(br 89
(k 0 0 0x0)
(br 68
(br 196
(k 7 24 0x28e35c7512a1142b62481bcd731c82848d5d36cd194a2ea6557b14762c575531e608b5752b11e2aca78d31962dc468951625a5051d642c799471473162dd7534435c9d0d71943161942294a3043689d18462c6b8a10954ac608650c229453d536d462c7386f2f63ccb7867a0653c9584d35440c1bc588c0a0619668aba704268f32a68a824e819a2bc92d)
(k 9 33 0x57495839c81a8ea193b14d31c4acdb1ae11e4ed8f0dcaba528ad13a30413a6889a4bc62d2d0c214305797f50c8b3162dd350f71d640cdf9771aa62c7390b16e4ed5d0638de15a3f9420d10de2dc528ea4785dc699632d652c7997337a49d3531612a6b9371354acb78d136c5758d063a6a2fc328d5216634818c253c35c83862d3540c4d4b194708a6a8dea56344ad94f29a734b68db31ac782c61ea6a1621d44788d0c2ae89d2b653c79a2ac085bcaea6abd8ae8ae86ba0636ca79162742fe3788f2b63541acd8b162ac6bcad34641c574f712634c758bf035b1658a6a12614a7b81ce979ae4e97b18240ca790b18410731d35206134048751b61543694f1a650828458aba275156a418f49d350b1a6a26e6894340c53c6114b59496aea20631c15a8192f1aa2ac529ae54c4d8bf1260dca6eba94312752c978b188b1621d65d56912236c33c638d31ae49d03296a38a396354c15e818c741c818b119a2dc759d52d231cc79773369b9cd3762c6d18f30e75fc4dc4d3226a4b998b0d741d5103a91520a355d13922c4b49cd38a28e584b59cd38a5a4a891660835c9d11e34c7595328641cb284ea060da5d86b97f36c50cf7185351430ee35497855a06ab8114db13535c7382fc6b49c33c6d29a206a595729e24e4d54313554c40c8f1761761bcc70c26589b95305d91628624e4599e3ac6a85d8cb1fc2ec8f18134c6689baa232a608739ee9a8818c21ae22a608bb0b26386b86d976978a1a9e29822d7519631ca11432a625e9a8bb20e9986d8489ee55c2ac2fc9111a93848a9e2c45b8489aa2842ec5885f9aa4545b8cd0643dd511354bc2fcf30b0a6a544a794d2ae28ebd8d512a9b82c4bb414142c794f37a5ecc68bf16e3dc758f31b62756934579))
(k 9 21 0xbf0832ca35c32d0740c7b8eb16e274478d70e63042f87f1062fcbb15609d1b4c588f1ae8286055709d41c1bccb1ee40d3536c0c09ae41c9b9651966d86ba069a9421352564b49d98f1962348597640c7b9a22060d624c558972866d94f19e41c4d4450d12fc26a6d9ae0e21149a8a122cb50d10db5941b67b9031269a86d9ae16a838569d622c6085a8c5a06316958db2c4584508f71a23688d0971a282aba10323c274d70ab32c36d070b150c2dc6b9422351504e9ae41c478f704d96a6888aa9e32c6785aaba1a28187397e4a815a839863045f8d10a13dc678569d611eb28568bb0b54dcdb1033cc13a6d89711e20c5f89519e304469ae16a36c7b89a8db26e5d8950db35c4e8d618b3ac568ab06b36c509031e6286658d70b52742c44e9af312634c59b50fe4145f89330d2b2bc4d4cd94d2ee55cbc9892d667cc688199e4bc40d4f13524ca3841caf12a53c6792f16e12a7386896a42c7b89d1b62fc704a3af64b58f14b14f25e5d8f332e6bc5f8e71ae51c969355c57514f0c335c828452ba26c3a85d8db4d44bc678752ba4b4bd8eb1ce2558b20e2fc51c5b9a224e2fc9b9791ae58caf1353045d4558af25a5e46b8db12a50c838cf1828187b8db25e53c7590712f40ca6857515234284a18af2f62556318241830d3515e3046b8aea862fc829034acc7))))))))
(br 131
(br 130
(k 8 24 0x20cce8a382c4bf1a6748cb1ee958a399d50c9b87bada244c49791352daa48ad8609567385899621c508f74ac32d490a4a666a8449221621624899e26a19e1bccb2b451c6aa7e19650ca6a162868a95228ea78b2a4e1ee2d617e73a5633c6055332652c2555d2a2454858c324eb193b14319e5245f899996162b094f0cf58c33d370ea26a8a82fd4924433d0b149142619271494ec9f8658a4a669585f8af24e4ac3b87512e2845b93b3dcd1028ccf24e634a696d29e34c578b72548a93b27e6b8498b093732cb18a7a4e146c68c113742cab89baca5c45b55114226a7b87ba764fc6192b36c2fc418959ae53cb895b1494d4cc89715262cbc9511d24fc9391519e4dcc7)
(br 182
(k 0 0 0x0)
(br 154
(br 123
(k 7 26 0xc72acd730e25ca595f0932fc1f4c92e2a49650c728431cd10a199e9b85fa5619e43864a4617954c999512ba594b88a32be5b89ba8a1261cc2acc918e2de6b8a48ee2fe9585a99e6d8ce93717e68c478e918e644525a93364acb29d62664ad5b115584256638cf12219e56cb28c735c758932f2256688b29b60fec08a98af9b615e678eb50d770a919211e4d8932f250c2bd8107328c6052b12b3446d857a6eca851895aa62c26b8cf26e48d27)
(k 9 34 0x39c1626597f4cc5a8c116e548b49a618634ce90c18ce81848aca2ee12cdb0a292a51cae94b2e240d510d30c340c6593311e3a8c71712961625e4306cca8e574ad8d4a9610ebaaee112dc8584bcaee56ce917927456d7317954450c5dd615a40b75dd5d2de9b8b8881af23a856ce91472a46d88b193584b29730bc952b88c98ea28ea58c72debf99e1792c24ccae90311ea385895a418ae953175183286594a296b0d133c6196951c4195318e6ecd6af25c4999732966458101d44895e62c44ac24fd472462dc4195f2ca23c5f8db2a65fc3089915a52c548afb021b69b9732c59b040c674955dc2a4e929636c1f4b50af604cf1452fc33d5118e6b850ca387f13a3446757d3222fab08493261d44d8b715e286639330ab544ad831d77196a599e18e7486797e6485d4264bf1465749b9691d2a39652a23246d87718e758d4a4e0344c911675ab635c1ae549911426a5610cc850ad2a38a389d1866b86bae616451c752f24cca995f15119d2de519926ecc8858ab62dea5aee28e35c6d8993725e4678bf50c2f223c5b9b51796a436cd10db644998509866497f0fa1b66b8951322c4b8b0218636c65a4e8a830c28c344bf54c819a91790d510e1244c8c93521acbc8a9274939ae17ecf8c717d36c2de5fc6d99e5ad7316f5a5811d235aa58a3abe584b88eb2b65954902a5912865887128e5743ac5b05497ed48998fe36ca583a55121c675371472743a4a195b13aaf9690b78748755dcad962274b29ad32236c3995f2bab08c924e5252b))
(k 8 30 0x9d8bc9a92c62bcad9926344a99129633c5a433cd117e254458b49b6244819372ee5bcb59b92c6509373361f4608b512a22c3b8cb1ce24cb59691ae40d990c96a4c48b726656d5d1375fc4ed4f13729e9f850c5196316e30d2733616327e93afe174bc8751ce594368939a240c49937584352558a9136244758d316a1d4678b72fe49ca78bf296514c69332641466890316e5cc2e96b0d636c438951622762ac5f9573dc21d8337252c20d613124fcad97f266a98619a92665a4adae20c7ad239c608b719e67c6d87519262c5fa6e5c4ad93f31235c7b94b13254d47))))
(br 116
(br 130
(k 8 28 0x50c9a832ccf0db2ecd79491322843a9934dc2cd2729e2e65242ed032ae26eae94f31a58cb89692a649d0b0a54ec42d5b0d730c51cd3067a6e9f85fa5618d33c524b3256166998379964ec698bf29e22c498c313257854a5e206588a3a565943b9790c654c4796d286176a489d126037a56275a92922564d59332c5184da162569f85f95a2849d95240c20c21c4995f15e958752da58451895a6e2ba584772765444785597e42c9f98212a6b88198626656cbb9792da5844789b1ae4fc859512ae4ec819167384288b05495e588cb24e24c4e9d612f1b66a42ca4ea565d93524e4eca889594222c24ccb1a613a6b8b327e2bc5f8c312a2347589918253cc7)
(br 133
(k 0 0 0x0)
(br 164
(k 7 29 0x35a0ea4e85daca3dca5927116b48b281f8db2ca285471eeba8d68925c4b09890bb2749599158c4d5c91af6049796d0cf05aa789b92b2e21b9594b892f2ae5a45692b674b0989322724c096d13ade93f16556c4b5332fa25e594458c31b662cc096d1265f4529d65742ec99864966c693b)
(k 9 36 0x1ee39c39d5f2d658d2b2c2b28b114736cc497519e352bd95333a634a88750b15142eca1840c770e768c2eda90bf26c4c8af51c418c93360678d6a38c91322bc4799b27e6bc4198e0cf2de1d4e728a264a889518631cd711618e1acbb2de2bc4c9472860fab0ac65dc4d8831432ca6b98f2a622c969ee0649ee585372cc51cd305499e31c39d6315e2fc4193f1a666c458a99ae30ca299602a4bb4dc589231862de5f85da8a3244190339c458b313617eb08d362c33c126a395116519e61da91ae1a45096f19640d370cf206206a88d725a2bc6588331c9f9b601899e2eec79793721823a95d584e09ab2065a5711a90b4867b3a50d37574595612f26dcc994b0aba6e5dcce9ee63cb792d0a1a8e2c2b29871365e4918dd97630c4196f27e514a988b2a273afe2fa5e4658478f72be35cbb8b34dc51c9b0bb2fc1f4499036a45149905f9ce40cbf96f20c33c5d8bf18e23c4d98710622c8193f25ec58d356c152352a89034dc39d5b0d220ca98ce95b55c62d3f0cf4bccd8bcade5c573028d63584584aeb2a62c309b14cc4dc4b4c93ac33d2705495e4bc5f88b12a26430d8b2be2cc4dd6315f2c6639831a62ee2c4db12f3acb781464595e734284a394b28624ca992d20c3a8599622fc2fc990ab5bcf709787b8bb594d68c1b2a6ec75897ae2b18bfa8a5f4a98bfa8e5bd511531ee5fcb78a2a8e99821c458993dc4a8c313740c6d93335c206a398b18636c9b97349d2b055cd72fa2de958771965ccd494b2fe1fc47aee256b88cd9b72e654c5f97f5d44ad5f2ba4bc54d452a25e49f9276453505fd473126b4a92a25ccab92719e1d4a9857b3a5d440d6125e2d49d05da06b685a881aca5154f))))
(br 155
(br 130
(k 9 34 0x1a28198329a5444c9a335a312bd94315a51c598c726a182334938d113233c5b8bf2661127b8cb09942c598eb0cb10a1a4508591352ecaf97f29e24ca39331353dc4cc2ed032b44d4cf36c1f44c8eb1d41eea398ebc839cce9ee95818168c50945196b1850ab6a394f2ae1a332666d352863acbf95729eb78bcaca26499850d353dc2ca3dcbb29e2c4ca8614aca682dcdb16239c17e959eeb685dc2ee3e91250c1f5353263ac1f4959624ed9d1321855d07ba56c484cd9d2b6266bc85f9d64ecb30bb1775742fcdb1663ac6798e1625e4679433322b49a9a21791476a46893b2de304c494d2ae49c658db15e5da0605b8faae9432ea1cebc8a114732c2f29a93b3dc5ccc716653c31d030bb1eecd8aea661844c87b9a23ad150a3a065aca794d19e2fc2ec9d8b12b66255d42ca90ad4fc1761bc61cf7146ce9c93826cca18eb2e66b4c78334db4cc2a46dade0bb1cec597b31ecc9756f43ad0b0bb40c9faca55ca69350738eb1b66e4639b32163dc3a999724d68b309358ca699357432667a9e1769d9893022ca1ce4cc19a6d97334e254cf1a272c7b83dca12356316366c3a868a6a55ca790b07bac6c989a95f29e59473afe18e8185957f3ac40d4d5e41b62ccbb19e2547b8bc98e19e2547b90b184d70b99a91aa31d631ee0af58cbb17535c2a5cb175166c987babe4fc2a54d20629a35d0b0f72066a5651d61526752b10b29a57cbf99d2566a58907baea19685a9e17614d6a4db2ca2647594f2442ca5da764ea921b60950fae4999312448310da12ada95b0eb5948a8b11492ea2dcb19c136a40c5f8ad1626884a98207a3057910b4fc14319ea38ad1a235c5b8eb1b666cd4912284958910fa9a8cc98e0cf5d4cc9666c561)
(br 182
(k 0 0 0x0)
(br 154
(br 164
(k 8 22 0x6bc58d6536cc79931a62c6bf8959996bc308752ca49c5d8c3b7a584b4828b06b198f12e17f2f2d699d19a664de8bf6040ee6797f2de584a197b33e63c5855f24e4ad93068b2650c58cf337a5845e5832561d4669a912a448c99572c250cbf8f35f4f725e1e64bcbd9751795acb994335267c5699d2ae66cb2b920ba99e6e4e08d72743dd791d65a4b78678d7594698f30c9ac6674e08d72565d8d10d493abe9032c2a385b8cd2fe64ce48678d48cf2566d8d12f26bd473065f4699571655a47992f2063ad8b)
(br 188
(k 9 22 0x16e15e8199b2fe2fcc18d11961a22fcdb35a2cc5dc31d2f31e68c58826d0309b2e6979ce18e5f8b50a335c69858d472e62c654577169184919b62b659836cb719631c2749195e6897649c17e689d604512a1d46a95e40c990ba9ce32c1bceb2c20a89126b95f1661dcdb12633666832c739925f832caf15135c254bf0bf184599221ce254758ea0d736c0c26d992bf85496a0ee2844b9610fe2c28186b95e16e4d86d91e3246584997e1525997607b36c978b71266883f9030b30932fcc924e2dc508c72645fcd345458c668c930e69c2dc3a86d99a544c3b5a724c189918335ca29770e76a4ad8d1a8e15e57cb59731630d4bb9831962dc6b14734c2a461cdb2ca3062f8b70ea33457c6d8752544c8d11a64485946b9b62d44c87f30e344ad8b22b66a4bb9511323545f8d34bccf17b13c912a439cc758ca8854ac22a2c785d8b209e939870578bb604d10b1952758479b6142a289185d8bf28a2bce730650cbd88f16317e4d95b19b2bec78489d60ee6d8d23025982c6d18af24e549451b6b28605973462fc448c724e6acc78a12642ca598a9091b026896108936c57d27324142558cf1b66b85d8c91822d44c96117e2d2b295b09351439c953ccf7)
(k 9 30 0x4e85448936cae89b25e6c4e08a316e1d4d184d8c619e5985909d1045688a9ad07d1b6358a8ac64bc6aceb2ee142938410738d6594610db65451d7d0d760c6b48aa06d482c63ac1f4f724e196aeb523595212f224c08bf092244388639ee164568b3152ba8ae8cf2541f4b10931425a97e26ca392b0c719e5d95b0b61dc8a82795e3045683e8db35c2cc7516e0c13dcf30db11419e544608d66585f4a916e1ace71430fa8183dc892540fa739032c44547b87d3ac142254f7176244608ad1621d4448d217f19e3596acc85f89516236c8a8a2165224d69a93166544eb7234c2fc4a86a4cf36c3f8b10b1177162454d495f39c60833cdb1243b8931f42ca938e73927b8738ea0e751c7b9571764ac568358b16a46a4d70eaca86d92b2b62b4a395f1ce5a83dc55d63196286739521d4690a51ee51cb1bb234c1923488aac6818939956e40b739d4706d8f71ac958ad2a435cb30f7324499bd10334c5fd6f2b603135ccf5a458cb98cb0f739c918bb96634c455030379b6588a32743dc8a97728632ca398f1a6688b18689ee594f307b91e50c638b33ac0b29ee379925fcca854ad233c5a5151692c5450cb31e1ee738952065941ee284489953325dc6f15a2c43e8d4aca548eb1a90c93dc58b3a1e62fc284db19a1527b8d12ec3dc9398307d39c578d333c162a38cf17e28e7398f2466dccd9652b660c7b8eb2bea187b8f31423ac818b122aa2912b0899)))
(k 8 25 0x4d9ee604bb851afe35cc583eaea2546096118b2d55d31c4c826cc904f1ae2dcbf19a2cc69af224e0bf5e4851662e62f6ab95135c1922dc851ee2c448aba17eaf82ca5490aa389f89993f286334cb2ae2c4598bf1d6515610cf0c931c2c8b116a1f44a8bf24c0a62d4d727e164a19510c95e46688f2bc35219244aba57d3b0671dc35c5f8c90ee5449d98928e2bc9997610a17e9f99b264db0648aea8a6d85f4c942c32ceb2766883257b162234438a332c688f71261a2bc87b99a2c25b8b0ad20d12a5470930bf32c6095719a3247b9122f22545196f28e5847bb46196224648b09a22d4668d21123b8d48d74ec5946497619a4c84495e6d8e758c0de05931c9551c598a78548db1bcd70a90c151c598fa1ae5a824d47344674af8db66c4bd6319b1126682a4bb2c4284479611a666c60c4d98e32c324d716a578738c926503))))
(k 9 27 0x14f2a45b969594a287531a224b88d51567b9831ce0c0b92584b798d07f594f72960f735ca994564473854b06bb86a8d716a549b90ea1ce528451665142c86d2d67b9332e2b68714f752429e654689993dc525713166046d830a8a52c285650a94cc4cc52992a382bc999ceaf8a385f8e71d6604bb85516e6bc6d59d0ea5145a4d53dc599912c413a7b8d502c2548b328a1d4d494714a7bb3265444969594354d11952d2c09ad2921eec6a4e2661ae284998e70db49c2063ad4928c4a893962142524cd2ca192a5881a5ea3899b2236a1ae112548a12bc324bf068a86b78e49816e435244ad23921b6b19712866054906dad21f42bd771615bcb10b19421f52f12f15e2c4a48bfa66292b496613356c2fed4ac628ea98325775842849688314328e39ca59c1166a492f5a4a28378c11a222c419a91e65fc758e716e2cd27274f74d40bb35c3e8932de3cc5b9ee1125f8db1622923485499262c294b314f2c2a2836cbb57c2923e8a49ee73b122fe12f28e9a9925bc0b2cea9e2d2a19332daa882c62c6b5a6a1aea794314f5b45b49a896956bb8192b797729e5ccca86db12c8949382a989a9652dcf718640c3dce72be26a654da89518e39cc99032ba334e092728a52c99a8e1665c4bf95f28e4d4a1aa232297893b164c93f02bece8990d6a38ce8bb4cc62cb6a8613f2a4a10cd28632c57854976a48b6b127385da5e53c2744aa4e28e2929798d24e6396f1a22cc6b835d652e61bc6589329e4fc579b634c2eca79630fe0af2ecdb1d62921526d96628e36cc70bb0fa17eb787f2ac0de304db18e53cd70d717f31c184c119a43860860a4e1dc358c71167384c8c78890893545d8c128cca84b0c25a44983e97e39cb70ab0bb166334639b62de6b8a1a9e15e53cb70af39d7703e9522cc6bc9919a2dea484c9ae1ae6088905b942534639a2979ee2de49c57ce71622cca793f1861429789940d05)))))
(br 164
(br 158
(br 133
(br 130
(k 7 23 0xc92cc6590314f33ccd8e725e35c2645c93a19e32c5f9a628e35c2cc9bada33c9f98e27620ea798627651cd48d717326e55c6b89d19229454a5e39cbb14f206458548c71167585986b8e766c9f8952062a4a988b5142ccc98d15c42a6359d63445c95228cb695720e354618d319e26e6d83b85499e134a68d32cc53d3b10732c32c4eca91812955d04b99e5d81fcf728473a661ee33c558a110e2ec7388f28e30c688d718e36d63)
(br 155
(k 9 26 0x1c528a6142646b8f328e1aebf86d8de5a56b0d13d4a89610a38f32063446086909a1b435c8d1aa4c8550993d45daba1ae0debfa66978c730652cbf9852062a4689bf3464cc285b31aa30ad49512d25e4b517f1332fceb0b567c514b096916a2feb69850d76a4a899e49c16a11240ca50cf714c2aba9d8518758d11b6698cf16649ca293f2e652c6a450a9e29e34c679ae1b335d570f516628464d730ca2d6b395732453d0304897e344b98a132659cab89727e514938e711e79833cd11b62a4a285cca953c6387a98240d2f10725e5fc6055760c324c28a7aea344698f320660cbf8ba9933065fc5aada5cd3b1750d49ad176aea5e59d512c2c485d95d1a652c23cd717e68c7a87aa5e67c31cc912736c6856b08f3ac2d6bdada10335d450c94fc36ca2a660c96a45d94727635c8190753c35c2d4bf1ee79aca0d70a92d25089314632c5f8f71a2a785f1033ccc19673262eabc8799d629e7a86ba760b335c9119f29e99853cd749c6fc34c9d8f71ea2fc83a9ec086b859b525a4bd99e4fd4d)
(k 9 32 0x17e12eb29032e251c638d307b0e95e45d4a6a7627660d6535c5e5570b3a76ae828ea6a4e34cae9a214f5955b2d60d6274638c115216c698671931861525097617e3a81b8d220c2e4ad8d10d6c18509922ce7982a54f29a9d859a0697823c67a4e3ac798d33065acb295b1713dda30699ae658276254d753cad9031d634cc19a312733cdf89db1e2ba31ec69c512a5fcc48694b2966a783f9e614a81a5e2ceb88939a204bcd753ca553429a2ba2a4cda5e254d71d69987a8b38a7a7656c4cd2f2a4ae96d18e344a69ee18e534d09331d6344ae97f0e933c7baae18932633c54a5e29eb698b20660453c99aae1ee6897f13312f53d652c60c4acea79850ce2ecd9b46574638eb3066d8a7aa624c35cb38d111624c59d713023ac5c54f2a656cb294d36e29ebf8f35ac166379332ae65ae629e5353f0a3aca4eca68953125c4a99671965ac999ce0b3152a78cf18e0db59458d4f1a929e598f30e930c5958337e68d271a224cbf9572a65ad4b0ada8e0de68c35c54a8e5f8cf2c65142a4598d355c2066b98604caae3ac518f517630c3a8d12a2b5864cd2ada55cbd98d2d25ccdf8a959cad9672a2614c88670fe70ccf9573365fcb49a310660c64d7314617e75ad6344798b59eec590316b6b52f0ab9ae28a3ad6735a58cb98ab99e99858ccf1671ae5f9ce1ee4bcad91e1ce658ada4e968a7836d4d27617e63a4e4fc5697128e34ca996b1ce4cd07)))
(br 123
(br 104
(k 7 26 0x1471890d55c4b39330d551cb189b8f69d84d94728a3542ed373cc9586b2b60f309e5b4678c70c65d8b708f28c4147b0d60c72852b2669789b835a8e4ccbf12f19e1aa3d87329624c418a5a564cc479054d44d42e65facea9a9e54c668af2d66144e8eb1222345f8bb2fe33c938e2a8a5d40ba978eb24e6d882a9a2a6b18a99261025a8468a13cc4bc758bf1263d4750f32c659d35153634b3)
(br 153
(k 6 21 0x33d7f38a6bc4195d34a6a5a55fd652ba514418b712a6a475854a0a978b8b1a58cab867a0e20a2fc83a9a0db53d3b1ce18739c748a12ca4bc6d8d72fe2cc6aa6a2ae9586d9e617e2ca548c11aa35d37)
(k 9 29 0x26e35e798518a908335c5b96d1d635467893136b98b5a5a3a45f96313b16506b8d54dcb4a6ab18b8b122542fd5313739c2045b8932e26349bae60a9254a317319e53cbf95712651cb48b9a6e6d86d9472a69592d0519571d2a7855cd754c9598b2ba2e65c4d08e928e5ac96b263ac54d793462e64d93507b4dd2f0db122408af2ba3342056518c36d2b16d1244bd8b0ea2fc21ceb0969b64b96734e25a36d27040a5e5ccb5a9a2e6a98f51272ac4dd6312652cb30249422bcb492d17e0f6498e70d717e348b6a562e46a9e65a81eca312658d0507b0952a6558b509715e5cc6a8a9ad64b43994b3cc26e9790e25e4085acbf61c2fc9aa0a0b354c930ab1e63d4c394d25a24cb90f33342a4634799872cc8396e15e152559ce2960e69b95b2e65b4969270939ae56d2f28a6786b4a928e3544bd0512658c51d650b362cb3854b02ae8548c696e1666796317e1727989328ea7819e5496a4bc7386b8e72bca78b71e69d8519532e60d74dd630499429584ed6314624c958c21aa35c498ea1792a53515d10528cc90d752c24c4ad633341ae97966638bc8d719261c2d4958ee334a58a109a96d4dcc095312f49ca597316b4ec16679a9e0ca4a8129eab784ad6511a2dc649733420c266875296254a2aba1a91ae2756f41428cc70691ae41c324f525616e5994708319282895146548b2859aa60f62f2a9a0a18c7992612f2cc6385ccc935cb194720a26a8392b16e3342dcf319c2cc6496b2ce31d2d36c990c592b29633d6b1d223ca295d1a34ecb985ccbf9af16e62d2b55c4ad271352cc1aeb59e62ce54c799732ae20aa6af208f0d754d3b08f3ccab87b1aa21c678e909128c8389b2d651c498bf166a7853cf34b48b)))
(br 121
(k 6 24 0xdb08709b4bcd12ca0ee599712fc9395314f4b4b583454f2dca58345374ec2d497a6a26e408b3a6640c618a791656c4b4e72ec9f8d7)
(br 103
(k 9 46 0x153146548bf99b4dcc094d1926344c8a90b61fc338b72e231d7313b5a42ccd712e2e62769b96f0cd55cc094d11e39983039a765185fd650b366cc098b31a63c25e59b1260d5d05fd3709e31c4b8672ae3b8d730628d871694fc35c35d531a46bc6b8de0b6a596308f1664985997e1a265849a0e126458b189b966938171594c694534a4fcc39573066b95130258c659375cd3336c36cb2a8e0f61669d89317e4ccab90724e5446598111e3444ed534d452cd502bcb33166d86da9a4bc458d726a8289a9861691692bc4bd4f0a259455ca90cd23c5f9813061a4839b6152b18931aa14f4bd5328e52c41cb18d54d42c66d8b331a9388293332c61af21af53c598b50db41c4dd791aa4fc2bd2f1861ac5c8c734c1760b51acd74ecb598b1a621cab8a796618e51d2f1561664d573059a5ebc95327e1ae53c58d3b49c1669792224ecd851d8756c08f25d3b2c62ccb995b1a221cbc8c72aea5861a0a32d03055d735acd194718e344c388735267c938d513630c9b8478c953cada5a20e4cccd97112e21cab9271654d42652f19a176698b904b9352e24b4a588d3024c85ad374ec53d0519a2ecae883ac66dc439570a615136c29b3649cad0cb4fcc682bc9d84ba664d42f86b11e2fc6588391652cdb0d2414969ae20e638b292f2a6a38c33a455c2d44ed530f61923995b0b51bc31896a6619266851a6e1365689302fd352fe1dc8b28e6a45a9760891bcc587b12e1a44389320e1944a8e9132334478b21166582ec8b414a908954461826a6b8abad61dd870d7574d1883af256c9689396b13b61c61d351874b4d18cd51c8292f40c2d2a39054fc26c5e4bb31ce7)
(br 93
(k 9 38 0x968b55ccb29752bab68c93221ae9b97930e9796929630eb79a91ea21cc08b7ac62a6639b616b17e5a95d4ac61cbc9c93665a4959c536e5c4c69a934667ca996b30258c57a9a25ea388b040d35594468d5346624a698f15e4aca392d2965cd2705fa668284ccb798731659cc695d5ccc196312640ca389ba4e54c6a8c73469d835cb988d3462ac6d8af40c8f0c726c36c4796b13667cbc9a32ba63c4ece918e32482895a5e2aca593325a20657986186ad8c095702fcb3aaea68b5ad21dc5195b2e251c5ad4b2ca60c4d4b297530a1632fd4d30656d5367c2662d45697e2849597f28e5e58f0999521ac5a8c73d4d78811335bcb68c3aba5141674ccbf41459c6b98f2de28d2d0af4ec35c419571d2534bca4e152266b393b0460d4748a126a1ac4092b2b626d2f07f0d74acc3074a8e4d456d872e64144195316d25a58c9d9575ac51d7925e8182844387326a2747a96a5ac2792b13531c828bf15e9b9ce16528ab98f526a604b185a45753b25a61cd71aa3d4478bf26a21cb196a25e9389d83da5e32457a6e22ca589320a5985a8b70db4dcc78c919a66c6a8a30cd8bf192514b59c52fe594ad95d5ccb8881ad23545ca5e25ea388712658c13a6b92f30c13b206b98de5786352f54c12eba9031122e46489135a2945f8c117331d2d171336998549032a624c618d51363348b0d752c93a9e14511a51ca698536c4d83da762765a8f524e28e8293513554c6a8c312f2ea3d4a99271aa51c4bcc325a52d4f2b668825e6895e534b295328e2ac7a8b50ee26c9589310e414618d71aa2e435d3534c63c5bd3329e4eccb)
(k 9 35 0x41c29e9d84ecc725e15e5695b24e5cc9596b0a7a766ba0618e6485496e0c72d4eb1691d645856c9594b35ca993f1923ac9798630e35c40d4f4b44d53303fa0e4dc9f8e932c20e254c305350330c5a89b1562dcd70e922c304d519609726c6598e2b6648508af4ac4ac49a7e2d6254a90eb14632c969370fe22d330a320620661854a6661c9d9274bce727434c57883856cc72562566b8d313540c41caf30c3554727e1ae978959d6206408a90579529989f9331524ec649164e84ec9988f2748397922424435cc71929b87384a98665827663897a062b46a8b712222c658819ae30c9d27ea7a0a14f35c938c30914bc4398f0ad2dca98c92cc3ac0f63ad2f31c4bcc327e1d6938cb16e4142bd35344061a8e5e4b58b531c618b715628c3b8671521a43598320623d3b1655e453d8f06b28eb59ae2de9589baae1651863794f18e234c4a4e2d62d4488d318e3f825d3b4cca992d27e1820b9ada999371462dab78145455e423cf513353ca38531866b85b8569666985a8c320c3242d4b71869584c8c31464ac5a98e14f31d031792ca93a5e29e2d60bcd752c1866b94f27e31c9693732c18623d6911a342c7854a9e624a98b7a964fd0713b06b28e2ac9916e29e27625d0730c4ac838fe18e9f8b31a62ae53ccb2668289986720a63c838b48c791e54d4727e49c969161664ac938a925a32cd1274db13713539cbf0e720e36d5d))))))
(br 150
(k 9 30 0x15b2669a9272da214858a38ce93328e7b96b2da6b4c495f10a17652879b0a3260c21ad452c60db42c7ba666a44bca109961c3dc8584516e6b4999a24d53715321639d43684515751472da5ac609891032644cc9aa566a83ad2f2d439c3dc3dd33684af95b24e4bc8597516a3a83450b28e2d6b38b7a9a1ee57851cc7ad6af85d96654cb883549585995e7b92f4d46586895f50c3455b12b2de5fd3312f28a4783f9164e83dd3513755c3554721623cb395f31250cc292f5441271b64bccc8eb2d4b09a561ca29331351455ac7594b206274c2aa25b4c088506ba5ec49753a468442cb68baa663a4a38b72a2b595b1814d4638859a25c44cda917567c3a56314750c5acb194311e6a4b08bf15a2a46894d3424ccb50d149c8188b33c1ae26622cc1a5632ca18d116659c63895abe1ae478eb4d45f8f325e42c679860b50f74dc40c7998b2cea3a5e4ac17551caf9672e666cbf8f3112978ea1e69996f186354a995b53c1ae39c7494b13a57c638db4ac39cc328640c688a519e42cbab1a17e16d13a6b4f73449789909935c69885a06256738858d12d454442c9937ac486b9e653435c5f96650cc596324e30463a1632c818bb15624cc385ac459352562b4f718e4dcdb1ce1ce35cf30811a21164ea8e1ee5b817e51d935ac5b8859b640c6392f10b1e64dca388f2862dcd11165a868aa2d08a384e8bb35c309871e62dc738af29a25e28c73b422fc6898616b35c5794b1162dc7393724e4bc5f84bd8b3dc799511d409789a2fc598811a23dd0b0692742b47515ed18f32a2294498619cec688594312661c938b71ae116738cb12f40c7998910e448584db1573dc978d098d5446357515128c2fd370e759c2ec689e6998534f70ea4ac639511a222c658d318640cb38bb53cf5)
(br 198
(k 0 0 0x0)
(br 154
(br 123
(k 9 31 0x14528c35c09e3d581264508558f667cab82fd814ac41c8f1812ed5306aa56c586a8de2f20d72ca4c9ea4ad830a595f2ae5c4992cc5c4a3a8628a798b2b52091604798668b35153709b82cad64c9d62a64dc35cd51792ce5f87a91e0535ac7b18333c828c0abe1b6a194d58c114498b38f657cb896316551c2b8753161323486f3a45bca38b72fe3cc5090749c2deb1a964c8db38a6dc5b99f3522ecad98b2ae099605472863cc2a4b78a14dc5e46f0c73542fd05181112478678f349c0d551c285631124c8e93523cc5dabe2fe958fa1e617ec09ce14219e6b9074ec14626ca90451ce4788317e2766b82a96b1d42f25489135458c950bb274356548633cc4ec8b0518de57cdb16354c61c7489d0a918c6d94711656c4195349c4dc6b8f313a56ca19713525985f8de8bf49c57a560bfaa6bcaa225624e6d9a92d6254a88c741cb51372b62d4938bc9e628a9586f352978549272c64ac7a8bf96624e2dcbf0b354c4159d082b3a5e45992f1ac4ac97ab62a62d6979421ea4786aace17654c678eb28aa186789b14223d3b0931b651c9da0e68833cb892b31e2cc354bf1ce5943ad8b2b65e57d0958f361d451075fc3d5630a325626c5b8b328633d0525e3a533)
(k 9 32 0x28c2fd2b28a73834d7f10506193a4a97f093344274af2e213a5e5730952fe6bb02838cd1e62cc5f4db09d256c582fd633a43822e58128a99965099ac67489d2a2204818c72fe28aaf96f39c5984ea86054ad62b44e87514a32c498af22c438a33d45acb70b30a91474cca58b31922743795f3d4db03e8d728e9597916e4ccb39432de36cc318f2ce1b64acbf2962a2af8b30e950c5b89d2d4414d31e6344bb0bb1b618683893206344638b32869d8a38618d11fc5f85f90e2b64b93b0db2dcc78a3abe17c578c72ce2cc658f349c2ae5fc3d4db1522bcc78ab14749cd716632c5b8bf1e64781652443a87d10221c4789b25631ce92065d95b28e6a4798991a23ac448f54bc19a739031b61ec5792f1ea60468d4524e9b8998db8ad849a661f57f28e2766195f0afa8e52cadae219a52d6513b0455acdb099325072de2d6ab8408a91b6b1835232ca5ab66b8bf27639cb78db17658ca3a4e1ce2558b0d74bc26cc71332cc16336cad17624c5987b24e1b66482de31d655fcd314735c4a8cb2a24bc2a4e74dc41c9d8d53443260d712a584bf95212a4ea661aca883b93234c2fea9a065c42546698617951c6b91e1ae6747b16b36c638a39a20a917940c48aa67143d9a92e231cce9928396306b8a90f68388f18e3446d86124e2ecb1b5a14b41c5f8a32c62ecd53162cc3547393319640d43604cf))
(k 8 19 0x21616620e858db4cc5fca78cf18e2cd6334226633c890a7a6631cab93f1332b49309d9ce5d86790750c4ecd11c556c36cf712f20e6b90b31cd715a2a4838cd88915258cbf1ce354488cd16e4c8af99e1ee42c5b8b98bf1ee679071a139cc18d512a998cda061ce33c659672fe60cc99af1365d8979433443dc68a769b831c9d1330f753c4493f594698a91962d26f49f8bf20e6d8abab640c2ca999031d235c659ce2665d841d332a653cc30f71071ce3dd331ae50cb89832ae22da11a13452b)))))
(br 168
(br 138
(br 149
(k 9 29 0x459451e631c518951b634d8b2d25ac9b86f34667cb08b4ada1e66b84ca8a0991e4c315f2e54716650c51c7d1d258c6887a8c316a3a4b394717e1dc818e71325b4ab8af27e1ce1575b4d11ea2d474a6e1a251c9e991163574eb1651ce0db344c2a6e4f464ad218f30a6646b9651ce3a44cb2aa28cd8c72ce56cb68f71ceb5a5e2ce0bf1323a4e72862bac29612da6a49b87d1723454760451c574c09b62ca28e6d864b2a54caf1e635c63d2f0b56c441cc303255d1e635d8128436658ce91ae1a27b8f3352284b9aae1ee51cb093d0ee1e47492f172b594b0b50db58cb28a10f75ac458d728e41cb98c7362b486199619251c9b94b1d25a497a062fe1a232a618b35f45c97330a35c4c93725ea28af8a28c288a579812ce35c5a8af8b512a1ac8393728e224b39812fc59db10e9336644be94b2ba4dc83b460c33a52f1673ace74d457c51ccd93716916508cc70f61425b85717e55cad8b28b33dc55cd72961727a8af9e69797d19624d4f)
(br 121
(k 5 12 0x3dca79790b348c4d53f2bead95729e25cb293b27e57ca5a5e54ca38e7)
(br 155
(k 9 35 0x18e5c88936cb195b21641c2fca313b40c36d3508f1ac1b45f956284408b70c726cc90c733c352369a61723e96d26440cbb05f8cf1a63e9621726b86d86ba0626c409231322e4c106399236c108bb2b62ac6093d0c26e46b8e91025848d05f85890b1ae2344c8eb1f4e924439c639aa0af182d490b16e34c6a8b91421426399d2c25b4658bb20635cb3005a64b5236cb6903264b08ea26a4bc244db12f08d2865fc478b915655c48d8925e5dc4e8b719e26c36c85216166509073244d4770d498e66c6a8d320a4bd0312f2067393235d790d48b340cbf840cc94145b90719e2767b8912c62766b8b10c589d2f2414508b30fe818c91622bcd699b1a62dc5f8ad9d62446b9634bc2eca3a16a78748ae9b92646d9ad0589d29a9791662c61f4d72540749221d24c9b62dccc90758c2bd472ee1669d8e71420bf2645d98e10b2766d9ae3d41d69a8995a442c758931aa264b197218e264810d71b625e35d4725435d4f2d41320ba448ce3162ec7aa5e2cc2ec859726b419d7d1474149d8624b4ace4ecde9ad2fa18934233c5d96151cbe95f16aae8b31d409914263a8e126479ad20a4ec588db2c662ca18b31965f483a0628e3dc83a6a1ee196818db5e425e0f74bd891ea25e75947276b18d50ae5dcbf87b97632c8390b2064883ac9a8c09b63024795e172499432ee26c5f4a11434ec2ec3fa0632c5b85095f41c4bd470bf2067a84d8bb19e3ac2fcdb17212f26d0320e85992688b2885a9e6d49e9352c22d43e8f52be5b53f)
(k 9 30 0xca89da9e2ba4ec8189a89aad23dcd71d62d26d84d5572fc4d4e706d85da0639cd19a11eeb490b3126056706b9ee624bc8bf0db55d730c097ea98ab996336a18b98e72de59c85a9619652cb694f1ce9f9632e267cae99737250c638e954c2fda90af2ecb594b0c94bcd593f16e5dc4994f2064ec6582649f98e73a469e88294f51c0c7604b18e912634c65a7a05fa46639ce35c2d69e8e75a4a2873a965cc8193f29e5f4afab626a2dcb28db19259c585692be1735dd711672d62fcdc99d316604ae8b0abe26464a8e276a596d0619a240c33ce90c9244d68819aea784695d29e2066a8b132a2b6619794f45a46b8951d659c9d9ce1624ec35d5b09d5e456d5f15b5843a5470c72641a29a96736cb696529e8282f26493d3029a8b3ac2a9851cdb50c2c232d472e64ecdd8e72065f4829912a62d6ad97918e5b49e94329ea2850cdb58c1926893d2c68585ad5b2c252c3a9a919253ca196d27a42d3f41c1a241cb988d2d2515b92962e24bca597340c40cb919b25ec88a7ada172ec93f04ec3a9426745f8791125b4a28bea7e2bab28b953dc92ce584ad84ed712d259c9f8894f44eda914f6543dd990f762453d792a639cf5))))
(br 154
(br 131
(k 8 26 0x5fc4c95b2b4265030ad4f44e8d50924dcb08cc8b59d295828d691065e4790569b64488192b1f44f4959d632c40cb90912d4b107492a998cc92b5742d2588a112e6144799d3725e43345c95a6897728a4eca596b1963d4514d11126043ac659810b239d790c322c9589d8af26416e689721a2264cd05dcc319c488ad106164449bb2961724c861a56819332c4c295d51c11e4e8a51723d4b894715e2dc5f96520639cc908f31c20a648bfad22e47392b2fa5cc4a94735c34426e68af22c2594738d5186a383ea0651440c56b3a22c584819ae06b324ce856932ad85f93d2e41aeb492a2d615a618b92f2324998cd3a41263e8d131c1d26145caee324bc8db1a2514638b5a76b899e1462842dcdb2ae3d4cc8951535a42bce90c90d754cab8d11062d4c707b2a69d8aeaca4dc54c5a49b95e36d2b0b717e146304db19e5c44a8e92c45e45a599354f7)
(br 149
(k 8 28 0x4dc54cdb1d22ca644ae8f516f3ac6698510e34ca590316331d2f0c7206498ca96b4f4798618578ee64ca98513465cc5294726e748f508b6044084da06116ae9761924e850a5e13a3c822c831642042c97218657ccb0bb2d43247495d1ace713716a54cb58c327a3ac2ed5702d46754525e4dcae97632ce90d630c528b912a3ace715d51c39d811e65f82d5572ba4dca38f51923cc63c5f9ce6b83255315a254499163542f8b51ae30c5b9471461dc6595e1d22ec558b728e28c5997e274798811a65fc688990bb36c5ca6635e4dc558b317e39c638c11ae2de7594b0d107b604604b5aa64dca58a5ac61a2d483d8de1a2978b392f2caae8759ce648b184cb02cc8b78992d42ca4dd5d3a42b65856b25e1a2b4a8a30251cad93d33a6a458567162354738e94ccf7)
(k 9 28 0x2441ec48a962d49995333622c5a89b2bd231aa5a4978bbab67b8d30f733c749ab13a2c4498b58b19775a4c0aae1ea9f8829d62ba5fd3b04e93335c748b127658d7306895d2666d9960b14ec2ccf71ea2dc638d7028e3dd79604af2e634c3a53b2ae4b49915d4bc33c9797f1622fc578ad1924fc5b9811ee3d5650af3540f66b8932742441467b932758574f72ae0cdaf22fcbf94713d2c4990b21e4b08e936c5d99d1963d496b2a1922647a8b71aa2749e9e62c6b481b606d5d1d62c45f84f4f717e5843fac67489d93d2d25dcc29322d2678b496e2742742cceb5e42dc5f8bb2767996a1d62645a8aea7a4083dc79ade4bc6c52d1635a4659571695140b125e7b95e5a46a89d19e1ee4bd570a13cc4bd2d68c4bcb48c29326046586393a33dbd0499ee7a8588c71669d8a392f34c28e5e4db07d32460cbb0ca0db4bc910b734c63aee68a6e17628e578d719e31cb90b50c72fc568f326635c2ae6385d8ce0f46687312228c568f31ae1645ba6e18e4085d98632ce70ab969332324d187d35ca382846b96f15a3cc9ea6e324498af19656c9f8e7186ae8136448fa28e57a5e3d503)))
(br 150
(k 8 32 0x979722b4b18cf1963ac3dcd730a30ab49a90f73a4648c48c75145c4c30d11aa99a7a08125e5ad0b1964ccf50645954bc9197114a5aca18979925cc5153314358425e9e9a232cdb0b79ee16b4f4369ae9d8c4a0657c2069d8f50518bb0a513a818f54f4ad93319e3acdc8d510a52d2f16225e6894353c30d6529a0dc969654c193b1a640c619a114336cb593329a624d49ea33d470b529e535990ca94f1a31025c5530f73453d2da166ad88920651cce9993cc2fc6190316750c6593339c53cb38b9344d096516659ca58d535a3a46089110b324568991ae29e4bd3d1621a22c4d319681897a9a0d5344a68c71723a4c49651ae2ccbf1652dc53c8599e04c96f36d95162344a58bb0c72e4b51673ac0fe146979a253cf71612ca2e5330c739c79a6e0f30ee2045a87f3dc598b5ade53c6194b13a57c3ccb10d53443cd6920631c1ea448c32ec3d4b90b53a52b)
(br 158
(br 145
(k 8 32 0xc92fcd58b518633c5b874ae6173264c92867b94b3065b4378c316a3a41849d0f74bc2d4bb26e4ec678cb29e638d30cf15e488b992f16e3a4ad0a798e9f86494f3ac4140b21ee8293253c5895e20c265070c21bc2bd3317e19265833c6d3a44153b01b55d20e53c8589d3243258d06a15452ce90ad06a1dc2a9025ccc29795d45d4bb12f0a16045b93b30c1424c8c327625e74933102a28748ad2d4db0b98b1aba52c5a94f0ee34c509072766396f1963c82d4a28cf0c34bcc72664fc24c8b29e34c7590710618e5793b1aa2b4b90b313b3dc36cbf3cc179162488d510683883b52162748569721867399b1664fc9b84c98e18953c6197629e79a061921452bc9d89b2b62b49b9632da7b87b8cb2de59c63d715e46994f1723ac8188181dd8f5145f95b4bc59cc49796345153f0449766a86a9e6126334a58bb2765a9a21321eeb992f2064dc4dccb0894fc9d8e720e31c95)
(k 9 27 0x1e650c6b8e94ecab96903cd5d4dc7497f17e1ec345671675e4db16f5c45dc8b0f75ac35d030818cf29a59ccf97f4dd0b09d9b650cbc9952ce35d070d72ba6187b9372761b64dcb38bb4153305c46baea4e97117634c4a85c56933cc8a062dc7b97316a1763a4c71713d4cd83c8db3cc2e23dc2293730a6d9920952867b8b71d630c658f30f736c6995718e4dc33d033443a4449b92e65b4c695d2d22ba85933336344648b14153b2ce6554f13b15740ce71892d22d46198b216574568e94fc1aeb996f0fe2fc9f9032b659c40d072f2a9839d952665143356b2ba95816681a063a4da8b52de614bc9b62dc858f75a4408cf35e0b32ecc72ba1b69d82ec819952d64cc85ace5eca98cd55c07536cc193f216c79572666b95b15728a9581fcb30ae9669d9ab0cd55c5d8ae9a62aeb38b495d4ac5dd633060bb55cf309904497637a069b88185aa6e738624db2a65c4688cd0f231cb189120639c5a52b2542bc62cc72ae39c5a8a99a236c818b5a56c889586899240cd48953d52f))
(k 6 17 0x74ada9b9611766d86d9650773dc83ace26e3a53f0b0a6e2f2b196639c4dcb38bb186344c72061326b836c819b929e9b90228e57c9fae20c09a29b90312ac4868a765a41bd2f)))))
(br 176
(br 158
(br 97
(k 9 30 0x14b21641c61c9aa0a14d1ce26c9d4d49512731c3b84d9e61b4408d319e2cc688bb1270b11e4c58959ce4ed030bf36c2de33c7989518e34823d352ae5147a90516631c9d1a615d2ec598c74ec4d47f17e6b82fc791ae32c7586bb1651451d6d0e740c4d4db19e34d3f093a0a0b512712c951b64fcbf8932d62566b8348ee0ea4086baf231c679034d42bc678930ce50cd88db4ecaea0e35a0958f21d49509340c19c8f4d41e4cf1e61574d4418bf35c2c43c8ee03493a9a9020d7274c712b2cc390750a11072549585d9ae56c0dd631d65e4a18bf19e2de93a6a1034d44689d20468cc70d736c4d4d10d762459a2a24e1e4838bf42d692661ea35e818b326a9189da5a09d41c39d2b26650c688bb2163cc31c830fe1e6598a985d8b30fe58c9396f4d45753b0b33cc859331ad4b4d70d11d65f972246246a39220ad9271763ac9d2fe6386395e32c2752b135204ae8478fe3ccb78939a21b627683a164cc344bf0c72de4b4a28f52765749f92b26639cd70c72ccc908383aad2206738eb4d440c8f1351fc56d6b12716951c2895b35a514a193f35c28eb8aca1031b4828eb19a23448907574176b489aade40882aa613541c930db1ce334649470f25f895a964b439c5f9351769186d8ae9ae9d89a8bb10252cb29532464ec3c8284bb23cc70db4cc2fc9da161274546b96633ce9)
(br 104
(k 9 36 0x559962c45986253f176658c91122cc4da4624e5187519a2d499851ccb4dc454af2d24b4b592b20a216759571274d4bf0f554c3ac968f61b649858a060b8976858eb1561965f84995e20c9687b20a4ac648a3a6a6382ac93a6a54c3c93325a2b48192e11e1b632c468eb21693a7608f24c40d0b0c92bcb913b2ea6548289da462f6a689394340ca9971023d8b32cb48bba8654cad937136a385689b17e4dc649720a92c43d9534d4cf0db2164dc8189f9722ec569a608f08f2b423cb127e9b8cb0fe1ac2fd270bf20c48d8d2e254c4dcb999e4ac828b32dc312ad87aa865a49392d2ae2e25153b0648cf2665fd774d456cb896e09a85d57129a6497b23c3f85f2ba63d772165fc3b98936c2cca294b29a4b4b58578fe55c9d9470de5bc49d890ee2dc4dace2162bc42c932d233cab87aa4e4d49697e28e42c57885a764cc5987b17e33cbd8b3a9a58c68c3fa6a9b8a19350af2c667c9dace28682896ae6624adaa60b71b6b488330e2a65f93729a52cb998925a959ee0f659c348648f728a42cbf10b62cbb85d97930634ca99572dc5c8b98b34fc4dc4d48f2242fc6b0479352dca10f517e5c48595327e55c9d9351061acc5a8e2d24d43d58956c1ee59a4e1ee2cca992d4acf3)
(br 69
(br 153
(k 7 23 0x17e5fae66b8a24fd353525c4a186b2a4bf85dd3f0ee60cc08b72466d89b05889d30e24cbb8a148ceb1575944fd4d0bf42c32cb31724ec17e7b90b4b479856c3dcbf2fe9a8b73525349fa5606b95242cbc98d2cac397f2c62e507)
(k 9 29 0x15e18e7b8f307b88310535c51cf32bca992d4ac858eb1632a683859cb1a6a52c2bc75a8e42c9b14524e2d25cd7f36c54c56ca9a6a51c518549d636c85891a5a24c4d49189341c2ce7392a5f82fc7b2a642cb19452962fe6393b2cc28e2743d9ae59c6d90719a81857883a0666c499532464b458c9b19225a5f89a96631cb999e1e640cd79791d62fc6d9351223165989a9d224e6794b189454a992310742d3f1770cf0e733632d052a661c66ca997ea388f1523d49f98f3225ccd68b31b610533cb98678ce2ec5992b0cf2c42e667ac628e39c8f1636c44fd430c93ac286d78b130654c6597320639c2bcd72c62ed9b0b30e732c6b8cf2865cc74874ac61ae5c86b992c786048915333c5d87916724eb18f50d21ce588939d22e44fc7b8c93acbf4d449c5f9472ce4fc478f5192738ab99e5dc6b893858ae66d8b90e741c598a99ee9a8eb11abf8a99692f263c598f5322c48b997920a624dc9032a6b8854d2b1ea2cc6da961ae5cc509032ee55d0b0d7216324498eb0819ae678f7058a6aa19730d739c5cca58c70e939ccb0eb2cd3b0d731252ca997724e1662890b2fe51c5d8b913b3ac499e606b14723cb38a122a2fcdb0939b6578a38ea3d456847976196648932165cc5dca99ee2fe7589390740c312678f23cc26a9396617e3dc324af14733c8398e0d62ce5f90708940ce70f716640cb9054a2a31c858cf1d628e819730c950c5c8ad1e69fa46ae820c938f72e63d47594317e9186799b2a65dca396710624c7b8c720e48ca182a4e71ee5f8eb4d45dcb30b997e2a66b96536c5fc73a561630d75dc48a6a49c918919475c4c88ad172578678919cea587b9274b42441eeb49ae4b42e57333e26cd18a3a862cc748a5afe9d84789195e334f30a3a4e36c499230ea1ae7988189222a5c89d2d255c758a1ada3a45692b4fcb5))
(k 9 27 0x574bf42cc194d17658cb88d496e5dc2ccf72b650c6b8e701826ba7e48cad8b32c62ec64aee9a81bd3f2ca255571355bc26a48ca941c5dcbf9372ca5ac8599f27e514abace0a948cadaa62ae1ce55c6f4ec5c42cd532ce9684fcd715a2ec598d31d6324968f72e436c9b9e62d65dc798db2a64dc96a561b66097f20e50cc692b5745589d13551c9f8311363ac5f8e729a3ccc489a90222a4a8cf0bf1150cd2cd791a64cc8189d0e72c44085999e2566b89a8cf4ec790a685752b2064fcb18bb24e9a93b5a4918cf31c35c41c9d873a0636ccd99e1ae638b106913b2e6408db2ec4ed8915d1694d4831222060d71a4638cf30e2dc75a6a0b333cdb27e41d3710318e4dc9fa960c71fc35d6f4ac58c9397e276a985d9a926e9992d0bb0a9a0e678c499a2dc4d8b89471ee4fc3b93518e5f89a95a3ac4d4e70bf1cea1a46548326679762060de9b95327e2089b0d720c5786b8f228c35cc10c72fc1ecd30d741c24d3310345424ceb0831ae598ae859aa6454f709f98e21c59a561ce35cf32e42ee5d8bf2da29451cd720e14a5592714634c7592d15e1529f86085d98e34cb2a060f748cb30e72469988196216d5ccb298f15240c6392d0c724c839b620631c6b97f3461d4598db2669d8918e72562bc9d3a4b5))))
(br 150
(k 8 31 0xf70b14dc4cc8326e35cc393317e57cbf8f32de55cf71ce2ae5acb50ea266b2a6a1eedc89393708b5fc49ce72e25ccb78c72be1ee5d9031a26343a9572cecc86d9371cea183dd353d41ae999721b66787ba966242866896f3124cd3b0af8bd9674dc739ea624b288942c2c4ab84ccb59972ae12b2bd7711e57cf70f756c5a4b51272e4b1a6a42cc494b27633d5310b16739cc312b17e6b4608cb17629a938972de5ec6888528a52cba8b918e59c819430c49ee1d4ad9ea33d4f049cb193339ca1a6a1ce9b8d7039d334d43dc8b31a558a18b1aa6d08af996286598d312b3ac39d031332066189a9b62746794b3122cea79d20d131a3a4a7a8649c5b8c73526244496b26633d23)
(br 154
(br 131
(k 9 31 0x4cc2c450ccf2bebc89993f276748f50a902d41423c986819815a42d4a92c45a567112206ae85a9220e72d53720a16a0ea619050c333c951811b633c5f8cb16a3ac20d3b1ea0eabb813d7924c20ccd0971064e854aa6574dc8913442ee818b78ea3ac9d88117e224668a92ba748bc8cf4cd470930c32663068198b19a5aca28a99a256cb12ba49d2b0688588ce2a495a8e31cb90152b985f98739c8916a49c819690f62745c87533ccd8c320a1a4d70d19332c49b9912e6204c38d7048a06678c75942d4618e71625dc28622c3aa565ac3442e45a95f17e109450b930cba83a9b61a25486bad62ae75a8e286ad80e295a8633d8b15b0a11a2a38c71ae28e5a9570f451cbaa6eb48912e4588a919a31c5f81dcb515f30c910a10f4258a38ea286d883db4659450d870a3922b585158f22c30cae90309622cb588a0c7116c79062fe2d45b07f17d2d2a39ae4cc2fc618b519ed29d20498579a668c344b15dc738db19e67c32a479865944dd6b0b49a2575050b12fc1a2bb9d62fac58bba66a3b520e961c82af20ae8cf55cb3899ad657ca3a8a1f45a95b074a8e758d13521d571173146938658d728e344938b712628e4486b9726a43aa7e0af6045a55f0c349c668db2ea6dc548e918f244cd933044a564cc5a8e7152244bf12b6645a4cf27e256bf97954d151330fa49c6b8eb18225c6686d049c4e8cd54ccf2a4958810ea126638499ce40c3499b2ca30cc90639ae1525a8cdad21823e88a9a21aebf81b66895d2765dc678bf16b35d690835e4116559ea1462fc678d76a43ace951c0a10ea3e86d926ae8eb0d14ec4ed6b13a2bc519922f25c4749990a315664a66192b282dcd11ae2fc749570c94cc6d9654acf7)
(br 122
(k 7 27 0x28e6d8a39a249c5985f88f1790ea349622044a8b73443c823d4317e5145687528c5593309d92350c5b8ad26c324b196617e36c8b15d286ad83aae2152bf868937274b28489992ca5356b3dc1b64cd472b6658998db2a61ac3247527e1fcd70e71ae618d315d3cc5c903)
(br 155
(k 8 25 0x63d430bf1ce1d4d497932e654c385fb025ac368b79b62e5471691d2ab8b1b5a28ead85f96f49c49c55ce75fc1121ae8a8b71036a43aa8e5a4bc8571b6535770db2ae51c5d4e71ae67849ce74fc18e18e738ba9762dc698eb30e23c6da8e0e72fc3a4638a951cbfac61ce9396b1475345dcb90588bf51c8a8791e6bc83c8c12ae50c518b927439c5c99e0a951cb59433060e7256b1b2a57c5198f1b65346b8b33dc61cabaca22a9f83a4b11833dccd9654ecb507baf20a955c35ea391527e6d8ea8a9b65ccab9ad15628caf24e176678b30f232c32d2b2c44aceb0958d2568549221b669819e1dc4885336d4727e50c9589b16634c63aee2f2dc858ab628e5c8f33441ee28c258b966c818cf1ce594c9)
(k 9 32 0x578bb9474ccb78b9b1e2cca992328a16226c6b8bf176618d3099aee6d8b7a062064cc8b17757c75828e608cd0a94cc2ec254b12bc3a475133594c786096a738b30aeafe0fe4598e03715e7398628e4e85796e34431cdb0b487339c669832ca1e4a18bf8a3a4e57cb38458a2548a196a28c618c70e924c688b32fc39c5f8a11663445b87398e5c881ade34c2a42c5912ce594668db1a260cad8b32de6e4748c73ac7983323a43aa66cf96f16a49c619af31e56c5bd031e66b854c51ce75a4a99631b65784597e60c99973146594e916618e664eb1690bf3a46f05f8eb2ca4cce9166ad84cce728e284598d10de604bb8db32c142a38a313a344498b30a22a4146a39b624e488fe0e716751cc5ad25b85a9a615281840d6935c13630c558a31267489d1422cc688d30b336c2bd570d740d4505098135cafade16e5c85a4e71727983ac6195e63cafa868a89983485d8b130c3a4e70e72a43a4829671165c8af96e34430cf30e73ac998c79ae1621863a4e719628c4998f2fd4717d595a905f88195e2a45089d2ec8285dace63c3a4819430de31d5f0af30c518ab3062cc4ccdb16e17e758d12de3cc6b9920532bc3785f839c6d533604ce8630da36cd58812ae6495b224d089995206b5a47d0e72a624c599455fc5083793a15e5751515b63c5a4b1016d9b0c920caf0af2fc799a20ae8b32d63ccadad268ade12731628c3a9a1286459333a45f499aca14319a0f49994d2bc24cbf08349c2bd651575bcb53dd2b0b12c62cc638d71121d53b0b115d33d3f))))
(k 7 24 0xf7454ab9625956b29e45845a0630c13ab48bf1622e4a69ce14f08530d0514a3dce90bb2cc548db4ac51d3710757c4552313727e30ccf17632c5e4db2be2e45697b15758cb49711471ee9593f12b34c0c94dcc740d051d6274d109f952644b39733425fc698c319e53c5c8eb2be2cc688db4cc53cf51371714cc9396342c15f41cf74ec36c9f91510548cb896529e49c958e7266a1809d4ac2e9a1162254478db5a49fa8e4ccaf9233cd45))))
(br 133
(k 6 22 0x1bd7511e20c939374f43e89913b30cbb97d1a15acd719257cb792f01036249b96353c3388b1a668cbb19224c65a7a50c5f9b654c7b89ba0e1924153f)
(br 154
(k 9 26 0x12b07d25e33c3522954b4acb785c8cf4f44f53f2a6ae84186d92b2f241c9b8b320654d5d3244f475045a564988aab62a6a184bc49aba75839d271ee5887b8e72b40d741c39d2b5749fa8a04bd1520ed4aee3dca988317e56c6794324ea3895ac626e18f514a392f594d699b27e54c589570d34ac6a433d375cc5953b1532762c49592f1b624d9130a1151ee51c958831ae2955d1722fcb987b90759452d632b62c53d09f9471d641cd5af255c4f53b50c2febb9532b612c4198b27650c528ad32249c6b84bcc71524fc5693d24e35d7940c96863875a0e40c9e8a114a2b41fcd707b2fc2ccdb0af2c4698638bf1ae5c836c7b1624bc6b8af25a67ad64c881855a5624ca58c711e644a295f12754c4553725e5bc5fc9da8e17f39d8513d146678d316611633c5693d322614a992d2de2cc578bf36c2ee459373dc196a39635e4a19761b625c5c89314626cb78b312f18e2eeb78991726b85d91e4fc31caf12f1ce4b4a193f26e5f8c10db2c418e8195727e2c4498bf34c12b61ce756c58c9d9912b6a983a869962758559472b661c7388f17e20c6093b15a17ec58d741c31c31cb325a2c6c18a313b304498b1a861767395307b41c938b117e7b96a0c2a2a28e9ea0e20ea18cb12e09757cdb2c61ce5f8578e74bc2fc0dc5c96f17e738fe25639cc916608f3244189b25e39c5998e25e58c3f8af116654c597934623c39d5b12e1854ad452de34c9d97611e2fc8195b25a3245d89713b31c7385dace938da89da8e9f836d3d5949d98f25a2ac248b913656c408ad1272c65dca29530fa819761c46485c98227a45863a0e50c5989517e2649f9ae0af2b45c88b27a2ec408b333cc3)
(k 9 28 0x30c15d31d3d0e715e738bf10e4c8c1146958b11432da5e5070b14fd4719620e6989e9ae1f41629e90722c2c52d01529e96328a3f96f10632d471a623c5788b2ec264939d626e678b3051d3d4ac4788b27e33cdb10353c51c4b53710308b16650c9b83a9ae2d4db0b110331c7b07b3ac176818b539c2c4639651d639cd18cf2de2cc454af28632cc34f45942348188b34a4dcbd9672ba2d433cc31711ec2d5070cb2c435c83a2a66d3d1d65f54f051c9d53cae88a986594588e74149fa7625a4dc9588b2f234c758b31b655ca594f27e0d4a8e96883a2a9dabe2ce145574b2a762343289513d4aca7833c49a7a60c4ace72ae50c589652c649d152f228e3e95f1667b84b459ca7a0a959432be2869d9912f25bc478a199e4fd530b50698a9166165284c719d704265b506f6445cd5309959c6b8db454264f72da29430c4ca0a4ed4527e5e423c2d46497e2a44089b0248fe638152a2a563046da061d42c54f15a1361369588914f23c39873906414528d314f2bc938bf2ec53c4096b0a94ac9d12b1120de4e9d625632481a7e1b613625c438fe1d4938eb11e1765f93f1322c4b30638b5182324548ab14a1ac4692d36c4c93f06f13251cc18d3274d70730ae98e4c9473dd3d0b3a7a53c9595327ead85cc9b87528e58c4d8bf2b631ca78bb1a69e90512a3dca999e1f52f))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x20010040014000000000000000000000000000, 0x8008671b5028000200000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x10040014000000000000000000000000000, 0x8208251b5028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200040014000000000000000000000000000, 0x58bd0b1028000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, false), (93, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2.result
