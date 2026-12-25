import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 9 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4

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
    ClosedState 0 238 (0x10000041014000000000000000000000000000, 0xb0028000000000000000000000000000) ∧
    ClosedState 0 238 (0x41014800100000000000000000000000, 0x100000b0028000000000000000000000000000) ∧
    ClosedState 0 238 (0x41014200100000000000000000000000, 0x100000b0028800000000000000000000000000) ∧
    ClosedState 0 238 (0x41014080100000000000000000000000, 0x100000b0028a00000000000000000000000000) ∧
    ClosedState 0 238 (0x41014000001000000000000000000000, 0x100000b0028000100000000000000000000000) ∧
    ClosedState 0 238 (0x41014000000010000000000000000000, 0x10100000b0028000101000000000000000000000) ∧
    ClosedState 0 238 (0x14040014000000000000000000000000000, 0x10b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x4040014080000000000000000000000000, 0x2100110b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x10140014000000000000000000000000000, 0x8000250b5028000000000000000000000000000) :=
  ⟨(br 131
(br 99
(k 9 34 0x8f8b994e24e4ecce8caa6e2a68fa162f630c830928a130c608bf12a484579150fe2248face2a66586192728c42c9293724c24c24c759524bc32c5496e3345f83194e14e5185087599a618858c10eb54c418a70e659c42cc316e08347c358b72a6494c189b18623e9d8bf24c59ca326e11a2545087d1aa14e6692129e49c9b9964f85389f15247c6999e11f25e5cc5f9491863350b24e494b395b29e4dc18685a76184a181029793e679232d56311f14a14515d494cd2ce2952325e54c30ccf11f2d4334a192123e1265287f25e7584949333a2ac9392f27c2545a92f1469da723320f25492305492a60824cbf15e3ac19cab08b03a8de5aa4228c29c5aa5e14e42cc312f45d430fe15e2865399a1aa4f88583388d146a1885896494335230cd2da9089f294a2ad657ca98eb2725a4a693b0a51490b25399a13c578a90359029e84eca69852e6978cd15e2a5a10a56bc674790a92242ac5d0b5986378538ab2542ac378a550c12f42d5d27ac189283d28c30c654cd27ebe866a6a18614e668a293d42d231452d624a9d9352fa55c659814540cb27cb793b2be9e87f33a4548b87d24ca10cd1410f52941bd6b42c305150af12c294508cd15240855c6f21691851481282654ab8d52465acc314310b27c618bf15e20cb50449021bd2514d22a9aace03ba42498c12a6284ab84b27e654df9b30ae17c548cb2460be558919a621661c9f05f51418269a2e22e578eb0934ec156a2a5e8fa5614229e6688f2be1ac19ae09862468f854a7622c4d853b5e14eac891ace12a8a89199e14d4ad2f16a2cebc8bf43c284126659522948f92f14150cbc8a09a633e928528ea2568b82ae69aa6354419271fc15e494cb304454a1a9e25624cc312b2d4d7)
(br 117
(k 8 25 0x25e32c52433453c9992a355470af30c5ba4219a9c8419020eaa984e4bc96e126608a907730c2e634d1f0fe4e4830b11f42bc9c9371025243b91e8b853c9cb0a5243d9251522dcb295318627a0cec2b16645350cb10a1b43b91f19a5449db3a0b1a2e978a71a612a588ab1464f46594228e47c9391f21625424cc12be355630e649d3f1560833548fa420af48492b1612124ab193b1566684fcbf16d47c7d13319a305170c10c145c9094930cce865857af229e5b92514a2545582c97e1492fc7d0c123e5a8659213342dc5f8a7a66c585a87d30c30c2dd4945d7f1211694f53513b07d24a658c34e414e494c31aa27e978af1525085f8ac9864546a8a324249c8f89099a4d4558b19624793e2722a433458a424bc858459861569f8a150c2bc2bc5a89e98628a8a83fa2e508c198209f30c7d0a0b3a908c58c32fa2bc30d472fc50457a862865252f0d530e2c68ba3e0cb27c4087d13a504498c34ed2b)
(br 105
(k 9 30 0x11509d5244691f27a194b494d2ba3529a811e5b8c31261968a88aabe9087a97e59453d1f22c1265f90a19611e5b9aa2bc48c4fc1ad4714f2bc28e4e49a93d10e235673d4574d50af20c42d570d5524498a091e9085ba3e05b51c6aa862d6504ae9232161362bc9798710a47cae8ad59c408ab2661e44e86b4ac19690945053c692dc9796b274d72542c43d9390d71622b4bc91f11e2344d8970b728c4ccab30a29c8aa420de4d4af2ba24247c4793f1566a8558b13224cd2b12b42c928569863b82c63394e2dc4e4af29230c478ab1462144e99e12b48c8d94f13547c4ac5799d2924e456a4230c929792ca66854cf523e12322d350e22c4bc95d2824ac4989097e12124d3324a214a510b0b5a564a90b27e58c9c9831465391b12e20ca99961629988f1ae5e4a79250ee1b4618811332dc978ad2841961568f9491869589716e23e5685198324a6b89e9025649797911e6084982c4b38b9a5e2fd6b23e5b92309a9ae2b4498a1095294589652ee8d8204ad23e66939024c6687528e5f97d26a204950d25043691505d2c46a847cbf29c29ca113a958654af234282959821622bc6693619a25cc682351f3050b08d96e304c315326650ccd85694e42c4689d1361fc4b98d24223e41890a7214547d2b10e12e2c65b88759c47c95943052174a788110e1a4468c12ce26c529ae15351d49066962509161262c62869c93547cc084aaae26ca4849ad615347d4714935c1acaf56414a4a95715e2048591b07b33429c8d0da2864d89313a30ccf07b0ad46c51ccd13642c21d2b09599a22c588bc96e26ca70af12e42d1f0a12741165b8930b746c8589b25415e3399e2ce33a9c947292ac88f92b3042848f89315e564d71dd17)
(br 107
(k 9 29 0x2562b4559ea9093d24e618a50ee1e451c9996e43c4852f0f528c9d0fe08b90e2ad6725e4f45b9422a65789e9822fc484528a313313a5599e1491ea8d91725e25cab8a12240d52745281a4cf2d47a8830b21aa2bc8915a25c9584497e19e8a88b8a330450a364a84a8b74ec0c5a42494468774cc9584ea2a618bf182284579171361fc4493e03b99e1bc2fc6a8a11022945193b26c4185188f0ae1bc4e8a124a1fc879172dc23c5196a1aa8a85911a8d8ad13b304a909d0cf2d49d92725e25d1f0b712128c5f8891361fc878a51522545792609988b12e7a83913e45c9d0ee3048a90f1aa235591210c2494b186f2a224a9580f9162425b88d0f215a578678b98b9a369089311b4f43c887a5606f46cab08b28c46d2511f1f4a904592a1e45b91b133484485532769f8998b70e25443a89e93a1f4578bea42ac84d4379212361d4448612dc9e8379561569584e8fa6a83d49f965274b789b29e4542788312e1643187707e3543790f19e234c30af1462dc568c328413e518928452b25489e8de1125791b30427c608ab19e5645b95f21ccb)
(k 9 29 0x2164f91f2fe51c51a424ec524a915e27a30d1b09f2661624f51b25427d39055857a4e05122d630da1dc408c315224c165332ae909732d646c8f93b21691830c2756317e24d3311a48c5293911223c5b8951523343f8af45c42c5193613e0b5126519528782c45ba1e47c9b8c8a7621ea49691375744ddad12314ecd93d2a659d0f1254fc4993730a21eae892a2a316cd8a895d28a55cc885b67427e99afe4f45fd2715d5e45e4bfa9221e0d49395a06713a2553358c26e9f94212a8f89993554c9f2b628e8d98d06702fd4727c13ab399e2dd330c627a498730678ce27d630cf13e43c498af09f58d3b2b624ea988d85e0fa2043d8932c6236bc9061492763595a17911a4950f29215e3383c93e2b4518b18fa2a64d44cd2726e5f8b215e2dc1bd670fa5089d92517e8f8ac94d48ca90ac8f50952c53530a9c860c9981fd3f23e48c3c952bf89f8c31265cc9195d0deb184f9061cc8d89742c1f46185f88793e0fa6688723614657b3a142548770af0fa458246a09624cc494ae9632824f83716313e3548b07d42c4e86110b2466189f8a391658c8759c58c9d89da1e8f8ab92513f0af59c8f9571465083508b46ca0a7a9583e824c7d14646cae95629c5b828e449591f4b68111675e4b10c28fa3d45b93f4e44cc3e90b25c22c5e4b12bc09d3d4ac95727e524999395f49e95d2b413e52491a6646c27ca48af2361864cd7951c4550b147236614a98c32ba4f4ad15d2b25259d09993a9c8d611b27428e8d89199eb3859d472c61ac8d11b26612cb199107a53cad95362cce8bc96242c959aa2b60ad2da4588322abc86915b25428e6149aa46282354b759c20d5317d67428cb393e1aa2b50b27211627d2b0ad30c30cbc96d12a4acae94910a3542f8bf12e12ece8492723e8b39022c8b191b47c234c587d18642c5899d0ca214a497915a4e4cd484cb)))))
(br 133
(br 121
(k 9 29 0xcd13e0eaba30452c9f88b9425343113f4b417e498b222e3685a9022a445cd50a91a61dc508a31024285f8bb59c34c9510f19a88a6e1a614a28c548c116a4444c4932fc43d4514225e6a8b28d52a2514b1a86a493b2ae17e12a1265f92d1a62044789d1422ec6aa6e1845387910e50c588b332c45c598669a121e4fc5a943222574bf1065044fccb1a655d531162ce2fc2a4a7827c8716226e6a8bf45cbb0fa29ea88a896a0759825f4c988d1424ec4e96667cb38d50e69f827cb52043044fcbf2542cca4a3622e4585a49b94f27e2c60dec497e2051711656c9d95115754c479a60bf1bc12e9f8cc95a1cc458a298256475a2e1f427e4f96a2c434cac8c11624bc9893b23654440b5a0fa5d99a1764fd0f06f14e65a3e0cb16a4f8304b322e2d4a721e9389f91f2ac2fc27e6582b49f16732d1f0fe1ac4985699a6986091628434c1748ba3e5888f93a2a44d8b50d31969989994623e45c459662ad2b12f08ba56524b286f27c879860bf2922da66a3e28c558c331a2eca992d19623e539412664eca586146588b47c53a864bc6a92722a574a6a4209f0c12d53f14b4845386d13757429c770b528a4085a8a749c2764faa616a6188f9164bc4dd2b0bf5053d)
(br 117
(k 7 28 0x8b94e224c719a8f9310be1cc4186524e4cc5187706695127660c52a3e5989b13f2fc45cc3093afe6d85faba23eb993e25c9b831cdb23e2a43356312e1b65ccb313618e9e88ba9e2c4c68a325e15d2cc304db2fc0e68b8c72624f9760c3614c6a8613e25c4e8cd0ea6546a85da2e48c2953f2764cc6194129a57447d4f25e49c429154842ec28245d7f31cc692754c29d5b)
(br 109
(br 149
(k 8 25 0x24ca8a66634be969153574b186092665c6194d28a13329a88b0e87860a2e22e5385f96734c21eb39874fc9782ecc322e4dc27d2f27a304998d355c29d310bf50c16a4f8ad1522ec518d32841f429c668a11672d44fd0f5b4618d2a924f41f54113f514978a2a8615d2851709baa2d78538c30429425a8ae9962fca094314345d630ae9455243b99d2ce454b599514532d3131c13e4dc1cd2f2d431ca70bb17c27c5087930c4bc770a928c4e9331a620c658ad16253cf50aba2e34cb3)
(k 9 24 0x182a484d99633c65cc709712a5b43294d09f514538b32fc154938cf6d4694508c729427cb9a2a2924fc6592606b24ea28b30a52fc4e87516a4bcad0b288319a6349885392a9389b18214e5988f1a625c2d4c716712a22224cb51a61fc4b8a998e5f8538bf5153d056ac6a189e9570b64b44987514a284539431112ca284aba5e14223cc722a5d9170a888f0d25d8c10ce4bc968a10bb2668b85fcbf2221e4588a113a4b4ab8cd1d46585d9464fc6984f84397e1dcc703996a28c9b24ea6927292564568c294a5a4ce8ab85a936b68750672662925a93f57416a4d89997e574979575940ee99a9e13e3785f93f45c31626c5095b1623b8c119e31ca30a323cc184cc4989b2ce23d6532d0f1571154c45085d067a1e3045f8932222856d0ca96a174c70c750452d17044a1ea786755d1425e4a48ea49c08a4fa7a34c951331461e4ab8a125e34c8b89319e25c6392d29d370b998e2fc2925a84ccbf4fc6583ea9e1bc4789fa2e878a88b6a7e8a8568aa13343c7913a34c9690a0ce46c54c2cc508b14ccb98930e628c9f0a297e5684f88f55c4b82b4bf0ad2d4c98a14bc28c750a488727a5f9a62ce618538bf31c28c5085916632c548730fe19e9389718ead856a8608b12e5684ba8610c2787313a2cc3a86719e1fc63a2e17e24cb38551492b424d8b0be1cc618a5845a9e48ca98a3112274872ae28422eab86d22a534969452666a42f92e17f524a713e5cc988c727a5d8cc89b1525ac31c4eb0e28c5387925a45c9f8970974cc699274dcf5))
(br 105
(k 9 29 0x5682b445893162a58c28c2ac6a294916631a58cbf45c2ed311a331c9da3e0b145d8b096a2e4cc61ae606ed5745d1f1465aca0aa632cae88f9ea17e22e4b4a488f8ee69ca691133e4f933282574b59b315630c438cf18e15a2fcf525e1ad3f047c4a98e61c3394929a1dc4396b1462c45694f12f29a5f89d58ca989728233c418a79769e95b11f0478cb2924a88729e30d6318e354d285391727a5d92f22a9093705092f45c37853c9f59c9d9772621ac15759c9e93e4bd1f11f24c2fc5727e17e9b96747cad95f2de1bca89152d25749093f29a4c49e9772824dc978612663f85f8b321c2548f95732c284c315632628a47d5718522a3d52f262504a491129a31e9e9210445874bcbf0a12923d48893d262b58ab97b32c1aa3045fa3e4c45095d1021dc598c34fc2fc97a6e2aca70c105ac4b354408304bba5e338932422ce5f8b312f27a8f94e2d617e6a8ab2822948b0b5942618a29492828b98e0a129c908ab2822943b93b19653c608930fe274668b115a20cc593310e27c458b328d2b)
(k 9 32 0x2e62fca787f02d48b4f4979572e631cc582228fa7a2fc3b95d1165591726646c31ca313f0b531cf50c726d630831ea25c639272761568fa6223ead85aa8618e28c5fa6e1ea4dc8b87711e47cb30a304d93b58d210a1a3e1f55714f4c44f52f11f25cc385a98e18e504a789d2ba9b84bd632fa294669b723655cd497f1674b42d8a1b4664c55d5326630c4da2e14a31c4ea2214a45c294b127a7a861c7713d4dc9685a890b368f9170593d4a29661532cc4cca094312e27c3555726231d4922a1467a8b10bf1ea2c497a2e1664c463aba25e53d21634bb0638b195254c4c57322cae9332762ce4d8a494655c31cc393f4dc47cb106b45c6188343c27412628cc70a349c619230e646d7f13e30c3087d266939972ee3d43a923276514bd8872ae574a987a98e56c3991b58c27eb199e0608790ce54c4986f2babf93e599430bf15d33c8d9632ec2b48316313e2b5210156b194e339232861cc3f86128a25c8d8545452ec6a8679061f4a9a3e0a90790989262cca49114fc27cc10ee50c2b94e1265585590e27e9084dd5d2fcc729e17e3d46a97629e4e83e8bf28c58c48d451eaa08a28d54cc61a5618e1020a34ac4d8931826387713a13a568bb29c678a497e0fa2845f9332ae4eca79490952b45d91b57431c29cc113a2b4918cf1429f8959590bb1525f87d0c131c5093e0d559c508bb13a33c4796217e2043c87d14f3046a85f98e2845d83e9628f89b94f2560c75149388926e55ca696526653c5f8bb1825387d1626680fa499571061ec8f87f102958638639aa47c8a96530a55ca694f2920f2518810c7304a71762c44e8c21422fcc343ccb)))))
(br 135
(br 121
(k 9 29 0xaf14e2665b99613e5f8ad093524ad88ab121352fc7b0a723497826a548971262b44692f116609760bf16e12aa49524bc51875176ae84a93528430422d150bf2ec999b61762544e8ad1164fc5b89f93e5282ba579b628c3e85d94b0cb1fc4589b1464bc40858cb997e59412ccb36c32cb10cb574a90bf24c36c12e578a912628cbf2b42a4438bb2a225c458a325e2c4a70a92340af2ec498579621264f84490a5f83b94e2044594a11628c568af284214538af2d5250284cb09326c468b504d8cb0fa164db2c456c4f97e928989021352bc60976254cd0930cb1263e88d1422742945488f17e5b8610de0a161c5f8951424fa6a6249793324a574428a312e56c468a529c16e494528a127cb38a920413a3353f165304ad02a4a72fcb5092912a983e9620a7135594c12664945a8cd2ec12611224cb733424cb51022ec26c671522844e89a9828b827c479420dc3c88513325c3396308a1764fcb195a12e3089b12529425cb108f19a3e82ecb145c45c9993a266494338850f256c4a83b96e5182c4cb16e5485d90e29e45cc10932d42246086086096a4988f14f2149886088f2ecbf36d370c122e274548498cb2ecc89532762c45a88515e22cbc96d2b628424d3f3540fa9a80b3a4a8da92514b49522e65395b16e24c568612fc2fd3f03494e29e17eb395226a4e8bb13f2b43085d8fa284929960fe46c498a715e2749d8811165a832c4493b1764f89324a6685d8a91962bc5b49535432cab9628f83289b15a0d654d170f24bc518b117e5fcc3)
(br 109
(br 146
(k 9 26 0xbfac62bc58c931865ccc592f0ee14b6154f14627c19eb1aa611e35cc58d6296ce89aa36126998a9ace59c9789b16e30ca12ae35c6056b0ddaaea78452a657c5cd8f09bb024fca9aca0c15cc6b8304b155c8a84999eb184b856982182589961422ec4fc9893724c8709b935126448cb22a55c4d8d70a52fc3a9311422d42e95ea8867867b5e62ca99911532fc194cb29e5484fc52ccb58ca98af316296ab8772ce46c4fd335e428c53c6589e4dc2843922a22aa58508f60d7604d4a561af5fd7314f26e578a8a5e1461dd3117f70424c704b11844dc6594f0c213d470bfac653c5789b1969f89b94f14229e3b94755c24c518589962bc3899e2c61526b82bd4f31e35cab942a9aba09f18255c3d9962944388f25e316348b1aa619e418b51860bf114bc9760ea4d858c690ee2a6a78c335c2a4328bb1365e4668548bb1f4528ad25e30d310bb316958b185299e54c5a8c32bc19455c7b26627c9588718654cb29260de4cc3f89716e6144987d1162d46182d97618665942a4807ae28591796040157d13e5486d0ee152e08524892b432c5d9422f21b4b12a204a154a484561417656858afaae8ae99a0872ec0f4bf04531c2fca919e07a33cab9952fab18b12954514915228c6189314916c4d8873064dc11ea49330691144f8c32a64bc1ac2ca6e284b3ac60c75254f0338a34dc6194f1b42b4224a519ea282fc890a52b43a87f16a30c49aa214259cc58cd0e221c5a8c34ac408548cb454850abaa25f41532c54f574498d5af259539)
(k 9 28 0x5b4a29490bdb123d86593e0f6518ae96b58c2b4a4a4e3362ec1f58928aa785247b2ba4d4d69671968d853c9f4ec27c5a8518f63785d95d48c5242dc9f2ce99813aa68bb0bf4542fc9b2d4569454bc1490d7285352742285b08f454a386b0fe2bc0fe0ea5094929a5f43594709d1a46095d4d4cb19a1ae498b68ca514568bf30c2ec4989f08510e3e8610de06359c439820de55c8302ec6b21c21caf2ae26cc315d1310ee454d898508e5796b0c319ccb0428fa22e5d83f8bb2d4a28b1a9e1769889896324c2d4589865f849850976304176988932d4a286093f2c6444578c31962854f16345cc706d07d45c3ba660faa99572222be15ca10871a4bb15251454cad07d18c4a89b33658c2925a9822bc1ccbf1452c62b4ca8bf4cc2a65d92608ab123d93928a8b85a9170a9454a2a5e25e6246f07b32c1424443a97d3024ec268490ce164ae96a087284a306724c2286515d4543c8524691765a4c10a332ca28ad17e619ae959650ae8a30aa194a693b19e32c254b119a12a54853cb11762fcb4a6a13a2c4c116d5e47d0bf21456d650b11768a89784b8934c4a48a58fa2c4a789d15a17356c4a8b216224cc116359c508cd063ac6958678934ec4acbb04a97e35e4993129e4ed8304d8e61424e8af2766b83b89a96e3046688512633c549462d624c5b8c10f613a3882c94914c4d95d29e15e1d458893176524608a95e4574a4a5616e31ca10cd176518274bb19e6baa65a852c52ca12ce2b64bd7915e5b4d397f594a387714b57452c88ab24d4ce93909d53c28eb98a64ac30aa599d2daa4a2e0ad2fc304970f23624089d1122dc668a90a14ac3045a93610224c448bf35c1f46553114235c5494a0b52fc5b90a17e2a4448cd1362625b8bb33c0972fda50936544492a17629a499621522841b84513a3062987d28e2c4cb15319d575154cd37))
(k 9 36 0x9889899e4dc46d3f26e2bca39692be644ad94d28a5b4c195914b5245a867a62b98871824bc52433d7328e22c33d2515e24c494b110e5d82dccb13a2bcc392f0cb4cc22cbb1629d82dc928b12be51c5a8c152c4392f61413f33c57945494609831064cc9793b262cb8658bb2b44ec9b96727e46d4f09f8cf2f651d4b1624d49d8ad0ee53c5a9732ce8f9521961469884a88f96221d3f2b6918cd0609764ec5893f1aa47c6692354c1f4495332c64bc4a8cd15e10e4589d96a29c9f016239853236594ab87714b47cb38a32a4528831262c620c498711461e46a9312362948891f4d4a98b519a10e27c448710863349b8b12eccf29e5f8978bb26617e1dc934ac24a53cbb15e2d49193f18247c2fc8b14e63810c276518790d61ec889490d5176458c194e1424552f35e1424bcb515a14d28465ace2fcaba5625e2fd3f0cb46cd72f651c4f8cd1626185f85f8af0c78bf524498af14218697a560bf2665d8ee1863c8952b26b86b84d97ebc82bd2b149256274bb26e214abace2965ccc711e48d17)))
(br 121
(br 139
(br 143
(k 9 36 0x548a3a5ac498249408ca90da50c8724627cbb0f21764b88d0872040ee5fab625429cb708f14e2ca3a89f0fa4944692312a588a10ceaae4e85789513e29c4b88918c1823d8850be21c4e8a11521e44a8b716216c930c12d410e5dade1632722bc9a99930e17e25d572b648ca19761e44a99a0bf135102608532ed6b0224af16c8316b2b62d654cbf0bf2dcb98631062743d8fe15e4b49197332216c9085d95327c418b52d6254508a92de6a848cbb14e25c8b0514cd1aa59c4b89d2bc1ecbf09715e614294bf14530496976176459660ad9662d8a533e2044382fd5b2dcbb88d0b73340bf2bc5b19abd8599aa27d3f0b305297e5d85525a17e6a8930f22742543b8d51664b85d83722c5b45f14e358cf859ace1266688b2f64bc5894713a9585f95915a204bb95311a27c354a389313e2344195e21c22c548d64bcc592b35c59c3344f8b1182284b39bb14e2752b16e14eb19652b218b2dc4b9432569c852a5a2869085f87314a524408a10fe17c6b8af1ec58c6b0770ad5149695912e2c69092f08128e5384f8b112e5f897a86162919761433353f34c1bc2745d8331825988708e2a4c388315e4dca38304af2c4564a715925c90829cb134ceb)
(k 9 29 0x1852fc44456849982294589a62ce5a8b39521265984a8b333434c4385b13a5cc499491661f43047327c2744a8a92362cca10599821e4508d529e26c978cd09f34ceb0b3186458c48ad14a224608d31672c4b792f13a284669b629213e4cc598b52fc1dc59a362741fca109f22c24cdb25e6b85f8db14a29c439573161526a85f87f2ccbd8c30892844e8eb09534c284b10448b266830d570d351ca0a86578564930d34fca082fd6318534cbf8c127ea48478595ac9f12e5644e8c10d21945a91104997e4285a8a52cc61452c8511452d7713327e275c90850e2194508da29627eb1a921663344b9d617e4fc598d7182284a906b09f2ec27ccd1520ca5986696a13a478699ae12e42b5e15d2fc9c96313e5fc97850a9e1d69f8599823baca2ba0db284b28cd286699331822244e8851332ba255792de69488b020528eeae8a13542d4b287714a34c564a70b294a4485293f166b989f867326548b10a49a64a8294d34444e8a49aa1623344286d96a354a109315229c334bb1aa7583f8d317e354889aeb68498595696144b8eb28e2caac8c2a92355350358d30a92ed8b1352925086d8fa2cc2ecd514915ac982b56526a608a58bf16636cd71490c14d47505f96e42a5a9b846ca9176284458eb02eca7136a78930d650429c852564fca192f1652865f9a627ebb84557325e26ab29860a112650c4b977594d28b131a29e5dcb1aba20459453d5d604cd28a2862dc0ee5d89719a604bb97e2fe4f82fd1b1d625c9788b27e5483396f29c6ad4b16328aa984f91a0bf2ec24ccd2d414e5d8b70932fca996617633497986a48b286994e24cd705297e21cc585f97359c5b83b93622c4988308f29c334592562d4a195312b17e29cd30d323429c5f93530c34cd70a11ae4f85d85099a30cb32bd25))
(br 136
(k 8 28 0x2947d16a2542c94311e5fa6e26ea388d1022ac698a107527e1fc508c2a562ac8a8a70c12ae51c9f8872366a4c88ab12e32d351a64844aca50db2d4d711514e49cb312b0d335d3d0693344d49d0db2ec4dc14e1d45da6e2745a95336c4084f94a26e4a91513716a9a829d272cc2fd1b2dc236958d311e25cb28a513a3345d8b722c2249589539a5a4b19391423044eada51da52ce16b2562cd6d0d21e4428c111a2858505f9664ac613621216157d0b330a5a8ac9654f45449eb2a17e53cb387b13a13e4a8a89164849ea6a13a1571fc6b91b2d4df9b13464842dc891a616e5daa62922d435c5989f19634c66a4253c294c2aca1534f4a4acebc84f84a89f22c358971422ac19a2845b8fe5a8a510a18432c750b52fc53c8915913a908d30cb1a63045593b14a958b483faca5453502849f17e5a9269f8545852725649f9791f51f0930254c11a62fd2b35d5d08a9ae2b45b96510a2ecc3)
(k 9 28 0x6d8cb05aa7e2545197e05f9626d8d50752ecb48a311a2844e8c12b230c4a95e16a538b9a4e2cc32c5ccc34d415e214a88a12d29889aace50cb795b1a62d45d93b17e5744fd3316251d4f05f8544bf1b6978d524a32caf2f62aea585f9d609f32cd315713a6186d8a32cc34c8b09998213e2c4429963546185796a1864e8a118f4bc4ccd30af4ec2baa59169fa5616605d494bf29e4d49d836caf4ac9988154c2769894b1665944d95b16a2626d93530a2245896e25e55ca3a42157504544d52a630c31e95962594bf1622843c88913a294558d50b722c1fc528931762c4b308b13a9a8378da16a1124aca48bb10e25cc39162fcc10bf1163b85d8b50f24849892d2762746088b1262c42fc532a46987d47c3042962bcc12cc7587d0b730d27045a3e2d48a9021151625f94f36c4ac9893607d14f4acc296525a5f98728e17e5a8a4a3e5dc6186d92e484999271029784fca7a3e27e54ca09664acae82a51f4d4a38c31a636c4097749416e8f8a786d96a4b422c22d353045e5214f45cca58b54ac0b54f4b708b16a60a8223e3e844a665740ea609350af4ac5086a96a5951512b11f484d31154941fc5052b0ea14c2d452a7e59ca985aa424d41bcdb0a91f4ae9330d223e3581a47f4949697e22a4acc335d1b060a4e91937)))
(br 117
(br 152
(k 6 29 0xdb454a588aaa25acbc95927a25ca69272865149a94f0fe1574ac53d2f51cb98b714e32c599491262568f93327e4949b923)
(br 139
(k 9 29 0x5d8a4ac6a78b1ae6668830ea0a5a9e5d9b62965fc3ba722c6578be94b2e6a38a389f15e3588718b0fa6bcae98f1a612eada5e27208d31c26ccd0c7284334b529c5791505399a4489d0cd2c416e4a92f354548a08b11a6354909663043342a6978b12b236c6332629c9995f0fe2bc608af8e624c1b62bc909592beb195b33653c4d91e0a12bd230c129636c478cd2ccbb4dc2ec1ac1c4c313ac58d5116296548af1a6152638539823164a824cafae646cbf95731e5882747d4bc1e4514a58db15753c4452f58c29c7b0a722c29cd513a46c2046389d236254978db34c1c47f1531a660c3c96d2e648c618952bc36c2c86d15e254b128424c354a70aba9660c2c8498e22ae6a93e14e3b8499621bc6d8a095e46cb34ac0c12c451453893176598530ee17442aae22c3f80fa420b30b329c91aae2c44587f2722845285d334274588b1976182334d31061a4448b111a2ed5710a22c4e94e14e6a869a461663f92119c13e3045d966bf8c28b1112274318a112a24cac99711660c9190e01fcb33344293e2842544112622c2ec530c121ca3997112b58608f60d69781943e9821fc29c8d12a2743a885112284528732b63543586311648c8f083176548418b3087304b515912f2ec28e609622cc6995e1594e4978d330a4b80f266a5628ac29a908d4946a8a2aca4dc58d3f26a4b45e5211655cc4ad3909f92b25a2d4a4a962cc318bb2422ca6aa9e1761522d46089520c69a5e0892564fada2c64bd5931d1f)
(k 8 27 0x5dcb196d286286a7a566389b13d32c4b95b3160c34acbf13a05aaba95a5e67430c7d02d4932c64d4b28a52a627c55a7e5988f2f20f627c28431c9f1822bcb50ee22451c5997616a3e85597e4855f31e6549a8bf1762c641851c6aa6a4845d8c99571cc2ad8f5acad85f94750c10ec3a56126bb811e2749f156c39a627214b4f4b495951d3f09f1821e4bc85930620c5d9952ee1dcb329c27a5f4b54ec2bc64cb195713a49cb317e4fc29cc753c4ad2f47c47c458958c39621168f8ab1865f88fa4e166bb82acaf25c4789d1268d8c596e13e99830a0ab4fc958b54f44ad430cd2865d98e12b47c35885112274528bb2bc518a1a4223e478a796e54d1124e2566d94526a2a52326e05d8e095e9796d1462866d8d316232c50cbf14562c4582c9864cd2b16623c484b72f249d1512f18e12b31ca12fa13b4bd451155045993927a594668c114a4d4a493f14747d25)))
(br 147
(k 8 37 0xcf16620c4ba3613a3f89da962aed18a099619628416ab1a7a5f4bf96746d490ea514529992ae28c9db260b32dd8304fd3d25e8d92d27616a1f414a921e4c335c1d4b104f5490ea2bc9688558c528c32fc53d5313d48c4c4578619962ce9d959165524969232a65f4428a528a5693318519e1d453c892a62c4919592fa524428a528aa184ea2a56cdb14e31c90911099a9217d504438a125e534588a091b11b102a19472ce4b4a693558c18ea18a2ab6275830ce17e5687326614e59c45caf92f19e2fc4b9ae236a3856a66a485faa61060a49412668b943274a989735cb303a97e9e835c7b0cf504c48b129e9085a9630a12249a95329a275110d728e2a51536c52ca31aa4ec9183e8b732c2753108b2acf513e4e49b91f)
(br 109
(br 79
(k 0 0 0x0)
(br 139
(br 122
(k 9 26 0xb3851ca19061869584996a1fcc71622ca2ca538ea26e29cb704b2cc2c44a8753521cc5989b29228e498a726e31c5787127e4ccbf0b71061269594a28e31ccf0611160c258839142204448a92b429ca191b2662cc5689b0af4ac9b93a04b93a4782756729c498592860fe5a85a97e2cc5249a95931a2247d03d93a07b2dc8907b1d4388871656342a4572b45948d96726650cd49422c6504a59bf24650c99a8e2860da548a114320c2b47516607b6149b91e15a4ccb18a75046785783594e1cc9b86791e21c9d66c61c298b188350c3f99d0615e41aca71411f41f4511662ca508598bf2a4a508f0af2fc498a10ce2b448cb709d11e398b311b1264cc5992e5883785484496257a560d22bc5896f2661dcad8538274691424794507a56d4f04f67c24d2b16a1fcc32ec2c64dc5495f088a9e23d4308f24c5284994314a678338fe5d97314b0a08924195f0bb18c9b96e0f650c2291b2bc2365ba5e0632dd3f0a5926958594a914b29c959430a12bc29cb531c33c438732964fc3f91b1022dcb3051c932be2365297626c97a660a52ec1b4930cf6b4c48791652a49797e11e19cbb286a59672be5ccad8810e613a23c8b2664ac9785f0fe1e4274b30bf93a5b8999364540fe4e94e2965149fa4a11e638bf30cd7)
(br 146
(k 9 25 0x12b29e1760a755d2b1dcbc96b05db56b294308d8ee48c599435fceba9e4bca19b72f65ac55d7f2f24d45fd4117f59413da907c55c538a4a561a8ab9651822ba8d8d3296418a78bb18e4fc1dd232962929584b8d2308bf98d199504a59351574ad9514b28a46c3b9ae1ae2bccf0a4afe49855d451a62849a9492862f261a8e29660ca3ae628a1574ad5d4e414e1122144995217324c9c8da15a1b4c487d25e294608b11dd411ae6449a9a5024ca952c9a95f29e1dc3595717b50c55d1b14b35c9caca10a50c811bd31e4d4c897d2565ccd29420af0c250c679391aeb297f0ee51d850a795e52cb993928e46c95aba2ae614ae8cd1822c45d8931235e461a8a1ab05d1a4c293f10a29c44b121141a4cf14a3045cd4112b2b452cc38a7a3650c9faca2e6505470bb356618ae99330a5146393f5fd4958c2f65d8a7ac646c60856c2a4a70af2fcbb0ce3569b943166214b989b0d320c29d2b0b54544b0bb2c430cb19ae12b46c4785914224c538588a734cbf8970204a111e55c388c335aae9411630bf4ad492ec53c5f89720c1768d9ae28256d651dc112508a294e5254b07711b2ba594578932e634c1494513620c4b9471a4528850851c42ec890893342ecb133d81)
(k 8 22 0x50448c2d5434e450cadaca15aa58224ad53c25c9c94f5fc27256c3baca3a8294b396932a4ccadadaa38b6a2a4d42da56a5a286ce84e491b522b4ca97917958c5b52d2fe4d559147524312b199533a51c285390ee4845952d2821a6ae8ac9632d459452ada15e918678b197e9983aa2a5d85a56b33a5246156519b16433c50a862b2888b2afe1765243989b4cd8114314b594a395d31253c3985785097615aa194729627e3989356c59c5796616ea08b694109b1a53335c25e236c497e35c514524bb18955c4dd670a79ae5a8ab9822928d8575496b42ed4358c5f4538af14a2842f9662cca70f6c49422144a8978fe292d69731361664988314a66d6f18922a514cda9611b25e58caf3342bc5f9a64cc15a2ec5489b0ea5f85d8770b2579620851a44bcab96350c4bca10d724cc705995a18529ca10af25e5d87f13645424cb118211424c7109a91529c6b87925e4e9860ceaba5794b16a5244bd455052b)))
(br 107
(k 9 27 0xb78b755c5188b0b569453d3d24aa99b524227ac289ea6a292574c2b120772547b13550c5f91127ab78ee5043e8a4b0a4b4624f525c9a8af26240a924393525a5cc9993b18325c1848b312528ab0f50d2548a091e5d81cc1fc92a9e2bd5359c54c3f8c78f659c558b70b55bc4785f15e2863793528455c578a93042a62dc3d9ea1f49a95d28244820cb1a7a52c45873146504968a7a8629e6787a9124cc53c96ad660c2baa7a7614f4f49293314f33ca197315652c9693b37a5a5530a14d56516d125594aea2a16b53c294bf12a60c579ad336304659414ac2ba59cb794908f2b4958870ad20423c4596e1f49a9150ca141286ab96a17c3f8569825d8bf0f261858d3d2ce0694944a8a560425caf07d32c504579570a64485194f4ac4ac9aa864b49d82f2524548ad2ec5baa618cf5189454998478ad16a1e45f8c130d471652fa194909832fe292a391518735a4ec96ada6c4ca8be9655e454d692e64d45b43488b2a630d311470f553c558c119e455431492fe51ca9ad62420e4448a92d62fe9a8a78f6614a68cf15e1864d56514f2541dc53ca12763d4b28af2d53d06901c4f51bc5985711651c418b50fe25ac284108f2b41c54b0f5194c315e454614a4acab38a799516a5e4b49351f414f286619ea54cc38a328e3045b8ab2e633d3304aa7a5349d92d38a50ca496550428c25454cf553c3b8cb35e16c30ca99662acb994115e9593a09d07333d532664445b53b2921734c54131616a7a92b09d19e62cc7a860fa4cc631654540ea454548e6595890af2ca2d42051515a59822c21c458b61fc3e805a5650c9d1470ae478bf30d3f0508cf0a155cb514926253c9d30a1e44784c4419852d43292a106528619ea66416aaea2a13d5748a9652f2484a79495040de5d8c34ac504891732925bc7a93b25a33ca08fa4cd2f)
(k 7 18 0x1252424d4cb86727e59c4f49aa8e25e4cc398c322a4c44984788b10e50c870ee1cc609352cea491125a24cbb05b45a9254f4ad2622dc348854fcbf27e50d4726654c6196513a284b996726253ccb0a7a5e4545d8ea24c998c315650cbf33a28c5087713a17e988bb30258d2b0cf11e27e4386712e58c5b96613d1765f92b20c4f5472fca193129221c558b307524c508a313a34c658891764acf5))))
(k 9 30 0x16e3f8a98d513e1e4f514b4aca1925029d2b2ccc107f31c5a4a2a3e1d44484e86a9ea47c3d8af33c15c6087b0de27c9f8b715e498888608498af4acb30b33d424d1f0ea1265689f2fc19e9992520c15a9691116a3d5590bf4bc21c2e95d28e4445f96b26617e49895ade17e2cd2105497e2dd2d0a92bc0de959022fe59c4088d16e23ca78871dc2fc1cc87126638a10a1a5663c5254b2ca4b52f0b6a421b4c894b22a052b28812661ea9a8a7a4a504ae858d670f660cc88b71022344e96f2662de53c1a4bf52c21c6f0bf33c4cd11242a482952116e2349295e14a21ca59352ee968a125e8d826cbf11a3d5592ec2ec8153d1b28e164d792d52c5993f11a5fcaf91114e24c359730ee56c46c7913e34e638419254bc52c9789350c2faa19672e64b43c9152be29c4f94112653c9a8c748452ca38c75645649592f12150c5b8c14cc5f9860c09261a54b1762868881e44e92f03b0bc59a96484b993507b50d1f04924a6385d8ee04e8da4d4b98b322a5145298b52cb385b0ee2bc95052c9309d1a457a6e16c8889b97624aa1ad60c118b24c62c953562ec9a8568ce8f846a865645288f8b659c2547718b4444d96b22c0f2124c089318ea588718629c578ad04f2ec104950ee5080a147cae9350d650cb315aa589d12f29628443976142968a598230c888af0ee23e5f9730bb5ac2ec8aace26d9b0b716f2eeb583f9769988f88fa5e1764996b01c98e2ccaf09f59c47c531351743b89a8b394a888609113225b4a287709f2fc870b317630c569420e23049793a9584a8b3222504979252ca24a3b92d46cd3)))))))),
(br 121
(k 9 29 0x2664bc4f8c147cb58512221a43393d0a90fa4b8d31172bc3d88fa9e12e4385d0972344789095a0974345788b1a645c990af40c2424594a03c8ae4944cc5f48b0fa53452a4215e3d9375dc2fc9baca1ac47c870772764dd8908b52c1953d13d23428e8aa262660f69ea060e60531169f8730de2b49706e10c1e8478f222a6087b07d55c4ec90a060f65793e4984f88b14f093184978a12264c4ae8c324a8a9460af45488857a2e40c5294b2cc5a82a659849d3516651c989b11475e457a0626a9d843a9e116aa89a8ee27c3ca7a1b92f22dd3d24e4acb094326e4c53311f2a44c49ea721955acbd95b18652c9dab24bc4f4c288dae28989088b26a2bcb294f2d621ca592714246cb392f25651c8996145c65c4d51f11f4ac9888d4340554d4909165943e9132864acc48b31215dc46899a8e5543d88f89f45c21caa91f2662bcab92143447d7911714697845cb70fa49c9994327a4ac2bc9f1520fa59a9e13e1ec9d8a12d421a0d29e94f2aa2353b30a284c345467454c9e92125e27e4bcce95928653cc322e9a89aafa22eb084ed3513248446a1a2b2b689985ba6a266b8917206264129131dc4544d4819534f4979210f244cb68ca27a454b490d69440d851152844340527208708746cd89a332ad497128653c3c95325e25e6184c91b49c8b8a111b28c4551308bae64f53959440cad2623689e913133484578855349d0bea420f25b8a51322ac6185289e2342cca3a7a23e23423d03166318908de14a2428b93e22a3024355f2065254b14b15624c8f87b11123e4f43d8671a625c208d62844f5650b366d3512b14b4f48a88b21c23ca308720622e8f92b296a781a4930f61141984f24e234af1471524f54d09f4bca7)
(br 139
(k 9 29 0x6b4dc4988332e614a39250ee53c5688910e1ec22d0714b25a31c484a491614752cc08af29254d2513313a869a615f22aa58a5a8e9588388aab29d81265293a5549d88509e434888b544c2741864e97344cc2890aaa50ca791128a5249a9370a756c4387b40c08a91651c9b9250c64986908a1743c87d0da21c3d8a534cbf0f22b45086d1322342dc568d64345781f9661dcd32d656c0f63c8aa82faca2d46b0ad524a28ada6a818998274d322a565211422644fa760ee27852c51d8b34c9a8a596e444b593b22424c36a1dd39152b29952fa444908b521a5549285b95a08b2dcd315522459a261455c42948194b4854f0a58fe24c1852126a454449490af56cb593b41c29454863a0e1525b81fd732cc5a89095e2e83d96b1661dcbf9070ce2dc224c721c0f69688913e2d4a396922a4e52b04c87b0498892648b093294d30e62bc4f8b5152454bf47c2fca5a3609693520c548a789aa0ea584e54b5cc1e56740c9d9270de43c8692526e1668d84e9862fccf04f8c724a6184f99e50c898a915e4ac29c894bc0d6638359522cc5688b08308324a2b4958631ec618ee1430c6a38d4a5e5646991521c11252a2227251c998b322252caa8b51861a4478ba23e8182e91b2bc274274a50de2bccf12b286498ca95526a4542b92f1521745757714e1a44788f90e2769283d95e14a5682b87b0ba4988db0a30d2102b9522b41ec199261a44791515e5f8978aca5a1945f91f1391472861445f94a564348590da2a444aca444478a3aaa43429495849a7651c9686911e4bd250929331522944490d222b291a11a61a2609e2ca898b5039294a5915284bb)
(br 129
(k 9 30 0x2560ba93a5aa424e49683909a11425a4e9216944495105d4f44b48daca11b5c4968b894a4ac33d2111324c879313123284b4a4a6633c90a1a09d44d550619464ac4fc47d532b629cae94b28e55ca19372664aca78a94f45089721a6794326e4fcbb87d1422944f8a725a57ca79590294cf22c2c8a10b3264388772361843e88914e4ad1f11b29e5190e0439321f46525652c9308b25608f21d1b30e57499a0e2b2284be8ba17646c67a76186878c3843c9d13e224a30ba1a43183599e295270611552de0a327d472b60f68f834b5a276cd85dafa0f6d193a2a644898aba20e9988389f2624983d94e11e1f43b8870d61fc2e8bb14e33c5a9550e24c4c3485351350449262d4a50b55949e861890a6659c3c8aa264294908691462d4a70a716a594650c316a2942ec931321949389f1ec12e8d8872862ec5a90f2664e4a49270894845299e8888698532a46ca39311315d4a493d14e47c8d099a424c4958a706328ca591310e47c850bb2564e4989512ba5e49e89321e47d45)
(k 9 30 0x1730bf4ac428a110e524ab9861dc30d25052aa228c99a5e11621d1b09325e2766393f132ad86196e11a21ca905d8ab0c7285570f634c5192d092aae8686b16e5ac4289f0931555f4b29512b224a22a15a9291e22a8795f2ec9b81bcc72d42ec6192b4bc5bcab93e9d8990b28bb2a243cb092f4ec5493d256534509372b29985cd714cc989692b21b4328ad2c29d9792724f45a95314227a6184589325a294999214ac5493a1512aa8a96516a2949292113b4b49c93d12f5644bd4d2a69f87f44c1764983b93a4ccbf93f15d5844f9660af9692b25444c8b527a9d8bb2a6654b58a8a1a2fc4ec8913e5e461cbc8b513e63a261fca79492564d51f11309d2928694724246c9e91f1562252704983b93a2bca317e21c2ad1f24253424c2664aca31a61bc3493f15621c9284997e8a899a7a1fc2bd210b71568f88d22c1b4a592b2ba494528af4bc4ac278870f24f8978a32a413530c9331c112614b08a92b2485152a61fc4953d44d0709d1074ec548548c315e52cbb16667822d2b15d4345986d0b31a64ec5d859ad65249594f47c9685da4222647cb395325e6549c93d1762cc5a9212929982248b4d417e61a2a49c67a2211530ca7)))),
(br 129
(k 9 33 0x4d48b8a2aa23d4429132223cc9d89092322e4595511759414e3b97623c9f824ca58832624f42b94f0ee0ae9195326a4ac8b23614e17cbb1632ac578514b122e22c992261451161944294914a52d171563d8558fe2f253c8f47c9785d88b94e4ac3e88b15624c5d84f0e61fc2d86b2f21768b94e14a5089d0ba1c4428579321764988ba9625e29c7992e2f2558578579763d91b0ab0935e48f47c1748b8851261f44585f11e43858a26156246a3829d6b4acae95313a2465688315d46c25d1314b2424d51712b4350710710d29c3f8bb30c6303b9e64b4a29492ca57c9a87b20e54c9e8c302c4a73ccaf9530f612b48d071862c8bb2264449dab614e2ca2e261c918bb0fa45cab87933225e9692129c86a3e10a9585691e21d0b028e4b9624444d91345c47cab10730c4290b1b42c44392b1565982647b2d630c4448b8d623ead84982c98654c3da7a26c14e419124ec24d0b09312c8988731c5ac2968f94f2b6a387b15608b41cb68b128a274558a3a2e18725eb887b2fa45c12d652b60ba2ad352928fa7212f20d3112f55415e9c8b329e23c8713d4ec2ac4e84191a29c29c652b690821d5542c2c446a1a20e8d88b84ea9e48c2e8871560f65988f1865d89789e94e1dc8b8b327e888a187a9511652153915120c5d91127649842d4f0a78ce21c8395d11e4584f0b30be14c4285d25e24c2ec6345c21cc708f8832a256c9693f0f248c8b18e42c8890d16623c4394e23e29c2794314f2cc639354c44d49793b2625748591723644499294cf)
(br 99
(k 8 21 0x1390a725e1fc9184c8a59231fd1347cb589b1554eca983584bd472a64449a89318645c8345423ea98c324220e9185d14a1ac3794729a4449da5623e4bc5f9210f211625c8d1132845989b09329425e8a852a2e9588a847d4b24c6b0934f45b8c30a291a59cac8531172944288f2462b2242498f211a9e8bf132539d62464386183c94e47c21c8b0a759c2f8498a72fc9087a853896518539660b20c3214a71463585394a22a4b51711285883295394bc5989b13950c9b93f27a53447d3521a4c49691522248c9d86b10e554cf)
(br 87
(k 6 17 0xa71623b9251261aca98bf47c48d0728e2645da424d49584ac2ea3e588b710e2b22fc9da1a1762c48a93b5544d85887b0fe2eca10d62cc49a2e33c9e92f)
(br 89
(k 6 18 0x44c5725d1345c478871564548695301fa2e8594d19e22e2ec2c4cf13b09d0ba1bd1727a4188aaca216a994d222aa853d394d445c47cb719eb1858890a169588992b4fc47c6791748c33d1b)
(k 9 30 0x1623ac23485a421623d8990eb30ca4875a4a4ec4851b08526c46c8710b1354844d94924a21cbb07d0a759d2b09908a484c795d2fa2840e24ba4a48c888851368989089d06b2c44391b1e65b82e2859322249a94912522a574a48c126a1fc3c885a6e4984c90e1325b88892510e2dc9c95727e1fc909351765397e2424d49d86b17e4dc9c99e02c4bf25c5094f0f628c558932161844687d1862ae554a294929e52c50a2e4bcf305f8ee5d84e8b133c24c558a113ab19430bf26c2fc5b8852b6234558cf1364fca7058a6e17e8f89b0b745ceb11f1172ed131712a2534ac92141c2161c43393513a2845585313646c7585888741c519131dd2b14a868859251ea52c3c8a510a2fca70fe594868aca464cc3cd351821c44c8a78f621a4795347c5188704191f4848589190b0a109321c7f1352fc3789a92347c3d53f0a720ca4a5623e56a0e0529e65940fd0b0f32163b81e52117ebc87f079a4242c9712123c3788595654c3d89947c518874442ec4ad0744c2428f9472a65349a8eb11f41cb70f3058a262acada429d89094729a48c3587d262594aa88514326648d1f1764ec9691127e678a7809c8d2aa52c50a3e4fc449150920060bc5092d296a289d2161a44fc5310a304164798c11e45644ec229330d21b463d352c49684193a2263881f46715a2243888f84e24a4fc9989b3cc41c534842b50b25c0ec8989b1bc294214514ad0b12944995309a8f820d0729c8a90d09c96253c9f9e616544c8390d1624e96e1622741d68fa4242c5086512630c3889b1fc41c798932165248889d4ac1e6539132564543390b21c2be8990b2960dea78871361fc959762564e4429210ee554969110b14349284c8b144c2c4bb1361324444da2a5f847d632464fc4984ea7226c4e4850fa0e23c93b2224b43595521a2eccf45c8b))))),
(br 129
(br 131
(k 7 15 0x538af28e3c88715227221c8b1351164f851d3517b2969c8c315348c5e45b48430d1b0aca6a5e4b3a1e24e4d50d04d48b274c485528a29c8d8c32c417c12c5792113e00c2f85d16a66c548f69784783c9262a41e49f1160f2878b2a1a46c434459673065b4b89450b24f4b14ec2d4ab)
(k 9 26 0x1862eca52fa4448d9272ca4d44289922c5a84c9171624f52713d212964fc23d170be1e4438650791f48b50c11e4185d18613c1e8a51322bd5b0b11641624b84b1561f4578b50b235847aaa24c51c15e8b8bb28e5b43287d0d6544b391b08f1214cd0d50c2bc588b21762bc2c8be2ca3d53918c22c8ba1e05e11e0e45309e55c3296124646c87a6203da864c95b2422bc8586b0f22ec264c314a6388b9521322ec19c5d96222c770791161ac4f5112422c431cc31111ec22231c549391ed2f049aaa43d1709893a514b891127a4341e85908b25c4c8c715230d0b11121a5594e0a71e43f8af07b31c5a89724e08323ca390e45c5d93e13310627d210b229e578c712709d27d0d0b10b266c618b52629184ec9f42c27c88a7e46c0f24e8b145c5485888590e26a9097718e2428b89eabe44435976598138675acad94b28a1746645395710e52c8315e588a792123452c570570baaa82c48b1a409d58c831ec52c908872a24f49314712621c9e957296132358aa8f6a98358a92924843d0670d62a45a8588af16a458592a655d230992aa12e4585d42c8d8b294726229e9c98912615234841a7a08f2c449a461628589613d2d44b9212ac15e3b824863a960f6d48588a5132358b50be59c25c529212926a42485f11e8586d156418a923697822c3d82b11e1b45a87d13a9a835a9655c0dc4593d1322589a89e1dc1064e9620d620c5b04b86b5ac8705b29659824d351170ee35aa62b223cb58b506b22d0b07d1352d4ab012c9d0fa4185398e2bc468151522d4138a54bc9f0a7aa20c88fa9a9a52ca5147a824a2e589310b15d4be82c455896b38969174842461ecb111e4589a91710611c5989e135484978472bc4845f1234f425e8b9211ac48ca78971351f43b87111e1168590e2724d45284393a0f61c42e8f5484b52ec4cc0a72c4639ea2245da6a2eab390b2922d44e54b43d1f))
(k 9 26 0x2466390d12f1434944ed451864ec9b925435332a20772ec61a462a21dc24c5a8a92fd350869761dd150359167a84351b22a838a71351628f84c8b70f248c5793711a0b522c930bf2a4838a71642a48f94522a49445ca38a927647cad9169f83b8a910e52cb0a6211688821c5446b0f24449d9864dc26c4ca0e47cc743c3d499a420772fc9b8b10f221c4185f8a62768394f14e49c1dc9911e4f841c459061e49e8bf27e484498af14a21e4f863a961ac48c7706b20e4843192729c4789093d27e8d8a923e338b31210f61743c88714a54cab83d8790ba1f4b308b04b5c447c3ea221b42d54907d1eca990d14a4dc09e9992723e5993e1160e25987a1664848b8b214a30c8508309f22c8f92711e54c9704e8852aa419360da12e458839862644398e1165491b0c708f2a41dd171360ba45d4f12f20c484174a92fc16c53c5151f1dc2a94317e5241dd2d2228688f84f27c17427446c5d1dca182ea5a0ba23c311ea5984eca2a2e27c9192f2d6162618bf12122c1c4b50fc08223c1b45d53c8b88b96631c7a85645d27a4bc47a6e298258ac8fa0964b88f31e594448418de2345347a96223ebe85a88f17445486a223d97617e50c5249b0c747c31d3708d2a42e8639762663d95322e20d0f42c4fc4595d0da4b48685d9522dc9184b13351c8d885090a463389195e1629a89393f1524b9562862ec4852315e09f41d3b090a0e4c4a79252c64fc2696515e2749b25a2660eeb284d25a2bcaa94f45c8893714b47c484ab27a2cd39)),
(br 103
(br 135
(k 9 28 0x19626a6d96513546ca385358c26c65926196a1a4a1962fc3c9461771355851b13a5d88daa6196b48b48c19968f85251f16751c9f87928623eb194b17136c4e97926e9996d0589692c665a4e2a681899832a062a63b8a31b652c4d96132a574b79175642669aa8a23e36c65a760db5845196726a354a98c4ab649cb693b13a266ac94348c46d4d046ccb276162665332062bc2c4224cb47c27d4908b2742749311b26c40cb54d4c68c72b65e50706ba4a1652a656d252fc5894d2d25643c89d14e1dc8394327640c5d91b4bc8589189d2ba21c9f94926e35cbc8b0a161dc2dc951034bc24ac689d26c26d3517e988b08cca0e42c518b525e26617e989b645c41c931072bc36cc716154c42c9aa8617e2bcbb13b0cb50d1f099ae25852508fa7e59cbc8bb22e1646395325e49cb693b26a50caca468a848d031ae4c44d91b1070a35645396758429cbca3e1764bd3311f0ee29cb711f1461dcbf051a3631c5b8ae976b485d88b45411622a51523286ac9810919162b22c4a75842c5790a728c47cbf23611b262d49652da604469372ba534bc8a2a46998a19452aa928a1ad217ea499612331c8d8bb24d0d)
(br 107
(br 129
(k 8 27 0x2eca09769e88728636c4f836d4128a5cc2d88d23c46c950a78de9887308b49c55c9309e912b58299324cc5387d0339168f8a329626aab91f0ba1e4a195f146564b393b5ac3b83913b262a78a70fa4cc5052109ea4247c9d11b6841469d921434b305989114625412e2c9324cc2ed1f2b21169f8478ba13234a7a0d29885948f9322143e89a2ca584cc94910a1f5432d43548694124e50cab8b523ec6856c4ccc3a4252cb595913347ccd92d27e9e9310d2214a989d11a1f48692713e6584587719b32cb981aa47a7a1dcb50fa4344e93323e8389994b2e6584a19412ca4fca28968f246c9393b2ce36c5a883a6a8b819546d3d49cbe89311228241c294b548412a90996262ad89897659499890a1a47d79)
(k 9 30 0x2de26a32d3527e5cc5d88731652ccb9712fa57492a828a9530a0ac21229aaca2c21c84e892aca268a186b22aa389bb0a1495949697e0fa9781cd352242aea0851a762641956f2e650c45832a8e53c2e94d13554c4689aad21b526aa094725455d151a94fc2bd2f0ca8d25aa7a08aa6216e9b84ca4a484528b511521497a8216aa6af20d24dc8d89d26a26e8a8b2a9622424ab29351aa27c529a10b327444a5a16e2ca4da762423b8398990bf2cd0d1152ca4bcaa8b7116564868bf14c2968d8bf54c1122e8d50ce2b25b91516a4ed3313b29253c4594b1124cc5fa8608e2865f94b2e62244e85b08b1363987f2a64ec9990d2151709e811558c2bd3516a4b53d0a64fc8ba36236d18b1a620952bd830af4ed4111b2761a44588524a28e6598313d22453aca28e4ec4493127aa195b0894bc4f89daa66d933242435270acae653c50d2147c54c4c83e8a328e18c3488d13e1fc3788b29e1e4cb09558c478659330f22bc2d8870ee11655899a4a26a2988f1325b8928cb47c26a9e96a26619652c8b11528d3b12126aa1815e55a364d826d792f66248a97e45c97a0e13716607e14cbb0f254c8393316e8b90d1aa25c9e8a31561466589f26247c93))
(br 129
(k 9 31 0x10e1ac5589a8fa588258630724c43c86523e4bc438770d65781d08f124254328850d60743e8991025385f0a731c5f48f92645c4cc9e9b616214126a5891f22e484bc94910e4a8a50a52246a93110a1948b058d955042697f31a49c9798514f31225cab8af23652ca990b2464bc468351aa5898d5c51f27651c4844844d5542c5611355f42254d2ca2424bca093b27e5c4b2a925145ac6d9231325949a91f2ae2343d88708e16a538b386511f354cb1734bc23c810cb46c264930bca8647cab0a196a9d8838a08559162d44c9aa5149f8a7a762469796508f16a8d93517950c5649792147d4708b01d25447cbc8baaa820e4787f0ee53c4b92f08f2c4438db1265a8d528a19c6586585d2bd71091853a165a8174b54d4a283292a59a7a09a3529e8a094f3543e95506a214a1a5a48858c1ad4741c9f8772fe5cc9792d26231c2c4224ab03a8f8539b624e1168fa1616220e3e99620e4845aa760a516a11c2f94747cb092f2f2554a48c745c22c6595e4f85e54721a5ac919330ee14516627a4d53148caa94313d28e8d92f09889146ca9869091a7a9096a2424b4a49532ca504a292f57c5dd3318d1f423c90852962868969210ee1f48953c51c6b22e0771f422cb10b54f4358651aa14c1224c42f9572d48f08b28e9082cd3d2464b417d3515e22c3286b08f4844c57904391e2bc2385319c6f03ea9e48c8909aa4248d170b509245d2f11711213e3ea668f83389a811d4748c22d1b06a51485a7a1f48693132cbb)
(br 131
(k 8 30 0x2465784586910a292a992108b24618c908bf0631cc6713a236868b7044a8e57848b36558a3b1a242b19271461641dc29c9124c2f2116b1a464cc22d1b0fa204498a0ac2614b896728a5344095727a574a48ab19ca58a086a5332c53529e47c498af10d28a494a791f11206a9ea46a389188529a47c92858a664d448c5c5350f65e48f93724a1629d9222dc498b22464d43493b2922ac408931352bd5312349ccb0539965243e845a3e54ca293b15723655a1602f97e42c2fc9124e658770d221cab8518fe0fe3d8a510226c266339470fe26c4c9531165588f96a1cc5789327c2c411613349ca49691364f49f4d4ae90b06f26a9091508143449852d35276a39962dc484b515eaa88f81624da826449a9732d2574a499b2fe1e4a582f17e2d42c89d16e8d89f45c2acc7)
(k 9 30 0x11708f1531261a49ba4a2949a8b511b16e1ecbc92328651d614dc53c6945c29e9b8b622e22e9b87b1acbb15b0d25bc7d1432244a84885da7a2744a8792bc48d3310a27a494a287929a4d411b23ca194914a21cbb27a9697e12227622e57a6e2151518b12e48c9b11b117112454579232ec9ea5e246538cb05fa3650c22ccb49c0589162fc5b823d8b2fe25c5f8ab15e2dd2516a45d1b2ce5cd4708929c598292a197915e5ccb3a8e2ccbb2662469f92f021d1b495272aa338498af1162dd3113e1121aa4cc47cb51b65253d0990fa558bf03289a21c529412661dc8d9661662952d0d528c3545f51f48c2f28f859146504918893325844289ea365254313f06f32d150b517e8b8968b513f36d3704f45aa4e5f88aa621dc5297f27655c8b93712e1fc24e6592111645c96945091294b10db1cc17e45a3e1b64082d45fab2558398a322e2c4659155c49f13722e54c8f98e0ee2864782d9212c699846d372cc454a29210ce918b29632fc26299a5a0ee4584353b1894b440886a9221a978db24250d171210532e25992318e61c9b9171120ca86822d175144c47d08b4b51f14f17e5544dc7724259ca291f25a58c59c5990d19ccb2ed0b)))))
(br 107
(br 138
(br 121
(k 8 24 0x4396e1dd3b31e1fc4ec8524e4aca184592621a4849aa3e28251ca704f91624c53ae614e9284cd1f45c5084c4a090d23636cb708f92a4692b24a29caf14508d226a09552b24d45387d10e20424cb72cc24e55c5196e24a999732ba25c4951b0da5149a89290e2bc44d1f2862c246aca0a72dcb995707f24e11a89a8e07f4cc932765bca18b312713c22c6f0a72bca7890a3e24e9a84986f26a2bd2b14b2ae4d49985ac534c44887d13f4348f89b25653c9f32c3043052b2262249091714e6a84593319628e9294323e5cc4d87d166354958a32ac2dcb089aa9e52ca093b28644c9596a23e13e9d88f15e28c429251422ad2f0851572dc5184fa3e2bcbf)
(k 9 36 0x13f26e58c879b62bc5f87f1462ec599852e259c2eca087d2aa6246a96557436c932be514a38872b204596e2acdb10f52cad9432b2354408932669a8c7098a768684fc468b32662fcaf88128e6d95918e435272422824cc9094321a31c43a5e08736d2b0b753c15e4fd1b4944f814c9d1410811765595d36660d5724a4ac638b314636c1f44509d1acb584f91613e2b88d88b27e0ac93a2057309d485330591f46392b0b34953b16508d92732c2ac7d17621c418a305b8ee4fc9b96b43432c8b06f2fc6389fa42a091224a27c9988b0c6434a58832ca2cc909371aa2965b84f8de2fcaf88717628c7f0b0855c9293b504979b64345196e2046a88d2562761123786b0cb13a3e9252ac0ab61d4131c85097ae2508b98494bb2ba1ac518971663042ad73504494c72565bc879371a1029877304518b750436cbb08b0deac8b313b4f49292b4cc9344c2dc5c486a268f85053b07d274a191313b49490892a8e28ca79630f222c4d411ad48450ca5642e94f26a20444a761f4c10932bc2751b10e1161165044cc9e9594d4cb2f257420d4f0cb48446ca324a5b82d69a96e21c8987d13631c7f12b57c2bcbf09d4bd070a31965389d89296e14e514aa93728624c9590f0ae5dc469333d424c24cdb10626c3b92f2d2484ac95e2843266d94b2b24bc3d4b2889276565430e620c5098e2366a91f015d3b18212c9a8b70e617499a5e5845983ba422667a87a86936c1026d91f02a4cc9312f25607e5753b28e61c3595e1ea26a9590e15e4945fcf529e28443a365d82424fcc72ca5849a93728258c4193316622cdb236b987a92b23e2ecbf13e8b8978978b745c6d88b8db21c2145da8222e6a87a840a763585ba4e12f27a46c45d3b2ed1f0bb10e44d0f0958d545c2ecb729c22cab20e27cb5))
(br 143
(k 8 30 0x22616e4ac3e89925a2ec4d4cb274d0843b6a29cb28b509d10e1532ed210f22965fd650c72542ccbf21a1ab6a4c48892d651ca196921a4ed131213125a5b514b2b25a49089f15e11281b4223459486a8a17695a2e15a9886aa924cc6856d30e554a394f25629d212d65942ca8b9992b25f450ae213b524c495910e264538b52d6594a5afe55c45d69117434658ab20e49c9888d6342069aa362d21354ec5688d32c438c714e13a558b517e2668d8539762cc89a7a2262265996915e31c818a15e41128b92113253c5a9352964ac9893d2ae25c8391b18e978a984493e1125642257912a2288692d32c3488d09f24c5089996b4ec1163f9664bc538d504d28a608b50b70992fd350a2af2988a993b22e304ba90d26213227d3514a25ab28d511a4bc9d3cc15a45d712625245591b17e17e46c9882fd6531a50c4693144ca29e62424c4a497655c4cd2f20e4d444d3d14e9284eccb11246c9291310e2fd0f)
(br 93
(k 9 32 0x29e24a234ba969504a9a7a4bc3e8a50721229799528e564a69552a65a53d0fa1fc494a311b22c4ec8d13d25a1029d9aa0e452855d2d2245a4a113d32d1314f06f3549d05b92f08a0cc2b8db11a22d1314223692af224a23615e92889a5e224db12f59c16a97aa62cca48f513d25e5045786f0fea78a728ab2844d3d24a2265a8a72b69b8af82851317e6d896a5e54c2347f13b53c9ba6616e24a4cd2f26e077594bc89111254c2d8ca22c23ccb2aa8682285aa2650c3e97911227451d2b2de434aa93712516a978a528a3d48713308f1bc4c4224a512d594ae95b2a6af84cc67182cf8372aa354c78c39165bc930f514a53c998d52a614a4492512f29ab294510e87820c5088b2764849587d1ea53c5393311b6649689e87a9564849887d25e4ad2505b294db102564ad89da1a24d3513d05aa7a24ca287d25a5f4b392b04796a2425284e9aa0dc638438fe10eaf95708d90e968690ca26e49843a262bc9894511aa3a820b529e4dccd9591aa57c579354f49092d25628c3ea7610e5382bca543414744d414cc54d0f40c20c2345fa86624aa90d25a51460d3b2563542fd5308f52c23c1b8a50ee54c379261b64dc46a06276ac895a260d64346d9790ee2345fa6621a26aa48ad4bc24a40c96a820d45a89baa63d4bb83d49d3543551325e90847896935322684a996913a269372b224a9590d04a5e41347aa422945fc36cb721a1dc89034b2a16e40a9615a25e6085d15e504968252f22b83592f1212dcd502ba6d94523620d25134a58569421dc7a8a51aa4cc6345d2065644e889234274a0826a5a40c95a2612d36c4342515e04d495212962045290f24c224bf56d17)
(k 9 37 0x3cc0f32e64fcdb21a5b90345ca18a3a6e1969592f11a5387314626c9d812e329822544bcb71368d89a8b741c3049304bda9206654609550a2235412f24fc1aa262263cc8b9210a732c519aa0de5588d88b20621c9296643c27c22d6527a5b8252aa234518a106a11424c850fa16e2749524a1262dc8314a13c37a2625c45d3529e29c978aa832a5a294bc89725e6649292b05fc7321a1dcb72862851724e40cf311725a4ac9b086a268784aa3609344c26a228d52868b91b29e16e5396622e4eca194d3325e4a794725e224468a52624aca98a324e3cc81949097aca8d9211ea5148785ba6a494539b608b24e14c5292505e8989f86f46cb7845a0e28cab0a0a26214a492b06aa82908db21a22627c6083f96e34e6d91627a378f528a1215fd352de12a3e89a9134944d42fa0609d434959e61352ac9b85716e8d890a9e206538ac9351aa4950f32d3309e94e5784ccdb2d42341b64d49f1321424994b2ee5ad0316349422ea388d50c4352b0e62425189b16625aaf92f21e638bf))))
(br 101
(br 83
(k 9 33 0x9a93d27c3ba6619c408a30de56c9588d0f625caf87313d05cceb4fcab897266282959631355554722a498a141c5793125a26683ad65dcb29672923542588121a2544693f16219cad89125628c27d470e6938b306310d1bc9292d27a4cc5087b15a4c4b388f1664fc5b84b22a9188a98e147246284bc92b29299a1e2ec2fc9095904892b48c5f8ad3ac398b347c2568aa8616213e5042fa91962a387b1414cc519651760d248d3d05d94516250490a460d24a93320e12a8691f10a5948d40c5042b431d471629184d93e594db1350b10b149d1525a5244555926e5949989b96b2964cc57a465e44f8b72be16547d0d2ba2429285897e1b626a8aa9e11a354bb1375342b25b89d29225c5695d0de5343d8a5b1240cb382fd3513552c9f11a3364a8d5159145254b143c454928bb0de57c9695b2924345f94f25626e91a827980ca2053d21a2fc5892125648cbe9312aa12e53c17d7951440c8513f3551f1770e62fcbc9952ba5044d94f22a4ad3707f4cc5183c8409b628c869212fa2148a895017c249211469e88504d4c4ad11e468959aa23e2d8690ad27c18c909551e61ec398c10d227c3c85b0722426d80392a3549696213e5fa4e11a1ec9f8bf0e640c428d50652044e89596624e7986f15a1986088f1362745188d2ec254a11261412344b4930b1abe11a4791f17e4fc8692d06724d471231ec2be2fd2b4dcb284f52b2422fc9f13f13e1ec3989b0a158d7913f13f24c4fa2a1462fcbb04b10327d2702593e1f4c131c4aca4842856aaa255211235145554109543464d1f09f11f2925144ea56242a3afa09327c95a2a15a2c49113d2850715904d4c4304499462665888a97e5a4b884f8b14ac5e54943d0b)
(br 69
(k 9 30 0x12708a96e28e28e47c578a624a44c3e9121532dd8b142939490b14ac3d8d512723449d3307f1bc27c813cc2bc899b656c13a798bc8db26650489962818455132062068fa4616e49827d6b26620693a1a15e8d8a79352f25748188a84ea7628caf87b246514ae93507b2665749194f15e6d9791aa98898a9a22aa19491ea4ac49c36d152b65248f8f52561dd2509286512a5644e9e65aca485ba624ac9393b14656ca6879a6686a1e10323e4949995d0ce2749591348ca48899b654c46c2bd034d447d3b1269e817c898fa5883321e28c50a8e49c28d5f23e2443c8d511a2143289b126174408770b5a661dcb49931d646caf95b27a54c20d472820b24f8ad2dc1bc27d351626085b856a82578999612822c627cb10b13d4a684d09f93e1f44691b09f2c48994115a4e84f89d4ac2744ba1a09d2b4588b714226a879269d8165212be5149293521e4ac328850f62b48688692547c4e87d14291a0e23e24a5b95d25656c9994f0ce21e4f91b2824f4bb018c3494f27a588fe1944288313e1629a95b1d64c43784f8d64349583280fa8a8f524a26c5193d27d3541c41c7b09f47c5686da1e2ecbf)
(br 55
(k 9 26 0x10b262639594549a9231d625c42c4aa0e3cc25c5f89e41c608bf27c22a639b62b4554a2a562cc4184acc728c2fcb126a13f2fd1b08f22691848d153ac225030215072ac4f5232622cca18c71d627c568db2bc20c2c5072dc15f58cb290b22a63831cb1a16b38932fa17c9d8b725a46c5797617e79a8226a2ed0f23e1762765251f2464d41dd0711f1074553d08d2c42ec9e91f46c0b73cd1543c31c87887a366d86d88aa0e51a4a1233aca094325625c2dd1b1e644c9b90b14623e5f89690b26a4dc9ea061451fca692b29228c929352768788594713f2068393b21e4b49a841c9f3ac3d88587e27eae82e90f2dc5996226a3ac40d1f1e62dcbb03552340c9a9152764fc878b720e638859b6a783ac5593e2b48794d2be12127c8692b2262cc9b8952be498f308f96e258799761265184fa0616e28c46827d3543cb113526e24c5692b2066d88fa4621e25641c9b93e4fc448838b12424685d8ee134b293d25a8585b8b11b627ca388f9d63cc5d8a32fd33)
(br 62
(k 9 33 0x27c23e48d354cc8591510f1567984f9b628e49c4b93b2a64d451c8a9b6928eb09f9750fe28c089276a397536a1469291f2b25a5350f226a27e999212f21c962276b184e9024f8488ba30491a0e047a2a13e1ecf32365249890712e878ab1023ac4850b57407f51c9595f2b248496895a6a1e69b96228c4b92715347c51c48a0e23e4cc7b0a310f2c49f13553c28e9a9675344d4a791323615c9b87f23e1eca49310ba124929d606da622ac3fa660d6ae8a3131434af84d2d66b48f91b1592aa575211315344cd4914722a47c879124b50b09f09f4dcbb2fc18c11451c4541ca490d2625d4d68720ce9a93e28e6081fc318950ee26d07166304150a312ca6842c7f24a1a42b85917496844d2736c4348f1071cc11e2544d8772c42fd0b0c68d8938b3a169b93b0589250d65f93b11e3d83f81151526a4f92e22a75903089a4a4544b90b3cc1621c8138be4e85891a13e5d9235043d426935067046a7e4f82f8a989b27c83935504418878f62ec75a2a2040fe9f90f20e9289da3e09f4549d8bb53cc7)
(k 9 28 0x47c47d0f26a4f458423e9aab251ca68a2a1627e58d212561225897941c4ad031034b441d1b13f16e1fc9ba2616e7588a8b726a6d817c9e84f0f620c58a2a1fc909632364ac41cb72064c4798db166a08454c10b720e27c6d91327427d4114616e36c4f8fe2f654c6d88d2064ac518f22cc44c27d0728e588558b758c27c878db42d2708317d2544d8588fe2dc4b8a30938d64f84f9765f87986da1e27a34a4627e4c44f96532a0daa094b25628c9988d04504695e1a4418b30ae1ac29e8995d106484599332dc51d1f0f62564f8578b116e4cc3d91313e2262e290a3e299e68a8555274ec3cc8f9d624c51cbb2920bf2c493a1a48c3cc8f8db25611a57a6e1e69a819c36c832e244c45102244918ad17624d1b1710a58eb1461125f8970520dd472761ec27c2296ea085892627ecc8810a34d42351f0535242c4be836a420dc5f9992f29988692b48c56a0e11e47c454b0ac25888315d60ca19812f247c9a93151ca48ad0ca49caf84f0e62043d88a27cf307724c1145b88f26a4cc4987748c5da1e92825627ca7a2a5bc4093b44cad93726a4341750721e52444c48d0747cc7)))))
(br 109
(br 99
(k 9 30 0x4b45046715b09aa8e5389301385f0a652c1c91e1fc67137256578c104b0bb1352d45c10c2d44dc5da2ea3850a5654c4da462c62ae928a125a2fc58d4f08f4bd1311717644ceb14310329e2d44bca72ec4c895126282928539d62bc60a7a2462068ba4e4fc1764691e1fc578ce4c40495b26a2fc4d819d174ac2768986a2769e889896226218a32a608544ca98a34bc17633a460ce4aca709315945cc109593b13659c5f8ce52cad95527a0842593515748c5793728654c53a7e1133d4498338a3a7626caa95b5d4b38bf10a48c539062569389d9d68a84b423d3b12d4bc2248514258c3c8c144c51889a0620c4c844d2d53c40d3524e081a6a9094e4f811e4994b2a64ec9891325e48c3e8bb454a69630f253ca4a1e2ea4fc918431825243c96325a56c9085297e1bc5082692d12627c9b8339634f4608a18a1a7a9f850912292a08bf4ac4ac339211424c49688944c29c5052b00f93e5aa4e25a6348a847aca64c499032642c6a392145c40cbc8f52ba5945a8930f52245088988645c59d152ec1344c51543d0b)
(br 95
(k 9 29 0x1730a7494a788a819d2549c2268a8fe28642d1b5044bd5313f56421d49147514b4aca06542ca28b2a2e2549b9330fa214da90f34244c6913d4aca68494854841d64fc87851d131fc5690a3044951b0a74dc29c8794326e224f31765349eaae10f4953526224e10e1371ad27134595532666544953d093a7aa28a526a04d2ecf313748426eb290b46d2d1430489431322151714321c55c3d90f3ccaca2a2564a887a4e256758ad12546c2568aade115494938ad25646d2125a24a14345c8d90f1ac5d88951c2ec4395d2d61acb18eb11653c5692d2864dc9091b25649c53a6212f46c53a7a099174428eb0d25584394a5788a9431153cca59271d646c4552b05a12a264a78ba164c09410d24b4af1141e84d2f25bc5294d2b24843cc4592d24243cab8a711220d4705789546d3d2661328586d0a51f4225650a544c5a9621270e62bc4595312abc9612b24dc2aa939133529683d84fab22153313d5145d81ad3d14e13e8989392f0faaa885a6e2ed150ca8bb2caaa96945c46cae98d10a4ccbc8950fa5148ba922b445c23cb394922a11e5da8e4dc9f9330ce27c9e95349412e46c3392d42c9f84fa6e15c2d55504a2b45d9254c42ec9992727e22a4296f16e0a545c9997d51c338ad13e4f4a9a420b145ca19371224c4bb92f2a652449d3327a27c2c4bb4d4f5)
(k 9 29 0x13522e08d45c3e89da62504a18b31063cc8d9592268a815e878a328644c4187d22e8aa5e14743c9f09f1664953301a49f43c9d0af49c4948a96e256a4899a5a26a8188d90313e44c9694926624c4ea7a0448b51ea898a313a29cb7029c31a5e5788716620c5a8932263d5151d61f445856d251ea22a4e86b14a08d56c498872242256f25a112958469420732ccad03490ea38235231372424b54525a244aa87d16a2755b3cc2bc9b96b16a3d891a565a4275350f325655431a2a11a11a5796615e53c95a8611e4394e0fe08123d5b25e1cc8a8f527648cb7034943142539155fc5945e4bfa4a4b48a89320c4ec1ad2d26e89a2e01ecaf4dc46a2e4c4418b514a17c89a061022244aca74cc16e8a90327c24aa7845a261694dd1504526e274af07d2669584d48f16e8da1e0508834bc9688f1123d444d2528e5b96726a514a585a92529621cac8f528a91889a2a484ad9332864ac538899d6246818b31169e97613729c7a97f27e53c5189b13e176879132424f50b)))
(br 117
(br 106
(k 8 30 0x22e15e08d20d1711e29cbb13250c4588fa0e27a8d88395622ea0853a161768989ea7e13e2ec5396a14e98829d352464ec44a3e5748589b1174bca09532662fa5a8932ec4591320e46c4287945414e4ec499764cc4c88916a3cc4aa6e2845184a845ca714a27a43a3e534a9941276284499330f223e819132362649f8ab1162d4b309f16a938970a724e14c519531424bc9889fa2656c9b9231372a61cc898a111e8b89516646cb705d91720eb189926245448c4851712a5387f0a72244ac44a2616347c4c8a722a49c9f0992626093f0f242cc7)
(k 9 22 0x11f2ca868b111b4f48985da1627a838a4a2e0468d632a8222e47c4990312a28c9f88f2a64bc26c5b93e2ca254af0b748c29d3d23613e29d070af1032543687d16658a6a0bb114ab02514752cad85da5e24c5188fa264f48d853a0e0bb2dd3349406f1744bc8aa565796514e2945b8ad13e1575045390a22a4848997d16e1acc097321a4dcf309a897a2a3cd5714a2c53309e9621dc691152b64cc5594715e5d8c692f2564f48d88924ea483481164293d41d21059ca4aca8d9452c61944fc9f0a54844aa1a44c49d151622ec98a1630644cb18b10b595610e9388328e4c422d690ee24a5a52f4d44d445a56095304a715a2c600e9a9132ec165524a291526aa38b12422d2bb8bcabe5649889293e4cc3d88a921236979e616a5542d48713f2c4244850fa10a868ab10d29422cbea8a10a4c93142d1f2fc234539061a424c6f0ee1ecaf2ee54c55c5712b14e204468b71ac20c9e8f214729d7513d276b2820c9308345c558b75549784188aa4654c8b8b71263f81028b91510a4191209e91229ca08af2a649c430a71e40e49ea8e0c68a8498fe2dc9f07903c94e0d51f0ba16435853a7a23e4c42695b1144989530441c4ec9ea3e44c4d92f24223e5289e96a2265f91542c40cb393521a45cae89311f4ec4f52111751442c332fa23e45cbc94a11224c5308f28445d250ab126ad835a8e0ee5b9762162168989b25e4c42b95326a4f42997328648c598a72b609f29c5a93d14214c2e89916e4984d4fcc7))
(br 91
(k 8 28 0x588eeab92710a4dc6442f28b98222c4fb2246c7f21a22a29e86ad226ad48ad0b10a44d45947c254af29a05910a634e09a91564348d93547d2d11f27443c22e8797e574ab94e2844d417e2694ea484fc58af223e599351564b451a4217e27e4c84e9161345088f0de29c3053721e22a3488a8bf27c56a62292055aa63f91b26a8f88fa5a6341a453a660ba594b14941628f823e9284b0de2288f87e5dc3394106623e5889714e5f93708528c47d2708b1dc4f8af14244857889a2a2749311714e1dcbb3cc9e8d5)
(br 87
(k 8 30 0x47c3288d12521a448b111e0de488692ec23e8bab626c21a9295624a51cb594d2864b49a858a821bc5313224a21ca71154c422e24a5604547c5d9151fc4343788692b2656f0531324843288526a4c437847c991fc5686329e5ac4b89b09b45d3f2fc4992704f9062ec45c9316226d0310d20626c9086b17e4ac5d96614e24c37a7a1471634d48aa4a2549194d25e4ecae94111a2645089788a897a3e5f88b94a24a588a0932176ada1a25e2fd3105fa3e959271268d814e24c3d9668f91b15a26c4192b28e2c4449160a722e7995d2824ac9d898a362144c88b27e49c29cc10f224c9b93d12a1ac589aa14922a5644d814d250ca2b44d89f11a5d84d93253491927276132988933cc47c6f26e22a2c44394e22c2ecd52568788b92507e5744d91541c4c49d)
(br 78
(k 6 29 0x539022348193b29624c4583790e1b44d9aa0de478511211048688ba2616cbb0f225c328a524e4ac4a88515a2ac508b1)
(br 99
(k 9 28 0x3ea6e16a11d1f2ca41d032b60b52ec449060a3a9e4495b09a20cb2a1a16aa595d13220e2849304d93e53c1425da5e25e9a85d9460e627c832b657ca70a094f40ca38992ca4fcaea761268a851c8fa064fc5aa4e11f1422543ba1651c4d95b1322fcab0f659cbe8a106252c5189b11f2acad95314725e338930c3a4285a0630450490a5a14f40cae9651325653b0a749c9f91550c4dcb30a38478ad8831bc5987d14e5d89520e07d2ec44a3e0a720c790a730419c9ba1681820ed496712a4ec968934f4ab840d3d63490881a16574a1ae24fc8aa460a534214e8f847cbb0724c5231232d50313d1fc47cb311f66425aa78791364d48f8b309654c9d8ab17e5744d24e0872243d9a12c626c598ab1325750d09191f2be2342589b2762ac43a0660851d0312328e8f92614e47c53d4716649ca98bf25e2ad5b05fa7a14e22451cd493b4f4671431034f49d94724e265a112172458cb08f214ea2844b1214a2c6a08391328689ea6227aa484d91f1321352d07925a2d255cc08792e25845f9492ba26b3227a1665398285842cc145455ca491f0ab4ec448a528229d3f4ac282a395b2862844995325642c22a24c4553b61c41c9f2c62ecb28ba95751c868ce49c17e4fa7e4c46087925a16a8f88a88129a58cb290d28e4b49891f26491a2626214e858988a390b29d790a726c449651474d4ae8b52264fc5d91543c2264985d0f258c8797d14a4d49191f4940b612f5a4a98a12fa48c46a3e5e49384b26e4ec4d40f69a949224b28a7a5e284b083115b4b4bb0bb22647c9311f14ea2828e9b92f2765da828189b11f26e2cca294124e8592b09f43427d1524a43d17)
(k 9 35 0x1123b84d5532fa564489690912d49589513524a2d49f89545c428978ab98d22627e8789754c2256908912d2ed172942442116515c21e1c9328f9410251a422e5acbe90f1532d44ca3e2682484494a1370891249591f0ee3fa7e0744dcbb10d176b3852a6225c87a1611321c42842a621ac9289707311b08a304989762fa3d89721e8f90b45443c8d94110e1ac8594b0490b64b43384f0871dc108330ae1123181b0a51fc328910a62d4bb0bb1a419c2ed572d656c8586325610e3596f09e15c3f8691322146f27ea38a390b0ba0fe3d9630d61125d84d08aaa64d8690de9997e2344082ae4dcb383f26a2183121643c5693147d630ae16947c6718226a3485a4a526a1bd6b1364aca593f06b1129688512e5f8449021363f88d27c0f65f82ec771942694b1161e44b82ecc113e52d0f05f93e134438d210b1dc9693212e59832a06254508b190a0ce5a88d29c2cc9304a823d2d2944357d2fc2fc4921e09f91b07e5fa3e584b4825a425944bd411474ac4d8a093e1a4b588d4544585f90f29c268a296522a51c4495d2c2505250aaaa645cb527648c818932c426a08d22e539531620ce8588f47c968331264ec8997643c459030f246c9f88f92e4acd50266448bb24a52899167454bf0851345249715a2cc5a851d6529c4088d10e24c9d8d51162c4818a128c14926a8f89b22a07f2ee929412ba28204b1fc772165751508a90e47c6b08da4a0faab9629f83791f1cc49439ace24a0ba5651505347c379474cc42ca308aa8222a46c9981f4a508a9688fa26929765f903126284458b512e354ab09aa3e4b49f88f29644c9092527628527)))))))))),
(br 188
(br 134
(k 9 34 0xa0a365f85f863cbf14e5cca690f10a674449372bc988588a995e4c5572b66d8a7a460792fd130bf2cc55cb702c54126243c4d93f156254a994d24a48c5ba6649810aa096e614a79172ea554939692ba5649890f12a514928a097e236798af2a26b84887512a23c4d8b32e22acaa95113e28cab93142c3cd1520e0a342c275173ac36ca8a221255444a91725e42cac94516627c3cc4a96228a4883ccbf554879072464551f16520e0b3514b1136614aaa0622e20c25d0f11628c558b3282117594939312aa5644594527e43ca395110614d43c4bab62ac55d3317e26cd718641c46c87861a0e9184e88d9b649829c9d28a14e5789514a11e8d8ab1ae2cd030af22e8f849d034448599e21640c9b88931a5c4a095b2624948b9270d71d442d131a30a662c5197f1265945f97324e45c8995b29e35cdb19e41cc70af09b15e588b30af033917454f32bc8988716620c5d33a0452c48d07f1f45146d36c0ee58a4a0e62bc570b118443c6b02bc36b7267446925504a69692241dca70f35940d6538ca1622823b9d616e4e88b93309193314e51c9b8ae2c4f30f654ca696524a3ac449261e66184f87731c2bd070a8926274d709542c2667992526e5ac4cd2323644c216a2aa249c9785fa2a8f852d2712658c9b91724636c7992f2ba5551111121e24c9891b22626c6b89d1654cc8395d2aa5445891f40cc108ba4a33c30d0b1e610717e33c41875182b893f2ae4dca7a661174cc79ae613f33d0f2a225e18699a260b992699860a1643c83a36026ab242a4e23624c85a6223654c5588f17e544799072bc2a25148993f1e6229072964ccba9272aa42c758932c429c08594e3ba62225272aa5047995123681831c7989f1822c44190f16e33c51d271224954512a5448991b0ea4cd1f0baa26564bb8452e258c4289fb5a30cce96d2ba6344197d444cd)
(br 136
(k 8 30 0xf31712eaa392a5f4a98b719a9f8599ae1ec2eeaa9530ca6984aace8f8cf0954dccc86d0c75b44fc9ba2a0db4bd0f1531b68d844c879535f5335443cd6511353442c63aba1561068f95b26e274998cf22a3cc878b315a30d230c315514a3ac558ad18657467a5e818a69ea0b317e46cf30da1152fcdb14e27e27e8f8489b628436a1613e6687998651c29c36d1335c23e4cc3688342ccf0db19e9185550b2ce25c6188322a16a6b98e13f2fc4f9131aeae853d1b04fa2613ca194f07533c9b96712220c8d94742c33c9d11b54c8fa5e063a8e4fca7063832ad65395e2d4286679062164d867a3619e598334bf94723697a6e14ec09131ae4cd034f417e798f545c29c114a3b0a30a679692b247c4e86d22e25527)
(br 138
(k 8 24 0x3cc939331864bc1d41869793e83852d2f574878910c70c742ccf059a3e4dca08698499665f8a718e2168384f8509a62bc7a973236978598a724e304619571ea5cc83ac6079a264f89314e42d0f1220b32d4be8b724a5cc9b89b15655c4989d1a647c8d99e9f86990b48c2160a154d5524e638d512247c4989d1e610aa09632467583045f9e61363044f8508ee4dcd311f2cc3689508398e46c9192724a1429b9d6166858cf0a2a0e6a89121e8b87f43c9389110f4c4af24a7994316618e12243cbf44c5c533092a82b2857a6e2a22bc9996521e448608f318415e31cc148c30c608d60ee678a709b95e4e8928c28b229c4a90a21e4986d097a267a8aa8b985aa264f89326e5c45189121e29d0b01d5253047a86d45cdb)
(br 146
(k 8 25 0x8793327eb89b6186508912862bc8f92718e22c44d2313f34c4bceb17146c48cb326235c36ca98d31ae498b889f25ea0819a3b88536c6b8a524e22c5586ba8224c618b31a66147a91f33c30ca7087a46246a59132363ac999471628386d8cf0b185397330a694c797f2ce6d94551c4d8b39635bc5987a9ae19eaa8b99e6058916a296747c18627ea391f58d650ad99e3cca086d962bb8a0866a8a574478b31361d4a997725e758ae8f5282665135c517)
(br 139
(k 0 0 0x0)
(br 158
(k 9 32 0x55d0b05993e4fafe3cc4588f17e174489a63550b29613e67a7e4cd1f06f46ca68b70f548c3d55d11f284498af18630a9394108f91b0ea224b38af12651cae93324e799ae4bc0af58c9b94d29e544a094316649c9985895a6151b13e55449c49d0b0554b19625f8cd1a65fd2f2e2899312460ee4e89391b2ae6783d49d15e50c9894b26649c609452aa1fc4a9ae15e26e5f9e622635ca107aa4e53842d1b2a2284579452aa564a69711ea57cab8a711b4cc6b9266d828491862d4747c34d3142c42d2711f33c578831ae638898cf1a6574a39412464cc8d8f541c08314e638a30d62745aa5e08b51d2312214b51c2aea3a5e116488a31592bcaa85593e2e2a6883a82162334a717150c47d2733c244a096623e48c638da04596ab984389b31c49cb30c735420d9f18214e5545088718e51c669a68582c44516a2849b9c10da2cc970b88cf8d32e6b1a3e5344898f126d689195a16624e1668f9827982a29799e19e91a6604896a9187535a3d46a893907564aa89329651c2e2c28a3ab25054f1e64ccc30c318e5d4a694b2665447993f18220c13a53a4e2466789b2866d848c639571b65047992a12a9389b16f18ea795928653531067ae242cd693125e50c9b897a3e3cc504b308f36c5946d0cf25441a362b216233cbaa8e2245091b1362cc33c8328641cb49512624cc569ad13e55433d651e6ae8a38c723e89822c59a3e44c3695d18e41ca68cf35d03)
(k 8 24 0x42ca88ad2da27c6b8b228251ccf14d2068783d50b2a65a4d2a4e126898b6a3e274d0887891a8e2b4d28f314ebe88790324e44c8f9a127e1d44e9a515a22b32294a284f90f10b0af33d0322613f27d1f085aa259840d5112657c2a2a390f42c3e9411ae63844c615b4206858f5684336818622dc5795728634c1dc5f8a51aa678d723659c46d41103284898f55d40c2859e628299b5a28235cb58eb23e44c7996d2c656caf9692a256412afa16d47c51d2325e3cc40d1304aa98999511b623e9790b16668448d6d664950678a8a06081a5e6794f17e638d543c40c931a654c5693316629a8d8d727e21ebe8eb1e644d5d)))))))
(br 180
(br 86
(k 6 21 0x898db35c618cd17e2bc598711424c48f889a569e88fa063ac34d0708fa5e5394521e112284818c31b6275110b2962a0917)
(br 152
(k 9 30 0x834d4558c310f6d45ad531732563b8a39463d44d8b317e50c699271b62d647ca189b16661cb18c12be5b44192b1a630d1b1033ac34c8da9e0a72568f8a392f10a514a98a524e3346191b40cf311b0572a68f92607b24c6d040d0f4bd5d0ada1e1268f94f28e4ad3b081adea0819e8f87f1a6564a18bf11f35c5a8931e65dcd2a6a1b4ae88d1aa53c4d5414f426a0af2cc4198725e24d3d23e3d48794f1d68d99914e27ca393a10f0c6a8e81a5e504a8893256214758f328a8685ad1f44c256798db0c32cc36d3b12a25e8989326e14744cc70a71e6698b594f47c7a82bd2f24e51ca08579d634c7a91f1e624cbf0af2ce36c95a1e33d1508b1425448d93d25e53c4acae94b2864345a9411164fca794527a46c60a062cc254d690d49c4e8f515513721e20c799263acbf12716a46c8a99e15540ca79020c72564a89d36a1b4b68b528a4f4e0a3e25633d3b0bf1aa40c33cb508a27463d3b14a694a099535a2a28697528a1b443c5d4d5454664f56250b)
(br 68
(k 9 32 0x1ea35a15e8fa061b4b389728e1148996510b0ab5948116e14e35c7a8f32566d8162898ea504604951eaae8d7a9e1423551b11f08149c8994f1ea9f88f86d61428e34c6b9070e6162504bb8a114a4988b0d710351cf515526cc8a2e2ac51d1b0f520c28633d4714235c2c50724e1ae4e9554f445c9f0bf22e5546a98f1023d49d88b13e33434d072062852b05553736c41cb1a06638539433ac274a09e614e2aa6799143c182638eb2ee0abb0a6451734c9d89d14a1a63ac6395e1a6838c397e14e938979ae2dc40c958d714a55840d5517e4ec559533cc2551b1ea1262ac40cb113a2dc5f8f31a69e8588bf2aa87a3e9a88b92b0a727a624ca87a27aae8851353d4da96d33a1aaaa98529e50545103554a999f35a2ee8792b2b64ec40d1b1b659cdc88d93b4f49ba6a254c290b135514be9952da44ca099d10a53d5109e83d10f5553528a634a794122642d4d08389f18e2fc3098d2aa6987993527a43c89845276284539aa1e68d850a161aa758354c72042fcdb12a189254af0db2751518528e2743693b2365b440c529651562dc4e8db2b63d4878f32366443cc3acbf1a65dc9d95325e1e66b91b3522ac31ca513a2dc7a8cf21e8f8b592b5453516b42c8989b91f256a789a8cf53451c97aba26a8aa2204919a9a97d33a2343484d10a69447c6690323642cca91329e226a088d09a49d650da2541e97516516b21e53c4991f10f45ca88b72263cccd10a6748585b8da444750c72ac4d48f94219e4e819a63a3e21c6d91314635c0497519e2ac4e89529e42c22aaa2ea1353cca39a933a222a892b22646cda9952da1e9851515546d89d09a608b2aba10a29445ccf216a2833ca196d1265454163442d4d0c74550d)
(br 80
(k 9 30 0x47c12a5387a294c2a8e25c458d309a1747a8ab0921b447cb71aa3348d8b316a1b623e698b31aa58a6a10a85861a9e19a2dc3343a94e2d41d45b8d32ee4ec6d8b52229a8d509794e2dc6b8b527644cc316226a8daa22ca22e5891b22244d5d08698514a40b1a16e15e8389d93731c31d1f0958d326e6386d2362dc598c319a36c930a307547c7a9031b625c578b719a538619e606d98e9791f5940c75ad1f20e30d3508391340cc2883a3e256858b29e653d2708fa6a6ba7a16e2ac4386b12e28c588c314e09b15628cc70eb30c538b116e51d070a8840a5624c4194741ca589724e2c50b1275d459840a221464bd0d053897162354eb0eb22d170c70eb30c5995e11711661ac646c30c8b9e626e3cc1289516a614358b314e45c8d8b14d425642c4993b0b73ac3586220c31c9f2360626b4baa2e094ae8490c31b427cb110b2cc5745ba2612b4f53508b3ccd3030d5531c3588b0fe2c44b89528a42d0f4542561c46d8af04a34c5b8694f44687d14e5b42bcf513e29442840a22574a290f057aca43caa9351662dc49a1a35d4d)
(br 56
(k 8 25 0x7996a5f86d0bf27c87866a0e2048187d14610b1353acb194708e5a90321e1f45588a9aa19a498a331c1e65f8d61ea27c4189f2d46b2064ec4dd1113d4d4a688598e43c518230fa23c5589336c42d0d13d22a6987589329e28cae9411aa36c698af29a52824d0b23e59821e9a94a6b85a93d27410742d3d0fe2bc5f8d70db4d48791721a61831c9aa4e2065795313a2945f93f1ea2cc42cdb2ba5fc4d50d28e17e1068184da2a2cd170b52168885a897a169b85996b29e434a28970fa13e8584d4b520c5293b2224544ea3e22a6985a8db46c40c618872962d497888a2e50c5f859c4d95e9b84e8c33d440d1f28a6b8a1857a1a40c858f52b64448f91543ccf)
(br 200
(k 8 29 0x8388389335c5ac47d353cc4bceb19e939668f8c32ce50c47c9325626c354b140c40c22cb3186ac840d6b43c40c61a2609f1b46a97142c1a64ec8989b2169e88f047a7a619ea10347c8394e302ca85957113b16236a9e19e3d51711711711710c7992f11f43c93aca61420cb111a654a790b51416a1b53d049ccf0750d68fa6a46cca95328a53cb698d2b6c08678c24bc950b118e33ca28a722e43d5d13521e1274d56b33268cca94f0b51d62dc678f325e27a8190b29e6251f22609540d8511357447cd2a2e5155505945f90f47c5991b4d4b696328a30ca799522642c4aaa213d19e9a99531a4bca799914e234a296522642d4d33a21433c579672da44c8d9a110b534498668bf2c642cac9a10ba27ec391332a52d1f14d0f4aa8115355442152b31a13a3a89512f6750d08b90f09d1351f1364344299d1ea3e88f8f321e2aa8589b2b645c9d95d31a53c4d4f511f46c49d1325e56511)
(k 9 23 0xea9589b84a9554ac63a2a0bad69032fa2a2b288aab22ca1d53f07522a8689792b1b414ac696522a4ecb68f55042aa3a90209a454554b110243c7aaba30a2aa4a9592764fc818d51ea1943688135a9385b86d97e2045392719e4ecb285f8b39b6798698cf40c42c5b8bf186838838cf27c23d130cf10344c5942e87525693aaa30e27e40cd347c41ca083684d1024e8a735c11f1d4471aa1944ad1528e1aa5394111f08b49c8f1ae63a7a07523e61445849186aa9a643459861a5631c5f86d1aa8a90f27e27c408d704a927554798bf2c6434ac90322635d4745c2fc538c719e0f4b287aaaa27c2fc56c9d8f533c978c70cf49c4e86794e838aa9273ac29cf313d5443cc7a92b43c23c7aa2219e59830d032ca2dc8797323655c799672a22cd0d051d571e6274678d321e3b867a768a8b59170eb2fc4ac3a89f31c454f311b2dc598f513a18e18e4f8b31a62fc9d99e43d1f09723e4dc4d8bf1b643c798d325627a4e8f514a22e5388f96613a868c735d35)))))))
(br 196
(br 152
(k 9 29 0x12531ca998d2561a613e664c717e3cca2a160b7166328f515e2d42fc2909a8a90f1132a646cd710f1151ae4f99e538cf13a6b44682508a5f4b695329a48c528409ea2bcab94516a4949d867a36504799130930da8a9b60c3204a99232362aa8591513a2346a8a515531a3d5951552d44552511f10f22a9d96f24e48c8d8af1eabe9ad030aaa2748aaea09a3d54d28a505c10428750ca2d447cac8cd18234c16a164086b99e0945294d1552740ea5394d15ad6829c508cf18e2cc56b325f4a697524609432aa20c13d4528b50220943088a514a0a0606992b18263c672b61f4b78eb16e2fc6b95327e9792716a504206baa462aaac8a896b51451cdb2da31a14f18e2fd51036d4525ea8a5646c55527754129411e65644ad6d06133ccc89f0c115a2fc9591b1d4d6a160935ac818b544c1826d8f31d629c36c4f86910a49c5791f1d66388599e8a92a0609e64bca09591d68a831d7319e858caa064b414e33c291d4428cd16d1ae534428cd0f31d433545294545250752850d)
(br 68
(k 8 20 0x5556b0d69b618547d2f15e31e4592b4944bd2d0b1182818aa99115a6150b1231d644c9595522a2855d12f25418e8a91f1e62aa6d93f20635c668cf32253d3b28a5342341b4518cd11a48cf313a27e6083ccc10ca214da8a513a53c669754ec5ad0b20e1828188f9ae27e67866822aaaa2853a9a8682c555334918dc9821945288588514aa295124a868d31aa3d44e8434b11264ec6388b88695544c8591b1e6674c11aa8a88b83aa062068d9371a642c4f9271ea678ad1471454352d0cf35d41)
(k 9 32 0x3e895a5a31c30d030af1d46688a13a368c2b3a4ec455ad0ba2baa081155d45ce088a8cf29612d45c4fa8e1bc5a96b14a48c22aaa9131625d53b0c7504a78959171ea504968eb15a35c638cf0da9288f95540c25a8b95b29e43c838a325644cba85d36a2c41d1b622a25eaa8a728240c0eabab8828e968aa94131c6790f1e627c669ad0f536cb58ad14a22a162aa47c8394f26e50559033d6726e4acb6a2a162ae8bf35a674c28aaaa247cba8a8aca0b29862fd155646389b99a35c1b63a9652e231c758b30da1f43291f49447ca520616e11736c818a718648ccf2164ac248bf18e1741e8c124a5052d43442c4354509d92f33d5124e21a2768996d0bf4fc9592729e4952d0b5aa2059962b895502289d5c48b25e31c8694f4b44b51b47c24aa294d13ae0859c95a5ad68a7951216ae84b5672aa44c5690729e694ae9451eaac89dab6c89990a0832b3a1b5151263d4428790321a4ac91f28a184950b88b74b4d69c121a35c6385d16a33408a4e84d33c4a95d20453cc729643c1d52b24e4dc468928925390707547c0a726e4952d31cd30a324c5c4b115a0588db09223c4f9130ba618928daa38c704f9a68f8ad2dcb681b55135a674ae8b103a124b6b0206d30c050af20e3cc558ad16e34c2e92b10e2c41510b23e52c92a8a044cb734c6d8c7494858af2ea124429812da5545384a2a2598ae84929429c5b8a315e4ec599ae0da7a8619aa09f2c40e8a733414e6395523624c969271ae41cc08251ea6354d12a2d4a1)))
(br 172
(br 152
(k 9 30 0x266454ba8bf0ad42c578f519e1e6175276b58f51ae5f53f47c30c67a060db4ec81a1e13e4dc7988aa1e5394d11550414a4e8b98bf4549e8d518e43ca6a4e0ee2ae8990b21e09d4549ea761b4578f50a0aea30c898f540c4fc8532215ece94d4bc1134eca98ad0fe3acca9411e653c539b62cc9189da1627622a998cf1d642c53a7e22a7a829d0f2bc48c538cf1ae1ae89a06ae8544cf2265d4a794325e2bc7a9571a64cc79844d0b25e3d45794109a31c2c8952fa9f8678af12f47d1511357431d0f08598e43d231ae25a35c9792719e43c3cc4e8a733a4b47595e55c7a9b616f14f4ccab9632ea0ea7a8b328635c53d2725a2944eb1a14a274598f313e5545a87aa3e1862cc1d0b2214268d706796a30cab8a714a36c6ba1e4082bcd094f1dc7a92a0ea2546512f54421e8588594e34cab93f1ae4b49b22681b3205923e2cc6ac952ae0eed2857aba34c27c4a8ae609a10c316eba86b1b91864e86d9268a84d2b64dcf333a55428d3b0a733c0c53d1ea04b93e24c4196318213e5999b21e8f8eb04992f304759e634cae9411868189e87a94f21e354bba3e19eb394326e1e6ada4627a3cc698c716656c518bf16e26c5594b18636c979432766ba6a1e6186538b30878ee2465989515630c8a99e3ac8986796342c6545797e19e4d84d48593b1d4a092d38a58c8998e13421621e2bccf12740c1d49326aba84d08a2947999a2150d)
(br 56
(k 8 22 0x4d49527a5f86a93e204919031031d62d4454ab31c79a2a554899574547f1361f4478d725a53c8793736c44447caf34c4f46a88112a40c6b03fa5a568569152cc34c5690721e36c8b8d72744f44cc8b83e93d41cc2947274a295d30c26a8f8a298e444a694115a30c6d99a14a2cd0d04541fd1136c7597e24c3c8a30bf34c968a51aa2748181d4bf0bf2cca18952ba514c28b545c30d0f19a4348385a8bf0bf2945590716627cc742c2bc2fc2fcdb18e294868b342c2fd270579868388591734c41d230558b342d1f10d51c4dc3d4db28a25c518ab29a634869ae16b58c4f8c32ba49c58d0713d50ca593b123504528d726645c0eaaa97f0af09d27c3aa3e23e6b8579ea14a8688fa469a89e8b551c4d452a8a1854f491a228185a8bf12a63435caf28a4548591143ccf)
(br 44
(br 200
(k 8 28 0x40c33cb50f330466a6a4b45b8bf10334c20cc72b652d1f1351d49d85992f276898aa94316a758589b60d52a2c28ad3164fc9793b25a4cc4b5710d51d4cc95d20e2550b041c774d4c2a2e13520e24463a3e35caa9431aa4f44f50b2baa288508f832a0610e6b87593d2cc6d8668d529e2fc3a8c32e679a6a2664f5a52c624e858ad09aa3e2ae8b8911ae5b435d4f2ce5546784d1aa66456a5a21447c6646ba5a30c8186ba2e31c5a8852768989aaba26aa8832a8ab28818aa85898652c5b8bf41d0f0c2ac6574b393529e23e798ad0ea18e8386da1e45ca191310a918a5858d032a21743a93b25a6b53d2ba2b46d93321e45cd28852aac68838aa97144c919452ba21496a9a0754d46698521603429d452ba2343685895d254c689129a19442a1a1035946b90f19e6348f8cd22e49c868851134b511)
(k 9 35 0x26aa7879aaa8a89aa662fa9389aa4615547c6ba1e1667a8c2a1620e3d499a8a1263d4db15140c5554d0b14dc2661d4c1444568979356b4c6840d2f2462e258cb99570b554c91881a8a858aa9234ec18e544a2a164ec619152cc4ec85b5a10b28e58c6bb0e9b833c63915286c29571ae2bc48c7b2769386b8b317142c42d3f1e699858c9da0648c8a8979270fe4dc6b8b73cd35097a2a22a2d51328e6145790305798e918b31232ae53c9da4e24c40c9199e2469b85fa6a35cdb4f427c4d51512f26a0b15c5bd34a54ca2aaa49c4691115a44cb6a2e12a4544553550422640c8892335ab88db18e45c599c931a1947a94d28a694ba9cd10a4dca094f2da5449aa5a08b8ea5d4328855c47a841cb19371d4619a510e2cc62c358a310221eb992a2d46a8f510f1ea4cc8f8f31d6b786bd1f50d352fa2349394531a4459d16329e4ccad8cd47c61a06206a88952ce2dc5f8f309aa06698a8a161828989389e96520e2dc6ba3e4cd3f081a3e75862d0b31c216899b65f44d46b92f4dca58d29712fa5d4c6a76216a389ea8227eae88f86d859d0723e4dc5386396628e7a85a9b68191314712a69a7a26aa88eb0aea06798ad48c334588db43c33459440d3d19e18e8faa214ed298d165214be9751ea55493a220bf0cf0b11dd1f0d31d68388f896162999274d4b683a9ea26ee48c115a5bca390b2268b87a91722653c8f825c9397e17e699230b32bc4f4cf14e23e8ba7e27aae89e8d323e638cc95d1ea8789ea6a23e758665353544bc2aa698eb45c6a93541d1506751f22633d991ea3042bd0327a226b895126a96b52033d351d5a90f319e1b630c21e6d8f32bc3990714140c4f84f8af33c750970ea3687d0a728c2066799a17e0683e87a10f1e640caf254b128a26a0ee36c4387d11a0344a93b0e6134518af28a589072062ca514c31144888890a3526394d1ae1950d))
(k 9 34 0x40d8548c6b847a2647c1689d09217432847d112762228596a1b42d44d4f4528b89ea6744f4d8aca6943e9752fa20631cc59572ca4cc5b9af17e35c7990757447c8993b0ba694c685ba66aa90f06b95540cd2a4e12340c63a8204a5988992713747cc295513a868868eb20e123434cf13d3cc4bcd322231c33d1f1554cc598a39aa8a86b45052f2ba43c4343698631d1524649c6b9132064449ba2e18e1861168f90b117216678bf18e1022483d434129a515a186aa8c693713433cb68da0b88ea4ea7a23e19e8b98d3d418ed69aa968454839712ea31c75a765446b8a8ab61fcc28a725e2ca545031e620e9e82d4b10622a287a461034f42c59d17e55d3303e93730a5fcae90745c919ea24e3cc3ccd327635c9e8d519e48c34c6ba0613e29caa98e2067a81ac9f10e2fc8692322a3cc6396643d1f0c309d2cc5f8c714649c918eb1e64cc6aa5a9a854cb38305133d48390318e214b88b113d1ea3a8639aa368a508facac28669812540ba1d53d3323d5231652ce50cbf98d29e21452985544182b2a2e5f44f47a92730aaa823eb8a7a5954508553442c91aba43c2062bc5f93b0d345d1f34a53440cf512f43c47c8198e05899e8b9862969688f93349c534819361262e28189b4f40fa8f95616218687a4609f22e5c50328648c5f96622e6d849d0729a2cc329432467589793d17e29c4d81329e30cae9e69a847c678c732a9e87a8a55c4c289eaba45c4aa2205d0ea6781b63ccca9651d52d15e40c8388589d1668f88d30a574a69452c433cd70751ae6382d82da3e23eb198d16242ccd04288a4a84e8b30932dc5f8c728a2546543591))))
(br 152
(k 9 31 0x14136a13313343c4f8ad1d63cc19e87ab6ae9272564b431d410eb51c750819352fa3a8f3256aa815e2fc758f35747510a4b45f54143412681995060a0656cc89ad2465dca9a6a46d1f14125e31c698850ca2847592d24e4ac539555345748fa260b531c669b911a21e504918ea21e9f90d1415d48d8ad16644c1d5270c72fc6452d12747cd0a165b411b4d44299e5b436cca94f1665a95513e2b4958c74bcaf9732fa48cbb99b23634c499532da2b45b8b31ae2fc5aa3e4b4194879e60cf36c4689f16699846ccf1e66a86388d9b69284f89794725a54ca68d524a3f8b73ac26a679334344bd13195075554c88ca8cf574a690d42d51135075a4e868528b51aa4dc9aa4626a7a92b23e095a066195b0cf36c6a8c11ae23e798b71d697899a262aa8586d10b16a35cad2743cc634ba94708b1b62cc4a9e626a678c70c327cb795e16e5093311b49c3ccd312f3ac42825e9a9e63ad1f0a992f17e79aaa18647d6d02cc9395eb98db16a31c6793350424c87a1613a554879ea16a5048f8eb44d15)
(br 136
(k 8 29 0x2dae247c5c53f28e4dc389756d4e488d2fa42ca988691f47cbf18e30c8d8d31b640ca190f14a9a86dab65b4b1b2244c54d0b053a66a6896a8e23e7a93710f0753cc644eb2b642cb690318536cb3863a5a28e89b02226aeaca2e21c5150b2a6651cca9752da47c8ab1a03d594979371364acca88d15a67426935171454528b50ba0a145436d6529a4fc9793511f2160c740c8f88f90d42c6d8d71e65395d614ce8ad1351945b4cea662c8254a12662b44291f32a594668b514a44c8686524c18e508ea12b26e26e5cc8691b2464b49589330ec284a9031ae5ac868db4d459102182ca933097a9e4d41e8c124661cc09330ba4b4c682532a4547514a2d5a954402229c7a8af2dac891f28e5448a93a191434a890b2da53445d3721e57445cf522a4b4cf)
(br 160
(k 9 22 0xbf1072362aa8a84aa1a499274ac939172461d6838234b124e4789314e26a69858d733cc598d70c32366795e28e5548b8868ee2a64988555c1828696516645c93913382554594d4a6642cbaa061c145c9b82513e5948391518210636cb522634c958d73d446c8a9072461d4698eb2563cc8688f10e20e8987d11529d250cf2264352d0c321656841caf10a4b45f4f512a5d44992323644cd514713541c49483a2a27cab83b8b13341828a98e2b46b8959e64b4898609ea0d720e24c5fa2e3343692d13e6788a8f542c19e8390b15a334428d72548d89990b19e4dc7aa0608194e668a394a2ac5f828d6317e21496a162dc21640ccd1627585fa0e19a7991326608599a5f8da4544e85b9ae08d594455552ba254a697d3050d2241ea679151e64ac3d4c324619e8591b2260621ae4ea1a34c22e48c8d99e454d510d1aa9687a95a16a2bc5f99a0129b641c4f8910722247a99e3343a89325634c758f32264b4368ad49471)
(br 56
(k 0 0 0x0)
(br 224
(k 0 0 0x0)
(br 168
(k 9 30 0x18f33d3509f05b064468cf2468f89a9662ca434a707512abe96326e97a3e6551518754cb688f8f348c3cd6528622a928cd15a35c36c9aa3625e9985799e15524a87aae23e25687b221552563ac3ba6a31d0710722a428256c595524a0b16a5370b147cbba6a31c5692626a26a5cc9f9632d64cca19532467585ba4a2366d8aa99e35c36c539e61b68784998e18eb6a8e11f48c97a2618f2ae4953510e234c696d3a222a47c6d91326655d7d26e114d68b886d90f4d45188d20e31c6b8cf0cd25435dad6a448d910c30ea31c6b8cf24a498798ca2150d0250b8a1a594c299510e2cc91962968b20588b26552d15d5950b0c70644919a625c798eb1ae28c6d92f0db1d63cc698d716657827ccd1d64346d8cf21e0f4ec9551ae2288388f183434b18db1ae24c599862c8650452944ea6a44cca90b1aa818ae82565893319e4dd35164ca8d531aa684948f9431e62dc7592d21a5389322621a6d89515a075a4a8f99a25e43ca50c72d45989781d4c336c6696225a434c8a9a1b63ac5a8f3206434878934cc4d44d51f35461c5999130626c8992f156574998979864fc4a94f15a2c4668b521e41d0b0d3097a1623e1069792b12f2d4eb27e11f1fd0711324cc71232cc9a90f09aa1e798618c72da6aa2a1634cc8f9ae50841c44ceb31c678d71e61e66d867a6625e8d831d154ac5cd0b0c74b448c8a8d71b61746695d1234950d0c71624350312a05948d7d16520e35c87805102574ca8a51aa6354d03a9e60ea8182c55536c6799530a4946697722a02d334528950ca6150d05d41c33c2047d17f33a8f92532a1a65086d8cf20e66c66aaa2462fe8faee19a1950d0f419146cc119a29ca99153ac1149d0368a112533436d0d1255546b9031e60485b93ad483e85944533a55440d0f1b649483915304678cd0754342aa47c251550f48a88fb3a2aa7590d25436ca10af194594d489)
(k 9 33 0x19a2869a8b1266214ad95510740ccf2da4ac89858d334340f52c503534162759251ae2b489a5a16279815667a6a1d4838aa9a648c868eb22635cb696318e23492a3e0ad4b422c7542c14345c6691b10e3d4598eb2264b456a4a22e0bf4fd6512a46c81a3e4acaf8b12fa0c33045b8af1070750bf3ad1f2c47a92512d28c1dc58aca2cc83962334978930af30c5188f9a64b422d2511736c50d1b07224a3a881b6a1b67a99e9a8b291f54c2c4f3047ccf2c5230898d4b0253cb1a2e57c45d332fa43c6a51b25a2269784cc95b5244cf3246a3847d1728e3d491ada1a91654944f8b2a1e51c918392a65b4aa99e25e48c598954cc5891357415e33c4696539a6d4b69623d54d012aa395e40c3683d0aba8e4cc81b5256cc89a518221c7642688a0ea968930b147d352da5749294d10a1950d06a99e34c428c31822d4638cd0721332fc638ea51cda9a921e41ca795d42c0eb47c8390b19e31d4f12b56c899672a629e30244ca7a66aa8a3ada15e4bd5d16d2564bc29d2520e42d3f0b120e6a8aa88f97e44c538872464bcb190a1d94bc4a8833d515164d0825e678f54944bd5d29a47c5956d28e6548ab1a32225e44c7a91b20e2cc878db0d34fcab9430b292f45c8794e4b5250c33cc6450b0a75b44ac21d252066d49994f1ea4bc4a90f10b1754bc8997d21e8a86d8c724c186b28b53cd5504acd34bc439232063cc4aa3e0b51ea43d5523e588aa965166254588b52ba6a845ca790f31e10f43499a063a88716628656d650d33cc83887a3e2ca6a869a2a3d5350d531a25696a9a0ea226998b2a3e6345a9ae2ca3ac8191b2466a4c899d2da4348989529a6694210f1b69a867a1a44c958ad12d42c9d))))))))))),
(br 154
(br 129
(k 9 30 0x9584c8c09912f264943262224a72e65544b4c704cd971ae9396113658cab8892e657c4991b2a2a484b53310e2ac4f8d514a5c9370cd39c256a78192538de2cc65a4e1923f8b90e727c4789714314e638a7912146a883aa661ce5781bc5797f49c8d9432666d8c0844aa229e60849166244bf88b0de2bc4d87514a55cd72ec2665384eac65548d9512564a8a38d7266898738c325a57c4b5550638c151c89166644a48d31b69782a88b12d36cab93f16630c998a797958c9693f14649cc92d62e6599330490495ccc31560925d82cc9593a3e8e49121862fa5e25e4086d92224e658d30991b62e216424992244a10b314e18e5d93b27e244a6859112544c088b3224cc758f319652830d492ae4fc1c8592b62cc4c8e714a5449592a24e294d7099186254508490b21a49f8d31122446587944c122a49133550109594e1d66844d9792ea5ccad8509963cc2ece70c928c18eb197310e49cad8f31d6354890b594ec191351c304d70a72f256c9315b176334be88b1aa39c50986292a8ad20993246686d9131ce4bc9d0fa15e45855c9919ab98b089d4cc44c3b9612ac24e5792d25e44c8912f14e6384bc9686ba4e5f5332ec44cc30124a8ae64fd13112524aa9810f203daca9796635c578d32ae22c5397227e4cc579431761335ccbda5e29c2657d27624e5ccdb1732244cc9393b0f2585130d71272cd5f1a92e25f42093129222c2e8be90e5c8978d527e5c4c08b95540332e4518db0824e8a51320f228c894b41ec2ecc1895166998d51ce35c458c715e4fcab8a719a2664c8db5454f33c09b15553c9d98131ca7101544798eb12234c668d519630428d690eb2e44bca398622c29d3f2b64cd4b)
(br 121
(k 9 23 0x30229d81146146a78a14a4c990112952c4e8a59ce3acb184049496935ca59374b44ec99a8e2ae4b8c19432ce9f89ba26252668bb1b52e6604b19792d23ac4f8b905f9a639c5d8af1d61765cd4f2b6176b08b994f5252917b0bf52caa8c925c296a7a5a29e2c65252915e334c30b1a96a3852c50d292fab28c92ea584bc97f1ae56c9686bac65253305794b2b6498c31963ac4b9472669f82ed4b44d170d74c42fc9ba3604493e29ca78933042443acc122e1829993f29e5f88d85528e12e4a95e3022e64f9a608729c8990130c254254a712234c688a51845443d913266644619760bf3ace708112a2446b4bb14a13e25c9b9632d22ac5fa9234427c990c12ca264450a532425c5d95e0fe5a415e22aa21848d8a130c2449f9ce668688d319255c4b8bb113224225810892265c8bea662ce94866a921a29d83fa9e1a680aa6044a7e46d131ce2dc6592b15e29c9d94f07358c46c68b021a2c18b3aae34c998bb2751f)
(br 117
(k 9 30 0x51cc331cc78a397e9593f36268cad8c09612ea5c4aa8a8a8ea79792d652429629ead8c72ce54c89b364ac9f95f1162655b25625cbb9650a631c558830c333453d752f652c29ccb3865cc28c29cc32ec3185daa611289a8e1962cc4595b39c30c598cb14f2fc9586192b29c274bb09914e688a491280a4e2ae2fcad94750c15b2ec8085fac259c4049917228e2025fa921122544cafa1812e52b49c968932e258d331292b62ce9988f27e50c6894f2a29d8b795e14b2b6a485e4a751ccc96907f2c667c5797612e478b8966296a78598a38bb2dc6388f29e8984cd474ac2f251c605a952cb91733322e69598132a5e4c297d2c217436c791963526a85d9826442944f99a2e44a96927e51d2905254b2ed5545c2745ba3608329c528732c619a4986393a34c6584c9861563883a8bf344304998ab167274618d49aa32c27c244772fa66a9211251c6889d2c61c4790668f22fc8089d2cc18e27c99069274524592021e4254890a72941e4b30e715630c448c119a5f8644a72c62cc8d8ab5c449d555e40993343354f2565397316930445cb31515c4334ab1aa40599041860a56669474a439c4a4be99a644bb09f14a30c3c8c12e422c294bf19a156354a798207e2acb317618231c6a8d32c62ecb90c7176498a7a2e8984a89717e2ec948b92bd1f)
(br 83
(k 7 26 0x12e30c36d290959b63056524e0c91322dcdb56c4ad4b17e618618c92aaa1873182129182a592758c52c9317227c550d62529685d9021b66584b94333c9f91f1ae16f5244b9810d72ecab8d512b52c6046692757c57d6325a27c6093f19e2e5330d725233cbb91f34c292404db29666c3d8890f23544f91f12a9d94745c51951)
(br 104
(k 7 28 0x67a365d9650992ccd49790bb52c9d9531862fc56d271173525e4a7a6622c698a315622e5b856caf26e534aa87d2ca34c558a316e9589f0cf0972ec5351b256404618bf2a622c5b8d344cdb1721728f88119a0db146334478c31aa2bd6928463947)
(k 9 32 0xc9524a688327652ca19531222dc508c125624c6189d1330cf0b33242bc4b9765bc33d370bb20c4385996f2962845791e2dc6b82ecaf1362dcc136c36d3b0999b6958b28c9172554a78cd2fc524648bb27e66ccb05f95e2e45b89d19634895933354122be8bb8b355c3d9792e6196b388110e176a58b72ca3545292727e25432cbf0db33d0113e1332cca194b2ce2025b86494215e6589f17e2ca6686dad24fc678b930c14b4044b9a125a49cdb2ca32c66895182294599691725e48d93b31c2554745c13a2dc4fa2e33c9b8d5102284b48b914a56c9f9a6544147544d717e618c11362745b89f14a224b905da8e4fc97a661a619e5c9430b256d171422540aa9985d2ca12e2e48924c668544cf1e435c690b74045bc609320991d48b827a6630c328b90fa244c90c90a5264668c11421e4a194b13a33cc729e1761273254f1a6244458d722e2a25b8b30498b7224c12a617e6185b8b317e0ca6096f2642ec5909d254264cd13b1a449c6385999a3c84b4c7192808a89426d86b82026988b12654c5195114abc93728e3047932c1ae2de4e86527e3546187b33c69ad289825a5d8b725612e998d709d16e2ec3f88f12e324c136c408b914229452ccb05d9b66789f1aa4fc2cc6b8d514a23c4fa4e182294a394913e13e9393f2fc2fd7719a9481a63b84f8609ae1a6678b332e50d33171294509692d63244c830cab13a4ec508b71aa4bca18cf31c554afa2e8982951316e4a84ccd332c6695725653d1f12f11b169192618b32a28f861a964c42eca584e98625680a4e23ea187914929644893a520bf18e0bf4ad2952c67d570ada5693897a362ea55c669552cac0880969252b791f45c2ec13a5d88130cab87912d17e949512e414a8d85ba3e2749484a54b45c80af20ada2e584989510b947c47d294acba97929228d4f0ab17630c2eccd0cb47ca796733ce7))))))
(br 106
(br 104
(k 5 18 0x2e50b33c9b88922e47c5b8bf18e32cb095d3121d446881ad24c430901)
(br 92
(k 8 24 0x2562de5f8224972de6ba1648cae9172368f9132ba53c538d30d612d35c8724652c2fd3704795653c4484916657453a5e2268b89d94626cbb1132dc0da22caa8c311e29e4d83ba3e0fa5997657435d170f224ca38a733c594a894925229c45ccf19c44c9f09314629e0d7204528892ae1ec468ab4cc3b84493e1462aca18c313e5549392325e3e8478cf22c9589b2ec69a0625e22e4cc519ae2344d8bf14247c378a72bc42c1b451861d232165394b1475749785389f17c1665389f12428d270890aa3e85392b14c5d43e8ce5d93f199242818790ba9764b827d292922fca99651562848195e2468b88ba367383052b08f92b2ec29cc30a625c305272f209e9f8d348429c9b12b104448791230f229caf1514cc4584f92b2dc2eca4a2e10624e48cbb1164ec4f93f20646c958af28c2dd133ac30531)
(br 96
(k 8 25 0x12935c4490351c9d8970ee2cca78449761fc9186f24e27ca31563ac348af16e0a322cc702249b35c5986112e34ca5a2e07d3ac3acb31465748186ba163c8448448a33ac6b94e1128984b8c708d35c2350312628c898a7072164c30d704bc8926628cd75244f8359662dc47c439d644c545210d71845452d0721271d6539170c2554899031a43c9312040292cc819470a62244d8911068591724646caa91f15e2dc28e4488fa524cc2c90b22e7584997e44c95)
(k 9 34 0x42ca78890999125b85747d22e22c1e4b339c1a44ad0b1120aa6594f0d32dc7394e12b31ca49332c639d2f11726647caf0a70a311e2bcaa87729e1a4525673ac4f853a025d49798618e30c73a061015a51315148d0333c418d713e4ec9792b24e146948f22061c890a66204a4846cd717e348a10e72ac4485196e19e8b88b98629c8f83c89323e28c558b308b30ceb0a344c12b2525f8cf1e44094908b2248f8a114e2ac618d70721a50b0e720229ca785b9124ec42d4904ad212961ce85897302ae845ace5ad2926e4bc8d8538672e624c478af16e4ec8d8b30ea27c4194f33c0d22fca729627c418410a2284389490da46c739510f26584844ac69236759860eb544a4a3e216898459510fe51c5f89f1462bc22d1b26e4fc8f94f35c5744a4449ce8b86790140cc712906190b28cda92b23645c389915748189f1d62dc5080c5992bc52521133604d497d2ea5c4091946948a729230c818a39d627c988b7226ae8538d260432af2216184890a7a42aa8b24a8948892162cc658bf2a20462bc818809662066b86799627c3e89196e47c53ceb07544c7905930c53ab21012bc0c324ea49d6538738af10e1ec8991f13e5f8931562246986125a488bb022c1f52f22652c9092d2ec38830902064248950d731c124b312228433c790bf17665a1619e22628c9089f25e48c6597623c63897156818b70a1202578a590b1272ec4189123e758459a609524259c9b88310e35c5d92f4a4ac87594b22418e858912c226c439371062ecd30d32fc5b86399e2bca70524bb11625455897aba28c892f22bc1887108b244909310c22a220245857a423c848ca497625ca739c32c1128592916e27cbb0cf40c968af10b34c8f9134cc22425a5d9d622c4b8959372364eca192325e63875a3e1226989795d2922fc59169404cc8a499e5e4b38ad9012462cce7067a523c91345ca5))))
(br 82
(br 194
(br 102
(k 7 33 0x18e40c5b87b1e448853c793ac509613526c4c4885af22f24dc992a634c1e4f305939c53d1309946c10b4fc819710f639cd49370e654c5dad26242c8c202c9325c4b4bb2104b087950c2642cc793625848991b2569d921544ca8a8aba49c9796b22e094248c9)
(br 148
(k 7 17 0x1a616f29c34cd74dc5751718b4fc35c59abe0f32fc4fccb1564dc6993b2425786ba4e27e51a5632cb38a109ba166b92310e28c2089f8859ae48c8b28e50ca78af31c29e574324a727e59c5b4a342c578651a651ccf029d2147c1e4bf16e091a8e4fc5712b14748493abe2461fcaf079674438ab31c2fc7d08b28c1e5173ac2b24fd0b26e51ca19530d753d2f)
(k 9 28 0x1321010eb47d6f20634ca9a4623e6b8f35e45ca7e4ecab9a128e2f2ae96311f644b894314f60440c1655d2c6ac8809470bb5749b90b4ac33d990a7085a463cc81a6e2466991b10b44c29ceb1232ec2029b91328c2fc2bcf310b33c818eb2e22366b96753c13e9b8bb20635c7d0e71d62e4638d72264585654f26e40c8d93f50c48c9b875a3e9d8a19892f25ccaf89199e0b394e91a7e35d5d0428a797631cbf1a622c2fd5d27629e35ca30b8a9e89a56a8833cd893714729c5d8315e424991147664d086b9221844ca4e4bc4bc202518b49764ec5b8b353c40d272562fc4bd1b02ec9fb1e6ec438b32fceb10332c698a79ae30679863a1632614e6652f06128ca793b116312b39b91692be22c5093b0b25b4b89a12c2604cc8458f2244c88994056b10311635c9f90b165265134b451c103256184a731c17e33c7394f29caea161f4b48ae9a628c5e4af544b587117620c684c910224451c35c1066b9271cea7881a5a4dcd089f0e72bcbb0cf15e5586bb0e1ceb58b707d14e5f8679431260ae53cc3a062dc22ce715e63822ce728c4ec9f95134c1ae5d89799ead85d90319e898b59e627e2bcad93b29e22c12640c5594e639d64484ed4f0594dc2fc6485398e25c69805073ab24b4978c9164d085cb1a8596b14f1d62dc69ab626e42c58d3f5e40a7214bc86b2d644c738831e628c31c249762dc5f9120c70a735c890ca534758bf12e308812e230e18e40ca71062bc408b7164388164a7057224208ae9162dc388811465acb90bb1ce61c898bf1463ac224459131ce2dcc753d470a78a740c224bb10b39c51cc726e29e8d8448e726c5b8bf1662043884297244ccf0442244ac9d91b22617e758af0e22cd4f25e634b59b534229e648a3af24dd1f48434c284b09762fd17)))
(br 202
(br 150
(k 9 29 0x9d4fd031e62ec959572e625e14eac93a2448ba8e17e2ec6112b5ac3ad290818bb19e14ec395722e24547764132798d722640d3704fca7173275cd42c2529f8b5897a9ea38a7a2656c61d574045a44a43ac8191b1e628d471034bc48a9e28e8bb3a28e56c85b8230659c29d59177264699131761645ca622c656da109f25642d91059cbf5ac5ad472ae46c59d2b22e44c2ed73382c6840da914f51c5f8a7a361e49391321614f6a52b2b6256b588594720626eb58a325622c899a1705651312ca2b2ad90b2d66854b16712953c679016042ca59cab95b0a626ca594e17e33c94a9e29e5ad213822d62fd9112710333c7991630e53c919990b2704c8b022d65ca862d645c2d6959172eea3ae227e13a40571192604dc88926e53d330a789234c5189d12222619e4bd032163c8a79762e2998af873a9e9099110b28e94835d031ce458b3969286ad85f9132de53c99097a8e3ac53d232164c5591471475651707394f33c484d717e31c898999a62b27591755c5a456c799032b29b8e611751c8593352d6d)
(br 144
(k 8 25 0x19e39cd488f89f8a68ee858d71e640c40cac96b50c4d8a39912525bcc4a5653827d695cc28653ada1ce35c81a5e2529b85d8eb0bda8ea69b519a18464819e5d89d17e2cc9491b16e44c75a9ab498910b6043a97953c4a4c09c9129644cca6618d4bd71143015489192705b5123624489712b258c2ca8e112a79a32ce3cc919292fe62cb89c1372164c495951c750cf57cb994b26619e46c22c5f8cb19ec398925e2b2b18458fa112998d31891650b1292e4325910c908b094b6a44ad21929986b9a658c2c9891855d)
(k 9 25 0x60447d2b28e16628eb589119235c79a7e2ce5ad030a7112938b1a260a76052316b66447c5385fa4e56cac89b122296c0af205d94b17eb4ad6664c0a3613a1e618e4e9322845654d1690a4184113421644fc5f94d4045d8a6972988a394b5c42021ce40d474c4b991f1472e446c136a693a9b8d89913245e4890a750c634cc96956450d632cab68bc85f9271d642d813726644a879165264b398d0989ae6c4a18cc99e52cd48c9112594c891f5b4b88cd25e998324324ad933172564895341f58d25eae85e44ac49ca75a432599262a68a6ab24ccab879b1a57561064927236a393f08942c59da912b40462c57a6eb489bb02226998bcb0617633d9905fb022c9310d4ad20e2cc8d7306244991791d64c4b905d93a51c809792baaca9a52c978cd53c18eae828c8195b574308ae99e19e5b9d915d6e49934216452c4caf22ba659a931258440559025c791e653829cc70bf33c99099146b9879a960f699b1a0578f2c694f0a75e4999a12022a86393a2ec7522e11714d4cca1866a9e23c1a623d871065f8ac9ae2ce9f89589faca58caf1732564fd1f15d624f318e27e2969991f15e31ceb1332ac47c6394315e564b3937146a38a193729691845cb094f2da5648f89f93e56ca1895aca4cceb05fa4656d891462ac4fcb70932ba5e4ab8a32da59c989592b6534a18ab2466993715c2ca7587b2ee58ca193707b48c5591f15e938cf03c8cd33cc196734249c648a312a52c49ceb1e614e6593313f1374cc7586588949c334cf13334c34c3b9765f8699ae3421ae5398e85829d4b0599871422e50b26e52c63a9e4fca39434bd29)))
(br 178
(br 150
(k 8 26 0xac94e64cd095b29625ed48959ae818b7196704b08bf103286938e094333c9488192b17e858758cf2164c8a59596446988192b0d34dcf305f8eb2c232c6990314659d8b2b22864bc2fd4720c4fc808c92a252ca393220630695a9eb581321e5012d2a398717260ca58c92c232c6989d2867045d8cf46c53c4593f1963cc698d716e2ecafa2611217e4bc33cd31ae8594f0cf2265b5030bf3cc1167996e25660c6995e2168d87991358475a661d61e656c2b94f25eac9470d335c4ad691321a65c86b98e1d68989799e39d17)
(br 148
(k 8 22 0x8b94917628c9598b05997e47c959174dc4188b89f50c2ce2ecc19af3cc33e5f98342cc889d15e99828cd723e50d5f14e53c5b8412de56cb188f15642c2dd3f3cc2b8832be47c40a9621633451a4e2be52c2b8412865cc6b98e07f27c2966687f2e65d88b30610e698ab11223e5c8808cb2dc5785394b0ab2cc2ed332fc50c9fab22924fc5251f2d649c858af1562fca198e1272fca33ac4dc958564d342c519434bc50c50cbb2922749b838ab259c0ca9995d27eb989319656c578b694634ccf)
(k 9 23 0x4fc4fd1b053c891a161cc096362444d734ac4dc8f8f31d635c5fa666b44fc6d48933e58c792ba50c53d2b51cae86ba6618e2669b97e26ed68d094e2ec46ccf12b50c2e4a79731422444dd0114e5ad3f0a1a567382369997e5759f089a6653cae99312261d8312b6259913f33e33e9bad21ae29e14f46d272fc659031a63ccc892726e5ec5089b19656c69a7e26eb5ace1e649ca712722c1aec1aba28e5ad4313f0bf49d170a30bf42d330cf1366a4574b4a9e1a6b98b717e24453cd7059a4e50ce72da17e40d3323e1762749f94330e4cd171694dd2f5240a749c7584da865442ed1f1961d68b8d314f3cd490a4a3649c6790b2b644c97a6e11f54533099a1695851d6927e46c999891e4cd08594f52458c939d61ce8b85ca262926988d9332a234cada6e133524f30f30f29592f12f0c72568093340d4b0a581d49149d493321e4af9812f244d6112b04c94f2fd3f13f29e898ae8c09715a54312b2bab9853c579872fc898ccaa29b8958b391353cc88b38cf49c28e959c1172544b9864a7eae9462c21929596d26e26ed4a9624e6645d89f859a4e24e8996d29234ccc98167c26493b0623ec8849d372e25ed670bb22c1168fa9624e1e6b394e19e51d5d5e407935d130bb34c8f94b14b3cc4dd1b02f97e2cc248a12a227465a1623e7585f8a889d44ca58eb2e460d494cd4d05cc978cb1a629d4926e45c38b32292a58978cf216c68f30858cb52d1f2266c43c98116b5a559)))
(br 150
(k 6 21 0xcc85d0e252cc695328e0c4d0981122124e68610eb26e33c9f94b24e0974850b0c917e8b89da5e948a394b2c2b89b10648eb5c49907990b28e4dc979993626048ba52264245716a4116b58b7a9ec48949721011e531)
(br 206
(k 8 26 0x30e6244c83525648cb98313826c4c88b9192ae96d2d26e4cc9b50eb24e5243acb489f19233c978d71e60c4e09b906a6c4579990eb29642c4589222e3caba948e492260452499ae228e53cb69373120444c97129225217e6b8f335218eb38949922e246ca48c9334698449765a461061245790209121d633c998f319634c38891112328b90b90d440c792262349d04ca960820b54916d45cb389493b1221e56b26e25446a022020cf49cae8d34a46b8ae9e629273899ace44d61)
(br 166
(k 8 28 0x30e17e6999118e2bcb19270b752c75a524ec4e8e727e51c9889104566423e948f2264e48cc8958e7276605015c44a429d672262fc908d48c927666581052264665c936a684248ab1ae342449720c3a6e33c612067244ccd0a42664c88e727e49d491491224fc3c8324a752c459992ce1ae89ac22261371bc5392b2ce33d4f32222c5258312b2d642d3f089a7e2ec9b8d324e8f88993752c7249f8d70f234d2113768452c5b91f4a5690a79292162fc6982497629c308f31d65c45092951c1a98b2e626485b6ab48592922e49193b3824c49983cb320425c4ccac26455d)
(k 9 31 0x5ad49044844a92ae82e69d92f1a64ad5d6849b9b513a2e42e54f42c5757118d47c29c2250b3623ac4bd1f10b2658704ea3e8b88584bca723e23e9d84e8894dd4916d31a5c85cc8fa764c4b891722cbb0c48afa925389b26e2ba4c94b16d6a4b98e49272e64dc4c96336a4c4d4a9e1e4cc839c858eb292448711422644e9310aeafe53d272c647c9b97335229eb6ad229231a98ae226e8ba8e0b690b4bc98a9244cd898925648c8b9271694fc9b9914041475b48f848a6e2bca59872bed092b29e11f1857136a085ace55c9195f23e4ac8997730e4c58d29ee49b11376e442cc692f11a5dc2e9b1392164da849242d481854933244c9d1311e42da449a9332644b89312e5330af9234c452d6d2d654ca7889242635012de55cb992115e274b596317634c918b3a0652ca9885a9e44d2f10b19a59d3708594f18e2468089f4c44e8910e75b45d8b911248442ca78d722697879a6e2f8b71232021944489d2d65c44d96d1224848b0f345c53cb38ae94e21619a5395d24230855d3140419e4c90113f29ccc89b95e2f89896d0c95249b053a425b85393a2464fc9896d22c4c57322ea38b592729e8f8e293109d1845744f8f32962dccca920cf25e4ea062926684c8590cd1e4cc96310627c578b71224a83096624652c988a3a9247c8b14925e80a666a57930217e32c798bb15e2dc698d71494dc5b55332251c31285a7628e4dc699533226a4c4a56604292af94763419e8591615729e859630f254c958cb12a31a668a313a2dc6394727eb985249ba168f89b88b29e9385f879a924dc2b88d25e4cc4e8cf24e6051705393730279a9613f42c8f98148c1211654f23e6a4d889d15f124cc99111f5b43c98116d5a405327e63aba958aea660f6296bb95311a8b9d69489988082fc998cb15e604eb1a645c32cf3156c68a799e08d45cc94a4216c6a6219618e7593a39c1471e52935c4ec98ace44d61)))))))
(br 74
(br 70
(k 5 16 0x11f28e579713321ed331512cc2249f15115eaa982564348592521d453901)
(br 186
(k 9 33 0xcf07b0cf13e26ca70cb2dc309011e45593a0a4448659160791124bc9d1035e48f84781ec67a0624ca72262cc8f8538c2a78831270f22248582922cc717f28e54c8096315648497a665748b94d0fa0ea208a695e36c8590110628c4ccab38a6b4664808620d2288659022842bc912742ac518c2574a88b3052a484eca593a49c988832464ccc30b20caa624fd693425cc48afa35c5f842c2107b23e17e1e653a163ac224810fe2a2288c35341e66d4818c58448616d5332fa694c097108264427da9534225212764c46191711f524930a5af229a35d271692042896322e48c98b5a03caf22bcbb8b722e244539b13726a42c84130215489654cc82a210912c49a101225f94e14c3cc7b35a2bca9af220c2082965fa9a36c890c230c8b8721b64e92f3040a699631c819170e630ca58658af18e1d64048b986b493a604691462fca88292b2304be82a02b9ae3ac4b92725e4495111f2160e4c71ce2d26d86b902404404c31962ac5987519e5645d03082e885a9a48c1eaf236c898a6912146418359e65548b9823461ac7384c579534cc93b2365548b926044a9a608bf1562dc579b91ce5c4cc8f347cbe90101eb321cc49869082554cd8ea08f893a9a448b70d65f4a89820543f8c305d0c4538390ea405492b233c9903a9515242446917e48c8f8eb14951c898524488ea5c4e706158c5f4f31376d42fd0b0a7a0240c858c114e2cc2fd7f0825c49d9231423c80c4756643ac9394f2fa3cc6d9030cb44c6192f07545cb89895a41a5ad179584d085250102650b7448095727653c1e4b194733cb09c9352132b88b1b123121484c902144388bc8b22e229d49147684751794cc60a621011d614e2cc4994b31c5e4af1962dc7918648c388151025a44dd5117947c4dcf3276524d68e722eac8184ac83ccbf2e256c5b8bca8e2cc998f23a819c4fd591e4619b1352625011996842648582a6b460b8a654cd)
(br 190
(k 8 43 0x1ca9e4ac9f95e45c4194b24eb08db284b18aa0542085d0a11b415e2a8e2949a90af2026a5310621fc679792e2b48188ea19a409330a256414e61c989690584753344089714631c2fd174fcb684fab217e5b4aca6e4046b8cf10b13e5dc7385717e1b4418a315e4cd434a41b619a75873a021d6284f30db33d292e24cc6b8a353c15e2dc658bf0a2564819265e46b8cf22c32d4d1e45a498b620cc9425e47916450ca59336045746112227e5a5212aaca8989322241ae04b8baa69691b60426b8c310231c938eb22e9482252927c3cd5d0a216e5a4791316644c955654489713221640b79e65ccaf9632b626ce49bd184ab8550ce20c3d89f2424cd952e20a78935a5952da5c4328251323c8511221643321c8650a21844c859362a684ccd72aa449532babc982624a4951)
(br 102
(k 6 29 0x1e64cc93820a163a92f574e49b11c16648b8cf1e4308eb1616041c9372426a4c88a11825e424e1833acc5a02ae8c12c650c4fca5a164dc978a3a3e2028b83c87ab48b090136c6d45905b5471e4a5ab294899)
(br 96
(k 8 19 0x2b8eb2762dc2249f14630c7988111e28e44c9d92b2462dc618c719614f5e4f30bf45cc4a3e14e4e8db14712727c998910535dc52c9f5343089989729648ca73cc27c990a740c4a47998645c978db0f3103133252bb89994e30d4d0f64bc8d9170c26b9710890eb4a55d094ada5743c89989397e26c3cd233524bca702fc392e64c9bd16531654574208658d7186a684596664cb985182f93e0be4888f2fc27c51929332244c4b526442c819ca705f27cb19325c427c2645f14d51c4e8b98661ae459a910617e4fc4e9713cc53c594c50b1472064ad51)
(k 9 41 0x7904a54453c39102b4a9a08993e25e3d87114224cc70459d636c8f8392564bca989f142204b71064cc79917155142195114af1e647cb889b22e2859524646c898212764bc288db2665b901262624a88832b26193a2441e41e46190b312184b582442dd331031223ccc35343a8610af26cb9894ad6ca8a698e16e4593a45ccb00aa9494e1d49886d5a42933a2c24c4274a78cf1314cc489171163c853b4218461833caf10b0e663861038a425ccc34a44bc33c7914245c4acc3312aa853852b68638b712238a2294d23e694c4a921642dca485388b5348b9332a2184488f322429c1848599e27c3e88b2d61442c8290c722465881095942619460ae19629c3388f2be33c41830c9d04a404309790ca26c4198e23e42890a9213a5789109d694691b656444894a660a4a885396e558404790cf0db2563c8a798e2d28b9011164e89b05094e22c679175544a429186524b309d12e2bc30cf319e4040ea02055525e6196b22e29c678db136284809615a5951694c414ed485788f0e729c4acc707727c998484c30a246cb7202ca88599e24ea49030cf44d4d33a4e8d22daac8291465442c82a052c754a43786d0aa4bca189112642c3e88b1560e71963cc6da52a6832c792cc4a4c32aaca82bd29186ad8539031d644c85a8e694999515740a74a461b2a164599511742023c9692646b8bf))))))
(br 66
(br 102
(k 8 31 0xa79d68b89b0772fc5793704dc308af2ed173cca88284798fa1851f1262ac1564f8d231d4911b4bc8990321639c678b725614ec288194f4ace734211f33d4312b4dc524612f20a1ac6a88d136a5e4acb1a23e3a8a5afa4ec9792715146c8b885a2625e6d84fca73ac2165249b90329648c7f3cc28c8f85fa6e344524a71796349d9232fa498858f31d652c8d8a199e2a23a93b1a245cbc92f5b42922fe679132e23cc49acaae85451f24e22c579132062066792b2166c53326447c2bc4c9421d4790491b618c9f87f10e28c4587912b1996d55d156948142cb84f97e244d48e70bf52c2445fa6e1948987597d35a54ca19131b633c859331ce52c309b553cc28d1256584d89810f2b29897540b3a664dc5e422a0224c134cf252a4813e48a928f9610d26048992b0f2b2b4a0a597624b8a2ba90931)
(br 72
(k 3 5 0x15d2344f9a515e21d17)
(br 194
(k 8 27 0xcf2023cc8f8b715e10331c8d8f322e18ea88618db0fa3cca78e70991ce51a1625e5d8449a647c5454d0d315d4bc16329d2736c31ca325a2baa8a520f316e5391f176624d12848985a4bca8e45c8f95d25e33caa97e2f2ac92112124e2259b48c518b72be5b45e54d096624b294e2065d8b2a5aa38619432ce265510994dc8d85d9e614e10e0fe619762464985da5a4dc3e8991e646c819ce1ce1ce5d8792362245793756c3ac9b9a612d0922349488927656cbb1a697829c2349340c3f88929a34c4acf335c39cb295d2e24ac6b9552ce2fd170224af27e1bd2108a594a894d25223c4588197614e6189b26e46c4bd1717e34ccf03e89b1d625e6b9272ec2ecc712728cb594f11657c8b8b71328982fca709312f5acd71e61ae27e53a9e1766785f92f12b4fcd314727650c678b2a5a14e33d5117e28c2fceb2523cc69853a7e618a68f319e4b4d142cb9)
(br 170
(k 9 29 0xac98e2dc2083122e3cc3a8c3029d032bc739692262066992b1d63cc4690b20236c9753c4186b20296951242b397313650c8992b40c559691160f2758898792a233d1f0ab39c1a43c9612e61326891313623c3884142c53c4b4eb2dc39d1731c09914e26c518db53496ad233c5a55906942ca898930c9d0b20db54429c2bd0322639c5b8539560798ba5398645d690db5744b43c9a25088188f84ca0642cae91731cb985389d30c7989096ea48d704504bc7d284908ee0d312427c33c6385536c29cb722e1a23588b98731689861274a88114638490de1fc6b8f62bc5b89713628cae8822ba5597d0e71744983d8ea44845c452042848d0e2164bb085af219e2bd6906245c3a97e2060639767396510e15e9792d13249d471162dc1262649d88d156a392f35ca6863a2614e5f8a39a21a23c84acd71ce58c8993f3cc8b817e31c0e4c34849694e6c48b965312758a68e76044bcd314725e4fcc097d28611e29c89a425344d93717e34c44d170bb35ccf05d8ee35c7392f296226698a592f17e2bc538d32f263829a3ba42594c49d61d64fc6b84c9ce3ccde965564408759213448ba3e19e4dc9f8bf2a65ac30d2f13252c8b91f27634c79a920bb29c5f8438810bb30c5f859156678c39a61a64bca791f11f25e53a5625e20c9baf226e798a79ce19e4bc758f32644b4274c6a422fc408993126882eca70c3264d742cb9)
(br 92
(k 9 24 0x5f88da7e1674cd0b35a39c47c7394f2169b9032c617693847c9988d97e3ad49092344d8b0617e59d2b127644133216d4aa247c7593f24e5e54b0f313324e33c7589d6651712b2ae4fcd691f13352cbe881a6e50d13051a6630cb588930e5f47389ba5652cc494336a2058102fceb2363cc6388952452dc925633cd8981226ae8344bc8c319e8589b9ad3cc758e734a2da5e58715f26eb39710f32262668fb2226644ca392b32250cb795d5cc44c9b8bc9ce3cd4b04d8f36654953424c1e6a68250ce5391319e3324e88311213a109892961a4408f21ae34c8b8bb30e29c8f8492e252c9ba5e0452a2264311063ccbc8d12ba21ce492f0575492ec7596327e249133626043cab214b24e7593f16e4dc604639ce15e2e675a2e25628c34b922164389f8c75441dd2f0d30bf3ac790bf14e1a45788f91639cf318117e67a522ac8b0fe2844d89d11e25c5b9172a24a4978a718639c092618b707d21c9483c9063b88598e1766789995121639c6a4cf0c33acb688996d5646659126415e1c92919e3686ddb113333c5b87928e408665910f26045d9590bb204d11a9092604604d11a52d)
(k 9 25 0x1a62164dc9394729c2dd1b0db53c3e93322e1568f88f9e61d65788981251709ba028d81931244c958c3aa24b42c9b62365190b11731c524eb2ec264e70922bc698672c2539711361b43883d082072264798e71ac289b10a728c1cecc8b26248998607d36c30c639631165849688d10e2488911f544724d314616431c794a419e42c8098e36c618519d647cbc9172263cc698b712d2ec09a4c91a604b09893443cc5b88915eac825633d172dc73829d2f22622c8b8a69d639c45d2905799e6d98e13623c518a142c29abc8cf29219cb188328e9985389f19e4cc3a9172263cc6d9a225a344818958af25a3588b1422164a4db0db58413235aa221c21cf30d11021c55908352453c6d96125a3ccb98a59a2144388959562bc4193e1561a46da261e6519861460d6248d119e42c09261917266344bca5e14621d03053881a6e26ea697325a1c4418de31c11aad91e27c22c6392f42c4a4b495e266a8847881883266584491023449392d33cdb0610ab5a4a8a2610350c6a53725e51c538c3102524bc8d1564bb27428ca68c726e33c8f8b715e45c978751b65f8d7))))))
(br 58
(br 186
(br 100
(k 9 25 0x2d6a38b4a9e25ead88b14f4fc4cc56c4bcaf45c6685098e14e858309731764cc8da061ae45d4717d26e554a59472b64886ba7e22e658b710139c2666d94b1225cc5f8538cb0a32fc6ba162dc53c2fc59a167386da2e938978af16632c32d0316e0c2274a713745c0f43088193a9999e2fa2f22fd372ee798638678db2ec49d0315e2245b8f34ec11e1f453ce70b25d8f317e35c598b715e2244cc29485491333322ca39c9f8524ed611171172ed0127652c5d89115b4bc9391b0bb45d4f0f32fc45ccb1171b4405130c735c0af4049d1ae1a4a993b2e626c5f9b62cc56c5854f18e508818f31ae36c899532ca12353c8ba7e1ec9d9162ca54c54c9fac240c3d88b93a4bd3304894e49c7388f22656cb98d716626d0b1b92d24c845d1b0a740c6591313a36c2fd0b276112e08208c20d43e8d49c91329996133c0bb51d4f13227440c4d9425cc2cca5a024cc6b84499e08942c8b8d71e618c6d85916652cbf5ad2d05f8cd10e51c5950312f36c5b85da2e48549126142808309211962dc598712be678f324620632cb094f22e42ce49554ed5d)
(k 9 36 0x29e19e053a0614e7598e18e5b9531ce47c8990b53c9d0db3cc29c0d28195322e44c8f90b2664e8931e625c388af27c2bc5e4c758423cd30d311747d730af22e2648d8e71d63cc265331a627c8593616e0b21e4a728c47c6795125a5642c887242144458a49a63e8a48cf20414e4dc24ecb9731365948d9135a4b09170a75242c98e236a895b0fa1ce8f9332846b8a393110228c969510af33c8596b0af4ccae85923e334cb09784ca162848d91722621cb290131c3e829d0333c5b88134415e1846d913052638511461c44985906394e3cc898db284998d72340bc9495549ba06099554e726246c9d2ba45c42ceb073ae645d010e72dc99822e4e8f247ccb09d0730ae679b629e36c90981296574378a71ce2dc8b8eb12e21c4d8a327c3ac858cb2340a75248b92d2664e9a60f279844c819551d618e85917274798a12ca404d11ae334b3025e13e668f3524aa8920f33359915e39cb30e228c5097913235c9092d0d2488758911e632c698b30b3132499010e721c638a728e5cc518d35243c8b326e45c108550a20f4739131260d4b88b8a164c40892f0b24f84fc9f1e6688db09f146344c49692b21543986119636c458d31f4468cf1ae554969212fc10e2442082984e8ee144b089b26213a13a4d9872c26e44584ea9e104c49911ae29c810b71ce53c208d75cc7d03a17314c290d32fcaea92052508ae91a4b4389791a25d89995100a4a8942b493b24644c0daa8b1247c8598e29245c979a62b62dd2d0c71e4249812f25646b92119e2fc89))
(br 152
(k 0 0 0x0)
(br 95
(k 8 32 0x7909092722c9794319a48ce723e46c899171e6648b71ae0774b4668f314e4c8519d634c09942ca322e5448f89722632c698eb31c61c5d913236244db1271764cc8d8cd12d36c658c71a63acaf0bb1a64dc8b8ae9e644c8592b25e2164c93e1ce4b475929079224bc95d0af35c698f322e2526d8668611a628c7d0d8b121855515d4844889f6d40f4ae9810e633c938bb04a1f449c9687d554524910a21e41ad2919a564a89212cc1735245246124645c41264dc98914e644bc8ae84a5b489889324d887d392124c08448f2244da92125251c4f9597140a742c4a4bb2462cc6588d9b614e799130a6184c91652648b896a6635eb08648fa4bc4f959654224d1)
(br 102
(k 6 23 0x1265b8cf1965793725e2a2818c91ce47c3e88b19634ca71020b2958a8ae633ca19332a2a487d23634c409731263cc65913256ae90121610327c5397604fa3e36c538611a622ca8903524b32c21e468929)
(br 104
(k 5 15 0x14e3599e22ca585da1656c42cb32a627c8f8d31d61925646d91a3cc3e8b7)
(br 72
(k 6 23 0x9386129e39c8b9b532a4e865af24b44c82edb528e4bcb59a12e2264e722e1e4659611c15e489965554798519ae061d476a5216544e91f3924ccc9)
(br 170
(k 8 32 0x26495829cc72020f44b94b2d61f473942484274578d310e4bc798e747c03a53ab21215e4cb9131025ccd48b73126443896133c8b82cc992c21a40a72163c87110e4842488b2263ad6916622667853ab2638e70b207a448f30c72dc698584cf45d2d0578a122e4e91a055284a89760bb216264b991f1a931d6916664414e4bc5b8eb27649c8f8cba2e3b93a0b7274ae899176484bc936a48d7049ca119e4fc8f9672261f4b99175a4bc95d0b21dcac86932c15b33c53c7930e8197112e5bca584eb020c42498e32c6b8e729c7991305a4a38e729c4d88b40c8f8f322656c859b94841e635d4f2dc1474846d94e1485394229e3e9170c20896241ce45c5b9433525cc638cf22625ea39212c253d2d296b4823ed493a45831041124bb08f94e6e44e91a23e598308792640af40c958bb11e24c4d8b716652c79ad242d5d2f209d29c459372f2224d49730a75ac6a51717332c40d3b1213cc3cd1f524c9)
(k 9 28 0xa7045c75b2a584639271ce1bc28d4f1e47984104a948948a5a2e51d5d0eb1b64c88594b2263cc8b9470794a459a5a2569987d06d92b4a4359b12a628c3e9472964cc538590c7544c897612945c4a4998e73164b48b96d24e44c28d731e449d611760643699616e0b226e6d9762cc4c8b4b2229d494dccf4cc9f8c6a5e5c4a38f313e2925b89391723e4dca70a722e58439151624b3913332564518af1425e451c692563225652d0e21e649c32cad94f1025fc958db0a589f124bb0771fc2ed2f0db17663a2e2d629663a3e16b49cc3845a3e53d0b14f16745ce74a4166a48b725a2bc9586b1e61c4992741e4b09792ba13aa4889043a525d9590b326489842c9d1326d8d723422c4bc958890925393f07994621cb70b71e45243787914936caf2262360792250325232c16ea59e61128585da2629616e2ecc19292966054f1b6ca8290c296853863a52196968a308d1e489ad60d6624b30cf16e32c958d72e66449390b29644cae852d492ec2bc8d0af4a45991f4cc52411222ce72160822cc249292566d9132ec7d07d0320775a4e712b29c9994216612d1260c28088368cb78892161ac9589d28c1049392d0d62748f95e29c24879264c9))))))))
(br 152
(k 0 0 0x0)
(br 102
(k 6 28 0x9f2fd4914722e938970c634c999515249b92f1b64ac2c94e2cc3c84f9266c49112942c2047d14939cac8c719e2dc57871)
(br 170
(br 104
(k 7 32 0xcf5a4a7256744e09610924ec892b25e50311623c658a11862fc21cd323e17e799171b63ac5d13e25c4089d0f309d0bab48b919634c5b828e6797726e8187110e25c4f8bf18632c798d30a708313e33c43a165e4698f30a213e448af2745ba422d21a50108936c3cd1704493a758324895f4408538bb2859511f0c732413a8597d27e4dcad91f13e1643c8bf1963cc6d84b9d65385f91646989)
(br 78
(k 8 25 0x1d629c5b841a96324658cf1a62bc898b594f3cc9d93725e8f8db20629649cbb073a9614693825d213ac26e7990e4bc5ad1319e116564bc8c32864ec899b93125cc5da065843ac4852b25e62479a9ea386789f10236c738cb0e22422b25387131c172a6b02244308d4956284b082acc90c9224d89595a448c49d4f1865d83bb726250b197186ad8899594040cf29cb59b9484c495908922c2486f0c2404104c3102244388a106f2e4c88b48d296840ca711630c2284954416b224a72f210461a9228e33d17)
(k 9 28 0xa78558a12166492f08a564a48b914702b91219e3d81ed8532ead845312818ad8cf39c24ceb0508ee39c4592f47c2e43c94f19e3242248b09236c3794910e8585e54d11e24c908eb0c228433d511a61c844a0221636c658ab09098e32c6b8db292818f30e73ac6983d916b58192908bf1b64494935266c2251f312242184c687329e858791ce3ac6929c53c710d719e32c810a130c5340f2858931e64486f09222c5bc6390329e51c898e708b18e24c9d8d329a42ceb0c727c18e40d512bcb905c94e3ac4f8a36c431c818c208faf2112d897221c6d8a30c2342939692b22925a45a5b55343248b25e5d8a4a02045a26a885319634c578871b628c2c86391249c64893a924bca123428e56cc929240c8592f3726f430d8d1790243c84d089484a89012b248813e25ca58c71ae8faa21844486b88f9271a64847707931c225790c630c9789129c6d84fa266086484487b1ce2846dad256c858b92b2179296204308d3044972858c119636c224eb1ce53871122908389864059504394e15628407b31c6ba062fc738cb0891ce4586b9e61243c94e6486f2a20cf2424495b28e2ecb90af1c424cdb0c730c40c912b22052d05341c8970f27585f9125c90315717e798db0c339c524d708fb2a5b8cb18111f5a4c69760bb2e55108d08d34254c618db534c10bf184534cf046a92808498ab2a630c4685d94612e12e12e759591a61e51f29649c8992f1061126b86ba065c8a894239c6785da0236c458ba29a4887388b1565e4a78db22635c7985d8e740c9f839c894b4225213247d02250b225471ce4ac6b8f31a63acba94ed091327e48c2c9613227043c9b52f2123256a892722656c6987b2e4285011223048d19eae851c3ac6d8772b62e4b9a921e4679011745b89f0f323517)))
(br 172
(k 6 24 0x12919d45cc396b28653d293cc4a56328e2ac459a92a225a2dc799121c4618a889790610b4b45b93e45c4fd1f0c33cc029320db264a596331aa48b994b1b64b43c9512449d17e1646b901)
(br 72
(k 7 17 0x47cc924e3629588fb3244c5f9515341275346d9612244e99942c97847c7391234c618b313224c52c738db0eb1b640caf94e2065793a47ceb25e34c579512e20243b8b3126264bf52426849c899032e646d792a208717e1fc498c9534b30b25844b8811e48092d)
(k 9 36 0x3042c6a48cf1ae4c92b04939c33c791e6256898eb11634c4b8978db11e44c658e712e3ad2709794e075a4e4f92f0e64c8bc8f220624ea49665f41d64ca3618236c6b8cf1865c44d94323621c898b312e458539a685829653912a884aceb09f3acb9a7e51c6390123650c9916e2bca489312e4dc658cf25e132738d30b33cc89a3e23e8b849c2967585fa9a4c8d722e6090325e32c6784492e13c304758b71e645c3c9b629669913126998304578b7224598da25e5a43525393342d2d07b0858d322e3cc3997e14e81885a66132a687707205393e4490e15e2dc4c8d61166d98210400879332124188d20c22bc598db266388224558b7304808db0ee32c598e718625c6789313e3e9610af0678f214e202578c31712cca994b644448638bf15e405a91275e44046d1912ac5b8939923cc991790942ac7d302624698312c2184d10578c097e1e69b92723e4bc6b98229649c6b0db25c1b65fa1624c0fcc494e39c67a521120ab26e4ac8b94f52c40d2f30430533060a164c8db04b8db29251ca78eb1e61164f8af11f45cc12fc5349308940424e5794e44c6891a16639c27ca70cf10b11b33c49cc736c7391f0db10612f2cd730c726c6b099a5eb885f11619236c4117f04958c6490ea4820a561a63c836c9791f4a446ce72dc256948c91ce40c8d9752e2665610eb1cea382dc619632668b94327e3245589b9ce47cf322624e12b24e758c91e646c81a9634c52c8f8d31e64ccb70cb1922dd131271ce40cb890b2563245b98e09f2562dc5588912e9390319216e8988f2363ccb89b616926e19c3c84929e5c4418c344c9488716e51ccf53433c698c32d25849491b2561b68b8eb23e3ccaf079a9633c81894a1616e624db22635242d692ce6640d1265435c456cb4a5619e5a44ca8e9687384a4e752cb08a7a6e10e638cf161256898a4a66a893a0b71492524392f12e25265843a0610e6b8791b66090111a44c81)))))))))))),
(br 131
(br 135
(k 9 31 0xa48cd2d646c5c86158719654cabab219a9b89b1262b261851a2a2c2c197128e292a88668c713254c349a30a5524448b92362dc648a91268f85955d3a419a5b9b62ba5848d9a29d9691a630c5c8892a6454a18992d2ac9372ae51cb096f2a224c638a915717311f50d6b16151caa8a996549c49d3b0a7525030cb1592c4d12ce2fc454a494626c454819b60b147c578a91262fcb78a31a24dcb096728e32c4d8a75e440c8f9a611f26430d51161344b7a363022a49395528e524aca4a9a8214455031454ec294d333624ebd8a313636c5d56d26e14aae89db1a2065ed6f0db51c5ed4d5642065c85656b13b146b298614a5f8c916e16e6d85ad035e436d470c32bd491032864ecd1053a92ad86da4a2a52f23ea88a917e3344189314666cb7869ad655cbd95d15726cc18aca862865654d15f24a6585653535255cc495d2f2aa8c5a8e145206a89734ec4ecdb11f2ae51c65ace1b69782deacaa2494348929722864c8a29522b2bc95d2e25ecca9471924bd5b0c79452e69d9472a65e4b88a28a9494b3ac616f5456d19929a574c69af2ce60ca995714d4ec3453549c5e4b59d21a25442b25e4b118e664cd8bf26a574b8a8a2f26a9530af50c34947135276548c91452b2928c358523)
(br 107
(k 7 31 0x32d3b14613b2bd0349cb79472a226a585151ce24aa0892a3e2e45f98324a254bc946454a387f2b65bcab96917e4d4a299f13b58c2a5750a327457865a0647c5c85189b1b61bc5f91f3a43a45f8db0db2745bca32da58cae8e629a5ac2753b2d293a362364ed1712503a553514418b929e93a160928af2068d8752a2454aa8c916328d4111527442c40cc395e55c49a9e2826d8b923e90855a5e11b4845192517e354c3)
(br 100
(k 9 25 0x152454b494f2de1fca093513a51c5795723e09d15eac97913253c3f89b2d23c8e910e4bc8b92103a94629492865a6a1ce978519414ec4d57b2d626a4d91f0a32ac4950b48c42c2a53b33428c93a861569d9472862c6a088d16e2243c94f54c4982a52529e5048a84485497e27854ac21bca305f93528c8f9a21351f4518d122abd8928d10f25345287d2ea2ac63172146344af092a829089d8d11721f428d7527419a4ec5793624d1714110274a3614ea0a2a1469792324e574b094d2921f432c4ea6a1142a87109393a4184eaca146448ae8a72943a85399a1a22b69089da2a28e6585394a2b649c438e71bc4851f09914e9a868a36578a49212e5030a69352362364bc8924648428d470a33343352509093aad9560fa2045294e5bc469630f26d8a48b2a824d44d4e90d245cb39590af0d250d270694bc9087715b15b504928e919a4bc9a834a769182bd5b2864d42a50b5bc46d1505389d93549ca08d128c908771721f5031212468f84ec668990f2ad91f0d212f1564ec9a89f0fa2a9731328183c9262b64d89d8d62dc5c9062062062ca9793b106454a189d9464d440d9f29c40c6b2e60f65bc29a44893a6a455030fe294b989f2162a844a3627645c9308594e11a8a9490fa58429c652361e46936cc7)
(br 79
(k 8 21 0x1154ec9388d13705b2acdb17e1b6a98b91622944988f84099a4bc4ed171362c5630fe0792bccb152186494c58589b6518ab82b28f98636c92ac65749a9215fc31c30c4b1461965884e95614624e659021626d8bf0812e458ca90392ae54ca7851896bf8b19272ae1fc5c91f1ce1dca542c36d4705052f23e08aaa94f454a68abb1632c4d5490588a51aaa08c3196908a7ac22aa58cb88af316524cd9611962825654729ab28565352d225ea4983336484a2a4e2fe4c915286558438d616c16cb914631c3d98d2aa5c430ccb2c65346daa226a738bf98d2a2224b695d2c222aa294129a51ca49894ed03)
(br 65
(k 9 26 0x11f34c5faf6594a983916242c4d9562dc5185b1ce24c658749860e931cbc96f28232c5f9690fe1e4498d313629c6904e962468589aaaa8589a20d651c698cd11655c51c9b0e92ac1e4d50ab3441629d9965782dc578c755461d3b1562ae9189d99642d7f06d8ae829ccd30cc755421c9d08b42c6a8bf066a4e589321965282829192f2bc574991410ab48c2d8db2d64543553b51c5153509d1a22652706695eb485792752448c2bd5547c2c4559352d65248f9968188192325e5bc909252e44ec4ed0322e22c34d0b2821ac4a86193224e4ec6996214e928618791a63a4b486191e20436885292254cd1271fc294bf13b24c4bc9b0d11165184550324249c4e8e92d216c4d94912628c429b60928d128aac89d2c4cb09d15d3345c85c9d229ab49610db24690853a921868b84ea821d2b986894622e698d50d6254c7029d5924a9d94317b4bc8b86a9861a4b494904a9627485397224c196a394326c26cd303996213a818449a25948a8d51261eca7851a5e26c564c30d2524b494322e34d412bd63)
(k 9 27 0x1522ba8da46a09652921869d88a91b22c2a4bf11b55c1626187945c236618bf2ae66891af60c34ed352d60a948c9aa8614a2549323e2e45dca093b2d6494b998311b32cac91f2ce5589184e9965449a9492d21614d4a4aea2b2a28a0ace29e8f94340c2c622a659492aa2ce2fcaaaee2d6a78a498639292a82334bda420578b92ac274ba986819634bc09d93a818a31965894917e6d8a091b246654bc8d52ea19a9095d2c223e3c8909122369a9250cd2945e5570a096209e9288514a2746691f25e4dc494a30d222a3c88da6a2369d95e0f26584e88ba6e36c97ad223e19a8d9212ae494334a31b6a484989d94648c979592dc2643c9031a4858872e651c9d0a722c208510e2204498390a488d24a4c95930c13a5196e2f25844855948c4d49783ca42524a08a3102184619250e2698504af32c15e4a8793544542dc37932604469410c2154658b21b640c9190b24a5042a88d22436cd107911528c264c321626a6984c92a1dc32cdb1151a634962aa822a224cd5545249d12634c9090b23e0639a642c4097328e24d5555c16251a36294e902165392a30d551462f6588851321b4688cb1b629458d1b2fc75))))))
(br 115
(br 129
(k 9 33 0x2952d2aa16c3d8c913e204ab8aba464d4a711e14e979270be24c4e91b0832e429ca908f31c558bb0a30890ae1521643a83ea02518459321b422d8b04f8890da51906152225630479464b89d2c40a64041d8872c620c4858b2464595e15e4989d8f613b3243d86713e49c9797b2162741788317c27cc717614e294478cd12a2c4858a913214e5044795f56420d270bb17c4849350c0b123c9d1522645d972a789d841a4642c26a254b129ca487b0be24c53c5499231c23c589592ba51c98a862ac49cbb0668a68a91b5840a5146379271321f54f17252441023d2753c2ed2f282454858ab2c246d730246649211e4a08a508b1526694e49c8d8870e21064a92f0fa28e6385654f2ec5597311e32841843c809165892f0e61166487b15646c638bb2e63b853ca713a2e4b98410ee2ec87986286194528b9132224b98c30ee14e478d608b49c4c49d8588b6a46b98a629cbf853a5a5bc5cd3f14127e8a8969311dc28c558bb4bc4d493813ac9ab21852d2ba58cb887528a524b488aa6216f28d410a92542829d971132588c381b2c65144389513a20ca49310824584f8c94fc4bc93af225aa889dab62b6a689898342c2ec11aac9924c4a88b90f258c5892f48d4f0990aca4e454c913a254968b993e328a7973292504a8896ac2a18274082919272864c44a9521e4388b953c4f8c3484b30a713b166a79012a25e4b995d12d0a52cc62c891594d45494609d2bc952820a793a25d2742c2ea93a622e64c442d790a332453877282c885490e054a6a9f8c92f61ec2a43c96d2aa9da2a17325a578871268785d49a87b2bd1b0a92825d83c972057916534a29490ee58caea761ec5c8bb11e55c4384aa7e43d67044828ca50de22a2bca925aa795d08b2ecc897d09d292a08b94ec8da420ee21c5196130cd7)
(br 133
(br 93
(k 8 24 0x2cc6ba9e2aaa998b1965252714f55c4e877136224a88a693128a3245287f12722d230c72c6274ab94928ab38c394f13a554aba7614a2753725a09d99650c3b9375751b1212462ce658a913b7345f8d70bf4b4a198b26e0ee26e649531168d864a92a0893a3e1962ce3b8a311618c63846c4588132431c8d26c54c3d03d27c36810252936224d496109f5cc3b8bf0a5334490a30c38bf12422c61294b3044861294ab010d4355c14d3b23647c939370831fc988c4a5a2a2bc8a88c2514224ab2c41061c44586113e5290a92824a43aa213e5f97b23624a90859a4e1d24e8598fa286b184287b06110a4386d15627d2d0710fa294448b18ee27c4e9625c84d8a286331659cbf29e17e41858a8647c9b89d937102324b79492cd17)
(k 9 31 0x5748c2982fd3f0b14b4548cb0c923c354950b14ec8a854a6217e25454a42204a308a96f10a254a327c2fc9682a426c969161529886b14132cbf2b60ea5884d93e9f9172e63f822c22c4d9526484593e4c427cb122e47c3d9713341021acad8cb28d7b09f0b113e518e609f2c4478a72742c4a98cb2b650d5712122a1465891f2625c4b992e49413e6595613e5c864c3a9150649165f4a927647c9089d1569f93113e494b89660a2a823552319218c4087713e4b44b4ab2f645432c969552925ccad94f1929d92513a2cc5c91723e4181d4991666a94529a4c4255010b655c2f88f14aa78404a356c4fd630991fc399171552c4b991f19617e242514969921f4aa8d511711628c9511214a588478a30fe2249693b0e64dcc593e09f202ae9965482754525a5cc9d8651121cc8f87f196418659374942646a90a161146a29210fe56c9b9312761accd0a31624b8b91250ba2942cd5d202274ab49c28c9191524e26e8b9210b219c8f849cb09170daac8a925a504404549462463b84cae24942488d0a509b26e519921929086513a5984d92158c448a193e1925c8809566388b94f26e1fcb39512c64b4439211921161922cc378732cea287f10e27c47859956484968cb1531d256c3fa2e5bc4c5630ee2243e85992111219c2d8952c62aca78cb4ec1cd371365494124a29c5c9ae1371461c43e86b0f23a4318cd0da25c63889242648870ee2543d89d2a21d432cab24a051921112a99924944a8ab2ae544a693f12e19c4e8c70c64c4918730ea459711722c51b))
(br 141
(k 9 27 0x4d9430a19360fa1164d96b10213a639d226ab4aae282a48bc94933426d210891ac45cb914605e9784712f162484748892763b8335491d22749095103eac62c6549433065cc7486f0be2bcd1842a2e32c35a82282929854dc3a52706d15e1dc0ee0fa5489b912a096b172306928a32a65d8ab07722c56c5893219c1621d25dab6618498a099630d7f04b93632c17c3a47707732c45976176618528af2641dc670bb18631d7f65c5f4545370bb32c4cb0a14a0b11dc4b87932cad98325e3344a89915e28c618b21364784d8a315e1363762c45c9971b4b09761365485911e2c23384f09b1860be5d8ab31d4351c2429185955728e11628e54aa64dc2a5430ab13c24654c772941122944d97f2a51703094a4997626450c50c752fe5ac4d93724a2eca31860a503a9464ca8e5cc348a92621e4cd2fc34662c61916292595252be56c4d5730b59162e56905c9762fd710bf1862d65595b2e6b185da5e2924c8cb47c22c22c4393517e294979372de2ca282328350d2274a91024d8578e208b2eca08630f21b417ea09526585d92514a17e458a490213c2c8632de1b48915b28628cae98d1121143a89d24a0a4936548a324a2754123c294176a38af4952109b13a4bc9097206926cc086b0e21e45795311620446971454116928992868f99208b55cb687b1962a4519491430c932c2464da4a1dce908b47c575691864bc5d458a620652ec5892f18e2bc5c88960c32e4d48b97325ea49a930a584588c33350f05495622c529d214a4486f3222d61bd832ea2ba6a87122e2e49288d2ec0a50e24dc31889282749762646b11e152648a099615e3c82ec6321c504379172741351ccaf25414aa08b913a6141dd254841cc8b941137324a48890ab2543a9511aa4942eca51321ecbf0990b0a8e534265370f614a9a92f2fc2244d95e2742643889d08b2a4ab0a91f44084d9960fa5d852a4a5184e89b30cd7)
(br 145
(br 93
(k 8 26 0x9d0ea2d6658a09064e94326e4d432ca3077494a783688b30c2c4891472fce90a313a194928892623e8a288b18645ca89351964088d13632ca093a13c3885d26e1ac2749324a0ba4495d12528c8f8bf22e64820c53d732864dc1549326a4bc358c910e7489b102574585250fa45cb309b2a21548b87d23e24c5f8b31d226a19cb12425c82c43593621c9783793a30caf09b1253a41854122a22c328bf0da2bc1c8cb11247c85037a9e1f426c893541625188116426c588a333432c3b8379662045c9271590e20925883b93a1162424e992116808598e95e48317908b2c5170771842049787f09b22c890ad966638af29425e0dab9a826145c8891432ba4d8a097e07e14159c9795b26e209432e657498ad615d455750b32bc4b51f05789d8fa4d8b324e2764dd6f2b613656c8b1412fc8fa9e2ba2fc5797545ca9)
(k 9 28 0x14d73585352b221c9694329a484a794549c979310952fc404772a456d7d17326c2e48324a24e3a9712a21ac22a2ae5845389b28280ab220c5c95513a0f2338ad90e29e908908ea07926c4e92128225443a5e5781155549d2e20f4275273a4278732625742e8d50ae9aa3c8a515211504c1f8af126154ae8a509e1f4c08b908d5845499224e2864d90e09d26c4942d9929783788b484c70178a62c29f94708e20c4ed0f11e4bc0daad98b27615d22a648470c61bc3393f2a2598459065bd4f0951923a4318410da204b58a913231cb9ace0b322a2a4b18470e2254379010b220cb793f0aa8ea20c4153c879670ac31d4309391e9b8598624b694125a544548928a22155b18719c23d0127664c61d3f2dea797b14f15e448a7a6e2d8404b3282334878831922bc538b79275846b06496b14f24e1696722cbc87d11e1922544b2a215c1272548b354528732de494bf08910e4544084a8bf25a1b4a69452b24c44088322a4c88d13a1925985988b29413a5794e1161846693f0c650c398b3099454b104c8ea12c4388d2b22941321c441a826480d31c4fca389d16229ce91152a42c6b988b0bf1474554f102066638189152bc2fc5794e27e5995b13529a4c4a0a6e14a2bc638811663a430aa280866853962192b68b59d2152638574b15e50f26ca304fc9b14e43ccd0992142c4ad91f22c468830ee136638b314f2743484bc4d98e4fc8797213257845a02618454790150a0a6a808652a44382c9061d44089301a5152a4438753241e45f881106234d5058a8e26c598752542a4850c90ae404b788505749c37957106528a093f19249c9d0bf880a4e45a2e07726255cc09510564595d15726c369750d65e41dc4d9472a228ce91022ba4182f0a61944988543c43d250ba8c91662544e9461643c8852ae09b2a50f29c09b28cb130ccb))
(k 9 31 0x10124e30cb195510a658af14660cb794d28e2649885309b4bc4bc4d9312eca886185317349d2512f2c229d2d2420c92922648b8ca8f849cb12a25bc478cd12a29c5993f15e28c4ca9e04a9366191f24e12a30c6515b584808532a23d847d731d22e44d8a92ac12551c61a4e5f88925a4d55935235c348c912a2b6454a29671e4225011721367481629aa2e45415b5ace90b305f2c42d9529385d99216145c7912731c4a8af19a45822d0f5c45854d09389545c66a9208b514a491518e23c66aba136166cb86115b404c28acae697896a9e25aa8822cbb4c490822a4bc9a9762c6c39832861e559172534a4845aa229e4495f12f5cc2cd270bb48420d0f27e8f80e68795247ca70a48c91d25d8cd14e2bc2245992d1ae1592ecd48ca23cc298149c525712c24c411293a424fd25011422cb35ccb193f13a1e437a4e4b447971059916254a182f2924d49288913a23cb6ac226c4b4a729e544579312425186b892a3e2ba6596116626c5395626443c3a45398926228c978b324a588cd2c20a62bc4e8cd49ca892113f2c649c878ab19a29d1f0e919414e668c71dcc34ec4d40772cd6f18e614809532e61012ed5d22a5ecab8928cd49c90a7624ca68ab2f253c9895128e29c4c93f08928c3fa6e0b11126eca79610c94b4c797d2ec6393512a2fcb989327e30d41)))))
(br 133
(br 93
(br 143
(k 8 25 0x4ec55d372d649c2d6a69371042864ec9391b2c65c58b4944ec4ec69b165e493a4229a54492a9e18b1595145fa4a274939012d21bc618b3116b9892a4622e30c928975545348b8c32e2344589550e92e40ca2c40fc8b5645649708d27c184beae212e65a4a28a195690a69028082a555484668494971d40aa689aaba8b19230f62748b8c327622e9792112f50c50d030a52cc2748f019aa8aaea289d2865590615954cb19671165c4b59431432ea3449bb4254450cac9061a2808a298696aae40afe624db9792c646c978a8a5a22c428cb11e595590ca53c8ba8a152b48d7048cab1a25cae210a808152aca4a7489d89290a908b88aa25a6a8549661d4494a19452ca2044f9372d23546b90125c28a8b96b24225a5cd65274668404aca8a648da0ac96b54cab89d1aa45d2d15950c7497d1214ec495793524bc618b4a9e4dd49)
(br 129
(k 7 24 0x17231c968688b11f4ac8d32865a4a08814bca496d1065ac208db0438db1126a4aa91e1d44098727450c9394627c668a553c0de484a0a9e2825c4cd9552c25754925a13c2a4b112f5fc9d94319a28c4f9662824c4969670db49cd70a799a29e5489f0b392120caba86648a78b1146618cb)
(br 101
(k 7 18 0xbeac2a487d49caa8b12d25ac35d4522648ca89430de2ba5242c559192154b5a6e162294309012e2484b4931286544a49570a935c91a5a24e2a49d0c18d746cb596328659c8988d8da48c968835042c4b797b1374b459c9296128289889a4e106ab88da8652517)
(br 59
(k 8 25 0x16925a2c609b10225d2d0caa82ae8fa4844184b51311e204bb9212aa68ab246c0faaca62242a6835c615144ecb31730cdae6a897b07312d44cd122a336a289d8dda36ae8ba8c624a504d31135541669689da4a2a2ae915226c9a6e0b2aba9b959262354ba95128a5dcbd8832ce58c9092552422abdaa613e4b4c31162a62a6668b18529ae20cbf1b617e2746b89b0b659c4b8969065252f18625a152324d29851aa9d8b7a4a54c5c97d12d4dc80896aaa89a2e28a2361b698925524978c322a20c5cca4ac62369d89d92f1922cd8713b44c4c57b12f4854f0a2a8291840492a5e3253753cdd96622cd98929065dd732f659c2d9210b313708f1165996708b36c1e84353c3a497874aea574575671164d843af6918a284da5eb1859b2617328259a5a24a558970830de25c52841ae66b8494b39ae574c594f4ec24a9b92154c4ec9192d24a29e5c8cd1062acd30b345d57)
(k 9 29 0xa48419490aa4e875162354594524d524a2743e9521a220c648b22ca5c8db16118b5142a42fcaa97318e5b52f125604249692eeac8bfaa624aae91529e106ab84ed132e65eca99451a62fc6b94f2ba404bc9152829b82e4a08bf0b29691329ea894d08f1532e4548db10658ca79694c435c9b8c9a4aa4892a422d8a0a461865245c86d98ea1807b55537292294919631254ec5255710635c36c8b04d45c61a5a534c591329e93a861d4379ae4592f08e24e4bca78be24e22c7b1411fc438b99361b62943886525c9686b95628c4bcc703194a9b8114a8aca4b51308305335c5904b8db2949f09691314621cb88c31bc3a91e2926a86d08f1d230c3792d09a1946a8390b2408418db3441363091a12e224bf07313648435c3a5370ce2996309b50c91835dbb1bc1f5a122e10e26cd10631464485185d22e62c2b11724249c379232c6224aea262021024d9230ca4b44491722636855c5307d26c44d2729e1941bc5f11645c410ac84d14c6346318b092449150ab5946889b8de24e5188ba2648cbf2a43a4a193714a20c4dcd708b2fc2fc20cd71bc26d2f08f29e1b47d0a90824e84192f17e274d10271274951309b1d249cc3043a6e6388d9571a622c4b9131132944e91545c17e9393712e44c97881116559720c714c2286f1166844188133485)))))
(br 128
(k 9 26 0x5546a92d14a5245586117e3442fcc90cb5141a22da6e17e3546d0bf14a2a8950d114a4289896647c3b8890ca4dc4d8ab1274ec47cbf2549698516918f554851022aa65858c9397e4bc439572a61cc818351662056509b22664850cc92a640c5983292d5ac5ac9d96232c194350bf214a68815142ac4588117e4b4979131924b8378cb25e5acbe9032762c4648b328c46c969232d621cbe94f27615346c9711b45c938d0962192ab88b12d47c23d0307493107d5047710e584458951622fc8991f14649cb311b29245c9892323e49ccb294a9097a8648c14e97a5a14a51825a558494bd030775ccad855a3e14a8988710312d3244591f12f2624b4a495d28245d73146092689612cc6180f25993245c4589724e214558890d229c989aa13614a8f88f2261121a4a713e206598590f24a88992325a59c59c968891a2518a492a246818899272cc46d7d06945c2551f2a4c71312aa0f25a474941534b288f8452b2a289da9212a8b92d34c47c47ca511628228a8b94310634c5194f4ec1946911f5d4b091324e30cae83a4aca3e4a8550b11d42e69391f1865643aa0622e55c9391f5542cc9d8592262ad5114f0a7295230c71622fc52a6215f1b620c9194e4c49d955214cd)
(br 107
(k 8 25 0x7553d2727644c9b92f09e1cc4851b2cc4385c8e922c46d1714f23c21c3294e25a6d88b9961d22064ca82236558a786530c2065989892d2769388722625ca086908730d6105296632c9b1120e922c46c939492acc90730c38b9a8221c5f96647cb48b9a8a2ca96890a628d82e4731669b85049892d12e8d8bf29e224348850b65149d9635bc2ac08514c8b13e25c8a9372fc538730408e9194b312a22e2bab9996153514c913b4852712726229a514a497911223d5913b4844389da8232c8f92d40c0671dc8f96658d2f0ab0ab1ccb98a2966236969310c6564b39370b34bc9b09944ca9)
(br 100
(k 9 33 0x1a25387f12e1f44495328a5fca48532b6559612e65ac3d9431273a48b94f0e94dc3a49b12723c25c8187f0fa594cb0a544c22e5c8cb26e4b4978811a25851b0f236c50c9f840840cb34bc8f88a97e1e44e86d5640d64fc8f9a113a6343cab23298126e2944952d09d51450ca79250d61f44e9b525a196aa8a526e514b28bf5044fc5046526e49c928a50d247d7915b24a4851b12d065a2e25d1b2ae2a658d271655648189d12548455d5506714a4842e86aa481e54524ab0825c52a7e899521d44b422468a4e24e8194313627e5389388d14a54826c2a5254b52f0bf1962d85fa3615225a5f92e0bf1d4919450a95048a8a513a9b82a4a717ea79462ae282818a0a464dc9388a9035a449c8da4a2fc5651f0a5484348494a2952b08893343165193728611a688650fa48cab8710d6294b987f0548ba58c448a503c8cd2a46d853264388969464d851a261524f89f839a6e27e4b5131254842744c94e25aa1817ca2a5a4548dad214e9383dac224ea48a32ac1dc3492d24228c3d91323c2861dca70974b48b8992e64583589711644ca18790d25c84793f0754b4b091b2421e4668a3116598b58938a90a92cc4bab25c4a4a3e1321746684c9661e4224a31455844bc919412860dcdb40cc7)
(br 99
(k 6 15 0x18629d5915934c458a303994e1c48994a2e41865584b5cc40cdb0b90a7195711131b64d8548b914e40c8faaa0962a4519572862acd109b254991dc6a96124e539130822c25986523e242544890995cc16ca515534475)
(br 79
(k 9 25 0x1021e8772921a4d324e1544289399640c254c305928c1788913625a5f97d01c9322cc5899a13a2a24c9a20394948185889654822889877454b90cc9212a2b58b91523444d86695616665aae0cd08b1944b22a0fe6590314d17e5586988a17e428550ea0964a840ccd0fe44c5593217e6185f94322a55c558733444686184a8450f22a44593b29a258751124e86191329e2fca30818965c84e9250bf2a416cb90bf29c2c51705b334124850ee52830cab1722a432ca311629469902b184b465a4e5cc698698ee5244285297e1624b9b61323a49282f12a23e13a3342692d0f21d48bab25888504b25c14c8b0b128c14ccb09d12e5bc274d330c1e44c8692fa32c4b859116234651361625f89688529232c599b625e688b95c413ac998714614e8a84e90a162b78ac9720b61a6428cb2948f88a885186458658d324a21434cc32041564595213219c519650fe6684b53f30e5cccb86186997e5393b19630e344cb8a947d6303391f0d223ca49a627442869a5a4545488319650d5708f9622cc3f85fa5a116618b915232d1715736c34c909692be4b4b09731962ae548a340d7f)
(k 8 27 0x59a464ec2ae4ca065449397323e2b29692515948426459ad2166484790b31d2b0874a9225a5f8588990994b4d506912a1dc504cd1b65248185510a354890690b2214b98bf09693a5cca493705e354819666584c9a25887910e2344092f2ba12f29d0312a25a494a48e9242504a19165bc485270b92644b4db12d35413a25503292494a192d28235474966162132224773342e41cca7166264b798624e214969462062c46988558413a2e4b30a32c4618693442c49b1031466582252710a28cab0a328a524a197b2fc47c4c8d116236cb085ca9e1624389509d14e618a78410ca5a4688990c349ca488519c5254311f112104328810da5cc4289533445c7f2261b62c4bf09d2ac4d829c8508b16ca79460a747ca793109d4bc29c9912a14e529731865bc3f9131362fc7709396265ac6418a9)))))))
(br 129
(br 145
(br 143
(k 7 20 0x4fc2557529e16b22c4d55b15632c2aa6a9a226a54d450cb30c30c4d4b12ec2c4d317329e4a86198e2eca926a274528953165ec4c8a71672ac8a9450f297ab215b21c639670d22ac6494725e668a680fa96ab24fc564a72f23354716b2aa8a9455b410e9a8a72b655ca996728ac085d4b19510a74b454cd1565710d128e23cb58c32ae176438a3a5e2aa548a398e27eb692d12d2b254c348c92cec08449a633501)
(k 9 31 0xa90b796216c56d1b25ea3963046334aa8668a91462543b95522c2e43b98602f28c4c8ea34c2e4588ba9152a4978830ca13a688cd2ec0c60ce4593f26a49cab96224c6392f19a146618d30a31d4aa8a61552744189908d162519b62be58c808d30ea528504438b114617c579b630d4d22a634c18870e630cba9210eac59970ab0ec5055106895e334548a31ac4053f0c5afe23c3588325a4589fad628e5bcba97b25a544b58c3584c0868a6225a61c908c32825ac41a7627e22d5716f1014ed2713f1555ad0f05c88791213241861234264b10ea1a25d5310a3a623b8589315441152d26a32aa08c356c18e4692d0ab9b697846a8a28ab58ad9864549a94119462428caf10a23c4e9470b119a1212a2c493131c57a7611e11ea38af08d28d5b1a64bc147334b10b12944e82c4532bcb18578638a664851853214ad86686698e274831020ee20c5182999a2bc40887264db0d691a4bc699720a31622bc0aaac8af1653b17261a9e5381e49d14a31c4a8235ab2b65485d97246c2ecdb0b930d7313b26a4849897928a11a2a42745496228c4a8990ea33420c790a946c22a10eda979504c905d96293a9e1623555f0b1404404c30a6a020ea404bb10e49cb786b15629d2f1610c953c5ca7e0b92b2634bc93527e26448453ac632496a9e4bc619012bebf96616b1a25882f24e96214e344528a993a5783b88f26a21446895354790d22ac2bcbb12108b2ec5882b94e26a254a989aaf22ecaf2a415258868834ac25799710162c6d85705495e5385f10621caba8213f21c21d6713f1e49a95f2ae11a93846aea15c2346905792751c459b6282908a286943cc90b130ccb))
(br 151
(br 104
(k 9 27 0x31c57859c3b9721724e85f2ec2247b0bb1642ac588bb40444c491214ec23c7521e0b928e2c490ab22b25d825b460f6478aa94510a16cb291513228cc593b53c468a384e28e2bc5d20c0725593b29c47c2ed65099404b30632260ee2bca785f10e5d87b14764c2493b12d43c594a3a8629c16cb3065404a910114708d174c71620964e8750a727e878438b1172174390b2a1e554b196f2421ac4553b2d21243aa861462266395247c504505550ce40420cab0fe21c468b115259828e989722a4ac8b31465dad658cb494f4544495930a5b48791b1150928f8a305a574aa8b79011542022345ca8a5b4c28a313a0f28a88a2aa9087d0554b4d68242aa94e5b4b887d152264808651740f68fa9a2422ec275151d40bb156b1851a7e43c93879172b292d44cc950c8a94d2825fc909312d253c648830e213a5d95f21e2343e9730be1dc4487f0c92ac28264a261562c4428af21e17ca30a7962514aa8852ae1542f8a70d2479b608d2ec9889d1152e481)
(br 167
(k 9 22 0x4840ee8a92d18d22a9d9925fc2e45993b55413aa0af6242c584556b5e418e2bd4158c11a4ec9a8d520c162538c9152b588114a62d0128e06692731cac94e14429d6520216252420c808c90daa3a5a75caf97315e6d89a841a865d82cc992d618c4a8890ee25c589011762bc5c8db46c1ec8086488308daca59a822d25d8a0a8e1766d8b944c5545c96322a69844844c332a46a8988752c449c9698e176669791ec528710ce5ec3c899292648ac9135ac2c46941c9b65382c4a3ab2524b9163176598a4aba202c582ea96ab25c4989494ec404aaaae162176274b195262cb584194e2c62a4b30aa34c13aaa9721e5150b30b136c36d4708e34caf96b0b332498859a2a8d8fa17625c418a9ab2454a284baaa60c318af2be36a5cc4a9632ce11c5889715e404274832363d8c389729c2925d9a610690a3e2761764c4b92d21723d89da9228c6a8cd15e2543484053b26429d8b1491722ecc58af1a657d1b1552ccc3)
(k 9 25 0x1670a912e29c3f88d292558850a62ec44d5d10e2e44b4af2fe2544782d65756521ecb8bb0a75048d8aa96b11e58c5da422c6bc9830ab286a38a088f1b61ac5591b17680816ca7242bf8ae8638bb32a50c3a8951321766a84c9624d4aaa8289912027c648b39690cd97264ab17648469a3e0af47c5a51311e2e4c31870c32acb30a72aa0ee2d2648cd1622e48a8a9082b395f286224322a1a6a2b289851559276534bc9472ce5ac5c8af2d255c5387919a6544187b29a30c6d8ee22a2a46a94d214a193508aaa9322d6968c3aba0a71b620ca1a8e2ec5994d27657d216142cc8a84b4aa99213f2ba3091234caf8b30d228c6a84499a2545882cc334b38ee3e8a307b224a3952236a48af8bb2361b63694923c57a820a628e25d4150c089897274588c72ae52461166a090608f2ec598ac8a92922cc7d0d2176668950898fa20cb39150e250cc928a2bc6523e0a48f649cb307746c89841827420cc744c4f8951dc17cb30d603a589562364790f1722363243f88517227c2ccc728e43c898a607d1728992e25a25cb58490f2254a99872f65a44f96f36c2b2899120558a55047718e47ca488923666849cab0d623c59a8619a14d5d14716646caf1130a6519320cd2ac588af1462742986b17609544c690ab23c2644905311f2ecb929221e2ed7b30d73)))
(br 154
(br 167
(k 8 30 0xbb16d7b1dca9941202bb96f30612ecb85d98e23cd38bd90e0f6b58a8ab68988b0aca769f85049718e5fca30b08c961c6994e2024ecb12c607b28cd70c92266d94928e96822d5b0c31623d8bb1b628e968b90a35642e4564d73242e461a262de54ca3aaa11636c5897b176c08ad86b97630c28caf16b29d010c32e62e4ab95914635c6d8a74c45acad8bb2f22c49880b2de59a4e031c7b32452899282969472c64fcab8b950c27c6396319217680880a8662caf94711635c538615594ec2a5610ccafa5653116328e2bc699452dea08bf8c92b250422c972a658c699134fd150ad9431862e2b58a8afa4597b0952e23d83da262b2968acaaa15944c5652d2aa174528d32fa30cbb055d512d6224669275ccc199f1524b429d472c42c429cd314a326578c72921522bc9509530c44cc94051f)
(k 9 31 0x1635cc878dc91229c26547302bc95525a2b649c14d5cc878db2de29c8a93f26457c938cd32643d852a6554c0af22aa9d8ada5a55d590652260ca2bc538ab32e55c658d31768fa0225a5542f058ab2a182ac2e48f94e50c895241ae8d82ac6155f264a995728e2a229c8906baa2514b188f2ae51d5b23616244c69957404a48bb47c9693b05ccab6acc59bf21e5ec5d8db1ae54cd89551964ecab95b25acb8ee2fe2aa15e8f8af8ee29c1788928e46d79286112c09696541154fca39322d29391b27632ca19574c430eb19472fe1968a8bba8622a3b8892ae6b49dac210408325a1068a8ee5893b27e49c4a8c70cd2246a82294a18e36c6510e24c324334b12a45cd4309d2e420d5b173152254b300be8fae63355911f25ca3b0a12a1ecd7089226518548a319a31c5c8450895541ed5b0892c443c7704bab22c51f0db5240f2b0a625385889397314c6991514750c49d570b143c49ca98ca0f66b84a8b13542cc649471568d8588971ae32c559691921e44389514e5251f17209728e644bb99f19a8f94926221e228a3a364ec6a8d71b627e658ee1622e68f8d71561e45c8a727c2ec668d714634c538c917244916b58a92c45d95f2d6644c59812f66e4439532f231cb4862ca932cb7864a8629c599591ae0b1ae6a3a6256c2655711209917634c5998b2e257ca8a2635c50cd48cd32435d730cd55c2c2899b68d8a3a9213f56c58459ae660ca99511b6524a1a5a555410b10ee07513e6684a95e29c878a31ae4c835c992042c422a5d8811dc208871a65c831899274113274991941dc668a713a32c51a92584c3))
(br 143
(k 0 0 0x0)
(br 157
(k 9 32 0x2b22c44f8db312604a72d6162809512821aeb085cabe2c259851a2617261943080aaa544115852b630e162ad9470c23445c8a95d4564a75647b14c699832ea59c224b12c21b435c638c328e3285888528e28cbb089114274db025c7b1d4c90b140410ab0b4ab28c4859ab26a8b284b99262458943504162baa62a7a5a454ae851c6b8ba95d08d2e54f454b196114abe95729a2262c2152a0a9e5c4b18a79922626384caa25142a547064a9eab84b5132824fd5f14750c2ecb946c1721c556c0a585564c18a90751aab78c953ccd9a52621aeae99129a17529d7d14f0418c335aa79b114e704d496d564989914543542751529e29c598c93445f4b5991262574adaae1152a5414845f490851d1b2ea59cbb95b1060d54855f27e2e54f11b4c4a18a728a5554908983d89f1aa1622bc9889d18e584a328eac9a9106624176519ae192a18db4b46243b8d74542e4c305ca2aae94d292878649590d731a2c44f8bb2c660cb79470a743cabad66a420c8f2be2b659856d5950cbe85856b53435caa943574514ac858545312aa9a9404584c3183085344a68a68ca62d8703094e35c5d8a911e31c5c98316630d4918548527)
(k 8 30 0xa74fc355632b6b281651357c4998331e0a54fcc916329ca4b2621c294a7b1236d2d12a5f453d1502258965cb58b192d5ccb295129ea395d0771135cc35d4f2a2575530b1a623559d1650274c915262c579761b6538b11663354f0c5a9e4a9510a935458d592ba5254329a2ce2c4bc959192254a695119aa289f86b9472a5570808db166a78b12de5244495f3062546553f1736448a859aae202668d546c286b38d528a454264831766444b5592361126d88d0752265888daae324d12aa05913a22a548d714a36d4f30633eb78b78d25445548929219553ca49512be8d8a795111504e9a254a86286ad854af22542b2a189d5546b847855aaa14a899125243544494946d4748444c56464a7e50cc497929a5a44697d2a665427e6ba2a51c6685492a55c2a4d529255561))))))
(br 135
(br 139
(k 9 32 0x5784f87b2ae49cc99831ec4f9471622345d8e915263c6493732c4a8969ae1b62ec9192615eb184b5631722a4c69672ae978a70cb30c5f8adaa62469f89b85f976a18a2861a8e192918c094358ca996f49418636d4525e2ce93af213724c32d43376324b19790cb48cbb92f4d559236097a6e58cad89532650d1b2ce29c418578429d21845d89d89312a549962e64ed530bb2866182a65489511a2e49789797660461a36224c692d2fc5cc2ae59c529a91961968d95e1847318e20c498bf1766da922ba3345898109b8f20ee3089bae6644575811496a45c8d52ae554dd98330a0ee595351069d836d6546c46d8d2f230aa98214a52fc26c419852de36c618cd0a52fc6a89517259c9aad214950d7124669827463caf12532cab85b1261962ea4da761764957f12359c3b8a18bf12332c64899186a2869a7e0a950c5c8a19363245f8bdac616cbc8774d449cb993536c554d75651503889550cb797922a4fc4986594712655d230975fc639632a62865d85cca197b2d6918d52ee5fc499652c654c9d96f5542ecbf14559c54cd714930c524d3050c9532ca3975236224b18d30b159c46cbf1591626d9790b12b22b2b7a461aa6b8c91869a836ca1969123324bc8d714320ca49a12caa296312646c6a95327e24e74ab613b07912e4d4ab88132c8d89f27eb986d92658c14a514aa8d532ca92a615b32d232fe2a6648c709b2ecb38a718634c5fa5a15948c9f89726a58c6d8c712630c6997f2a628e5f9671ae325255844dc46cdb066a362a45da9259cab84dcaf2b659cc19574bc2ed5311b0852a42a9592fc1a26daaa2e68a88b106292618a70a49869384ecb12aa658a28cb4fc13e6696110220cab8852b2354d30b1152264a98c348c50c528cb1b6254bb8d51861a6cc8b1a46264a48c925e2fc4fd794d501)
(br 145
(br 152
(k 8 23 0x1626892725a354498bf14a4946188b10a0f21844593b2865e4ab9320b1624ab89d69428ca1945574564490a2a4e51cd2853932578ae9a62e62c45f99a2ec2fc55d6d12728634492ab22b6ae8ac99a2eca68688d55e45bd3503d5159906a88d0c26586aa764d4a28538b10f42c5430b125a5f84a93640435445901136348c4b1a15e9789d2a4264ac93b3321962b29d8932ae2dca18d517e2956f07934c5daa227613221c9385f1025fc5b8931521525faae59c344c709d4b42944daa20ee34caf0bf13a2a4978d129cb9)
(br 128
(k 7 27 0x518af176176a699b19a6c47484c9521323a4b6b460cc2285719251c2642c4ac94e55c939475e4348bab1213b6242c5874b450d9513f1324d4a3aa626a4fcbc8a910a1a4b885acb14ecc4947454112ac93f10a14ca3869332624cd95b1922aea992d3443544ec995442a44a8d514d2bc5f9272aa27ebc8d12342b29f955276344668449623255d04c8a75c4a68af1575e52f0990bf344968248692c4c3)
(k 9 29 0x16332c9d98d1260a722cb10cea8e5152d0a91763b8991271a2638db1455e42352556ca98b997e30c49453a5e55cae8ad8cb5b4534abace4fc51cbca264d45546a8c318e5eca986a93559c49d132da56c4d465a9a18956cb6a7612d2fcb99132b697ade13b66c978d5186634b98a3a9aa185894513a5d4a68a712a24c494658950f259cbd94d234638d515b34c89899186334334b5ac60cd5153b0d12d630ca2a7e8f8578caa3e29c3b8a9af22d6aa94709914ea284d83289b29c618d51b6658518cb2fcae82c45fa8a30c28d530af4bc6da4a8a81b41ac772c42c45b9161466a8a990a32c2c43b8a72fc26cab94710a264b993f5e43544d9732365e49f93525a2dcc70a72741365c8bf30c0a329c898cb5bc1ccb116e55c8f88b17e1845c9a21a646c6d8cb186254af13b0cca9aa1aba1722a6689131a61dc6d95705932c2c4e90b12dc5f84e8b931c50c2fcb9355151431432941fca2a8e32ca6858a76196ae896b1e1a22345193b22632c9d16723e44c9d9550b29a88f9aa11a4d5790b930cbb54450c534ac962254ca9892aa5d4bc889a7e55c4945f96b0589465384592511a6542688534255411a5393a65853afe336a197106594e50c9dadea28549251456252d1436b45345353b27e6a858a6a13b0b132cdd9672264694315e174be87535a3545152d27e28a9a9a254c13aac82fe644b10d259ccb12654832d252d65c4ce8952b2899352a6152a19811453a42a4d54544b43a53b27e5e41e53528614e40aa230d61)))
(br 151
(k 9 29 0x59429d4313b0a35951b2645c8bb1a62fcaa9670d350c9a95309530c1726193a0d7574a1b1a2f64d414d6529c4d430ca9aca2ec939770fabca9260c0bb50cb59375248da8e11b2da4ed490db2d25dc9d92d30a58d655c434d2522a0d35242ed3b0ee5c4ca93730aad896a2634417656c9a93665cc6979106454a386327e5ec4c96724a0af34c2645c9862d69288931a2d6ad8619a22ca9a8c929a176a3a860318534dcb588326c5286b1a61f4638ad93b29a5fc6989d2dc2d8bb36c2a62a6ae95b3269b9471374944191514e3b8494d30f250cbf0db16b2645f9251862a4d709a8aa9375945ac2a4d13629d8b5ab62caca84da7e9694331a5e44ed1524a574a394d44d590a32b613226e5b94513e28cdb10659c6b858a262e4a186d97634c26cc314949426ca713b60c4ec4e9791466880faac9632ae29d3b28636c349991a265429d892e25e4b39372d24d4a2a2a292a386989d9b62a48d95e292214bf4c446c5f8b11372bc449872ce0e63b88d9a225a2c513131152324a294d29256c39a760d52649d8a515e41854a860af28cc319a2d23a44288d13b2a4a49761323245293b1765acd714329d01)
(br 157
(k 9 30 0x988c344c3a42b22a51531298936224595492aa186c288aa6a09b44d2d0224bb5cd272fe56c9396332630cab953376614c19552b65c48095957428d372624d449844a261368a92d35c2dc46c544a526cc28c922a1d2939350824b44e99647c18634d872ba52493829a3e5384dc899591f4c996310613144c99159454a28b991654cbf88d9ae614aa95b25a4d48f8ee034c7929d591124b48d8bb1b63a4648992262a4650938c35146a86186b912274a889b2aaa6852a2629cb29312b24d496ac22262e4224bb1a6262ae9850af95280845ac225460ccb0d329c11b26cb930c29cc91311326686493126e56c659b628624c4488314a26cae8939461526384c972116698b08d329c6688a95d1ae324639b61968f834c6d9165d85d8b930d591890ac95122c548b94b4638db2de334518539a6116a69470bb47c898549321b69b8c4aba23e8a971236748618db28a4d49888326e50c658d314ea4ad61132e40852742e4bb44c30caf5445388a9462a42a5611454044d44d4a3324226548b09622bc4e9432e25d4618832a2658b8861196604a888936c2a41ccb111a2642dd1311315e1d4c917231c4dc4b95309d28c459472a25ac359452ae20c4d97622661846a860755d53113f22626a6188b47c2bd5d564d1)
(k 8 21 0x264b58b14b5430d349430d4732a344bc8a88ba8cb322928a8aca2c6669691861630ee5f99123e654c58b13064c8a3951151604d111f1326aa361a616265a021361a62ec5952515258447c3c9a228c494cd32626d4325a5bd590d71613444c9255dc2ee32d6f27e34c57947202564a4a620a72a4698bb3522e46885793255c2d8618b924c649790ee8a85789d1ae2542652d1a62c4b088b0a98ee2bca3a361a65f85d8d724c418b094932c989b625a938224bb1622a4345652a2ac91f2aa5c4a19014b4528950c316b28c669012642d65f8b717226c5488d98e334274bb24c2648f86392646c668ee2a23065da4a1520bb60ca89a22548aac219a2c4db0d10a3a4a4fca92aa53452868aa25a46a8c312a6585d8cb23649c9b9431623443c82c5472a53111f34d13)))))
(br 109
(br 137
(k 8 30 0x4ca2a9b8790ce56c6b85da8e0112664852ec59a365646682151b2644bc74899574688c9504aa96f16f4d41263351b4556505951b504928c917e348b48cd30e584a197b17e57c598d719253d1b2c63456513a34c4a9552cec788da620b7274668c96045892124617650410aa689b13e4c4aa89726a4547d15d494224690612ccba89299229e3c83e8c913e4c49a9210de454aa8b724a6385892a2821d25843a95f28e8d93a16224a5299a13a324d10ab236324994ec2c45d95545c5652701949d49ca09711ae46c504c91272c4928bf14f09d92f1849d163494939610a22048b8bf14a13a18492917324bb14129e808204bb1664944d8bf15627c564a89372820e63e8a50b25890134c46c5d9a29682ccd1135504cb)
(br 141
(k 9 31 0x22454c7b1dc514870852ac3a4751162766881148f4b4a18510e20ea408931924e84e91a5d82ecd12bc2463ba022542ac5f0d612a23ccd08f0fa1848b94711e51448d2f29e24c772a61fc698a3053274459121243c85792a1766689b8ea19c6494329415e529172925745d927022eab9375cca795e24a4541f84d0de1ec5188f2ec1e56103a95e688468fa146409920753a49d0af07d1dcd312a1261dc5d99a5986992317606b4dc7708f14a45c9288b0d2264a998d2e2b98a31660eec58579a219cb704e8479765e54f24e2bc23c28274a021d22d83d09716423c750771a42bd470771e45183b9662a296a6e0950ea9b93219ca196203c8850e2578612943e8939012cc4a8770d215e4e8b709d3442c2a38792c4cb03995d146454b311e0c92761fc47ae615e9b91213b4dd850b31792bc770c909d2cc7d06f5842cd250579532ac8b12d1532bc93a9e0772642c88129e574928af09d22c348952dc0ee53c2d8792ccc18a4ae61fc4488f10a574529471168b84784e91605285d24208c359632ac4087511e1eca78ee4483315e1bc1dd2511a2a6249170e92cc2c97614625e5792e16632c294429562bc8b86f11e25c4a8c66b80c20c242864a2e124bb2942d85da5a23c3d85d8c925c3785296608f2ec4496211a458d11961a43c8b712a264bf)
(k 9 24 0x1571061762bd2d096ac65aca394116e32c49a6e15720d2f14524aae8968fe06920c8b16325a2385259b0a66bc6b85796632d2705ed2f26a51c32c4da5a2ba9b95e23c5289793718e5b832c6b95e458835cc1552da578cd2fe62c478b730229d5726e53ca29471062ec938c725c5ec49d4725e34ca094508520c5f81064490a23cbb1634dc0c2928d122a274930bb94122a1acaf057a4a5255717e22ab98b9a5e64815e648d114a61c59a6e23c418971a62ecb094f11655d011410b9ac634caa9492f64dc455812bc2bd9314a23c418579665145f8579769a8494971a25cc5893712620c5f8b332d430a28595645cc4914531c4b8648d234c35c891554d4322249554043625889d2ae624e90648929692715d52435c124bb2e2254589632aa4056130e56cb796249c5649d2c21a46b9a916613a20ce90e94543a571135404514929352e61649694a2ba49d490893442c64b5372ea584408892925145995711549c9a8a53258117d26ea38b08b18578e622c4b8d31350974b527155454ae9572faac8b09d23c8a79570bb3243c8e91164549a85d92e34c22d012e64b4938d116230a760aaab211e5d96224a28a9d84c89b95e32c938852e653cabab21a67485da5ac48b094324ab88a295926ebc8aa8bb4d42bc9a8bb112214638a511a8085e55711e2241121244a95e808690a72742bc5910a4b4c08638ce26e23cbb15717e2cc830bb0bb3246115932c454d350523)))
(br 169
(k 7 25 0x1528b89529a4c49a8a314105497b2025fa2e5d9211134bc2825d9171922acb19612be53d3b09b1a451a8245c504bf13b46c9b96b0a34bc5c8b30fe26cc9a7e26a08f2a5172769389795e0e94ecb989394744c555352d6236545410bb26ccb0b9a0220cb2947126459ae22649cb893b29a32c8a8af116494a29512425251f1a20b90bf28c3b9ae5e444c9309947c2c8e91965244a8d115e2c4c319a55ca1923)
(br 97
(k 7 29 0x9d1510ac9a61dcbb15147c598ab1a69798f2d65f44695f29a575692362769093124e4fc4f9470b3264354a312a1a62548f901162348c719a05892e23c4088513e6991719a31c468b314649c4c9473a412e1dc5f88710223c4289f34c4a8651a2264668b217249a2632ca48af)
(br 163
(k 6 26 0x4849fa8257cb49a10da5d4b78a088d2de4dc909925745c8c29614ec1949913b2242acbf0b7a62b991f09345d130bb22e26c4a8991922dca29510f24b4bd8cb12e4188ba4e0bf28c5da5e29c458c98bb2b257957)
(k 9 37 0xa62ac77155334554ad8971564e88b92a28c638a516e2153b2c62765c8c584f8b30ab053274ad9212ba27c9892519a3b842a5e45d3b2ec2aa9d9631a42ec8a88515d16c349312ea58c8d81f4b122ec48612a212a669992f25a50108b96b26eb783496f0c29d95f2b650c27c5d8419592c4978a50c22ee4ec9f92318eada9e5c49093105290627c20d5b2e24fd410b11720da4dc429a324a684bb14a26a4945b1565c5510754052d0cb04fa2e9f9152ba1662929a92d2ee2ac51a364c49095128a25c2a425a6595122a484989351261fc8b98313216ead91b054996c5851af611b584b316158c46cbf44c418ada9222cb796b504594939352624b48a9450f25444a9668d88f13e484429672be2ac498a311b0a916e2cd1311b2749395902d952a4a7e25c27e494a93021e48a94928a1944492116e2cc4d88b2ba49cc914e2265c8830a958d3b05bc809692c6504ada2626ca2a2e5d845c9a9592a2514a48b35ccc2889a761265f88b91b24a5d85d51b26c4fd5b24e9b8939152ba14c4d9832ee5eca293f0454685355cc9b84eb062942946488b58c5059b3a4a2a3613ab389b8835642cc8d8f22ec4995e09bacaa09952d65549a8932c656cb395f24249d4d0274528753a42e97922a24aad8a292a49c3c9664d4c19672b224d4f096846c9daca6cc9893512e4b53f0a3324b787b1722365d89da4a25a9391744c2ec8329e0bb24a5152d29a53c9dac614d46ca78bb1465982a51b26c1522dcc191544cb78b329e2369d8aca4e20cbc8b913b26c25a5cd1324e5aca79764c49093a0730b6274b352422446c529763244195e29d2f35cab80ac8aaa6aa893f2b64b42c50115b48cb1a9e6994326e2f658d2f09d14a638a90b75a44b4b198b192254668a92f224c659432e256c639252028b84e92f46ca696b1932642652744c9094914e3451f)))))))))),
(br 139
(br 148
(br 121
(k 8 29 0x5faca4d4188490ba1b44d94334c478214db10223e699761e41d4699962cc2bcd70af30c116739921b659c9e9590ea2a8cc8ccaca2149c9a51943248d0a12542bca996d2ca324a516510a4f4af3424cc698db09527c36c691361f4618b739a2ec568a5b3aae9b5059284648a50a52caea827eb2939574999432b25f5ad023461595490b31b4564b497d19634c4698d3322eca49022ca2b46509f13d5956d33407f254578328c2618a115a2cc9593d29629c2bcbd96b2564f4a593f27c2e89e9692ca15e4aca78bb16e4cd5d2921243099a11e25c15d3f0d72bca49350926045d97e09e9ae4f86b94e50c1e98117e6996a2c22c2a595b1b626aca98909556452d3d3325a4c686d10a5b49d)
(k 9 36 0xad34c578246a794325615e5087d05794253976176678569360ad58cac9a62cc0f6698ea1a6619b61b664811e568890ea6d91f25e2a8578db31a5b44f88f0d35942385923e1f4d28ca16536ccb0bb294564c288d9764f4b997d2ba34c9a89a9b60da618bf12f324d702da679355945f9b534a65440869b0a10a2bd4f3026d8c92ee1b6618599964cc4f95314a4b8c290f15a469b6204458930da5743086907a0b4228cf2e61345f85d06a1f4be93d1662dc618cb0aa1943a8308a50da27c34c4788b23e2cc811421b69c84089713e1b45999e568ab91a324cd06185095d0af4f5950ea4bc2e93536c448a517e35c950b494a14a8789535434cb48698bf16eb997d2b24d4958cd0618a1254c487b2da16eb28cb17635c448bf36c4aca189f2a65648f8bf1aa294850a7acaa58c90db33c1866d8d330a9198e17d0af14f30c58c61a9229eaf93d27e9a9b6234a989f312354ac92f2d26344296d14a4e8698ae8bea3628e5253309550c46d850bf4d49784fd1b15e56ca78c34f4d709d2729589311b27a58c428d313a4ac6697652c14e3f8952b69196a13552cab95b2ba0d65d87711e1fc4bc3f9234f4878a59261aa4f9592ce2465f92713d4fc274a705993d4ac4294f13e4fca18892bc4b85f8934cc4685d95a26a1362cc3b94923e184b51422e6978bf2a616a23ed28b317625d4b0bf15e9985d8a629c56c0f24a96a31c21cbb15e4bc7b08126a254254af13a15e3495a234b685d8978af30e5a88d594c30c31362fcd70ad03c88150c9f87710a25c4f8918c25a99e04ea7a9a8652ce13a52c873325645f8ad32c30c998bb1961d4c19692da54c9192f324e7))
(br 156
(k 9 32 0x2762ce0af53c22d675f45b93a13a5a9654d4275270e64f44cd2f0c335c3cc3448f54c2ed1f02bcc30574d4529532752b13308f36d0f06186d9a22dc9d48c35c9e9332964fc5692f06da862965649e96d24e3cd4f1364e8a540c13e2e66d95908a1d4d78ad0ee22a3cc9a9a22549d23e1744393d25e16a6b93f14a2dcb302d4a486d2ba296398a1176a993513529c53caf15a5bcc339c292554bc987256344488f34d45cc7935abe98931a5a4b685d90316e7049f9554541a4e7135664a38aaab24f49d1ae5945642ecd154c4fc578e73126349e9692da574ac88b0522ecc295a13a529962561350f6234c69892d2604db1353ccac96d1b54f4428d79552c61dc9f9472b24f434a2a26a818aaaa64e91f0ba35cd319e12b3cc9194924e2b47394f14a32c5d97e0874acb18b30cb15e2544596d27a26c8a94b25e4ec9191e36ccd09f0b34bcda88530253c296a799927a54d032ba27a4a8738a750ca38a7a4e43c50d5927e286918bd94716e2bc24652ab26589f92f11e2aa4fd4f27a2f68a853996614b28290149423a8538ba2144acb736c52c97a3e166678b18a72e630c8f95916e2ccd312f24e264c38d312a47c9e9ae04fce74f4b31366743f88f12a49ca791f10335c5650f19927e54c8f8d71ce9796a2561ce604ac94f12a5a90f1b632c5d97e0bb40cc28952fa33cb286b23e2fc9a92b17d2cc6594b34422a6d98913e49c978a529e54c5f91f16632cb299a6384ad5727e51ca494f12b2ec2fc910bba564fc4b94f54caa8b3a8633c2752313d1a432c918770fe25c998b716a5093b21e08b35c6392b246234c31a22544f49589f0a64bc3f8d127648c4a8c352c4f44bcc718651c3b88f11a2144a8cf0c359c4886195e14b4bc6392753c52c48d3d32c1641653d2944bcbb13d35d0305f9432922dc59ace4f44d54b34cd5)
(br 154
(k 9 32 0x18e4e8b317e22c698cc8bf063b326d94b064664ba8bf16a27c4aafa554488810db13a5dcaf32c6197336c4f90353cb19472be22ca70c34cc36d0f16739c50c50a5e12a4bcd50c72942b68199e163274f316734c27ea79431962fa5095b0c72cc2ccd552c1b6b18999e65b86a97ebc8c89023225a8f20ad8b3196bca06554254f32962046a8b5256938194a78771a23c8b20c2d485a8922ec9d88903d8ad29c5088b34e3cc0c89f1962bc13a65b4a7342287d09d2dc6b8568451420943e85d2ec23cd117e103274a18d119e2dcad93b17e4ac2fa4e9bd36c186308309b62fc8f1e62bc990690a42ec6981a49797631c509a114a27c658e7274568af22439c819aa14a0a5610c31222fd9902ee359ce53cb18b306b16650c5097340c53cf352c49c81a5e18e9e8ba86159450d992aa24ec284f4b55842748780c2ab94b2749985d3322257d0911a2b092f0e6554c296509d284db1243322de579222dc309bd1662046989916409539c9d16a094208d30ba4f46b84ea5e0692745d8d719e6d8b717e0d72eca184da0623c658391a658c5b8bf12a164d514a31c13a5687d0c7254219b90ba0a41c8bf16a2946116f3443152417540c4f8f311626c698b32e2174b28cf14a4ac8f8d7264b38bf12a0a4248592ba4f4b08d516ac08578a118633c458b314a39c52c1152bcad8472c65fd7d0571bcc38830ad23ca793f17b52cb995f36c25c771162942ece70db16132ca1a1e15a2b6196a794336c3b8bb1062950316e4e821c8193a30c678d727c29e50c9386b5dc6193f11625cba89d13227c50d4b14a2cc8f84ca56186478b731c58c2bca18db1764ac8f98e23c6b9274bc2ec4795b2fcc9)
(br 158
(k 8 31 0x22ab78b0a7e186bd96f2aeb08b70923342664547932c5f8bb2ba33c6d9650d160559089142638275232645652f0c74ac4cc91aa63543446aa3618e28456a9618e624ab88191b4bc349752c252c998d57242ba2c24596f09d4cc274cb2aa2ed5909d1a4958751aa284e706399a2ecba9572ba52c6d9331322947392b236354508b216f0f26949d19a264508ad1662d4a991b1aa2953b12f0b0902999ae12a30aac9710c2284188b31ae1aaafb52075594724e71aa33c8183352b27e2bcf30b335c4785cc638bb1aa2bc958e75b52f13356435d4f0d30923553b5243922ea224af15a2847511a654668bb35a6141b45b89f11654c36c3b95525e22c4395313e50ce08b70624e8590e23926a48d09d1242bc63aba6446e4ae8613926a45b9123026787911b35c2bcd11428a9490c732a1cec28d7294c9)
(k 9 31 0x599534bc798d323e62491836c9d16a31cc48658b55645084925e2453f02243cb1669cad96311a2d44ea5e5bd6915925e5a493a8613a5644696913f2ca5aac209d52c649595f448d3b033d032642d4c34bc5f8f319636c698bb13a344be8b2a563341917d3244bc4bc50d1b2565a83aaba5948104f284698af1b63342c8690da1a96d067932c28204b51144bc5a9432c649c368cd0a2328818b535a634958d32fa50c9d112234490a592f1992d5750ca2a82345a82652f12f124125272c2b28248622b464b3243c4e94b2140b2668bf1031662fcad94317335d2f12f4aca517d2969d8a5a3e254aa8b282fd6d2ca8d96f2fa584ad88daa658c5d54714b3cc6991f11f25e9d8214c713a2545696127646d430751121b6508b28c73344a8d11663244ea561922ca35c599c528e9392b30a2fc4a8cd34a4ecb694a11b4bc9f9432763ccb089b0ca2c66886193a34c5f8d72d5690bb92f16a5845fb32294a58cd12a54d330978bf2ce32c6b852aea8d88da4e22c46d470f316f24e8d91e15eaa84bd1b24e574be976236b188d8f34fc4ad431271ae52c958cb14a2aadea762c6d28578d711e4ec599752864fd6112b0db594d315747c14ab08af38a2b466a662ea36c206a591f25e4acb51122944a93a48840ccd0cd4fc5989d17e52c978b29b650c3cd2b15334c17523caaa062caa186da562fc4ac8b12f33ca38d723e4fc6998e1035ccb385a8c313a4a97d2be2eaa584ecb31ae6d897ab612a59c668970ca5f4ae96d2fc56c63a1e2cea38939961667994314f1b6958b29a68d88d8d319654c2d4f30db35c5dce710a57533185490cc84e8b6a5e58c579ce234458cb0721a45289392b5a42c8ba94b19648897a364ec2ec5793b26656c6598604b986818cb59c5b85a97e24e244be95f2aa22cc38cb206574b194723e4fc9d93309f2fcd7029cb54bc3496333c31c5f8e723e4ac4f8a514e2dc5985925469a921e4d5)))))
(br 109
(br 135
(k 9 37 0x654a491e2a6479862625d96d1221d44292d23648c690571e40d25d93e0fa22c918812b658c3c8931dc46c8915520c23ca353c998d32d6176689152742c82dc5793925e4a49532a2345d96522a668618c71225948a88512a1642f8d319e20c5193208f2bc918579464bc998c322a6482ecaa93124646c468aaaae27c4387919256c3f82a95e3354f0551dc3e9331320fe4a87509b22426c254c31a61fc3e9332dca104c4b753c688cd192455730951232bc4f8830feb386882523a91e12a345951322244e8bb13f0bb4c4b38a312e2bc418d11224cd351352854f06f19a4ecc59531a226c448952664284cae6568688cf1a6334a98d613e1a25b957126244a78a30ee274378c70b2932324a11651f4998568951266745189d30c2653109316e132638d10fa52c08e59cb194d2ae53c9d15e15e638830be52c519869a864862c7d2dc6389d26642825a9a8a32dc4f85f18e53c4a45b94f08a46c638ee10653da5094a6aca88107d344bb0af0990fa56c9f95d2dc988c709d59d15057856a6a2dc6496506b19451835936454c36152b08a92b292b089aa621864595530e16ea785b9151123b8a7b1613ab38812d62625695d09d25a30c9594b2b25245b9a259415e4e8ad28c2bc8d0ad0ee488a101949d2f25a4ac94b2460f28a98633c3a8770c2224b288d2d6574378d1192244274ad5bc594cd1492ca4ccc290b126234518c346c2742b59719959c4d4a105d614408cd4a422cc732c12d4d43e942224ae93f1024c49984e4bb4a44a4b70bb46c2148d0c32544d8450ea16e4c840d4f1222644cc8518e254aa95e45432846ac26b84c89a8ab8772666995a15a4cc8511b1642649f0895d427cc722a1324a84a899344265550bb4c46b8578c726c554438892dcbf)
(br 151
(k 9 34 0x15c858cd53c9c8bb0a492d23c4a89d214998abae65bc4d9152aa4d42c64c8bb2da4b4c29350bb27c3d853b3233cb2a9e3320dc9a86b2aa4f444ad6095554668daa6a454b29862ce2843d88a9551dc5d8850d6648a4ade6387d2663445691b018e18d2362c3789ca5a524b493529c4d9970a8a465648a96526a3449983b3861aca4969336d38a7b321ccaf91b12e5780ea5943d8cf132a783714f664b784b0e6254c70c915a4d4aa98b2961cc4faf2192b593b19a1f46891b20d031561124f46894f2664fc5685389695527a6393514f1c43e9331a218e678a788e14f29d8b40c1e8638a78a11124fccb93d1a22aca715a1f4998ae04194e334bb86f36e284df90b32e4cc478ad40c9b0952062849a91519a4cc688ad15e2ac9715548d430b2a924546195927252c919311765549a8a72865985191b11b3345789d1661f499a5229e42c5d9551864cc4a93922a4d4d72b614f19230d1b22a554989352b65f857cb99435945989d1564fc688a795e4545389f97e4c44a94b2464e49aa5609535c52cc32662cc2dd1513348caa8d113e26c5f93528656d5312b1232664a4c58c32ee5f84296e256378a113650c4ac6198e16ead89997616e2aa1069a9650ea1844489b15e2544c8bf0ae6395b25242c4cc5f90b46c184ad53c23c7d0b71362ccb58bb2666685f8a4a3615e5592d2a62049a89f344eb)
(k 8 33 0xc72461dc658952ae2accf0a733cb789713e2646889b2b62a25694f4fc24663a862ca5d9551294b44a49d2a630d0b2724ac156918a1a561ac50d4f12b5fc29d792d623ca98c93ac1ac648cf13a4a43d88d1a230cad95e1929d86792925654c4693b1862cc918ad15e98819e65a7e1f4518a130e1dcab84c95a20cb58bb16634461a36010cc71761ec41a36a78c314e56c2ccad2dc79933075a7a34453d1b1233cc4fd492aa4e49693118e12a958bb0ad29254495827c68a7e2554d13f52cb686491b1a29684caaa4e4851294ccbf0cf4d42fc1928d8f328c40c0eab28a19328d95e10a4688d8ca2364895514f2364a8989552665d82850357c2ed0b35c2666b89f1762043e8c314e2dc4889519e27468857a063ad15)))
(br 129
(br 107
(k 8 25 0x2ec13d294bb46c5789927221630c4398e0c72cc578519864a849ca198eac9330a50a89765185da6626cac8cb1a627c4c89554c1e54f18e1cca493f35217631c8710f2864fc9d88326c3582550b5cc5655316f4f5310720c331c4595b1766649d93f3164f53918527a9689ea6a1862eca304945499861ca48391226148aa9e4fcb29431435cca384ca5a4f51b2d44f5610328b333c254c31271f449d331362241e4b517654429251a3626a43857c9c93b3122249aa2a9e9aa12715e8d9530ca4ccc9)
(br 115
(k 9 32 0x4b479256b09861644f93928629425ca48932964f4b183ab32584189aa1aa124508a762c4fc8b1224b41e44f98128649cba9892f24b4aa92b06b5249d0492ac4a96a1644c96622408b13a56c389666a97625e292b095a1615240e5390114b32d40e85a92a1b4791561665d8990b2224af0938a725659c3b98613356c959672cc4cc9ca460d256838a861aa5d8a59564c57d0759a313d2624d4a394b21e4cd4f3160f62d8988d64bcc321618655861ab61644f8409762256f0ae96603c9666a9272ea25456cb09434d45582cd27524988219324b4b505996a578a1ade224354bb33c2b2a18b32c229e4e53d2ea59c1c8690f222c478950ad574538a113241815e9c96a52c4a8a513909d4ac979864b43993105a8791021b4c315a478ca9560b50821b479292184488811762acbe9662242ac9926c08796a22cb394b23c26cad0e62acc30d657c9f9430fe27cb5933106a9826650c56ae25f44392b2c229e52cb092b09f2b53529249c4ad2f2745999215e23c30c9d14a27a4e4ae8a793909923d3114217c9a94922a49c53d2f1562169582506608e21c410792722645d0795cc12cc5ace136126958ee09b1e44792a5a816a958f2184b58590d21dc648939752a210a5794216ab38a51ac1924d9461461022d4a12ec2bc8905a8d61cc4f80f6a796a478bb1bc4c40f65aace274bb94926a4b493838ac21261789b0c21dc6189ea5616742c8f0af17633c479592162729692757c2ac4e44ca7a52c4d860d494ad2f02992d2564c88f0f23545907525e294c92cc13a9799131e25c2f9272ba564ba87912a57ccb96721e33cb79470fe27c4789795e1ac4d8ab20cc7)
(br 135
(k 9 30 0x1a2286454669832ea5aca992f1a25849392325a5a8418de2964e49692725e614c18952da508274872a253c6697615e5185d94f5fc16a4dae62865284d8ee2624d8b514a53ca6a8666c969152725d4a593524e5ac52c830de5fc564bb12660c28d2329c33429d2f1a22925a897a969589c82569796129e265432bc2599730642c2d69784ad0b24e2569794f28ca38408d65383591e29567064ac20a315a9a8a3a461469693305191e40852d6104eab29192d1922645094e11e66a9e15353d730a70a723cbd8711464ec4f84a95e2b44ca6217526a5cc9d2ca25ca992d116116578ca24e42c7309d1ac53c0f659ca70d62ed311834d428d2d31c0f24d48f27249c858bb07927442cac8924cc6696a4bc0a8a962464d93b29c478ad08f49c31c4f93b24e4ccb51352ec54c91ae614696a9e1ad6f0c70c71226342e92d29c468ad09d5f428d952ba534b4852d4920431cca936272524ab8ad2544bd850953341323596a25e2d5672ca14b2a2c589d2ce325614ac254c495d2ea25c939572a6594a39232b2584bc93316a25649c979614d4aa9aa618918ac98e354a98c315926c29c4489b30a35457a564d4569a616a14e26428cc913e5fc6984a98612e27c499391325a98e2ec528979aa1dc5699e24633c958951aaad8298a30be9272721b49d14623c148391025a4a48590ba13a3596130c23ccd04f94e1ac6698e19a49c4589b0ee1744b8d514b31c691232243548a92d34426a619920812924e4c72961bc9693512225c648a31164cc6a94a13e274ad0d514a3243d91526a57cbb0d533ccb)
(br 103
(k 9 31 0xd10791565a84bcb509553caa89aac24f421c93ab21dc4996a34c4b8f21a430cad0b22249c862cb52ac49c20d4f0d22246893229e5291e24e6486895e1563246692f5cc11e9793d1a65dcab8cd2363982d52f0b509f1e48f08f3444bc491392ac2d52309f30c3488908f2543b91b35427a04923c23cac9325254f0995cc51c978d65a84794629e5784c956324448ab0ce2143c85511221c5784b31652d6737e30c858bb2366a4c997d24614c2f9a20f23b8a531c14327c358732ce24c7907928ca48ab0b2294448691872653f0cd0f62445a9b533225c6998b10e28ca482ace1a5ea1863d4324621c9aad60c7334618b549c2d430ccd4ec50d7d0b6276ab82d4319832eeb792324e246b5893a5e24e61a9e15634ca78d11462d50b11619a2b4bc95129a554a595916a4f45652325a2256102bac22c25bd4914a164348891329f850d4b0923349f93b10e22c3e81e543264c90951325794e28e2c20d29192d27229e4c89e8a698662444a3659c29e519aa2948f1922bd5b0a312a0a5354478930d5254790c75240794f4d51641dc9e99a1273544908b12a5588592d1a2544a584f4ab1162bcabb164fc990d55f44889695a16a22a49c968f2b084c87715a64825573132594a892329a4ec968911275d4a584c95a5b44b56127a31c6188746c5848d92d1222b466843a7a5fc3b94b2ce48c5d53156cb30d511b11620c3497d2c229c6188f272a7856992344cb)
(br 99
(k 9 27 0x236274438af13259a9257cb497f2de58c8a92d0a72acab29cb1ad625ccd85390616caf8a48f65ecab8ab9d62ed3915704c966a491e1494f4265592d2324bcaa22aa57cb1a6a2164480bd5726c1fc17a9654c09aac652c3992d29d732d6262ea9671592244b4d10a152466835aa24f543047973069272324449425d8752961fc2ec7b07f2bc2ec590bb294224a309f01641826d5504e8cd26c5189514a6d53111e2841786f12e10a3244d8c313e554bb29c27c27ccc94e1fc5717b0a720c8dace1422d447820d8b12e69ca72a62bcb3a86a78a48b1853aca249b10a4892d19b5024b0aa78a5b362a25956711526a50d951354c4544c386498620caf8d514353d6d0b2a72454d10b9a722e6a495115f3acb1a7a958a79311d624c4f9991674549c8a7a5a554b088f09f2464d8968968a7ae24c48a8590da254449494bcaf88f1a24e4b093d2baa185594f21612a26c6493948ca98b522a4b4b08d530c30c5583c9792d4a4a360b5a864f4a58c35cd350a31aa14230c5a89929eb3843a860d15348a89f33a4a8b28c9334284358954bc344508a512a2245908716728c9794b624285351814f428460d775241e44b4994c52b51c15927c1a52329c27caf2363446a86a90e54c34452a1608714a5788113e52c8588914c2ac6132c5249896b05d94e5244196512d4bcaf98b0bb27c4bd1b53c4c415ea4a5e4b4b30bb54c2b259d4f21cb0853896a5e46c4bcbb166a182cc47a5e55429c8da4627cbb9650aaae6b595f2a65857505a8f209f5d54932a614af9651a2584cd0a712d50c66957306a38b785d93e1acaa98b10e9a8a49472ae2ba594cd2169589190b0d54e49a89f32d27)
(k 8 28 0x10b254eb2721d69a93b166538b511635442c87043966ad9861d666891a36006f2754f3ac858af2762cca730c2d923236334f32be09893f2724b4a710a294aface51c9a8a3112354ab0eb20c29c4093915646cad8d52ec19a558a493a46c6a95f4ac344aca8610e14e53c5a92a28c9f95f25c29c4e8d525a23ca193e25613a50ca732423c1d4a493a2b4528689560ca8d852853aca6686184394e4f8519aa14a1866aa721869a99635616627252464a562eca789719a4b42ccb4a3666caf8a89565794b13610e59ca78b316aa19734bca98d3))))))
(br 117
(br 99
(br 143
(k 9 21 0x448b313f1ce50c8587913e55d7317e1972cc254ab0952242929793f2fc2945fa6a10e4e9321922954f17606913e23c951325c4b284a94214c9489f9121ec29a55495524294b98d62624fcbf0952869a94e29629e4f92317658c7392f15e2cc648874ac0c210b184bf26a24c990a22b24089c8d61c45584c8e725429421c8112a9481256522a5449199a2724aca484b939296274b309950c4e523252978a48a729e48caa89d13e1c43a89327225452971093264a1029aca5d439d350951ec66817895326564a193e26a9782cd2f0c6b3873853ace918a8967262858f25a828e9591552cb895516b4d413a4384c8790d22842c8af14e4a84a8fe12a35ace14264a8e654c79792d618c949632964c44b94f14f5944ad710b559caa8aaa6a978939512964e44a985286ac8102a496a4ac2286d14e16a4a91513e324cd30c08752c9f0792d4c196715e5ac669351152729786997e2cc2244c89d2ac6fc5584f9264a897897a72d68aab1212f4e4a193f29a9189f94d17e6648d95f2e62ec5997d15948cc092742c5c4959352c649c4b91b10252c29cab22a5d4978c91152cc5d8cd30cd1)
(br 147
(k 7 22 0xc32249d13f27ca390b25a12a458618d619a418918a65395325e0a4ac2a192f16f14ea782707a5a83f88b2dc16ab090e2de29e538870d63b825aa7a5e4d4bb0951352748d8770534fcab079087216298771a230c5b83ba5e23cb31532960b759d5f06b39c2dd4726a95848ca732c294b983d9320621acb325653c4ad4708616626825cb53443f85294e2ec12a3993e13e348689562464485547513e2945d94f324bf)
(k 9 30 0x1793123245ba9e136a996d0a52aa65820c5919626c5713f2a6b08a9a6210254cae8c911616a438831762ad4312d2964e49894355c29c8a9861ec4b44b430d51272106a3ace6ac2d55316f4fc53c7f17697829d3f2ce2fcb0931186186a187b5cc0e21e53f2721549e947184b50d2284c48812525646489d11213650caf0b55cc284b70fe24c53c6f17607924cc314f20c574cb39c2942ba30c5aa8e1a6af84a8d254cb194211c6882bcc31a6126c585b8e668cb185bb0615ec98832a6358918c3126a785a5470af3249c94f2922644489b19629cd68bb296595430d324620cbf14716a4d4d69152a668cd894f272575310f614f1864e48313e2946884194759c5f8afa621cc3446b13610e27c6193552c5c430d5165458ca494f0e2324528bf3162744a9672724c4b68891a2b4a5e29e4fc349292722244587f13e68c4989ca7a06530cc9050a7a1b442991192ae8978b52641244c8c30fe59d4b04d932254bf0b5139264a539d2b05f88f2d49785788b13225c4d9732864184394229e528a3aa61472d46308f25e5b84789924c3345f9962865584192f30d1b12f02489d39c61cc313622c578afaba1fc5b8932ce2965753f4ac4a45927256430cc912b264d1898af2256274d113f5ac5396613f0ae539ab33e27cc796f3265fcab87b2921a2979531ce16a16a6896128e264918599562245d8c312329cae894aae25a4a4e750c4b49ea6234e5bcbe8e72a648c7704f4b359d1b0a5a8e55c59ae60994b459d2f0b51669885aa3614a48d470a5a8eb985993134c4fd292fd0b)))
(br 104
(k 8 24 0x5bc59c9d9432b24e49692b49c1669392b19a9f97d21611229a2fa43891a2a2fa9a93a6d42785d0ab254124cd0bb4e42ac4a95e11e48d2f13922a292beb329c97526a13a2bd2f0bb20429cb396a15e3289c9232663b82d52f15c52c7327e135274cb1a6272ac84389d15e4ecab08749c30c2d4a72542545a87912f4e44699a0950f24e86195e34c39829cc323c975bd1f09d26a4b4518ad19a224ac88d5845a4a494d27a8d95307b09390a4551b1e621c6189793e13e4a89191b23427c579335842344a8e62ec5944a99a05728d470a9a5e1ccb0857a461ec4bd0b2664aca391b12a5a97d12f216234398c313e2cd1f14e15e069184338af2542483f9322cc1a8bb2acbf)
(br 89
(k 8 34 0xcd11b4fc4c94b2725744fd532fc33497176274aa8a70c3149524359862dc5589f11a10c56c75256584695312661fcbf0bf6541e57514216e27ca501e4cd5cc5a9671024aca70c355413e5fa5a16e4e82dd49252648bb0a532d27046c4597ea9a2a1154bcaf0a50359862525b89f0ae1925597e20449c9d12f2eca183f1a632c538af4d4498132938c32dccb9571262ecb196b16a52c5acaf94e56ca193b15e46cf308d85fa522842b93b49c698438d3136234b08ad14a324998cd13e26697a7e2ac3988113a50caba1604f8478ee234cd30a2bc4acc31963244b83a97e5b455cb6ad69497109d59c12e334afa924fcb9a3625e8a84fcb54d42ac5949f9770e64eca1a3656a3e0a991611e5a89949c998a98c94ac2053f15e2a65d8a715330c4ad2f0bf24e27c4b8a30fa29c4988116e2345d8cb0c34bc64a521964ac9d0c325e2fc65a3e0bf47c9393d2162dc5289d2ace7)
(k 9 30 0x5fa160bf2ce5a9e628ca18244bf2aa284968a32ac938b8a9e1e65b89d19624e3e8af04a96a7382d4bf2645dc9399217e11e0ea5a84a8e6275271260b38cb2749f28e1643b94e26ca196759ca71292fcaf97b09d27c9528e224528930bf32d1f0952529f88f93f09e18c2487725225c2e87f14a2d4ab02945a89311251cafa3e4a8cb2525780bc5392a2746588728c11e1fc5693f13a1cd271122bc518ab09f29c4d8cb2dc12a2b45a8a99326193f20432c5f97623e6985b8bf3249ea6a2ce27c9e94b16e32c15e4fa7e9d849d350cd1568f89b1b415a23e0e747c955bc5d88111f2ac09523d531565ba6a3349490b1369786585b8a98ab2fc5385fab69389b15e50c13a4fa3e26a9d8a9a1607529250c4d9352b65a8a114a32c4e8c33063249ea52459232360e732422d2715f334a585a86251f10e11f254c346c2d44913154cb08e70d65f8b4a5e1ce14a12a618b72fc518d30c34bc730871464fc3b8d323e324938af2741ce5b91f0ba2b43a8930924e42c96510a2344489127e28c528b519633439c6197e264a70ad23e3681bc518b52ca24e5b93d1694bc2547f19a618a513632c334ad11234c8117630e324509432ce1f44c88117613a29697986296be93317d49cae84eac21672fd5305291627a5789115a29c4084a96a7381e54b0bb39c578bf32c2525f9a614e2d43987d2a230cae96115349ccd27d2b))))
(br 121
(k 9 32 0x16a26ca59271164ec5788f96717e224a695713a8f92a53cad89b0bf35c458538b19ae5193d09d52c2962b65f92d1ae9992727a7384794a1ce47d4304395e52ccb03e996204b193b4fd350af33422c2d41fccd12a16a5193e2744cd5b06b11635c438cb27a6184a94e26c2d4ab0255334d4658ab2fcb711f2762ac9e89b25a52c438a334c6482dcb9951126be8a72be0cd54c4e49d49c2dcc904596e5589399652c22c5a89b1562dc9991f0ee49ce71334f44a48fa7e26615a4fc7395e2644c4a317d164b097e34c0ab5a51f14d35a9495f2c20c3274a696125213a578139a62256714e28c16a8f97e15ecf861a961167393d27d2b013e5a8ad196949332be4b455a7e186938c91ae39d0b0e723e1dc3689d10234c4c8c919691812aa499a26c4c93f1121fc534a497e16e6492d27a52c4e8d346c4cc9d94f23e5d86b82928597e50c9c93b2565a86b96e2ec4e8a705ba9228c5744c95f156454aa89516a9f8cb0b71612d446cc33342d4618bb25a5684784a88f2ce294cd54c30d4b49c4a45289912212a4e88117632cad8d715657ca1a6a064a4e32c5d8ae29d231572722ac4fc5797e2ecb18c905796a8d87d19622c25c8d8ac95e6185f9ae2565b8ac93a2b253a3e2564f4a98972963245d861a3e23e658a321623e6b8618bb2fc274ab39cb30af93f49c54d4f2ea5b4ac95712751c409332b6554a59430ab29c50d3b12b274858a1a46534be85a82ed390bb24e4fade204ba85da9a4ec2ad35095156b19330ab12abe95714d0ab254524b515a164448c9132565530bb1a6538276ac95b10a3c8951122646493a8f895893ad24ccc087913a4ec859432b2554a69235849e8938224952fc4f4b546c2ee5f94b4b4d1)
(br 115
(br 99
(k 9 27 0x5aa56c196f19e25cb98bb16e51c329862644487712653c29a25eb68b3ac616aa586194b2d6d18a994b60425e5a97e14217e5aa9e95a3e5d4ac85089f13216a5596313a13a52cc325e5d52705a8a19324a44186d0d2204509862dc528af2ea4d843cc32ce4fcae88913224cac97511e2fc6f27a28c1425d93d1462ac5b8bf2866582644d97e2840a62556b25214abc849852a3e50c9393f2ba27e8a8bcaaa4ac9931220426ca1049274b30a532c1365786497e50c9787b2964ad4f0a7942294bb0309153324b424d5d15d4e459cb099e2ecb30bb0ea24c4d84906251cbf31213f15eae89d23e20447a5253cb505f4932524e49696a5d447ccf15d2568a84995e11e3f8bb0a12965d4aa88315436854d2f2522562fa9492a4e852c795345185a85a8cca5616c418590da28c990d22e82e8b893a649869185f95d28e2c62ce989434fc564528972c651ca49574f4285270814b41664aa520a512a354b309e49c3fa56214658254992ac4484c93e14249c558cb0bf294a30a12ec4e8878a1ae6544ba95528e27a4fd2309b4b43292716b47c4fd850b3252524b991f2c6b384a8ee13f4c4c09631364b45d9274ac10a4d84d8c223c4f8a512612c574b7a921169383c92a2ecbf2d50b)
(k 9 30 0x61a922d46b8cf2c2354449292723244394b14a55c5f85fa4e4fc254ab13613352cbb0a72bc9e85aa1614e23e5f8c313216a5596327e21eb38790792c64fc4f8a72544d82d4bf14e858b707332419252996043c6b52cc314e2244f85d9273542549310626c3b8459962963c90b16e4e89fa7a12a49caf10f4bd2b043c4ea6a2ac4a88b15a4f90b15e2dc308b514e24e6183ca5e264a3057857aba52c5d8bea726188909d3242c87510a294318772161166a821cbb1b44a48f92d1224fc8110f32c97a461595840732fd5325e2ac26a4a527286524d525a274524af4ccc2847c64a665689b27a2a6b386a85d8af8bf2a65aca1a4e22cb50d52545b8509921929795715e4f52b1330b549d3f0a314b58447d3330a1dc539672564f4cb0309aa33c538574451025c4678950ce5a89c93a2ec95822c792bc5685355709517e4cd3f176204658cf23e9489595d15e15e6a8cf252be84a89f96a1243896d3020f4ad8b71965c4dc9a93324545d8a510233c939593122b561045aa66483991e19217d30c6788f2d4579329193d354af92d23e4cc9389f8ee5cc6b824e519aa21c498a50f65f88d1421b4a485919616a5683552919c3552b0cb2442b4970bf11a244aa8a52ec2522844f89113623c6b96a1e45f88d12428cc90ae8f2325610cf2ac4f42d4792742749942cb3))
(br 133
(br 107
(k 8 27 0xbba365449d96a61c9685906122c1325a92929a50d1f0f20bf2d55d1922861551b30d2f0b3254499431125849495952450c7936265455d4d0aa979525510ab18696849cb328e5f89884a5950c358d2f1769e84c8c92b24a456498887524a894327aa982fd2d28ec3898927574c7046d2f11a3254914261caf84f25a1e44aa661762ac368990ea5844a92d2442649e8a391f10a509a623e28e9889324e1129786392e234a686394a1164f4b5a924ec16aa994923e4eca11224cc4b4599a64f94f)
(k 9 32 0x3350f2b25d4a48870b347c5593d2a62fc1d55518621e1d49e98519a594569a21a2294ba89125a2fc8d93d11e25c650b31766a821c518a51aa4e84494213a2948d8bb4f4284cd2f22925f98e27632c28c16a2953f15a1349686d03114e3c8c94a44c82d6939570aba4e5aab65fcb693b2ee10ea1a3616abe9550948c917e26d3f2ac524309aa15a5246a8732e68f8cb05391b2d4489811dcb30a4ae652cae8538a493227cb182f9569e8ab82d94ecb8a58f6296878254a728c2645398615d16a9e91e49c2c64a47725e2ccc09272625cca594347c14a35464852902538c358422c4a8a32ba21c3588f13244829d430a72949684a9324d98e2ba2b45297617622cbe96123626c518524b513e604b696110e5c4ae855ace6382acc710a4c89f85aa4e5749d92a1929195904ca4620cba96513e32c618b31764b49da9a14656815d565234fca592d2762b45d9b14f4d104a94d3444c8a509f2d46689153c11e5a85a986354648a50fa2924d89111227eae85389912249c528b5156518bb15a20c5f94f2b632c9733c04ca7e5f4a88c31474acb519a2b4bf19e46c999632762d2948970d52524ac418a115654c9189f8ee538d12c62b4b097d09f4a49697b18667cce8ab2a6479ab13f30e564a489d2521a49187f33e54cd5ad629658c670f60d52fd1b1234cc4b58f276b38678b5186b785fae613f21c259bb322554c98970e6604bb9832ea52cac898808ccf1561f58b12e5b4c0859aee3445ad232a64cccf88325619c3dace58c5d8cd2e64ed5f0cf56c524ac8b3a5246c9994b1862ecad8ad55c13a639961534c4534a585399a3445fa7e5244c4c30d14ec3352b47c14e6384c49f18e5642fd732765a85a93a16a4185091e47c16a9f95333427c6695a15a6595b14923e688cf889292344bb43cd3))
(k 8 26 0x8b31c1aa2925384a9021a24c89115a618c914aa186189b0f62245693b25a5249f9261aa26cb08ad27c50d7f0a493550c9d96747c3b85691f2ec4b55b1234a43451b11b2fc388c72fc99ace46cb18812860918a66383d5643f93b2d431c29c8727429c9987727633c5f8b716a5189692223459ca117617e0b530cc729217e4f8bb2be24c5b93b4ac2fc04e5f86927cad08d8d52664b4bf5d430c8f86f14e292b69430b651cac87b27623c999312ea454cd14304ea72958146a1a72918892d22b4a4855d2b33431c66a3e19a9d89ab224cc2a69ca5a0992fd751395648d9a209915a11e5189d15e256be961236688cf56cd329e23622c27d290b7274aa8d509f2445084e98e1a2a58c914a6585a811b184c350cc72b224caf8cf2762dc31ca111a224528af0ee14246c4997656c658c927e34cd7))))))))⟩

theorem closed0 : ClosedState 0 238 (0x10000041014000000000000000000000000000, 0xb0028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x41014800100000000000000000000000, 0x100000b0028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x41014200100000000000000000000000, 0x100000b0028800000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x41014080100000000000000000000000, 0x100000b0028a00000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x41014000001000000000000000000000, 0x100000b0028000100000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x41014000000010000000000000000000, 0x10100000b0028000101000000000000000000000) := closedAll.2.2.2.2.2.1
theorem closed6 : ClosedState 0 238 (0x14040014000000000000000000000000000, 0x10b1028000000000000000000000000000) := closedAll.2.2.2.2.2.2.1
theorem closed7 : ClosedState 0 238 (0x4040014080000000000000000000000000, 0x2100110b1028000000000000000000000000000) := closedAll.2.2.2.2.2.2.2.1
theorem closed8 : ClosedState 0 238 (0x10140014000000000000000000000000000, 0x8000250b5028000000000000000000000000000) := closedAll.2.2.2.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, true), (107, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, true), (107, false), (105, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, true), (107, false), (105, false), (103, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, false), (84, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, false), (84, false), (156, false), (76, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, true), (136, true)]) closed6 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, true), (136, false), (148, false), (153, false), (103, true)]) closed7 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, true)]) closed8 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H4.result
