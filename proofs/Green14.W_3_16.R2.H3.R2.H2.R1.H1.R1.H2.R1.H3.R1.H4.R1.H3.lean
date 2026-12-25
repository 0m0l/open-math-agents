import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 4 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3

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
    ClosedState 0 238 (0x41014000100000000000000000000000, 0x100000b0028a80000000000000000000000000) ∧
    ClosedState 0 238 (0x10004040014000000000000000000000000000, 0x110b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x200004040014000000000000000000000000000, 0x100110b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x4000040014008000000000000000000000000, 0x10150b1028000000000000000000000000000) :=
  ⟨(br 117
(br 99
(k 9 26 0x3792654424d591112564689094a242b389093e2966089917e0c24bcc49132b21344681949c90725e8baca5443b8bf032a722a29594924250c5f92f4445945452f17e9a841d4b2429d8256a891a4bd2347c1fc40d35182164b89390de49c7915223c5095528a539250a72d4839532764bd3d019c9351c4787328620c4c87b0931631062fc3588ba2606e1f49393d28a81881a564f86104fa425384bd512645245153d29624a89841a5e1cd7f04c9264f5550a88f691a3e23ead9122222ba126a389f2aa30d2108d2ca4d4368a10fa2644f8fe2aa30d51014ca1a56a392f18647c28e8894e1164dc49a2e10a578d613648c49a2611127cbf454294469611121fc388a494522a5544350745c4d853ace116b583c85f24e4bc3787d1362d43f86b2e23d8991130d65f8839868588f81bca52161154acc30508ba4789b15223e4fa5e0ce25619c868530ca1dcc30f625c4d93512f29447c9f0c359cba896ab225e445031ac1746188623e49848c8b92628e4f88baca0fea98498a650c48c8f14315c0d64f95310626c9183791a45c54a5e22e85a261372949289e84fa8e2349283958c4bc88af214a188a4b32134ad90b11f45442c6111530c2252d4842228990b2fcbb10712f44cb7)
(k 9 41 0x4cc51c528a72622224ca162422150709f454309370112529574dc54a1a4449e9e65f85f8fe22a28e41c2fc9f0852b50b14a12c49c6716a49422a5f8a34d42e85f91e4e42fcf312e5588d12114e4acac9352be0d4128390d626a609131074949f14a21429cb51350d62949995212b26a4191324a4cc5713d1cc11129c9f0a513e4b83c90a11227ca93cc2689aa2a09942c8a93915a2d4908c21a94d45386310a4cc8a9212b2444308444891521b48586705e10a8a84d0c24595615a42c2aca91fcbf20613e5984f91a8f849c6b26a53cab95311e4dc5193a13e29c9306b4ec454888539113044993915a44c305072dc9184d4518a495226c2985494a2344c899a7e448558fe2dc27d2b16a40c3089d4bc5140ce2aa2a9161fc9c92b0ba4547992f47c529620f347c9b93d0d64bc538a90bf25e2a49b88d0ba28c59897a06434c116e2745895e13e11107d11e9a96b0d22d45687f2fcb885d14a50c4191329226626a24a369e6484388a113a564a5a1a4ed1f05fa2244c9092d2764345a8a113a20c53a5623e4850b0774dc1a4b111a2cc9189315e40cbb09295e2cc4988929229c85853a9614e5b91313a8b84fc51cbf1664e4458ad0a727c22cb70b30672ce5388327429c5f96213a2849d8a34aca18b549c2fd2f04cc8aa964ec9c87b11a5142e9232b62143ba5622c434b1216485170b51624981621e4818ce28c4996f25ea393f24e1264544d52127c5b8ad099a2e26690a72242958bf0a310a45ca741c4bc868ad24624c319591625d8498a497945c978bf494c3))
(br 91
(k 7 25 0xc111747cbf2621a4a905f9123b86113e22cac847c939310aa2acae94b21a524c129c274a3044a3e9084dcc14f447cb30c124cf30f316b47c274b31564848ba762ee45422ca72664e45689d0d62ac908b348c4545492327645c3589d11f3049e95d2668992f0f62b65888882c53b43c928f50ee5249683694212e2e88508b2b44992f2466187f)
(br 87
(k 8 30 0x1bd2f1525acae8830a64fcf3123264458ad24a5645a9824ac519270c70bb4f50308189e92651cc716a2b4a702e9768d88f90743c08a1313cc6506a23cc126e4ac8d8a315a3d49284d16a1764988520e438538d61663f823e8ba0659c4f86f24a22c9da422ac5880b12243788a4e49892b24214c2c8790e22148a84294e1312142e93215421c6527a7989b0f328c2a45d8c60a722ea396527a0c4ad95122a13c2c8630d625c4d8a31322c48da862d43f8931165f89d)
(br 95
(br 150
(k 0 0 0x0)
(br 135
(k 7 24 0xa99151320b63e8b51268f94d14e1842692f0c10bb10d545250935744c84bcbb1468a85d94e4e49f8ee56c27c5d8bb8f64bc4c89b4cc14a5d8a49260eeab8b52868b82ec9f22e56c5a8a91a4434224a92144948a84f89912629c9ca3e0fa5296227e85822e5d94b21626c5193e889e630c9588b)
(k 9 34 0x45c4794d21651cc393312e4bc45d3508b93e2a9112ec4c888aa21e427c2b4bb3044cd4b27e1828d860a560a507b1843989789f23c0ba5290e0ec15651c8913c27d110a545c184b106213430433853062539761a43c93f1321332c43d88727e1cc1131dc7d2ec3492e8684190a79844cf31352ec568b114e264a39530bb2928582f88f93e31d1715646c0fa13e9a85b0f2074b291b1621a4f328a26446c4dcc696b2624ad511122ac6394a8687983591345c3c8b509751ca192b236304559534941988524c266062588870e223c4c84b88614e9a85b0ce4844343489926a45c3e93e1e445cb510a7995b0f34fc2ec3cc9327e2c45689911e3d44291f52ca181f4c744c4184fa562ac630b109331c2e88512e46c9b24e0909e644c8589928e3d49f2360bb11127c928b294e7991515644c3cc93434939462160970e61ec8b93f0ae7990b2561e43482a25d9132a64fca392b27c859261343ccc11461264c8798c23e85d012e798a305a3e86927a4f86724e2ec3596a1763888889321424cad07721c24d1b09f2c4590518ee6182142a24f95d07e5248591b28e28c2692122e1c4a293d2ca26c349764fc6087904ca1a0de4f89b14619428c852241462648fa1a309e624a1ec5585322a1f44d8992c4618f51b407d24a25c9f92b1dc11eb288d91242cac9310bb4842ac5da660672ed7d0734fc224970ae8f81352ec8bac65bc4187912e4cc9f8b510a8fa2a2162ec23e44a2a268072b289f2ec6907708713e50c959372621e49f947266379150a61f4198b50d215c4d88512eab83048729cf31ea5482a8fe22a594a48f50fe23c9392528621444c9913628c338832724d48b)))
(br 85
(k 6 28 0x14e2cc9186d28a14e858a522a52c9290d28e26c9088508223c9f9e641c1ac891261745184585391e5891b0bb44c5487f)
(br 121
(k 8 26 0x45c47c8f8ca1f42748b09a154a294e4ec5688d07d1164b836966444a597610e4989911f1e421d2704c8892920b31942a93e14e4b87947caea7a10e5a85d09717689840ca728c14744c43c8f09d53ca11430b151d3b24e2144550b24229c88818ca721e81859d0326a1ed3d04ea1aad84545091727d2b092a2e1ac958870de22c8985d8a327c7709713a4d48d8b511624e284ad9130b623c8d93b454b330c21c2742693315a5394b0f244c4b8a324e24ca9)
(k 9 36 0x4592122a30c498672864941743d91f26e5249089ea2a4bc418619365744bd0d0c3494518525212952b10b24a30d3b1252769a84bd0b23e9184ecc343c4d5390a71262269894f2de514a49351334844cd5b21a59420e99a562429e84ba364b4256538bb48c4bd1114f42c106a39770be0874bca58850a71ec398a5306126a995f16a14b27a4988748c27c2d4931ad1f0a7a8e1acc3048d1f2ba2a43f92625c528b52ce13c3584b13257ca992156c214a312326c9d827c7d06514a2ee09e4f94e28e9e89b4bca985385f2722844d86110623c9e94508757523126242142919861a14dc2950d4ec27a538c31262a82a9212ca50c9582a8870be8f92f2d45443d95b25624c4391f43cbb1391ea27a5a87925a484428892d62651312b10614e10a9598617652c9d96718c9185a8f61764484ca8621c26e5392616a898a3a1e88814e9589f30c47847d4712329ca593b24c3d4a312b26c176a3a8656c1422d49f28a1845da6e09f23e9589618624c13ca72646149789905d292aa9752465145157923e87a166389a836a1e29e9c887a1a594358ad1235143d56d2e6242b389cab64b43f9132562ec539620a70a719c56819a5613a8789e8da2b623c3591621e4ac4f98e27a31c3b96a44cc309a91125a1e43b8c72aa6186192b29c30c7b0ba234c110b2244184fa3e2952740c05d0f249ca7899146919772ca21c49c4c93742c6198e27c4b93327e2745896614342c9091312123c309652b648c4197625c4c8be9264b4a593b14217c3f8508f20a12ec3fa5e30c3b88b1364ccb389d099846ab65d8998d60c2594c70f547c274458fe23e268ae91289827c9d1061fc44a0e03b51c4787f2b65884994725e56c9996710e2c49f89d15a28e30cbb1165382963da3e21c4f8b113a5989a8899862ecc10638bb1062b52d42d030f52164ccada1e45517))))))),
(br 131
(br 135
(br 109
(k 7 16 0x9d53cb185b9a61494d4146b1a4a6092f2462a29d8cf16330e35c45820cb730454cd325eb5849cb116e6589185a4b714aad92f2c624cc70c126a958c91591510b14553b2d22a69385093b19aa386593b48c12e508c9196a68a6a5e0d2284850b795127493a926184dd6319249c639232fc4ec1245faca1a4ab8cb12b24c4a89719a1bc1f4a122a30d5d)
(br 105
(k 8 19 0x9f8b12dd330de29cc5899af613f59454ca114e142bd9861335ad2308a8931ec9f95e246ab8a78c313324d490459671465ccac9494d49fabe2662fc5c9351622664984995e5643595733c116a98c347c724c19530536b49288733e565370b2ada5dc254af26e49430d5918e978594851532bc1849329e172619230c328429d5718e4d84d42c5532b6302a6899942c88c0ace3345953f0933a49b8a68a731e4952f16f48c26a61a3e246aba5614658cb395b19a4dca493f23e564af8bba5655ccb)
(k 9 26 0x17b10a6183d84e828495163334c709209d52430a5e22a25d5112f304c31123a45883244e8c0a6a22a589850d2292979861dc4f8d5152739574ec4ec2bd5d56c30d7915b1ce928524c312f2bc3f8c916e1e43b8e915214666a6606a92a304c194f28e284a8a762c56b0a316e17253c678971ce8a9ae19e0e72c4164a330c5284a9aa1461e49b1523041729d9ae2767491645466a9a5849d12a304c091f2a659c5889daa24946a89da6a5bc6b9862243f95b2ae4dc99a5615d27e564ad8cf16e1acd78770ba644998ac9ae55d3b10e5ac748b113606198e324449461e4438e7116494998a92d64dc4d8e94ac931232fc276548a8858a76182334a327c3d96713329a67858abe39c19a9d9270b1644b495f2f2574b70669422146788d1aa274b38b71262c46484693324a60986146324348790a3304bd87712e1fc6796b09d59c528b72042ba4a9b3162675590a7146638518b11261332c53b22c33d912c4b791f2da5a4ab93727e5241eccd33657c4997924a39ca398302358316e9d967574acab609f19a1fd832be2665895b2ae4d430d4d09f31e494458aeabe1dc3f88515231cb795b2d65dcab926146b38929ce19a9b8a893b2dd2b0cf9631aa594498a50a96453326a4dcc18971471e49f8c30b1a8e669510952bc609572b231cbf08b0af17e28c5b8c124a29c60cb151c3b84f24e6445353512755c6392b1834ec47ccd0b199913a549273025aca884f19a2f2ce95b18e4ed5948ccb)))
(br 107
(k 9 32 0x1631821162ca958bf29e61d3312e56c3d8c72ae578612d2494c796530e28c6195f051abe63d3f15f31cc0859d2b5ac4b95925e524ab0af266a98ab9331022a424d7d0f258c528c11165244b8a326c9385753f0ac92f16c5c95f30c419570c30c34fcab8af1aa2945489724c3c8558a326d3b0a30bf22cb79ce1fc2664849d2b245c9288b25613a5184a8c930c2a44f13b31c2a46f1331332dc7f18324a30cab9672d65dc9393b0de1268a9173042429995e1464399625627661a3e196484da93512e16e4a92518e186324408590f231c5b8872561fc929463545288917e3a823c408951165b8a99462944b87b13613a2bcab17e15e6389984e96e0aface4e97729a57446a5658ccb0b730c60c658b922e2dcc10909561565295b15eab8ad925266978b99772ca12ab68a9a9e564b19412be4bc92a921862dc9291747cd304089d96329a66c951ce57cb499653c8b84eab23244484a9522dc30d2110e3a4978b917e6789782746949c478928b71863b89b19e1866489d92614652897156156ab8bf09d146494274c314a2fc8b98e6d8998c109d8c125c4f9152e49289510e4bc6d8504c932c25e5453312a5a46a9792ba4945c88b2ac23ea497e156324c304aac6544928c313a126528b90f236c5f98e17e23ca792f12547c2e49993a30c609a639d0b)
(br 100
(k 9 32 0x2161255a49d454a10e21ec0ea618ee22aa19461e4228551061f4448858a33022a44487493a1744ed5918152442ccd0f2484ab94e09342cc116916328c908792e41129d87f1261f4ab0a348c3a490a3e63819e24cb69614ec4ed430ba4dca68a90fa1e4c7049a7e584c09692de3a4a994f42c0a30ba45460a764dca395310e92ac64848fb0a13f246304548890f26396e216454a992715230cab97e03ba7e518cf2d2484b789315b50c3c8891722fc4f8a92ae0811421bca917233c92a167388a83a942494499210e2304559231721e41d55317e27c4d8cf152578618ca12128c0f65049f94925e6389f9468583ba4e20c4f848c5189d8d6534a492f29e50c8b98e0c4a39361265f84e87e2845794a1232fa2d83f8ee2bd330334c73029d96f2a65a425d431521e443863a2a2fca395719e4cd3503d897a4a0a9494ab0ab2d28a86690b1f44ec9093f23e20cab8ea4d4c722e2761d29f8519152ce27d6310221c5f8cd182484a986528e5349a9864cd2b0bf05d0418730fab191a22a4b84953328e5a4a689f19457527126216495591594d426caf2a42ac3c95b29438833c5792726627c790ae184388490ca1f45b82707a30c558c11dc3a88b8a92664e8a109f2b24fc8715912e09f274a30ba234328329524081655d2d2152294daa820a4a48ae8f21f4618c11029099613a2ba0831366389d1dca186b28e25c5088129c29c29ca119a6186192613a6589a8a330a484102519254543298209314612f29d3b19a1cc939212e663881196454790a52fcdb)
(br 149
(br 117
(br 58
(k 7 16 0x8108b574574c32862a6998e9594224950c32665744a947102224cd16545c4cc518af28e50ca999509d30d350c30a136c908cd17eb48a195e27421ca130c15e61a6a286ab8a1b2a1fca38a3a2e4dc54d332ba8a80fea8aca32ac993f10a51cae92150436ccd8e726e61c4588d1a62fd2514126667c4996910a31c6195d0b160cd5)
(k 9 28 0x4ec53a2a354c78a9282294ab9622827387718e47c30ca095b2ba29499a423345185897e16d2c4668a32824949091f1d2a387f0a528e8b8608c717e6d8668692a2538af2ca534ab93f28e654455330846a8a513f1cc3f8172498a70855d133021574c10210c1225250a38428b839a82172182354212a40d23342112a3a45f8a91022943f90a0fa2742a8cd0c72141fca50b12545956909d1622a4bea820a1155951653042c4254c115e31c6189d1722284a9aac683995d0771021f4a5116494518d515e2745f49da2a1aa4fd8715708d51ca686921422427a820e6354c16a42d26687309330c8b8a31155743345f8a70cd1f5250c11940d4929525044281b4b112a6a87a4f86185791524c5b89d9121862c6668af9465382bd3b1865889da3e17228c9084499a2be698a53265048b832d83574504c716530434cd55b42dc698c314131ce90cd14a4549a94115e5f85c8c116e2a2c78cb13b5fc7485b9a61d2ab86687f31c45d330c114a2c4bf0c133e336c18bf2bc55d1f15d14a504af8852d2286c2915485811471435949d9212ae63c5f8b11826d89615e5f4c793505d30e26c9287914639cb90e934c5287f1aa2426587397e18622ac38af1a63548b94114a5888b8c717e4a8a18d318e30c4099a0a7274528b136c0ca4f8a31262745785511a2664a9211aa608ce1535344555f2ae1aa908698b7242c3854a4a45c19a5b933242ae84986194e45c9295d39c16e668b14dc196588891861526a8c70fe19492a8217212a618cd3a426a619370b7574a38a3a66504bf0930c3284528bf36c59))
(br 105
(k 9 28 0x658d52de538c72e62145f9670afaae32c8b13f57457490890ae6a089b090a7e4cc5b99b14142c66956282918539b619a578a0a2e1735055313f282978b996522e4ccab8cd50c28236d6517327e4998625e3351f1331164fd4d0439961626a85b3161a43b84aa2a204294851861625185385d0da5c92f13f47c594a895d0ca2145295e12a54421d6510230ccd16449459424ca130c668a08db10256c4e853116528c10872c44dc9f96b2ca1625350b32c32caf0b7a82c78a198f0a15051710b09b63c9b9a7102998b29370ba57c8b9c72c22be658578ee48c6d94e29a8f86691728664c9faaeb19350c3aa25a4b586196b36268ca8831caf45d430fe56cb193714326e99857a9a073254b49651361ac518851861b6528cd1825f8518668bf2ca9b96b2666545c9672b62bcbea4a35624ab78528892fc609532d225541073186214b19412ce32c2c6b9a66186578de2ca2942bce922a6146daba151286c3a3e18d2ba5291f30a4552160410a31e2fc9314257c559232a6a19210fe56cae8574af2ca57c5756f5045bc2fd5d2ca335371412ba658499530b256d3523e2d25846688534a5949095d55c2caa1a5e2c648430d3353577)
(br 99
(k 8 23 0x17b13f1b6b19952ce2bd5d10622cb088fa86115115655812b60deae9862dc1735355d4bc286585632e659c979b933a3028f8a1aa256d6b0aeb022bc1b68a96532ac3aae2fa36cb188d3125ac9f8af186644ca9672c24bd251571b68b830d650855746599306d9426d4b58bf0a715e528509523046052558c1af24645c92b2a2fc74ac64985f9aaa080d26688928227e5492f654429851822e429d3f1522dc6d9232c24dca8ad628c54442c9195167d5d11f4bc61c918390e6a094a0ab504af0428db5944a98614a55c9796545c1869f84e90a186578a91964dcaea2a0cfa6e55c9f88329a50cd29151825f92f1866aada15e454ab91724a2dc9195b2ba2425cd411964dd7701849d29ac09372ca5a430c53a864948b95b4d42ac0b227d0b0ea4bc4e8b726a5184a95114e2dc748cd26a618a890614a5cc9a8832245454314323e9189f9262ba48d570a312559ccb15f2ae16c3999312609327d6336d3b)
(k 9 26 0x528a7246484ad951195504615511864849d8811411652bd5d0a3534b59964bca1ac614ec38ab316061916146558c1a762fc2756531e6598b0409865accd0a713e52832d5d28250cc396514a24caf0ab2c630cc392f2a22fd250528a913a6583faba61c6696b23e22ca198f42d3f08b2de574538930af19a738658e661cc58ab0fe2fc2ba4ecd99965496e2a22942a4b99622ac594391732dc5084f9372a24e854ccf8c32a25756d07216e3f8b694e284af4cc9a832aa0a664dcb4915242282a98cfaba57c4dd4d1332ba5a45195216234a5f88723e15d48caf58c45ccf8a0ad657c8b1335ec5753b1ce50cc3b0204989b829ae6588cd4ccb493b0a519a48c9daba266b399650c9090b5dc1172bcc09964fc9d96314e0cd32cbf03f8a39626598b30221c9d8a72c65485593323e2244e96f13342c8b8e612532c8ba4650c39c9355c4fcb902c4b78589412a2b693b2d22346195d15d484af10a184af91f17e65822ce724c4490b1724bcd50cb2ba294509b613e22a1265f4af9232a24dca089f2c44e838b8a1544088d1472a64eca89373024a821092a6e4fc19ca888d0ee22d1510612aa38a3aee4ec09a8a89527c4fd416a4cb01e95e715351aa2dcc1))))
(br 163
(br 51
(k 8 21 0x2ce2e65749d8c134a998cf887146be8cd2be1629b9592425a45dc558a49861622fd831aa30462ccd14622a748b593353c24c618694bf4ccc28d51d2b6830d832e69d8aeab27585f899ace24cac86319a12629cac97b28c909692a42a29d94f2ba2243f8932822fce70b9986b7859d3310e3a4a79592424ec2bd571163345c97b186918454454549964ec28dbd2a29984e9215aca18cd0aca46204498872ee18cb5ade57cb499e1822c45f88f25e33c6596f2466d859d3f276276b396212aae95914a19e4545297e21c428cd18647ccb17207f13727c9d9963340fe27ccb23e55d8b2f62e45f88722e5a44995e12a7386087f36c32c27c354935743089d22a36c0fe8a962172738a49867584aa864bd63)
(k 9 31 0x6182dd154cc0ee2044aa2a2b24b8254c31965788911a5f45a4a10a33a4da9d60f22855d19550c32c7490a1d632d3525e16230d251350fe55c4e9b61ce354bf13515e528588cb1b61ce58cc32425e445cbf36a5742c5951492949b86195e15eb495710a668334998a32e61674cd6d151504908db32c2bd7729e1934cd532d250c1d2b08a529a4d4c295924a2b255d6d1215ac5054315d52450d5f16b47c5fd3b1331b6485a50aba6a6685b8ab32625ca8863133254579692b236c5c8e90e230c4987f09530430ca35f42c2544a7a6622ca9855a8627e518c314f3a45a5931b60c354497153565733ac9b84fceb0eb2c45c8bf2ae6644e8a715e50ce709d0cb2bcac93b1ce4dcaf96933c0711626089b9732ce3491f12a57c9d9961966a86097217229cc30eb39c52859c7f1265a45c88b2842554315736c2e460a9212a4286d99e4bd6327c4ccac99514a2c4308cd0a34846da4633e19616733c4e9b7186454cd9735b454ccd4cc7492f24236e6ad2322a334cd97d0d3a46b999624aa48c1aae152b588f0c1996a98ae9791d2334b089314229c4797356c2bc32ccf4ec48d1f1720af69cc125eb18246654af32cad91516e5f461ab2151266658931866aca48a10cb54cab865ab213c4cc5b5bc2fa9d92e2464ed4f057ac62ace72be5a42b66796f12e4ec5195750c164ab93b17e6d850cd508522a354c31966fc5a48fad62d2608304a755c32caca2e4d42d66a93554458d251492ae5655d16309e5ccaba7613e33458d214cc454674b1142274558db1d22943554f50427c5f8a50bf39c619510b13a43a4a11b60352c44a8850b1294cd0a919a558d59632e42542c5353057d3ac83))
(br 154
(k 5 16 0x544cb5cc6394d24e454b395729e564af8ab9b618ec39531274dc73969)
(br 79
(k 9 30 0x25d412e629c678b10fe60c4399628233ca323e4bc9b9770659614ecaf2b22fa9398729e0a730c8a94126e24cc718f276ab89b93f34a1cc32ca309755cd099b32222c5594f2b261cb9aa61463045597e13b55c939732d65349092f2ba6d831d3b30e30d5f2d208a98e618cd32a284c088729e0db1565ccc349c3b8ac92620cc5863aae2c45c8bf2a64cc17eb2899a76484b48db23e564ab99e05f24e9995927621c2c47d0812ac379170a327e6185198e65a162a25743552124e276d191723e56429a66cae9175cc30d2719b4ec30d594fc5cc998d51721c4bc9612ba5345f93f61c30c574a6a663186041dd4f4ec5455d0bf534908db22e418928329254cc4950b1651d41fca512a35549032b0224a4553b2f256493b2205598231d0b55c276b998357c22e24c4b8ab18657d7d24ac58b98e922a276499172ba484998b11330c130ccd1aa15d20d8315722e6598b64c3345f8cb29a574a492528c5748b9332d6564a4aa614a2c45f8c116d3548a92515736d410c314f594ab9152be64c418a35a4eb052466a1620c9d8711aa2245287b31cc587f1362a45249d972096608b10c11464dcab97e54c295330ee2bc5cc1fd3326e22c4dd3b18f28c4eda10999652da4950b10e49ca891f2ee4dc28d3b116be84a95e12a28ccf0a554c49559186658668a914e4085495927650c398e90c730c304a30c11dc578cf24c14e618951822c431c930791625086399618eab8a48fe0e65f9b606f2a4149950ee0d26d8a115e24c1549098e2941fcd50bf2c42bc8a92a13c454549532a2494b494127e6588b98228645c9d8811b612a618c70fe2c42fca516522aaf99a27e1fcc39171aa4545f55929a5049992112154d5d3ad6318713f2767585f92a2ac928b90a93544fc2dceb1fc678972862bce7)
(k 9 21 0x29e2ca978979b6564a69212ae2a47587598e1469186399624aa8856c2c4cb24a55ca79152ca4bd411d6564bd95e1d6738698609b6a48a48609b62c4548c715e93864cd334a32cc29252ae56c579692fa5cc918c747c1465f8b916231c758a123e2bc5cc6da5e1d647c498d50aa33d0b0eb39c33c810a11151aa538b92f6142595a70a14bc7387595e57cc30930609a65cc6186b2b6c099329239c8f8a92168b8db1162fc468c11522556923e5cc2bccf2c255ca48a531e28c40a4ea185883794e48c448a922a2ca454cf04498e6d8ae9262464d85794a1b65182bd155044bcd50c7246584548cb49432d570a3282738ae8c3182858428a11522c44a857a2a494504d514a28c57ccb0c72be6d9d69d82e45883798669866a461ac33c9d17d246b9854d2328c30d2f12315e3f8b78cd06a95e28c33d6f254cb0a722e75865923304214578eb0a742c658c30cb48cbf0d322e5f4529231722845392614648ca90a720533))))))))
(br 121
(br 135
(br 95
(k 9 22 0x2b8348fe1cc6087514b24c3b8a48d625c0a93045652d13ea789725e5d8648a536c58c9f86732c53c3b8853341f46d8b713e24c5c89503992a5883d9911371dca48db296112b38cb25e528528a917242828c7d3541f4a5947454578584a4a8e0769b869a9a19c4b92f0a55fc4dd3f16e29a6617612a60a3e16b2145799b2fe07b2254b1621152c4bf94b16e27ca489736c2bc4d8a313e2a4699760bb1a63b8c20ee9b85d8b5b0e5ed1f0a31a61fca586316e3343a8428bb2a43d0b91b64982a4b10ee234cb0a92c25245c8af2ba34c228d20bb2a4698cd13e1a424cb914d2509192a4cccb0b126c09d6b08d47ca909b27c4983f8d610c9695118b2925449794f1721124d9a622a28e4a9820c64b86089f52c2dca308515e5d847c4b97b196ac8a336671cd699f28e2fe2bab3a662aec886598f15e2248f887146b189b88fac63d851c919592ec3487f12a24d4f12320c978ee538a494f08616c9f852b3614e32d6b0d324c32d8324625e67d3313f5ec2663249b54c2a46588d2c65ac2144f0b61fc6aa8e16212e609151926d85257328e564ae93f196a58254930c21fc578a50cb1dc648a9334224968b112610c29cd31b635825d4909baa69697b12d53ca38ca92522a5249aab215e53d5d0b4a6e658a3aae26a9194b2ed170b919a2bcc3)
(br 101
(k 9 27 0x1ec538b705713e5b89d10a2045289f09d24c6aab220c998b191a2d25083bace0f44ec691e44943251515e4d4528a11aa1d45d09993a284a58a50af2a49507f16714e4a9a60a93244f8a11262dc9b02dca38d24e89f1022545286119266cae9251266d85844a94e45c579820a92dc578478931fc428a114a6681ac9d2ce4fc969630e21846488d1160ca6086695e30a29c64ab226cc323e1163045385d2b22043189b15e27c3b9760c0a2a9984d9612b24a862d632a22bc6984a94e36c66aba29627eaca2e28e5449f9a31154cc8b9790aca8e4b4c08bb654a694b23e4584d98615725451d1713f22e30cb594b4545fd831a6b986d8af22e594738a726e47c2f05787527ea388313e2ecb294b1a6284a8a4a13f2768a9811860b6ae8bb2de4b49b95129a52d8509b15e4fc458e72f255c4f845ad62b2605171862c226c9529a52dab0a395159cb08c10fe52c8d04102d14e23c7713e5282bc8b95126e34c4989f1dc5387d354b1)
(k 9 28 0x668438cd2ec4185188d1425dc4a9a61172bce70af22c2ed6729616e2e4518cd17615e589861172ec589aa1761765091719a324a39670d2254334b10bb146309b619a1b6324af1ce4c4b292d0228b92bcb3a7e4eca695113f30436c5d86d88a99a5886da5e59ca8a6603d32436c9d13e2843f8b112a195664578429760ee33837ad21623253f09f58c3082498628ccd0cd19219c2788f14a2756711a1a415e7388916228ca90bb2e436c5d8a316222cb38c33054f0a11822744f93b11a254528a90609b6588b91ce3d814a27e5899a4b4ada9e2b64389faee644495670bb48c2ec612761766092f1674cc27c8b0cd30cd326c22408734d4f15748c35933077325670ad96553c4e92310658c3589356459d4702a55956c9988b2bc5753b08d1e45b8608a696e234b10b7254324588d52ce58d4b0a3ace56c22d310bb6dc1e53b087684495490792dcc88b1a9620c5889539c30a5d9a913e58c5654716252c494a59492764b4589ce2552f14f09b25412a3054f524b292d13e19457986538528a78bb22e28c9788d14a6485d85729c428950752c45c92512f19a14e5c94912a2c45b93b34c2a25cca49352ec4a8a316ed085d95125a28c52466a6a60ca58b13042965b89d172254609490b734c5956739a292535bb0bb25cc199725a9984948b93312628c7715b0650a4ae976b29950cd4d49994b24a13322e3b94a6cc3487953c11e4ecbb25a3984fac616e438274770e64b84bcbb17c4a83b91734c2c44793626a2ec8b98211e304c936c2b21c4469671a62e65c8b12ec4bcc13062545094b06d23cd54dc494698af10e2c459c5397615929cd515916eb58c28b11162344e9490a61949d9a932e5cc498830f234cc112a14953cb493512e4fc4f8699764eccd08b09d4ec17cbb0651fcb184a8d629c2ec5330d1f)))
(br 139
(br 177
(k 9 29 0x12f1b4588a50cd524498669661e41bca90d22744a85d85d99a4bcc10bb42c24d4b0c12e42965d98614f524a094b3ac26c8b12d08712a64496959524589570b147c5046f25e48ca709517f524648a597647c52cb125e0a8410a713734c27d434cc077274bb1d61fc5bca10ba1e44d8930d222c4a8b11926d83f93312a2caa48851aa4bc9a8a51722a53f0bb1d647c3c89b25e1766d8b127e478ae89f92f08534d4f0d328261cb09352ae49461a921a6525430772ca998214ab8fe4cd7f0c4aaeb383b94b19f2ecc10c11922c52d1571522157307b2924b467cbb47c4fc234d331251ca084699227c538b11721a4176669821a6359265f834cb91aa2ccac8c91671dc978c325a14e2925f91512a2964992f304116a58d32744fd1f1b66b812f324bb172438b106f3544a8790b14fc2c43c9d617666810cbb152524bf39c30a2ba8a8cd186a78c292d51c67d232b20bf53d572a630a8f8cfa6a25a5982dead8b1614564eb4fc63d3329230e1bc4a8a9036c54b3e8a97e3346989f1cea18ad8c10b3172738a7112162758d71b60e756cc90b492627c4e8d51725ec5388b1d63786d9a611e5f89a29251c1765988f53c9993f28628634c4a8eb29c1dcd719c0fc2fc1f9722ceb089529251c5cc4a91a15251cb11591dc1dcdb0db09524c648751162c4cd12f0bf4fc6b86da9e5242fc3ba8eae8c09652ba1dd331734b453c969972c259cac897aba4d4a494303715222c6d92d0fc3345fa7e19aa385c92f3544b1671ae34c739a113e3255326caf)
(br 187
(k 9 26 0x6648d0d324c45a96274578a5a8668cc898925e2fa6453f2544cc5a53f5e450d6113f0ae4dc2464a95e68499ada2faac8c90aeb1655cac84f9961dc32d3330e2665091f0bead2578a5a5e13730e664c097d2da2752b1694bcdd857b3e645a518558412a65a7e5285989b97e64cd49ad29e2b697855312604a5897ad26d4aca5a2ae4fc585332b622ca594313f564b38c31821d4650a907919a2fc598b927c2fc6687727e316978b30d32bc6595b14b4046b86985f95ea794a0a197632cad92f1ae0ee578359665288d1d4274c3035ccb2945f8ad8653343345f88d14e5644e8ea27e5789690a498c15940cd1532bcb3859a961ac956542bc9f1764b44e8c31624bcd98c90caa08b5899ace2deac834daf52c294a10a5356564cd2c230c60a92176664a794117e1d6458af15316b594ae92f1629f96149439cb393f12e63c9989195e254a4873a964bc6b89f8bb10a25cc394b2fc4f85785c94e0e43f85d17654ca594925e21c4b88b13e698c30af17e608574a48e752c52d2d0ead0827d4b11f2fc66c750a559c4fd230bf35d6b3542fc3249317618f2ec24cbf25639c15cd714e4bdb70bb55c27ccb01765faae32d431575cc6b99725664cac94f2ba5bcb38a1a5e3365bc49a7e3acaf14b5ac2bca094f2965bc5952b0d74bc644772465ac39c8116925eb68ab96f30eb089196f2b253d5d62c4bca195915e60475b4212663cc39532ba50459cc924625ead8b2ada2c2958814cd15)
(br 192
(k 9 27 0x1d6658b317612a6d8b71ce2e653d3510a286b28a1935354d485d84392334cbf17333e34d2b1733acb684d559204c4885aba6955716554c54cbf82ecd353d371570ee2e4468bf17661c6256b21650cd59532824949ba9217e3126d8b132248c4dd532829682949a89514e6f43f96b55c595530bf63c50cb98d52165ad1f34264c5055b1d61aa4d48f9415245cca0ade494e689a96b6a4c28a9a5a1d61a627d872865bd3725c33629ec589519a27cdb8831965fcc49bd352204b985d867c4aa82a79c1172112d48beac22c29a8813043045893aab815ec3a8669829d432f6958a99792fe67492985322594b596d256584acade15728634c5fa826d8a99573ac48d5d4540db07755c958d74544a98f59c49857ab61b64296d2d6694528d515b4dc4dd430c95846846498f15b5ad2d26a25a5f4b395d28236d4916f2ae91a6614e0cd27c53a5613e499af2b613e6b85da921ae7385d9962cc1ae34c892b65edbd06a93e6084492563c5bd2d08918f3ac8f09f2661fc928e72926f426646ade22ca98c125ab082145085729c618c919a2ec968509661a64b4d70d3524162418b3234478e753c304304951b6334c38c924a39c4283697219614c5d9870d635c2d94a2cc4b4a92fd4b)
(br 167
(k 9 23 0x4b50b11666c428b914239c22c9f0b32dc22cc328656c2a44b0cd26d3f0a48bf4b4e695d22a50c458aea965d85f8c15ec2e42fc6255704f52c8a8b72ecae8950c11e58b0870c259c4b58b13f45435c25a458bb52c978b315c27e4585392d52c9785611610ea59571043c8459624e8594a5a5a5bc598932925fc4a8b11921e4ae8c117e5cc6b9b620c5bc55d3528e67ca18a993619a30d7b2ba2f639d3f2462a62c59b04dadeb38bd97e0c926d2f12f26a524a192d36c56c9793522a50ccf88f18651c9695315b5ec50cbf2ec624c29831164d4bd94115d5f52b2bc5641b43085d0f216654a7e2ec588af14e20c9681eca70fe254a59b609f654c294b169594a988d162608589ce2e452c5d9aa758a589322c5b8c32de41953095a965cc4d92f574c78a18b616e5082148347c2fc5097b16e13a2854b1aa21c6d0bf23e55c4e88524a3545d89b116208d7855cbf186469535242dc5f88119a3044a9951266d86195d2de4dc5f8db05c8a12de4dc36acab497b26a16eb9b0a2e64d4a08ee1266b83ba4617e5a45954b0bf54c29cb126a1763b8d74b41b45cc5b95d20c594bf0ee5ec20a2a14b2163689d14229458a7e085286ab8a199a1b6b99b113545475866943256bd89a98617955c7912b5743ad3f2bcd3)
(br 70
(k 4 8 0x1152964cc4097d26e5a47389f)
(br 182
(k 8 26 0x1671621425d8d312d274b089694910aac89799214a6683497e27e172ab88317e9595b30662461865943334ae98517664cbd89fade176b395e2a65645d96f31e65cc295d31264cb09a62de66cdb052a7e9785653f3ac4fd3704bb2a584c99b54b44dc59d4727e15e508eb3542bc5f8851d62ec6488913a4b5415a41492dc52a7e1629994326e504beaca28e45455d5d2b22ae6992f15d4cc28e52a6e26eb289786199a2fc334c90af2464dcdb96219abfa7e26659c6d959525990b70652bc2dceb0eb4ac4f8a19ce13f3ac579965840f6528b116e454bf0872ec404b493a2e4142644cd9792668a92f32432c224bf4b42bc2fd3f0af4bcd703f97e1f48509510e2ce5d9aa02c9964a8cd1ae21c4e8bf3223ac5d9ad05a2662e9bd10a5f4329492ca4b46492f504a913312f29c4a8b330623e588599b61763f85d9520a09aa12a528b934c55d652fa454bf07335c4788b0970588ea5f4bf4fc36ceb0d333461)
(k 9 29 0x19f32e4f93731e26a5a4918c12b64556f28e2d25791f05ca7e2fa4fca50ab92f50c5793f0fe35cc397913f56c4fd612ce286b98c58db0da9baca1964fc2bc856f429450d6525e4dd99025a96658bf1ae714bd89b0ee5fc8f8832c222c5795731a5284e8a54fc644854b426e54c228af0af4fc56cb0a8609f14a548fa16925c71097112144388bb0b313f2bca50ee11266852b28528aa0b752c96ae6204618c91945fcb48beb622c2a18b7a965ccce92a25a5bcb394326e29ce29992fa26ea5a8e0951722ecb7a6e24c918a91366649f8e728e22cab8af57431a548a5aba2e4148c32c254d49073aae11ea593f1432bc2bc7b13e15e6b8d316e2fc39c950a913e668ad864ad25c89f94b1725284fca593a59c669869a8738659bd1b61dc8f9a6524549471162bccca4a08b15e5944797b1a64bd432de0af5846997b2d648c4d891a86116e68cb4fc4fc770619965cd474555916f05f5cc27ccb26ea085bd4b19a56d33)))))))
(br 115
(br 133
(k 7 22 0xb185397b19259cb79572c62ba2864dc928563eb162c63794b0aeac6a485393a4b45442e91524a1bca592d5045248b0b94fc4fc36e9f97e192ab853cb93544e8d71960de2fc5988b0fe5d8ae10a1625f8ab2568a88512a23c3c92d12654881115324ab84a9661cc11a379251422c4498ab166204eb13f25c2ecb91161762e4459aa2746b8da1d62fc83)
(k 9 32 0x14b0be2bcd398929a50cb095b0b129626c6b8cb1fc4545889d30a2146a94b15c9293b4fcc797b0de27c29a9fa4229c484a5aae15ea785789f1723358b34219a418334b713a2a44f92510629c598cb2ae2bc5c8d53ac52c22d1508a2ac498b9152194cf8850c3254c288ab9a35430d77106684c786695e4d492b221aa1ae2ac538fe27537062cb715e2ac9a9161bc3d9972b65ec2bc9b17220c22d5713e172538d5196b385c8a70a755c3089f8b70493ac3383e99a548668b1296928c32fc0d511a4ac4b88159c518b327e17c928750fe2545594b06f3345092d63c5889d0bb30c29e2e47d0cd4942fca712a2046b85c98615296861a7e17653c9d564a08578a72964ac9293f1152fc334a90af35c214b90a49464085c83a9466a83b8a118659cab95329656c52d2512e50c5384b88617e64ca91021549689d2ed4701b45da2a2cc454650fe4fc6f0971664aca701d5151b44e8bb30c5c85d912169186152538a12ba8ab0a27e115505630835746192d14925c7713b17625cce9412b21e4c688913a2a83289d1721e47d14b2de4fc4485da9e928ae94f3526449f85709d5644192d292409929781525395e13666864a4a214a581d8a310626c3b87b1261ac3a9350a08fe6683e992494bf14103788b53c4195d334928a715e284469d614e404359371624d49296610a10a549721410fa5f8af07729c7588b3540fe4593f32c32c518b115e4e859d4f2422bc5086b16252c2bccd0cd32c5f89b9411164d4538fe5da4608530c64897142334588951b719a9f85d9aa0a72e4648a14944fca913f17e3345da422922924953f5e51f))
(br 107
(k 9 28 0xa0a2a29429e8a8a55a44f92132a578a31aa15e5c8ab17e15e6995314f52c2a4a0a5a25a5bcc30d525aa48b183254156c2b86b1863b8a09494fc3244dca594eae857a4a29629666c53c8b24cc39532ce13553c518c319226c3793f16d4853b05faca2b6ca8ee2ca157485151aa57822a5789334e27c4087529e4d452aae28cdb15d13b594a696d29e30c5c9a1102294a4a5e2d652ca4a8e1aa2da13e2293a0ca608c90ea234b28aba96294cb0b0aca23455c9526234c2a4b729630c5f94924a4d45c8a564461c6d853d4b0d2a9e9d93e1b63b9bf14b29e494d1aee29eb385182bace534af05393e59d6f0db0c152c909670935954909b0ee6582fd672c211a648d32921d5410b395e36c524bf26a28ca7a8e30c2fcb296b19653c5787f16528cad9671869fafa4b93b0a554c609bb3521d43996f282352b284b977584b185536a17ea893516d524c086d92f296a78b29512c232e5f8d60ca618d28d518658ca08a926aa3a5a15225a609490d5254274750519265285297211a6485b96f32c28d254dd33121051851ae614c9298f4fca78d32ae2669092659cd08698a324264d3b16d2ee53ccf98114e55c69967186b7869a5e2ae6d8a0898ad22ceab853146484b98ae916126484978bf13a9f84a8b309d36c4594e069a9e5dca0afa192ab8b92a6274989474ccaf08d16f29c1fd3731e26e204468a54fc4cc9310e6585c8abade30ca38b986d4fcc786995127ea78bf0db2e629ca39464bd4b4ac64c6995706153c4393f0fa1cc12a909862deb585797e25e92a3e29655c29ea59160ca9b8671362762e4d30e61fc12e52a92097266549aa12e6484b864a663b822c6a95227d2d07722a4944a89313e558a583f9165986992d30c4b4294d32fc56448495853aceab99617e256ab92d47d0b)
(br 143
(k 9 29 0x10e13e17e2849796916262cbb0ae4bc669693164ad572de5249d95e23c34d7728e17622cb70bf1a6274bb8b10a62dd230bf25e5f4498cd12a2844e8b72145482f69796b33e60c6f0bb2fd2d53c316ab8cb25c2ec61021466aae1dc5089d0fe2ec548b12eea792d0c26444788726e758e686686691619234c4996e2a43ac45966a78e68e616eb78ab8c225d3f0082528a90be21c91b16204458a113a15c3689514912b0292fdb74fc41a9e32c5583ac7f17e2544e92f1564f85b92e4dc7d059c6f03b88b1aa4ec4f8672ec2fc6a88d12a5995e20c15e52895142274851b12a42fcb3ade18427c45a7e0ee4789f85daae22c1bda72de62ca48a11625dc309a615233427c588a11b44a85f966274919491163ea9e25c55b0e13e14a668699622cc579470c1aee4ed3f13f0d3594b70bf32c53d7d1922cea492f494564a492d02c5b717eb29a5286534a88652b219a428812d65253f16951c10e4e8a117e2c464b0a1855a4b992b19a2fd351aa162928254b11922e41fd2526abe9860b717e2f651cb695e3549a861ac6564a4a7e186b589f8fa15e918b2a4a684c58830d34bc9baf216e1594fcc096f17e354be93b17610ac292d2926185b94a4dd2109b8b7b0a588a910e162968588d616275842cd32f651c578970eb2a4bf0571a642cad8b31962dc950699431aa59557157644b59834ac2e4b48a38a390e5790b0bf50c59d230891472fd370bf1ac2fd2d14226a2bd912765d84b42cc5494d2ce5797634c61c572f24949d92b4bc4bc4b45456b2fa5f8a8a9e495490a52d6354bc89505794a2dc3a8c11a616e4a8c39aa5f861d4d4ac354c3484a7)
(br 69
(k 0 0 0x0)
(br 95
(br 151
(k 8 20 0x14652c3a84b485192234548b9224428c5ae629e2d93328e54caeaae061294648be0862a4492ec4cc51a7e14f4b45653f0b93544aa9227e4cc3a89a1aa15751c3792d1dc6498216527e36c852661e45893749429e6d90b12a1b42d85cc852245c94118623416cb11826984295d14a28c929330bb182a48c33344cc968acac626636d4f0b3aae5944b95d25ab480e6ab94e2c49fa5606753c3f92b27e29ea39155cc1060772ec4fc97306c39a10fe4aca3ae629c99a4a04ba4a59c4554c5ec3a8bb2664accd0b130caf0a90a951c3587b2162ac3f89f2664b4a586a98224a5884a9b612a3543d94924a304b290b25c36c7516533469)
(k 9 27 0x2bc5941dc51926052a794731e95979051926b585312b19753d5712e0a0aeebf9912f65e4a996124665c7596329e09b3065b4b5abaab96728608526c9718f4c53305289359429eb98558a654c4ac6f1d625caf262928352b09632ae51d3318953d2d1862664b4548c939a584a198f2624aca78989262550b11515d28e28ea08a38b3a82ab93524a1d65b52b2a612ec78d507f0ce4944da4650c5fd2d4cc42cc32b26583e8ae89729e644b1a664b4c493128630c3a89528e2a26a9252e6a48528b28cab6e4987705294eab8ab8de5dc5bdcd24a3acd094705732c55cdb0970de0fca399511a558a928e2343a89705290a5c9761632a44b8a332a4b4a70369123f84299a14a534c90548892146493f1a636c4d1821121dcb10cd121654950b925a1d41fcb11a42ec348c11a54b46489519429c5d9510b1304a987519a12a6986093e1829f85b8fe25c6d9961762ee53cc095d1463346481f0a62ce5d8db5945dcb1262928b394d40427c4a88d1a61a65c892962304930bb09f12a608449620ea9689694a2baa384a9966aa661a69a8498a726634c518bb2a21d4648b9162614328851570931725d8cb0d325417ca33541463b8b32942a434d3349434cdb48c0f21dcc3893294544a58a3176564c48bbaba5a4a08609a60774cca71490a567d4d594524998932540ee32cc0b6e34cd0b0a0cb2a299a4a2a234c4954b196b98cf9590ee758355330ee2a52d42d37))
(k 9 30 0x36ca71262e54f16636ca586b19a5ccd313a3ac5947d1522e4608aea762e690852ca755d2b0d323c648a09760d23792d292089454192ab8574c929cb312a2145884499a2ae559251721826a80c926c538db1bc2148717b4ec0fa9e54c1bd432de2ce92855c5396d29a648d5504478ab2ec2ec969732561bc4183799a69a5e165324544cd17224a698c10c11a64a92f12f0dc50445095aca26e2ca3b9a6154988810b12544dcc114a1928a9351aa539431065853307f1622749699f1360de9188f17627ccb0cb82cacb9b650d411762ce4ed732a6979352d615d4bd251436143e94b1965849707d24a0ee57416e5287d05496e928588520dc3799a16e4f8b29461964b91526a16e494c917216e608d50b70ee699612869984511e24a55c968cb0d62c44996b29253c3e9232cd3f0c22665a4808c1176274428b125a192a79862ba4cc4b4c291524a25ab99612ec4985592512a56c4cda52a258d492ae48c4193b1d652c6585794b4ac2ad3f26aa390b))))))))
(br 117
(br 149
(br 115
(k 8 26 0x18eae94f12a6647d0c22c68b85898629c20cb10f6618b313e53c378a706b2142c59f09f2ec2c59114b50429c4f90e4e86395215f30c6394f4d40951fc3898645c8f93f33e4d4ab9160672c42a95f0e62be45858a7e1ac4488d10a31c18e5b9426a8618c19765781264288116626cb195113e53caea961626a85d1522bcb90af98e6dc4d9153162bc4188711632c7908b0b91f422c5d824c9553cb984a8fa6a97d2da1660828a88b176694ae8af30c65851ccb1661e44d86594e1163a861ada2bc30cbb1522e4449620596a4c8a82908458a90f655ca5851c8b14753c9514b10c53cc707f6143591f07d2ec3284a94e26e50cc8aca28633ea7a6a12a2bc9f953116428a788d0c25c832a8230cbf05d97e0bb2fc9f102504ad96111632c6189310e9282fd8709314e54c4855d2dc204670bf1846584598e1528b8ae9761172ec6595d11629c29cb1284286509860eaa08850a7494cd)
(br 139
(k 8 26 0x4e8c34cd812f65a4b98cb13e1e458843aa65dc16d57ca9a82614638a0b162665b97b2d2266a38a0aee15eadb060b751c5398f2ca8a8a095b0f267cb097710e5ecb4b5a15d51c6692a0c1aca1b6b99ad24aa098f58c9a82caae8b36ec3c8952da5ecb499f31e27cb094126aa791f15329eab8326a0aca1c4b088d0f2254d292530a3545c8c710e454b49356441ec5046096e334454cb13358c53cc72ae2dea38a093e2de9a91f3a4274594b707e27ca134c574c709d1ec615a709f6bc548af8f213eb999317316517ccb1576cc57c4fb520a134d951762be09d55c6593e2a4de87926ecf8d09a72826cc9196f26a64d770698fe1a64f92605b9a6afb1e13e1665b84298e50461a9e2c21eccf8870b28ce638532beb18ab89f1532dc4384994e35432d5f30407963d6519d5f4ab94747d4b)
(k 9 32 0x26629e9099d2ae6b42dd410de284b1abe4941529989b0ee6b45d86316629caf07d21c142538a50f61421ecbb24224c4a9630bb2826089d99a16e284579626d8544ae8c12e63e94115d2bc1496327621c5952506e1143090154c2fd4b0af67d370af66c459830cb0c63e93f13f52cd096f31264cb485bb0e58cb695b15d54c9a852c5496e92849b76126908428bf24aa08908931ec2fc6f069a665a4b19351262cc5395e67d3706b59d29a5a4b09b55942dcaf2fe2ccaf857aa664c34ca11654d4c1a9e50cabaee16229e1a132c608a72ae36d5d4dc17629c929771b66b4a689d1829b9530a65798714f2a29d8539aa50ca58b997d4d498857ac22ae4584fcbf1aa4eca5a821b650a462ee2666593e05096e2bd532be4c43793b29e64c308a711660c61ca98af29e1962e45099f574b094b48c419431372da99891aae1824949f51c6140ce5285798529c348468a74543a49091614ab98751472aecaaba4d428eae99129620c27ccd26a5446da4a28e29658d255042be9d88329a2bc5f96929650451cb71b6a789f8a3a421e42a2a3a766a85b84ea7650d653021ec1362ec5f87f48cbf85327e1b6578578aeb4252ca083d9b62ba6592612613a65abe0c269832d230932bc69993296538608b72cc36ca896d29653d474dcc70af14e274182578b904fa96334a117f29d471152ba4cca08d557c588a58e95943a49f83f0a64d45b8af1b62c4b494b53c3d8a330232cc315f2d2694ad97b2de2d2ca84f8c329ea596d14755c2ae1ec658bf18e2bc4597f3665ed5f5942c4a3a7e0a519a6d55f2866c4ab8d554460ca386193e4986a866aca204cf9831d2254b99a128e5dd3b061a9632a638bf1d2335230bf2ae614a194f32a5ccc18e94d51f)))
(br 128
(k 9 23 0xc28bf1471852ac5d9350de2cc4d4529652fc65ad614329d9505398e3e84f94b53c52ca7a760b70e95ac8b1350b31dca70ca96ec385397627c32c6508b15d29c890bb18e20d4f0ab1872dd330b4a8e29c3d94913357455d4f0a92664dc528b125aa9899a9614e4397e9381fc8f97e52c4e8a12764dc638a739c5fca6855ad614e588bb286a39312b21845d94b25a1d54f0fa36cc38d31590f61b6c48bf10e50cbb87531c1156d02546f2fd5d05daba5084999a31253c53c938a91763a4a596b5dc458b130e2c26695311a27e6582b9565282ae4b4a797eb095d15d14a9b9312da99a4619631c57a820891522acaeaca6541dca488b32a4b4bf11a0fa508bb13f2624ec4f9430a747c4b94129e4cc47c2553f2fccd0bf26e28ca99612e656c4695d29e17e54b0a30a4e85d96225a574db0bf0a131cd302548b3262ec9d893102548a113a73a1614b4d42743a8db0a31b45f98504ea4e4a9620924088f8c21275948d2d21dc332b294214949d5d0953344d53312725a1944e98542cc3)
(br 93
(k 9 24 0x6da5a30c9b9a92a65cc5193a6d92119a2a451d4329c56c8f0ee4dc5995353c61c9bade57421454c58a5a5f82e44e8ce2c4a98a92ae56c2a89f2862cc5085f8d526a2ccb096f2ba4ecad94e998cb13508732c594b72ba354c10a8a4a50c29c20d4716550cc9ad60ee9d8b10b5926a7820cab162c782867495929653d473262969d8a393b14eb183327c24ca3aee27613ea38b10a3a4a5f8d52ee31850cb9ad6398929660a113e3b8a703598e4ecbb8a6274438668ca2bc589868f86189086593a8f88fb2a2c4668a10c314e3a8938b14d433449cc32423547d22a2a2929570cd17e9b95d2822bce713628e25a9383f96e21c5454304e2c424c8f0b914a1ed6315224e4e863b662fe558235512fc2c45499617e2acaf12511a2c4a094d1aa49c1f89d0b624cc692d3041512fd7733662429c6b1d24b4a796d13530c668b11aa8f85f87f23e1dc508810630eec38c715d1862c4cd0c327410ca939d230b2a9e0db4dcc70e947c468639722a45883399a0b66089b0a91825f8bf8bfaa226e96853a3e23e4f89d2c652861c5fa6e30cb184ea9e8a8a1893a424dcd50b194917e4c4bba965744d9410c729221c5189b99aa89612a64ccab85fa9e2a42864dd1f2f654c518db305251650469722c55115d162668710cd2141f4d50929422c46a8ce1aa5392d13a73a1629255ca09530a62bca78a39aa3042c68f86515213e4e8d4a5a1aaa78538b326e16c4085d2ba60a96136c88224c116356c4b8e72662c639d3709f61c224aba3e66858ccd29e23e608ee2de5fc4f9a90a610e608af1626584f8af29e58c6185394f3056114b0a718523d5b04e4cc56d6107a3345298b2462c69b9a9052a5a67cb78af1fc585b315b61c2ccc136d17)
(br 163
(k 9 24 0x19a3aab632c9d9570ce1969983f8c35cc10652ca72e62ac318a327ca9863896a9e32cb7a8614f20ce708a96229451853ce722432ca71353049f8b4a5a2e6a497e08b24a53d4316b24c64c530a193e14c3b9861261d5570318c32fc4e8930a6658738c11aa2c6538cb17e086a1853a4e33849cbf10e64ca88932c612a668a90a113a2e46688b214608609aa29e578cb0951824d4668d530c545250bf1825442a4d50c14954b20d1f2820ce2c692a6e26c47c56cb689f29e638638c60a661847cc3564564ae8b12d65854b14b35426c3b8c11626684994f2dc2dd5318b0c12745898f14e182bf84f986296af8af0c3106ad8418de47c5fc608a723e30c3b8af19ccb029c8353cdb1731d236ca5a6e16d15eca865a2a49c969491b658c9a8a59aa99a2e29e45c668bf17b20ce71562e5150e769453c60af218339d6124e4c42c42dcd510e2ac5489d0e765449ca715e3048b92a2c219a73a8614f39cc78630ca2ac438a71021dc6d91761426c12a41a861dc3f99707e2fc574cb15d2dc5cc4b31c6553f1851892e46a83c942204558a912a306d28870ee0c320cbf16e07513a8a9963348506683098ea18548a79624b44397e29e3b93f08349c4b5170b10ea21c668a114e194cb0d52dc988b21b615e6a8cd09565442874942275370850acaf2a58cd47c53c4394b32e2acbf9431464fc538519ce4dc66841a3e928de39c6085f99a36c4e8a11aa2e66393b1861624eca72664b4ab866a7e19a564619571aa8b8a7a4e25aa58254b71422bc8a8a30459aa5884a97e15e6099619a2bc53d272be4b54314b2b23351f19c45c4986397e0fe4e8a917717e2a48b95e18e184388811122284697217e1d4b108b61c2fcdb0bf3342c55312129647c8b84596250c5c8a935431c5c8b711a54cab29523)
(k 9 35 0x1350a694e53c53c969ce17ea489514a1dc61c871264945a4968ab4d461d0b0ab16b2fd5714f2965352347c18691a8219623c5995b0fe2fc6195f2cad38db2ba29647c2c46389529230d4f03494e2c4608b336c47ce745c53c9aa6208b18e19a3bb0e11273853a4a2bcae9a72c255d3b0a74cc08947c4a8b11aa55957276294b094f0d636c24e4b45098625a284c79572bea193f1aa1822746d8951aa2c4508b92ac53c8914f2c29d94e18c0de4482f23e29e318db24a2943993f31c518930a127624a8f893146598af0890a71945f96e17e23e9d8ee16e334e72a601dc93334589152cc53a2e0ca11f304b322a214528b11162a40bcb90c32ac4489386190a5f82594623eab82251f2e6a185f8b117229ce7089126638a49b68584a91f1625245f84195665c45c6b262156a18b30d524a60a9e614bb92d30e1fc3d86b10e2ac0d68b91250c2f14f22e6189a8548cd17e6255f0d64b4d59171941b56111510a684cb92d0d630c770a18c347c47c5fb0a63cd388bb2e584060a2e698c329d4f0894fc5988f949172574a08a525a63c5f8eec583b88f9124fc31c8f1622ccb08bf29ebf81826699f2b231ca58a510a2a5171432245883b9a62acc78bf5cc242a793f2bc2e65f8c739c19a2cc638af162a793628ca98db08f97e0de559250fe2044985597214a58850d2513631c498952fa684c10c710e6191509f9a630c6392d2828b8db42c2243b8e72ba504b09570b931d3b58c2a4b09492ae4945289397e2bc638195612625b8e72e6504a9852a2e0a5276bf93f1dc4d9962ae2d65f8d513a32c49c57d4f35e4eca088315650dab0bf42c52dbd0938ee6095125a1969f96326a49457a664f937)))))
(br 115
(br 133
(k 9 24 0x678bb19f2ba5392b102548692b62ac4989719645c32c9d05731c59ca10bf14e469572a24b47491f0fe2cc5397621c4f85d8a72742751704e9925446394222e57419cbb1161064e94f2be204574cb0c72841bccd21452457c28cc94fd790cf17621c6686690221420452d7312e548ab19565035cbb2741425bc6b97631c4386697e3a85986a0de428ab06790a5cc4b89f97e54a822c44fcdb98b20218e49c4589599a5f8b392e0a962c5586d19a6789d14132c28c8314b35c950bb0cf55c52cbd96f2c623d4f1672fc638598a919624c518a70fe6643c8abac631c5f99209d2ed3714f0bf2ec599372de1e44e96114f55c639772a25b4aca4617e52c5093711e32cad8989ae1e4ab8c913a4ed270bf2c632c6b8bb0935045385392729e64837a6e14ed093e0bf58cc39532b657cb78a0a9631c939a1102565170c705197e57c6595b2ae2ccc91622acb0a7e29e1769d8af85488b5753f22e95a2a17b12d29cbb0b11232ec8b16324c20d6f0a752c1b4418b90f23e8968a349c9f85d9832961e44288d1660c25f8cb1428083c88b1662465d8ea08b2ec970ac9162fcd7054ac655c3c8732be1f4508954ac2ed1705489517eae95927650cc735447c292308bb22ca888715627c28c639722de54599061cc92ec638cb25c18e648f21921e45caae0931925095f0812ac3c8bf33432c6796f0ce31c3a8bf1921e4afb1a0425bcbd8a32ae2e4d48792be32c61ccd31a25c3a9621532b2584ae845a762fcbb1515bca49311571fc50ca30ab94f2ed150f227c830c708355d2b08d35d25)
(br 85
(k 6 17 0x13a8f8a1093a769a8cd1272c449c9504ba864d496b2a454c31aa30e9286692b32c47d7915222a30c5daba23e9b941)
(br 145
(br 93
(k 8 27 0x16224aa184599a47c5484d9aa29c22d4b0a72dc24ea194612b1871168a93728647c6596224c538a6851a2a64858b4a14292861cc92c65649092d0cb3348107d15e5c8650cf18e428148b935421c418852a43d0b78da0d5685630855fc494369160f6a78ac94f4d453829e59cabb366dd5115c13d1513115d4eca397922e354a7a1e30a684db9611929685386f29e33c9d0969aa6a8590ea2044e8c916e33c4487728c9a99107b564539171861ac4d4939153a453d1f0a7a6a43887850a6a66826d512ba9290616e45c148c307e0e2458c91722144e87b10e29c29ca916657ab61162c46a97e0a0ac649cad95315d4dca5a2a5446687517222a3347494216e9a83248b0cb26c6355116e928a892528c22ca712522e2ae26c8b07e1146184d94e2dcaf14112b4948b91f18621c538af15445d2d0459362fc6587510a2343e8b909b45c8f8a73547f)
(br 101
(k 8 22 0x548504a38a122c1643e9411421a4a916e2cd1502a9464b4a70498a727633c4d8b12a41621d58b50495064a822c49d09522a638a093f12a43d170a90419621855d2a4a0916404388750fa1525088d1012cc4283e9411362cca30a32fc4b4a73542b28ba6a12a1510fe484952b628c9d0ee2c226a1468a9272b633c9d11e1dc454c923e1944acb309b2845f91630a4289390661812d0f18e4fd2513518649ca893f23e2c61164fd4145430d0f13f45c2c52514e214cd)
(k 9 29 0x284649352de29647c3987d17e20ca909592a2965093512b192458649522e4c70af1d22e46a85497e2049fa2e1ac1528a8e916e1dc50875172354a70cf49c354ac94b15e324c2874a6a205010cf2c42b2454b194b31c31d352742840765f8c722ca58af089079254548548ce6a89d17209d254550933343544189b1d22e4850d509513a458ea0d52dc598bf1722a420d851f41124a8cf13a2e41aa548bf50474885162308809614d419eb1825454a8e5f89d15b4dc53ca098e2ccbca2a1671272ce5ed9d1664589d13556cc3845b26584a194d3242a45791516218e5b84e99233d0f09f8af3243b8679061925988a96211a284d50b721428453cb3a1e1e43e89d1025c8a597e15e2fc7f0cf0572fc9507d21e1d411495334a728c2ba578234638f20c4284b30da204678612a26043e8850a13344543a9625185190f2e456d2b09f97b28cbf4941624a8a70950e215e9a84a91e0c28093a14c14ca30a326c184650a711e1cc809461fc4791f2fa5e4b6a1e146d08832ba2b61c45895e12a748591d422a58b6a32ad28284878da52c4d87f0ca184538a1946c28bf06d050c9d23e23c419029a8bf29a648588c91dc53d270af4942424e966115274a592519e47c7488a8952cc1364793f15e33ca30d21923098e32a2bc29ca124a2dc28c8116219c6499a14b0be57464a56284418cf23e4941ecaf32612a4783f90f19e4d84d94629e3b84a97e12a28c8d09b1a72cc5b98e458538bf0d22dc578cd21421410a3a49b1421924e8a331c1e9272e4c3)))
(br 101
(k 8 31 0x498a70eeaf8bb2b608b2ec5bb161463245089710a5ecb38652562dc52c2552b2745388a8566184a8bf8530acd5af21652baa5a9222a55c10428e8aabab09790618c9584bf09d194484770c34c52713f2c635cbc89d25a55cadaa625a13a9395117e54ccc92b15c57408245ac2274648b32de23c4f9674547487b2ae041454bf26a2ba24cab9365e458ca72ca18695a964b5950ae92b15d51d632ce55cd599917e654a992d2f224e4e9060598cd52cc3152354638bb47c4fc53a6e2a23429d9472924fc969371bc28d43051962325252820c713a13a5d8792ca584939491654b44d4b152c52d431576645045a49d25412aa1ada1736ac9b94928654ccd12509f50c4d55b4fc274ad94915f10f62d3f1534b49299956517)
(k 9 29 0x14b1634bc9f52cb696126a2fcbb0bf3342ed572f617632660c63a6e5782bcd72741929792512a354bf96554c4d4a58fe0bb25ea5b0e25e87a2e14ea68a7aa225e988a5867cb989352d1715e544a696d262458b9881176a19470a7053acaa58610f22ca548b292625452c850bb31620c9d117334334731351fc4d50f0d54851f27e1160894b4b39152ae52c4d89686a9ae55c8a94b1664bca192b2420b12755153c2c4a8aba5d92526e9d8ac9371ae939790b991f13a9d8771362fc49d4f1262c666829cb92c221c74967116284142b2a3e26c5f8cd21450c6b8b319a2c45c89db0a29c4d9a517ea597905da4e52d1709d90f53c35d610a71d23b89b17e14ea585f93f45cbca6a0369922dc5386927452d351d22fc668ca23e49c909471354fc97b2a13f24e5453517b6d447d8b13f6944ed5b0ca1dc5f89b2ba4bc49d170a7a76a592a0b153c5389b242194668c92c6092b698925e2e6ad8774544fd2514b1921152dcc38a5a3e50cde92f2da4ec9d04397619c50cb11d22cd630bb16e4285db3210aae8bf2420872ec2995d1363a4908b10ce2cc5f925286286b1aa20ce43cb928e0a593a8796328e5449281ad4b454ae84d91f2be584a387f24c50c9aa2e23e7492131c29a2c48f8b324a5ba7e28e2dc408b194247c4299a2a22dc9793b27e2fc538b324251ca195e9598616505792a4998f4ad41)))))
(br 133
(br 107
(br 105
(k 7 22 0x5294b29c5c9950c622c18e53a3e4bcb794f0ea13a11a528a791632c969761724ad2509d1b43a43a8ee1952ac950ab27c28245ca78ab8ee4e88707722e5755925e1349294b1332e49696607118e2ec9d16625465a2a16612e498952fc23e4e98613e1264a88a91f12a654a492d29c26e6594f2964bc4cc8117e5249696625e1ad2509d2e4c1)
(br 99
(k 7 16 0x13750424d5d2944dd15052a964ac978d526e8b85294960c55c6a8db0f23985d8294bf2424c49d8d5282498ea0a924c5f8ab019a2eb191f09d22c2a58325424c959150d659c58d6113615c978db29c1dc8b91f4954952d372a22da8f93b16b49c6592b2421364ac9d9411494855705fa6ec389d94126e26c958bfa9647d93075196c18928774bc55c458a48ea29d2d2cc2544ad3b14b24c8f8771512e4c3)
(br 93
(k 8 23 0x54c99841a823b94b06f1d28f88b2fa0cab584e9251361548a90e182a485d15d2b25a4a494d2ca21c4595224e524bf03291f3a42741e85d2e42755913622a5485911223493173152968618770bf4b49993b0bf24cd50a08beae652c99a2a29ec28bea4e47ca492d4842cc9087715265824c7710e23cca92d2425bc658a497347c750a794909ba5a61cb7ae62cac284929a4acab8a71412249d36c0de418418de4ccb089b2b264c7713c9589087706249c2a88d18c18c330b98ee2e897b0625e5984b9161732ae2cc7736c25e4b48fac65446d9a325660c9893721c33ca791f54c47c908cf32c36c8ba960c21bc5455726e664968972b245c1dc5513a47c93090a760774ec499253324dd3313b0ee3e8b2a9229c274cb07747c274b90b922c1dd513a415110c338c261c97859a5a262549172fca5)
(k 9 27 0x3a5570970e91029986d0d66491f0cb1566149589322a61853c8f88f10e4ac8b8c324cb913312e47c4a89399e1244547b09693749cab87712624e409a5127454958b2b0a19e3091f24265832c5394f0ea9394a598a486789f09253c939d245c348712d623c1d24cc531121d23d8712e42e46b0ab30c3a8871b62548b077174b094132a0fc4083baca23492a6618c4f8a7106292268968ab2fc4a84cc274a52b23b96619e12e33a3e0ba348968378f2498b914b08b24c538ab3542ae458690ee478cc8ac91f2c24b99612132c22a9092f32432c9517e27629d2d0793542344e88305322cb949ca908b15708b1752d2fa324408db1662964985ac5388d354d089d10227c648db2fa998a592a116354b1a760b2a9ea5a3e12625aabb6a1662a89999629e0fa4985497e17e3588f03691f094ab9161529583f8ca0d224c4f86511a32c9b16129d2514b099a965b4748a713327ca08db11e26e5f93125a45c9316f11e6592f08b47d9517f192584978730fe4dc96b0a26e0b93a490a664c4438ab89f27623cbb96713b29e45a961266d899a2e2fc2fc5c93b1b6b18c7a5e8a836c9daca4dc9997d2f232c2a9312ba5a44ed1529a53ca489549cc1))))
(br 103
(br 128
(k 7 21 0x24e5292f1b61e4a52e6ab8ab0a74fc53ca319624e5f85d93b24e28c539661765252f33eb297e2ac98881214be84593f2944bda516355c4c4872a455cb10251652fd5d0bb11629c8b95d35455cd30a795727e528a31a6504ae8aa30c55c588bf0f21628f8b32fa4ec518a92543245849b842a7e4c49d89fa82174a516234c2a8951861a4ae99a14f1065046998b0d21624a8a92864b557096b6e334518b14fc618a7a4e684ae84d0a932d95)
(br 100
(k 8 18 0x5293f47c5189726e29d650aa14347ca492f49490933121106ae849459a5e3a45d83ca6e27e8f8bf2421570f258cb294a66814a99aca4e84cd3f2c614a4e95d1d260490a923b84b9731b62fcac96706267c2a8a34b424a9d94312153c9f8a309a19585029c5ccb32945595b17e31c7723e28c939850a513a1acae96928249c9f8a34dc4cc4d03f50d951730ad8ab2a4a524236c358811636d425d850aa2665192532c4cc4d8cb1062e65c92709b1965d8cd18e28c29e54966047a9e29cc3aae28cb493b2822d8ac97e50d15)
(k 9 31 0x548a519628c30c8507215428c9b8bf4541b5850bf4946d8b098e23e1341dcbf10a1a41c8db18e25a5c8c31565244089399612732c7f58c0cd18e34ac632c518a893a25c4292a1160a749429c851174cc2e48f94a23ead8698651b61a48f12d50c29c9b0b12543347f09f19a2c4bf11f286494ab0bf28c49c584a332d6316625c830a314e6a859453c53537286298ab214978b30672944088d33e5dcd992124621cb38a922e1d24d90a49c478b9a5e34c968969372ccb08d4956ab8a78aba864dd1f14f24e5dcc59a92c22ac49d7318e282b385ad2f286ab88b8b2a5e2fc96a3e4c5630b28a7ae64dc5304e50458cab0a54b453d1f0d5266574aca5e11725ecd91f2e692a921571dc4f8a7a2e5dc2152f10e31c989270aa4b47f0532ae5cc8f9271374bc504d325a2ae0ee979662fab0897927136b1a7633a45c998a98fe65822c8504e8da8f8b926662c45cb989db0a4188fb7611e4ecaba9e58425ab297310628c55896a6e3345897e0ce0534dc968978ce47ca994a0a64583393e21c4bc8f9211b621c9891529e4e8399a923c2fc3d24630c47c9d9063b85448b8a4829aaea791f1dc5f9660a647ccb5fc11e48c6985d12e28c2a4a52a214a3088127655c6a8710ab20c2ac9d21459c8ba5a25a5cc31caba864ed1f04faae58c8b8a1a5a5bc6393610626ccd09d2cc2fc8f8a48d3116544be93110e23c2954124647c9d92153c4bca0a2e22e2fcdb0673347713322e6580fa5989d1dc4eccb17e50cb1634bb)))
(br 109
(k 9 29 0x14e26c9989692326258c612ecbf29e22c2fcd314618e4e83d12729e1e4a489d26e23c4d852cae92759450d4931c0bb184bf25a698711632052f2b614e5989389a2ca31cc305fa5a30c4089693a154a79b530a494c90b298e484690bb334588294c72561ccb78971a62741e86924c17e499631064ac598a313a49c969821010bb4dcc71865cca18870c34ac19a9b8d30fe26e9793e30ea785290613a598b11365085894925449c5fc649268a8a49412a256ca99432461bcb788f2e625c5f89b25620c809960a729e5d8932864944789b2565cc668c10e60b19065388f1829788b1a61664b8b155c404324b311222c2cc59421469a9e24ea488b29cc384b8fe24c969612de5d812e52a0258cb10a7976176b191e186438224d32e62cc3688f11650c34c971361a4658950f2324bf0ab90a2fc6686726e5cc6587935661d7f099a822544d96f10e5ccad94f22a24cab8cb4ac32c58cb1304324959372de2ec4046492d2fc938c131d17)
(k 9 30 0x53cab94e5bc4a8a4a3e55d1f2fa2acc38b12824b49d93126614e47d6727c55d611460ee11f59cbf19c68c8fa7e5dc10a74cc08932fc8715765c55c19a5896b2662145f93e2ac51b1625e0bf52c5c88b1262acbb9932a25349da3eb98978d614f0ee50450933126142968a7b0a2c517276149326538771632fc9195331614e9d8a4a5a8f88b86716b29cc998568c1dc5251f26617c3993b26221cc596629e52d610b312f2fd732ec224a498e56c9b853d1725e64cb088b92f5042fd732b6534504c724236653d5108513e24d3f14f17e5cd8f14f097abe63aae27e64c29c61b0e8f93111f282494418531a131e97a769586385f8af94e31d1f0ae1acad84b4a720c2fcb326e4784988b88b8c76549504aa9a5b4b497d47c5194927627647d850a492a12a8f91a20417e6a8ab2149684cc952745ac638a304a0d43795908a2ac448bb17e18e42aca22e2746540430648c3baba2bea09432fe26c13eae89b2b29b89db6e14ed08570a911a0d32545489f94654ca19410ae958538d340426e59cb99532de6993e1524b8a086aa7e52448d010ae6397e282136998d313a4ecac8538c11f4bb16b176ab827eb394e5fcab94d0a74c429d4909994ecb95b26e14a64829d9718429cbb2a614929ca68a6a663045d92d2fc4cd7349c5bca193b28254caf95702baa295a4a095274509511822c4959862be1764042949393e5f8d512a65429c570824eccb85f9864ad1f0a69492a221ca089f0de50cbf0ee5cc6a9851364ac92957186418c694108aa8213e999a6282ab8792b62021625da861764cc5893a0b12ed2d0974fc0f26698e12aac8bfa4e17e4b49f89d2b224eb290112a3554945ccb))))
(br 135
(br 109
(br 146
(k 8 24 0xcd2c6574a78a51893341cd8116545c334c11161bc892bc6b88301e489092578c707b304368612fc3047d06d20429455c5293319e1bcaf2961fcb708904534c4b8cd14624c5445b85fa5648cc495313e22caf214194578b1a2a1c43e9950c21e4988d222a6583b82996e52c2dd7f2a61f4ca9631164c4648cb28424cc307714b4ac13e5297e624988c0b2a51c618c925e54c2846995326626e3e8c3296142458bf12e28c13e448bf304284830a8a6e51c9195b22e54c654d311652a9e13e2fc529535241ac4dc7725e54ca393129252d8b0918c92b64488b11eac8308811864bc4795916e6b97626e142668509a630c23c9312e33c24cbf09b0bf2245d82492e28c508930750c4618c391e6c434c3995b11e3c84b9372b61dca50a50671e4cd0bf13e19a4da5657806a3e8a991e094931462244f8b708a19a578970e2608518cf1892bcac8d292627c1263047915e668a10a129428c7532cb1)
(br 97
(k 8 28 0x1fcae897254a58810fa13a254b70aa6143089332c458579a631c32ccd29e13a25425cb126c2bc658be1966486582928c2c48306b15e5d84ed4f16259c969b529a4c4d2947246154c281d41a4b11262bc14cbb53c284c90d359d3525e4780725d96d184658958cb0a21a44b8ea2d25b89b0b71246482546484912e1ec269a529a154349852748135c16c518b112a162658813042c249c8b9962c2a396d2be27cae865a56564a98589262ec4cc9595e15e648a39028a85083f8834ac2bccb136254518cd21411e2bc4291508f1a43e85118226c14854cb48970e632c938851a4ac9b10a2534b7274408590af32416e658831ae26cc697d29a1643088125432ccd1942bcbf)
(br 139
(k 7 19 0x2b6b692714953c658c725a29e9b8a7ab20d74ccbb5949182ed6517ea58c914f0d32dc579822ca34c91aae2ba5a45952b24e4b4abb1225414ab692d14249cb19574bc1d54705fd3726a4bd652ae19aae94715e33c938a39635642fcac94f0bb294a58c13025e49693548c398d31614ccb1)
(br 153
(k 8 32 0x12d0f26b8691261ec4f88910a2846985da5614a4d86997e17e6485db6a12d1853b0a53342dccb09f13717e32c9794a1bcaf0af304304304cb17634c25c611121165f92b12f0e649c6f25a5e4b12a20850a63c9273325b87b2a252c3086b1512ec4989f2561126985d9824e9b50bb25cae83e9020e62ecc909d9271824e85b8fe324cb0852fc1f4a319f07917624c4b8a88c26b8cf90a17695840996324b18658672bc2249b0b9a5a2bcbf09b34ca5163182668668959765083589711658836853142604b195135e2bccd83b0ce24c44835c7735e1ec3f88513e22c5789331e284225372ec6983099a1ae19c6594b3243246997e3aaca18228c4e85f92e2849397f0bf2bc52c5358132c53ccf8af4ac4b4b29ae0d753ca8a763364ecb58b299635c5fd531a6a4a6a058a96b086594b5cc959791ae2c2c09371535949d8b185f95e34d5d0c119657454ca395e2fcc916521515)
(k 9 24 0x14620c5cc2ae9d8ea4ac2246512e49caeaca1924081494226aca832ac61542c44b92a1065fcc499524e9184785194220c4a90aaea6a6089f12626a304b10c76143286390a2ba5285f0b11ac6481924e8c153c544830be1629689314b31c9786b2ec48c4acbb59c4ac588b28a8aba6389519a3242dcc10fead827cbb1064b85296333c146254b187110226c20cb11533042ca608ca134304690c13254f0bb2145291e3e85d84481f4772742dca509d8fa2d83e85da6a4985b92a1a424caf192a792f35c658a984908a20c4f92f16231c4a8690b13042ec6099248c658b72fc5941761821dc4d8794d45ccb117e6145b8fa2ca429571a62bc2dc1f4a49692ae604cc8d32bab286996233464ab648d4f5e433c5da2a12656c2ed3b14216e23c6989314716e20c699762bc12e5784097620c6994a0ae428a992a2a64d8698d210a50a9e18235c3486495eb38a785d9ae2dca699b2ce14aa487b0bb284349315743045785d96e4f860847a6a34c8a8cf2c415e588810f62544b97913a27c298c91261ae6086532c1125887515e574428a3a2a21c4a8b72fc8b)))))
(br 105
(br 153
(k 8 23 0x22a4dcb795b16b4fca9861b0630660863d6713e4dca995b0f6278cf0a7aba5b8a993f64426c9597652414ec1a9a14f16e5888b8b732c9694906d2e411a5d9820f25297e2ce32c9b93b2ee45c2fd8333c588cb14e26a918c32765bc59cc113a22ec1ad617e60c528f614e294bb1491822e4658bb69c59c5fa2a19e928c212617e5b8254a329c2fc8d09519c19ea6b5a14a8b9910ee306508b293a4283b92b15122a5bca495359c22d4f0a60a359cc306904f2c419658a2a14cbf18217e1bc6198314e5d859cbf3068bac20a618213e5d87f16257c2fc588ee2bd172c20a632cb70af29e2dc6f24630c2dc57a7610216e4a93b33c1423b8c31313044a94e668454a314a19660861ace6b816e5d95d146b28a70bb2944682a97232c29c8517e2bc194c103b97657430962102668588da2545349195314245c678af0c24b492b2a15e53c574584810d6b297316b4ec4fccb454e909b14d2fc6b92d2a64ed2f)
(br 145
(k 8 19 0x26a14f29d312ba36ea78772b2ad9631865ed3b14f276ab83546199f18e234a796d2baa8a561574c4bf0611762fcb687310a162ada5a2ae668bb19e29c579954d44ad5f2fa1c4bc95d18913a33c2053555cb698f2b6b389a9591964acad9572da5e51f13b0d630c53ca70ae6dcaf8498a74ac5652d0af05657cc58cb13a23c358c3146b391f12b2baa8a7e0bf2dc438c10b5acea88a8a565b4c78a78c255c8b95d2b6a98ae86a88b12a5384a936204a88b7a3e2ae65857b025acd59a118663d4d)
(k 9 28 0x24c13e5b95d0e9234624b90c235453ca329c3d85dae612622c608538b95bc2b8bb074a9e29e4ab06378ae8a71761841165b4a49d21749a97206d24ca335c28c4e99e1d213a16e5656f27ea7a3e0af16ea786113e16e8f8cf26e5885b8bb9ae47d9103044f946a7853ca323c4d99110647c508b130c3044985d84da922c4594dd85da922856b1a15ecaba2e2b2a885d94f4d45b84d4b29365ec2585b2e61ac579692ba5445d9861aea68618bf1463a45888b9822952d12512526d3f0a51868f8a489f99e47c5d92d0b71ae494b5a6a2e68a91612647c35cc34ed531972e60de28cae9952c6a785391f30cb385da4a5a406f53d3b2e647d571572769f8b58d612a2ecbf0b3a6e14a2286111e4c42986f1ec574cb3345443a49d2948f2c620c3b91617453c9b15e1ae26ca314216e53824ca335414a538af1766782dc8b14e4a8a78ac94e588594a73353b0b768c18e3a4388dd9a553c6584593658cb08774ec2c5312923349baba16eca89faf219e928a790e59ca6ab608b88bb424ed530ae5bc4949daba2dc2995736e9b8ab92d2eea4853ab618e379311972e62fc929674fc4ecc329a9785f85f9161a730d6715127e5b8538b73340734d55f2a656c66a4a146142b595f2ba55d4f0b71a32baaf99d0cd55ca7a622a69b8458a71865744aa762ca33e9ba2e1064ec20d5739a2fcd08af17314d594c32a64dc5951724a9789d89f0da17231c27c4e96e16ea68bf22c4395332a4dc53d250b745c4952f3a52b)))
(br 80
(k 0 0 0x0)
(br 99
(k 6 21 0x398a313b2ec3b96315e1464584194e1523186f19e59c3552313e12a2766b82981f17612c648a352c4f93619e9294f0c914e1ac52c5da5627c5b89d97251c53d4914f4b43491f15e2149196730c48c870c34bc668bf)
(br 107
(k 9 28 0x192518959720e44b9492b226c17224c3a85911a23ca310616e4d9531aa4ac4b8a74ec116b089e13a43821a5e59c2e4bf0c918c1164e8933022fc4d8d525412a25e5a4b7274398971aa1fc0d62e46a89752c8b10e2fc690b393a9685b8a747c0b2c185b8b6564968a708aae61824085508a2e44b95d13313b22ca509d1b42dca4a4a7496708113a26629cc14bc1330ee499465485cc4ea6629cd1857a5622c4691f2ce52c6b13b12f4cc498de15e1dcbf0af12f524a589345c1dc9d6dc4d95d29a2bc9395726e56c468a90bf4bc499a331e16e224408bf15255c8b12d45c2bd672b21ac2a4a323e6784998614b47c9b95d2ae4c49787721cbb008b275652a274a66304548d511a1ecb19592be1d256428cbb08a354274af1592dc2746909d15e3da7626660cacb2a0b7292748c15e492827e5646a8523244d99128cc313f45c292254959834cc49ca32a258cad87b2b2534abace10208d24c9996311e20c4ecc12a44b92b1363a4304a70b72942dcbb16528c574950c111424d9b04aa565cc9d91712e12a3296b2ee0ca2983296e0a33246091626c2c98613f2c6549aa16e2a24a8618833047b52ccb)
(k 9 27 0x548a5192534218672fc5b8b10d22bc3c93f12a2b69d830d1f564b195713b29c534ad91714e55c1dc27452a664597625c4691512a27c928a73a426674ac62e6173594928a50f6a492d19f4fca38e92a25f8630ab93a354539261d224e5f94616b58d5923e1aa17e648b11765443495b59c254519860ce1622928b89b116324968a31522c26aa662c6325590e9494af32c56c5fa5e17e4942fca51aa6ec9a89523e1ec8a9852e655d530a333456c618aca7654c4ece90b15fc5c8a92e61465f86915b24c3b9571671670ae95eb098532e5ac3e917354c88930a7069624998d52fc4e82955d26a14eb587111a5444181fd6145455c9d16745c28e54a4a0a726ca32c4408518af0d62fc928499aa6189d99222a234e932c2c65f89d47c30ccd131057ab2575470c2ab62fcc395153456d3b05d1969a8999aa17ebf892a3e28e8b8c32ed230579d20e92de51c4d89f152b987496228c6a94d366658b38792fc65474a5a0f6538a99261126693b0a765cc28b1ab24bd37))))))
(br 109
(br 149
(k 8 22 0x34c5796916e5842bc9529e214ce8bb34a30450cc4aae282998cb0c4a82304c78cb2d29b89ba4a326c28ab8abad232c55d330ee1fcb795d2b68a8a79694d42bc67d570b14cc618c3ae664c55cbb316305470574bf18e5845b8ca8965cd652ae4cc65a9613a14229cbb157173296b199930e2dcc70be3040c32ed692be6ac5983f96e304589a60d7294b98b716630c34895162324bf15d326286ab95e15e22a4e996296050a9669a9e55c55d9f19235c5a4cf89b0fe64cad94b3345058f19f4cc4ddc10a75fc5f8c10bf32c4b0a0aba58c2ca99ab65849a9571dd81)
(k 9 28 0x30ca388526e578891160a749cc716226ec38b792612f31c93a2a0c92bc60864a5e18e3049311649cbf857b0e2e6618609662c563141126ab83c88511633c598a51620a131c3b8932e62cc5893a4189793718215931c57a8e22a938b325c53c29e4b54928233c20c8966c2c54716926ac28a08b361c24c4bca092d58d372ec5949794926a30caf98526e51d0116507912a2cc6695728e25c9319630225e23d63093634599351412fc34c9714122c5b8808bf26aab897b36334a38d70a1324274cb5a432cb49820b32ec14269842aca52426d2d29c60851ca71a45b827453a5a2ccd717e258b196225a24c4bc29c8f12d35c9297625ecb85f0fe5cc5f8698932e626c24d0128e35ca512a192598cb0bb30429ccd1632ca2ecb11840c358c830832fca49930ce2dccb8969ae0a730d672ae26a6494719693a962ae12f19e5386997e305631472c459852d634bcc09bb1165fcb0897b32b28cf0a14949a9150a124c19d14d4f55c5989797e2ca2854914b334588c12ec1a6285570660f43c8950d21ec6092f1860bb275151621766795e02bc89505152c25b45987530a2849a8a50a130c939920b155c585411352ec978851635950150c1125295e1a45b89d504588d71861944a8752020c92de2ec528d72fe575412be15e9bac61475ccc08c92beb08a099614365432d4112a6056d0a51761e4b09422829685d937694a485290a29229261a6a3322fec09632ae16d6bcbf286b285f8bb2dea5814ab097627452c891622faa38a5abe93a661635043a8224af1422fc2fca083094e528a096121429c3d0af304bb0bb0a5284590a10a512a1ec4e8ee418a1ae60f2304cb02c515182a39251a652c428cd1421646901fd5710a5289535a32ca598934a5b50114130a9683b8df99652c96ab20af2828a98124a50c969860a794a0bac092d2da30432a821968a9612b2648a194f2e64dcda86b4d523))
(k 9 26 0x5f92f12f30664d372e651c4e88b26a61c618ac94909f14a2dc5cb3e10ea7859ac616c478bf1764bcc3a9605295332ce909f09f32d4b14b1e41d21e4a98a5935304931fc305470d599651cb29521aa186a589a982182b28895243045797e15e2ba3b97605297657a5e9986095f2ee19c398a716651c618611365bc6d4b985d97e13a618a4a6a2a63c94709d3a452ccb4cca7a5a057a5e60c6588b17e2b66089792a9995914b30c4482c2ac99658c5792616632d5329e9f86586587b1aa25434854ccb27c5c8bb0b663cad87f11ea58a995e13e3b8b9a5e224524bf2c604589f32c20a962e45f98653d2704f94725a4fc32c4fae6a594f17e4bc2ccaf0c620c6188931c294658c9aca2c69788317d30c6a96b2f251c9695924a4dc9a94915e4fd1f05289f09a564b087522a2554b0b61a42a65292547c4b52f0ee2565789f91f1ad692f221cd09771361f961095b026596b0b71342ec9352c2ca54d2d30e2e45796359c126a5a2a16552d3314f1154fd6d05ca9647c7492f56432aa591f2549d14b2b2494658952c25a49fa6a2ca30e14a3a8b7202a993327e1262fc2ed2d172a585295314b594b99352be8fa6e3264bc2ec32c52aca4e8891332bc2bd5314f45454d255044cc6591f0aa624b989aabe33e928770b2a969f8b2aa62542fc5954b2c6b089285b92a1dd5d05d8cb52d4109f59c97826a224b996b26658c9d5943886f0ba24c5c9414b4c10a788114f4d4b08bf0b72241a4608cb126564b0acaa589a92a6643b8308b2b4a4fc5d84a97e4bd33524d3)))))))),
(br 116
(br 160
(br 154
(k 7 26 0xb0b1eca8a319a25c5d9ad1ae5ccaf9470953044486115228e2ca6b95f31e48c7590767435d51117092184549ad2caab9490b0a2e51ca8a5a0d75c4969010c22a4af9512c2a286b8af40c45c968a928a40d2f1b110365475aaa4fc182b08bf2b65aca99572ce57ca295118f41c8185b8819666b8a725e33c388899762ca6488395718225497aaa524b8b2220e44d79)
(br 162
(k 7 24 0x6190b0d71522bcbf08528e36c6499e2cc6594720256cb196b1522ca5d8c946c5cd0b1969b8cd04c88b42d6713757c35d2f10b48c508978b319656cb795f2aa9d8839014fc51ca712b15e8184bcdb4b42028d89b95e5ac5d8db2462844e92d3ac2bc32c299072c226c539013accf93f17e4ecaf8cf25e4b4b7)
(br 178
(k 9 30 0xa92ac2365d92f0e21a44199e4ac8b89586d9ae5786d94e2165f854932284618cd0bf1767586b8bf41c4fc2ee8d9ae16242cb18eb45c5383b99a22c2fcc906b9965b89b842a2e51c5f8a319a2a42890b1066782ecdb34c2a48b9672862dc648d34bc46ccf4fcd70f624c469632a46d8971321c4758a11a63342a4b118f20c4d88b0cf45c2ed2b1928981c4d71928394a25e51c9f9171d62fc44ca94b42944bcaf40c274b305b9662fc6485b99e20e16e8b9ae2ec2b6b9a6e17627e95aa21172cd2d25e26e1668b96119e899470d312b16e1663093a0f44285086ba2634cbb0a13ac44c5b8d33347704e976818ea0968ee6b93b10a2bc156898b719225e5489b1825d89d8852de9f820d171561ae469510c21d43d86f0fe658275131523248d9263346182dc9d1822ec619d60db35c89a0619230461a0e20e5f8899171d658c4dcbf1375449f92f20e85844cdb22e2768594712e22642cab9511126049b97621425e45c9d294166309325843026b8933624b4b195222e5f84299a236838c333c65)
(k 9 26 0x11704ea2e2a4b0b1a15236d6d16d48435c4b8bf41ca68b188d9ae17655d8d2da4bd0b08b33442c838af34c53445ccb48c28e57cd7092334c79170bb36c6992f44c6348590719a50833d0708b8a7156c68b314a2dc909ae28441c448b74ac4ad4d0b740460432cd70a61969588913607f35c930a14bd130cf48c18230cd714e41c978a142c950c31662ac808cd0d72945d8db2464bd0309d25636c698bf07555c8390320275913304588a116630c32c608b11141868b94e33435cd30b34045d84a9472bc51c604578bb32d2b19222e918604d75341862ec2293b1664fc4c8c91b66b8cb40c1a6898db2dc35c4e8a928e2c45b8a708333c9d92312319c64a0e22e75891854a16114a88d320e24c6d97e2ae45c348a714213a578bf09d08a28c67869a2e2bc89246524274698cf42c16e4ac648af604ae8bf186838518b318629c5090740c304484b73ac5453b09722628c918c317e2cc305031a642c4ed071d6404544a12342746784b96e544a493b1861662e8a11792349510a1d6284cd15419e2d65995126e224a3a1624c6b92b0d72dc2c4284d341c32c4b9d6117604c310a2fc1164e8b3324226678eb2ec3245cd1311a30c5f8891d6215210bb1a6668538d740c755543292d))))
(br 128
(k 9 32 0x22a5550f08132cb726a26c958b32ae234d308f8b340c3294f32a5c4a696b136334c32a62769f8ab15548ca389394f21e2cc2993f112534af8b72765391b1532268b9370a294e53d0b1451272924fd0b2fc2ce5789b29e97a7654c9795714250c5591b186324234af2ba29c2bcbf29e2aa4bc554b895ea488d97625ed68aba4629eca85d92f4b4959132a217e34a9792b53429e97a062929b8a88cb42c32c5f9492aa29ca592d25648c309512a653c5b9034d42dca336c4d42dc9f99617eb994716f534b695d28a34c5592d13a4dc818a114d6044985898614d25a514bf47c49d4919a24e8584d4bf54447d3b0bf5c447c9d95e23e32c6692e7585b97112636c42c6594d17344ca898d2944bc8514d52446da12ba1d414929a8793a13a93aaa4b41d5750554b711297a2a1b64a839913264a380ae5d4a4aee549272a653c6da6a13a2a4bb90b45c2cc9394622642c5251734c5548a8d212722eaa869a2a2948d11729a4d46d8528bb43cbf08aa5e234a4889aaa2e28b92d2ea654225350af22c4bd0b2a628cc911330cd7)
(br 144
(k 8 28 0x2aa2bc838831669794b2ea8192d12a24ca88579a657c658539d64fc555371552fc2951f0c933c34cd70892465444a90746c5cc1d6ba92a52c4292d4ec35c96a262369285393723e41ccc96331a5b43a8b717e2aa69995126604ba92b19649c678eb24a6b489923454206a78338b31b313654ca7aae1d45ccab10a28e14aa697630c8d8a3a5e22a2753b1926b8af8a6aaa49c42913286678684d72ea5b4b88a52e6234d6853a9a50c918cf32c33caaaa24fc29a6b8c31920ee698cf41c146a394f25e41c9f97e14d13a2da97b425dc9d92528e55cba95135a4fca78755250b)
(br 164
(k 9 36 0x14a9d93a2165848398d17e216a9b42938a5a9e34cb59572e22eaa393f0d31b6534c38af13a0b294a2542748111a264254cf0c21d46488327e172699ae15e5f85ca0e1a6a18204d329d0f4bc5545f9d61aea888394f2e65fc649632a65d4b09712a25946989319e4bc6ba6a0a5694ba86d836c850db5145150b35c2fe69d9325d2f36eb99633b272cc79bb28619e838839a624cadaca2ea2feb2883a1650c59b3619e4ed53067a1e5d45599b2a6584a195b20ec386ba6a10f594d998f2a6764e58d32b61a683a9e30c5bccb06b99e9f95713b51c58ceb46c34a634a79613065dca397549c5cd35156514a88932e2594a5a062962dc558cf1d64bc2ec7712f41d1f0528eb1928d9930ea2ca6799720e604a28a112a29cbb95329a5553702765486116e3050f0d358cb894b1225543ac750d32042bcb31860a92cc5acd316e30c609ae332264188c996e52c9d8910c230c608bf36c2cc52cd718629c30c9b27e2fc6093b26e858334b18ee5c41dd552763044086518d5dc3aa0eb29bd06baaa1948790717e725810a11ae1362fc694cb16651c759521543a9711920d70db2fc57aca49c91025c4eb1a42875184274c116d604de835c8521e1221847514b41c5f86799a3045485fc7f15e758698a913a2446584297e51c338c916685aaa2daceb420fa0e41844c891152284758cd0bf32c2a50b16530c59429c61114850aa5855d09d94b26e2fcbb9632ba09129ccd142b29b92aa32454aea0ba181114498308ea0ea67b4242cba961372574d688d14a4a859457857986734a59266ec9786d97e61c2aa6b8af33cb08bca0e47d3545c12f0cf43c4c8c917e2a4609831b640d6d372644b18c31d6aa92528a6b4a89612ea53d2d)
(br 151
(k 0 0 0x0)
(br 168
(k 8 34 0x34c6b85db6e5ec5786b9631265ed350d325c4d55f31e176a290307732c5989b16536c1956114e50caa8b69032fe6d4aa9a32b663c9aa5a2c2a9830d032f663c26a35d1336c578a72a6514b694351c5c4226b2a5a1ae36d352a62cd1b16359c2bc5b94d2e6ab847c9d8db28e66caa94b4d48d88d21ea78879034fc53489a562fc34c958d72aa838678d74944ec58c4ec5fae6634bf88d2964ad1f3ac9b80c32eceb2c63346595347ca395527e46c0d64888d2a62e4c694717e83859cbf16e51c8394b43c598878bf2ae6d85350717611f2c4c089920e234538a343c9a99e9180ee9b8679b626ec79632d61aea3aca29eb889ba8a2be2fd2b14744c2be4dca58bf28a6ba9a26e9186ba7640c508a697f12e33d071234fd0b)
(k 9 27 0x21e604a7b4a34c6196f122304cc8bf12e61ca595f1653025cc21e658eb1429188aa5644c302b2a2e2bcab8a7917246b8883a0618634ac0a76aa853842d8133c508d30bf3ac6951312e2bcbc94a054a1e4fda534261cbc99929e4acaf8d2aaa30c5ad1520e45cdc88bae222eba91b35c048cb9a2a59429206d09a90eb664cf94f1924ecbcaaa5dcb196d33a7343ea8e152214ce9812ae304579b92ea2ec5b8cd19243cd28a5276ae832caaa4e32420e3aca7a9a918cf14d5748d82fd4d5ccb3832d4d43cdc97533a59421630c5892b1ae44c5b90f2caa6a8e2bcab87522eca859c558db20ea3883b366dcb186bae23ac36d4f2fe33c274c90cb2945793f13f46c594b594714e878b710305ba4e658eb11230c294b109333cbd93f48c0db17e32d2343cae99528e2065cd0b1ae24e75887aee5954d02fd7335d2b51415b07e152358879024e8c33762de648b314f46d6514e59cab83996f4fc2a953152b287b27e29c6187514225cd9963181554588811922ea4fc4b8a12be2fc608c90d354d0f2ae3426d8afa968b83a8ba16e154eb0d727ea2887a0610f1d5234b42760f6b1a2e1ae5942253f14250d1313f4b458d2b29a28e35c54aaa1131764ad5534c45c50d772fc45c50d772764b4aa8cd15234cc58b727eab94512d53c57c9d8bb1ae9395312b2e624c8a92d27e2ad031032aa24c8a8cd11266cb896315234c6791748c16e589631121fccd9712561dc554af19524c5d4bb29e40c969650bf4fceb0918cf30c2448d9d634c24d2b09335c3051541d35)))))))
(br 164
(br 133
(br 95
(k 9 31 0x19249d7d2e6173495632824dc8b8550a919e45c92a361d4a8996052952d09714b42548b0548a50ae65877061244295012a21524a92f28c2ec5289524e20c8917d1172eca596712a4842ee9f91725ca88b1a3617c5192525e7983b88907b244db0cf03725a6489a14a494a289f25e49cb892153c65a2e6449896f23652c4b8390be544a788b8b236c5392124a2c653d3f12a22c9304595246c2ce519411b64fd2d2642941282aa6495251cb89651843a84d2a22244c88b41c46c8b92515233cb194f13649c8388b25a5c85c8978ea61854846cbb28a4dca584924a528950ea49c1f88d92e1722a84d1921812a4a0a5a544459ae23611b12e2cc772ee534a09554dc5d95320e484939d624a29c4b89905322c32c3cc252346181746b35c494194c933c1947593e1d62549108a1542a4b911236c498751a44942ce529525dc368b1aca27c4dd310a511b2ca5f4a095258ca89250a52444f9ae15245ccb24e152458494d71363cc3ccb192d2025486595649c2a48b13e1e62aca351c35c45a0e2fa5ac2a4f355414a5d92e24a14a2ac418bb2e2504b995513e3b8b3ac622c969272967584b8a330c5742e646c1b09e4c4a91461a4618970b229c22c831324fc3a89f33c4dc67c97aca2aa8b95329634296927514498a391b11b4dc8b92f13249cdb08b254850990d235c5289112a32c9688b3546844b45390727e5744684bc9f45c3593114f46c518c32143688b0d7125224931720fc2685289f32c24c770911a4599a60251650be4948d2a4538590548ca20c1e86d1a44dc5b31a1a6448b90891144884b9251e635c5d9532e22445c8a314e2cca68fa11aa88990c92e24dca3945132244a689a52c112349b624c28c2349f26e29c4494d1662a8938ba09352cd50b888a194a38599aa9683092a504c1)
(k 9 25 0x1b6304ab94726e538951062e44d9730d50ee3245d8c32fe29cb308b93e658a324217636c938b6a82534c59034bc27c6da860c327c2746094128a5c4b28751aa1cc5099628c528c905bcc314a65854982196558a725c20cb907f1466984ba5e2aaa5a0e176324548b925e304809512c65c48d9732423cc58cd353c59c192a0a425148b92f29e4dc96a7e186136518618a524a3552110719624a19cbc99b484448b92a44bcbb1661369b84f92a20e698648bb282b08939632e24bc92a9e12a2cd7309d0b30ba17c9292d28628c42976294db33c25446c4a8cb0b324aba95222c41cc30fe24e2064a97f126504c1044982b089799711a54cb097d2fe41cb39372ae59492861a4e5054b04a982494548551e61d4528851964f8969712825d84482e296b2e26c8d97514b7352f12f41c9b97d1961524a84aac227852c8912f41c4a84aac227c3b9a61925f54f0c10bea8e3f8cb9072aa19cb197325ab78a390767c6989d09d50441ccf0d2b425552f09d10a2ece48d334a5f434cb90cf294608d5534a7a4208519e2494b2fa504b29252942145911a10a488730971dc498b325a5d89f13630c6086906118249442996254304c936cd7))
(br 121
(br 128
(k 7 20 0xbf0a6184468c32fd1f0951dc51861a8e4ec2aa968adae25349da5e0519929693611f5d49685d9aa9b8b1846d532fcd48a326251c54d3725eb389b89785b9ae969b605fafa8f9312e22ce4bd3b33446d4113752c34ca2ac22ea9f8294bf1ad175604cd1aa2d69a8db25e17ea58c0ac22fa9b8aa93558c554de9355042946a94112a1869a9636a4152be8af5dc5545f93751517)
(br 93
(k 8 26 0x11709b2de21e518eb2c69b96129e4b427d2515e14f2bcc39410ce45d2f2962762ce2ce8782795e9793112f51c22eb39b621ea796316e4dca694e02e50f26c2f97f2b636d2f26258ca68cd50c0c226d1732c27c50d2f48425c6a44d52f22413e3584f8a5053284458931dc5599a082334af05ba424bd1b15343c554c30cd53c65a3e2346b2a6554578cb13624c518572fe50cab83092d19a26c518c90da554972962ee1d68fa6e5042a6968609aaa38979b615211b4dc9794a534baa421a64d459d2f49429a9b91f53c1aaa394529a55492aba24253496a6212e3241dc8d29e57498853c8d51c4d8224c91b4134b584510a26c468ea28e4989793e25a9b84997513ea682992d24a0ee649b6878528a98a71cc1b8cd04d2bc6086d07b25c1bc9b1aa08d29ca194b26e3544d8a52e45746089727c15e8d89a99227ca945cbf)
(k 9 23 0x1864a82dcd70cd30c5783b9d658c30c2785492ebb86f0eb18c14ab2a7e45cbf10224a2a6aa8c11aa5d4e498d2a26a5210a506b15315e3551b1d65f8c9069aa6668358cd23659cc69776a42365f9632ea2daa695b1163acbbaca0a11ac7595b45c1ac6490229a5f4b195b1d65dcd496b2ea495212245f4a995b2ce3ac54d551aa5953b17d1865dcb395733661ca68b911b18687a9e1ae594b395729a5dc9d95b29e979964ba6e43c4887b1d634c154c114a2842bc6692a0c11dc9f1aa2343085b97227e47cab29628c6d8528ab16e1b6578d308928c36c96ac223e5c820a9624aa79ae12523e558591a6057594a30f612e4684a89f9826a84aa9a19a5286097216e8b85187718c2549b1210a532c25c530de53c4d93124a4f851d5109a5786b857a2e14a699b65f92614128e9084da5e28e9298f12f25a3ac6098f2c65354f13e6ec62ca792d28656c458af19652c294d31128785b8ca2823b89792a0408d71a6d49120ee4aa3e09f30c5b8699ae2acbf94b1d647c658d62ca535371510a951d610c30611722bc698eb26c5b8750c91d6449652c212aa5a2e25c44ab640cb094724a484a18d70c95fc4f86ba9e5bc3088514652c9b8d30d32dcdb0950c328e3b89f0c115e3544f86595215e619470d68b9311af25a28cb79312aaa08a0a4223ea6826caf0ee4b426d1713e5fc8fa5e061294db0892ac12e9a92128226e55ca7947534eb2fca7)))
(br 139
(br 109
(k 9 28 0x7b16e1425049a8a519259c5397656c2452f12614e53a6a0c84924e5797f12614135cb70af56c5d5c91273ac14ec099a0bb2bc91145184890358ee4b85389bb2e698ad8af30435c9b99e0bb10a538cd1162541dcb70fe25c878cf0be304298ca1822dc304af0af4dcb309126e0ce308c10531956515b30c0e4d288512a334aa8c326e2dc5399650c13559c9796519a514759a11665dcaf05325e5c59714a13a32c5096e05bb024b8264af334528b31023ad5b07f1666184482499ea18528cd18430c5b89926e294d70af3049b10f12d12d2eca094b59c51c530cf95ed183250f1fc6989510f30c29ca10d7186ad8a59410a543d6f0af11a4d8594a093a16cb70a109112e4e981192bf857982282234ba98d2ca17c809662822b651caf176254598810817246999e2ba19267945296a1ac2142057a02c097132c758cd13213a648505812963ac879652ea136b193b56c33c8928e1925c4a3a8634a9b8ad90128e665c90af1470c4931350aa0ac618491160ea5b9c92ba294a583d35c21430c970af2949106996633c6109a93a60ae61962ec9788d02e94e404c913624c17c4d9a614a1cc53afe17f2ec490b197659439a4e061294248992ca678b704692e24cc1099254bf)
(k 9 26 0x3d86132c9b9752ce2e4498658b29162364485fa864dcba8af2ec1849511b4bc418a704d99a618b393a1122840d2658c316e204204bb142294cd0a525e2fc80892196cc84084f976608668bb19e5cc3b8c22ce4e84088b2e4d311b25ead94b0678c312a17e308a10af6046099624c554608a114a2e4554cd34c32d7709b09b2fcba9712e6b18baab60cd32d3b0cb59c1d45544d9a6a586688346c16e65ace6b44089334a58c4189114e224554d32546097511a2945c9652742946094b3245b4618b597e4ed2f41c59814a225971025d4b294109109e4e9765cc4f8c902d8d62ec1746f15e29cb3026c9d192d48b320c32c26c9d16624c3092a3022446489790f2a45c8930b72544491f52c32ca59631728382ed2f1961644989f1aa2645c9072c2254c306104d976224aea5e41c209732c21264e96530419626c6186711a4bc3092a2e45d96316611252c298c31365d4b08cb0ee3583b982698808224a504189b1665292d2ea554459352a4bb12a2dc4f8d30b324c202549320c611a5489913e2dcb91013241362943ba3620c5b88b13e24ccf1865f9ae0618d341c598a114a13eb983a96e6683a95e20e29d670991522cc579360692bc5b8611663049b93a1264185b85b89b2a61ac9f15e18493912089304bb0895845c88f867c9f54c5c92752ceb))
(br 151
(k 9 33 0x9b2fc15ea689b404bf14a5d8672debb9212ae2dcaa895142334609b667cc593b13a0bb2028789d28c1ad2704e8bb14a4d4ab8b75cc2bcc91992023325b84484e8c115eb685788d664bb27e54c2ec4f0bb16e54c6d8244db2bcad98b0af6651b04eb3246cd788d0391365485d9722446085799216d2dc6498d2e28085b8214912ec5c8c9086378ee87833d1b0529b65d97e16e132608a69522e42eccf17e4d5550489763045ba4e27cd705d8910ce25c968c11322544d84f0b66bc4e9ae4181856d26a2445f8c12ac2749d89517e324809532ae4d435d452cc2fd4306b8a32ba1cc3d88319e49c3f89f19a2e50f15e2fc5095b1661dcc309b3762446093b32e5fc938af2b614c448a90ca2843b94e0bb1862dc2dc5d9ae1ec5f8cf1b656cbb8538ce0d765c6d89f4ed0f1a1494908b334c2e69d8691522844f94317ea58b8864cd72e2b2947336254a2a9e47c204b583345c95d0cf5dc5d4a728a8792534c8f95b17b49ca7840a7619e2245c8b717e19cab17351ca58c90ab1a628c274b91821d46a8a517e2bc44857a3e52cd70cf1364ec9f0ee2a5070bfaca2a4cb89513e5e4b894b29a554a39572ce56ca190114e4b4c59771aaa082aca705c55513e2e45aca129cd184eae6354cd8a51212bc5482757328a4d48f8b914a5c4419472ad0710714c2ac554af14a2a4519730d64fc608ee14e5d85ad5550433d2d29619729c9b0ab8535ccb3165296a7829e9694e484db067ae652c41d0f0cf25cb89b32ee62c808a723e304cb89b50d03)
(br 150
(k 7 21 0xdb0c913aa9aea684b89971635dc17eb9826d7753c54ca10b9aee659b629c2fcbbb1e87a6a2a66d8a34d4cc885342544c696d24a555471aa206c18147404c786d8cb2742a4bf0d32250f15164433ca71569a82aa3e3545bace55c30ceb2964dc9093f)
(br 95
(k 7 25 0x6a93f0cb10746c9388d9ae2ecc59452c653ca095e33cb198f0ce2644d8a7a8e24a54ca394324c5b857a4e1526586d8d219e8388d89347c32433ccd30c51c5d94e878b34d420e33caab0229c9b93f2da58c8f94f11a23e4f88798614f23e9a8b960cbb8d534c41d8d2022aa24e5c4b194e63480818349d7d0c22aca19732a22bcb198f2ce5053551cbf95304fa4e5d8db2364fc9b9d64c42f235452a0e1d521)
(k 9 31 0x21ec08cd0254a73425e50311263c5b8255772a6878518cb17658cad99e12a5dc6bae620e5cc35cbb2c662c5bb06196aaa4e18333cb310f19e6988384e8bb3065aca397719a29ccb1aa19e6990159c21e938d3126a58334a5a4e12741c59b365c4b18af20224ceb0c32b62a4b18b319615541c878d316624cb18bb0d3224cd16315b3354f0baa0ec1843ccb29e29cad84a9565f46a8892022ec64ace066a0e619d68f8346879bb17d56c5b8a79d659c658bf94f2b6b0a4e29e4d97310f33ca18b336ca0a6a03b99e16e324a0aa62eaa68c08cd0fe22cb3b3e838db31640443c1b6a99411aac089ab5256c43d673166b86dac603b9730ea664e49834d4b888d112634ae94d34a6d9751aa59cbe98b55cb689aa8e4fc7593729e8d9310648b711219e818eb1865dc60a0e1035dcc5a8e0c32d613a30cae8d533d0728e5dc9516b4fc6351b1b62952106594e2acad8cba3e4fc5c94715e5cca78274cf2a22444b8c10d628c33c2751f59cbaaaa5c49f97d192594578d514665893028c6132d2511213a16329c29ca38b6114a799a2bca98931725cceb047c9d32c928d711f3245c87599aa5a0e14632c9b0cb23e5d85b9732cc3ac19c6a8a92e658c5c87733c4d9672de47c598bb2028d93108f9125cd2109f0809730fa6b9833228d9b60893ac909a62aa0ee33449d671125adaf1756fc49c6bafe16149c8393e0cf41d9f0cf2ccb794b29e26c9893f40ca084a84988d9b62a267986224c595b1521b66086790611629d0317217532d4b17617649c54cc116e14acb8b929619e538a912630c8397735c12666cc30c333cd48a91722ec3ba3e0d71823351b16e1943d89f26a29ca5a9e19e5d44893611b0bb2dd1f34c35d3143d3b)))))))
(br 100
(br 128
(br 121
(k 8 25 0x26a28a578815552f0bf4b4a9857a8e15e519612ba52c458dc851b32184d71755340b2cc9673525f44595327652ca691525c2bc5d88d14ae48cd0dcaaa48c8196125a56ca192b19617e8f88b296334790d72dd7114d4fc5146e48aaaa52cab8a945c9b8514a691a26c5282cea2a2e4b4db0bf35c9d8578cb22cba8750fa22e4e8a10bb52c23e529520a522a5f86d9754dc6193b0ea284458d72962e8b707b11a42ca31c93358102353f32c4d96d2b650c508659b652c5193b15735c5552f2364ac9b89195540c5152d5048f9570bab38cb1362fc274af0720aa2c8930a21c459ca515526a3a818afa17645881a9614a5183d0bf2ee5149b91f1e4668b7167032d67234c093731e47c9a81d0f226cbf29612e668659162dc5195215e5149b91b2ba30c0a8d72821844555716e2aa8f8a326579)
(k 9 38 0x6184fa5e25e28c972ae51c28c97af2124b085d0f22a44d91327e13b16f52ca194d23e1dcbba6a57c528af0c344cae852cc348cb395325e87a0622659853a824dc5b9170659521565549d4d49709e1742a8ee1949390f0e60ae408750e213e4185491613e8b8aa91a8991b2a61560de52a1613a25a8993529a5e44091b23e9789793625e3c94f1120d63f89789795253815660441a2643c4fa6a1524985d0f21d48a8892a653ca287f1365b835913113584c318127640c618b38a753c11a618fe30609d0f0a92dc43d1b0aaa7629ca79794bca307722e0de28d610a325c28c9b0ea598ba90f2bcd711f0cb2828598111b45cb88c30a343c45caf2ae5f88b816743ca31364bc3f98647c5795726e505032ec66855c49850aea12e8d85f8ce4b427c9d2eca38791560c992f59cada8a276aa8a3aae11aa189aa565fca694f10f48c4ac97a360bb1dd2d12f0ce32c5394340c515370310310cc5092d2065b49da8213a234979552062643c846a1e2495e22e1172bc9d2825341a84e8fa20443ca509d4b452dab2a622e46ac215e1426589b2161844eca72a644c4e8ab22c29443caf33453ca19412b6184b09812164ac6589726e5184bc27451ccb45c8d83a93255c9688794a2828188912d15545d8113527caf0879461dc8d8b322e4bcc31812ac4bcbf21625e2651335cdb))
(br 144
(k 9 32 0x3421476a49b94f4555d332694342d4885b325f4a50ca49449d9110b25657cb994b14735cb68c10455a95752f173494a98b92866348f89d3b26657105f97122a5cc4f89712630d4f15e2dc9f8d72d64dc8f86ba0e3cc1b635da920e3345b92d1e650c2ca5e2be928b88751a263553075352c889f9535f46646b8b719e41c57885a063cc9792d51c4dc51c8594b2860eaa990749c48c9310b4549686a52f5b42bcc09e62a68f897ac621692913685551951572b62bea197110b25e3054f34aae9370ca4949fb9214f2165fcb3ae256c15eb88cb302e49232362dcbe94727e2e69391323e9d9ad0c108d0ea498799763346043a8cf176244af07507535d0315232c2fd572fe2dc6188d2465aca5b5251cd58a3a6e1ae9798f19e2168385f8af1e635c3485d1a216741cca9371ae1744e952166488b7091604ec99619e41c54a0619e27e858f320e2bdc913f10335c9792320e2ceb8aee39a5f4799c13b254c55da92b6274b88a96b440caa86b92633c6597102ac6a2a19655c2746d97308935cc68bf0da644468cd236c086bae27342fdd9081834ac660555092184088cb2e22aa58c41089164c8b2a11a275771031f455dad1957244517d27e9d86198116e2fc6b87d15242c65883883ae62bd631633cc58c8b27646d5d04ea06336578895b415e448c08c68625b4753b232cc888393a528c0a5a17e182899b127e704cc8af25e48c8386b9e63324fca192f2bec885d88d5c4ec89d1954108386d8c327e5dc5d923083aaa678d11965b54128e5c48f91b0cab025b4c89472e27993a094be9750275753222aa5e2bee493b34a30249c839732da16e9791b27672489b421954d)
(br 176
(br 188
(k 8 27 0xf313a2cc5396f2aa27e54ccb98b29a514ad94f2aa504a585f9e648c9324e2b654d17061a7e2343d95b0c153436caf2ba5545994b1475042ee9a8b711a5749f94b2aa6051724eb986b8f314e49ca9a4a05794146ccf41c51492a1624e20e36c8594e24c8994b18214612917091504494390fa1225d8cf11316e2ec799172964e87989d53441c3a90f2ba42c8b97560423443c7993a45c2e8bf0aaa28244af176494a094a32a19e87b325f4ba96735e244539230f656ca99071e69a94b2162caa095d0f3514aa8858d5a2620ea99231e6514a5a4a09a51952658514c304e848976225130fe2ac3c8af0aa9b653851a4627e66a6a13548d070d72a41568992316535e5fcba93f2a629c9198b20e56d0f2aa5f4224cd123514b395d33c31a89a8228a858f340c554226549ae1e4495771b63ccae92729e60557)
(br 204
(k 9 26 0x43c9592529eb297e5cc5989f165092a1e46c3995f2fca799e28443c5d95e2741125f96e10b32cb392313a554d68b32ba56ca794329a60cc68a149cab851ccb31a14632d2314142d0706593a6184588397e17e928cf24e1468791b2166b84ac22cd719630c9d1351342342ab92091515a131a8181767987b07130d350c348c1eccf0d21ae4697710f46cb390b0a35047509f21630c4684d15232c969a145c4fc2066b97f1ad236679b718225c305950bf1d45d917504d297524e53c8785b96e459965487b0e21e42ad931360cf1ae26ca943c35ca329e30c35c9107d7240ee5b8ea15640c891661ae43c5b98219e5f8879553362aca19412b645c5b8bf2ec50a6a68433c19e2acaa8a14d4c088b356356604d72745f8a50d75954d10b11292a2628207321eb29252bc5352b087aca504bb14f40c89923216176508918a397650cae94d49c43c9194d68435c879821262fc4b9572aa504918d714729c49d0b07933c891453428b804f45ccb25a2464b50f1ae504af29a14545cbf8cf29e51c5152313e5943d94d29c43ca5029caf2ce8185333e55c6b8a50af45d270cb4ac45d0b10b2465049690f2e633cbb0bb10f33d1311711725c8786b3cc48c224cf2ac27cc1274db)
(br 212
(k 9 28 0xe4668cf24e10412845102aa8a50391e62a5250390ca9f83697e25ca68912aa17e3e89aa5a10f44d1b2a42285f94a36c0da2ec6792708a9a9250ca5782bcdb1d42dc798c31b641cba8753342a45b9020d70041ae41c750a42095519a114a682128d650d728e33c8790715e276a693f2821b4228a523451c878d714a10f4954b20636cae8cf11a1b46682529ad089a9652842ec25a578a908a2958d2825349a844d2521e5342ecdb10b3cca0854a5a206a59075942cac69a13344913b03aa5a5f48994d14d0254d50f20e2344d4cf30ea794b2ba0ea1555524645c85b020cf29a59c968a51021f4aa87f2962442fcf30a536c838229463343cc498eab2892892a761148391a48c8b86d90725a17e6b9032e2654aea163c841c5f92b15e2dc668a75944ed272464fc898b2a822ec878d8a9a45c9698211724a49cdb19e41c5b836c8192329a2947913e234a094617ea583ca2619e6690b15629a194c10a09b6494bb044c15c750f62954f29a9a917296194229a52ba554468c1216635812243026d8a31e655c4b4558bb14e1d444d552ae4884acdb26a19e818f2256a382ce339134d52712b41c51d1713b42c25a4d49150444ca09821ae1474d4c08d124e45ca78ee3268583ca5a5d4aa883142548d895f37a634d68453021e45190729e654ba8a50ea3569692752c9d)
(br 228
(k 9 29 0xba31a4ec50927216204b697722e604669d52822947526a5142fc13b29d2508988d35c9311333c819521c4578879b62260e449a9a152508450cf12742c79844d3b1e62dc3b8931940953508a5d838946126368328395044d52d04584a1b44189311a25c3884508d28c5092d5140b733c5f95236c3893518266836922204859832ce1ac3f87714e22c7d0f62bca58339ae17e7985d91a14e42cdb20e256518a10af19e3886db021ae328cd1225280d724d1317e4d49395241c22ccf08a14a668db0e22824ec9a86b1262a46692d1425789110228c1109305d92252c2a513194608cd0fa22646848a4a21e7984525a2844d048916504339072064fc3c8798db0e62ecaf05733c2fc7d089aea4686d87942c2ec810f317e33ccd0794b441ca116e3aaca08b95e1225d8a32069a8b724641c858595353cc2fd6d31a1e6d095d052a1e21e7991320ea68878518cf4d4859a14b44fd410792ea4ecae90724e45c8d8a094a25c28cab29644c5f90b35c24525032a6a684c695d16e41c4992525a14e42cf330489)
(k 8 22 0x8b8d70291d493907322334ca84d0922a44d4a71b62ec25cf31355152d2ee50c8d881a8e55c40c79a7e1aeaa83299a11246d070c9a6a50cb995320e938519452e65f4aa94720e85aca2164d46092722e51d130db2bc598812ae2a45f90708942c114cd0549463345fb02b28348892344d4968cd2160e4838921272a54713544c1e55524645ccf0a512715e4b49fa6a51425a6b8969b614a898a943c32c87a4622614e48a8e14e16d43cdb17348c79089a1e8d8a396e50c46d070aba2643ca9857a0651c4d52316e41d67040caf21e6d94716e29e5549f8a528e898939562368389d95248ccf1270f217667a160b728c36cd72ce25ca1947236798b88508af2e255c3b8250f233d3520e8b93a5742a4539070e649c899570abaca2ca9394f1e68587999a29edb8549762169685f99e6f4d295d0bf10b3043c9b726a7544084d142294de9a52ba3344928a48d25)))))
(br 204
(k 9 24 0x579ae97850ace48cd598f0a333cab8c330232c13e2b6294cb28c6b8c32ae1949a97741c5fc8dac6839812461963992b0a945c3b88b0ea22458cbb0cf5145783a9864bc4fcab8bf9432bca38a32364ac9b89baca09b2bd2f3cc3cd2d1151e642cd72fc4bc6b9812ae56c4dc979230d74556740c55c2489798732a57cab95b26e4b50310322a6b82c6a199359cbf8932ae4b4c6a2e206518c69652744dd1b04dc072ae294b292b206b391b0cf2744992d6040bf4bc91ace42c4acd713e46ca696f14750caa95b1034dc35c85ac655c1ae8d8f36042ec5745bd5b181554345572bca284ea5a8b86614735c1dc2bc9b1ae32c96a2e46c8b10314514a5f4ae92d2e613461a2e2ac658b313627cb29426d84e89e61c2a53f40cc094d2fe19685852aae24cbe84b9572069b87505cd0331626ccf0a9554bc9632b6534bf9574bc27ca111624433cb318219636c304932fc344658c11222843b94617e6182745514a2fc248b310b19e2fcaa9352a43a8c109d0692a51535c4541f4499572a44492d2dd13)
(br 188
(k 8 29 0x8a8518f32966b94d22e2b660413a1268a88935cb38cd1764bc85a260a736c5f4b345c334bb97328e4fc9b90b2262cc7510b33d570db0899ae4994a2ae2dc5995b0ea2a4a58a319e4bc8594714a534b68c348c9a945115155604af9b61d4bb98b0d620c5b8a51ae19cb693528a69d171652ce2eeb98b72da9788a94630c36ccf0752cc9b95e019a9795e8b90b36c498a92461d45b93f13ac78578c341c1269b858d7d36c8398d26a6449785fa268d83f89f91342cb5864d1721644c5289f27e1980cd0b33c33ca30db27422a858af1d42fc8b0db46c5b94b1170cf0a91dcb2a262365b8750ba22a7990b11330427d4b1466b8b395b2ae45ca598d2aa5b461d2309f29428c9d14b2dc45d1b41ccb097a2a55ca386baaa294a69072da48c28d8126a19a56d451134dd03)
(br 212
(k 9 31 0x4fd950d740c9913a26c5f9bd13e2eca398d44c5949115e3342e8a10bf04eaca6b89695e3a8978668d744cdb17f48c19e89a366045b84accb11b35c2e8cf2462fd07020b1a5c4148a145c534550d701dc611326784895e284a5182448ae98d067a5a2566b907236b28958aa15e36d176d417646d8d25e55c9586bb62328c186d8b2b0661cb394a3348b855226194dea6e12d302959e606793a1a51320e3444892325e5f45f85d06b85d89d33c5f84eaae2dc41196094348d10ba2bc27468b02284344911d4234c10ab9930a32bc6d94d0fec092f0bb12627c8398211a8185d88218222844d811826349d122284891521b6668c98c0a26b2aaa1ae1932fe654db2962ec548cd2ee44d171714bc296c0a0e3028191b2ca2ca6052d0db29651d2b4d42a419e2fd0b1730cb55d1714240c2bd07097a0e5186b98f44c45c8991622625eb197d19e3cd3f0412f65cc8b85ed912ded898127440ccd55422661c85ae62165f89d1716545b96f2c629c508af24646c7991720e5754712f5fc35c14eab86ba5e27cdb1562a436c2099e2dc0db45d572fc19e42d5732c35c6b14240cbb82bcbf41c0cb42d0720651855d17334276859772069f89783cd772fd470a91961526045b99e89ace2aa18f44cb792355c126ab90b604bb86914e5745b865a2e08913228c598a71361dc4689d2aa6d95e0fe196c1a0e28481a6e13e36c5f87f52d15)
(k 8 24 0x6045748bb022b68d93f5146554b0ea5f46c4cd37a6b48925e44c60591092134549c10959454fc2851b18155c1d52d1132941d54711b41c97aca28e41c9798219136c859131170922a49f90b5fc4dc4886915e1d42bc710922ce5dd5d1126b8db849ab65dc8985901aaeeda8b7132224e686930420642d9151432e9795722e798cdb5a068caf45cdb19a28c8990302fd572366d8aba26514d72ca28432d0719133d8114351d150ada361813345f8a327e5745494b28e5dc6b92f17d44c67a2a4b4b685cd1313f2fc5790323641ca198118214a96acac68a384b52f1e629c1e92b5945b88da0e28e668af11b304645151a2146508c0a2e0ad87145c60a2a1174549316529428ca128e334134bb05d35a594a68a523650cb6a5e4884bd65302a2ae2048a2a6dc9192b59ca18d58cf20e224958a32ca35ca392f362da89fa267345ddc111b206594838f356d35)))))))
(br 188
(br 92
(k 8 27 0x2ed370eb41c8785799e15e428539e61e65194b1ae26254c35cd555c24c8da1649c2c43ad311e659c4b89f1ae52d0315f4540d70cf5dc40c3b98659d3509a986ba89a97e2dc9b88526249475aa2454c78d344c9785f971112344ad9032fa53c939a112f2463445994f26e49caf24a34c8d89199e27e2dceb16341c2bd732261551aa6b8cf2ce2aa8a92527e26c5f90714a858b889196b28eaa92514a5d5514842d6555732ea9a88d14aa88a6a0e2eadc96f2ce29a48d5f13554c428eb26e55c859c50d765448c879e668493b0217624a16b5dc5794f2c65c44c8c30d70ab13ebb8bb16e898bb94e18644d9f0bf19e3ca6a2e2535452a618649464d7711a26aa29bd2ea634b690359c3cc4f9aa29a48cb99750eb4d48789aa0e16e6189a8eb2ee5b4a288d29a4b8ba97140c48db92c41b46a8c311a54c428bb5f490aa252c40d2f47c8b965)
(br 84
(br 143
(k 6 23 0x2fc4494d1a248c558b6a025f4bf2ce22c67c3b9cb112cb95b15e62c4d4d12ee53ca29e622eb98535732aa354448d119a59c9b95729653d1309a845aaa5f8b3176514608cd1aa45ceb14526a8d90f20e33c92965)
(br 128
(k 7 22 0x45c3b8831367988b9961e6aa97e0b73cd4526a0eb48d4729e29a4c49a82fccb3cc4dcab13e2dc4dcd1166334af07715e32cc68a367455c65b0214e2cc930a2a2e8582829f9962dd1312327e27c5b8a35cc4d41233ac338ab32cbf2b64dc8996329e3348b885a622bd270a097e97897a0613e878558be27c3f8a30c22345999b44c939531573cc9788b9761768584ca1e1e62ecaf12f26c43d4f0b30bb55cbf10b40cd7)
(br 144
(k 8 21 0x1471d63ccb391b29e44ccd8d712340d271ae46c6093f17e2aac08eb19e44c5296742cbb8858b710b574baa4a1ae3ad7313720649c51d0724a5dcaf0f34bc19655cf320641c6786ba5e194bb8a55b4d688385d85f9d6aa89525e1962dcf31732c6674bbb1a1ae6350305baaa2ec6b89d236674668bf19e255811631d652d670cf15535cd691b1763acbb9632d6674b39371aa8983ad7d1e64bc6510b20e2fc5790312333c4bc5b9e62c675a2a1ae6748d883a0630257ada1072c651cb99570ca0a9b90429aa4fc4496d216be98129541055cf34dcba8cf24e53cb990328e42d31)
(br 152
(k 7 23 0x28e6785f88b29e52ca08970bb51c9f92a2944fd152e652c6a94529e2cc0e88b2c64946742c42ceb0eb2c654c8a89d22641814aa088544c4d94f17e24e8192535c35d1b0ca8a51aa534b697d28a4dd4129e29c929230cf40c588cd2363ac93032a6b835d9545513246a09272dc3545b8bb17e46c6089d29653d0f019667a06304688b72ae53c5993748c668bf2364947595e24a28e162918d132c8589d2822828d8d514145455cd709f40cf3)
(br 176
(k 9 30 0x103049a1633c4549f1465f4b38a514714653cbb13f494a9881a4e19e559ae1ae8d86790a2166885d94e18233cae8971a2604a2a2e26a45cb119a15617608b28a494af95727eb291722a254519ae6042e90a5f8bb85d9571dcca8cf166a0aca5d4a58a314746cd09452fa574a798124e53444d3524a54cb71571ae40d0705f8bb35c335032bc2ed2305ba2646ca795b20e26a588cd10a52c918bf43c14a2ec2fcb12bc6a8d119a1265b8b194f28e59c9195d19a46d5714b12e819e624611629d0b26a274a58930bf41c2bcb122e2cc2fcb71573342fc8997614e79889935354819d60bf45c5dc45d8341c2bcb795f35a5f4ad9e635c28a8b90352c9f8b2aea2ca5d4c697d2be28ca994b2ae4fcc095d2c646d6719a0a39ae45d4117e5bc31aa0a7e3ac818a0ad65d4d095d44c45c2546a9e65550f15515551491a4e10f1ae6788992634417c678ca5d414a6797e0ca0885884a54c5188b90f59444c4d0d721e3ccbb1170d62c4758f32fe54c839aa2ea53840c6b20e2e6b3a46177254b395317e9388990f2a628ca08bf19e354b392e12a1ae13eaf94d1062ec8d87930258c87b5212a589531d641c7984aa465549d19a9a85d8650bf3cc3cc9a926294194cf32a10f3ccb104d2145945159542d250b71aa2fa2c6b38cd2265ad4124616719aa0983236694b294b2e65ac9390f246ca885b42296a985b8bf13e24cad8972ea3346a9a92269a849d5357442d25454cb)
(k 9 29 0xb69652fa4d44589faaa1e657891b2261cbf12e0d526a60ccb27e6b451a0e56c4dccd31a59c4f891955176678859ae52c2c6aba5e1353ac538b717e5fc4a92f04297e3acbb0af19a598758bb63c24d0b0eb55c35c1cc6b97e52caa95b19a24ccb93725e7983cccd14a14551d073021628597317f554184a99aa0d642c950bf19ac685893a2166786090b2ec3cd4b14b35ccb45c32c55442c55c459760ca65b322cccb9ae59c42d811823345542ecbf3ac35cbf8a535628c594cf31a1aeca9971a25b842d5716e2cc668cf0ca26c2986d2542d651d7317e9a86b8bb22e2549784499e2cc4d9aa898cb2ae534b7ae6554b68831362cc1f9ab1822bcad897a7e1ac4b8588bb27ca29811d629c9b97d1e633433d0740c58c2fd1710b4dc554b18d741c41caf0cb48cbb867a062ce25cc68a331655459d453cc2fc9b9d63262aa5f8eb2d61769b9230a32e652d070d740c35d2f1ac26eb1a3626a55cd98b731e19e818eb44d15))))))
(br 60
(br 128
(k 8 24 0x45c6686551714a1d413e6da6a5889aa2a13e519130b114644d03057a2e44c4b91b2ae544a695313e59859caa93536d2f26214a93893a1623e24e6889396675828caa9966b8918af09d34c4986597310624c4a9572c28b88aa2645ca39551064fc5399647ca789364cae859a4e22c26e53cd325c274a309535434cd112f33447ca504ea2a13a6b8dda2e344519e614627455c8fa5e2c44b9321e67596e05d34c3d8d31dc8990b1e652c0f95329a588a28af22655ca88d5234234732621848a8950d12e65186990a1b64bcab91f13e2cc4d9b72de1bc3094b22642ca5036cf363c4589529643c8a8572ae47c8990b1aa4c9270f322e42cd70cb1ad49c9b81dd3514a2a2a6a3e54cab931216758aa92f35a5d4ca8cb2da214489612ba54429545334bf)
(k 9 33 0xdb0c13cc4a95b1d62b65146da2e28aaa88baa6316a388bade12a668be9732b65bcc39632be53ca9a3628e3ac469ab1462cc6b94f27e898b2a960d75150b2ba10b5954d0d749c594c3893a1e3045195f1d6898b5a7e2264fcca9777448396f0cd2e649cc396f2c6a2a6a1466a9ad0cd42c334b99552161d4ca8d52fa8a95b08ba2aa98938b2a16a68a2a9613a554a68c135c5555d052cbe95f27e54d652aa8b9e66585cc759ab1a62dd0714749caf865a2652c6d8b29ae27e798608b12a687a4a21e14645c6594a534aa88b12a354468ce95e3446690a2ee49cb393f10f13a6794f16627e8b8939d62e65154716742c43cd313f3cca5a4615e2c433c8a9231aa1626589195e29c49c6a89312e67c66a0e56d350c155426a6796626a75867a16246354f31ae8188390305dd0351446a1e27c4d452d0f4949b8d714b246a9819ea2996858ba90321e2b69aa9a2e648c29525206428744b1a6a3accf8d7372354d696d2a626aa7b3a1474d4a79371ae42c429632dabe86584ba1e21e818851ae4dd1354419635c69893ac644d2513a3cc6a94d55c092aa65446894d5f4cb31e5d4a399d0bf5cca289386b97e53c9f8f3654b891b19e2a65b8af21e27451c13a1cca58c114629cad893514534a7b361950f2be59c938850c16d422da535a5f413aa2b2a17e2e65b92a206528ae99b4942fc798d34dc59a4624654d571270f354cab8af2e28aa622162bc574839aa2c659ca78aa95e675530c127c49d250c135c495771632ba79842d5515eb6865a625d4354818f3544545ad0ae8951468588d19e1aa588af1d6214574a513a3cc3cd315c52115f2aa5cc36d034bc21e5546695f0cd2262aa839031d69a8850d32e61d65fa460cd2e6818d310a5349096333c5acd7296a89952ca45d1f))
(br 101
(k 0 0 0x0)
(br 68
(br 143
(k 7 33 0x2aa41c2bcd714d34c79a6a484a5833cb12aa2146994b0d691aa218433c9186053557cb58d53823d9270d5234c19672be3cc7595b29e234938cd3625bc9f8852c65fcabb5a6e48a9c537a694ce98d2da5157709a96357ca298d34a5b4c19372965555306e53533aa890710a33c6a8d714a60cb394b2a6714d291524abe92f16b302ca835cf3684b2917)
(br 144
(k 8 26 0x182818838f32bc8990b0cd1a22dc5faaeaa99d0349827986922635c5b86092e3ad1519e60460436c36cd71a68a85799e6341291b0ca4e8750af2c435c4dd8120642c6092a2fa26eca90711a2c467b3a13a13a6790a0852bd6d05b90712e40c6b96d1d66086d85a2fc5d98119e2143ab6a06d9225f8d31e62344e8b725e33cce96d20668a82236ae84bc48d075545550b1e6675a10cd69426e59c5b8a72163cc8389311a344308c10af154cab421944e9152aeba840da52945f4a88f349433c798cea6e49c8592f2da214d094f34a495ad)
(k 9 28 0x6780ce839670d324e5f91748caf1262c275849d4d24a42845d615dc5ccd513e35c8a8a58af2fe4fc8d95f2fa5cc6791328eb28a695124a5955311723645c3389914a5f857afe12c308ab1462745b9b656c43c8ba0e49c45c2c5072b653c939130195943099e20ec7827c678a519a2644d8ab2965acaf8d51628993f15e41d0308b9b652c6a92329c45c5b8bb0c22fceb08791711634c488bf126254af161304a989f15641c45467a06264a583050323634c558b744c09330452ac26a9ae9a89a83b93531659ca394f5944d55329a40c40d231031ae51cbeaa217ec7857a4a2149b9e60f31b634452aca2266b8bb26e14e214b1a4e28a8b8499172c45f4cf42c51c48d072aa4dc8991720635c2b66aa9aab92f11712a2d64bd1516225e8d84a8ea26e7982751335c45c8994a1e62fca70a542c4dccf20e19a0529763cc8383220e6a5811812fc17e6da3614e0489103933468aca1132ecd50bf0c28a83093219a4a84eaa24288989f0d70c10ee798b58f342c35d1316d28ca997e3ac3050709519a3ac539072c41e65f8a509734cad9071d68d83ac4fd13304a9839a2e5b85f93f1063cc3b86ba2a25c53869a0e3ac2ed170bb334610d71131846a90727e6646899e15535ca696d10a63ca299d29629c6a9071a63cc67aa2498126264bf14e2364d92f27e2aa839472eeaba4618341cb392f0d317e8b88b8cf36c4f8758b3a2e33c4189b1625d816e295171262fcdb14622c5589f13225cd71672b64bc5f9e61b62ce4e97f1161d45189f11a4fc838d71322dccca2a0db2344987b2da2dc358b12ce1b44f8ab0d71dc5184591b22e1dc2984dab67985fa4612a4182dcf34fc35cb69534dc5b4a720e3acc11170993cccd0f311b41c75aa25781992c54744c83822cdb454798eb40d41)))
(k 9 28 0x494758db48c535031ae3546691335a0d744dad2ea5fcce95b14e26d032ce13ea79452c619a75866a4a23e79866a0e19a8d887a4617e47caf1731e6c988190712e4946d85d0c32063a89d3aa60cb18b155440d4b4d416e1d68f83a94e41c6b857a361946a95310f1aebb8bbac69a8b189aaa65282bd3526e3cc67a8e2157d10342c42c75aae14622e24cd7089aca2cc5f9b642c5884e9e61b61267999a0bf1a29b8b313a354618b127e126839d628e35c4a9822aaa89230cd1e617e4553728e12251cdb0db16e2c46a8b34bc36d0b0c135c838cf55c26e8d86d858ae624c4e95326e8b89f8b13ac4f86d9661e65b8cf0cf2de8384e867a366b87991b5443cccd2bc26a58945068a26618ada464dc75a06a08b99371155045994d13e22a8988324e06106267a060a70bf2bd2343c2bc4f8cf27ed885cc57a82494938cf35c49c6ba1610f53479aa2988559511e62c44549889363c0325f9b60191aa2349395d2faccaae23e544d121614b2fc3449ab322145b8a5126296619d60578b789f27e554ae8ee5f9d64bc0752fd1b36c4d5270bf13a8b86da2628c3450f21614a428d50a30f32bcab84d35c2e89a9624883b84e94e0ea588b314b3ac798950af3546b8a510a8183acbf22e26cab8ab18501))))))
(br 204
(br 92
(k 9 29 0x798d72363ac879032b655cae885946052ae229e6a92d2ae58a4615748d4d2261862c4534d312e27c6b8156819462bc919252362dc798b32b64fcc98970f234d351073ac1a62292d47c858b292321e2be55ca793f4d414d15479a3e2bc449253ac35d07036aca4b50b03451f15748cb28d73cc3192b11627c5953518624a4d4eb16529a5c4b595f42c42c9bac64fc25d0767c21425cf351c14a2bea396b16e41d652e635c2e8d51821cc1cceb21e4c45952d15e58cabace0af494b2aba5f82ec9689743c579572ca64c818aa93a2146b9670b29768599e07b1f44989b1ae6791b11613a5ac4d9862066086b9462ac30cbf0d758d3526e55c25cd305530255d4d165214988968b1a1e9286b96e26a7595d44d5125e2fa5c442c49c6793a2dcbe98d0d65cc618eb12312349c97a062c6a88819511d66a8b10a725e35c5997331a34c6797116249ca79031aa8f8aba26aa86b95125e9685352329419e41c799716549195106baaa4bc6197725a42ada0a55c4b69514c44c43c86a8f31f4da98d1ae28e4492d32a0d4b6aea28e42d2514709342c9795b29e354caa2a90917)
(br 144
(k 0 0 0x0)
(br 76
(k 9 29 0xbf06bb2625c3da02234588a88d730c6a83a9a212e609235c4594978978d71935452d22e4d464d25097304f311332667855ccf17e14664c971826945091742c1e43bade216534354af2ea2c44a94525e45cababa26a1a23c8d545435c2752341c4d417eae9135448590710a45ceb07f09b28d3516655c25d1f20e1866b89a9aa2549b96728aa88d10b13cc47cc12ba1868a89aa9a27e85868a5e3ace0a0628a294d29072de55c608cf2ea574d69252ca50c1dc35c1ae3ac4b30c26cdb1e62ee44ccf0db28d5106514a33cbf1555bcd2a6a26aa68a892542c515176445481e61e6548859ae5f8c313ab289516622e2dcdb1453041912fc0481f5944689d16e62cbf99520e354598c13ac2fc5398b2c4918a2a5e0c5ae67594205fa2a46c4f92b3ac5985f9860619b62fd4520e8b86d9822545192f1aa2a26788d9ae0e279851d1b0a10db46cce94317e29454a2e354518cf11719e3049792341c33cd70bf3cd632bc17e8d8a713a42c4a92f1ae33c58d1755c17125ec896b32a33cbf99d51435d514b459c618eb2563046a96f2be56c598f32ae50c9b8d740c41c8b8bf1e62545496725e59408b2fc8d16e428758a291512a3048d1653cc4e8759661e66a8759a22dcaf08d35c256b8a5a20e4bd030b30ad9a24dc4a94713e3cc5b8d714a6d90309341c59c9594d1865f82bcbf16f4fc689d63b82c50713e6445991716735cad8bf33d7709d058ae62fccf1a20cf2fc58a162066d854a2e12a2fc329153043455712b15265c5f89303793a1fcae86b9b622c4a883126b98b122a25c6089b1a230cb714210b2fceb44d4124e14736c5f4ab95d3cc4e9752a225ad0860ae22844550f19e19e1a28aa0620619e2a481a1e3cca08d518291887a9a1aa2143b8a799e2849f8f3054a5a36cbf42c1e62aea0a6e42ceb10324628e4ac898b763cab90f49d31)
(br 152
(k 7 23 0x162a3b2ab99832864fcc899d25a28481a1653c2e651c508b725a2bc818a5655370cb43cab8caa4621e4fd7d091aba808cab5a0bf27e8a89d11640c31a899b517e6b94525648c8d8919e62265b8a10d72bc2355725a1e66a85f9d6a084dd9510a50ca29a113e354d690319e43d6d06790f17e589572362dc7592b32244c509411ae6d4d08a31e62154d)
(br 160
(k 9 28 0x2ce63442c2acaf16346c9f852a6e574af8bea8e40cb112e2ec8996510b04b93e3544589b2c45197707758c2ad07033a26574be92322e26cc589f236514b1a8e0fa538b192a16240caf33c5549582c46f2c28a94d1555ac26ca512e4b4cb0cb29c6888b42c455770a560444c26c678b390a378a51a22261c88b5942c48aa462ca44852aae11a579352fc216328cb2cc05fac25750b4fcb1a02045842ac60e4caaca1f4bb9810ba4d4bf16622e4bd2d1aa3044a9072ae216658a32060a61469685daae0de13c2744b99e2449590b0fe45ccb0a52cc1a48b04597e4f9031828983485190b22c4191715e2ecc997d14e41c9335c28ca113ab09570932aeb984e97b32c5951515e0d6968b983ba5ec88b9b7633a5cc6795d60c2253709d4ac275811371744a89794616c44c6596611333c5196f15e4ad1b0ab2fc8394501dd6522e5144197d3762fc5190735c6aace26e589232dc2c432c8d13f16222e6591517d5944f93503a2dc9697e11a554a2a5e25e2c66585f92325e22d451772dc45d2b1172cec08b291b22e9b82e8b7344770b10bb4bc4b0d712d2fca33cc22a4043ccb114e41cbf12316e44c52ace40c508930bf15e27c4991520e48c509131ac5989d22e22a45c1fc5b89197e27cb12023cccb0af2ec0ee3288d30445c9f8c112c45c898b3116214508bb11225c468a7354eb)
(k 9 28 0x1453cc4985f16e27457a6a56cae95729e5144692504ba264fca19ad2b6574c69961764992d28a67a1e26a8d88b81a8abac65f9e619635c969451a23ccc6abe1ae07d4d4d0a5a58caaaea27e574b996b3062fca28af24a55ca791b11a598aa832ccf43d4d17513532d075840b127c519962ca5dc3299e19e4a8a51aa12a608589e626ad88d140c35c57c41d832262ca968a38d55d424d1503297e4b4838cf0ee55c4298d092574a558428eb992d35a9297d42c29a1628791b29e2dc63467a0e19e858b197e21ed682c50f17e56cf3584cfa462aa15e5cc655171352545550118341c6898d1351aa8a8f317548cae88991524692ac247c9b85853523e45ca6965514eb0d10cb24a28455492a8e2945ad8715557c3cd0f16e10b28eaa93a354d692d5849197d59c5542448b97f10a898a320e634b58f32da3ad3f22a16516266c838f33069aaaa234b1895850a6aa68b2a8a14d2c44d51b48c10f1f48995b28a9aae629a8588b94d1e6688aaa4a575612fac892f))))))
(br 84
(br 92
(k 6 20 0xbeafa3ac9d8f34546845d17d2242aa26b0225e574c8b2a0fa3089d17513aa688a92f5b4354a524a4b498a42514b2935)
(br 144
(k 8 31 0x28e3ac49a4627c49d4b25644cbb97f16e6741d691ae62246745f9ae33da12da13e7992d12355c8f896a5e2aa9f9250839032169191f19e35c4eb0253c98851cabafa9d9ad1812e634233c952da294a7814a8f8cf25658c939750cf25581262588d7085aea33c978f313e4ac448d117652c9d0838cf21627581082344ca9b509d1a5550469aa26991044b4244ca3881236164758cb2ba0e46a93132242a9a08517e1a43e8951a2aa842c79903226429122dcbb93b07b1d619e35d0b16e1d68992f2462ce798aea7629681a2a08935c8d8f30853ac9ba5610a2ed4d1732c66349d02fc2105a2342e8d55543098d6042143cd9517e184634cf0da19e5dada0bea2a5344a96d1468385fa7e3345d89f8cb3cc3045d8f324c17d4550734451ccf10740c9d883a5e224b110329644ca38eb35a57c9592f38a274c096d17d4dc6525a1072264dca390b12212a5888d0ba55cdc8eb29aca97d3026d4c888929541)
(br 152
(k 8 24 0x3cc8597b2ce5ac3cdb131e4ec2690133a6444dc48cf314d4ec858a109aae8cab1a091aea43cc7a9a27c9d99d53c9f85886aa1e27c6b8a509540443cf312b4fc5084d5f4274d090f27e134c899d31a2946525a2142c49da4a21621e9fa2a21640c59d0f2764dcce8b094b276494d70c6a46454cf08199d30655c93ac2ba819695ac28989b9d64b54709f9011aeba92514a214969156b44043cc89a2a4ac3288594a40c9189d28e079ac640c4fd0b1662dd1514a6b435d1b08a8b1176ca93a4ac269232beb081346b99114285889aae2748195f306da89ba9a1ae6a85f9d64b541)
(br 160
(k 9 30 0x1562fca584b11644c4e89310b33c5d93525e46c8190111541ccb126634b98a114a594aa94b2da4bc5d91319f20e81a8e10732cd5080a166681fcbf4ac2c62fd152ca40c258bb23644cc108a98d41c8d86599e57841ccf26e5dc958d526a274579811424bc5d90329c33ca3a5a19e2bc42cbf1124bc5d92d26a19e8190148c206ab96631a42c9189f26a46ca3865a26224b28b317615542d1516519e328659aa404b1a2e06b25e4b51726a1664a8b1a8e2acab92b10b41c2ac59c8592a65885ad614a454b090746c3549309f19e818a38bf25a2cc9791b15633ca310b1261bc428a399e1fc9789f1062ae5f82fc3587326a22c4192b2ac6a8a613a0a45f8993042c85596b26a254ab8b340422e4693514a33c22cab0de448ab91712f51c5f95506f4d43049326e5da266b812a1fccb2ee4bc44cb315e2ecc082f2ae2268a9470cb41cd72ba25c41c978b62c46698f1132fc51844cb289d1622853f2ae2ec9789715ea68b292d15e2ecb79812ae4bcb695f22e8d8b28bb2aa51cae91520255c3b8a115e334588bf4dc9196e22e0ca35865a462bc8195708bacaa388bb2a0aa9624a94b2caae84a92e1652fd1b1171ae9685d94b35448d2f14b14651c9792d4d445cb38a114652c978b72ba554b28b19966ed1516725e9d9e60b745cb18899232fc5d88b95e22e6888ba6a55461c59481ace55c9d98d2aa58489a2a2fe184528bf41c6348988aa6e224499010962ec4e90a17e608b386111a2dcc68970966a86093552ceb)
(k 9 32 0x9390317735d3510a26a79887a365b4da835c9fa1e604a79552c65bc798eb34229cbe94b20e9d92717e0b160ca5a462cad6a9a55c089a76a6b4a5d4c68bb91b3cd4708389f24e4aca782f3762eca5afa3ace49151e635cb291349468c95abe2064545b8bf2cc35c798c19815342fceb14227e819071c92029d833d4d1ecab9552ca11541c898f30f353c3ad6314f43c918c1aaa0bf44d4d16c40c4a8eb1133548a9660cf13e839272f64fc5f95733e334b389729e51c33d130a72062d8a3a2a1162bc259d62362cd7511312655c5388795eb19629a86c4176a6a761352c446a8e53caba2626a838349135d444cab8bb59c2269aaaa3ac428c101bd1314e9a85888341c758c12aa66c9510f3cc5354b275610b184acaaa0e2c6798d722657c49ceb4d426aaa84d31a4043d8b12cca5ac24dcb6a2e0cf11335c33d150cb5549196b14d13e68caa865a8e93829acf99653cb5a5617e75867ace2d6bd88d92b20230475a7e29a35d031e645c2ca8ab42b0a160798b105f8b142c7990f22e46afa21653475a9663448d672261f4668216aa8f32765dcd2afa4a85894a2fa6a86594768480ac2173535952caae82cc16c4e9c92029a82ccd7366af8808b355c859231356856117722ea594732a9692f)))))
(k 9 26 0x17e5c432a694b12fa49c2a879a4a1348a8f21536549d89206a8921e98d2e2d08ab93f44c25e3ac899375748384492b2b6494a193f26e7989d12f1a14ed151a129a5c420641cbfb52294a7ace56c4ea460d75cd0b17117557dd90a523e4dc979a10ab862ca86d13a4fc8aada113454dcb2211f14e69cb38d7246799712e629aab8cf15f42c246b88d753c3cd371032169386b93f2ae4dd470c329e29e42ccf2e634c3ccd724a2dd2f15744d5509fb2a2e2dca5a34222a58a629096526a1462c49594f14d1e66993f20e2162fccf15d51c42ca39ae29a41ceb0b8aea9d84ed1f52cc896722633e5345f9ae4ad0b0f346c3b99108d13a2dd752ae2c455cb5a262844dd1f15e33c216b9a761913ccb989d30644c859d614b17e85a0e59d65206137594918b8b3e60cab9133226749da5a25a0c34ac92a1e47c6797516e48c494918cf41cb391b0bb0b2578878cf1ae25cd30bb20e2e8698f2162b18b199b2aa4b48d92525651c9f8b73ac59ca59e611f3cc2eceb3264fc838d70d728c354369a60ee184b10d12bc184a519326453c7910f52cbf1830771ec269671563066b8a10cf34c4b4b709d28c34c5d97e3062dc5f8a31864985b869a1e2e86ba563ad134d42e28594d2263ac7553713e2bcc896d25a3cc5c55527e47c5286aa769084ecb9a8a4944eceb19e40caa89584ba4a4854720e44c6a89da621ae9682fd471b353c24c6b9571469b93f14228a485070a340d0b145162294de92d33a59c2c5550555d43c87994f28e4fc8392d2a65189d16615517503155484ae90b1213552306aa424aca390f2465c444d555f428c604de99108928cb893a724c799d2fa5d41541c97e08aa98ba9aa3225284e94213a4c8519021762244e8da1e61d62bc4d8a513225c3697e40c898ba20641ca98d51d60eb1ccbf1e42266b9669ab72a8917))))))),
(br 133
(br 164
(br 96
(br 58
(k 8 23 0x3243dca737635c45835a3e17c328872a61ee0a743c32c8f05925c979461bc23c651ce2fc36c4723e44895835992598bc83292f28c8919214d6525a14643d710a32ccb9859ac20c41a91f2822fc7d0a7126758258d7196194959471a61043d95328221c5f8db12434c35cbf20e4eccc8811262ce50c2f8b328c16cf708939c7584093e17e6d9321961125397317941c4393131a35c5992b1ee3ac29cbf0811257d08f07d14e4482506a2fc2084f8421842883109212659a5214e2864989793212641c7391e104948958fa29622c94833082b9859aa60990c4bf1b621cb50310a32648d)
(k 9 27 0x12e29c51902104e497904a19c0c85927a1949683291210f28c5f8491b44f4448bf1462e23693e146148208590654f4c30812ac2d4db06f27c7a95d2362a404e449563dc0a84b0fe2965c84ac7a952438378932365c47b1b45a83504d93e24c2c87327a52c7b84b1461ec4d18636c4f4a389ea4e286a58a9a561968788789a0ca6d88f9ae28c19639c3d04d9528788f12b2cca595125207a5c8da4085382048928c8d89b0592cc2d4d72c209294829cd72e413ca986f14647c658eb2a426c518a21266d8409563eaca1591122ac6b9530d62fca08a32521b5af2ba146218490522a8a38548ab1d63d42684720e26c478a717228c890651445a9a93421b62a98d18d1b632c838a3166408286b79452ae27c815c42d4b790f28a49c51a561026bafa1524ac97865a1e1942487f18621c4589709335c32c9b09b2e42e4b305f9668f8519ce03f84e24c35a8e5584581bc932e4548d09961248f87f07f30c9f2340932cc328c32340b319435cf52e65f46b20424ca325a0be1cc9d86511e49c4b87d0fe73862ca31072ac2c8a72242a45187d36cc905f9ce2a2648810bf24c0fa4994611214817e8f8ca51cb99411ce17e498a89ee46c28649a1e57565036926194871b60ca2245184997e9689587385c92636c93aca35cb50b91ce28ca08a91562cc6b8db23499))
(br 84
(k 9 28 0x2aeaf96f19e2fc8f90714656c9d931256204ae8528dca82c497128a07f57ca28bf1462ad29027ccb34467ae62ce2255508ba5250458d4b25e2c6a193113143c5999908ba9620e0baa588717e1b69593d2622aca3ac625e5989e2965c49eae62e6dd89593d34432c5d8ab9ae55452d0733251c9890f47c670bb13d312af8db28633cac97627a2c8ba09a50c33ca53242ec110b8a7a1c8658cf142a08d7aaa15f4f4aa9432ae5bcbfa561964f86da1e0da17659b920ab29428dc9286448324324db174a29272965d4aa95956c1262e8a72e2504a183510a6b86d82a4c52d14108b8cb55c8f8bf21e52d631664bc95a0a166065635435f451c93828d272aa5048b92b12650ccb2a60c451d0f1664bca58b199eb286d90f11732c9d887aca55c4151f129276838b19670cb47d3d03ea0e32d2711f1963249396617e286659bb2a647c9392d2764143253d15656d4714125a43c5044c91f25a9e894b320c2be813d415942cd5703797ea19ae8d82fc2cc8f46c46d57176554938a70b347c9794b3ac2ec508a30bb902174308205296046ed3b0d436c26ac606a3285987763402ca526357d2620e62ac8d0a3595bb2b258c8510f06a4ac948dda966345988f2c67a84a5811ae2ac3f9261265ccad92b0bb1ae5981a95628c4c86f17e9e8890398469462cd650722ca49832a8e7244ad3d10f17450d5708d2ae19461236392214893440ba24c5da964bcab94703d2e25045c57f25e594218cf252a18879431bc50d5f1432fc126a59561ea24cb313c58ca18933ac2ec51c2cd2b5744ad3d12b55c8d82d6b1aca46d0f12b24d0513d14606ab98894b4f7)
(br 48
(br 100
(k 8 22 0x2962c62ec2a84310a3ac5d13250c0410c4218bea8a5289714e22c9397e14e9786b8bf1a241d750bb20e0855dc4b94328a5f946116132338d70fa0d442822c89154ab08f1431761ce5197e1469e8a18ca2e652c630bf24c28c5d8cf1ae1472fc9b234aba36469733125749391f0a523c2fc8b14e24c22c7d15625c134991a225e1d4328672042a27394623e6bcaba362a2759660fa0d6b193d0a704f1ce5988513d26c498428d635a95853946a8828c855943ac8b0a515726c4987d1665eca390f14328d1b08b5f4b915d2de25c3e88507b4ec958a30ea1d6c58a717633d0505511614e5d8432360c63385290a25c2ec5388510226c4c9675cc24c1f4bf0d659c890a7176a183b9461ccdb)
(br 70
(k 6 19 0x4f4248cb1020148f88d8b639c3382110a24c2ec9786b14729c5905b19614e499530bf2ac8906b89219e2c88921e698214a720e26c5f8ab3428294a5c4aa875)
(br 68
(k 7 22 0x9e99626ca50fe22c4ad2f1ee23cbb1a60498b2278f7146538970a72642886043e87324e52c0f88b1ee25c1e8eb23e5385a2ca0e86d02d34429cd78378a729446c7b0994ac73827ab61763f94117410f46c092a24aca08a72ea3dc6988b0a51a639c6712e14a518b90990743697e1d61ec9595605534555)
(k 9 24 0x18c23c5d90f24ca38492360ba4b84ba5e2fc2144990f36c36c2919e10224cab09311e4386d83e89206e0e87526c286328239361566b8810b206751c878879ee35c8f0d72cc990990591d4558d72fa4c4438b334c0558ce574a5902214498972765143908103d97e1c8a320e0126b93d0ea5051b05b22c0a4190439663ac8389b2a636c8297306b14e2ec194b30fe16c318120fa14e26c810feb18338e625c1ce5d8a711e1ac6d91604f1f41994114e0d4959a90ea4289201143c958339ae082218631022cc459412640a45503da1e13ca095725e2049e84c8811260e43e9ae23eba8b9a5610aa383e86a4143286201f4d712f4aca593d07a19c6593b19e24832932048190ea0d4149a620a2ec13d2f12f21c24c7396627a378414931d622c990b1a566d8739461464142ed0f32c4ac0f4bb28a2f84151f21e5f46d8870be28c29c498db1464bc7751c10a5d99e1ae14ea388727a28c8f164a50ab34422c3dc930f625e518529a631654caf8bf24e9585bd3127a8284acf720e55c8f9273364ecaf94b27ab1811e5981a9361ec811161bc14ca507b28c5f84094e20a3286d2ec684958bb27647c9389731a52c978a8aea408990814145cd792a6312b18ba1655511f2562042ed3d17e1bc4384d9ee1941ac6d11b1ee4ca8e19e3dc5d9532ae17ea18eb0cf26c8f9071052862952b2145dc4592725634cb18a59ee46c8295559424c2645f96f414294870971742644312b1ac8d8630933dc2788294e08f2fd4305292620a52ca70ee5543688712b594d3077256599ae09b10f29c519ee4ec3dc684812f2a292705d5d410a56c598bf2ca7ba561461ecb392718d5d45f88612b2046d08794a4ecd35f4b9))))
(br 192
(br 92
(k 8 24 0x699630a28d74a495a52514aa9672b257d0f13e2524795b1294ec2484da8e264f71a12528d80c80ca524acaa8310a2124c68d72fc93852a5a10f51cad8a51a655c1752b28a66caa8d7095a8e6b48d1734a459c7babe0b5510bb0aca8658c4993b2257510f15114cc6843c5d0a65fcb0a52286ad8a8aaa10f4a4590fe2526b8949a6a588789494710a2795b1295f469810aa89ee9594603119e2fcbb28a12630cd71a623451859a564ec738a5ab612b1745f91f13e35d7107b85d52c958e72b222458c6b9769482d4f458c59cab9ae4ac4f9472b25c505)
(br 80
(k 8 24 0x4ec750be43c478671ce2e8eb0b53dd51282342bc88704247c12b2d5292821bc1d45506f2342694714a25613ca089924e2346d8ba14894b921ee689910c895b1d42e82a84a34c3f8ab00a084174090a20e728c3d14a1aca0887224136c68350a25f42ed510641764492b1b452c2c6a58a29a64c8bf9760ea44896a5639cb99510b514a2243693e9e8a88b341424c25295b76294a383b9b65e4a094b17941436d8d24e20a20a478b34f44f48288747c4ec8f9120d758c36cd30bb46c58d4b1ee0674ac478c300a49834d3d47c2ec2e9121ae3dd4310e32c4f493853a1e2ec739462564f4b313c24e47cbb28e27ceb030dc71a624c1194e29636c4f49f1ae30cb50618ea51a0e2c827c6b90f0a65544489e8c64084b0af96658c35a965042d44f06b21e5287b8de1ee2cd7d28e2c62ecdb0db0d66985d86b1560a66da861b635c5d9860811ac2cc7f11243c2c8c321c4f4558b341449)
(k 9 30 0x2c82d0a323e2c92b2245988f0bb22c4f4a702c94e224db0bb2fc14e2496a5282c80227a32c7a95f2a213ca38c32865543b8d68b21a81ac755c40d32945903a0242251f02a68416afa14a188250958d72864ec8f90f0db52c55c50d1711634c871590c4a51ee0961dc8d8d35f4124bf10f28c27c598b505396a2fd0f1460c44b85a94819c1d0a71642102a8492ec2587f089164398b306a14e6b85a8d717e47c398b307a0d475055ac650c5985227a618a30622e83b85381e812448cf0220840aa224938f70fe538bb18647c438a31641883504a4281ec8905d9121e82c89227a5a8164497144f58d02d5c41964484796a1fc7504968451d790cf5f41283110a3284d049024b120b27b94b25624c7396a14a1485299e16a6d9ab23614a18a5205d125a124e09244971204128558aa2145197909a2fc7d08910a46855951342828a892b07535c0fe24c82aa25f86b8b20ea3e82b8752cc505790a57042fd2707525617e2c68f9ae9e824c4f2b234ca19733420b42157113421c1fcdb30c1363a88f27c1fc499560ea5e49e88f2862cca59270db58c4ac3e97e10a6b94e16643ca319e03d5644787d3425042c8558924488d26427c9385994a2ac0f47b19616a4285a8ba19e6d85591a4145197909a2fc510da07b8449462384693e56c8f88712b2ac478959664c90509f4f45d97d09f144d1)))
(br 168
(br 66
(k 8 24 0x1746bc46aee4acc5ade286dbb0a2be51d8d33a14eb284bc0c4f75dd550a3abe6d853aba2e2e48678648a72ec9596f1b65750f10f2de68cc9b5a20e14ea1a961933dc658a5392574b795f20e56c8d92b2a652d730b394a684bc9712aa698528a38bb11a54cd099b326c285288d57c5dd0f3724a41ee2ea8a082ae94b3d410729cd1853a86bb97306a6645dd5317755c6992b23e3a86bd4b332554b995d1a259c36d2b14b46c6654311f55c2ce96a8e17e0fa4a5a931e51cad9eeb18b98bf0fa1b41898d0d306b97e3d4a51240c8650bf2e61c8a39552ee50cd095d18d23497b322d4102528a11646346b972724264d08b90946b5794c44bc8395b2ba47c8d9632c25cc499572a629505)
(br 36
(k 7 20 0x96ade43caf8db90f4bc9e9c918b64c09e509474145dd5d2522e63acb09292be43c6194e14241c2eca752c13c6884d94e50cb99a104f234264688ca32c82a6219650cb986591f35ca98eb21e3d835c6591b23e54c96b1650c94aae262262a39a64ac1765288720e4ac3985fad655c63cad9433dc5cd4727a15682ac629622495853aba16a618508991dc5f83d97632cdb08116a2cc558d711a0a535d292622ec6884490f2e4f5)
(br 42
(k 9 25 0x16f326664b083acbb6340ae5d96b39212c3396f2c20e44f9424ac148234b7aee25e9692b1b6648aa90f2d65bcce99930aa29310c90b241c7a8a762c3d59323654cb191a0cdb0ad0a8a07520e508720bb2e46d0b919428ac9aae142515c914708714661ade196958324db20e54c558410d621c5f8a30721944bcb91f43dc234bb34411e1f49e97227a3a8292d41550db57c96a5e6487b97350c1b462cb78ea194a287d1722c9530b947c735c457c4b8758c9112514bb2de52850cc95742245dc750754ac1d49792d21e1eedb94e23625e2cc3595317e648fa4c4126598da0ba3d86505925a4bcbb8eb0bb43c1656f2625283a8979926885094706a46c329531b65a83245d1762947b83e92f29c294650bb0fa95972c48d08b32e650c8f99f17754cb791b2c22a698a9604f1ac2dec297321e41d7714b574ab9992566746154519629643ca30a51963d49590e1123acae8f536c5ccd6a62948978648bb27a584878bf1ce5cca9aee58ca39311a214505)
(k 9 27 0xba5949584d872b1a8e2e81caca29c1a92b1775741d49589a0ea2054b09901d1d47b86727a4aca58ca1023e96a0812d4b78251442048d06d04f8e64ac5dcc289320e4ac3e89e29c990a725c1d4838a727a7594216a0ca2fc4d8a71aebb96b0b56240e56325616629c7b146594bb0930b9284c790f0bf2d663d6308136c46a5212b25250cc68752043e9ea1024a531095972a283dc2054b25e142bb8f517725c9e96a32c1283109793d2d4990499ae5993128a186518278bbaca2562e8931311ae554948f552cb909796a2c69e8b328e4ac988f50c328c7505c96627cb18db256102538b286221c658a3262053174a11ea514bb05d9422cc4b91a2c8cc9312ae8288784c9ae4f43982e97627c9582e88158c205290479723e831a329727a84ca621022e45104c8ea148b18dc9ea5cc8392b17362c9e8b25285ad7113631e51cab8f7284108959660ae5d8ab1071968284c97e1321c9290642848909921e2d44f95d0620ea508cb112688c9))))
(k 9 24 0x15950c8d839b162762feac9a614a4682ed5933c14a3ab1a1a20f4b29a11ae634b907507327c5d9a72569e86592b49c4f4528a1075264478cb0ce3ac6892b2cc11243cb93d41a65bc22dab2eab28f512710a6892d30c34c8da524c42d44d85934a26c9796a2aaa292d2de1325290a14e938b38a51cc29d050a294214e8789b13e39ca30d72564145a96624e69449c4f28a2343697e2e62ce2c9a91ae65c518f52c24ac4d8bf0125d83a8b2b1a688b98478de5bc9790f0650f41bcb30b32647390505993227c358550ca514538bb2fcc9095a4e20a1328792d2fa1c97225236ccb0f728225a2b24b4a528249c890f705446cc916f1ee5dc5db122fa312cd89a2e433649ca28b92a62ec87b9ebc8aea0a24e1d67baca2b25542fd2720a55ca2ac6112ae91b26255c5d97928a1e8528b21775958d24e282b192d2aa1321ce4d8bb2e63d41b4890a54bc7510f176174be850912414ac89a0754b4a2992b388f947087a8654c4294758c34d2f1762c6a08678db2369385ad7d2b2a28b99612aa56c564894b4630958ea2246d8d117e2accb052a36574ab91f25634c978479ee94832065624538392d6504978b92aa2babc90508934cac88daca16a9492e2e628613d7523614eb182e8773dc1767b9a214e36cd31751b66195309f17643835ca52cc58c1ee4097d2aa22d5d1a65d45bc5d23e1ee8d8651892ca0ea598a12641643dd291ea62cb194123e555571894b41d4d12d4624d08972fa132b292714a2ec369292fc2ec598a510e0dc6189923e2fc3a87ba5e468678208698ab2345986b0da4c497859a520da1a8b50db54c9685d8f72524bc5d2843a8438509ee4b4d1099127634bf2b22681e8d32aa5942591b2621a6968591ae5c85748daca3450512599))))))
(br 148
(br 109
(k 8 22 0xa994b2ae56ccd8caa865155328626cdb9612f243d7315d6a48518223610e26d9d2865ec8b9a924c5098d0acaa668cb08bf16a1dcd70c110a43d2b10f256658518a730c11eac8bb17e7589597b12f2ec2f297a8a54c8b9db054a563045a89f1ae2eca1aae0bf5e5a51730da28ca08930fa2d44d88127a54c46ca93345f55d0a932c13d0f0c92ce35ca995d52d630bb11e55cb288790e26cc684392658c57ca08bf28a28a87a5613650cb39070fe1cc008d318632a878a327c50c2a4931866b8545a132c4f445d6328a35cae850a965ec878bf9431a635d3713c13e6583e952608a19d6c0830c4d9432c621e6598d1d6b9a622be34c4dcafaa254c8b87f25e06b97629c5f9a916acca8225ebd93d0c316a2242fca552c2a240a2a12b50c498a32f627ca99521ae9886ba36256a285492f28666450d1b2821614dca0943544508c328a648ab92b18745c988caa8625650d5123609335caf9af52c55d5358cf5)
(br 131
(k 7 23 0xb1ace26ece8a2a2e304a88aea5e625512765acb39531a630cb197d28a25e5fd4124626e4bcb18b392f514a9ade26e9e86753b57c1f46597e95851469852926304548cb17e2ad2b1d62c6a991b6bc59c8f163282bc89e95724654c28461d574dc9592f13b58ccc8b1a82282b78aeaa26488b8c947c574b18ada2e4ac97897986544a98ae94519626c558a095246cdb9814f4d7)
(br 175
(k 8 29 0x59d4b1764bcab9025645fd1735248c5952b19b256b7840a362ce66cd48b313716f2ec61866a76b9895a5e35c4f59719b5e4bf86ba962565cc4ad3b0a14f49f079142a2873a62ae824cbb85f94630e678a15749191b286584a0951186514c91172f62bab986ba5632c67ac62b2604538b53523249b91b2765449896747c5150f142a295123656c918c91612fe8b93d1264dc5955d2e622a738cb2de1ea3d8d314371450d8d14316735c6498d2c25bcbfa762ce5cccf8c322e34cad8cb5ec5cc6197930248c6496f2b66bcc391b29634da91431aeb188b89e9ae5bc3b8cf26e46ca88c32768f8a194518d39ca893754c5ecc395b2a29586b91f16a5e4979652c287b0a15935c9889710a2acc295d11e192978bf2b64dcbd87bace2c62ed732462c66791f2a61ae24c959631e412b35c93304574a308fac659ccb0bb0ab3dd1b0cb43ca9)
(br 54
(k 9 22 0x54ca29630f6664151284592c21ec2fc9791f2b2549761ae5cc9b9312822fcbf9615f439c9793743c2a423c5927c1ee4bca10a135c738b927a958548468a91645f8895744c4c10890892a44510202c97647ca102e9422b88b31e43c4b86193627cac83917e17e2ec4d9123a82565195234c6188d17e174a914639c298bf0f630c3392b2cc28c890e730427a54a4608727c6b8712ac1ae2ccf70bb2ac3e89711e28c2687904f30c4487f0d65088108f1ae1ec4590f0959765195910e27c39cbf1d5b734217614610e2c9520de448ab0420f21365493e1862fa37942142918bf9262c6c78b38a16842ca1f4051122cedb98229624c5daf62ca39c49a1e2fe2ec6b90f09f2855d16516b57455d7d1a12e4a0a561460ba508b31d42ec817140ba28cb91ae24c2ed171452842e445d616546657b2822ae5046999910a4f813e8f88a2a44993d1ae504c10c10b42aeac860a7a35d790e72ae95826c3b88a2fc49aba1463a9650c117e4ac4285d0e728c50c758559ae548b19430ea45d8f13b1bc19e548ee0d72042e942156285236dc3d05d07f4ac4f8cf31e564878610fa39a448bf1b72a44ac7b15d684518850bb204cd)
(k 9 26 0xa10c42ce5396f0b394e408bf2348b853aba1f42845c9862a2558a899a06208aa895928a112308f50d48ba1c4309720f4bb08907423e43c9d91713b4ad8d0ce654449452b26a48514b2a25cc8f9591922966b850a8a146be88fa1e23e35cd31265281f45c88a2acc11670d72fe15951445236286a892f12f43c47ceb1455bd8514555c2a2c2a5654c54d31011464b0aa191f27a4bcc086ba7663cbe90f2ae54d6505da2e142b3865a1e25c648979462f64f88794e28654c3f92f14e959021423dc4f8a7112a08598cb0d72ec4f57f21e48c4ed53079324608a2b025ec959571d65489e8a5a8a0b35152b14b5445ed531561ee9d84faae4bd5d03dd2b32252c9188a2568791f14b5fc43cc12a6ae8ab1265f45287d2e650cbf8f513e29c9791f11f33c575773240b39792eec28f52aea2992294669312fa4bd990229923d4c08b92765fc878cd2625f4ccb5a2d443c3e94335c5081366796646c528c11d61dc28a679ee1369789f14e2566584bcc947c27c8f9ae30239cada1e0d750c35d453524bc95aa240b422b963)))))
(br 172
(br 139
(br 138
(k 7 21 0x17e5f8db08d26c5c945296a184994e1765982a461cb33d4d704f94750d571734ec554b887aa1e6786b87341c332a1826c6da86224b2b0e55cc982864db0e57cab9a132e62c538732b67b90706c1726088d16a33436c9311661835cf525e4f4b99810d761c9393b09b33cab85c8bf41c1fc6781b2cdbb1070c92cc548bb3ac2cc5f9ce062304bf9752962eca190f28e2a55309309f4ecd30a19522cc6085497e34ccb)
(br 158
(k 7 20 0x2ba23ec38ababea39b11662e2a28ae91f35c55cb9aa630e73854a8228e9b8d19371a6504548cd11323ec395b37ad4aba47ce497136260453839a8257c598ae99214e9b8cd0d335d7f0a997f55c8b08b3165d8af97315f5fcf70a2952344598d71ce2ecb8ac225e166c397117127c29d4534a67c54c3c89b1667143d8a728e30cd70d734c2ccf711f196ab86b8a914a64a5a2fe35d27)
(br 178
(k 9 22 0xd71e412ca711e1c4248b32945a86d0b51661b4d117633251c248d12e43d43192d1a22c8258bb26e50c9d8cb24e47c598eb2a617e58c7a9ae1963dcd11b72e4a907f1ae24c5992706513224c4b95d29cc10eb11319c1fc9f20e34c2952d08b0a927d1f0d32641524f982176738cb05914319c6d89918243c69a8e0da2a4cc9471a649c4297219a0e44088791a34c4c89b34444c838d328651c878db09f2de6a43991332c4506d1023446590f13e25c608659527a9121b72a55515d0fe4dc5383f96a15260867a1e49cad856c608971365aa5a12d47c2990709f4dc9395b2e42a4b30c121ea189395708d4dc9d97f166226b78f54bc304296a39270d65488511a2c25c90735c250810da30e17e2789b23e196a984993e3aca90f51642fcbc8a71375842c8712143042a49f22443ccf18b2ae4688f88f9d630c659a229650cb3062d431874ec4b537196548711165d89796327641c8f96f15352c5bd371666689a14e2243f89b0623451f20e3444b94b2de6ac18932654939530536c4574938f221c2d4c31272a621e2598210e1322992d2fc0e64c9661992244d96117e25c5a9812ec3048d15d1b475)
(k 9 31 0x13219a2642ec6d8eb2a43a87aa1e39c12ccb06761447c1d4931966085490f065304970e44d86099214ac0af213e07c33849a1e33c5d83d50f32a6acad8aba8e4ec61ccb0f533c574e750c938a18b792d62ca5a260fa27cd30b9a8e2fe69a3e0d12e42c8db1263045f8bb1026485294717e34c5d8cb54cb183342945927c7385297643c7a83c97217247c368cb0fe2ecce88a15326c3d8cf1b61d63dcbb12e43c43ccb2a427c9908f0a911e26cc293e1f43385504529c29d5d0a9164c105391f3047508f8e71e4c95e4890890a932c9d9411a6664e08e725a5c440aaa030c4b0e4879752de57454ccb5e4a083d43920e664c295d094938b93024b49d89b11a324d70ae957136bc97307552c9393b25a39caa8c92cc1b6a28bf21e0f2d78a2a9649c978278c6182538c09ee1f4a90e228a3043e82d16454d370358f72261eab187d2a4d08717045141693211a5989b9b132413e29cc112626cb89bd61434a2aea29521f44589b1861765988f9324dc8287509f6146d0a2b0e22cb1853982ae8598f60cb43c4f8c9335791956649d92d1a2268b5))))
(br 179
(br 100
(k 8 21 0x164ab82ec9b11c358bf0fa23c26e1f859a8a51d1f09b9d65c4d896311551c9e89a2c64b4a90850b347cab9371e419e51ca2a3e20858c8f1362ca968a727a6d83c9630994b53b13728630caeabe0fe2a2969ae1561529d93d41c282ab8a0aa251455c67a6e51c1e4615634ec33c8b17e43c30e4294515c28d5f09387f264548a72be41d1f05f94a6d83a88927a112528a714657c6da5a3b848c599130fa29c4ba3e608c3a86358d723e43caf8572ae1563f8b194e1d4b99130a730c55cbb0ab14e55cb190711614e6d84487a4f42499e1a222cb908915620e5498223e5bcb33d454443d4326e4ec5c52d07a124ab8a8a7a2ae16643c7b0fe3c84f82594655c2087d304e7)
(br 107
(k 7 21 0x7109d8b2c29a650c5d8a91b665c41c732c258c1c49b0a90b25c52d1872a627c4c8b511e898614b930c8527a25a17e25c4f10a684c390732643cab95328e12d25c5589b30c51cd3027a5e2d455d0530e54ccb8ab44c7715130463ca39132c65443d87510e50c4d85994a29c2cd5f21e14a698ab0812eccb15317658cc38f70528f2698c30caaa2594c5991052316208a3ac20da8a8a9af241c4f1631a62cca70664a50f5a10b31823a83c8c11c4f5)
(k 9 33 0x2ca8a8574bdaca3dca985aade17e4d88f92e5ccad97118258c30c5ec971a217eb7a5a28666869a7614ea28339462a24f4a19452ac4b4a904c90a8a81b6b18ce204bd91328621cad89722a34c55953163304c999630a29c448a923e344a99eaa39571ce2e426c29c730ab50c5188f2761ac55d7122a41c618aba265ec6645753720e4f4c58eb2ae5cd2f0a89ea305451152e22943f88b1561125f9ce26e26eaba3e2269384b89dade6bc8993124e9688f9962764b493843acaaa83aca18c61ee519132be30c6d8a72f614e146428bf34c54c6088d0964f44d95d0fe29c898d332c8fa8e2a22e636cf520e32c55c69a3e2829393b065a7a829551ad0cb4f493a5ab193e11e28a02c9cec08f51965149787f0de1140fe2283221489294b886d06225a54c9d859a7a0fe659431732a65bcaaa8a67c4b4b7a8e41458d5d2620cb19d791d6141246c396520a3ac479632f27b8c5891a5a61c7baae5485745952d1d651ca91ee5c4b187510268855cf74540ee2c95f16a45859a5e5ccb194728644c8f8a70fa1743a89b196214ae87f092529411ea4c44bcd10852ac188bf0daa881dc816842947102ba5a12f33c7baa214a5451f2762240ae1e8310851464ed710eb2a23fb0207b10a96836a3e5489685999eaf84b87110a294548a33d4136a889687a0f6ab9ce15222c29551124b905398b1661bc2294a5c43dc572c258c3687116a2fc4f4449a20c44d99a5d8cc8a9a6e34cd28cd34226eb79790bfade988a3af62a2978a3a2a25eae834cae99d2ca39c65aa239869aaa26e54c73b260a751cc306d05daa232d99132454a995f1865f543042a5a4c56324e19630a14ea89725e449cc105faa2b88b789a11a8a821515704ae829ca53345e48a9872c6548229b62642e52d5150f)))
(br 169
(br 135
(k 6 15 0x29628a6b87a9264b4cc8a31ea33c68aca11eb986ba3e9b86095150c50ca297939c5945fa2a137594b99431ea4548fa8e0e664cb7915063514d3)
(k 9 27 0xcb2fca58810be214b78772e61fc4da8e11e2fcb51ea4ecab8b30b33444dc968758932fc558ae91539cbd93b0db07d24c55aae5144b55512e1fc55d130bf49c39c51ade0be3345588717e29451db71265bc51c9b2264ec4b52732c4ec544a1afe5bc89ae211e1d65f9a64f828289a8e36ca593b33e3ac6997f58c34c58c334bf1ce196b88732aa52cbf88b0ab34c5a8d79721a64c93e8f81ac4786da264f84f9361dc738b9166678898a51b11371cea887b22a49caa8bfac622cb90a52aa47c9d85c9ce2ac491960208b2a888f1a255489062ca51641889b2aa5c45f88f1a20c833c5936c112528b51662a2d89712c60c44d8bf3342ca3169ba5a25a5551f22a549761871d632c2c9272f623cb1849a96594a291f2764544dc2a5414f45157127cb7a0e23e07939c3ad4755cc125a544bb99f1d62fc5959923e9b96f07d49c5fc548f525a5954b0a94ec19aa8a8a03e94515642aa22a4594c10541f49d8ea2ae2ae738a919e47c8392e0a90f2b29795544ed630891a2a089689692e2baa8815116304b1a7a0f25c4188c113e58c7b04292e2a2838b324e1ce60a2a1074dc2a52d10747c9d9452825bc41cd0a4e14b194e715127a8a883ae21d612647c4b97e3043b87f14a2a41596f15628c47a8e318a589baa219e8f85717649c1fc5f8eb15647d4718b16649c9da2a3822a55506b0b2738bf99922a4eca8aba23e29475124c90bfa5a2eca293b2862c24b5370bb1342484f996072694ba9072de514268772764b4a91562ae0d69b8938f53042a52d1766c4408c2aa241cb881c951514694de95532e4b5316bc5847a8bf20e5c4368ea19225cae89b1562945a8bb0970f431955196124d8b422a24dc56caa9632de2de96aca2a2a190728acc85ecbb95d30edb96330a2fca397120e2a282a7a2a2304ae8750d60c65a88f20e32c3d4498592942fc9f1566984f4a9504d7))
(br 92
(k 4 11 0xa71461945512626c5a85d8da26441c8790aa88a9)
(br 109
(k 8 25 0x54835c648d317628e5fa8a43c898aa95750c41c51a4646829d452644c5990a714627c750878ea51cb508a90f32cad9752ae3d4a19815f40f750c97b423049394b17f1753248795128e9b8a1afa24e549631261ae4dc3dc4dd572fa4f4a891525e515430ee13eb98a386358c41d2361c51cd30cb05f882a392f2ae23cbf8448ee2a2988711ea5cd9951cc98d32c628e5186f0fe4c43d4aba5e03c51d3d19e1362192714b1ea5f849a0e1466590f18b25e3b92313c286b29573ac50c91a26ae89b9230cb4f4a889e92652cb09552824c50504ba5e2fc2ae9797d14ea09312aa51458c4ba8e18655d5f0ada8e698a312f0eb2fd731ee28e87853a462ca8383986094644ccb0bf1ae3ac9312d1264bc5e5450c335ca895752d7b)
(k 9 34 0x16a21450c991a641c55c96a5e5bc9e87913d33465aa20932fc2fd0734cbf22655c6591512e49c9f0ee03a5389395633c8908f01d22641c9393e428294490ea3e873834c8a93e1ecab8472fe1f4499230ce4484f94a0a48d04d5c42fcce945126878af8bf2261dc6597611e0232ec6788508e23ca505399d06d2ac891ce30c3e8119760a48a93e1ce87971382408738752e29884689614a19c5d8fe14e14e4499a0f5294d706d0ee32c4f43babe5980e8bf0821c422cb318626c6987d2d42d4538891562ecce88f166604d10a727a34c498f52f223c3885288f0ee13e8982048f4f41dd7317329cb51461732946b8f52cc2d45399a17627c8d0669730861763b943294458971461ac479130fe448a8859a7a5c43f8d741427a5a8cb0a36ec0ea4494e1ea599052e6608448b314e14e4f9d613729c3b913146262658a89666885189f1b43045e4a741c5902fd470f2664a50b51245944d0d75440e25296509e3ac2c9262beb88ab99a22a739730cd0b227a9d88f1ae39c9f077143214d10b89474ec1d49324e28e5f8b320e35ca288d3042e6498e743c9916527a1ae19a538b31ce3c84f56558c5f47a83ab32459b10aa35229d51079132428166264a717e3c8e710a28a3d8515e41ec538538f24482a8c58928a83c9a222a3d47393b2ae1121ae538f20c83d47520e39c1fc5f8e72647589f24e17e2cc4995727a468ab304c9574044ae62cd3709b90f2c64497d19e29c918eb2f2a189b9651ec51d27055a6e24c3c97b2c644ce294714ea59310b792f17e41c114c15e441d6319e3ac528bc8f6665450b319644c6b96f147226e48599d6514839314ec50c538a39430774bc2ccd706b1ae9bb0e18162cf707b14e41c35d373d43d4c14f44ec89923157132a190724e276a593d1b751464c919731fc2fceb0f71d65989194b2e65fcbe8c912660a2aae91f25a54955))))))
(br 152
(k 9 24 0x2ba36c5cc6d8f5164414cd11a1b62284bd5d294665751531ea284d78d32b65d4b08a7296544a3abe1b41d41d651c4f942b988a9362fc25aa88b9ae25045f9151665d4d11821840ea33c5f8a395529c344d316ab390f14a8f8a097124c5cc5c44f97e33c558b339c5cc1ce28c49a8e5541d4db1a633c8d9452c6cc9c10bf6b468aa60a55cda90c10a11ce44cd6b322955d0a50ea9d843cae93647c47cbf35c991762f620a29c8a8eb5cc46c9b9ea50c5054b14202a96a86d5ac6332ba8a524e2e2b08a1b1a28a8f822a5a57c57d3735a2de4b48f97d2ea5e58916152c8293b17912732c6ba82b380de8a8b50fab3845132714969412e23348288d5540b29b94b17150c9793b14aae8454968eb17e18489a8e47c43d232be2e2a193727646c9394b115554454bb17d574d10a5afa5fc6795f26e4148f9710cb50435d1b2aa09e2e630b124ec9691554c0f55ec8792f246554898bf24e26e6589b2ea6d8be8bead657c97aba47c96b52548b385d842a1e52ca887b952bc9551712fc4d89689f3449d873847c7b19739c4d97629c6993b1841475c5532a22049d9ae27654cce98f1ae544409ad454b9)
(br 160
(br 100
(k 8 27 0xabb32388b314235c515170c49693b0671562fc8b8429760bb18c9314e3082f21891a0a4969821f420e618eb16611a2653d0932565184c98252c591732ae5148393d2361c45191527c5292725e57c6787f2b64ac9e86b20e35c308990fa2e650c9587d296594a71642ecbf0851145c52d1713040e9b60db58c6794524e1dcb383091b20e26c9387722a44d570a110c19cb99672b6294be9631465ecb0a7617955c9d8493125853d0db06758d652561272768d88db12a9836c5f87f46ceb0933040a64289e9ae4ac9198922e54c2ea5a548a38c314e1862c8b30ea08d2cc539ae0c22282ec610b2678cc87a1243e8ab03a16652893912304f51510ab16720ea8912085156839421043895f1324ec41cb192d2a45c5a911327a4bc9393b1eac48cc87a1132649688b0e23ac5089206210d2b3442ec5f8592ae4f4449272ea52ce7)
(br 84
(k 9 23 0x22e4b53d08f3dc598918ce554235470611ae3e84787d2ec51c3e86111a958598d713e55499096aca63d3b09ea5a3b85fd2d2ae4287b9a22fe2ec6089689f4acc78c58ce2aeaa91222e35d1b16713d3dc3b8cb25612328e9e92f2ea57cb19d54b4128b18c256caa8bda8a1768db121a2634d892d1a92369e97d28ab888d8d70b32868b9671572de7b86b9825d450a2a1672ec33cb3aca2cc4b9271635ec224c109b9768d8daa8a07258d712b611b19c899274541a2624bd9612b6594894b417e24eb0aca1644d90735c49cc3844a5a3052b15722a2ae75896a4ec6b322763128a8c4ac64b55309b09f16719c8399620a7b86b8ee2ce9e95501c9b62cc659761eea58ab86711328e32d67594312b38f74540ce658b628a0fab186d97b55ca1147086498afa4e2e258c58cd746c0db58d1b2c244c8a94511320e56d571661260cea3ae62e627cb095b17e49c8999626e75a2e31e17eb1aa609f06b35c8d15614c8b89b0f624c5981d0b20cb27c8914e1ae3e89930579)
(k 9 30 0x13736c892a648c5190731ea88192c20d65f8c30a1132174ab1660a314e4bc9e8b32de2fc598da5fc978bf14e1f432a56a883d1473041fc1917935c3ac413221c57108911416551c368d729649c991761c81d0b51ae51c310936c417935caa88914629c95932308b89470e25845d99a2a236ac495519ad484c8921ae554a289f2564ec509a97045287b82e8518ea508188a325e5152b1b616aa986191a25c3284c8bb59c3a96f35245d572b64b435913113624738cb10508936c5196f284285071ae17f1454bca74ac1325091a14aa98458959261d4454f723615c758cf2d4142278771d66185bd2b2cc14a5a8e21427a8b20a3264598d725e2fc558510921547a87111a2d4c107ba5e1fc4f8bf19e668284478cd19e1fc4491b12e4c9470992fc064ab16f11a5845f83d2ec11227ca11562cd8915112428e4ca2a16f11e608bf22e4544b8c31765c459872156428dacc85382c64ad6b2961a64bd4724e4ec33d231265388f2a60ce27cad87f2fc0da50956256599321265d84144793b0ca3345592d26459b522d4d1)))
(br 168
(br 100
(br 104
(k 5 18 0x4bcaf95325a4dc1893d0922641d69b8ee51c2ed1f13d24c5bc7911325e428a12ba26e8392b)
(br 64
(k 8 24 0x29c6195b36c598d72e226e3d52f23e1575dc3c95d1aea192b05ca86b18b98f54f414ebba96332a28b098d09a5c4838893221b6d4867a3e52c5d19908b2ec47cb32964ace715d25e23ea18d4a7a4b4a58db3ac1766d93d29625ac29a944c328e72ea9b8a71ae47c174f52c644c958284bb15629cba95d51c36d451665949e8990a725658c8992f28a30830875124174850f212b1462e8898856649e865079594539721ce1545ca2ac488f9651774dd05)
(k 9 29 0x27a27915624a188fb9251c47c7a9ae3ac54ce72ba228931454b43d43107b58447c65352c28b28b18db89912f2e4264bf165054669a9089645852c23d41588a41d9908924662cb09372e61724c9076646686527a47c9688a644a585ca2a112dc913352d08228a199927a48c449130625f94522a0f51149f14630c6089336c684624b294325e0e91f04566446831172654a292d29c23c6d9072be35c3e8c31666b49e9c914e2e4d492f55c2a6574ca91f199224664bb0d729cab92d15714e5e4cc889146554ca8c131e4b4db1144987a8ea14b614898e71265acb19996b4dc81ea9b92d2ee2280906258c89acabd8ae8a74144dca38311ce554598d70ae9b635da928a28ab087a9720fa5cccca0e6b44b5134ac508264b90bf08a30c5d84da2627c5585d2146697508536c828428ea1f41b69589b2ea0624c91f30a2fce48228f23d43291a41cc4839c454f412e27d5324633c286b99b61f447c2de73ace55c538d721e5546d8cd26443ca3b16246af90715f16347d2f5e42e49eb520a30f62ac4f86512e1f4550a411ab38a73043d55d5c441cba9573221771eabd8c31826d8cca8626e3045987aa862245394b1895cd6712f58c1993ad651262ee738f557412e3acd491f4dd05195185624d49c93723d53d1371ae39d2b05d89694e304db18923ea99d11896e4ba93d25ea28a59991b651c41d2b44c36c3ad2f21e47c678e71ae13e28cb905d11628d2b0f55d43ac6786694e4c82653d0a31e4ab85d2ea44c828cd2cc35c8fb52166609075c459)))
(br 92
(k 9 29 0x5c46643dd4317e44c8f98b59cba851a7ab889eabe2945cd6500a286aa8a9b125d8af92d2c2554b29ae27ac28cc84b143344c491f2ca6cc5298f30a3d52f22a12f2054b0d74dc05d5c44d8ccb1254cab9764dc538d316735c8a85c4c296335c68acaa389e9450bb28a12e35d471634bcb28a3adeb38a9b0a2de6891515352c2053720e17821e58c34d471ae1762e98f20eb3ae2555790a99572ec879653025bc0292f3325548a868a96724dc9375ec21e2e24b8bb6e45c49314a1aea398507d724b7889af21a2aa85c4990a2072408a52aa1e483889664554b995f2d644ca393d55c4bca726e1a2a591527c344b39152261ce2e27b95f2ec2e94520e28a39caf907654332b891f43c2ea24cd130ad68cc8bb2aa6b5370bb4f4a589e89e85714a265672be5d4839555e4296b383d50f2ee5545da6e14a9e89ba0e5158914714b2a6b29712be5ac8f8a9a7a6b86bd3d28e166c28d111f29c9b868a2641d230d696328a27ab5b12664a382eae21eeb288aa5e55441c24cf734427ca31531aebdb1e2c85db5209f0439a628c24cd70da30d812aaa38378e750c6650f09f54c4dd5f0591e451d2f087ad657dad0f720e918b783f9a627d130f721e41c978a39ae50cbf1a92fe4bc8393724657d3d123366b182c82ecbf13e17e878615c45293d25e1b5604b092f312655b95152b)
(br 76
(k 9 30 0x2d630243c5bd2b33e6146b97f2a62e2898a1aaa634256b5a8a2cab1b324145957712b13759496a5e57c21ea28d133a6f4c6937112644ba98548c20a6b8e74f44dd4b08fae654c44c59c670ea43c6b89b0850aa90a688a199a5157116512c2ca50d674542deb3b0a0ae2fd2b0755fc44c6b97728a58d5312d1d65dc33545174334b794a30a27c3a92ecc89ba0aa384dc4dcd723e56c679632f22cd9920a52cdc93d6a4296b59051710d30d329c7b889182615992ae39d471262f2a98b308faf2164a59ae1ae1424f49f17e6d85f851d673443986129625c2299d1ae745550a71452fc4da1e12f29c344ab2a61dc738979662242ccbf4ac554959371373344dd0505951430c958bf36cba93d182dc82562c8d7614a5322096b1658c89af652c499d10922ac598e723e4ac9eb52ca828e9b9651711716054366450d6325e18151c97a2652c27d3d5742ac2855525a39c6790f18623c8f95b0c350c32896b9a136598b52ee1432fe5099f2b62cc829135cc5c5070a14dc608bf0f725628e4f8772a633c25889a5e5dcad8b8a1e6898514a25a3458d68451c2d4538eb4dc51d2b20a2fc52d6315544c316c09774f4594a592d4bc164aaa2a1426d40ea5089b11e5943087b09a5744490234c3e86d22a2fcdb053a8e5091f3766b46796b146c08ab20a56ca992f13641cc28a39855dc2d51331a58c5fb321851754508a27a35cbb8b9a8a2ca4ad7f0d758c5750f0a706134c3c87521e47c1d4bf146194515530d76bd470e70978b250809032634b181d08a10a449450f2cc94a08530a30e5752b284759630ca0dabc8afb2616ab7847d4725644d2f12b5148a86112b6a422ae214e59c52c29d3727c9e9153341234dc4dd6711ec092f2c644c4dd4b19e54c5f8538ab47c33d7312b4f44acb334589)
(k 8 29 0x18633435cb32a62fc14e1dc6589b22639c7527a1646689f28a1746983a9262ca174ab62436d5310e0bb1648d284228bf2244ac16428ab395b22662c738bf23e2ce36c2ec34d2f0bb1ce2991f165892ea2ac8907397636c81055b121b65d4c38b235c598d354d8537214e3a80a719ec49b6114625b705954cb78b3a1e12f2ec51a560b22b84fa0e2ac5f912cc84bc29c4dd8b2ce56c3f8bf15644b12ae8664590141898d0a7414a511368405929d8b2e639cb09af08a1948f84bcf519647c739573323324dd952d6bc87a8e723e248ae9024b42c63ea560c468b521864f49195d2fe5bcaf92f0ca1143691f15d2cca98e717eb882284f9126b4c11471532fea193d226294b5))))
(br 100
(k 8 23 0x3a84d10a664594094b88b927a2ce4495d0fe1ce598b190729c224224a736c7913d14a668b18f525a39c428751244513b25a17e5949590725a519571665c49e8f512629cc11420fa0ea5389b0a71944d09e49c328cf14e4685381a1991d4190751541f43d0a727c669450c1224304ab1762144f4b905d0eac4823c7527a134a12042964eca387527a26c598f2124d113d12b10a63444d2d28a6d89eac625610c9693b62c2e26d95f19a62c4d9132ca1ea9e8775e4214a118226e24cb293b46c598214930a71ccba91b04a08536c9b1561425981c8ce27ab19ae28a5bc2191b13e2fceb0ab9134f4c5963246554be9272e64ac4f53b41ca9)
(k 9 21 0x9f0bf224204bb0e20a72245587106a0e88f04535c126449820f2368b30625c41e4b89810da124408b32562eccd2aa1121120da44d99116c492b2e214a558a298629c2cc310725085095b4ec46c669a22a62e627ad7a8e56cae97117324ea29ad1455542e2a3a462e6555071470bb5cc919552e2af85957528a36c93a6e24e4dd0f1272c6be8959632ba2aa5955711724ea585dd37236bd8abb5a32a44cc596314648cae92b4f45dcc5ae22c652c9ba5a0d75f49589eae29d86b89e93b45c4f5712cda918b05cd7151c91975514dc83591210f0f5651171ea2ccaeb520892ca6d8b32a62ae9b95d2ea1ee8a96355428ab5a0e22658c879712bac686b9712aa968bbb5acca6e5ecc095b2de5744b4af9ab21e5cd4b2c625a538d7af236acc85c53d31a3d87b8f518b32d1518b15f49d6514b5541968b94b3665e4918a319a33c7595d51431a4f462d454b4bc8a59ee06b4f4670793344b59914524e44844ac62e6515150bf09332d1b12d2266b9b612d57c8da763224f47b8b9a960ce9b93b23683b1254835caaa2a5d43044544f84a9382568aa8e57d5710707a082aca1e88f51cad87228e8785958114703d0e5275e418293a9658c6652d1570d72969392d2f241d8d2e222aa283b88d90a24c4f8a59ce1fc1fd5511e448a38cf91355c9395b19e5bc27c8920a634a5a760c12a439d711ad4acad95717f63c4ad631a102ead6549ae1ee57c368eb1a639d4706d2566882846d0b8b724084f9523441ce5d96631257c829a11426b8c10f53d19927a1761666b9521666888aaaa2aa35d4b31e1a251cccae2256448c5a1e0932a5796a4b9))))))))
(br 123
(br 137
(br 160
(k 9 28 0x6642dc332558b3264132368ea4f42ac490721665d9421325293d1462fc5997d2643a88d08220c5d8264b710a33c9e99322a234598b2605710559992644799536a28c468b317e5f46b8bb0245c427ccd0e23d49895531223428981276124450a50b23085d8624491ad544d48611b45f91209322acc98213e5a8b38b51762949c97d2965ec9dab20da52cc096525a28c9d8cf17653c558b506d304229d209f2aa51cb288517633427d396649d9c125a1825a8d71d20e83a8bb06d3a46686519e1140fc5b93213b2946106d1f40b22646696e42828eb89325f84c849234664c10b32d45945288d166114989792a24f5590c4284285715842646b9611126acb58bb13f3321c8d3a961849e8019790c241cb581913f21c2293d1ac63c9fa2a1264fc5096b55c2341305d0a49d89ea5a046a72b185585e21c77021c9f1ac149470ee9589d85ba7e988509312cca90b72962a2a3a360a7a86674b395227c4c8710ca1543a97d05193d13e5096e27a33c49ac21524683aa621525f8b8b522622725093d2cc2a51b08d1522249e99a2a22ecc78b30892a4ac8992462fc6793f0992ce114ac91719e2fd731594ec98b1210a41c5096a6887a82854b2c24fc3a57729e41d6513f0bf46d990f52964f474a2e0a8b02a38499815ac528508ea106308bfa2e9c95909f1652362ac449262a4cf2464c535)
(br 79
(k 8 27 0x17d2ac548bf17214ac6a724549e8d49cb30215440a962fa35d8913b64411a9c99d5cc4545cd4728655c439633224f4b29555c431e9d96e2d68f8559612ae7a8aba5a286132be8e95e4aeade24c6885316e2debe96b20e4f48f95725a6bc5f97f28621cbc9632ee10aa5ab22962aaae98933e5bcb98cea8e3a49d860a7e2b29686086a27e594968a523e1647489927650d710b5142264750c12342e6b8a7a2c266c9a89911a4f47494b15965c7f1572e24ac55d2d2862ec4f54b2aa0fa9a829afa1423a81e94a4ec1fc5f91a9ca2e0bfa96a3aa20c151d0f05a8a59768b8d31561a63a4555152863d53b1171fca899e2864d4689670ca55c439630b7a76ac85196e584bc9510a62fd31)
(k 9 25 0x5b8a95849b264ae86f1024ec2d8f52e28b85db220a94e44da5a25a59842aaa1d447cd105da2e294838d11323163f9551ae1d43b967564584a30a92ac3d44091b2e2574b0a6a14633d0f11713653c3b8751564d4e90a91326687aaa21ea2645f94f16647cac855c52d3924c3386315747c6784ca9e4fc14c50a862b2ad8aaae28b8a396e21ed98be9561ae1563a41c4b91bc8b85f23e2dc4e4a90cf5645654f4ec55c45d7f1462ec4e4bf0de316878b719e5ecb38b990f4fc46d7117d2ad7914b5453f2fe4acb792d27a53cc395b13f5c4a189caaa0a14e4499714d419e9c8b9afe4f45b99b146ac85baa21ea878d71af16e2ecaa9c51d24ad470bf27e33c9e8891ae558a79612de3a49e89c99e2ac6ba7627e272678931ae5fc3f90f17e565310c796743c9687515612d5c4ba98f17e9f82caae1725d8558bb1d622c178451bc2fc7f13f16c0be9fa7691aee2e616e7a93b3045705c93b1af17e294bb16630455a46246ac89c8b8a2a6785c5150ea294bc9511562fd3108f21c4ec1fca11d22ac5cc8915222aac89faf22cc930344b3899256b894737e2ac9f87f48c50d9530e52c4e55515b10e284608ab2aabe98b55c2ac2d6689571765ec4195518515655c68963176b39bf48d1f0ae94b4f42646127655cbe8a79572fac687518d3a424c8918256d170abab228e8b9ea03f9722a44e4e90ea4ec4d8bb45c559a715d5bcbd855ace1569599111f35c33c2ec388b31d22a455d4b11e5d4ada2e35c5588baf659ca7b0e272aa8c5ae243ca8aca46c8d)))
(br 141
(br 115
(k 7 30 0xcf21e2fc1948795143c8ba464a4ab8670ea4149a91528209651cbf0830cc2ed6b10f28c3d84d5232ee5a8b71420ea26a879232bc15ea390f24c33c7f2763429b9362ce50c50cbf3ac0f6a19472d62dc458af0c999d26c438f531626e578a395735ea199b1733ac933469584d8b997715e959562862468783309e4145b81b09622c6099b0992fc4987b0b24ec50451a6e20c7591e1565cd1f)
(br 61
(k 8 25 0x10a9d9764ac2585f0ee2565284991663c6087f17e264164af0499524ec9687f23e2fc9b9d60caa2e1fcb587720eb188111e64cb39372ee1d4529361764dc5288907e2bc498751363041bd2b17e5184689b1466ccbb9932ce41c9595611e2ec8f89b1674acb705b88f97626c6dac61fc9b8a318c5dc4f42bc592e257c4ad950ce17e5d86333629e96a2e5988f828cbf2ac478318a336c4ed4335c19a598a333c1362bcad906918a48418a34a45d95f25a28a9194320a4dc66d351353d48f8a792b26e28caf94517650c9191f24d0f)
(br 70
(k 8 20 0x5095754474a465ac2b6a1a921769d8a4a0a45458c6da5623e6b8c493b28aa3818c59a2e1ae9d9372f2276a18a8ae26048a95759443c6b92b27a4ed770ba9572ee4ecb18934f444851d2b52c128558bf19c36cd70251a22a4850831521123383f2762642d8d718436d150af1492847514327a1d4bc88722a5444d8a51261849b81755b15628c890e25da821762bc5082bc935ac2c8a48bb57c5d88345c6088714a684b591f2cc4ac5795f5dc518518d7ac6182a1a8e22e514cf0cf182878a19414ec43c5057348c2eca395f0de2bc3f96528a4aca794321e4ed671630612ac4086f2866b88a8a111626c5f8b31d529)
(k 9 25 0x1292babe93d12952c5c89925a4dd652b65c40ae6d859aee514be8a326ab08679560b34a48b96e26ac785c9295ac0b352ca1aca4dd5f08b840a562b96b2e274850c574ec43ca7a6213215c9d9ae1725c49aa0a136918b294f35e5e4479672b64dc6b9a3146252a1a8e1ea2968b92b276a48b58a8a6a4f49b93b16e51c4c97120ab18bc8450933a43f8d13325243592907f04c88a419572924ec968b308348c3b84309b106454930a79261f4612a420c1361143787f11e264cc957296369521f4c1054935184558af2d40da1bc9322a2142f8d70592bca10499064d45f8b72b657ccd8959565ac53c228af36c1146311748c890611a22a4a314b136214114d116a22e8a8d714a28c751631170a93ac9ba9e16a6d8a314a30453c5991e07510a284839064dc6d95e11e41c35979166184b708348c20cab0a50b634420ccd16a454968a91171bcbf27615e2acd70a78b320e5ec5f8b720c24abe1985799e12b13b20d4f08735c45ca39362cc918b71561372a46d99e049ac6a78cf26e2cc4391e2565f8498a1117084989232764dc558cf0e26644acb72d45445493734455cc09772f22a5352ec2ca1822bc872f2498a197656caf97314336c8398f17f1064f49a95731e5dc3b89915e598b996e4ec50cd714310e2cca308348c2d4cf15d41))))
(br 130
(br 117
(k 8 21 0x4fc9f16313b24c9ea72544a58532d64d497947039c931643a8ab28e5ec9a92f4dc23cbb09325e39c539672e64184e4ac94927aa79470e62ec4fa2e26e5f8cd84e53b22ece9c12924f41268bb5e2724fce709351c64d71165182705611555dc5ccb199b19d4e46097727ec589cace4bd2b0b70a14bc2b8bf1391b34ace71175cc39c4b12f2bc4ac0cd6311e4989cad6132a8814d3917629cb1a6e26e559662e5172824bc4d96b1b651c4387b13b2dc29cc10ea27c269510ee2ac5f8b334c27e9b8af17e11a3a8b99062ae2b9470aba72bb8b89a127a51d2b1514bd23)
(k 9 30 0x47c539571731269b9391811064ec11a35c509711495056b1721555953b22e22e418a5a5e272b0ac61ae2ec132b192622c4184990e163214451ce2ca38b261a55cc9b96132a5dc3cb4253d2b09e9414ac388810f22721c4268c13326243cac24c44cb1a12615227c248bb58c418a62ce47c9c8c625e0a14e52b1d412b26411a49a720e4ad8cf16e23c4aca72e25c89f12b294b087b157504558c12625648f824c4ec6127a5c91f0ea27c5384d1562c260a96698698a92e62bc738a12e22c64f4d097d31e41c43875524879610f24c4156b289d9a62943a8af27a43cc78cf2be39ca3a725188b898a3ebc89791f5449e97f2de959672e2654c588f27e16f1a68ba9e2ca9b853ce72ee1fd5b0bf2ee558b094b17256ca4ac61635949f93755415e9590601f9ce1ec1fc933424d52b03f5bcad84f11e5b8509ae33caf82cacc87734e63c669352e220caaa92978bb262564bc95123e598284538ab1329c8a885b8ce976142518a71569c846aae4ed771394d411aac9022763089d8722ee10a508f2061234cd17109d94a2bd391ec4d4368594c42644512b2622cc5d9713445648f9572562ac234bbaa2608142468af2762763da723343084510234460b5a13935a4695521e4fcab9310855dc4e4612a415e5646089b2964ec4aca5b024685f8c25c81d42e55715e204418c10ee24cc493b2b22bac226223e4ca5e918398a50a62344ac2b87d14a2c63988d2845053b3264dc08d28467a72918771490a745caf1072564985393b34c1425b88111a2643d93719e184498a728c15e4fc378d713e284499325584c8579424c4a88810ea1841d4a50b21e4418d31242829b9171772465049d9572c69597612355c52d6515e2829d94956426c3b85916e2ac4ecad9992564c9820ae08626c5386312b14253c3903924c0953b5945e46110f2bc5e52302355b4e4499792822053d2a4db))
(br 131
(k 9 27 0x21e538d32ba57c3f9353161422b8578f69c8a2852a728f95703a8a156cab8550ce204878de21ebd84e53b24cb594b48c3584bcb717e1dc459552ce2ae9199b09796716eb98498a52ce2dc9fa821147a9492ca51855d2315c28d8b1774d43d93b4ac48c1bd3b0f63d4a49652ae47ca786312b52c499060f616a6993b1264d89193b33c2fc4ed3f0a54e45b96f31e47c6795f09d8cf23e33a461425449a8b729234d2f1552bc448a092b11a66cb292f0455144ecf51555648f9061232e65fc4d89197e59c3fa564ed772ac2ac5a98131e5dc579571524fc49854ad64e4a791f27658c5c8631066b89493b2965449a89aa5e4e49f05089910aa0842a7221e58d4903d52f1024e5512c2524b5a962b64bc9b8c114543c630a4a824185052b18221ea48ee08552c5598b1ae504518d3272305590b19734bcc090f57c1ae7a8a92929a8a0aae28a3125ad6330234c6b84db36948cd83996317f5dd410f54d43788f19e2568794f31e57cac9262b251455c932721269f95d09795f20ca707aabe8a85493917d20c630ce87720c731610fa9585182a4a3504ab16352c2aeb197b4dc2a4a49392b26848a9711713055505194e4549b8539ea14e3b8ce95558c0ee478ca1f429d8b0b70fa14e9fa562565046752913e50853d5513e674935cd3b0af9062142b85b99e1d42a47b21e4ac97a466d8dd852cb794f2cea093f58c27c2f13b1cc20c8f88a2e2389372f209350424c9fae652c4fd1f2b6cd9510235734ecbd96f2ce0e6ad95713b53cbc89ca3e5445f96526ec78578a631e1729c8c61712c64f49b9394ec455a52f2ac810646a761ccbf9372ac4acbb99d11f2e69d9374a415e2e247a7647c58cd798b2a2524b39652b247c9f0771145597926ec98276498bf27c4d9372a214c94ad62824dcac96b106698698b8906554398ab2929784993b4d4eb)
(br 135
(k 9 28 0x25a3d8959762ce4d8b3aee51ca2aee5f4c495926251c9f89b2fc51d8f14347d232922569a94f12b12364d170b9a565b843aca4dc678a193e0f6b1828a9592d2ed2f05d8af17e4b42ec9b0af1422ce22c578ae21c2348f5dc63d2f08747d2319e4fca496522ead89682a29594e1722929590e3052f06f5f4096978ae63c235230874d456c6311729e4d47a91f1ec22e4692d23e286b294926a4dcc7926182256538b527c24c29d6b57c4bc4194f22e5b85293733c1722fcb38cf29e2349b0966243b8832b6a3833a53a564d4b28a517e25e5a8c12ce5e49888f1ae4dc3d91f4a4d30b724647cb58cf28e5cc5ac6b91a4bd4b095857524b896128a5e44e4a485714b5cd2913e59c9f93108f4dc4acb881dd2b1cd2f16125e5145cd310ee4e4a8ab614956c8b94f5644bd2d06b9653369593729e4b4ac9462b62dc8b88f1826995f0b19361dc4bc8326ea3859458d514aca4a6a18f4bc28a4e55b1ec26c8d48cdb095a4616e28a3a4249932fe02b48d6b29245cb283d0b75643a4a30a64a44ad2f28e5d849a9e1ec9b09b264292a18d623c2851f15e304e7)
(br 139
(br 117
(k 9 26 0x2c69d86982e95924d4b0a64f49689caae2c652d7b059483292505632766bc504acaaa4e4968290be39d4f0409062ba699361cc172ac9492822ca1d2948b72f25dcac94913eb193d27658453cac91525a4f4b08735c57328e13c4f95730eb186707e14e3f8a511612611a5bd631162de4f9a62dc58c5b92d2ae126409360e22f86996f13e358419632bc152bf90e35e10241a5e10e3985bcbf93e292a7869a5e2bc9d86992f5547392d6940930f4a59471a62fa5388327c29caf09314c5fc7f5cd2b029c5b5cc6987110e0bc5d94708a39c4e45f1591cc1d92f5ac2c25649d8509b641947176ad853c5054b1d24fc9cac66bc64c9f0e613e6985f15b5fca396b1ce4b4631350451795056314a2dcb59612524f422c5acae92652424c8314f19c284228ea29643a723262b86ccbfae653c0e57128256c409ce0935fc9a95b16e16e978e72de2bcd78a704b17d2b052a3e11c2989314e584a789b14923c959765984493d2b20763125389cb1e67c8d2ba4fc4ad7311f39c2b8478670ea2845397316a2dc409292ba2f8b1aee584a394116f26d23)
(br 109
(k 8 23 0x1760ea2ec53ab234c3986085d89b16e2642d89318233c96ab251450906332564305472aa5c4a2a9e468851262d42ed4b27e4b4a282e9422dc9e8b1a9e2bc6042c8b51d416e4193214e6689d95b30549057a869182254f1525fd6114304da86284bf93f58ca396b0a3a86b992315e948142418af0be2e25388f14f14ca282eaeea198918d2aa50d4b4e41369c93b15e4bc258750e634c5b84d96a1065142bd392c251d6313b0e6294968f52ec6b1632925f4b99550d35fc3d54125a29e5745f181282b8850894a9eb085b9550d69c89185b2bd2b)
(k 9 22 0x5789326a50c9499b25a4181323d92d142514c59772e6b5a7215c0595ad390ca19c4e58b22c5cc1d54126c0294e49b28a47ce716b15e2c63d89796e7389b25e58c4bc8717f1fc2dea5a9e25e5b82e9069481d56b2645bd710a78af2e6a48e724c52c97a820ea53c5c8611234f41757f2965045fd632ca0f6b7a7229e454a2b2a2ae126b989ca469683a8a58af4a48a838aca126b18c116e51448d3d0f65bd6107f3362849692329c2e2468e93421b42943d18216a418c487b2641eca92fd2b08f10613b5f4d78aaa5e2567a89c8e2a195b2f22fa2b6b1ab25844acbe91f64c39cb333629228a95a824b4af850cbf31656c29d2f28e57c6788f23ea5867c9697e14a33e2bec491a39c40843a7a56d1f19f1bc47d3b0bf2b6bb961039d433124a4a397e2b841a821ce50c5999e14e2fc5dce734295a462d62562cd932fa5548f88f0c628a52c9ca8656c9695f53cbb14f0850b510aa193618c53c4b04c8a552d1f0418a72ba51d4b28207e5f85093e22c439261351264d8b605b9428f9470752fc4d8d613e17e4d91f1ec28ea197f0f636eb192d141554b0af60672c68f94f28258426c7b1162dc14e4693e136a3a7623e12c4585b0a54b4d597f2e262cb59661291d4574a0a729183a49f32a1845244d8a5282bf94f13b4bc9c84511a2c258c574b1a924a4a081308a13e1bc5529c2342292f2e425e2349d87d26c5089f1263047107f1634bc6b0a096a2945248d08a15726c572fc14266c8711a12c5292317e29cb34acd3)))
(k 9 29 0x4ed7b3322bca78c1172264508eb1021c4dd8872aaa18ab13130253cc599315633caf86d9395ac5ccc98b9a829d86ed3b182284a34dc1d64ec5f89f1ae9bb1e25e1b450c9b98d3025f451d292c25cd5d2aa4e4d30d305454f132664a298b3025e49e9755753717e0f5564749ad0ba24cca94734260451d292ee5f5431472a2b38aeb1a5849cb0a02a5595ecc28772a23046689936cb093927659d5b1731454ed710b925e5844997134452c0d4db2762dc9ca7e16e25e7596626e2eca393f1467384bcdb34228ab589ca762ca5b89c94f30216555c813326a46898917e56d7d05d8b31462d452cd3049b0250a520b34a5731a217e54899286ae93d12f55459473ae21ea17255cce8a12e62bac08aeaa22e6cc8499ce2a266a523445487aaca554a193d2e2a389f94710652c6994f1892ccaa98b28a5c5614ac16ab893f1022bc549932b65ac438b595639cbf82ac41a765d8d72a22cca1a3e02faf66d84d84c8a93165c4af3365645bd3b29611a8f97931a55d670754fc2e6a089d95f624bb8cd141284a388d2b2071234598548f62144d8a315b344164b915b2845043d0595dc1fccf0771bc5b8b08a12ac23c33a8e14251c555412fa6b45b87b20c2fa704991d5670db2769fa7227e4dd2f09b94228a598b519a7384dc4dce751c5993d28a56cb99792865645652f2e26b55d09d89b59ca288f2ee5c42acb397e19a6d8d69424bc272b38b926e21ca2a3e11a739760771ce5f8a88a13ac4f45c9552ee2a4af05c97e2bd4517128a9f82bd5162c1d45fac21d636cd996116626cbb8a28fe1265f8e70a162d9b09916a39c4694b0934fc54b1215d15e334a18a9272948e727a56cb89554ec55d2f4ad23)))))))
(br 103
(br 115
(k 8 27 0x1922b22b25c9393a442a4625c8f94713f30c1ac6196a2465785a89b11a4389188f3344f85781e96614c3e8bb28c48c518bb0ce4fca59174bc50c9f93528e3244f8a326e47d2709f22426c4595b05caa21ec4b92d16a5da1e1164b4668871391ac9393f26e1dc45daf15e544479992944a4ab20a286514b89412464d4a49813a41fd4b27a14321ebf9230be11c50d172825d8264e928c2863294a1769d84c8579924ec918545432e443d732c2c5856d0f4c410a264749493247520a4d8324b911a26451d5d33645d3706489308614c828e91462e4bb1f414cb509b97647c77044a3e5582625c9492ec4387d156164828af14643c5a9860972e48294323d1b)
(br 109
(k 9 38 0x5383d26e21c9aab60f6498878965049e93b29e10ca18a70ce548549462a64f8b70e22ac5d9510ea15243c7a92d2762043a93d14315ca896508b95297896aa653c4f8bb1462acc916316328e2143d9650ea5387f1321cc4f4a39314bca98d314627c5d8ab2a246818487a2e11a43ca91762aca88fa1292bd670ad9528281fc8f0ea15c26c6b25e0d62d92d1ea14326c9cab61c4214af0c921e4486486721e3e8a7a0a4c4a98bb13e59ca515b0bb2947710f1525a8d6829caf504c495f27e53c829512ce4b4a985b26e1dc97a4619a2a448c335432fe5788ba7e3d45a9710ee59ca9a2a016c450890890cc30897214a899219c16c4991a0b64c87b0ee4787516e2ac5790f16a8d8a1a4e14309912e51c8792d2aa5a85345c5d88f0a74bc45d230b545416d2716e1dca996713e28c5590520c3245d82948922e4988d0612b24f48a9550a52ed3b0c963cc093904c9564185443387d1a649c8d93f2c2b2841a765a88d82248521eb28b0a765644152707f0c4989630864e4a90b291527a0de4695b28625c919530674bcba94f17327c63d3b1396042ed1b2a42820731949310a54853112648552a234c3b91e0b089f4fc8796b25e549810ee34ca888d0ea20c9b0451411652ec9c9af21e1944d87510610e5a83922a2ca6990a5b82c2b29524bca087734229454ca791724e4fd3d0b71d42155116a12f27ca086d2e22ec5b906968558672ba23c6989b27e4b45b93907d2d4f544c264558479670d61ec2a88d0e226c4eca30e621419c539272b63e842a36649290591561b4164994e4055164c90d614e3e84922423caa88d1d4878b883ea924ec4d88f2aa20cb705590a4f8498e49152529d83e8ab46c8788912329c24d3913b10c4d95b2a4184408712a624c4f8a50811f459d2907d43c24ca92d507)
(k 9 30 0x23c0ce528528ae0b611a9d9325c8594a52cc8d87516528e4d8968f523e69c9f8b32624ed2f13928c56cb50598b527a5d49694a664418e90da225411392ac2d43a86f0d61fc8d95108319c9691f1ea21c368ab12e28cc3041a764f83b84a41dc9317650cba857296ad95f26a949952ea5c4b0951176594969af26a58d532468d8832b21768296725e27c24c4f85c9361364c84195e5849498613654498a6e10525e2bc8a9364d4618a526e24ca312f0b290a24c5791f30c3b9371165384bca704984b26c5393514a4b450c870e948c8f830a0a2864dd1b2e45b84396a28cd312f0a188316a979a645ca58bb0ee3248f9ea2a61261512e4648a91120b9544bb66414a24d9961c5ac770c37144ca6a14a0864d8bb4bc28c2e49b34c2cea88772a62d44c8a91d263cc091f2ca5c4b093966c50d3f1511994bc8fab615b24d2309fab64d54b0a19752aa584ac87554c34d2f0961acb193f262968a99611868da26878ac96325a3d49c9612922bc45a4e2b22726689ca824a48b8578b754c3589b1122e4528a926e414a5834aa593d18c5192715e53c82868b162e428c6687b23c24d3b23e6492f0cd27623e55d392f224c9b89ca7a08e4d820d6312c20d410af1564f4a78a0a761f48f95732455d4b05c986325050579464e4a58b51d415e46a3614b47d2f48c2a45a8a51324dca59752464147a853aaa59c8f92f43c14a24c671464ecba86491223c5b92721e58c2d43108d2e44f4a909930c5049b13b09b3d44313508554c9da3689814a9e8ba0b256c8fa0a10a8993709914a47d0f0a509b4f4a292911250497a4646c4e44794616b294578ab11e26c29475236234418d6226aa9a627205b1fc979991ea0d6b589b44ca492916347c4595730e2bc3d8ab27d07)))
(br 93
(br 117
(k 9 26 0x36caa93d55c9191f2b6554b79434bcb2977302584be97359c5052b19624ccd8b3a7252cae86652f4d4a981125fa82614b792b27253c1bd5d2ce2ba9a85d49f29e658aba3e262978298270fe4bc6889aa3e1925584996e26a5a8309d209f24cb954454c4f92f11a2d44086f29609f5042ad67344548c0aba2465052b285470564d14bc6d94f2a60db862978a13125dc449574f49594b262584c09394b45049a8a0a7a47c95a4e159164a48c92f21472ca166438865fc10cabab608947d291372829785085536c47c9490a19a5646da7623ea58a595b23e51d4958c4a49c889a9629c958478b333258497866a9e52413d5517d55c539410854ac4ad7758c4acc309c99a918ce14514144c918c319c549394f44f413e688b2b326842043119932559059192b882cd81186a48a996351c14aac94f5845fc9ea7296a2e19217e5c8689712c25091f1963a429c23eb39711b613e8b97932448c8997258445d2914f19a2fc6d92f4ac27c558cd1925c4508931b6748ce1410a75648d2521d4429793621c4228d11920925c9122561728b8d130236c1bca71560c9390e715d25623cbf9652f22b689942142538509562824b8948aea464985393e192224bf065142658b385994224c738b947d511528a8548a133a2ac3a45084093e13e5c89a99217e548a716f4dd471131d22a49b9314bc4f53b29212f58ca4a562c65d45492f45c25e898b92de604a48cb1264ec9b8c30a08aa8bab628e7383a47549d05)
(br 115
(k 9 26 0x56448cb51d22241290c400a2a614c08b528a4d4ae99a5245288294947c0c88fa7218448cba92f16a5fc9b91f2de52452b3250c9681249b2f21fc8f88914f27229e14b5251f32c47d231361fc5d4bf0bf0ce9594a11a8a8498968cb2949f04d916948658c911224c4192e06f13e9e91f06713c5d52f175414cc9421164b4c30a186732c9483fa562d450c9b24608922cbf09b30ccd45c11f4b42cd2b45c4f55b2ea0e420c8924e5e457d4326213694896b3251c519721230cd13624c5588b13e4688f8b32a6508959868a8ae85332c9a9490c22945c94354448c9794312d12f25a958359163a41747492d2e451864a2a4d866474936ba8a18aa47c8289688b32c20ccd12311f54454474a5605e659428782e493142224438970c65cc9388d15612b1ea5097511a2dca5905126af83fa6e1422d4469430fc1fccb0e928a28ea492725a5d4285511294c45457110e14949ca8a6a29282a3e15661875102324188490fa1fd1f25623e3387b05ca3e46937196184438b713c9184d86b1d247c235310f61d42987d0c922c2e4b524e5f89388d28c1263f824cb92fc1484910217e51ca095f1025c4b39b92764f4a899950c2e449cbf2ce21c54d052761c83f9432ce45c26cbf276c988296716414c9e97326e21cc594319a59caf85fa2e504bb93b32450c98a4609e0e4a329448ca18b7276284618831bc6642a24d9d2584988ad9534a4d782b64d9d232c4690614a1c86189e2e65c51f0cd4d43d8bb9953125f4b398d2d6584b28b53165c4a892d2862952b0cba968b90543d1b)
(br 109
(br 135
(k 7 27 0x931732a6a88c256ca389f20a4bc8b97524644c3894a0aaac852a720c27482147d3242dc8b11e0aa24c0fa528452aa23c7722e48c459121925449191a12b11e9495b0495249c824d130b62e647895a924bc5e4d72ca2d44bd375442342aa2e0e24594213714a8d959272668958bf24635c8993111a24c9b95225e5646488f12625c5489f2ca4dca48a992351c8ba5a22e24d15)
(k 9 31 0x8714a1060e25f4c289d94a6b85f1414b413d4b2e648d4f1575e44484199a1d29b86b0bc83ba6e2f95311a14351d4f07e1fd5f09b8a78f530c4a54311a5091e0d624c9687d09593b26ea395f0d6282379422563f95714a6489d88525228e3e89e89a2942348925a106499310631ae23c9b88d1265081fd5f1ac3d8a0923454a914f2be4c52708527a4a45a88b25a1dc294930a7a864b854a4e414b98a388f20a4d4b98931162985494748cbf0a08c205350c2fca193b53cd187f26e276918b58f61acbb8949ae8da8a5dccc8811925acae9553025c4b09592721fc6692b3264ec5ba2a2863d4670a11ea53850d1b28a17e28433b0e1fc19d5f4f41ed5b13b11e16a5f91627a9684ec67292978a785b8852a46682fc8529453d2d2760fa22c668b51065541986f11e4989195511e508b282a9411522955b5fc564595294bc08d50d4718529e1951b17f4ac3d86b8e65dc91abeb185a89e8a491b1640c4c914e5d446c492722729688b2843f9868b89f13b0a522e20a549532762760aa8b91e324b9afe5443249c8b294a4ecb98acaae19c1f84691e0a674846c7f08f24c2f88d9423d4a913b48d47046ca951cab0a98ab504389752624f4a792326a45ca888b0ee24c96842896a722249a94a26a4b97e13b53c8b986050a825cc37a9e23c5599a29e4b45051715625c1bc3d5412f23a4a108f30c6696e28230c20c3e95b13d13c2f8a0aa2a781997e5a80e25f8890fe2849a82a5751eabfa8e454224b1aa259c96893a9e4ec9f0a0aae2c63329697917928211aaaaae5cc9393532414aab8d711e235590a0942748408a517e5d4559a52f25749a8612825a84f48f10a51cae94122a284a90b88ce1929ea762ae4ed314bd13))
(k 8 27 0xcf8a1105157284664bf25a898a3aee55c9a8e95fc45ca98f567c2850513d525411170bf28245c93292d796714753c665290655ac2cc7b1432265accf93d0934a48295114259caba561262fd3714f08d2fc53a4e08b94226c8f2522341754f30c2ae4988293d45c2f8509862fca788ba4e50d6f1470a9504ab0a527219c428a91422ac5395720a4c4a887b2d64a4a4a3e0fe2c65f90525a2a4ac97511e47c50abe28652c20a8986326eb787f11710e5251f08753c4f47b25210e8d92732c5644ad412d618c559310f652c618e925252482a5e2d64ac408930ee1ea508cb23e59d150b51132a646ca19171d2508f5050a2e5286195357c142a8a5e2a4968cb43c55c6948f1854bc3a51f0565c529e9e8478d62c69782cd4b47c4b52b14b4e44ad1314b50517097ab24c4a094f2ce5fc9ba2a2922ad1b2be4a53b))))
(br 138
(br 63
(br 115
(k 5 13 0x5f8b72464ac4ac9f0eb2645585f9262566685099615d2dcc30559966084d96a19230c59)
(br 117
(k 8 26 0x6e4a09421a24c864872cc9890c91246246d0812264f86889f224d4847cc95e4504668a11412cc590af23e989610c908f99297ab21815c4e90af36c5cc8f9612622cc8391b2a451c648b32262a4b995b2961bc4991b186236838db24e4189e8558a92d6a3891a965644f89313d2dcad8c312315ea98db29e22683a7215e3a4979731a25945b87b18624c4f9722a21525cd4727a1562a4b987b47c4dd8129e5146196b2ca56c4e5592365848389f1a236c93b0a2a22ee594ad9314bd5d0af0af5cc8396523649d2b0a58a151c4dccd1232fcb591b2b241c594db0af4bd290508ce21c4688f18626c4b8990b9344284a715915436d1b2ea1b6648204a13345cca90e927225624c918752ea3442eb022644f4870634bc6d95e13951ca294b47d17)
(k 9 33 0x17216a5742e4d71a2334608c916e22c94aca2a446cb32ae166498ab24e12e2fc544478931269fa36549512d64bcac9272ce4f4388891eaa0a263344585f9361366088996e132324af88f17e24c959291dc5ac8d92f2564a4ab14110a4f87a94e08544c8b9a66d89f8a592935c7a92f2ae5cc669272845848d8959ae34c749312a25645b89f15611b1a66b95919a948ada5e344b395e11309f5ccdb10e5bcaf9671ea49c6887525e5945c8af1924ac51d291422cca793722ea989f8a11ea0509525c46b86f34e66cb2af22dc6895f28a5dca78a99ea2aa978c906d49d410c913e9493715e173514699132964e49e9612e25552b0b72825c58114117e4f48995b1ae8d84fd731722dc538af2a64ac53cc09a62844f869a5e3351741c13914249ca98892d69f8a72de56ca78d15046682265444587525229cac96f2b634d795046093d11335ca591b2ba34466a0e061c9c9311122dcdb0b2284a89670ea564a994f44c7a929296335411ae5acad9852ba345470f64dc35d2b32c2b29c91347c2845c8451665cc19ca91564ac2a42d89f996ab8a712b2bc44c8308f324408bba3624d23)))
(br 73
(br 139
(k 9 30 0x579922fd5913b26e759530db4ac324b314b1b68385654527c564d703115e9186d9822e62846095f28652c6d8c912e41cc315b4fc35c5984b2a611a36d591a23347592b32c4ac83a3613229c4f82c96a284689a6075992224bf8b55642c9ce1843240a723c4c9926d8830fa27c36c75a961d4438c39432962cc6587d35c3248d142b89532ae5e4b089f20e22c2a8b51ae2643a9594f4664d30db6042a4c10339524486b8c90759522c83a19a688648db1125f85f88d8b273851ca91b54113f16152c508b9192264a789f2a62fc74943246334738c343c53ca28d73425642a4b29b632c698479472d42d4e71421b6668878e91ae2846d0409d236c549821ae8387386d16a27c659431ae2cc3e88d0625fa5229636c1b61893b20e3327589710a1843a4b55c4164d703a1422342c8da6f41724f4eb13e1eca193b19a52c4b90f20e0535cc4189736ca91410c6564458bf21e6046694b0f61f44b8b716a2e4838a113e54c918e761c2344594712e26c4f8750fa29c2a4a796124622c3a87d4fc4288394f2b22c8b710e2fca999613d2e45781e96a36c6589b03a27c5b8bf34c2fc21cd334539)
(k 9 40 0x4dc4c93927e3162264d8891965ad3f0da62ca88c318256ca29811ea13e5f8ab14629ca59b62bc7594304d9927394f2de27e9b8d150427e35ca5a722bc8d9374ec5c89b9d208f4fc3a8850fa30c5b8ab14e32c518cd1822843889f9322ccbc8f51a2574b78af17e3a45c94f26e39c6ba621d24acd30e757c3ac26e1d62d4af4acaf9d252c5f8a311b36c36cc111b2a453d3928632c3a48d9a635d290bf1aeac844d3f15b5c44fc368ab06b0c144c339772a4304a944cc99771132eec78f50e22acc08cb1d664455d751a6b88ada9e0c7a7e899a2a0854d1327263ca7977544b78af04ca7e276a79912ee27ea596f1b6518276a09b65d55f1720da6646dab206b54c81032952225610a92b252d4505e553296a0a7a0af4e4beb0a0db1d652d531a69b857d3f2aa95860aba11a3045c85d27e2d45094f4a41b46897e0c31752bc5ba822ac5a8a128a5745c8bf2521f4b0a368380b2699470da33a564649b639c60a5235c284812e250c89a1e2e254d1f0648ab9cea898f2a62a618453aea22c51cd321e2ac2dc9b9462bc264bf0eb2e43ac2fd2b15e43ccd0ae8e92864a4a09592763a8cb11a608a39a257c54c598ab1723ac9c8e947c2fc9e8cd29655c8f8cb0cd4a439d611724e45593b4fc3243acaf17e4fc698b92be8d8a0a262a523))
(br 83
(k 8 25 0x30c56c252558af136958668af30cba93d06d9734ed59095a5ea885753b52c4a5792c20c130d4116b32c36cd341ca18959ae2768f9471661b620cdb0ea648a09420b2c986da560c3324d70c2224428b916a15d12cb889b0de2d4959470d75aca189f1b6698ac9023442725793f2a434c958d117e184668b51522243d89b1323986d8b90f63248b08d11659835c9d91a27c598d11a6658408749866085792b43d1709d8852821ec9b9791065dc3a881186344648c11722cc8fa2e2845192f48c2761329191712e2d459d591164a4cd15e2044e430a7a0ba448579672e45549d93724e50c3b8ab24627c3a84c912102508b53a44f445ce9574172918af23e41c938b52525f84f8af36c4aca18832a4eb)
(br 68
(k 9 25 0x44c4acd3095956948979594ed0713b51c235232c249c2ac6589b0da34cbd9432de51c939235044ac564d345c2761a2a0a0e5fc4392322e8d82e4d313e2dc97917129584408cd19230444cf50d315e48c4094b19aac8a909f32d0f12b09f1232824a4a932c428558972768d87511b27626c6099228e4ec9794613e5b82fcc12263b8a39292822263591b3d41828993216e4ec50c8f0de34c3988b10a1ec50c6b12e4bc3a8c91328b81aca913e246a38b72a65443b89919287851ca90b628c4c88b2a2668b388d9412526083d0c924e8b8a890a0ae668468da2520bca089f2a4af0659233043b860aa625c4190715615e428ae96e3342646d13b20416443c419964eca09072a4324ac93b44c192839eaad9b62aa1428791b47c56ca9a463055151cc68a3aca20c5dd3d2c2518a3ab250427e91a762b62fd7f1414bc9391712943c575551534ac46cab13e47c0ce368bf08a65849d3719627c5939c10623c4d8972e406b2e4672bca08a889922636c428b727c3a84a4958da6048988707a22c9e885132504b09791a2124a10749425585c8992b2312a8aaa1a22c8610af0ee22c4689912e2e4c497927647c4f8309562841dc4f8a10e747c57aa21426885588550423c5907a6484099a0579964189f2a4eb)
(k 9 34 0x6244282dcd127a9c97918116e1a61e91721e51cbc86d0b24c8cc9d639d3925e08e192164af214438db067064a724c91e1a234c30872b895d0970479d6214ab8610b25e49e9071b639c99082145510478992141eab22729896105d095a5e75868a262485793e0552cd290d60db1ce1ce598b21044d8bf2720c23889903a0f4a319910a74843c958368369d24a5d1544246948b24c42e261dad28616e8b8b307a43c438d32263ad39139282e0809d39262d881eac22a213956c438ad9a6919752ca584989410c34a42dc271411ce036ace4a54f0de4ac2c9d69788794135c214479531ce20c4f8cb1d62dc264af2ea298948e924e46cba96110e3ad171391ce32cb093122e21c948e91ae1eb3225225e2bc1ea2cb325e48999127a5d4e896116ea8aba13634c59883a7252c9e961344a107492f1661e8fa16e1232848d91312941c39cb31d61b4baaa2236989611166049e9892b23a456449131344308db2043d4618839135645449586b23644c4b96634c28c2b86b11a6d86b90f1b639c7d020ab2574739412dc17e4c93e16634ca089216e748cb0cb23643d312c207741c738af1a632c87a526086e4290e20eb52c9191f0b32aa104e721e44c9e90705b36c812821cebc8aa9812fa704a58c12ca5749887b11627c2647589e41c878d712f5e49e8458d621e3ad590853326d8b2276282509290d647c3093d2c221cd30214991162c8db2bc21c6d9361591412ba5e4eb26246c2c92b2764c8aca7a35c3ad070bcaa2c484d95936c36c6b2c221d7108b03ad4727e91ae246c48c4f9ce2e28b81dd594ece08a8a7a1860e92924e184e90772ce5c46da7227a1a6438b7344b5)))))
(br 143
(br 152
(k 5 15 0x12644c55a4635c2fd530c31d43d94b27652421c4f92f3ac948e713b21e8d8f5)
(br 107
(k 8 25 0x30c44d6f2b2524af8851ea53cbeaa65549694526e51c931524e444d3b2864bc53830d4f053139194d30a48d352cbd9394f41955b0a732d3d29e29e548af0651544080bcb930c1e4b313d4fc4f4a590e0a916658d4b14c1962e96b2b627c9494941c32c69a0a498ac9ea2865f814e5499614a29cd316a3246b014850b0aa59472fe5c47f09c8a924ccc9532b6554698e90ea8988985253d52ca792f18656c4e4608c92b6c28f54b51715343c44caa851d514148795718f13e4e4d326e286af889a761ec20e2fd3929e4a49e8752b68b92f4d42cd1b)
(br 117
(k 9 26 0x13e04b163515591592765acb9a720a92043d15956c184a293734460a2e24e335350a387b45d491235c4182299d259c276b992d2462cca198726e58d3d03099a55894aa22fc4b42e54b0c1514a183d88d48c559271235444f48993559c9f845d635242465cc2983f2b658c3191345c4393f2d659ca88ab25e50c9aa8e26a5cd1b14339c29c508ab1174bc9f89f2767485159b1a650c23523312634b2864a5e5fc9d8ab2a228e9f8a3a3652473a524485145153926e6443084fa7a8b9490c3246438ab0e927a9d8919892b6524a286b10e4ec3b9374a4096acaea544564bc95b2364dc3587710e5d4be9492aa5453527e2764f445d631a627ac3975236544aa94927e2ad0702e5592ca2a45153d0b94e44e46112d525171565fca8a960b527ccd11713925a4f95b2364fccd96b15648ca8a261590ac9923c8aca7a8b8cd22614e748699a228eb295513d4e455874857a7a644599072262ac9f9870ee304ba95513d515712365448d0c927252c3d9712ea334aa95126a186a38ab39c9312313e1724b4ad9374bca287b2962465f889a7e2bc598a72924a4a3a8a4bc52d6f26a12958d4f27a0f64b56b31a5fc9b8a58ea28aad8b312d28e4dc9aae625ab88a494b4fc51d2308d0a71e45289f2c659429d4710a16627c6b14226417c3589714229c4f9d21664383393d33458d7f4e4326cc8579d24bc194b315b15c20d233241635bc8d27e5f49695513e4bccca268b851d3525228e979562d68d88b8a70832646496b25222e5785399a25e4f8ab2a26188d8a539c7f)
(k 8 28 0x1524d4a88af27e52420d3912e29cb2891a2e30452824689aca56489a969c95b10759c45c5091355452d2f13957c58d530da2aaa4845d652a69a89ca5218254c578b914a10689a0a69887028a91a72839561652969c95513554497897a46a3822465a2615934d1727c52c9c99250c16328a5c4a894754c8392662cb38b70ad97e3a4c58cb2724fcb3859ccb29d231234146694b2d644c43a1e20e58c9a93925229cb890510745c29d491923a4a3a7609320a878c909358c4596b1492ac43a362462942fd430b746c648991722d4b993b39c27a302748a70e63349324e564b192f0ac94e49d3b066a765f4af8b529259d390a283ca72538b71822d44386b1ec11a5385b27c27c3a91627e5588da9611b2e4648cd2b24e45a8fe28a14e9c93d11654c3f9292ae52d1711b50c898a98aca7244ca592913e5245593b23669826a8292652cac86b31634cb391343cc3052a261ce32ca995b2aa324aba2e46cb3))))
(br 137
(k 0 0 0x0)
(br 107
(k 9 31 0x14752c52c594a5b260f2299a629634cb308f1cc4183d8670fe43caf97930c1a6a39552be4dcbc94527e2cc87949296a186993b35e19634d472fe74c4f54363452c4ecd36cc34c74ac61a64ec5c8b50d32762cd3d1ac4dc19c5ac2b13d234619a65fc186c991e2765987b2c6b789d94129297827269ade1669b9b328652c4f95f29e30c9790f2c695823ccb3764ec3792f0b34ac2788321e58d5b16319212c578a511616c30835926a386305e14c3791e32c3387b25e4dc24d6b25615e57ca593f50c5a9b336d1726228c559510d310f0de27ccb0a12cc4d8b19ea1ecab86d86f106578a30af0d31652947a94926a1d44d8c945c2e45385d1ea55c610d328c4b89e9171b627d0708d3043046d07b1923e81f4c12040db0bcd092b1ea21c4195345c839960da0da87887996504438a706da0e2bc5d08b996a58abab22a62bd432a40de308a49920fa5c8a115e2a4bf9432b24fcb324c36cb1a7627e2a4ab0db1a650c4b89f2ae28c5593b4bc36c18111a498d343ca328651c21e499721422485c8d655c3b93b01ea1e51ca193b28255c8b98227e5988b8db4bc072878da1263f8ab30c2bc6d96a9491b)
(br 148
(br 83
(k 8 26 0xc32845a94f1721fc468b28eb4e44f4c90db2bc24c64a460c950d2b12f27e53cd78c930c36d9d05d0c24bc50c9c94a2e4d306b33a4f89589f9b6234cb18214287a2e2ac18236c5788f186ce9592c61923044098511e2c25094115d4f46da4611e6981dd2353c6742847aa56978a0a7e27e6741b650a5626e9e8bf2b27589c9371a65145096513e4fc97a1e1b6246b19771235644fceb16327c9e92f21ebc82f2aea7243c48cdb2fe2ba5cc7a89329e594ab94121eb194913e4fc9786b6bd070db15e3042bc8321e28c919430db4bc55877196334649d226eb39310979c928429463d6332657cd987b0c626c6484195633a31e9c89b2c691b0e12f58dd31394fc60a760cb2c6759352925acbf8574eb2b23349f8db272ad93108d59c4f86d8eb52c4f5430af18295875a6e28c7a8ab2765dc97a8e25620c4684695e3a4b3)
(br 68
(k 9 31 0xaf8af2c65bc9f8bf11e2c61848319254c468b9057857a562ac9b2822fc4184db02524658a915d514af89316e6bc9f95f39c508a59721dc4183a97e2ac39ccb14a2a44394514319220c5494509b2fc57d2b67c36cf551c50563057d7f27e1fcdb17e32c608751922e4469532b6136bba2e0af51cd346c4ac419530ce15e648d32ce15e9f8a9a4628e45cb7a7a2823b89b11a28c5ca9e28e9d86495d4dc34c1856311a2e4a996f4bc1d28b9232a25149d8ab10628416e1525085095e8b9511415149d8509ce2e52b14117948c668db2e65649b94b51c51c7497e2ee325430c90a14aca19372769f89b92b4bc67c9a8db32e29209236caf45ca1ac6292284574af23ceb07595e5e453c8f0a63045c92f26e2fca193e16703994a1acd78b711a24caf08d5e4748749420c2609a625ca58498bf19a52c7485ba4632c3e92f1824d8a90a125e58cac9450a15242d854daf29426c931791844ac7709f3a448d670a932c214d286d24620c3a89711614a6597e1420e43d99a0f2184c90cb0551b4c104515214c6582287b2f251c772fe324748c113f3343795e6da1e1d61b628495992514458a91961d6558cb8db27c2dc4aca11522e45f8af2b21b64f85092628c276b991e20c36d2313b13e13e5095619a36ccb0c917e3351b12b1ea63d4567453c54c47847a36ce92b0cb48c9f8af14213697a1e1b64ac9e8bf2b26986087f12b1ab36ceb0fa4bc6596f58c2fc574a49922925281795e0645c9811560da60858d5d2ee6049f8f528a32c9e9411061644510f24646d3508da1e0e619cdb1ea3ac558a52a44fcb192f27d7912b0a32bc5f94f27e1fc106b199634cbf90f1534bc1fc2c6958fa1144188b29e324db12b25e324478959b620c6f0f52ba5dc9f9453025bc549562c628c9f835a7618c9f59d07)
(k 9 28 0x4d8ab14a2a417d51ce92bc56d3f0af50c1367391e11e7a8a31472866d8b99964c40b520cdb17226c9194353c598a39352626044d8b911a32c3697e1774ac64d4f14f32c53cc92622cd5f15d0a136cd30cb17e26d63284308a79525649e8cd12e2dc578a50a94e4304d303d9b65f84b11a2e4a982d4a90db29e4d88d0e21365c8b714a34c3583d87111a294bf2de2bd2b1431422e4528a932458c4ac29a729b84da460c22d4b793914225c5796607b2566d96f16e34c5f9960e958c3a5392924fc324db0db2c648c4f14f17423c6b16321c19ca499a0a626d370648a11524d8822ae106b98ac87f2825946d94953cc0a7a2f24dca9957186a38608a932c292a784f06f6bc0e91747f29ebf85996f3341f4db0d61d20b2468a902f4f4af196959d68b83344ace93ac3a5630b55ac18261ceb2c6a59791963d4299372862fc9f1474ec05934c989725749a87503d9360e49b8c12d436873a462043e88d942146c889f19225c2843c99a1312d54b0c132c53c6687d0d65e4c31592945485f8cb0e220423d5b29e17e5284f8b51f44382959d1522b8af1a619527d310a9a9e21cce86d272574a28c923674821cb515e9586589f284304c336d0f16313e13e1723245789f1863048b9490d634c75ab2634bfb3a181272ce9b62361b6d79523029589e96a0b20fe3c8b196e1065486997232415ca321e67427ae090f2a2514c89af30c4686593e50827a648bf46c6989ea464d436d371231b69c89188d9925180fe6dac69f86187b15d46cac85fa4687858ceb2b245c9f5e507)))
(k 9 30 0x9c93f4aca798d2b21ec4acb32e63241d69c91e5fc515791376bc1b69c9d21d6b88bf02bd8b27e9ca860c924620ca19b6ad84187f0b33ad4108f3d460a2e2ac074a9e8b8b6504c78c91ea4dcb394327cb189186189a94b64c4e495a46509590c11869d88308f246a08a5a920a130c9f1772462bcb88c3136bc856c95b264d49d9d613b284bc89f2825249f8eb58c4e4758af18627250563123325af0eb0ab1b61867ab166bcbc8d30c358c6b41c45c8383c9422cca084fca14ac48c4912359c45ce917950c4485093958ccb024cb91969594927263cbc9230ad9611e4aa8468c327e4e453c57196748b28fa26e34c9e8d62c655c9f8cb5043a49f0cb52c4f4a0a562565944195b31e13ecd89e92b5049b93f2468284f8c314148c9593f2b6668a188d08a05e2ca1fc8d08a56c592c214f2a45082291e41834d494ac594659433363382994f07556c958671025847a93f30c23c3f87907e14c4c8bc9a15642b8671493a43083fa72648ab8c31422644ac932c634c5286105f91a9ca8a1270a120c39067224958449921433242c8671964ac6112d0d69ea826da2e2ae11a37aee2ac51a8e4c42e232cce9d63249687b1ea55c64d5b2be5acd985dd471ea1ecae95f2fe5546495b296b98b310734ca0832c6194148ca786b1ea55cb595f296b1883a7e5944f9491234aca1aa217e50c7489198627c5753520a8785098b2a220e9199d2f21f4b39551d22568b848d0f282a19312962cd2f))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x41014000100000000000000000000000, 0x100000b0028a80000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x10004040014000000000000000000000000000, 0x110b1028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x200004040014000000000000000000000000000, 0x100110b1028000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x4000040014008000000000000000000000000, 0x10150b1028000000000000000000000000000) := closedAll.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, true), (107, false), (105, false), (103, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, true), (136, false), (148, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, true), (136, false), (148, false), (153, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, true), (99, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3.result
