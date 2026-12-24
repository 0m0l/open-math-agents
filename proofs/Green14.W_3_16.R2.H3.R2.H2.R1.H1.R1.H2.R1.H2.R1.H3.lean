import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 3, false)
on 3 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3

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
    ClosedState 0 238 (0x2008c000000000000000000000000000, 0xd0030000000000000000000000000000) ∧
    ClosedState 0 238 (0x402200c040000000000000000000000000, 0x80d00b0000000000000000000000000000) ∧
    ClosedState 0 238 (0x1002000c400000000000000000000000000, 0x4d20b0000000000000000000000000000) :=
  ⟨(br 134
(br 92
(br 104
(br 123
(k 9 34 0x2dd2925a114ab9450c63543685490a10c354970b75c42154d2a220454c318ae2524e44488d2823a83164292722627c4496e2049914325e40c4686d2ae3588989f42427c7904ca82668611b20e24e849d1b28625c0ec432ae3644e9032c6a384e9131472523549f92e17c9799e0b633ca791e12e1e46694525e4389114312917a2452704659c245132f610e485410448c623d4f1410c91062949ca4e1d885aae0631fc2265044724249c4489f0ae13a6e041af6a7a5e326216a892928a504b994f2c659c4b85eafa9f84855f2a251d0328c2aa1c45b95117a25c4c8852962d49ba5219228c9b897132978a92bc286318832ee4b4cd9732ea53ca384a49f49cab92f0b3a868d96b07f2ce17cc9a1628607f1524f8634a48d90b25e1983184e0c6218515632365eca78e512289842c5354116b50d2b2e644c14a5493e256a3898a362869799e24249c0fe72932354cd91b11a4a4504631cc132948cf0532dcaf09491310e2dce5122518908530a350c489730ce21659c9f0474bc2f93716d49d3f04794621d0326c1293647287916aa88a8a424b4484948a89021224c8a3ac64d896a122529885452957c13a4c8af0e626c51c4c93e23427c4c99356425e1994a29a5456b49c49ca8898936898679521461e4468a510a52ccf9770a349c5491313e50419c9b2dcb3)
(br 108
(k 8 26 0x4bc8d0f2334898cf2b211b5d49c87525e33419a9c92727e234548b31065584fa6209d2354d2524b535025cb511a948d209e33c851460b527c5588d2263343c891204248a384d91a14d25a3c86b27c4083da5e0894845786b2ac3ad350b510b2742497d2da26c42946272898988813351104f8b34d49091325e1021024895625e5484504f9025188910a2e83a848c4e93e948a31061243682488a5d44684fd632aa48496a221134458d1035c4306b18ba27e4d4978b6a5228c1447b11160cac85d4e44289121c24626a48c2f8d66244091a1a4a38850820cc248a30fa3345aa8a18925217c30aaa0945645d0a35d43991324219c43898aea4bcaaa6a60cb787d10e484c692b2524b44795e2242b646c3a94725e2044390b2f25a4a6a6a4249892d2423c8244556142ac8d05f123545450891241d56508d25c228a889111e25c3590b0b2224258670ea234958cf214bd)
(br 102
(k 5 14 0x1ca2ea9a9e6394e2989122554a59135043489aa3a25a88888a422a45049d)
(br 103
(k 8 21 0x53c4fc4f8a8935274275110ba2ad2b24610e3590b25210e26e4d44eaa24bc25ea7a8611e85a5a25a98826c3c87f28a294469034ac40c9492f1e63d92308d2cca912f26a29443a3a0791ec3cc8714a5a88ea361d5551552344f888aea13e5e8c90851141d59516f2b25282148929ac097706b4749b8a89595741d51b0854c442c949112a25a8a8a8a9084396f28e214aa95b2621921ed1b25248c4bc8ea42252a8a1228210aa192923648c9889191b4d40eca90334dc20d2f07b152298978991ac2a425d213cc20d0b0a910927c9aabe3321e6a08a2a3a3249c84b8f60aa4f90926c4a48e9310b54d4978a90a91f44755f2cd13)
(k 9 32 0x1565041aa4e43fa2623cae95f2c64e4a79792fe448a18729395560c9a8425231ec988a184296e5549a95328ea5853ce528ebe84f84c88d544e282bca32dcad88f2829b8a89110cc53c9b8be31220413c93a722269a9552621369b8b728251c558ea4fc22613ca7856d131aa3da7207544c6a89710a848358852dc798ab28e08491d2be9b91265cbd95b26a53c26d431065184b5135049face07f4dca192d11a4445495d1432d49f94110a25d2108715626a51a0e2ceb68bd0b886b22453d2115957cca98b0fe3ac8396526a4dc6256327e5b48e93128e958448d510216a2228e8810b552c7511349c26c6d16e234418224b528c26c3545e881544ad93f28e2564190a1b5484a513f58c4c89585653f484a591d13f49c4fd47099504899ca0e54849a9110d54c4a08851412944c8fe1ca5445a8d51022649a92703595b1e62655127e0ccb385f564354648990f43949a8831fcb884fd51242394b88992ac474a59355049112108d5449f8d52a428c9d1130a0a26224a58a517a4f8ab2da48caa95724e18e1ad3f04ca82445470bd1aa988448a8a8250ca39314ac49c6117114a4ea5a8585587b1e621c9f84e90928c578c2a4210a49c5189d2422045b8c93942dc5192e1462bcb50ea1aa242428b527e2ac5787f26d2f11325e59945)))))
(br 131
(k 9 28 0xe4a566c9253ad110c5296889aa2944695f2e654ca194d27e2f49a8e29521525084fa06474444911510da9c8e55644ac94923236444c904fa524b49a93713a42c564d910348d4f07b2a284929272524529650c53655913a256889572ea1674a53529612b2164a4ad9765ac4fc832869689ca4a48c4e44ad4b1ec5451d0c53943151b2061b2a28948af1224e49287b23615c5397523a8489686d13a2d4a79792165146c95b21246c50d292466790e23a2f4ab036a5226c428e50c9474888b515242c42d2d28a544286408a11374444887b12d2520dcac88551c54523152152a289b12d42c0f694939534d928c0a7286ac85d9364e4b989715e14ea9945085474c514a20c8194d0a892218a948564c554c48c7b23a40c4187927c53c524a18da5bc9b9450a1a5648c812062568e91b0f6678a88679035bd0908122210215e444bb5643d8831595348494536410a3148195124a5145294d2343188893e7589b836a82294a682ea5255833c474c550c5788f12e40c7586f09b1ec468ab2a61024f8351221362a862a721025a827ccf294ba8832a40872166ca9e48c559411d65648e92528a294a30929925cc5a9230de1ec4fc315411064f88f0c92844b8af14629eb7869156294e50a315e10a538c509f364949251d65ea4208f1b44ac5089b8da54ca2923236678912861844444c992272388e50ab19e8488ea4213629c8912525c0fe4d94609f9023246793529e48d1123a24a72a162564b4d909b26a2248e8a3206544af0d9192494a29692124e48593a2460da8890312e364c5139146144ad89d24642c6c9092a4cd)
(br 149
(br 123
(k 9 31 0x33694a62d387f2ae514a68469b2b192f15e2863541b4d91cc3646f14a5aca38b718a23a50c4a4d915e67826d3112f1aa294732162629396b28e59d731631675cc5652914a2dc989a31ca66c97a721322a2559952d625c4f88d14a12e678559aa365031632f418a398544ab40c2f50b1b24a5210cd2165049094d252364578cf16c50c3150315e594a38cd12f28e4fcc79512fe1cd3115742c4c51d10b2f42f4d915927e949271ac58c398ab2062dc4c9731aa0b7355311292f4504cd24e0cd4c4b1929475930b192928e2046c8c65cc2ad0317a27267850c9491d26d2109b2bd8319209b0ea47493a4214a28a6494d2a26dc93a862b2b194726213150c3996b30627cd514525e2843c87d13a1d45288d2ea5453906d13950c90a522bc27c399565d82186489f04321c5297636410e2994f046678a716e16318c970fe1022146a9312a2274a18af12e1fc4689917a364a792909097a1b4a187f18a3644f8c914c73099334a3aa608114133cab93127e9092514a58c4c8245414e4634489aa0da2a5650d55344b547139242949270a3a3a2624c8af0d2668504a114e51c4c84ca622944f89d2523541b49492f129395390af40cc90aca52244369311026c90617b4844189d29a2dc13e5e88514a20cc514d234b289909b1522045a94b16e948a7ac655c102978bd13e4b49293929a314a28913640972f4d951c938564c528a594a899116b504939472c652d1d04d99e2645a8bb0fa2444fc9f12e29c938b74c4b3)
(br 133
(k 8 23 0x14727e888b714e2a4a19252aa5a4a799a4a4a68265470bb0871a4558469b215114e8899a19a91a7e0cd51c7f24a5349aab227e2c65446399a2f44fd692525c54106695661c2b29face51caf89faae5ccbd99f1ac8e898a8a0aca62b1a4e28a649831293942940fa5e8a925a50d6b14d2dc6492331e31a9f97d2fe4a4af91115f0afa7e888af9551765144393f18e36662a822824fc7294a073534d91434a459cab93f325590ab28a6ccb49551872822a4c7aa25fc409b12220f362c3a92355d1d12d2be01d4cd10633d4117ab391d16aa8896aae2d6ba9832461e59f13f2865cc64a622fe2f4ba96b1925044fd4d17623a3255714128acf8cf9410f6c1854af61ca515c51312d22eaa2aa64454f08349d21)
(br 148
(k 8 22 0x6788d13e29cb38b390e1062b2438d22ac5a4575314bc2d45645490e2cc638a5969092ae22c65aab22e25793f167142c386925e29c574a88b318e628f25053903990e4442a5511fc25e4444f94b1b14c53f36418a2865aa7e1e6c198724651c6b0b513527e1526a947147494428b51e4ae9d6097a2225eaa96510a2dc9a8eb24651d4f0d61fc9d13f131282a79ca474314cf8628a192f53491b0e2d4554712a20a1a9ea88c92ba5f5b1574419430da48ca993733e0d4c69bd326654d88578e22d559042859a9a629ca16e18a59cbe95525eac8ab0fe1a42dd8716a9c83ccaf24654ca68793262d4a894b44416a2cd59362394408751923cc888e4a469f8b882857153c2988897630e9f8690fe6544e5373ad21)
(br 163
(k 7 21 0x3664bd3f16e50c5482f8cf14e9886b13151456436467a62818e5236236394a2a3a0979b2818bb1caa783654b49c1030a7234790b32ed4b16a2dc638a5079354548992ba514eb0364eb4449d12d0bd16627cd0911364c51313243941acc92a24b5411351d4489565144c871088902a89430a71fca788d95125a5a49f95924a514a19b22244e8e51252221b4c904199e638a916e14e2dc4444b2d2514c524e3accd)
(k 9 30 0xcca225649291d33453c54c8da6a48ca193f112284428ac97a6c826a678f246cbb0d95145648d16e067a5e2846a92d4c46696710627c468892a427e6693a49ca684f9352b22f54b12d1b250cd09890c22a4509032363ac8e9452d249cae87929a628a19030cd4d49295527e534a294b24e4381fd312ba64858d2d0c54fc44498a3625a5d898a8a15e54859a963ad411593944d48e8c1a2248c26e46ab25aca194507507f2222f5b15045052515f5352127214e3c96309111a75860d5917a58caf91b474245271113cc9a843821d212722355916e3aca28a097a1e5670888855649931414f4449b93f0a695f4849aab22869c8439e623a3c9530b73acc524ea58ab08729e22260cdc8bd1e648ca695714257c5b8972364fc359671e48e92715640cd50a112e2a40764744314e1ac7295328a4c8811e66684d88898a2422a48d0bb2045b888932354798ab09f2f43146389917a7592719a29c890b694d2c65149398a4e8a6a622421022144d4b502e94d2145aa42264214bd56430826485504354a90b50ba5582bd572e62ccb192311153ca69354740974743795329a2ac2293f16a204851323549a8754c44e8445391564d420488a4213a819372a648c4d531090936318af14e2a4cd1230abaea8e9652e217a309890a210a408b513a2649aa8a6785c4a9a423acb998915319eaf8acaae20c4dd2d0d646cb58a7a862b29f8a5b0226eb693909681755940c8d8f29a857d4b1114854d0a7a22b189aa620f29384d88326a1ec35853a0660c548bd28658d670a151416aac9561021252ac2e8790f64fc1d84509e164ba8c52962d431a224e44e88914229ca18a92462bccd36551)))))
(br 77
(br 185
(k 8 24 0x18a19eb391b0974bc2f9924c4a88e513e2cc639592c63ac88aca0a6a7262a962364782455153c296a88cf4fc518b294b18aa184955140c29e8893124a2ae8989115250c44ca7963286424a4902272ac8889432b2468a1a9a27cd90bca5e4fca2931286534648f323a10e2aca19035052114f26227c639451523acb19691ca2728e909103364a888f286a385d85d94b51cb29313024846c8ab0fe9394f18c5a8c52d658ca894519a46c5054b2ae19a2ec559492beb3898a8627ca38ac8d50d54bc62a4e25e9f8a096613e2dcaf95927e5c452a420c54e45d9650a2544849472864c49f91b5344bc474b3226678d93dc49ca2893992534b395328215f3248e8a1a9e282898aca4e18e98857c98a4ab88ab1e6286a6a4224ea38d92224d50b)
(br 194
(k 9 24 0xea948a72b25b4c09570d22a24c89c98a4bc5450919a47452828c40aa242c8191b1d62d43691d2264bcac8853544d4225393026c8831ed830f69b95319e42c7b80d19a26e1ed250990eaab8948a1a4e9f89aa363944a4f32061534a52f2125081452703da6a55c928f32848992d25e204b291d2161aa09f314a118331c4292d132184424cf1ca1ca40a52127544284c525a2748e9352160683a840a6a1a4429b22089a95910a1eca291313a272a683798a204668469b2272272c8a3a1aa20499244314948285294948995923a42cc908190b29442c7b91b47433c2e90223a46c9f96d3cc27e1d50b3242166291b1ec29a565432be574598f329e0ba325130e55543148514333c50ca6ada2d52914d24433c5344291aa884fd0b3344e4a69b290858d674e49695d146a388917623aab955139564858aba2625a44cacaa228e4b4eb1394a4a6894a42163564818eb4fc33c3656f17640ca393f216a78a393f4944845d959153102949250d946cb292f12f2364b5471291765186c99a2b22269691b27e08ccf15920658c9694e11333cb2a3a9ba2225e2f63ac0c69cace2bd432cea196b2ae67c5494b1435ece5085a86db84bd2920c88850d3715e42cf332625228c3cd0b4fc29488897a522449a92529659850d0b1374a4c70cd29e4e52d0c1a8e2164e46794750c338f315e52d1d03192150cb58872964bc7b8731e628a9fa361252724752125a21ca58eb28a53ca388327e2cc4893e19a4949693754c5949c92d2122743489099d2721aab887593a4b463c408fe9495712142ca28368912420da678a915f4743548104c8c66684889916e598bda367b86292d4bd131252a64bc51d1b40d41)
(br 203
(br 129
(k 7 19 0x27250c8489c8f74744bd470a198e8d87b99a4c4424c51ca51418d312643493510e2a44088d13e4e45294e13744484ade25e445210978ab44454c872861468989f155494d9151272294728a319a424a08871ee4e8a391b24a4845788718e5bcc9)
(br 99
(k 7 20 0x24e5c49c9251424449896d2829481ac94a8612c5b94122246d51171286a385d9660d64e84846359c272a199a28e1eca3051a6a27ca39113642529083a8630e64949092d096668972ce21ccf1290aca862e2a0896a8a5b52112d44428d3119d2524852742c60c53c8ea8219e6480d2de25a8588eaae07f4a4e512949c5d49d12924a55d39060d211ca8592236513)
(k 9 26 0x18a2bc2dd1b17619a6c8909ca1213950b29615e898a703f8ea23c4b8849211b4ab89097629ccf08114a54a164dc979452125ec9a9110d554429d471314a49089d04096e26a444bb0f662846d472ce4dc5d92f14e534d910b3242727b888a52424909452a251c648d928c21c4e4908438822226c94d2ec4c8b711e25c558c908f14e66aa62a21769c9e60972dc7b85393258c4385394610e5d87b0a61a4559ca19a1aa1eca292f12e274729461e6628c91b28981bc390484668da4288706d2ec3990210e8e8484f325c335390851241b5451353641d49d0f22341b43a94e02f1b47b192678a889c951252a0945167424a397d242364488ab19a18a2a25d8d925239479902548c612f1463794d0f72ac4386722668d270c503a9291755448e85a8d66293148484879143354514f714323a4d4a69112721ecc590933c4949a9392226c85045a9771d64246c95126aa1ad62962527b92d58c354a796d2124c49a8bb1b20d958cf749c3649390e1213dca696f24e54c9a867a521522229087b8a928a5349a9514e4c52162a28e8948a13940d23d843a163dc528712625a83f8f211108d0ea908e52ba6292218a1acc91d68983c9211ca2445d987156594438a7216272a19e60cf1e4849752ce50c938eb51c9f1214744f86f0f60fc288d52a6544938b2a82264799351134442e2b7a522a2a398a1846c82343a86f1e65798b17655ca383cada6788f13909789aa625799e0f2a394b00e12f1bcd50861222ec6716e0aa4449d0991027b8474cf28e2749491e0de27c3392d16a4844e8911ca2dc7107baae2c6948b729619c3d89114c4442eccf365370f717b4844c91d24e4d4248b728e355550d528cb3)))
(br 212
(br 155
(k 8 21 0x1411426a88899e0fea886795112954d21171166638ac8d640c3544842151109f4a479953282678b7b32252b28e51353240c746ccf3062dc358a10fe294818b31ca4e9571228992d5c490831d715445a9390fe3945483550925a52c90a5e16e299450c24fc4e8a516640ca311d1e651c4d48108132451888a062a47289d16e6684e490a82234a389d1225b45392f13940c5d8b594658c9386aa52226669ee0ea082908cf11a4a47b8c18d6252898a99762a44d4b329a28cd9)
(br 179
(k 8 21 0x1024846c98329e968f31925346a8eb2121b49c836896ab25749f96b28a4245d881902324798a906c9024b5214bc4fc9698e15f29a09d2139425e90a3a19a40c4389d18e4bc474b293525e5147598a25e648669353644453f12f4847ba362424f8aa94712f53c9c8d527e2d49a834ac63dca894b1ca31c8ea5213e54c679590c54a452c52d414e4544a5a4225a818c1a3a10b4b5451216944a49caf62062a55f0a9a5a9a8a29390368d633c549421e6a0a5e26a8d88592f24513)
(br 167
(k 7 22 0x63a5e51cb32c621c668b2b261cc5186393a1566c8c98d929a7b84e4b3504b78176ac8d926abd94525a2a4cf0bb27c28d0b12925a3ac4f8e52de4e4a0aa60b5ada444a8a1664d3f11d3cc1ee4852f2a28189c94b332484b895328a2728e9ab1ee57cbd88e9512526cc3dd45206a089c91d55c1549d25e11a6c92707b4d44d50b44c6045bd212a236491)
(k 9 35 0x598ae8f317c5196f13e40c8985989ca0649c85913192a588d92723c28a9790b54c51c9790b55c514909112a271ca69353025dc8e93f1d63944f90b29c28ec190b1b24d451dc529a66457d3925e54c9f8cd97b2d62a647a422a228ec18461c549d810d92a24e49094525e2649113927e4bc1791d44423cc196b2c64a4978acaa6a0885aae27e5c4bb31610b51cab8d1a4e4fc59893a5e1b2818be1ee444ac8d519e28a9792912f2dc355511d6139354a90c942c7289493e53aaa6bc2044e4539223249085399e08129d2914125260c79a160824e8909b22842f64a52f29a4e4b79831215acb191b1465448184b53f42c564a69b2d78858d925240c8f0cd0cd4b4909291594e44e96329a19c51ceb2a2888349570fe624c0965132354b894726a324488a3a124a49c88da222125644893f24e1ee9c8f323a13f6eca5a422126ecb894b64c364a329a978938f72962cc9f92f1d650829c2f98a11a6c8f740da35b446cc52724845d8cf1b24a47b87331e64caf99b106538c724e1eed78e513e0a6599512ee1469f89c9352224a56312f17c25ed7aae18a28e679e625eb58b1a162360c681a962522c6a39210d628eaf87f19e3ccb595729640c8f16d1392424246c8b31214a52f12f52cab8b28be58cbb90b1d6a98488a111d484a889d1762427b92d12f0cf485591b21b2949812ee2424fd0b0a39292a242c3996317c17c7f14693858d1b0d925242cb1a4e1fca99032ae478949d614e5449089799e4b45d8d9425a3031a5e324438cd12958c4bca32d62c6a58a3aa625e79818d4727e58d1b11140c534d962d49))))
(br 167
(k 8 22 0x4742ed513025c49895312d44490867a425048489d192978431e658c518b18f62c63ca5207533c3489128e20ca581c90e50c2ed673641e49093e5bc28c18e51af636444464d29262274b296b28e58c518679b225ed99661661764a52127c4242ed211b2a988891d28e39451c6d102668949e69b83558306d27c598b71eca0821aca49c4398a3249a92f0b7a424744e4205414a4978a0aca6785189a8aa544648e524e4e85444355c10631ccf3644449144c4449081ca5221cb39514fc51c6c91d26a28c4389d25e8186784b8bb0cf51c50455122598c190650cb192719a24281859a624a423a204632524c4d510317633c978e5063334a696b2ae4483a94623a2dca694759c534d927e7b89f92729a1ca49d2928e4c45d48994d252678939aa1026c898953444484a194128a394be8b747449ca69ee55c4fc192395210c9505432ea4444fd490f655ca294759c4c4a09294d50b)
(br 179
(k 8 30 0x14309cb4252d1d2221ca9689f9e6286a99651b24d43dd2113513927ea196d171424c48849ee0c1a82284319464fc90af6286a59114a450c23a5c5432a631831a8a2f69c85b5213cc18ca92d62daab9931434fd2f0a59926d4a0ab21e4429752965b43087513a6844b8f7132a192d3125942969094a35461c9fa524d452d1d22227ea38c19293650b1412ca758444b78a9334638d51922ec51d4523a424509211ee8d89c8649810da628a918e4245586a9ee48451cd915e21d03)
(br 155
(k 8 26 0x4e418d0917b4a45c59b129604a593f040a52908539455bc3dc565476645056516f1769887baae18a488ac9b2cea86444252564514f32c63343354725e176518c18633dc2647ba06ce8d952452c6790914e2ca6292112125a64ca991333e624638711564bc7993914257498a52212296949212ae2444f92f3024e555051a3a7b894a7e27248496a220f618a53a0611a13e29d291466cb4615f58c18ca917b28c444319b23dc8183c8cd2a6628b724e3cd8b12d18e474c716a515211ca5d4b591b2960d6538b716533448494886252c989793a242bd866ac628e51894a7e28e2fa319ee0ea4a4ba91113a28c27cf725e252a98e51cc3250304e93f4a4b28e528e5143356308e2727b90331433c23d352ba6c8909533cd6d)
(k 9 29 0x1a313e4847b92f2f6859a336e67ccd8a30f64b49c94528e3dcbd8eb49418c2712f62cc98a198e2cc21d031812829f8a1a4e1ee27c6692f0c6a82484cf15f31c2453f206365910a3a165148d855a4e4e420c7f1294bc5c57b1662e26c8c715f27e8886ca06aa89c90906d18e8d90319f25e40c6ca4225eb888193f19a40888b362963d89083949c324e50bb145326858d92454914122230640c325bd1e697863abe58c75831a3664c104819294fc25a728a925227c3acb3084484484f7111364910411ee42c6ca4e19e42c518d91221fc815b42369795727e25e888f32265bc4d44f9b207ba7eb6a520f34fd0b6bc33c3dd2909f42c50c67a8e24246c27048a16364a312755c798abaa62ca51c6c8a313a5643ad1119255ccd15f14133c5787b0fe49c4a4c70c755d130cf1b259846cd940c8f041a5e40c8e8f329628c424c912f2ec4e41398a2a69083d8be9026c8819ee0e64fd2912928e7289f890ab2858409451223242051d3461222749690b1d44c87b0922dc1d4cd0791cc2ec8d9211251e45b84899a41810ca98911b4d79772bec189c9e60da51850d0b11b51ce509a99ab18979112721566c8872428186293f2523346c9ee318438d52a42bea194727ca7))))))))
(br 68
(br 203
(k 9 28 0x44d3931451857a5e234b48444c51d6a3875af629c96a2246c3a92323a354aa97b122204b28e22225b8e50b742426e8e9ee2a44bc75963226314798cf2b24754324e2968585191d13a25a42c555391e648c978f62e2444b5152102728b88e51aa6843904f3dc13c40a121aa28ca70c249d2917a23a668c18a3040a4e44c91889a2259c7b0c70e4cc9571221134e51d07b2f451cac91125a52cb39761aa538cd03da6e48ccf0939465584f91d1467b8888afa3a51d1b1132864247b875a8e18e8ea062364dc949e6a885d91b12d4bc8986aa4a48ca386788e9762bc5b94e1562468991d4a42451113a2a27985d96729640ca38a519e46cc70c742c20421ca913e31cc512928e48c9790322218a31c9d12242c408f62f42aa9c99aa0827c3692520651cc096323647472a7223a668f721649cc904094b28e888691371d4ae96911a6048994d1114e4a183aa5e17a849b205327ca69272463cc1d49116a2943f9390e61a4478b712e176539290c51767585d94d3643141928995e1cc488a723631c5b853a465cc938d914a42c7b0d915e29ca091d19e8185d9291412725cc9b8bb2ba334c910a2d4528a7206364a3094946286678bb4bc2dca985da164249391b2264a48e8bd3dd21)
(br 167
(k 9 28 0x24e18e18e1e43d91d23c3acbd25e3946489cace9484bcab17c07b4a4a351c2526493a3342c63d91333c1eca8a0614617a40c8f122076648670be7b827ccf03b4fc5b9e60a32161ec97a220e25e8a6aca214549b210e6284f82fa5e13eb889793a0e61e95b10b3cc5782f0631b251854922234bb12125a49ca18eb1634a4409230ce0f62bccf13a334728c918a09d1ccbb18e2dc48c8193f24e09c1e90b2b61a45593e0f61524f90b18e2bd131291922ac9092f206154354f707a2d4428354872ec4e8c71ca334a309f1032ac5d8a310a2d45488136414648c5ba523945592f12242ca39e62389b9462acaca5210e4f97525e44c338e512218e9084b55115249c5e9b22823545e90b50c1ca949921463245e9ee15e3987ba0633431ceb07b07b44c27d6f21618c6694716e3dca18973141ec1b23d93e25c398c733c27cf30c71465d84b8be95642c8192316ea98909270cf48c1cc858e515c5046d0e56241e655952176a184398a24248d75111282968cd4fc53062a5a0a93145554119e2943558129a2448889d1769c8848a319a2dd2311d246444c91112a2a4888a7e28e9390b0a90c525c27c550972724b4978b74443487503f234544679021567286794a081314bb0a6a5eaea4207b28c3c89d1272bc5d96510a2ac4b8a919e2421c4468ab13e0e25497a1522143c92f11a2748889912e6285a489a82444a890b0f62f4759aa14125c519029485484f8a90ea9190312d28e9388536483)
(br 194
(k 9 36 0x2120f65b93711e25c6797d0b7145134a4728bb27e40c8d8a09e642c9194709ca263c8729230c4ba88990b28e212919460bd28e94ac625a42448cd520411a1392dcd54a48592d17a2ec6294b28e46cf717117b4e52f099027d432b65549f9990e655ca6aa248c5d887226494859aa4bc528bd49c4e48d8e5171424aa97529a8e89282e902504a688517aac8759272462ec1671caa19632de52c51a264fca3851a4e0f6919594a48e893a1663828c28a726686291d2be49ca892318e2f4a39220c0a724892311a2dc8593f252094a72a093a204ae96332450cba85ed294e4b79a934a18acf897abe18aca8afb166c43dc948e516e4294d12931c4a5810b795950c9f9235dc5dc91864a7e62c5655516e4b4cf94b42c42c20d292be2529b8912ae216214a313925a4a49b9ee898d5941306634bc91b2724dc9693f25e2ecb7a4a07b4a47ba4e09f33d091d61394749288e99249c5b99a24a214314815452104f98a28caf86396e2a2489470912d4758ac94e234484bb04fa7e858afa3a888889370a2494308549222424092d1114e466851a26424d9)
(k 9 30 0x991511511bcbe8b725e9486911a18e528a8b022824b4858a92044b5591634a48ea6e2048194d10e5d413e84a2646c2ed2f2d24b428e5349692f425272b242c5a9aa1472a2968cf06d2d49f88d2363ac8e92f4442a4a08f72b25548597a12d5449493f24e3acc512d1595444b4490ba2ea369690c2574728a924e127205091513dc494791714bca0af21652fa5c44c94d13a848b8aea31cae9690c22825290b25a23a5a8e518a60451ceb2225654902aa82668a089695927e444818a246c57cb525e13a368368c218e9382966a8a25ac9791b1e654c228a514e1b4b7129394144a09522826682a46122227c819273142ec6288d24e108ac911152334728629c81d4cd32442c918f726e57c9c92f2361d466885a2649c5488891a2cea68a8a12524309b215f13e2ea4955114a678a319215229427d2931417aa894e10a544b70c53344a4898a3156938a99832265445d8a30a349c5e9ee27e20ca989fa46494c08a099a2929391342c444eb07b8aa42c4e4c51112ec5488516a6ca422724249f92f1b22bc558e517a2745386a9ee24e3a8a924228e6486695124a8584849f25e1b44e87598e3345e8a8952a0922139314ab9211b21562dd2f28e1b2a18f70f74fc28e55afe28e938a0a462423dc8f11142c07f4745282f90254852afe2344881d92727c4449d0f70bc49c6b15e122398978d92ac204ad8a52e22ac432ec2ec8d80ec9f364eb097a7251c9f9e609149c5d9030713641cc6ca462dc4791328d73))))
(br 167
(br 41
(k 9 28 0x12719a0bd4fc49c8f141334a384b12154cf714a2ec51c5d92117a2343d952216474e51531ee21cc906489e2f4af1532dc2dc5d9661512ec9f0a5127324c714318e0c6478a90732ac4847b13f42c44cb194727e4b8484a926a21ca186728e1e6918a8a1610e9f8a89134249f02f883484bb15310923454a5e6786485784198e2424f8a192e18c5a85a94a2262049f9430ce5499e3ac21ca340c4f8970f215e9c84f0af48c8594725e3347b0be3943388716e0f6639432a64fc4845b8395212842463c8a9102948d50a1444284cd0af2143dc8d0f7244830570f25f45b85f28e2424b8a91ee5984b90308327c598c604a4a11ee418912bc338870c61e4c9129102214669511222cc919453cc2849094a24e4bc2944689115e418c71665d98a0e62f42594d26e48c9787b16642c40823d531064bcb990b2865587b91358c2ad4709125c2cc5e99e19e21c4ba7e12e8181cc8731c17a4a4888c52da4dc93a4213c20d0b1231ec9a881ab6244a58b328e4f8578418e24bc889270731061f49f12e0ea4fcb184713e4384384f09f1543c8bd2e251c7ba1615621d3928c11a9790b15251c9a89109f28c3c94b2ecd9)
(br 23
(k 9 24 0x2ae20c488b715e23c308750f614b16e949465d431d210be9922dd0b09d51c3256709f9465e90315144c2ed2f07b3344b8ba91101f9062144c8734bc5951d11d3244b5311351132a5291030e29189491a1514e4919572ca3349bab209f2062cd2325e54c4b9131522d46487514a908dd9372ce9f8478971562a489a166782bcb319e5bc4c90b0b22dc898c713e13e2384f9762847585992e33407a9496512142c9a8264334b44853f09f49c27c4f090a8a4086912127281894a5e0911e5470b733433c9c8b320619aa393f25c833141d40e29092f1465588187324248c42d2927c27c9192215612240aae2164bc9c94b16644c818f608f42c6912922654858d2949c48485967252246ac92f226206b88b889aa261d4b39452120f290845544bd16f2162ec8884f8f6628a992f24640c3c913234d90b328c5797a2744c88d1923549787312e3341cc55a0616667854aa6044c635eca32dc49c5f121314275671274fc23d0b0b31465d89c9290970c52cd4125a4c45595b2a62a614a5d85495b2cc558730769789794151c5189394742c4849c92959c18a97a062164a53f20cf7)
(k 9 25 0x9f18a598598f613e4894709f6a41ecc72ce3ac1664f97607b33ca116e12f226628c919e4e83da161212ec17067a425583d8913342ac48cbb19e0a4870d517a2043d8c7166334509460558e619c4e8e229428c872ba51c5b84d1427b83d89d14650c7585e95616c59421c9f0f255c278439462bc21c9d166284bb05b9467b84f8cf0f62742bc5926a19e858e61d84e84a4559472a2388d517a5993f02e1ec8582c99e4b8978438910ea33ca684897a2383890a1222689d0812841765194d1661463983aaae1a49c9470851ec4e8bd0ec27c2c92e6c84d4cf0cf4a44a4a313f42c668b70cf25c4a428d2f27e42c939ee0613dc668bb19e908428752222a49a8859561a4818f719a6c8578a908d3244e89f17a102252939b20c68184088519a2946c89733c3246c93f25e59454927252245350bd1b24d44b84e93e1d4728cd42c48454cf70c62cc6396e088bf89c8a8b02284d92823265d91111a4fc818a688d29257cb698328e4fc4399e326978cd1133dc49c948a142c3dcb71391b2272948cd1763dca393f16e42c4d5271c44a4b29472e22948888d282272898d520611a678a09ee11a2a52f0b292d28a504b8a2625e6790327e51cac9754d449c94a162226687b96eceab641893851d29083286678508e69781cd272ce5145d8ab544a586792f1b23245b8a548460c5d92f1564386c92e15225c9389d0c219c6c8430e65944a420ccf2cc2ec8718a544b39ee2469f8598b19ee3cc5955326a2a46393f08160c5b9470ce9b84b45995133c9186698a3242f4d90d9485030ab12215632488a423cc9187910a1ec468cf2962745289916e25d0b05590b2ec4c8eb0f62cca38b707b2bc594a387333c51c970b312f25cf71345f)))
(k 8 23 0x628a31e61ec558f716619b1cc54c2f16e1fcad837226978a9815ea9b2e19c628a90d618c3fa5e31ca58a32ec2ad0b0f70b305ecba4e05e44c9393e14648c818c551c484668f74fc364872bc9386323650ca98eb0792ec3393f0a11cc1e4a518e2dc2ecab19a28e4b90b1571b22868592f48442c871ee2f81cd0b2ae0c62a4f728640c8d9232be1fc678f31664788592718e3ac51863a362ec49c518ab2267b849cf70865048487b22252c798cf2a63ac31a8e0ea9f8b313540c9189191b29644c678a527e10e578eb07b2dc668971e62cc7b98a26a5c4ba96f20652c48d1128e23428d2122624e858f73657f)))))))
(br 132
(br 142
(br 123
(k 8 23 0x54ab232cb787519a3549489b292494b285ea9a1c4b48318b32dc57d450b71492245e88d19615e648911592c254af617a5b45ec61541272524a90a92245784093617a35a6e1373245b89712f2bc5e9631665054b14f16e29eb09452724a46692511257c4084da82a389b8549961cc4489b16e3f9510a30a31614bcbd0a314c2f49f0a90fe558318a88b193732c3a94622cbb0a315627c890a908728c9b1732bc2941d42a96924a5e9660912cc43848899294648af0fea58598c92dc3248317b33527)
(br 102
(k 5 16 0x77294b29251326495133c6389b95632ca18d110249c4a8b7)
(br 128
(k 8 23 0xb72b2132548a38b7254538a494550c254b58934842148115e14e16e514a915e6484a8a5152204bb068af61925ec59976a582dcc909950c578d631267a6e5b44385d89914519e1325e4c912e51c949525f4c4857c679522046594a1a128e564cf214248950bb2866a8750429523542794912a5986489514914a6a96e292252428d55b52f2a25554710a1549488709514a124429bf50c2ecd504367c4094b1592d2594d488315551cc9992286b98a38ae0ee3552f09928e598294c71d4324af1291322acc98b32be5b897850d472aa63a921491fc5d9961762dcb69572be4a4c29611a232c4688315e35a4e16629a50cd68850fe67cb69462dc28d6710e33c6595132252d41)
(k 9 33 0x4a8549921a4488d532226c21c549aa12c2f86f544978811aa1dca29410ca494b9893912a897a14641ceb09f1cc2a47d12729a5149b92f11a4d84d9921520c6648851aa146ca92f34e192a689a17a17a54aca0c951c5849b1223066a88724253891ae25d8a385390217438828c3187327220c929764bc259aa26cab02f424e4a922484b397d544c49372825c42592f2ec379651024e4750bb17a2d2a685e95257ca516117a544991272bc17aa396607d0ee20c4d9762bc528690e2176648991665b814349ca393714a6a8979925d9a70a957cb88529561924c8fe12f1521614bcbd0a331c49c951aaa38712424dd7904bcc88a3325471372ac599652422bc930bd32c6889b89793950c398c72a2146938499961714bd8b12f0c91562bc2a5372ee2f47588d13731d4312718ecd893b1626e52d930e65d82252720c2f424a3952f15e25e54992286c08c71aa4dc484892e217a1b43248118e4c890943504a39515ec0da9796612e18e518549266882c2a39521a4b78711961fc584c931267c3a9912ce504b88d112e2cc4c8a758c20450d612822acb78af2a2484688cb1264e5074a406d3245e89c8d11454842ce68a8e548a4ada1d459457d612245f5714bc2361526885536a51c598bd5bc5bc793025c43a86b0a92244c8b7abe58d370bd49464cb1a52246a0857c54929594ac9a317b55caa9072424e4a49412c648c87123544cf))))
(br 145
(br 108
(k 7 19 0x28441d4d09929a53c369131023ac57aca5c53f29ea885f24a24a20cc90635fcad831a8e5e85d926a18469a2226678cd0b895924a51ca889d11234440a86388469212624fc132a8ab244d291292cc2ca08d28c81161244bd0bb2844e8ac9922c23252f0c94c42ec4a4c96442ccac9a216689868aaa30a9086499a9385d83292528a4dcc28950ee6488919e274668990a141c7f)
(k 9 29 0x5782452728a2bcbd16e5cc598a89420e2469761428a92d15222a4c83245e9222dcb28711521fc4485e8891526a82454d16e2a44997d1d62a9890c95c44c8af1432446331c8349c6586b0ee324bb1271a24e98b0cb1522246a9d61665787f14f24c2ed071274dcab8488b71451f44a4b28b72a2255271514dc5787f1963251560c3aca38af1121528399127e538969451d65285e9151cca30839460e249c910fe264508891262945051517519217c2988f13e224508af1a2274a9094a4ec8864aee24eab8a727e438aa85488515e538949aa5147294112a24417ab289496d14a4088528228a4385492225464c9287216e24a5e8a922412a2249297a2bc9490729ea88224534952f4948b314a6a9761271dca2949282594a196f1294fcab8a72e641ccb09396151c9f9291322bca29410e2112538930fe15e438509961466a9892da15549cc94542dcd156417a8a85e96e16e6484ea8a32c2aa8a9412cc528a91151fc2a4a1ab64c5131450b88892545b8650aa2a43a97a614ca850afe344aa8e515532452a4205490e1615ec6347749c48448a9e4fcbb0e61ec1765e9662bc634cb15b5bc68a5e0c905f15e082648e52642992124a4c49796e49c51c7f1a2284658850c9274529431526686881669ba26524354514c94bc51c978f216d2f45788967c25eb6aae2a2ba91a0852f52114a08b3246589097618e5ec5f1421545fcd50875544b55b0694a4b1853cc944c17d47087176a895225e1525d88918e1ac3a88313a44c508fe1552a4528c7334cf))
(br 148
(br 137
(k 7 21 0x16c8d1b4aa8e50ea59921132908a92e256c9788d2725ecc91591921ad271d619249ca304e95ea1846912152564c70c918e50d250fe2b23244c4549666a84f88a87d3249c8138535545349c9a21fc97844a4a2a4428759aa5b84bcc93641525992732c27c20c7516e674648a18693dc27c8aae21126a864a9a242678a1a4a4bcbd)
(k 9 28 0x1962ec3f94709930a49435480864a4aac86a9252cc6154f1016548a8ac9ca3c8299710ba59c3f963142d48731a20c72a4658d08993241fc5589919659c9d0d12bc508bd0af2142864d99f2b6154b18a92aaca81f4509692825441fc9b60d150c92021925d8ab17a6a831c9b17632c6a8bd4941d4564bb3ac50c495590a653cc597b0fe3994617a6149c94d24a45472aa62725349288a9a22eca1995196354648b8aaa1fcf717f1ca152aaa4207f5944e89b19e57c658a91a22641dd7b2847726213d2512557cb695b2862baa78408ca2642c85b97a1b4578d11312a4c914730a2dc8506895653cda88d0c92bc10a2bcb4aca5d8b70aa8085d96516532d9527205056726c4b95f37e2dc349525a4688990bb2f4d50d91aa2f4908cb1a22dc11a678d5196809392cc324a78bb09d14e20cb70c950c27473099152578b311272a5e0790fe51cc495d5ec27ca39b21b232c6b2aa08f18c870c914caf8688d91923680f2648cb28e2f48aaf628e6c95520c4044184e976324a395522ab48a18bb17a3249b95f31639852cb309f13a62c509762a420cab0dab18a3b3e041a8658cc917a67c2f4851b21963649c842ab251cb309bad228ebda2a17a6a9ee13a2ec1f42844395128e5d89f2f42f4c90649765488911526c2f46c89f13232cb30bb1362cabd96e17a3244c9aa0f72f428444976176978e61925794605fd1560c2a4d528c5b9430875542f89b1596742847f0d217a39860ca11ac56cac8f20d50eaad966394c70e51615552149c28c0fa5191a2244c89313e1765089d08d2bc050976ac9924d8d508d34450c7f0a15442f6ac8af33c558a89962aa9086588717a33c50cc9087504328a1a424e42f5472a507))
(br 151
(k 9 26 0xa79410a29528d94d286b089b49c318732ecaf8970ab17a324a689d2dc17326cbb5bc5ecaf0951920c65489d2be2bc9316632c51c1dcc1a4e5048d93913a2146591328426c99131334908d10bd0a917a164af0ea2cc28446ca92da5d8a094d2aead852ae2136428d501f51b2a4b8957166b28549654b40ee1b49b20c11262ca92f6a38898a90ea484ab87f1062146a8ab57c9299e03187749c3248d936166b79412425d95f1a2488a3848493992224a48bd14318cbb2be25c2f4468910f624c6795f29c24418c46976558234c92644e81f4c9176254af127344668494bd2ccd90a52be2bcc88939662dc4a852952286a094513a2e26582a4d54e41969c93211a4e4cf12d24e66826d473644e45e9422721aab99920a91669395f15e6345089f992334679712a65046ca6224e324594b312625c438af19e5c4234bd28a688bc88529a5043f85e94a1c45b8324911d41d4a11360fe6785d8b72245046495217a6c8a29a2909ee0a515b49ca494529e504908a92ece502894d192274b70d12bc93852a6214a9c85799e0c9294a295252419e54a8212725428ca516633cd50c916e538a695614a3242954d28a5b448890ab22425093913a504bb09087513a649b219e1fc498971b215e5b8e511229c428d51564c85b5414b40b6549671761fc248911425f490859a4e5c449c64ab253449d5f32d01)
(k 9 32 0xf709d24ab882945ea4aac86b09b2642f57d0d145450c989921aa4a84052d53c136cb8eb5341765089932a29a488be84d9aa5341765e85d992354bc92d60c2a44daca136a894629a448448a922a354528990913243897b0a329a5443d85319250ab217a1761465eab22cca89313641611465e97611e648a91aa152448b725aa5829452d831565d8d9132c885e9153441462ccd51426e446881296344af8d90c62a44c4c94044545294b274194b497b12a122a786913e2ac1a4d90bd534298892862865288314d17a2dc5095127217aba881155324549153440891f4a3122324d50b326c0b6338b70be26c5849f2ecf749c6ec494bb0c6264549012a25345e9a959c1929389ba2a668648688714b4a8a0e0d12cc379630b326c28c2f16317c56cc720e12752d7312654c31ccd14e59d3f14319233c63a0612254426d4320e20c818a114d52cd099124a5846793f2a615266866a723451b0a385b89c9634553714a6695b1662f4b288727e2a408da6e5ba2a8994b2ce5642066795b14f4552d0a11921465493717a272a58912c6554a393f3dc354aa8cb30a2f49c94750c5d8224d517a33c6495f22a4dd070a704dd551568a8d51065b4a49432dc578898a933cb98a3b2221cb093f17a5957b0cd2be0f72eca92da15ea18b71432f43dc254c929c72a4217612a2f43887529a39466a4245451d391aaa884db2e2a4b697b31656cbf9732aa614449612ee898af3065bcb394f2961526593f14e2aca393913132260cb39392f651c9fa2a564a88bb40541)))))
(br 128
(br 137
(br 90
(k 8 22 0x26a25e49d3925a9a8ac8b2689690cb2840f29a9022b24e44912f1964c852a1614f564578b309926cc50a52244e4409811421b4a89752a450c4293924e264ac8aca9629e554a595919e9a8b68992b26298126294826c3da521049894512a5644e8a113e2a45188107b2944a4eb2dc1d4949953125f4449573062dc4a55919e6384dca50ea1ee4c8cb1514d43452920619e97a3a0d114623d351121f44d8c51352ccd90a98d94b4a59572aa2644a4cb18e244564c52ba18a8191d26257c859514444d421c4d9272964dc3f89796e50c1e52913558cc49314e4c58b1abe13949d5d07955c1e50312727261d1514b26a54cf7103474d5)
(br 91
(k 8 25 0xd66490b29e56c9c8831ee15c4987f1662644292f25a15923a0dc7b87922a10b264c726c26c970651364e8252408c71164da421fc1e4348a6116514c93144dc5dcc72b659c26d4f0ae54c4992d25e3b8264c713a204a50a55842529694127225a908f72be54c8a91d25e448325152bc4e4528b59352749b8932a63dc9688125e4547d06393a5487b88525cae8534b42f8810d21523187b0a922c214af2a228a2b87916626c264930791ac3a91d0a948456455192454d109b09b1465346291d1022547914a214d5)
(br 106
(k 5 14 0xa09669c9272aa534a794325e1fca58f712a22464891)
(br 89
(k 8 23 0x4bc9c9210a933c9888b2a258c504f72ee52c4c5272b625e4b46795105f2a61eea595d2a43dd270815c5610528ee63897aae16b2a53712a24e544234a928424433c7736462899252394a99212726289092227414533d371411244dd5313a548909422be4d4b685b0e62947ba621422144f84294a388a292d55c33c8182f8cf204518972622852f08115333ca2867ab2484829b215247833c3149c9572960742f2fa1f4458711421dd6d6ec4bd5512926a4c4679151225b4c70ab8f73152712118eb09361352deb092d2522a4c988b2ee5fca88b0abe1222b28292f49c5fc938be26a57d5312f272454cf12924e7b8a2897a9a414ad9152a252c5652725a4a48e896a8224e7b8df9274d56d0e495249c468991b21d48a8484932445049d2061524d52f1452527b86c95114a235714dcd1)
(k 9 30 0x2642451d25e4b4264184628b5a3a4a4475510c725a474979292644e93613e4884d8fa2a213e4d49b3ac27c27d6b1ec1066392e0d2458bd89f24c23c264c526250c3887d11d0934157319e584cb0991961544b86119e6882649b21619633cc503a22c9395f1063cc32693a0a4bc4dc98a3a3949094a234a91275f48881431ca4f8f325e55cbd90326c2f86312e59c658a510e3ac4bca78e210e418bf916549112042164d89495d09233ca994112e544728850939524d829a5e4549098a242a684d8ee4444c94228a49c909892225344cab220a2645294626a6c8908439350c7364514cf12728a908979323cc949521cc8a9921392948907d09926224cc49412523d9521d43c96922a648eb0548cf154831220a92348908a8aa518648d623c728264a92541922a48312224c449a21122742d84eb0619c2746b0ca1f47288f1523ac428911321cc4a88e12a264544a910a4545148a8751126489d0d62447589a946388648679522445089d12a4d89a92115245822a6499b2ce9a89b132344d90c914f25e548a312a29e9695722a2444e9e623a4bc939050b22949497f0e213649cc913920a20a4d95110e5488291d2824bd731391222148889793922a4857359c28a49c22ca91955b0cf0c924c79a8627223a498a92425c40a8273125a49489091529a274c90eb4146258d12f2424b44a94a23a888488eb2421a4948e556413e484ac99b31e33c5326e2149797b2ce1ee2790322250a9e06911a0dcb7a9e6142350524226cd9314af)))))
(br 117
(k 9 31 0x564a994e60ca381e45110a624b327e53ca089a82049a94e50c9f97321c4b94712a52d67135152152199831425d8aca5206612a4189b116264399470ee359753144f8a589f0e620cac9a216721c4c99b143564564b30ea066398b38d61572cd4b0bb27c2587b31c59c2968e9452ea4b49c94f3149f95348418a599430c55d43596e0790814a44e94d1b228e4a9350d65044389107f2a4c51473444b89f18c2a423a4489493212a224ab0b31dcb38ac94b61413a4d921414c725653c4ad5312647495152274d698131267ca68d92ba5449f9391894d4a98c0a522529691516b129205210932a658d672ea5041dca88912ea4e450dbb29e534b189d1324d48ea0a6286145bb2631c6b0549664d4d14dc2bca89752621d4a094d16e4844c90523a518cb04d4a321c57c8d1562dca189914b15925250c7951c52c16a948a1176acb06147564c70b30b3564c48732fa2ac358d2143314951550b33152114b2423a84c8c51a2274548bb5d416aac94a12114a598990b32545a98710e50cba8639560f24f8558fe13e3585a96e18e1e4bb08732c1846587f16e2eca34742d620c6386293213a3a8d18966cca285303932c26c5297613c4f96621ccd87b0832ac3289f8b587f0beb98e62a232c6309f98aa18274c51525b82946509e5185085d98a57ca389913a6c863a9e2250549c13931c1e49913e959531562ca968969a250426a25ab398e43854a622b28a8af84da721c43192d2ce2349a95115e8884d45994929e54c54943272629b229a25662a7e2be15262a4228d03)
(br 142
(br 144
(k 9 41 0x6492b604bb985116554be9c93225e4578d106a1d44096d3325c42488d2962944ac850f222431c648855642a4acb3a5a431cb8a066240aaae62052731a648910c9664c49692f233c8196f58425654aa20a5514d29551ee4dc67a9228a49cb49512de59ca78931512eca494b0bb33d0b0aa9612a46888110a4ad291592c22c2aa9511765d41a945292204b51731a25acd99a330624c49c2aa8659ccb052c794ac2b2b087516e5c4a8a866c44dd892f22a2a490b1874a457caca8a28a2c25485d2b24dc50c791266498a04898a958a594a42cb59572ee53c1e8d12de514a88429ee5d4a4a9a0933242a4c50af294a68c38e2136192628a53dccc81f4a90aaba84a857952448529222ea318648da0a524e579a220a2943887d1222bca30a91a2558254cf05f234294c5332598528ea112314b71491592526896a0d099e5490a1462aa7b8910da1d4388851662945a8ab0f72dc810f716a11a548a532d2f0324a92865c45595915e1e4598c714a4a8baa9a1243894b0616941a4852a225e828ba9221d45a88112f32d31)
(k 9 30 0x2bd452a4489ab30e28a628d518e1492c25647915e514b530258ca08264a298e2242d58710230e4888d1452bc15ea298a3541e4d10873252b0c915e624bc87511a294c89491025644884aac61e4a5a6a28a4584dc2a58714931428cd51635d5692560993062ac578b35d4358c5292ac8a4b4a1524a4a4b02132a1894b324d4132658c398a122639430c52bc28cc90638c918ac19051542a4688c52dc16e4096aa2a4e25618a2a49b16621c678a30a48a30bb31cb515620c50c22462a8e234a926a1325984ca8a16a5b8cb49c0b550cc7166296a39790b55142ad3529a2dcd10751325789aa824c55102cc34ad24da5e57ca75142e86f055c992cd4729e14ea085390e069564af06f60424459a6a25653d37314544a31562a25d86d12b1761694acc51e42cc49c830c56041884c8c21545789b12628c558bb10a1e4a50c52dc948264458bb14a166a8a4e6589592f29a5049b88511627cc08731062944a9032241325a99e19e264518a7166544658af26a2dd75192098a56a394f2be584939672f65ac4994b12729e2355516e25662897a926049a94125218a33d372a4f7))
(br 147
(br 130
(k 9 29 0xac98a3c8691ca514d499913a0bb0293142a8612943149d4e42947d3125e49485289089127220c528a12ea62862b2614ab187126c2ec6384f9366c88f0a503f94a3990e0bb274a30629661061fc4586921c469522721391391d42b8c5356598650b20fc9498e66ca78529462e64387313e4c8166a38398d94d408e298b3564b292909d1665484194713e4dc3587f0b31cc9b31cab09b841a9e4fca59752a24a45447110e2543598a27c558991465784e83f98e166a28530c72ec3e8949ca2a45796e1360a90e49913e22c5d86f1395643982a4b298e5fc3296129e564871024bc4a88d16e3182bc9f16b3149892911e51c64c55b2e28c1b25d87613c3194f1322dd430bb09c9ca50ca393126a2aea282cc7b22c3a94a166509961224486c8664b71660912145796b1464d4ab8ab365450b21e44d48d0ac922908cb1120a31fc6c95205494a5ba861b2b18599614a426a54945102594468892524bca189921cd105d8b71e4309552622ac408d112a214d5)
(k 9 33 0xc518e23c40a8e1bca18d111aac8611122743587f0a620c25e1ac3b937116ac96e2a43dc638c525a484be89d16a1326a94a1aa3647b8a30a33449095612f1394c44e9364b4908d9106314750d91162ac4486b0fe294264d11393543a89d152348528b51cc52c7b8651522d4be9211561dccb1760a511a4844f98a254b194314623c3f88914218a6c8d509617451ccb0831b2294ab0ea1bc166ac8a30de254c71522ec9104d9aa32c378950b52ec4589d1522dc638c616a2641a23b94a438ac8b32bc10e2a49f8994bc3996314757cae843a8a242ac86cb2a2748a9922c616a1aa204a307b284969553720f64582eda712a5dcd288325a1987b8be6b458d7d15967c2b251b2272ca8864aea2c6af90e64c5b87b8c91d42ec1dca34bc4bc364f72cc13e4ac458af244508951762b2688578b5364344a918e06b245752ac10e3642e8530ea146bab4ea587b81a43dd39244959662ec2ac87059abe21cd39362dc6387b9aa2f26889c8791564183c8910792ec3a8b328c454c90bb18a31c649b22882a42549b2ec398d49952d458d2b0876e44197b07557c0ea4f8d52cc5b8408a91b231c6895631a6a15d0cb1764fcab8a351498ab2544968648a316e5f4a88754842dc5592d2425f43a8875d42ed4b09918c159524a396a6a86a94516e544c98a50a52ad3542c2b23362ac6a890992264b189d25ab68cb01a65c448648ca16e68a8622c1ca2b23c8af09f21d432be56c4e5630b76244857f28e28697b0616a58c5d8c909f20c659ee1561925786313c152314264c750c9a88b19258c6a8cb64c2ec968b52c22da4b44e8b50fe13c7ba86194c590b1cc0fe318b49063d860c3199d26c9797f11613c3d8691cb2bd4b0c926a214508750fa27e658659561ec5b8484c931c0f29c9aa13642c7315e5184d8a592f0e4c99b315630e2ad630ae08d16e689ee0343444f0629363d8af8e61a2bf95b2cd29))
(br 152
(k 8 33 0x12f2a4909590fe534829112522b2264b52a219e9a86305aa428585052b09594aa188b29a4dc9a91115929e858492a24a4bb08aa6a6c89096e26a4848a85292f2424d49495d14654992216272959111664d46c8a9126264265151022bc979220b52444c949272444948c935431cca97537aac9490ea29a4a97928a14a20a5d8af1535f4a917129a30a421210cf414a92e2514ac9b12cab495d09b97631c57aa220a7b84bca9504514990da0af41463a72242489351aa1aa5a8909ca2b2324255751aa2e2519212828a857c3ca7233d110cf2ba9484c8cf4b42ea54852a6a2d45b51125e54d03099192534a895d296514a993922a21c5189112b22a639032162ca548889764b4908b53649b12f12f1dccb)
(k 9 38 0xb36645652112f30e4846399924434450d2139467d372e20c2b285b9e618a4844d8b719e40830a8e27221c9f9432d41596652b29628d0b0c53324fc859650c2394122ac90b19e2d4b88856f569050a728286647b98a9a84c8d1274245791055244fc19d6526a61c4e8a31394147295205da429790b2b24dcce94126a51c5487113264821883041a8626c5587b0d9484a18c92ea5a4d38be14c364d113649895b3e97882aae18a20c5d9ca27c4e48b3165bcad8bd92b52cae9511214dc22c41a221262ecb795d2ae5447b8e612f3060cc4f8cf28224cb29ab50c829372f65bcae9512b6126459116cc4a497b262869f8a4872ab2192a69651394d4345112b65bca893f2ba8184bd2128c14a2f8c909314ca582f17626c4f88b2a25bc9fae60874e41169595b2e6414cf3cc30664cba92126e40d2b0a08994ac81a9a2ce4dd432de56ca593f14669c50d0514316eaf86c86110a2743889305281248867a6a2a42a5652821212a4c916a10626c9094d3441ac5a93218a5b83489c94a82a5ea295e21627e2bd5929a4a5770889654bc5b8c9867d6b4bcca885a564dc2cd471692ca5d4b08b532a818cca865246c951514314689e62caa98265415c410e52495947294e299d09e1acbb9911ee254a585d0951c40ba549366c4cc975312544249390f25c46ca6a1d44dd294b426e9682ce67b1e3dc399bf14e08353c7b92960c59a561bc1529581452b314a184fd6742ca495f16a0a2b42959ab2b6204b29790ba42c9f85152d2a4afa6a3cca3843a2218e7287929412a528a0a6a31c4d4d12965446c8c95642ec579464156302ad371c4345390d1594c18a7abe272ac9892c20ea7988525a26515))))))
(br 108
(br 117
(br 98
(k 8 25 0x58c8110a2244a8750e21d4af0a7234319490a22044557109185a5e8919521cca39221712449913524a4b9272422722a428885132948b88ce1162b214e94ac21022c85392e2b2a38410e22242bc9519a2a52b0a72522643a89c90e24ca38971222a4a10832562449d053a0a15e9493510e284339362d4264264810992448287524a5244ac93a5244c244930994e449c2052b5849096611a1521687126a2b29184397a2844480ee26d594d495090a8aa685ea8e1e421c4692210e2f44a88210e4842cd292ca48c5e8ea12d17a1d5290612545508317a5249c9210d621d67054521252208a10c20824088d08d1422541e87517a1844085a159284a68952da2a891414bb)
(br 102
(k 4 10 0x51c408952ac4d8a70d256446c539134445492b)
(k 9 33 0x50850a7227cb687941c24c852aa4fd052a2654aa8b7a8a5cc545532f260ca7971484214750e228e8a860ca149c24e949510e24384fa4a4b45fcb088d48c1e490a564c427c1dd270a721c4d96a1522cc9b92b0f29a85850510e194ab12714e194b285528e55c155252e24484696714251c911270a120e9f9352542a69b9271212549584aa464c43084692220aa3827d292cc254ab0c621c9aa9a15949c2eca3156292c19250af146a184094e0ea50d3715941c2349f9372e658c2350309515628d432360a8a565f43d85f12b4c5590830bc468890ca5cd2710320e14693a96a38564a321c0f22555107350d530a309f49c28d511222d45d47d0958d612228a989711025d92a146468b783593e224c18b50be4c84f9161220bb106388a3544af08129d2312924e514a58972868985c49124e27c9584955b1252465d955145102958488c6ac89386352425a4aa9624eb2897095296a381dc9595b22a4a8752265a84191a12520c5a92b29625ca39314a45649894e26e4ad6704a86b0ee27c41a561462bcba97667cb18972aa51c2444387712ea5961153236b38ac94e2b20a6bc91a24e494af88712e234a28b526220d1354535020d590c256cc195f28e53c4f9370fa4c483859296518aca4e59c8d9131224ac449522de5b42b2a88610d24a88128a2a2bc8b7929214328988ea2e25359512945492a4215b2a2ac96528e52449ca389fa8652ca8893b02948aca4a54c28ca98771661c5371272445a4a49593325d4c09454d426aaaa062c2b1894ae205e2145386f0ee264908b195e8d89a89144d052f441ca8a222742b210e9a8830ba214a38a327c1232b29a94d15927c910fa13ea18544552bc4283e8812d44d4972f42d4949362244d49d0b344422a4a4b328e554448871464985794213e1c4578bb9292cc44d1122a4c84189f26a46824e41946558958a2aaa2245789b15624c889394842cc899521fcd1)))
(br 102
(k 9 33 0x2a24ac259254446296b24627215688906286aa8851122844bc315110c628c9aab21448583146893f13a2a4aa96f14622caf0b28289128e428831320ce8597122a1542c8650d626a689272fa50c4a8c88911a240d1b1394ac8a92d1430c64e92714620d35131184244850b2264908ea114254688d2111244428ba1151161cc1492d0d21c4991a21ac259250aa4d44445d12aac8a91121065086f05d1391472b6b19832ca5586f010d5b13a5186321c1f50b2922c68890311128e9b881a4a1cc89921414264c524663815e8884c9594143f87d13a4d5390c61dc4a8850a22844894724c1032641b53909924c50832a0a628829525545594e15e1061562749b24a889212aa48c2a84e8fe135274510fa2142e8690af26aac88f1124142ac959232843b86312b42c53812633a0a548458559114ac9b889246a399e0992842bc8b2422443b8950c61fca390b136055055584144a113156c8589d4d45f421c4a86d2569a85a614c89a10b08e2245950b0ab24e4aab1260c25521121262a285d0ca04924e574c499524660cc08ca55430aca0824c952444c90194a314219c4892d1564d4a911e25cb895120a4448103aa8e4ac2048189307310a484aa8c250ca48a3ab22542c8a92ac26c9a8c50fa1dc2c8a11444ac451351a443811b345351261a4629271d4448a1152565390959390e2558730ee23c3a8870734bca190322654c9195512e4c86892b0d21a224d11246578aa8990994e4ac94629cb5)
(br 137
(k 9 33 0x2848883f0d64c4438418a141448a722a6245632aa2aa548992bc3e86792a23c18aa993640c3187709394f15920ac184d5055ac2344b2ae5bc8308318c2c821a46174858cf31c409522841688f10e1a43c89114f31c2a4488fa18e1945087908ab0889087152628448d618e28844891274818638ee20433c950650fc2a46393219e3184a4a908d952679271122049088d13a2848a8c50c742c358792224d92532418a33c3e8951b44e9311422643247b2c20da4d8671cc25411a64939083314389612a2a987b2621f44884449095d25a4a4a898a274988a10fa1c44c87b13c75007e4898a58cb08548b21d4aa8948fa0664d8649120873241987d1125089509b1524c8284c51522452308d20c20d052bc4e91610e1544089b1162bc7b87f12142c10d052225c43a89d1265184d48296f15e174830c61ac3998d0f622c4989a8ea204889713441cc1d5391421390694447526c26d050f20ea3e88504caaa4a84195249c19c5784d8e6514c51351155548109c98a4d4929232aa49c9105719e514919312b65dca58910264434e53715955c9a98e598628599270ca1ac3883b82050b21cb79060831cc95048a1650c7d12e2b21d4b88c651848827906468439161a425c5f0418910de174a312a1948f0610861943e9522245142aa455594d496893a5226a3a8418c224e98891a424bcaf10b16348caa92912a4bc2448296623c4b8a915e22499046906678488871292bc4947723622ca98c50fa2864a893a461ee908cf1122642248da5e11e85992122258344711222523a8c92622145552511233c591312c226a3888513211c9487d0379061cc9ba4618c46847a160e632858448d830be418cf2163149b8632a44498e5e888833d350b2274a9981112514ac87d0af4a4348a91320992ccc54e44084b97a0fa164919952b224c8889928cb5)
(br 87
(br 147
(k 8 25 0x6281cc2ea8620c50ca9122298831524dc1e98a8292f08d48c2ec91a6a0f61cc2713a13e244690ab18a26d7b0bb0ca1764a87d11e2749c87b0ec106ac89e28c284b313f5545a8990b313256c2186b0b31d4559a21769581eeac8570ea598399765f43293f11210c1ad2b05d2522c69a95b29a418c186b2aa518519550e62ec4492b1ee378218448a8a42584bb08328c56d550ca918488a31669797a29e2b25d92125e3dc1344f8f62b660ca30bd22427c9b0794acc9)
(k 9 29 0x91a7e5248d9672964e43d8f70534849795f11e25e5589d0ca13e548a30544910fa4dc978e2055584b995226a4bc4bd2b1a426e38b1216425e4dc478e24d4a48210b22488aa4a59448c3e85924aa68388ca2e23097a1ee2f497b421462365e8309ee485850c524c2c21169ca6a28c9f95929a4dc9292b0acac2918b78f715223d210b226e48c4387d2424f99226a22c9b05ea42838bc9212c227c5990726e2750505649110e23c4192d2366842486522a594829892425e94d16a2844e93907268827d2312233c3289b2724bc498c922a4c824d29033c9527cb8862a0a25a5ea6e27e6484e52929a7b94503a9111293244a49f2a2192519454dc5ed8b0b352ca6a420fa2244a84b537444a28872ec414831221421eeac8b330627c5d8285291e43a8991531394d44c88912255cc993f0e66484ca9613f4851113f19e2f4954acb989f856450a422744c93f14627e28c4e92634434a5257ca692d1562d420e9faca254a2935041a527b89150c272948c91221762b29caf61661cd2b2ca222ad9ab0935cc2cd4b1114d4324a3049a42a186f5832b6ab864a8a0bb584ad8d10ce96896b269789b82ed5912656cb98d12729a841d594fc43a2a242564ab96529a5c44c96319222c59896a8a4ac489110c5524314a29551929b8628a89760ca418b7a862744c8b315924c5bca34fc61c4a89d2b6514a905fd3f5645d95b33e58cb89452929a815c5da6a4844987d0ea265150934bd2353c175284a595908e24535152152544be91b0bb4fccb9372be2562568a8872c22a4519232b24bd3512f4a4195252f45445489126426e9f822d612564bd1b24a2b28a9232426482a94316a21c91893132689390f7534345110a29a21466487b9522444a87b96a23c264ab26d31))
(br 83
(k 5 14 0x13f3244d8452a257c4286925233c598bd12b2a44c8b5)
(br 147
(br 67
(k 8 28 0xaa0fa949924bc8585f2a2494b28750d65343982f956414565510765ec4687528c2492509e18c2f86b0a31064949f07713e15c3186b0ce1a4978fa1a24283449f2d42ac9507713e2644a91e0a89462d4772fe2ac2485f2a41524191220a3284f88f12a224c92f413e54a721924d8ac8234a304127cbd1632846487f2860869185193226c4e856d3510b4144c96513f214a284fae650c214a2a4625460cc910b65c17c7f2a458cac92d2f21acd19733069c98e12327c219391391325843987913a284a690619442c9b31414640905019ab61222a4ac92520ca584185f41456c89105252558518a94bc48ca488115620c952f42b22542e9521d455925272074d18b525e9a8246ac97a2728294b25e4a43288d0812d44898a28a0fa828751122344a8b526c2b29a98129a644c188913f4bc2a4b0a462968d921324bb)
(k 9 30 0x5e9151230518ab51da125e5544e85d9926e434a9a18a5f4558d12642aaa6a7212b28a5e8a94c42cc548bd1063146889d12a1450aa7b86d0a64e45493113a2849188309f344648ce14554455b0a9a8a88bb0e64bc628a124610aa689905f4c5264a687d0aa4944a8a12cc18c890992ac688208be8770ae2eca31512c69a89929626a3c9250b33dc51468a5e5eab21662c61bf264b313eac8570d61fc2ccbb08350c584631352f42645e9250de1fc4689d1422acf70bb42c564730aca8a494a699b2ae2844a8ac98e1444d5630a14e4284ac9761a251d4313a13e1025998aa88a2827d5b1ee9c8bd18a548a282ea9a49431d39081176b088913a51a0a1422724792d0fa5249c9310ca1324888151c4e4731474bc214958864a4284bb0a14843dd35099254b30b198a4687b89493ec98ac89f31c20a1027b96654809f12c0d8a65d92b0d25ac398990c63dc978d150c18a8290627412c0fe42cb98b313a13a4898e23c3a8488ce254359434147b92f1025584c9462b22b251895159314515311421292ed212361452ed350734bc4e9924d80fa4f87f0e64bc750d62ec908951462acb5))
(k 8 24 0x4a95210b254a186f2a22922d4368834d45184aab22a4bb08a21431c51932152348889a225a24c9c8a92b2284ab11127e40c979391112ec5196605152b2f5030fe21c40c43a5e29617697a364e4bd2ea4dcb787d236284498bb34a5b44d8d110e8a8439521464c8a891b48c2e24acae88728648c5495128a52ca68995d4aca161924d51124440c2f51525a2a4132132678a1216514648bb2724549b1152f52b0e621c8d92309f91b3245ea5e2d5910b5176264a69111523252906784d4cf21620ca18ab4ac9691b0de28c9b3dc42d21)))))))
(br 104
(br 123
(k 9 32 0x26449c2646949c9112b2dc969661b42648522a10a1324894326c4c46b0a5184484529260a11329892e2643485511a484ac9665144b86b2164b44188b14a4f8272c195320cc58fe09149ccb09916e518458851271d45912727448457c6a9830a2534692d42649889c89321646c9120a234908cb1aa3c85a88322414a46c909411960fe4dabe274829522622d413a2d4b30b32a4859432a29599e2b2152528d521c0b326e4b49f12e484ac8890fe2a49b16e1ca4997f2721272dd4319e1cca98cb146948295272a65549a921282534959650ea2249489d22a1cca299215913232c309632aa2dc3e8a525e1a46492949c4497a0bd2a29a92113632c4c48d8c95c44e9390fe10e27c658cf2a424e59a9a09f2943e96e166564b51272a65345e852a621644c8ba96a2625495923622464ac613e2725b8c92423543989d10e32c5e83f90a0fe26cb54a413e4a4b50e65c44d46497a16a3a86499626c678831271925ba16126166ac8c90e6534a28a1122294e544c08b504a89270632e225c3695f5640f2419021f4236a19361ac26d730a61ec42c9312d44c1d5350992a428693a0a2d4b713a6683a859a420c94ac2951322a4b4a883595116e2145089f264325450a94c4264b35041521bc3586922a4c4a2883142a08549926784bc895342cd270a08f622ca688f0e650cbd01c49d14f1d53924e684b2852af2174988690cf2a433d2d0afa7266848ab22d45e89883cab2a8a6a09f12b394489272644e8b52424d853c908a34bc49d7b12750cb19310a09421367288517a1a44e87296a8983895d24e9b8c18b72862752b04389311e5a95114228d351212d254a522865ecb39412ae54ca7893a5e2a249ce512958c20ccd1275141d50315546c46d71414af)
(br 103
(k 9 22 0x1311314bc4c464a42242b385499618e82873090854a5e9896613c358648f22244e86d22a2222629f9232a246c29454a5a0ea21c6d0d64542a42a4c948459c52921132a285149f41406e4b4918a921c1f55926246d632bc27c9a84494a5e83c9450af21c359312d44852115e4d44b94715628e97857a065a8c71362724d4909660b32ca548b528e58ca50a55142948d0548f24c8979961a12529099216a294bd0aaa426343e8cb0fe1b4558c92f22d44c96328a51d1b0a516f09231c818d52ea5494d262234b196528e604485510ea137484790fa82a3a28a22a2725483a93a1392a57b1062a25ec528925788e98e2142942bc994b40c92a4af40c3245085494a9083cc9c9365143186d1391c48192111a09b20a1bc3484f13a57c469e6294a913947426c53d3931cb31350b32a4cb09f1fc2845e535166454c5894abe13e8e88e92e252564508cb126a882094a0fa2a24395213e8583895e5a84549f25a10a4b8a5132234a28c92f513)
(br 133
(k 9 33 0xb725a638b72acb88550ea1e44488533458cb52aa544488d529a2c69a89a89d112554a894d5d44b52314160c4fc2942a25b9322ca635113344885b912ac844a9e0d54c51520a2625c45b8f344c44c96a520a993f3cc44c9f4b4a6896a6a1d4b494f25255448a9622a6482446b1125e809d504a59712266685b87d0f22443910e2943a8892648291529e324a692916a7284f90510628c2626694b2e65b84f8b744c4684d45aaa248c418cd2442b23349f9932ac3c8559466585a9471324b42b8612c64ac2ac892f41fca511532444c1fc658a5296235631ca3245452930655c58d2b1992565655524653c9f95227e4d49d49c2624aca515949c2a4c90ea1430ea53ca88b74c4bd0cd48c4c54d17923452d2d2221ca948798a95044c47992d0a550464864a2a3951348450c5a8d52ca1d44494f282204a393510558c41493a9622c19d4845d0d22423a8812dc5042864c45d1aa5945a9524d4a30b996a52ca39413942448d12b282634988a18932825494726a594b194a28e48c4987310e294889412ce44c98af21564c829521324504bc8c92f51d)
(k 9 26 0x2262bc2dca90d24fc75854a3a4e4154898b720a4bc398690fa6a88e8c20b7484bd055939474b187b0e63aca9923063a3a898439520b25188e9e65a82d4c715e728395270ea5946a88d1421fc638b73242260fa599071962346393e10428c272722642f87f2ce2a4978888751963ac870eb1cc31c9b0591325784bc899350d65788128e648978af2ac9d08e96a0ba5488113218c3f8a111a4d44d89d2a24b428c3a95e474b71065441125a9362cc458710f32724c88d1422725489099232d1311d15e3988e8a921c4bd470b7a9e919070c94fc2cc9092d15651c9f95514648c838519961fceb24c4fd311673060a34d4eb1121464d8b70fe0eb60c488bd26a9384da6216e26a31c4284fa823a8264108a30aa49cb32444e4891391394a4b512916a48c2cd3519657c51ac6094902598b518e144a28891412644a49b2742cce50b726a59c4095724e4a4988cb094b3655c6a893284b78c73245044493119228ca296f2f44a45b8fe898a888996e1360af2725b912244c91564ac4a5270753ac308649261ac53d3f0b71fca29314841ca1b453c9696e1242dca30d22266388719625a5587f5041fc6386f0924b49392314228c448812745042c92725648853d3922648c44c930a2124508a32d42464caca2ca9892133515))))
(br 100
(br 102
(k 9 29 0x1941945e5350a150caf12a1cc142678450aa51c3c83892a4943e92620433c990549ee254a524e1fc0b2a36549590e61fc2296f5142aa549454e43b8951424949b21612651891033c7ba625495d0616043e9692e2524685612722f248895a164945284a9252725082a56530a494ad9070c242db50a095233c474512722945091b24ac694e1463a87b912206054a82678870c6a28959ee0a9504c4ad207b2a49924e1529c87f24a5c42888112228c9d04e46d4d4a092713a2251505482a4612958d33a4e49291524e2543a84d9129084c5372aa29e91898a3628a2892524e4ac3f8b39232561f895ab20ee264a99352569c898a926441fc2bd2b24e6049a87b3dc0dc4ac511ee538538fa2be504538772a422451c959912821fc48ca324e4d5151524948102054126c9c89514e4e8134a91322044d94513a48c5187758428e9883b9671021fc950f24ac8e9432ba52c5652706b3dc1e45105129cc083aac22e23e8a91352749288a9128584e48908927218c409912921243fa8229ecc84494e1f48e92f28a3948d895484b714714a8889b9232164ad1514151cae94b083514939590f21f4a18a90a25b81fa72584a488f10e2066781fc4e93628ca504495f4552112121630891142444c7)
(br 137
(k 9 30 0xaa4586b4544e96e19c4f85b26c2b95b1ee2523e84e8da23cb78610e621c4880fa9c8da49c529310e256c929350528154934a49ba426287b94226429e1ee46d41135474978991e65bd392224c4910791ee2c87b862a6a8182224bc498f3244aa9251329caea0aca727b818a488a11327ba825843e9315143149b04f83390e24a79a8249c2de2aa523123a87911a5d4504990cf86291294836a6a264358b7a360d64d8a9aae2da264489454dd3913506d5045915f40c1b531454184418310fa23c46927027a6a5349192f2d254cb092227250835a220ea818888b226c9d2bc167504ab95324a49d152b24c4889615942727b99605093a444285210e21ac4c87d0da564aa8a509e9c89929a494979370f61c4890908da2c9312c211a4847907926caf0c62044a87711e6784d88a8d6638505152ea3dc939310fa1cc455450da4443089142c123314908a19ee594478c7146a089394142c9a92f0afa169888594118e248b716126a3c84552133c2b28a94d2c22649887d4a4bd09291529a49c4d8a34e40c567c2495f24e675214a457d6128a594252579273dc488811294c46590b18e7289089c94114f139194c512a282aa89d2ea0c5635532864d4939ee25e46c6789a9ee31c5192356c24c7b92726a5850b02dd69272bca6208e99e9091b12255ca590311649c9a89d2824d8094cf282b28e50b0a72204389351325946a8c72d2102729314a4a9)
(br 142
(k 9 30 0x14a4ac938bb342554c095928217615e7b8af84c9aa4d4438a72a42ed254e46f4106264398a719653c5d8b72827b816346c913dc6329a50d393143dc8185290e254cf07b92f1266292728605790e27c538931466d43e9ee5494d0c533c988b711a2a897a220bb2449a98116e33c5795512a368a0a5202ec910621223b98a2be315351a5104288628c22be4484dcc526a614ab94d6041849a99e5d43dc639aa2be928b70a54c5391254a440867a222547913109549d0b09917a20440c978a312a26e584b992b34223451895b224bc22d273dcc9897a4a1eeb794324412b3dc929228583151b24e5bc9194326e1ee9589b9462544d86d60421ccf51418d1e45e849152514a50a513614a858cb14629c514af1845b99559ccf22cf7152419270a717c29c2f8e664cb987f0a220431818c832eca18af94342c244cb0cf24c29c8192312620c448449164f88587926c5cc8716e628a682a5611273dca085d2224e45bd4d16e1525e98a1f4438538a321621c5b84499e2a5850cf0f7694e497d37a0e4d08d8a8a0f20aa8582c9ee308069124c4a5194235750da14a0aa4486d152aa8c6843814892534c50da2dc3e92a040952555830e6152584c6a8628d2948414f3dd5723652cd08510c249c32aca0bb4840934bc8596726ec18a3256272a19b52c605b8bb4843fac240925061264a6a525e418e30a8e0af4bcb49752da55c4a94518a3884a8a324242c43a8221652829d0b152488979292d22944a8a32ae40ca3aca4c40c6938c51524a464c712ce28a85852a8e2c2959371212040fc4385495ea08978af26e484959221a762422d5f4c41f4b73dce5)
(br 136
(k 5 25 0x33e369394a43c8a52ea5e4ab95b2064fd4f18e18c3889123629c3f894a6a594a389889126c4a90b)
(br 147
(k 8 20 0x1152ec7b94716ec887b891ae67285da1625e2f4a693524617a858a32d2b088a9022d20612454725e48c3144a8b715f285450b09aaae8baaf2548b084ca5e204890910a91761326294d58452d0b09b122319152745341dd2f18e14a2eca68a6b061fc4489d1362bca30519522eca688715eb18b18e61eea1a722468a8d515226c9c9612962754918342c1634e5353dcb587babe534a19656041c4354aa8650c7274629522dc5e8af0da15e0f6409ca1022bd154a42ec9587d14a2dc2c65d85d83897a494b09469a85e8a542c28d4b1614a416557c9487514a1b439ad22dc7f054a52ae94329a252728a1a5e072454a1a8a2b24bc5e89909a4a5230bb28e9ca62146106112518b73dc3a85eb2a0d425e5ac9b9ee52d7d09b18c6294308714f286628a32aa948978b99469c8c48a7a52918afa4a0814a457c94a168a8bd92953521)
(k 9 27 0x42d412452b24a524b782e87b87b88b1544ac3f12f4fc61c9fa466287bb4290867aba0c54851b0915e4184e508da824dcac90b29e39491ab625648c7294d1395c492961146a3842cac8952a4a5851302314b397114229c7b854a56b2856d1b0413dc8587ba5648c9d129079a7222a948aa52c27ca32d22720aa94a5e41c4e5430a08aa9189185540c48c9ba9217b2b69c969122b093f1151294e55d1352864e497ae628252451b1226e1ccba8b6a4618a56433c8aae2284ac98a13e468411529c8aca466a45bd750b2524550550846a4ba9490d40ba2a89212b54c54c930e64fc8194311e143675230a4097a723dcc522aacaba2ba27c458e532a41ca583f1231ee9593f286b089495d5344bc234e52ba27c22d230c52a44789b6241cca092327eb9a4219e1414ac061534509ee2a521292628f324a06b315230c55e4584ac854a8248d5b046816a426288f0fa294c68a913624c9293f1323ccbc92339421cac89913652cc09711ee285650f71320f74aca687333c928439e653c9189b2745189b9232b24ac4d44ca722568d83292b26e7ba2aa295e2041444d84ac4bc5095e5483dccf1025345e88d8f7254bb18e28e0a131a5d4ae9030952f26c51872ab2b281ca1615457c6d029a3648848a4a1529c9211650a92baa1895abe28c8594b0e54845a57924a2f29c85e96e2fa6a88da6a2683dc8593f2b64e4bb14b2f44844a99e28e5b9351d41465e9731e6564c496d28254c678930fe09a92a9f9450fe56cab8255753124e5470d614626d372ec23caf17114229ca29573124e4d38cf12a1fcaf9ee136818859594842bc5194117a57c8709faea2bd1b026cf34ac4d53728256c7b91b17a5ba2a22a354928e54a531))))))
(br 136
(br 80
(k 8 37 0x25c45a9e1dc4a88110e2148186912615e5a8912b62429f895ac646c6398a5743e8cd09932c2dc4895b23641c8192f25620c3c88b2da32c7f14613e52857aca0af4e49490327e4e8949aa20ea38b315622625222614c419732a21dcab9073153924a18a97859a060cd5443e92f14a9582d4abab64aca890726e9a96512b51c07548caf2e656c3150325e1a43e95f0ee242529350d618a498b31969f88992b0cb2951b0a531c20c40caf2ac226484cd0fa19a819470b546c658fe6789c929136988272628910994ac9899a256a38ac9962044f8ab1664a44488d16e354a70275292a24fcad87928e5949aa9e5743e9630d62544887f20a28ca591b16a252638cb2ec2dc1aa95a525249894b0fe59c31c9194f2ce28d472ca56c8184da0e44c8d86594e334eb09892b18a484ada7e2ecb689d1125249494f2262dd0b)
(k 9 35 0x8d9033348385a92b5449f92d11b5944286712e2365b9393344384a94a16e4588e88518421d5b0539262a24143792b264339590a74fc22c8d12a0e625e475393025a42a94a484911491b407f26c4889194a4fca588ea0616a439326382a88726e4e49f1512ccc5099099196538b71464e819f4ac5a89112e25a6386d13f1dc6654b23a669732aa4c94d24a19a9086593f12d314a68b724a26c6926a5250b020c9f8a72de6689316655c42d2326e4bc8191b2724c8cb4c442c4c8a3a065949692f2b610b22c4283b2e61f48286d2dc31c9d27e28c5593153c18a5390b35416a16a4a8c711e20c20cab12342ccd0c716a55481a7219a3686393a0fe9889f12d29c3e8cb16667814e4c8a551c23ccf12e22c26cb313e28c2cccb09fa166392113a2346a8f211d20e4ad4715625451d792ba2742c93f2b642c4ad212ec56c5448d2625943c8cf09911b1b43d8b313e3144686913a4d8b72bc16d1560e66286d25e21d2d16a48c9929262448c314b883d32a5543389f15696ab212d2464c43c94933451a9e16e8d9032422cc16a484928a316e2cd511513345590b0f28e85a81fcc510a1e4a50da27c538b333c2d4d508ea925d9020a3a3a584ba93711d4ac9f96324a4bcc50da2345b90b0c72724949786d10228c8193f2d44e95b14e59421c8589b13a6795d25a4484e41cd2b2ecaf88d1562cc4289d15e0e6639232364b49096516e0f222c6599a75852ceb4a40cf23aa896a49491953262504979572962cc518630aa2944d93511a2dc25e5a84c897ab69c8cb2464b456ca517127240c9296625a9485296e10eb285b99a628aba165742e6244c516e1ac9293514642c8d8b294a4c46792331c15e62a4235513))
(br 144
(br 80
(k 9 30 0x334a688d20a2f4938eb024e8298a204988ab16618a5d8b51967b8e524611279820a629ee4694d0244c529a224395131e6528c6a0a12714a6291a0c5294958f24c50b0f72f5591410ba3ac428ea0634bb2164c46594529e828870c72160f2629455fc414e519e0f25792b22630e5b45ea462d426cf328208a66ab21d55105a8f342c29449cbd2365d47995120a5d8829ee17613e8298a14a414e529aa482250b13e3dca48e50921c43c92b1a433ca194a44cde95327e24c659ee1445597d1d64c4938b319a1a45b8750b35345a8c70f71432dea78e5122286938ab16e3ac668c741479a7209b27e4c559256394b893715e1d49c8cd4544c422a5050b2f49c92f0a5216524499151d6628cd1e615e44c308690ea216a09830fe26c564cd22a678928cd0c52f48a99d141214b090217a4c55110b19e44d4d5a444c18a24e8597682862a56254978b51051766787584f92b314668b5204092a89e65840892bc8599e31c628870fa244759132142bd3909b2622bca09ee2a233c8d0d254845427e22c9c9516745d3ac958549362bc18111a578234af116ce8da29c2bc7909b2a45e893041539154870959d638836850c498da2dc3f87b34622ca9a726543883d29221c1b4492a25842d31420a3c83d2ba1a44687d0eb2a4634bd24ec485ea9a08d2ec2ec9f2a629c4bc27c752bc518b312b2dc1d58d21428cb50a798a08d3147b89311654cac8a94e43498d1462cc454bd44c44c584a18b0a72759962260c24548d17a2048299e3cd29)
(br 123
(k 8 27 0x4891d226448bb2924fca1927564a195125622c2946f1362044f841a4e13e3184f91d44c1eca18baa265e98a2263156b10329c29ca314f13957cb317510a468a983095e4bcab11d16654c4d9132d4294af84b98a24e1228997a29c3f8528d231a3e8939566588e8b514a498d988ea4e4fca889f2ee5044392b1362bc14a2f4cb15621c959411362bcbb112be8a78b0a3a27c419392566544989b30a948559614c418a2944a87711e26c34a9e0f4b597d10242c8286713e0b34148592b4c452455d37282124da8970b34aca88a7a624e424c97a362ce31977216272554a894126246d13081a5e44c87474cf11328629cb7)
(br 133
(k 8 22 0xac92725a53ca897d2620ab294a186331c5b8ac85f32c5545e56133a4c4a59513344ac27ea28bb2954114144c33c989e613e3cc69082a4e46879aea13f4146254124e5e8b091309f4b479a5229e14e33c8296f16e32c4d89598e2f26e4cd544b48b094557c2265854f22c58479067a46ba8a1843a4629c3e8cb18e18e4d98b2ee1162f51318a2ce3c96955c2b2d5995674c19772fa57c8b37a764e28c72aa1e4c39611552a2a1a960bb48c629ab0f222494a4e31226cce92952448ca19874c51d)
(k 9 31 0x14518a224be94a0ba294599231168e81ba0a07b53ccd09b2a646c9196d16a798a791a11e5e80ca44916246124c514e1165989b09f0893cd670f31266688d8f6166338468890895645e83899abe95e0974749888d89248cc9a262d6504b996d2a62bc625232ecb787f1262dc474a7514ae8a09230ba154988cd16eda867b5a0e2aa86796a2544757d30a2ce4dc8d9570959435141754924e246b69692968e8b72ba05ac28950812d4be9532aac185e8cf2ac3155f0959271b96d4a794b2628e85bc6354f19e628cb3521044b8628ee23c538892625e85ea5a33a474938210fe3341692d5b4ae97d042a3a5a8a292324e4c45b95f1562249530aac82f2254cf24e59c33c7116a312448489968e8474cf29c4acc52be54d7500853733c598988a20cf2bd7f1021c42c88e93e17a538b710649c4748d98e32c41c9b92731417a5d94123a20c2ec491431c4409d6282aa8cd055ab248a0a08714518a29c8d91320663c44967085554bd2de52cbe9314743f8931564fc6795319a57d6110505395e23ca08ba4dc474b311d44c5a88130e2dc414cd0fe244559e60892f45385130a31c2968e90e4142bd3724e44c4089119646aa211d33c1022ed7f25615422cc288115961ca49a52a28e857a5a2da5e539314ae88d1411a42ec678c50c51d64985daa620c598a794b2a64fd2f0bd49c2ecb718e3cd0506782a98a8e862a4e23a8984d8ca19e468678d232622ceb25a2dd9505799e0bd414ae8a337a5449699522621c2a9122dc41c7594e1fc6392716d1d65d8978af26c155395542ba4285ea0a2cc1a4a70ca3e85e9870d2524968b70fa4fc9c96a2c230aa19072724fc5a8ab25e1163492d32d29))))
(k 9 28 0xfe6a8a728e4bc5989f99e2c64e453c4da860e2628bb5641fc63262639610525432eca3a9609d21c7d0a19767b8cb16e1eec98a1a5e136176638810bb2f4c988b16e32ca31669384d4acac217a4094725e2dc3ea5a2b25fd2302088b1362d4628cb0b52cd272465059707f16a5741b404d2849b1662d4c514613e638cb16e9c8810a093654421c810811f52d07f1e64e58d12d2725455505e90e28c498b24c43545e9ee18a1123149186aac21a4b798e4c4978931ee2cc5b9068986a831c6744c584bb0b22aa2ac1065e8c52ec4e4cf14e438be13f5949a8b54ac8389c8d529252c7b8cf25e4ac5e96915118e4147b9361a43685f53720e32ca58c52164acaa88517aa0850d272042cd3116e2723e88392b26e14618c3ea4e256598f30c225e4989ca262fe988b72d51d13923a5745744e505296154329230c24d45e88514e3489faa2272c68bb0cf4c41062cd6949c5a4f706d4b433c991692dc4695e09d246638a715e25621c93843a7248cae8ae96344cc50932a24e4b713f15352cbd1470a64dcc4993106272598ab2ba49c919760fe2ec2b25d8c64c44b893a8e29c29dcb03f8c643895aa62b2918ab50c314315391768385e92339249c958499760792ed5b18724e24c3489ca2613eada962acb508128e2ac65850d5128e3195513e58ca48b308520ca089313944cc4889941256ae92320ec181669c94110a624544510e2275371394fc418a8a4e26c5449ba9e0a14e5bb11d2bace8a790228eb4893b260c53069ca0e0c549c9b9391073545b4a113a44c65a864c505044a4e4dc538cb15b1f4154a78a708741cbd2261fc2ba2a9231162ac930b526ca33ac24e44c5798a414468691461843e93116e504e5)))))))))
(br 136
(br 154
(br 122
(k 9 31 0x28cd50cf31cb91262ec4684f8aa6a4b483d0b26248d8cb20a25e5a42ec3c98e15f2c4d5156176dc85d8276040c6bc91325626ccf15e1c42c46390207f1e4a13522dc2ce584538cb4cccf8eb4a4c486586a8f22c51b0f32364fcd11292662c44f8cf1765c93a1223ac354bb1662e45b828c829226383192f33c2c46152413a172638d523654c5088b136899470b322651c8393f236a583e9461721724e95e1465584e8b915e46d2f0a318e52c3b88b1fc2bc6a9261aa5385c92f2dc1e44891332c31c2cc5b9428289591d29e154ad95514b1ac438a327e41c8f95d13e5da721a21ec5588b1665cc4d89997b0c65c99e22c2bcab17646cb59731462cc34895136c284a4a11445299b1d62345b84695119e3444e44cca99768f806a521222a98e1f42dc5092616653868a7a2fe588226bf93f30e2acd494134252c2b92f2365749e9332aa5899690833c2849d027a664198e0a64884e8621569084508d122318590ab1b4484811361dc458951460fe5b87d1262c6658678932bc9e83ac8da56484b10b129ccd)
(br 117
(br 108
(k 8 33 0xa696727a56c5196120a4e4aa8932be29c41966294256256a59312e4b093d126296818831464149f08113e9085c9032c6be82ccb92064bd3f14f23c2ec95a5221c4a440a3e1034bc27c81a6623c8f8530912cc4bc9b13a4f4ab1331662ac8295b27a21c9789314e23c5895e0b94acab8ab27e59c8f8b327a24c4392f2d42d47709f15e6481cc649512ee29cad95528e2045a93127e14d5313a47c41814cbb58c5f4298a55cc294af14640c29cb30ca23c95026cb32e44a92916a2051311322c8d84394d28e4ac2728993d4a425e559291724084088f1062e44bcab58427e4f8f21565285789346c46c578932264ac4f8771064585c88313e3f88f88328c1fc2ad1b22613e5993613913e2d4b1072604b8865126184988691060aa409015f42c44ac9f2364a82c490972469a205a89725a5c4d114f2e49f88b1364c4b092527a29cab14a2743c8911471b440c810ab20c29ca30ee29e9092b12a324cd)
(br 100
(k 8 33 0x40c4a8b1a360d69994d2964a4b720e5a43b93f0e628c979132a2244818831290b23e8959672c254c9f9030ea46c4d92f2e44cc9e9a20fa4393a1269c84f87f1a21f44a8b9484528cb0b722624407e5753327c46c8b031a6651ca995b1264bd031464c435ea884ea569484e92927a68827c9f8c65b4529b70fa32c5b9390b22bc3692925e46caa87f12a22c6893d4841d42dc389472363192911e32c27c358932ae56c871468a96202928d8958775f42c93a28c952721fcb09210da5b8b9206668948cb2662a28da3e12a14c9488d11b2565c87320627a8989110e4e4908a523e6382744ccb723e8a94b09b2bca393f14616e94951226584454c725e295010952a22c4908a30c22bc3c96127e41c5c89284ac9127e2e55124221c9f16d2569480834ac298675f44ccc70ee4a8d520e4a4908af1468a8318d518e8f82565893e48427c9114a51cab8a327e4748f92f4e4bb)
(k 9 27 0x5445a85299609325e5d84d88a8aa638b891f5744553909b1d41e47f11a0872ec4999609f2eca32420fe5285a89b33432c12a6a9765384d93f116584b389520a4bc3f8a7126234518ab40432c5906311a599221961769c831c405391764896a13e6a9051392ac32c590b5334711492dc52c8993111a948af0478ae93e16638939139234a88a6922252266599554849889d4cc9f84eafa13eb08a50a8a2a52d4923e4bcd99311222a8cd1491b415154d49254cb13946c11e4a96a26c9590308fa725583e8792062ec9686f12e5443f85d90313a46c9789714e1fc9b1021a42c85f11e25a4a84a96622cd5031a6644c0d8d39132cc4d92f12a4045d99520a1d4a691b2425b9622520949034ac489631062cc27d1311e2945d907274408af4cc9795b1462be4a42f9aa2ac4e41aa55a06554958a89766545288d13a5343a962162538468b347c13e63a425c81f49d0794548e9310aa1fc3493915e28c8f9332a62543e869454a69792d21472664fc4789d29a4f9012363c834b021290721a5151041d461262554b109d31c54c8d04e8aaae88a95548411e26ca489d1064f4518930fa474ab2561e44a99a0fa4e41c52d1024c4ab97519a10153cbb95d0e48e894a2a6040c64ac692264e48fad20d24e4588655e41154e466872124b486952424c2c4492544a43e92d2ae5d4bc9692741d4319010aa524a98cd1e4b508996622a1694549ea524c41549889d19a4f4ca82aa5a3c9212f25883c8cd1024f4aa890a524c48e92b46c3346916423e588c72ca4f44687f202274a513319a1392c4ab2e22ba4e8b8a5a1465a9292e4d1)))
(br 137
(br 129
(k 8 29 0x5f459aa2584544532ba23c4754129a2663b8b52fe58caa8364552e63d8571665c8e91422545288b14619e668c905999e6386488b2c42c48d0b324c122cc88d14631c5a9612ca334648b12d658c2d57f2aa4e84b431c072e61cda7082b4e2043987b274a888b3154f12d18e808274b18b133caf8872aa494968c92d26a82d55b46c29ea591b26c35415cc529a18a3f9051b2a982e4b315e2d4588afaca404b1a6e0b3244b28a52ea2c46284a99266c5a8d50d5474335412d24b45ac2e55d16a69cb49012ca26d3916b2caaa85190118ab98b98af46c4045992d4dca9a5e0b53653d)
(br 144
(k 8 28 0x5b4948545292e269c45874b565d4314948d146c678948c542c5c86498e3264752d12d2a2998a6b36b3894b7615342d5509998a2c49c95521666c555531b231cbfae61262a2b38d927231c94b0a2a65553d0c725a33ea98afb0e46cae9555841d45c599544269a733632c4591d154aa95d3123a44ccc799b76c324a32e616a1a23aa1618e308cc9513149e8649b229aa98365332164f4649262669c8678811161f4468b712633e15e45992142638cb1a207d2c43d1391b23485787318e26ca892d1621f4c51331814e4b54a54f0254b13246887f15f3a45c8599b2122364aa98a1d2364528d134ed08a88cd34e4f4489535e48e8a88b916e54c9e9e60af554a58a7b3257c57d510d23cc3243f8f30aea9a529b89c9751392e4a8864b0a1dc18ea792246c4dd412d229ea68a7aba2da46c33aaa196a98589554f4272999a22a6bf82dd533cd1f)
(br 141
(k 6 17 0x6ca722dc8f9a216a254cf0f32042848b1aa2ce6295523a15e748910791a26584a9921a2244244b51d23646798e13726c9991f09133c5786396e5c82b895095324b1)
(br 156
(k 9 29 0xc78c78639461af66cde975202644c298f35624da72b60c7274368af18a2e4648639b22b65aa5218f5ec4cca334e56ca09556cc3365c5293025d45d57d2826889f336948b10b91b44989128213a58d7d17d5d456c398831dc4a5512aa3648089991e2a82757d18a32c63ae62c62aa4e90110e5d4679aa16356d2d53c67d6b0b99692ca998f32da1fcb598f47425c598358552ea3647b18e34e488a79632aabe867a820c759cadae62825c43c8cd18e14c3f9a25b42e6b89512f658cbc8c72dacc86a8b94740d94a54f2f2554b99412da244969e65ad4b01a5974a43b8d10a6244aa97318e56d530af1622dc6a9a231467a9e5741847714f404649652a266453cc703cc9353c6595332ea596b3821062a955059a9631e5ad5b1ec4891d2e6c385f42e46a9675c54f10e61c33d6b17d544b99052aa54d2f0bd8b353c4889b0fe4746397322c2e41722bc552ce949af2821fcb491d1220426386f2e6bf82cd2f02ab5e354274b30a331cd3a9e1aaad828d4f18e69ca695109766c68a5219e18e518f311eb98688c722d1f)
(k 8 20 0xc716a13a19e1fd632d49f28218e489722c42745ccb5314584cb0a11726a8638b91a416a16a6a93e6143a86290631d290b90531624892f324244950b50d396a3c9a216a2e2b09d2151274474b55a431c31c831a7254cd03896624c33cd10934044686392a2d4588c936458c155992e23ccaa8a695b3025c431d4169c6653317135431c770a307953c6583495d2aa5a8589b229e6382ee80a9e5c4a8a669485a85cb3226659cb198e52c56ca59711e655468a52bc9690c716d18eb38c3aa629e5c8cd0c5474e906c95554ccc8a998e5a4998b5a3a3cc66c42d532665ad630b3a6629aa9aee5c58512929a5446a8cd14a33c8e9552821721634a4808837141e56d28216a748cd0b5364aa869ccf474798b353cb8ac216133cca8954bc202589851d25a44084daaa2eab094f10136452c80a3a0c5364f30813441ac80a9a1b22b84faa61023a46c8b1181554b094d2a26dcb499b12954c934dd2d)))))
(br 142
(k 9 29 0x9097633c998970b729c254f314f1d48193909b0f25a84a8b521c5984393919e5785a8c7166478334790cd3256105e4951e421c8d24240c598751c415e28c8188f2545a87521647c9794b26621d010cd20242cab1492723e88d9390ea4049b94a09cace4bca59812ea5e4458c93444a9aa15745455ccd14a604810254c7454669391662ac6a8b55442724dcd12364aca09552a26a4a59993129688a86399a1f49cad2192628b181564a92b4546294b236668cf17622a3345787711e6489f18e18e46d331211f459866890a665284dccd18e969d211a1d20ea13e3f8969366789b9462369085d94e4944cd0b1e46281e503272206a38b3165344bc897a6618a9090b0d166c5e4d50d528cb50c514642c67834e6793628cc70a3344204673342cc4e4d147cb90b930a42c3b89b176254d887492128e4ac8598e29c2e47d1264042e5b50b532c25e485513144cc909755842664f93120e254af0aa18e4851515112f584629153242e429e99a9629c4392f0c740c808c522a6a8484ab0b942c31c9508124c24cc50ab28c31ca514e668478b315633431d1f15e294a592111f4e48b115081a5ea488196719aa382aa960aaaa9212664c51b07316a17557c338c715e648b919a24c8f92f1e652c2bd214dc91)
(br 102
(br 167
(k 8 26 0x344489711921530f34b4b183a2c6324514ac27482a3e1634dca32e60b52ad0b0c515e3a464a7e1474dc8fb12326838c492b20ebe896a9625a5c92f0a31422d4528b70f25245889308328e33c518b516e4b4498f3254584511531b4838e917d244648774cc2c43246c89d2e44ccaf0a34b4b182a82a95e958a38912d4162a38af26c62a0605115730a26c751332c4528b71261e45c9ab2b651c5b48f9b268a7216e2bc628cf1b25e4559392c22e46888125a9084fc2945a8b74e4ae8c91728f9310c5484a592d11aa88a22044b92d0911c4658b52ac748792922745087711e294648969722dc2dcc54cc23eb193f34e3386782a9b23249697f2c65cc478a318a2e648a060514ccc395f2e2574a89b52fe28c9c94d1362564b50319e20622a99ac262462a8e055a06a393f4dcc7)
(br 152
(k 7 21 0x47ca995f454a693d115364a3a5628c8592f26e5742bd3f03c96a488579e612a6484a89b9924988d8c9256a584ad1523633c254d911b3244785a8b09223253727a6c4578830ce8181b49b10314c4094b1474acb908d8ce2a68a93f28e2e4c7)
(br 182
(k 8 29 0x8b29cc513a528710da21c318772e623c4685388b28429c9111532c314a39d212a408a30d91161fc319892f242c518752d23a4b996110241c4d8912ac9081b246c952925788f24242ca391f26e1dc518813cc46c798a34e458cb706727248457992018d151531cc8d9370d652d2b1634b423cc90fe56ca391628cb117226614727ade8750f2504a69692ce55c9c8c28672e5632962c60edb126e076518c4aa60d94ac99a5a2426498e19212a6287995e2445893924c1152c4a69491673648da5652c9b9792b64f4978b18d912b4cd470ab5cc0feb1b0a1474541f52b23652c5c8ea16346c9b8ce25e5188d8274ad92f4cc7d18e4b458d470ce9c851c7524c908858933ccd10559691572d263a565dc22aa4a0e26eb88b19725e4ae92d2b627a8d95306752c18e95a664bc2ca1d9631222c44181f45526cbb96108327ac886f51c20c9312d13651870445a562565c95e0af0ec678b289d2e4338c732503)
(k 9 33 0xeebe82a6959036151b1461242dc8111e1032c53712b0bc42d611360f3106c29a22744dc4549ba562568f88d99242ca593f1814cc9c8249a23e82dc770b1344818ad946cd8f313a29c588e919266d1b10220c488a32fe57c22c9b2e626eb088d9a20ce95840d2b55c60433d1b31c525390c752cb389ba7e167454ada1603b6153318514746ca69531464dc7990512b2045359b12b3451f07447ca386897313f28d5b2ae12a46c68a6e26e8183a51526c51c418cf21656c63ac2c484cd1f0c93122444d8cf11f4ac47d3346c47cc72be26e8190b15355db10d90b090b4aca387993916242d5b68c074e914740c56d6718e6252d1532c259c6891b2964dc4ad3328e16e4d90b0cf1022c45788f2f22ac8194714e968a327e266ad851a3e5c88f868a3619e4d83b8b940c20cc70c72067484dae630a2a28d9750e94cc3a56517347c6650b2964e4ae9414ac25653499b525749c8d12b64fda7099a565744dd5129a46ca093f28e56d6109508d16e68903142256749614f451))))
(br 152
(k 9 22 0x26c294c715e2cd7519f2c4254c90588c95d48595328e53c9313f2ea9e85d50b574254648a328e584ae8cf26e53c68a5e18e3449589f52c27c26e3a458a7e4bd9b2566946394b2e456ca393d172ab8cd8830712cc5894b27a2ea648c73628182c467a7e3a45194b04fa7e6c89511f4ac48815c679728186791b24c36454c952ec5b8599960b919c2525d9366396a14a32452c5e4a7a6e6d49e8834fc4785aaa6204588cb2fa4a44fcaf16e8082c419cb910646c45855a06324a59b2236d89010b9192638811422dc6587d1b42444fd2f1625248093d35426c1cc8d84a98e4f45b92231c858b710e5cc9e9460754dc819624a4c909315631ccf0b7236338809961010c719ce91b1364cd8b716224c818a319e5a82c43249336231c59aea688345631e640c598a30925f49f92919654c5b8b51f45d4488a3354408b48c912a2d4368cb18e28c1e4912525084acd50b531c9e87925256c8f84da36c88638639a22442c51f41515)
(br 87
(k 9 28 0x20c3d882966678870909292cc5d87b1721cc4398a23c2cc5287d1062e44788707e68801cd94bc4dd370e6284588b90fa628ab1a221c3d88f1063cc9cb122ce13e12a59b4e5544889997223c3d8ab0564b89f8c51062ed072ba08aa7e4b4a897b25e54d3712e574909391063cc8393617213327c27c733144e89096622aa88629054e44a48a8255331332ccc531226682bb62a683890aba4bc8d0b91362ecb704f8d110e24c4a9b226ca306c8931665444886ca2a2841cc3f4dc33cab10623c798a322c58c6793f1370fc558790cf2e4aa95d1468182ba2887d07e1ec678714cc26d3708a92139663cb3b4e26c8385f67c4cd0311e4bc6898932436424c2945a9a212e5ca661b44a88b1634dc24d031334040ba5c87d13a294bb13728c5b8499e65746487626620cb18f32964bc81a5619e1560f25c8b12a628c33d5b27a4f86108615c33c8b0cf4dc40c27d3340427c58864a062ac968a524c4cc9593d2ec1065c85713a2942f8651224acd90cf4bc4b433c2ed2d0ca234489330fa404b11063cc4e95d14640c909491424a827cb9136284b5083242184798752a215c979372dc478948455210b928c2e9050f223c33cd92561565885892a998588cf19222cc996b25a5fcaa94b41c33d3734455)
(k 8 24 0x5a8339b20b533c648589a21466c86652f66c23ce90a39664fc518c91b248a661b252cc711f252314589aa192244b992f0bb04fa564cccf2b651c325071e49f8178d50ea2dc4ba3e07d2c4c287916e56c2c4d52522acd109b31466cd918e0cf1764ac4883b4bc6c8830aa3ccb193f18e4a4674e41622dd751460d95d5371372742dcd11470b14ac9c95b2521e591097256b38ba93352c4cd3f0b331466c51a0e2ce2ec830cf21c2cc67a5e968688cc9b223e6292d0c5544b08a9a5252c4f868a0e0d92ed3711f33c85866d991d43d94b2ce0b4d92522c4ae89716e0ce66cc52a63322ed390bb13ea885d89fb0a678ba8fa13e968ae85532468a669082a84faa2274478b326e19ea393f0ea2c427ca311a26c4acc912d31c628969d20aa31c588b526e28d2107b1360aa5cca38b16149788727e28cd90cf56d03))))))))
(br 133
(br 104
(br 132
(k 7 23 0x3992a3349683590618c4291312623c4f4c107323426caa93a14b51ca119e28c28d230a3ace48c44d5329e524a597212620d210cf0832dd29051a8e33c51d312be5249e8a5a52296909af24635e2953f22a27e484ab27c2dc8f8b92428e89f8a319a1fc47827d3f31c5291d24644ccb1712521369e95719e57c4e8a523a4fcc9)
(k 9 34 0x31c58aba67d310aa32c6a95b0f227e0929896a324334b73061b2334b920e2c6b3899852a62a38ac81b2ba893534679e68f8162668b9365411310f2b684d899a9a42866855a564e84fcac99aab86686c9729185ca922665354b0b51728983084cb026646486692b1e51d11d14d2ce898d51135744785b8cd11ea588b075132558c730416a534b092b2a64fd3315d4c44acd92929481562c4993022d4ae85b8f2668c12963541e51d11244c4789d312324a49294f413a28cb92aeaa82c622c5b8c72d2664b592b126b3a8e21c565331624a42c6b395952c2c664cc19232e58f11d58448d5b12b23aa08a589b1e69885ac5c9692aea396726650465aa64f4c282f8cf24654c6389516a3cc498332522749e8cb11619622cb105f0920cc459569f852aba0ab2d43388520e5bcb397713a584b683d18208b2acb70f210a5c84b09d16420ccb09d31c2f2a694b1795c51d3342022dc588a552cc28b52ba654c18a599e4a46a8b3ade19c4182e4ce8c11622545296f2f24a54b2a6a68a0a464c49e8f344d2d14f28231c3f93314647c428cd09f99a31c2e4b0ab25d4a49294ac5658d2ee1824b479a262269e89e9921674cca08612965b43a9890b54f4cc852ac2156a48c90b50b52c23a9728e828d3f10a2563f89fb0e52c3396919222c9e8952e65249495d5552112b08f12b14758c9f99a9885b8cd2ae2d4bc88929253d3d13d19a438b4b22256b3858cab11e22c649412ea2dc6392d32653d1d13d60c3344b51d28c36451d6929e4fca095d27a6644788913e324a4a662f255cc489d0fa284c113327e9085b8c713e21c5aa464a515))
(br 99
(k 9 31 0x2669296d30a5cc1e561079364a589faaa1ac8f8aa9465246084fd2b12b1334fca992a2a6a399f09513c26d4b15d5840be4aae60b54fc631331ac5cd2300da7e5181cc608b5565150a48cb0be9f89faea28c4fc7711e65cb992321c8fa6260c1464ad3326248caa85a89b2545554b14b24643895a2a5248fa3a13f2d45b864a2a5cc9193325247c6091d13a9e84ac5451d2be998872d6554524a0961366a599f1492569193d06b4fca9895a3e2a61725188b27e1446486727a4da42085122398872ac9e8429321dc2649b13a1e44fc4e88b22a5943c9421225a8b709b2e52b28e27e3386308b48cbb94b14613616a4889993f4ac3b8cb24628c5087916e25a5ca621722565084e92252d250b71562e46589b1224c4a592512528d1d039a82534c188727a54c3396f246284ac93f16a5dca58b714625692a420675b48e9921234fcb6895a7a4945b8b923a8f99a0ce2aa2821325dcb6a965642c8771b21ccab88b2aab38cb0ce0a516e544c0aa65c5014b4535290584a097217c5284b0e61a43face23cb98c516a99890a7a196ae84598225a9191f262898aa93f0d62745089f09f850a7a3244ea3e5d84a93d51c4fd6b09968c51ccd0a38912828f99730e5dcb594619a5c99304493f27aa9a422424f4c11530aea7a334908b90f65c51f5cc51c51ace1531534f453326484bb9732f65bc4c9292ce5b83ab0627e5ccb1aae19225a4f89eaae28d130c1a821e4909770ee47c5853f19a44c9292926216ecba4612128ccf9832c64744fd3157d09)
(br 144
(k 9 35 0x30421489a5223ca8a562ecc096d22a574b88afa9a71cd9895a82324b597f15954cc388f2de554918650b952c9e8a98831264f43288f20e4d80a35c53311661c42955534b9887123504b09152ba26c9e94b252a78478929822d4564b90b959c57d7d2c24b453dab12964cb7818a5c896a4a4a5714cc91a2606c967322525750c5192aa86c8d6424314972e4948851091944ad2d22a4f4c4a7e4f81b2534a494b10e1d4518c3a9e16a89899ae6314649725749f27a1762e44b85c98a2d4959832b23cc5b8cb54ca50b897633c1768486912e948b518a3b8ac8c53341b25c8244b90da5748aa9e2d42e4871624f43e85f16e2e28f89692527a3648499a1765289b0cd33c6595603da965c85ca9a0b52e4438cd192294658a312660d4f05348c27c62a920ea3689b2aa29626c95a5a1568385c8ab2aa5248f08497233452a8255c2ad3d0ee8e8176528c92b2192479152663cc66aa628c9586c8cf20e1d44193d1125244f95517617652884a9e5588998a2dc31489936066a5655a3a4a82e4af8cb31a57452a824b4a98c52d66945a879aae256839612464a459c1672e4629412da2952b25aac89f25244c4ad5f2de52d3312d12516a6687525248c4391330a26d71125296504bb01465dab29989b246335770aea828f889aaa2264b48f9712c22ac94a121b22b228c3c89119e5c8f31822d46691f1554ad3f013628d3f2e4ab95f11661c4a94b18aaa913067973554ab1421725a8b715532c9496d1824cc4accd53c5044cc3c972a48295130b74ac2ad4f2a2554659611615243048f474304b68a313e29c5b8c511e5845d87911226c6c9692ba494aa92911d5043054945481)
(k 8 23 0x2ce554a79491221623644a5531423045c88316128d3112d29430493109252658949921822e4678a53cc33c658c9322594968c1172998988691462953d05ca122aaac97515d5243b93d48c48c9698a0ab304628a88a997d32227e74973292325310cd4f42449d454cf826266899454870ab2942ac3689d2d23652d0a3a2a6a92912d14f304a09492da5543a44b4b9192988ab13a5545599e324928651822d49989d18a588af84946d2c48a8459d2ba85352d27e1d4648c513a504ba9552da2b258ace29e19e61c4189d1569f90e14d2e4929752921fc4296912221c968b718a2d4a513316226cb188d13a324b68752ea524aa8e914f4fd5127a4f8558cd1aa3244ccb90cd3a51d0968bb2fa5cc9995625a1b25589d2aaa984c84599e1e416a559d2284448669b213e6089d1922a66282ac912ed150cf21c3641e52d29433d1d091354954ac47913))))
(br 98
(br 137
(br 129
(k 8 23 0x29a4e49095e12a2e21b45a93e2e24ca5a41453caf95e564828811622845293e2e42e5670a6355332ae12a4b52f12d47452d250a78aca664bc90a7225ab195523a264ab8d94f41b44149f11626cab92e09ca0aa794d2ae474409212aa0bc4b854496a9e5546c97249400c3549329a4d84a93325a4e8c2ab61321d48284d93a25d3d2cc1724f89b12a55c468430de4e48289915725c5281b0528ea19c508950e22144885aade1bd83041a9e2045709f12e4e49098f23a494ab94b2de4cc1996b0c63f8ab8d51acc70af89b162294b196927222c9f5cc12f0e625a5547b2e4154c753c928638b934e4489cae61424984f8c74f424cd512f46ccf)
(k 9 31 0x5045549696353c1854b54f23e1fc4e5552a2a78390fe47ca889689e3a4b689154c8289689690558d4d11d20430647ca8a9ea08a98a98892e2a7af66395b0c748c9281534b48093620c5bd4f246136598570d6494c755c252554809bb09b55c4891f12d2e2a792531cada962f69781a4b914a32c2dc890e699853d392a252c8f8b524a2845302e52d0da1c4c49794e48f94b12253c50422441880ade3540d887080ace3f8a8a3a15c358cf1574cc2dc9cada9682256747c1128e93952c4b52331c26663a0a3284184192313730e6387f4e4625572ee56c5c56f24a16a978ad9e647c64a7a2c6136224aa96d4e4bd9771514dcd688123a14ca093327a8d853c31d5326635479863a6e9696f0a993653d5707f14c9191f2f614a2851b1924bc95139266b984485a9530aa24499a72214aa84d83585c8fe4dc80ace53c498cf0834cc588224c73042995b4b44b53d2e64941fd2327caf82e54f12669cab93712554c26ea899e60c5451b2da48cb7971030acfa6e25cda96f2da5ac8e9733525a4a58c9544ac95306388712ec29532e65b45994b3522e51f0a6494a6aaa296534b78af1365e48e9571724dc4fa721425d429e8e98e62cbc96d10224c9b8a695e23aa884fa4a11d2e4b78a512a24d7314d46c494c94cc4e49b84398e654b88aaa3e564a88528b320c554c915552c999b217b09f4dc2784f91b12e3d8e929aaa9330b3aaa5b4a8881142214b895f20c65c9999952c328b69929481025c93e1124b98718733c4387f0439124a8204b926c5284489b2c42de4a499a9e554928a62de544a98c125255c9b96d2ea3282248e982b889b8933652d0a69292d655cc28b516654d3932a364365551396042a64dd39182254b106715e15e4f88532416a9b91b4742c4cd4f521))
(br 102
(k 9 27 0x1234e4a79592a6494a092d1362448b1d22c62bc236538970832bc4389919e4595908b53c1ec490b6a364849b29c4a8b111a2648e9970d653c998538f619c3f85889925c7987713639a560a71e64cd372c6272a9a7e256244388b114214e348995841a4468af16e4e84d853d2b1365b90214e2d4508b12722a64e48b32c2b29691d2e42544c84c89189f9224749694b0a14848d8751021043646522ca50872740968f92e10e3184b9721ac074329060fe244b789b9725ccc194b28e46c419361b223e48c50916144338cf0a532c4286590216a8e8e91721ac318a69062564d8a609948c2de19d3d25625c3686510a254908919d20dc2590614c5286b1361169b96e04b93253cc588d13a5b8d914a2446585b96a2853331c2bc9c89524c2e24d858c592d215cac84b4ac58d530ce12b29c830368cf12a8d9612b2a384c88d28e22c60893274a78b182ca6e5c44996f2c21d48295313a5785a8994745c88d8cf13f54c9286f09b27e46895962122ac86710a14e4585389927429cb529e318810468994ac5c92d31d03)
(br 142
(k 9 26 0x9688716eb38b527a0872d53914a48cc715e10a4b49f0a492209b31c951923543e887454254c11331ac2e648a5e16aa692ab294128e0f4248550c21a452c6b4b48f8a5a66296808c90ba12a7483322e52d2d235492843902428b20b2172a3b0a12a2bc6a84aa36608a8a924f41220e65792d3a49984aa8e54426657a7a5641d24f4b316e2d4c715927a438439aa8a92f4ac14e3a5372361d4a592d0b74bca688a853916678a884498241822ce92cc2468aa720733049c8cf0652bca695115129a5e51b4cc0c1225374f42149b85292a1f45787713e6482cc910872d4528b7182638a88a083aa664f96f23621c2e25aa5a16e4285999e16f0fc8d95e1412cc9b14a5ca4229631c5a82e4539772de55c2e55f544a68c120e2d4529792469085c8a72c24b44c8a51262bd330244b913c208b796a2566085ca5a4042e54f1614cd2f0c72428a84ac9514aa39250a794711641c4f4e40464d9872ee5442587312619c4589093e30446c6795e256638d629246c5a9832f231c308550d251c4d88b11b2bc484c9202242b78b78c74cc31d1524a2945d0a5354454a88730b25c4458712425846a8af4f503)
(br 82
(k 6 21 0x176908324730b91169b92b25e24c8f84aa5a3989b0b94fcd91221163289ba061220ea1cc5c9b247ca39732cc22c8293aa78770872046a82e86c90e6391b)
(br 141
(k 0 0 0x0)
(br 167
(k 9 27 0x206046a66b8ab24b42b2508b51123a49788b15425a99a7e08e4384f96212e2189f8ae0bb17c9312108b13f1a70a232966498b71620824a8a113f27c838909361ec4b4730d90bb624a6953073414a489b202ac84a8bb0ca0be4589f22448439845a0656c5d8aa2062be534b34ac27c6c8650bc2dc598671923065889f0b326c474dc9092333e4b473066324588b712652cc18cf04e3cc4d84dac241c3d854c49a4245839af659c4854906488920cb08b51221ec4d89eb124b5035bc13e8296910e164968891b229a3652b12d2cc284970553249d1690608e6284ac8971060e633c9f3069094b06d19e67cbda5612e59822d2116656c6086919427c678589265a86089084993e469b21269781c8484a14145d94d0fa3648088519252c4492d162192404609264bc748cf9512ce224249832fa594a58e94ad331051b22cc4b8ae22a27e36691839ae215c5994b26e9092f121624998d91641b25993a9485fc9f2c63044295912e3544192b28e4e44e821c9712927c2664f9b213625ce9087274ad8bf92b0d22dcb396327256d2d02446096f27c2c86310a2dc4b97b30647d21154525475341023a9591aa36890a9624281890a5e07d0d92cc489b3136674b88c9484ad86d28e242408969d20eaa894b25e0ea81ada18e3a57d0c71664cc818229d2b289189590e242a892f090ab22644889d3025d4b194124655c969665cc21ca9af22a224695a7e10e5c5651235bc08290a3e51c4bc31c4f89e8184b52b091ae2504a39295449083da6e2429789f92140ce9087094a5626d2126e47c2052f15140c3049928e2eaaa2aa19e9f95b10e2bc368432ca40c25d2d2c4b9)
(k 8 24 0x4f95f4a4b189baa255c4a53f08760c524e91211b45884cd752cc978429210da36474a3e51c40a560a68182dd2125653481ac210e2a25542f8cf16e9089092e13e3691f10a1cc5a89925e242409031624484f83fa5651c4ad5110240c9b12112b1ed0705455f19e5fca0840a6e4bca688716247d2115113e4dd0312b554a38f302894d4ccad94728247c918f325e242678871122c46a8b5244484439291e64bca39573652504c8d923e2dc928855542497529230481aca1aa27e26c81106102978b31d2136588592425352d)))))))
(br 91
(br 104
(br 128
(k 6 16 0x11325a4e496a9e57d292824544541f4c15b4324c4a3a16a4e4578c71025055914f2ba4d88e899a5e23440a9225aa98b392d51c4748a92d4ac22a8ea3e16a474a5)
(br 88
(k 7 17 0x2425944991b27a1aa485130754c440830a5a25aa388d8b926c7a92125647cad963266a79132b2414b28d52629484acaf09b25c358932663242044d9461463fa2a2265284d8af069136454f50ea4ac5296a16724c5289908b41451849049a72329150571d4958409362e4cd)
(k 9 27 0x82a26192af88999a564bb89b88299a4084f8a112c334370bd8b34dd4f14f5bc474648852ca564a781320a68c4189f262578968af54c3344a88e95e1943046111d2d41f5590594c4828b32ac4e4d50409ea1ea8488491a414998a308989716a4ac6b29e28e6383fa0a4cc4256310928c8912b1132d45c8d5102234851161126489906a89f0c21a48910a1eca99210fa13e5aa5a13912b0ea5a89f192424890b54b4828992bc21250ada4c44bc22484a2627c2248988313e2263595e2aa19857a624ac2aa90835a265c849a0a60a5221248429e8994b2a64dc3493310a5243c89b99a252a382faaa0b30e5091920ca8e9260b31948b066a72272908a51722cc8d8c95041e68983c926518898c119a4745c90915631c458d627a4848981d4f54e418c51a121824c9492663245c85aa3a4486686b24295814c4b0de59c318471721dc3587b1460528f63b8b90cd18c4e46714f3cc2d51d18e54d1307d2cc44c24c4b42412d2b65c0f2ba9b710a3345183fa121643cda109b9e69092b1133240fe8995b29658c595a1079224bb866a9e5547508d9e6828668b912a2251d06387b4245192b112c5b128f8484670932640ce498510c61ec5716626c2543395654c4ac692547a8851324c49c9090661042547f2421366692320c26c8e93319a48cc707f10a2844b17d4a42468e8550c226c3f9460931323287f0a34a49f019c9916a6692913e4acb1820ca32244d9021466a84f86692620d0516715e51c19cadaee22c60c919572662ac4c9063469887f13e2ae9589b1ac46c9084918e3542651d12a126849921231267a8b32a64cc2498b2da53c474b50fa1ea94857ad258c9890504126c4087907d15e4c8498b192b0ae4c8b79061dc328c7102137264a78552424d85a8f26688d898a0a8489099226e4cc24c5791214c6481091b4c44c43b05317b24c66921266324cba3e1129586f11d266418908cd48c951d515)))
(br 99
(k 9 29 0xeb27a42492841982136508691560a14cc6b0a12d4292909ea2642144d8f528c4f4278230d652c4f93711628d131d211210654c8344c112528464143184a95614a518371d23250908312c958448f21092249591b2e422c08d090d25444a9412463a495a9e182a581e4894cc2e44a90a2d41724489c92b29618c4587b1467a8b514a9080e86320a574a59890962044292116a2945c8ab33444c518d62cd1f08905092a3a875a3a1069090526609908326c7533411246c4192d4cc319091ac3246a9592924244f95d0464c450946067284285092cc6084a84a9060ce30521146334f545412a48ceb11647c9c8630951d248cb311f28c2926499a25a4d89c83a54d4ccb90b33d420a9992d3368985251f1364949693d1d6aa8598e913252c9694917226c59cc910928c8a8672364cc918eb4a447c528b929651c8d95f1132367589e94f0b2998cd1d219a2544946b27228c2253d0ee2844d99226657ca3848c7b11644d4f2123a49f082a6647c91a2a14747c929eaae89e845a462f6252cb95144c3251f22a4cc5589689b3a44faa61720b31444c95327a4a43a88b09548ceb1d226c558f54ac9d05504cc67285750f210c54d1f26e46cb189f09f48c6a88b13327415441936112318a3133294968468324832542588b0d6414518790a126c4089d0319ea4492d12d2466a84a9d615f146a094a848909332d42d44a8850862ac41899a2a18c5188b0b1aba54caf88b1364dc40a1241496a6227a58c4d8b53a414a84a3a5d8988428a529253cb795728e132a89952824c444c4a96a0f61ac9d12b5949484cd13414aa9d61120f24ac1545292a1aceb1d228ca8a5a20c2b23a489aa64d84c49994a9b82d460852ab2998a31d21d68997b1068e82665a89d0aa4a8430d64e43190526e28c41a2a47d01)
(br 144
(k 8 24 0x4d88521217c3b91d1762123482248b5448f9330ca15d4a45394d2924ac9797526646c8e8fa2524f84585723a29c2f87723e0ec249534544548d84a892759250a72e422c212448409ea252758448ee1ea4193e162598454539023e827c8910224c8512922a47c1685f1621f48d09b87910a498eb15e1d4328ae1121a48a92b1ea4b82ed370bb137204f511f424648eb2542048aa3a0eb29c2ec14eb394d4f49991f1924a88e8951f4254499021624688989525c47c3d53741429c758ee8d87588d24a4748994f12e214598f523e5c98220a3247a82d12a1762b88108f92a8d94211f0fa408652564a49c8af2d45283a48d0c109b46c2b8e92548f87112e1264087f14a2d40ae458a72c45c99a13746c4197b2e61fc4691615e9592f23e4cc5087a9332125984594e1163e86b0812721accd304224b916a1727489514a26cab)
(k 9 30 0x2ae0ce2661294e45582593e5cd5309319cc10b125c4e48b129404eb0a72e45183acd50ca2843049d14e4dc9191f2a22e4850a9a722c44e5133d444c978b92024d89987914626c918e912a2648fa2a2724551d12d29451ca793e4f417626c9f2c42cd672b215c5647710255c8d88d88d88911b325332b2192a984e8d228e2ec9b2ae2cc95153166458a3a4612e299d617615cab88b236578a8ac21769b83ac4189713e2cc9e9822bcb08651368e8ab14a25a2542d42665893a28e4b8570ee2342cca71292724cca11331ec304890b148c2545307911b2d258c9c93d4a4af86322c1165886092a649d620c2c4a51562021d660a3a25255cb89670c647c9b95f0eb474258ab106359aa18217b454b11634f459d57132564a58b515e2ac4d8b30d516275929272136359ea0b33ac8da5e22a7488d89189ba661ac2a26489914e759592541f5610a754c8f85396212a298a38b529e55c9793726c26c4c8af266136589e612a29c359060754cc538c10d61fcab3342247996328e54c299231062cc8d88523e0f352cab8e925e2944293123a46c968810c129c7919a2462ccab92f23647c7988119a5897295829cc11391aa20c8e89f2c60dc40894a263481a4c147c2522a629d1f304ab8fa2ae8a82e258caaaa6609d626c5284e972414748792a228d09))))
(br 168
(br 56
(br 144
(k 9 34 0x1720ea849a132a4b49792b15eaa92526654c15f2e52b56455484ada18e4689f90626e899b23d431c55a3e4f48289122a254454a112b0f529e55caf83d5595d4be9614cc8a9230e64149e8a7aaa10553cb31362aa4f51313f14f3365ca122aa4bc9f93d16221291ade166142958a26784fcd92824cc308791022444a92522a4f48288d10e758930899626584f853c9681f9d6164bb84fa4a5c88b0c72849e8639ea24c750a215633c2b27a9091d65bc40a4a4f42e57d0639eab692d0b91d6aa8c683d1145d0cf1b21e49507a99e8a84f4ab1b24684f8a132c33cac92511f1d4508b32fa1227a8950a22c46596a5d8338af14644c1229b93e0ec9593309f3acb90c21b233cb51555f44247a8eb5b43ac871d42e42d27a4b4ac848c5a9092ea5c9330eb494899590750d41082d1ea1e49eb2a0b51464bc5088712e5c98d2da3d4308792665649e92d114d68172678ea3286c8792344987a8b515e8a84692a32c2d4510914157115502e9b2ac8ca96a5f4499130f55b4a093d12b4548292d11a7984ac4da4a1ea408f54ac3288516d634be91304a5bc7592d2e43b8af0a5a4a3648b0ce0d94948317b1d4a79230b92d42e49115940c5b5710912549e9051264545b4e9196424cd0b78b51361dc4594b19a5644a8930a26792d27a4551d)
(k 9 32 0x156334a117240c8091d1262bc1d46699e2643d4b10a11dc31c8f0912cc3d48e9963644944f8f325610a508b113227420e928c72d4495052fa2a6b690104ca12aa859a261722cc3652525a404508b140c1626685899e8a91d09fa124ac5a92d0b93ac8a8f510328c2e44289d0b93644c84396a63840c7a9151329599a2aa978818832028991d09599a21c4d94b23a44c5190322c2145c881a263ac9591d2cc3d4508cd32c4ac335032522cc5a9131d622465962e085d8a5a563342d52d23616a588cb0f515931d3f1132cc33d030590cd2c45d8b316a8a9010b919a4c91d6648112b18e414509031666a8284af11e2e4639921721144acb515e2cc2c88ea5e414519130b33a413e5a9424b44145992d1564bc9e901142a986a9160314fc848f5226474cb1050d52d4598a32264085d4b90b93acac93d04e9594fc5c99e44c829b211b4ac4e4b9324668f522646c99972234b29750f50c45593925a454ac93d20a404438610592443ac990ba8ea414d90a793a4044f92b10e3a49e8992b218448879284454c90ab3541726c8b311444c598811945549293d1ea35452c811d25a82d4cf1b222a4c86c93a26e0a2959332de55848946324cd31c154668a118e3ac9b93925a51c3ad3d0ab08d0625c8eb2665d4408cd364ac863a0a24c8085b4cd2364e49193f08a1e44491d09d425150b935433caf0578ca64a06b886384485da12264eb12b3644541d50924431c9b0a10ab424f50cb2c41ccaf0959ea1ea9999e266236a9a2647415e5589998e44ca98cb0fe2567a8a31224744999a23e4cc9192f2b247423a5ccb188509260cd49012aa4bcbb2ca48cb69991025652b1262cc8293d25a284589aa1d64549f8931463068488f19a44cc90cd25a4f44f955202224598d52263ac8e8474cd2bc588c940c95))
(br 70
(br 99
(k 9 28 0x2042c9b24943b88f084956484a10cd25420c6b0d921c3c86c87f212494ac87729e52c9f9552441063a86b20a32c308a124a998958418fe758759123540a11fc4088b12e18c598952ac3a8d50c22143c9ea1ea4f923121085414a58e92464cc3c8d94a413f4ac8324a1ac2da9594f40c6944b93f1128d94b0f24a46c4872660ce10e289ea2124f899843a52758509aa48c9d06f44c2651d1921131122644a94f12e4ac59a3e09f44c9d0eb1cca49151b2474c109d10e3d4ac8672522442264e9d61cc23ca104793a8f89909d1ec4b8555030271d47595910a5348e8f524a63ca49361d65997213f4241422aa9e366358909ea1064a8cb16623eb78d52b20cd264eb2263046491d0b32e42565584f10e44c4b8950ee3f8558872424ac8e8951b21e4338c92245704eac65dc3994b24a4a46c8224909472ad3310e1b28189f24644c4d91d192518908484759428488110941457491ade0aa4f88706b1024e94b1661ea4d8a31094742ea7ab0a214224790829d6488a587f2e4254829230f5424ba89b2424dc9994b10e0c49c85592247427c795642125091d17228827a64a126c8254c9354bb)
(k 9 31 0x4f44ac54cc952c7495920a3d48e82ac5799a176474474a73248b25e20a2962292f162334c111e0a10e621c9791b2ec168650ae4dc4b8992123d4668b111e3b82ed2b06c99a454608eb1265790923a3d44792a0eb3244ac7323a3d422ccd0ac9625585893a23c5c8620b952c9789514e2c4508f519a4085c85399a474829251ea4254904a992518224538a11564bceb1ea06252cb90bb28cd52260b912a22c488450c27585cb1a2144045792b14eac85c929156ae9820e6254451d22645884984a0b9304490c229e4290114e9f85c8b12742e48109ea7289915062164a489b23a3d42ed09146598598928928a14fc9193d0aa224ac89f9822529c88b11e7589522a4dc4e51310e3245591b23a334cb07a9250ce554ba9150f2958c91961b2564438c91ea192849761922c4771552442e51d0d92bc798408b90f21d4648f32921043797711e25c23caf2264744888e9961dc508cd30424c5d8f523a424948811222925582c9292847481625095e6487a8ee1423583acb11ea334cb0cb25c2c4a3033992474759590ca15e6693623619a588ab29c8b0758830fe2aa6c9725649e8650bb4144a8851264544389b14629c2445c9920953249ea122668e8509963cc898f527c2e412a284bb27a454eb0b92148f848a26182588f314e1848e89b1d23d48496690814e14e48443aaa5c8b114f214ac899364928a129a4548e82663197215623cb13342ac8b22611b4549995e1629e89512613e8088992e0792e44bd5527a534a489912a2bc2ad010912849288993a4744dd150af2c46698225e25c898af2c2454224b121226c53a0a0c12acd50d909f324a31131dc2e48e8d51d228c53d1327a4848a8b1136424b08a72cd03))
(br 77
(k 9 30 0x3547580cd5312f0f525225e92af653c8a8978d51eaa99661aa8383ad5332452d5d15322c418d99463ccb59734fc1228489f1624a4bb94f1d65cc799631163248a9075242b275a5a1228e89f8cf22a4b45a8c92548d85582885649f354928a725a2b25a87f05112d1d4d913a5c86aa924542c49523a1228d84f9921064746a9161aa3b84752d12a46c458a122a274810408c912a4f84e8255633545a86b18c3d98315d14c978430bb0f2598af13216613e6c89913a4a4b90d529c58c832360fe459d60d51e658ccf2b24f48a87f0ce1427591b11b27e2cc679622d4f54ac5645c8731566691302e96636429e2cca9913204328f51e64ac488850968baac8672e42e4af01ea598b12848d8a71061cccf2263b88992d1b2564499050ab0a650885093424a997327c26e2cccf22c2c454c9f3ac2ac7592a13e8e88984f9132bc5189588e875674bb0655c433cb910a29c3ac7f1091533ac951534bc4a47732454c2e4b120a4548e8a7075324578953345aa4214625e2e4754949c875a5646cd90ba0ce428991421924e94d20a454ac86c83f88f242494228a72c44388306f3243399a10296864a261d6458770aca8e5982e41029591b1164887720a2cc8a89d2c4d523a14e2c4af0ab254354930954f480a0612910a4e55916a2564a89d1b232451899090ab24246494927a28ccd05b441a56ac9492e426eaca96095424d507f1761ac67202146b78518a9a2a5dc66883202574a5a8e1023165c8ac9329682e55d242a784ac9e8791125bca993928e53c909b22846a8c910e5dca590114626e5ca0626e2de9689ca5255c9293d1464045aa2612a16aa587919a27484880a5a15f2ed212062e4558458b31322acc78234a4eb0b30eb19e959534fc52c2cd1531e4b44ad672ee5bc44d4f28e28c9ca3a2ba172949412962d4bb86b0c92ec5246327a4dc5dcd932622a364aea062ce4ad7319e19e8993f46cc7)
(br 129
(k 7 24 0x1090815541d49f0ab10e2e96318e5c9053649e93311e264808b10ee25413e5899222c4982aca72121cc7584e88f1325c89994620c4987705b52b13d454a993721251c7588725a204ab31c4a99a25e2e4559aa1332e4454c74742c5130b1a5651c8d92313e4743592f19221c8988f0485592ac3a91b13227451c918c7334a590925e25c31cab89f21c27d132e44988b0ee254cf)
(k 9 31 0x2b22c4b9939306194428f32c24dc3b91b15622c3d43c85c9492043ad2909f1ac8d82893a4bc1cc8d95926e4a48a8f313a4b43b8758732ec559626085c92e13e5082845c8771064bc4b8ea4c8c5855ac66785c85cab248c8d92d1e63643a8990ee13e4096a21c33cb08871d64548da3a0652e49291d1e622c3b9630ea214808bb14233cc9055915099254c11022c4428b916a6682ec9514e21c458cd1721226592a1dc439612521543287514223c2ecc90959d6539231e63646687a99e2e4b10cb25c0f27a87518232c5c96a16a2e51d05392a8487997123a20c5ca260bb2e43c8772ce3a48e8a11121766588312a324a30b117229c6c8891d62ec4195523a2b23ac4992905f1d624c4792923a458b50813343a8d90b6a565548e9412e4509821724386ca121022e4cf10923a659561073ac5d53713712c798799292668985c93310661c8397f1e66796b0ac82c9566096126e2d47487595f13725a2d5531625c9951e65ad2b0758b512aa99b21726484cc5d91512644cc1474454588b914e2ac5d8a31065246c9732d63248e9415bc252898899594cc9b91d52c4dc64a1219e3cc8711322a4752327d211aa13e0d65585584a899956759591161d66a88513a2d4a104896a8e82d4ab1922644307323a4384e91d13e4dcaba460732ac358c911648c4a88f3341226089d11d10e5a8c913327c9186b19a3181ccab12a2650909086b11e1bc3c89913e7589999a0ac8b24a4609564843987911227c75a5609d47c669ea3244b89509f06f4cc4e49e8950f27a8bb0734244882899a5086789f48c8309c96a8982245d91d4ccab84b26e1426791b3065cc918909060ea2f88f09f25cb18ac9d20ea6684293213e8985aa3e2462644f8a11ea57c298810d654c8990e2b244cd92e4c7)))))
(br 175
(br 70
(br 60
(k 9 25 0x29c8e9671722cc408eb254498911022e44f84f8d61fc3b88f304658589a213d40d1313931c2e48993d2722bc9d0459d62bcc9913364344638cb3d4326639031a28489589e88b3ac5c92915d64c2ec75a2a18e64c59cb09334551d0baa7a848528bb2128283cd3d23a8982ecc73d521028c8b2062e4c9102344454f50ba9766389494d64c4a5130bb3542ec9c8af57493474752ce2643f8630d62043b8d119627c5984092212a9f85d97231cc10f52264e8478a69721762c4608b911e344eb2266c829d2106331c6a9031a284baa1395344094927a2728e8648c12068a8cb11d31c32cf51a225618e9e9152524142c4f51a2908c082c533485130071723448993a2424a4b192f20a4f4639372266c88e8828b9484638d1425bf029982528eb2524e4388a3212116648528c726c4889d2ec4784796219253864cc11164743b9611362c4529660c122d590eb344644bc8a7a9a4dcb7961272474a395b2b234a529492e424445996133574909292123651309c98e32cf50b914a254608cb20a14e5991d0c1172414d10cb3d4475090b331c28d1559c1d1212062cc6595b28e31c9986aab24ac7a9151823cc8ea4a09b40c5c8d119631ccd)
(br 210
(k 9 34 0xb909ea564a45198e52c5291b29a32c4292504e9d62cc518e9162254189252b2ae846ceb30446d1d1395249b89e8b320a254af12b172614b094912a4949b89e90116255c8a8771224949b8933053f08a97628c4f8b312629c6a91b102294578851622e4f512b27a4549c9372366c9594ccb88411ea2e48d94929613a9f96f0a61dc4785593d11e1dc299531164d8f3146474528cb1d63246086c95e29c498b13341634fcb398e2e46695d14e52c6489515e8489f89114a5249b9251ea32ca795323a3344583590519a608b91628385792b0ee4fd2f22627a55415695a9a524428b311b304849130b312f2ac5c899a262266c8870cb4143d4a30f52c52915d2723650123a68818280a5652458864a7244c92899a3a26ea38d512b31c8d83393f2723ac579551162c4648c10b146c928d545426e2bd150eb3050917212b534b88871165bc3a89120224caa8eb2263244f93922a28c9789e9622e4d940c2a65549c937236204a48e92f22ac59ada2243ad5920a49429e44c649162b2aa8f312a5d4929820c91b4870b326cc085d94a1562cc610731d6414528ab32c4f51d0b13d43d4608852e40f529e508b92ec4598e0ea31c91063864aaa949052ea2948e8914243249e94e0a72bc638c11722c4cd04995e156668a3266224758a720e2c4494bb1291d664866a7e8a84990322a3cc649572ba26e6685c8cd4cc5752f0bb4142bc9ea9a1724cd3912b52c4250715546c2bc2bd33102266979093265f48388b236334a59d61923cd1336521)
(k 9 27 0x19a9ca5628ca78cd12a75875a2a256a388114f19a23cb0891272205330ee0af304b3139524334f50eb32c3351b12b2e49285d8cb19a8e894a1213f13a8a8c92363044a43f8ab42446ca5129364274b9163163364a488b27e4244e48aa363245299a1768e98e2662e49488113a29c7a8cb19246c668d92121dd2f2261562e41dccd08b31c5984e9821394bc930cd3d44bc4bcb942427c94a262123ac4d9131921b263a362264e50123a6883ad3928e6041b4ab95d1a21fcaa8d91023ad2b0eb27c6a8958eb31c31cb30eb294bb8758cd58c4e4b90af46c20a9ca1230246d130c127a928688c12028ea0602a658452aea49a66759150c90a1166a78a51d2578b9049a7a9f9250bb3d4538498af33429c5d91d22c2545d8cb19a27e334c91725886494d2aa604248e92c22e44accd18e1fc27a998b922a7591d116818538bb20e848aa8aa9823245d8954bc16295a360baaaa5e50930a57495884a7e26ea79331094f453c851852365e4d58b92123cccd14f162204648c71768a8358a51462ac538bb102414669153acd911d13e3cc7a9551024243052917215e6c91b24a89a42018c599d6b2a5656c14ab28c726623cbb94f15e9e95917544ca48950c746c9789c89999a8e868a1215d4cc84a4a13d3045c9092726a89790323644c83a0a089a66928d94842366388512629c58cb312a484578d52127aa9629e1a24fc5d8b329631c45a525ac4e49f90313e9e89ea4a1ea8a8f32c61ea2aa84a362a640c8dab64048e894a8e0365832accb8c74544f929166272334f50f520629e909724fc3646494e2941a2558c71623244f8b34f43d4bb05399a4bca5a3a15d53d470f5354808c185d8d62cc4c8609721066c8cd14e46c9f9d695854cb116658c5c95b2524748491b44d87)))
(br 77
(br 104
(k 8 28 0x8d8eb23a3f8589ea404498630ce12919c4489311546c9088d9625a85893a1264a90927e03aa0225666a060d6588d9252126c996308f126a991310604e5c88b2bc1fc8a90112a4fc811311d64745c909354334a50f328c12c8a96326222c3194b22620c9590e1dc455311ea3aca98890a62a8630ce20c364791264fc4289b95e07f4ac5792911558ca996a474a794b13144c4ad0113951c8493e0551b2564a793121255963296256808791162740531fd2b2124749894a2065c851d0346c1cd6f14718c4aca990628c9f98e2524ac4f88f2c64dc28d3122613a8491d06b2e43ac8d92b1fc4550110310aa389514a2126399212625e3c9051464744751322a2ee9b9ab08f26ec19211164acb30ab08f2cc1569b9b211690897a3a1fc6482a85895e4e89c9311b2a588e93131c2c479a3615e2cd130c94244a42c63ca5644c1d51b0f50aa908848ae9b2528898f3214424d52e4cf)
(br 99
(k 8 27 0x54c2ec1aaa9a2a829753064f44251d0d623a2eca315959c54c8aa422a6475250b92b253cb194720281a6e20cb994b067d39202cc88336e2e4b2843af6989733125f42e96d2aa5d4b299d1562e4b88aca02b1885122334484d928e6ac5d4558b3454106758cd2742629c86719a364a387f172a58a692510e5249c9212961b29e8892021d635879115474484b940c2ec9888308668c668eb1561aca39734fd2b1532622423d4a5b0624252cc923a33423a2187f2d44a44a53126e5c85594a1766a858d85296254b393f0fea388a8cd1ac2aceb05133d1b)
(k 9 32 0x2723552f22a0b127c20a9b8d910e2acd78a71371b5310f31aa7a8538b122c75a7e0b12125bc8099f3064bc3f95713a28d372a6364810d9254a38c92361b20813652924a5f44a8d50a98f34c43c976b19732c4a38cf1063cc9f0d52ccb88851611aa508990bb25433ca70c92bd150734dc4c4ab1250ca3554b15d1b22cc6788b2724e87584e4b13543f8f315e5a822a45a625cc529ab32e634a68f30d91d6b292f2ce52cc18ab28e2d51b05899e51c9491509d0ce318731e654c7591b3d42ec748812968e83ac9caca51c4894910a2725a84f9473544e9832ae2048d97295822a20cab96b2725d96714229439a5626e5c8ab16a64c2e55324a22ca78b1a3a15684893146838578a715666829d530cd15332452855a7a2d4b78b90ce565370b15ac678678579923349303acbb17266d9f0fa4a47aa562562e48308a99e2d4338b79b222c6491d3cc36429ccd5cc4a54b0849371726c86c99a21294a3627e2b253c758cd2724acd92529787a8b912a2943e95311e19c4593d0b93ac9b91d2cd21015e9e99e18c3b8d9236294518cd1162545a8b316f2e52113a3548e93125e405130a38fe084a5e5c87908a52c4c8a51062c4b189f0794ac8a9472366c86c93a44c2c53d1162543b91d13d22a6a88a8773242ac930930da23c5c89f2bc51c4993d0ee2c4b30b340503)))
(br 104
(k 9 32 0x3e8999463cc348852ae4bc4a5210f30731eccf12121c6c90309d4e454c1e4aca6640cb19130a624c979d614624c4aa3a16a274a512b133484a495325e56c94947121364ab95520613e35467a722144c88990e474b90791132748309093911251cc592b11c9b8f30fa21c8386305e14cbd8999d640c3b88319c3d49091323a658a99134240554cc5c94920e1dc731d626e819532964784e45a9964748a92b0f620c5ca3609d4cc838f310640c9789493328c4993723619c6788aac614684832a3a6485183cc55126274b133416a9093d11b274828952ce3344c8870ee54c6584e906284c70284930aa4ac50484a2a3cc4e8948a0a265c93e1f46688f0b528e274cb09f3648098225644ca5903236424484cb26e13a668a5192474678c722c2c62396709d24cc159c798cb29a27acb91d1cc5c9611974c4808674cc4f4668a36bc458b1afe1e6118b1b162825248e9392a62e50313d23cad81b92b55c84832c4a4b928c295211162841d89089613a3cc458d92064e41d96222a4ac528c71822d41b8b9142668588f512647a6e12b2e639a0e11527a40d6351c23a668b189d2c4638a324222c819551b2424eb0b12b6524988672564248e8830d68d8758b2a724c4658a516a3349b9090eb47495a5e1464ac8387321cab)
(k 9 26 0x3ac398f51322ed1b3ac3d8831164a83725e608a529605892a609025849489d2722d44a4cf17212c07354ca49391695d4b39ea2049ca6e609310009390f251c45889106609d627aac83ea525845284e99e0f23acb9079102274d91d213d3ac3ac9e8cf24a54c6323a58479a9662c9f0b11762d43990e0b13d44387d08333c5c92f2ac04b2ac8b1e651c998372c252c5a8b910233c438eb3344bc959332b24dc0b11ccc10ea2843387923621cf52524745189595610e678b50cb19e8989c8951134dc5a99a2e42961b29ba123cc958eb1ea5244dc75a2a1ea678504a58cd3043ca661428985d99618250465a3a4084753319262c3acd911332c54cb98a0a6e398b51721eaa997924a5353313344c3aca99294f425289b160e64e45888112a194c58490f2244a48893cc3acd93044745c92b52c67c519732961e5070958eb304c98cb1765543c8cf2de4a43ad3d07341c3398b296d582c51322c1d6a9b0e0948e644cb48a73565ac51a6e33d0910e4fa421332ac948631124244a87711e14c1ea50899122294848e606c94ab191524211d58d092ec1762585d8e65c858d373062569eb16096a589ca8e14a156259052ce4844aa3628e1562e49085c976998cd21213a8a88b236172479d607319aae866a5664cc19152a632ca394b0734844cd1b2d414c3190e6382269996a4e42ad2f22a364a994726e4acb688b0ab256668831460875d4c7192153324eb0ce11d4ac18e958873125bc8395329644ca399ab18254978b133d1b11b24a848cf91b26e284a58c71d6274438a313e44c475330a62c65890709f4acad9472e503))))
(br 182
(br 77
(br 149
(k 8 24 0x4e852c18d2d2e4988ab25e2549c91b16531c40c5895d14a52cc6881972669b20d65786c8b129c3acc916505c8ea9693910e5d822d2d35425aa599f0fe244d197b2d255c53d6319a2ca799732925343cd1b2ba3d4cf2420b113a9c8cd2b2272678589374b45388524226e334274c717633cd912d19a3d48d9322426491d4f42e4a788714231cc28d51ea1ea53d2129a4f4a48aeaa62748d9472629483454b19e324ac94f17640cbe92f1562bc9c9291aa47501075334ab0d21dc458990f220440c9f2c621c318f325215e4b4cf2020cf2bc9d1aa29c6481f4968af2acc188b12a29c678f325219e3354f13e3d43344f9d62628084e992354b1098aae2549498318e59c4e813e58a8e758af23a4dc2c54f2cc2741d5752424e49688b32646c678872c63068396b26e1d6ab89095e18e7a91d2ed15)
(k 9 30 0x12d1322c43c9b21942e49c8872743f8b099e1cca48a314f20454c8314e1664885889d1226a82e4cf4744a85799a29254c488a126235501094aa629c4c8cf3241fc668650e629c51c9c96114e2bca488323a5c8d512240464a060a3aa62425c9b23544e8c92ed2f11627c639150cf12d31c7a91d1153540f25344889d14b31d532e4648cd02e9592cd390bb1664b4a30cf24c4e42c45c53127a31c4a4b3454668b5a5e2aaab8338b352c126988b913a3352d14618e2cc978a30fe8e9a22725c4a99e619a27a8491d17222a5985ca522a6a786c94625234450891162ac85190915e4b4979595bc22cf34844848489320a2bc4e84e5312aa275151394f49689f1aa19a6494d40d37015e908b333d3704f99e20c3f9554a44e8aea5e55c19c8e98e1a26a897a0212225a80aa610613a2c5391224744fa06162354a30638cf1d44f8599e64743446aa025bc3f8832942c467921334344484b121240c6a8630ee254639928982acd10811a2a989b99e27a4dc8492f30a1f4968931062848e8cd51c1b25c89123a818819161dc28e40cb112629433883354504a492927a4749c81b2c69562746a855942a397329633c8985c94a69cc70b925a4846794e0d919c9887d1265bc6a92f2ed1b))
(br 129
(k 7 26 0x1562746c8e929213731d0923a2bc202a79632561ac3b8950fa294759471b24248e89f3242c4631211d68282845595e156758951712aa625131392c41d49d11d5242484999215631827515424425050b1364c114e364a394f29222c9989d1d65bc83838a6e42446d2125e1f4ab11e28e518a5126256244a71921620da6495e093162424ab30446c97a0a668575392e24dcac94913a2946a9650d9554b9)
(br 144
(k 9 23 0x3cc5ca6e27c5ecbb1373245ed0730261cae8798a98ba91d53c529769e8554bb4bc59c97a3619227a4bcbb4ac2ec94a9a0c1554639a320e4ac41d232e65ad3909355c5bc49a961553246692b1d22cc4892f1022e4a704a9762cc1d4d08c910512abc8a6a523cc4e51d2926089e92932c2aca50d13d45384a99a12a3045d8c91e64a4828af2c42ac8d98e998554cb0933042e4c714e0c710a25495a9e32419d3325e52c2e4a51027582c4a518e6689ba12176828848cd1e61e44089314e554588a53d51f0ab1391e6324b092b2bcac8771021fc4383a93e116538eb0c12ec2cccb0811d25749b8c914e28cba9551661e4b88bb47c122659ea1593d4aa9572465247489519a2cc6098e1562445789f14621c4a8e914e5851d4542ecaf1e62a6ac92a1564b8bc9821ac334831461165386303397675860a52182408aaa1226e2c2848cd32426e5785792a8986491e0753ac4190914a3cc899a229a4dc408f32e43b85c89c93314a5598e0fa2bc528d118e26e4a4b9146266b98f327cd9)
(k 9 31 0xc153c8293d22a4749c9610ee3ac528f52261762e4a78a505d93d4cc6492f29660caf1aa1ec2e4ab19a12a538810a728e8a8d90aa574ab252534648668ea25c4a9890d6214aa88a97652c528eb1aa27c8b085122404ae85d895122264588ea15c5389d22a294b305889d0ce668a70ee204c49292aa3545ca360992b28a91b1728e85d8b13d52b0a99824e43acf532c4dc7587d0ca55c8a92923a2041d4951aa2649c8b91d21e4518a742405f284ab1161dc4789f0bba663580fe8a93934e46cac8b0a1227a7595529e21c3a8e923a5584393e2663589520c47c4f50912a4744b89f1722443c94b0c66089e8e919a9184589d44c1d41d4eb226598b384890919a52c91913274a309d1565286485bd1f1ea5d4919b110946c959332ae4e47588513a244a594221c4e4a50c947446cb92ec27a27d0930a23c3b8a314a0ab22a4244a93320c4e8a32ba4145288111e1dccd17644cd931c4f44f52b0ab5341569c8874bca3949133139364b90a312b4e5230a6aca9489c89d35444d4b03a8cb296284cd162524608950cd294948d546c46c60a0a29eaa88988da7a0a54e52f2464a42ac5989d3545c56506ca72aa94b0b1166959d62265346c92b252808559991664ac339632a6534d89812ea0e22c4638a39661a53d2ae5642ac31c588f3334958d52b22cd331d6214a58793d48e8304829532ae4989d22628ca69550b358cba8cd18e52c3046395512a1cc8994b26e8d907246324a491d424d1))))
(br 149
(k 8 26 0x638a39b25586394a2243e863142274588ac9e61a26a90112127c26e8aa9e162678c909d29e578455472cc1cc6a89d2ec4fcb28732724846a91d15933cb9057a422d45c55524a1aca391b22a94809cb33549485d9b259c3289c9722c6d188118c458d118e09f96620cd39760bea588b0ee19818d470bc53d9318366cab8cd24219b31c6aa0646c2bc6b0bb1cc4fd730199763f9d61150b351c9b8c73444387999a0fe448631060e65d8af1212e41662c5291564bc578b919a27e638b9a9622aae894a424dccf048a726a84f4ab1acf5)
(k 9 30 0x1370b919e4bc2cc672ba20c51d1b1aa325092ee1762c4409012aa32424cd929e7585c53d5644dcaf11b112504ab89110233c5d92525e2bc4c8b13d42025991b0c72529e8b115e2724248d99e28e928c95241729494129224ab493927c33c494bb22c4249e92a17231c6487f2e23ac8d89513e49440a3a1b26685989ba361663a52944c4147a9593265dcb794d10627c7985995e4dc9319a5d4ac94d0fe25e6c913146324156979620ea6789c90655479b065a428e1cac6272a0859aae1572b25052f2c227cb18f329e534aaa7e09513a2d4648722bc2bc932e61cc7993f0af2c43ad4115344c2bc7994133d1b0a7a5e8080b91e53733d1d34454c8d9251aa36466827c598a313a55cb996a54ca793f21220cd12ba18d13931cae86f10222ca0a8e758849925642527a8cd1222ec798a32ba55cac94f12a494599628a831d0917244c418c92ba54c2ac4c91313d2bc4f56513d2823a8cd122162649054bc51ca9a9a2aa92855a3a1552d2574bb8a1192a393729e2cd1540c2c69f9151ea53cab94b0ee4dca4939102574458af0d633467895146475070b10af3240d2578f32ae6782d4af1625582d4b125440849966162668899592ae5045988ea365c8359762a6839031293069786a48497d20a62d3714a2ec6683397249475892a5e574a689b92f2726051b13f27a46cae9251e655d7713f20c4bd590af1621fc929950964a4678831923cd13137176839b219a2cc3251d1565d4ac8eb45521)))))))))
(br 128
(br 137
(br 114
(br 104
(k 8 25 0x588952124e44f44dd3b26a3983992236a97852a8a2725681e4b10b14d49d159204264ac95342c1fca904916212e2b8871360e42c47314650c40a520ae12a398990fe42c549820a34dc948691221f44188b2a6514408ad194252154999390c225c4688b21c2593929a50c468550c228d45126244ad1092a44e87511217c3e87309d26a4a44cc9f1265983d88113a529960fa2522c49ca6a0fa4d48128a2941029a8b15644d45296d152544c095928ab296a09e94549c9a92d0494a44a56927226e8489c94a4ccad0a5274308368ea28c294b3112304c7)
(k 9 37 0x126828950fe2449e8c522a25c909312a6ac882ad61f4c10931d4b289b8c50fe49cb10b31743785893614213658a6a1623149aa162866643593d10a1c44b9272161fc418c50ee1e4598598ba1bc9a89b4a424c314af19413e62862962414a90911161742bc932b41525790e2524e8674c4952214ac9020c11364f87d12221c4e88915e5a81fc9b25a42c4888592923e4b43e9824145683d95e274478931024c8a502644dd3526ca691f0991e4a192d13d25a858c111524449d092d207f26c068c111610e358234a450c529124ccad0ea1cc4145284ea6a598c503ca6a09926c27a525a98e0af1224c43b9530feac86087324c2e93515a1bc5486509996649cab86516a5888713a29440a5e26a264274a528c1322943f9051665445188b26a2521fc9795714a3dc8a93929628a9a92721c21c8d069154ad08d13e264408891261fca913515227c3a915262484448a50ca488528e609d212534468551221a4ad15223ca10132cc9434a4ad266166a689494612c2a85f0e61f442ca52ae1d40fe4c89f0be154858a30c21d49987314a8298e0a94a4c50564870b2604309614a4204890da2741b879175104b6871139284258550ea4c42b28594a14a2744b9891264e494a6a2c20c64485d0fe3e8a91350a623ca29225a8628a110524c27aac93b0925a8c70731744f86515a2a42a47d304cb))
(br 129
(k 9 33 0x2bca91a25f45555150431d3d4cca695d14d234608649454c4504b106091a8a857cc928a5546c9412ba4f44793916631c9b13b29a5cc9e98f2bab281366384e94a62ca293b15ea08c11262cc5155129a2c27b8b6ade1029ba5a28a5a8a28a294f162a099e121514485612724dca089da6231d5909b13727c2cea08cf1263044da5aa98588b335463ca992d19e57cb38fe152126304126a182091a648472bc2b4870ee093152649590ae2844c90625c2b49d0c12b229a6892d2622b4a08a914a59824c5693a4d8b505a93a5882c44699e26c64902192a985ec5a86891a598c112221cd50c61aa57c7f0b88992765343589b2de3549e931514588a8a7218c3f854a5a1926c9550d12d4a34bc25a978c929a19253c4f9590c62d4afa8a4542cc9693a33c514810b165c27297aa62726a97318e62817353d452ea2843a9152bd3330e5dc3acb18774dc285210f22424d992244314a50a32049c8649332a42ba9096218a2664e4baa2a6a88f0b597f27a554a594331261cb19aa5d4ca8af2fa0f2bb9371d22a4908752d41cc579211623a4b195d1224e48aac22c626cc396b29a56cb9a621854dd2d06d1022a49695916a2c49c8d50fe97856d750d626ca59330ae4ecd914525c26ca693d0ee584b30a289114258cad96612d2ba624812d44e47515a142648b10a92bc27658cb53544b54b33c19e204b50cf2a49b86911a27424cd529a2c49d84d91620c33cad04d952648eb0930e66caa604399e69c3c88120c2b8a90fe1d69997f0e626c5a8b331d350d50c5514314cf11e09935433c5928626c9683c9a21326296a1a25182965999e3144095208f33c8905193b2a44cd1518a224679310ae1ccc90184a94ccc186b13d2b2306968c929612c9b0ae33c264c50fe4c426d3531c13248433ca9136a292d18a5a4ac8164c9242344730cf24423cb31452d43c8892bc2cc318a92ce4bc2e8c92de31c53cc53051d)
(br 104
(br 144
(k 8 24 0x16e8e8ea5143588310e2149c8a304496a33c3b88b2da528ca16e23a5a8a34a41465b89211521255cbe96ea981a52928a2444a98216e252514651d621c488cf2344d852996252154a98679525cc4983a8521ac4d9920af4dc60ab228a4a48e83b10627c4d89710a2d4549660ae252252155351944a8a533a55cac8f32c41945aa1614a2c451449982a685888e8752721e4c395115e252a996a30e5985a8b132c2459d12930416aa98b14543054d1392b22347990929a4a48e846982a289484294a648e614a13ca5937332194ab91512221c5a8750a90a92945b83caf251433d590754a51d12954c1d41225999e4cc458b729a4a53508312a2245294d324c7)
(br 184
(k 9 29 0x2821352a4b315e13a58854a5218e5ba5a2d2c080f66ca6a57ca994f2ae6044caea0952c4a08da56425a94961574a88a88ea13226a2bc4d4b32a2968b70b7184594812d21b415e5689b2fa2dd291512344a44c992565451351921d4ac8969b23c86c8af2ae828415292764b44e88d0ea5acc109d182324aca9a13a4b44cd451054dc3a95926a62494a7a13216e2f2638731962cc60a5a0fa2dca91591542a53507d414264a50c12343a863aa216e40a3a0a931c46858846a8a2649d0b12043247312d5043049aa522523a836aca1525289a8399362a44388d364eb13d0d226cc084ea6a55ca69592a659434a4e840a6a2da36a5a1528f8b70a5a6a3c95109a8ae8ea564b79532ccd90af304f70a51822c4d50a529a53cb386571c9d87313a5ccb59573625844a8812da5442a45b89b0e62749d86313e22c6394b28654cac99215a3051f0a50d225eb28c123e6a86a8ad5d4041274b2a5ea6852a5a1575ec5694f2863dc3989f2b29b8a19b2a289d894a8a2bcab9752a250d5d1371d485a121454dca096d13a324ad85e51d4ec589050b728a4ecb4a6608f95a4dcc923a32c82881266354be9610c933c3e8b19622dc599794d4475572a610226e8e8b14b515)
(br 179
(br 106
(k 7 22 0x948519354cc4c86910e1b4274911f43489928225438891106514f710a2c68a88b08e96a2cccf0872b41452d48a93e2b44392f57c514c9135087454c7052a724681541dc9d9462cc458fa4544188d1922b44a96e1920fa294b72be2448aa122da27c638912862dcc10b10c12dd0b)
(k 9 27 0x5ba8a16a2c53519215a8483a91216a5185493215e828294b311a0fa2bc659921fc534c112a2c45a9150154c921c9c8649520a25a8289661e421d291390822bc4a9621b29b88d2a69a93a25a8e84c92214547458857a5a2866491f11d2cc21c8a95328a0f24e8ba92d1334e4a50b1325350b114a8584d4b314a5441c8890f23648498712a3248d09f15e12cc11cc4cc514949631d9574969894d44186d31655c365410710fe52865a16234244990b3414244949513128e82d52d33c2525a96209505aac22b4794d5151291292cd0909f196234858730fa17c238553242d49495d2ae414a088d2c23245888b15a1fc428969332948a8992a21e4b7204b727ca513a3643488513213a648ad21216a4386d12210e3f81fc6b2c42c4971e613e1623b89311a5442521e4772dc4bc8912a3248489a8a93ac1f44c89d1ac16a3b8a52b44894616212a1aca31cc2dcc104e49f1a72dc568892a25bc098731ac5495e2662dc2bca5162304488f313a54c3f88712e2f8274c907708111cb70b72944385b92615e2445287f146304ad04717c4b91616e1525ad451262949a89a86b26664897aa209eab879a8613e2bd6f0a315e13e5495d2724b44b8a52742dd530e62048308a95e1522f83b96a11c2d46b09f15e3d84192e2c47999e0932748291d11a4246485aa5213221cad09d5bc5289492e22a4f8849161a4192949522e614a2daa18252b42b55109120422c7f16a15228c8d20aa28c132c650a90b54a44b44e4a54d4294b70a55644e54d19229e58d1d153306ab8a1a6e25a19ea095729a25aa1a960fa50c1f4992ea0cd330b31cc1354b487266a889c89923a48827d3327226a5a89a9524dc599d60691b269cb69392b42cccf2ae3048e8b516e4ccc1a2a1163048e8c92b2574a89350ea33c32c872522d439a162662942a4b74140d215529424c7))
(br 154
(k 9 26 0x13b5841e421c0e4d514a5a8b14e43548b31216a2c84e53324e57cba9ee54c408af1274dc10248863a7220a4cd59544204a89891622bc8e89212213b2d5395142c69994b0fe1c4af818a8a94863a821bf2cc6915310227294a5a3225856d1391d5291791443d9750d56042c4790b124c355a111a2da528948872044a4bc8ad14adc89994b2721e4a289314ad48439391625d4529810f21495112234ea093d27431c2c432a5252c3d941302244ba8639412944e857a7216e4dc8d2a215d625050c704f8fe2d46519e6f44689d2a24e5452a41cc2cc2cc390ba1c4812a614c4384595e19e4a89b95a27233cc709d94a15e4395327431ca901c8c72946927a1268288d3644a44a4eb1ee1451ee438630ea3cc9d9b92f2534bd87b0ad4a4514a32c64f4a591f1454cc528d52745899209f2c656cbe8951aa4ec51857a8a504999925844087d12232cbc9390d0989102254a2af2364b50b515a5b84089134a5f4638ad2824f4a293731226e5149e8b5364b3048966828af9392c515)
(k 8 25 0xa312a828ac91a2b46a89d0af224b289e9591e45a8a096211a2c4b09521aa9c86a94528657d3b15915e2c43c89d2723ac4d93b5348486a85a98e8585b5414b457c214af1664b45884fa1649c4085b8af1d61cc4384929a20ca09052165188b1450fe8486d01ecb53549b0b11821a4b78810c61fc8294b25c166608499aa468a683e9aa5149d0b316237828a5a90e5344d9391822bc424752ca3545895a07d2dc5144918e1629d952949732d24ecaf8eb2725654527a1cc7b9631165742cc5b8851d62c4548652ca2d423e7b92f0b74249d8a7a86212d48731363ad454a44bcf305ed094bc5ed3910e57c7989516222cb18f72865757d097992264c49395444f50b11f50428a8fa962c62c47992f2de604ba88b2760ca2867994b1d621c3985f276b29b30b2a8a4bcc08a52ea52c9d8a7a82b68949a91572dd0b0b72ae15a85a9a2dab58a294d5452d20a27641496a2aa991d)))))
(br 144
(br 99
(k 8 25 0x266549592c22242a43f86b0ae22c9989c8d909733c1666795222c3646529535083166348364a55f4174c90a910e51862b0614a4e494a9a2ce19226d3511622a628851832a45548914a5b854cb714b2a4999772de4f44d92742c224ba891087294679330a2a6a5996a0eb2dc314a112a244c1065aa65c4acaae9996b0e626c519592961529b95714f294b885711614aa68951571ac2887504d90a10e5494d3143256f0a9244224488cb30453ca593326e27c5b9292d413553ca916a678548b396f33c408c12cd1d)
(br 100
(k 8 29 0xa153cb984726211a9e8b70825843295e27642c9eaae57c9a8672621acb72f65cc3992729653c4ed6f26c6091f0650d6224858671022849322c085514ba8873125c4c5073284b086b2121e45c4b10a130426e4291210a4085891e4f8608b11163b810a27cb74dc478810e6284950399160a65099610a20c6589314218ca988f0ee254cf1090792bc4d8cf07a1dc2b89510a528528c50c1284d903b8b126c3184f0761292dceb0af27c474578ae23c26c871372942c47328c5b46d4988d90af23cce97310221c23d3b0d4d09890b09454d44913726aaa81961f4554d529081174154aa93d2e64c4ab97514a3647990a09223c4a832a8a33c948930409371ee2bc6511e428b9aea27a98a3a304a9)
(br 108
(k 6 27 0x2a4248532b21c44d84aa6e664b98a12fa144c78630ba4f43b9612a623c408408952d4294498b511625c4a93d2cc34a6a42c518c1)
(k 9 26 0x1d227c3f9365644a84a49b2c4388eb20426c910812843a4a516a30e578514af10e2cc528e60555392cc9b2a621c3f83a0ec2bc2042e9525343c8b516261c1e8ca136204248a91620ec2bc548ca4cd7306513b252102294a6a8a1244683a95e102514468a526c4a4b11ee4f8a62a62c49c94d0c2514748950fe2d426ca1045a524f8949660ca5783c94a14a1d96e06512a4f85493618452975272244204549d21523c80f96623a10294ade0951744e4a94dd850749162844884f0c612a588b315c1621624fa762cc4981ccb13cc15e18a2bc8b1553acb708a1b422c9309f18c3b88f09316e314b30a68ee13ea79420892dca903ac2360cb69850d223cb10932d5290468c5112578318950ae3a88f0ee2a22dcac96608f2cc4b0b31742cc4796a2d654a3a608a305994a2a424454caf93315f1b49e9629a84494221452c65c968e66282055f10e2a69d96a2a62a29a94d42c23a4ec8f3045342486d29e2144b8690c61661f8408932a4478a31424f424c549821265a85a90e425450811551555c4b106308b2c4a187f12e3981ccb11956f0c508518a204a118510223c448692aa5882669a87f18a2147d1124f4a28c12a41622a8851d2194a310e08128c498e9272304398b32d45f440a12949960b1252474ba9512123a4162949525144293615226cb08b12bc3143b1290e65443b8492245082c45298a58485858a522148107915e798948af0e63589484f95e3d8174489612044a47323a4e4578a51625a84b8ae14a2c43d88123c29483021d45314c596f2624e4be8a127a1cc4484f9712c42a51d29a08f2d454a521a4cb08108112d2a21ec4a97523a4d95212a23c7909b2142953d0a94a4b391f076252848b50712bc14a3b91d1624f47317112a5142a5292b25348e8b527a2082453514218c6289527a4a4572cccf))))
(br 99
(br 154
(k 9 30 0x3ac3f90256992354a985f0ae1fc3c8a1274830a926635467a7210621c7d16e22a25c9483e96e35853cc92f2624b194d2524e4a890b2964589991528c4d87314a11625c4a83b952282b09662a25743587f2c62dc599432961e49c8548fa1cce906589b166294ad1392dc54afe0a91d2408274ad1894a4c093929aa78748e22c226c3a8fa1cc2a4690b72cc2a4a54b422a4e54f2964c4a194d1054cc91053c810d2968b32ba604a89451224e4398a119207553d152626c823aa79522b29989d2ba1366c9512e60a65091509b1165b8b33140d6438cf16e3549489b2d4314272664545452a5052c21a74b43c8732ba3a4c49152a222cac90210e2883f0a50a521c6c8828d61b28595a0438d969c8295a1f4489791d41fc21d0b34e1d46305494a0d656a662b627cbb9310ad58cac95527a64cb09894a432c3f89b14a5a8ad8ada66598299a51422d49e89b105294b7099a526a88a89b14f13e2a43192936e26c3990e64a4e25a364349530e6324a29971522945647f1d224428d1517b2cca688b07f19275a6e22a5746c94526e54ca6854a5a25c2b5390fe1063e8911960ad1d632c4e90e408c5266272644a514f2525142b5a72aa5347591526e0a54b5530a54e48b1731cc244d50a50c625cbf8e9272354b5061091364b307116642c628652e63245487d14a6783c89d15218c3598516a2b41dcb32dd1f)
(br 174
(k 8 21 0xea0c115a4f8970d6c189cb321e43e88b14626cb703958416e26ca15b4214e91452a52912217f4a45a9330bfa525b96532a266c18651223a48a9512ae50c81035835a5215a458d510920cb709b42c3544b13726659c9f0b71d25446c9390de1d4c51962165184d86aa125446c8a92ccac8910e6a081e4b72822cc4e87514616e748911b216e4cc810d54544a51f1412a61dc9e89b2a5051270a92b254d05048a4e414285312b65dc548cb2ce47d410d55356b12914f63c398951225f4b59512862d48a87526247c8290b33c4f42756529e56902252358b294f3642c85491213624e56889116348510ea102ac94d0813543549108125420422cd529a4e41c8eb04326c102419525d4a108310a628948d52ca53c9c8d95f4204318a929a414a31292d487)
(k 9 33 0x2a40c6ac9712c255c294758732daa0a6650cc4951151182bb8a08a8a7220aab899a9e2942d88299656c4388b60c545090a1884a9ea298f2ee224c496117b312aa84fa3a1cd290d517d4e4acb3628a129514cb2aa2dc829892fe55ca59512b621c4591f42c4245488516a364ba9572a2b296b12953463c529610cf0a947d410fe1bc282a796e2e22daa0a6616ea6855d6b54431e999892a25dcb596514d146a587342c664e28b088363cb58b0a8a65421d4f2de0d614a65a1612aa68cf50c30453d5516a6a4c28ad0e621c62a52968a085292928c349051223ac4a4a096111d2cabd8a319227ca90e61fca884598a9b8a091f2de33cb99972b653c1f53327229e2d4c51515644756d4542ca0e6a185154f4e49b98929a948a514129a2d4399772d261ca189b2aa9897514f272294ba90b2ee5bd3d1315445355729628242c848d90a616c3893913ea094a2d443863d6733e5494b0a532c3982a4a53149e9432a226c2942dc5988331a63c65c7f59c65d432623429e9512daab86593d1415456b0b761c59c67aee14518a94ade14a1025a8b396e254368a918f20c598a6a3e5aca8aca282254504b713e2d43e84d94a1cc6585baca5aca696f53c22d374b40a94a54f02192d27ac186f13e25cac94d152254b719221c529772b652cab95109959c9887f3ac28aa889ca528282a91f18a61cb793928a304b29591920ad5446089f19233d311aa2d4b6a2aa9927)))
(br 68
(k 0 0 0x0)
(br 154
(br 89
(k 7 23 0x11a23ca297d0761244f8a52724a42045a92f2f22349693925225a69c8e9392a46c8409371ee528948762bccf244528610da254a988b0fa1a47593312625c948d915c0ee678410da5c4348951cc276548154a91dc5694d2724e85353909d54c4792909133c4d9372c44dc7b89d31433c4d8d9115244518b50e6274a111515126654a7a16a26cbc8cf3541dc408e92a24b44b8a927a26cb7)
(k 9 28 0x1d4931062844888112e26e6287713654c5646c9752fa3ac7489b2d426cb713a0bba2a4e9270eb4cc534c50692c42d96514522c7b8a110e1b4398a532414a3b8b711526ca30791924782d4469331222949c98a25a9493d12916a5cc9e94d1d6588968b11163dc418eb54c2c56114616a5684095132c2d433d2915412a5a89b9332c4790b11422b44591e18a10258858af220caf8f72ea5449b93d15e2d49d09996a5b8568759432662dc490d25cc9b8732762c23e95e10e50ca58c6164a693a0ca12a514479d61cd510a30e45444d13606b2bcc50e213a4084e91a2a23c85699e284528b13249f0cf09f0cf24c811e6284948951fcaf93d2ea544a289f1263cc298ad116478678f61732624f4b887b24e3ac999051166594a0a54cc3d93a1264384f8ad23e3cca984d1620ad3125ac979d6498871ee33cc906d28a4e4468f316227c5085f0d241443933116274948eb25c4cc478eb25a5784a4a888727c8312d1ee49c9b049a8a2664e96e2a216a9689d24e22c758b74dc1024d88f8af4a426613ea2b4e414ae95153c54c829752ba42c5a8911ee6783a49f23a47c679895cc24c758f715e9b98a0f72664ecc91674dc4589b0c61dca98810812d4d912908b294369052764cc5b89b2ba4b49c87d0fe2c45a89128ca902d44d8831e44a93e0732d4590b522a6780f65a9ee1044188d4a42dc498cf22a16a4d9290da20c6709f314c39630b70c54e49d026c7927c5b933122568298b722c2744e49489b2dc569461a427c8a8b102a929146a296e1e4308a5324d5))
(k 8 26 0xc193914525e499522dc4796316a574ada7a27a1794b28216e9685499e212514ac92d282a88679b231425e9684bceb2ee4eca098a25c4587316a364b7896aae4d95f13d3dc3142d46295f1025bd2f3544f4a0a2a0412a42b882aa21aa5ba6247c20a4c43795954433d2922a4b44bc2a52d14d152849612965dc8aada25a304a697522a8f85496a3541246a89d102294b70a529a7b88aabe0a8a5e2a4cf25a5dc7595f16a4d8a88811524144e9b23b8548979362746588b1413aca895f08f0e225c4e8c1244424a50993645a85a9aa2dcad))))))))
(br 142
(br 129
(br 149
(k 9 24 0xa893214a6281225999e314a929a242c48bead2067966b398725e53c5388706299e3286f31ec585a8ab58413e628a726a3985a862855ace4bc4394f2be39ab212127c3a96325a2147b8990a91744a83a96a2beb486294a21c559021660d2538f219e568891752c6132969210c5154294524991e43148a9992442d4b192d2244b4314790a519c41855966b48558c55442244c86f14a568ac8914d41fd510feb39872fe53c9a95728e0cc1fc951470bc585330993142245587d33c544d49671e45ac678b613221c8314714a2049684ca6610c3c9665498e05299ea29350de1e4b58b318a578468acac231cbe8b514e51c2a8a90722543784c98a6089084c8af26653c7b83f93ea286b135454448ba8510fa5649089931c1025391515a15a428c215e2b8344af242398398c715a528549151b431c908a70ae1cc628af22a3c8514ad14e1e4548630fa678c1324564638991165a422a2646b26c2b5510a89666284d8ab2a21365284b34263c2e86f2d62044a88311627c890ad324286a8895304d5)
(k 9 26 0x47857c8f2a2104a286b26a0f26289f08116a2245694f3dd611461664d4584a931c5349695112a4f4ab0b5294584548c52bc18e5585989f57c609590c1544304730c12bc9aaea0af53cb08813242d41822d52103aa7a6894114a16a4a8872ac30467ade27a16a68891514305472ae1561fca288d29c4f49b12d3145144f90216f64ca304aa8e2a29e9210c116aac8558d22fa9a86f0a31412ac8116713e52c518c55ac1ac8713d33c59c2245f0ea1e46294a266c985685690e2a4a595916a23c184a30a3294156ba92d4d4628661474b44d93366cab98e26a204c39310e658ca88548a32ce638c1282424c950c1222665a88128a58c6331229428c438fe26c9a9491515a4545411922cc8a8c52126a88b0a9224478a912e11ab6895091544c117d26c538871461525a89694a19414a5a9aa1665fcb088933c4b45f4c150c14e5aa8a11a33caf1512da1ac4488713e4847b94315e59c6f0cf0cf515350519a2408548af8b7a9250cb3a8a2c27b8890a53546099209f1525a4a38571321ccb69570abaa25b49a94e3045a8b3584485430f2354a798a9d833cb51ee1e42ac2accf2c23dc3c95219e84826d2d0d1152ba8ad2425a484989122518424d123433c2aca94d43442357b1ee6449a8950e6a882cc585512445494329e24c249210ca1e44b4b535661cc502d47bac21329698a4f48486294a2b44388929c14a264a899e29c4d88d0f2156548c51665780964b4751aa0c656442aa2558ad1661545486f0ee254538c53042a215e2a543242314c89692b215ea4a8a55498810221ca72a4518ad0a321426cd115e225610ae15e398c13252f))
(br 144
(br 99
(k 9 28 0x4dc2ac4245855160c67884a522c2a592d2de5c44b93126a25a6545595531a514b697d026cacb6a2ed370c91ac98aea112848a4aa2345771554f4c382a45290925a25d831964d45b97155d430a5a4e5d54f2eea19371432ac4dd3d34e2a28294926a4c4968205833accf97130e12728ccb873176c989b8fe286b785da96b58418a194f1164c48284b2acc129a0bb0bb26d431431e4df9a921209b5d4b7143124a68a1aae61ca888b29653d5f09b946c58b78399d667cc598359c4243c8c525a22cb396f19e544608b72cc1665489b2ae5449395f3223045a88929e106558873461ac2922e9291d22144883cab214a198c10a91bd430832d63f8a183145aa861163387b1660cd832ae65c3587f0922148113e19714f564afa8624e598438de2be9b8a1aae16657da714c2eca886795264864ca192965c648c116b1fcd58e617614cb74ac2a40c98aa1d49b5d457c3a8f22fae38a32124b4a8835ace256d98b71962ee5445b9352ad4333e62c252c1a4e0e660a16068905564289224d4598750de5e43c86096e2ec2acb51024a44a4c51750851e4154890b2528b097524e4f4a58a52be55c5dd3120a124a88c12a4294348599826649687d25255c408c51123982a4b73a4294204a93241ac5d8ba9524144b94d1a2314598548c929459d2d3ad33)
(br 85
(k 9 28 0x2d62665ac1d627d050a7112428ba6084290210b5146503e8ba8a81f57d1d42a44296e0a92dcaf0759524dc5b88b0e61948589122a1d45387d24c25e1d4535330eb4f49d95114e2a4959825984899e1021ac5388f19e2cc0ba488a94acb093d08a2bc4487516e5a8328b524e4dc4593d16e56457a6a21c4d83dc54ace24424c6715f42459c5999e22c958af16e528a486d16a4a45441088d25211432c69116548750cb2245cc4593708a8482795e16a175174b08752125291509e5b8468b5042148848ac912358548b388b2941a4b30b24a5051591552a4949096740d2624489b9266ba96d3321143e88d2aa093555290a20ba50c4696f26e2cc458b70feac92d109514a48229521435642286d16623ca48932d4525153042cc488c12a257c9995915f5ad4d10512920a6091528a33c1a535124d10758af1261c44188d21211629c851052a44c44686b1f4c10ca2949a8b51025d95221c3987d05a1144183129216e248a88ba1d42883d0892ec368592d2454ac834a121764889f0a92cc5a8851d220495)
(br 148
(k 8 22 0x10a092a2992614224570d11cc1a98920a1521061ac1748911e4f8428fa0834144987d2dc414d119213e2343e945196092174a9073214553044f40d6a29923285d8af2564ec3988314e0852a5432aa6781bc2bcb75544294b11e34a3e8a71d42dc26ca91825a8146a299258409b28a648872a4851121c4c489696a3a47987520a4085a89316e24e204a92cc30429c598b763c439450fe19c4187307a29c9b0811dc2048b08b3043e90a0f222cc90b32bc0a72148119e3044908d1d23244093e18f4b421c8b0c92bc3253316630e2e8c12a425cb09452562bc3a9590af61c6089b2d4c5)
(br 155
(k 8 21 0x5389f16e3a4328af29e16627c5b982194c50e6224314af26a4c42254316e4982dcb308127a5388f29e2253b08b26c24ca90590f21d42e8a909124ca509109f304248c19124ec528a90c150d050538e67984f9351362a45d88116e5a85793b0732626243f8bb20a5294321226c2ec891e60ae254b5092112478a184995e14c4593109218c7987b2564ec5a8c50692cca933c3045984996a1d4bc8e90c12dc65d310b32ec244a5079204548a1a0a16e79a6628c2d41542cc731592d49a94b624625b10f267c514652920e2548678b323c1cc1d45b8a503528c5516ab085b83f93e608930790a55643985999e2c23294941412a5b8920ae2a4579352b21222bccf16a2dc2934414c398930931522eccf15f18c17c5388499e4cc24caf14ac18bd91611615cc114309f116424632dc518579431450d6525833263dca78cf18a15e398c14ecc9)
(br 149
(k 7 24 0x5994b29e55ca8861d9550c245b50c92dc1e92d1122922cc315432a218c3f88911a2dca90551d42cd1516a1024f9065d8a908518c9d9920babe8970512942145914d2dc5a8711221926085d9431822a4488d25c45ccd397130652c5a8b7564304b30b58429925c45298a166609d2a284b85290667827cc13cc2448a8b515254496a660b72a4d1)
(k 9 33 0x629521d66295228c289050ea528612a230e4d48d2b20aa4b47906298723452905214295090309521e9150a517634902224234c108d344304af0a50c5204b509685d8f2628a929625c9d88f03896a5188b20a1d46888d0d23cc5790e0eb0fa4244489b2a25dc81372266ca840abe18a3982a48150c3a8f329a4143493d14a22c688af1824984ed2d0c627c4987112f2145a96e046976af93b29a4143a84296e1a4448c11e621c518d115e24857c9398a25c9d94d1460f24388d0972dc8287516a0e92764087927c4ed710bb14424840912424dc8691161cc688af19455450d2f0a34ec9e8a1a6a24c2a22aa661023994d08f224ba8c114a6482cca8896a96414518f329a554a79432b225a999152ea4f56115e0628b35848127c4a85992d29e6889996a1521fcc15bc081324a18bb2664f43143c89b0d2969755844a8d116a21260a160989669d8f31926781265998a254519932862dc524548b71469d8af87ba765344f87329e13e578b09165ecc90659525a84984095f59c2057b2e2192a68af96618a319052ec0e924ca91066dc9d8b333c28cb88b3a861cc4f88b166564152b98cf585351b32d60b75853b29a33c34a5a2ce57c67a7a1922dc4988d12260cac8cb16a2ccd10b5276314c105998a4240b33a4c517b3242054f4bc3254327a286678399a22d4234c115c50cc191e2be13e1920772ec9f0e2204358910b232ca48b357cbc87f32e3445a8b71521ee519055cce1993040a0aa1851a76286478418d115218c5a85d9660c6a184f982c1a4e0bb15e19cbe99d0c69788b276276598938af27cb3897a5a3054b096ace5dccf8b98ee2dca696f2ae2e64589eaf62e65853b127136518d999324c30ea18b729a28ca4a9e25a30464983146a5a160a92765549e8b533c564c116e176858813cd45))))))
(br 149
(br 138
(k 8 24 0x314648b18538e6438971e6292514b515e08158cb7266102598ac8c9254a288d5645787527660cb09891122dc6488b30421ccf145344182ac94f31257ca8935262224a39335f45a537064aa24b4a393326e328369351a2325750b512a5584cc9507d2cc2cc590951a42545aad215960cc92920fa6083149513627c732c268cc70b0ac62349d8c92d655c5149528e4dc515330ad1362ac9b9670fe55c5b8b50e663826c991aa1cc998a71763acb49592cc264f306b3053d17d0b32ac315591162d45685a99e0ec3145716e19433c831615a424420c9f3544dc7904c9662dc5d88716a2b45590222455c4a9927b85d826cc72cc4f85f0bb21c3e8a28c72dc514b19922c69b856a662665785d8c92e2264730af3042441fcc12ace9)
(br 150
(k 8 25 0x1022d450c811e62097512a2b4578652662cc1fc790ba5487316e199514409a2304584890a182e91222ca68856242a4950a92ce1e4254732642a4533466a46653313352c12a4c9666384c8b719e30452cc71ac29a4a85b8a92cc9996329e585370a914a20463ccf08131431cc12c2b48305a70c660d490549060c72a4c514316e5d8a38c62cc514cf0a919e64c308bb2ac2a5330bb1cc9b83495e156609d21691522bcc50814dc4386d15a19e5a8b71122acf7)
(k 9 27 0xba922584ab96725232407d19c64aea5484b0911cc1a24a95e10c2d4488f21222d4448851921d4514a6ad25282446487331c629d204f92a6387f14e584468b72e22acd4945152325510851521e4748c94f41aa3c87311a0fa2dc4692a16e448c91520f29482a47d3a44a43c8a292a5784895618e255510f34f4c10bb0670830bb2926aaa2132628b3244204266a898e548af0c70b31561e457aa2688344a92dc344579471695153d0790d115625489132156549450735242ac438632ec0f263ad22921e44c98a2bcb51511060aaa28af1694dc9d8d50af1b4ac8732c66484ec21c73266264c516658c3c8b718e7485a84a8912cc3ccaf1524ec748ad15660a4e09f08b2dc2593d0f62ec26499952294c70751941d4304992d218c9d96a14a5445704c96a2a4318d1276324810a198e438c085356910ea5a520812a44189398e6cc538b72a22bc608731834f4ab93727622c182359a20d6a386096666c5645a8628b7304b888711a2943485fc67204688a92764aa8a7584a8c12da584528912be5d41ccc90c93449b9573465a52f0bb16608d0a7544459664893b2e26293509f21c2eccf0734cc264a48e91854511219e58cb50da099314a92521521066a8812ac28a2cc3a98a2ac678992662245a8852942cc6a95a0ab244af0d51322a499839912ba829cb493512a534c52521226a8f21aa5b8318732521f4538a52d21e4c9029cb3564a383a8ba28a3b87d12a1bc648b70760b7254d50b74a42aca9304f7)))
(br 104
(br 179
(k 8 24 0x47c9794715a1e41248116b5e41f4a19834dc829822043a8af0c21e42966a8753025a83caea146598578b31962d42d4590b55e444b321565b9a90af2a496854a520993042e88116a4d4b084bd2d2c294860ab24143c85c4995d41e4911f464a6616a2be50d2912d5e467949122324c48754ec2d49488f98e4385d44a905312264438968ba5485595e22c398811aa244a50a29562542947325a52c358548ca21c518af09f18e6583287f3241d4558a51125a82b4b52de29446961133244a2989192409d60b30e628c5253515a9b94129e60cb98a48c12be18d3b2da15e9983f9d626a6489a92223e438a2aa28a84a95f14d29457c2de4dcad2eaa18cf126304598af152a28ab8ea0f68f8732da25285840a9612e2765289f19e31c598731826a8978b75444f49da2a1525b431d432524dc578734b415aa196d1aa5249b88919e2348f8278951461e4a918e18e8587319509)
(k 9 26 0x11a4cc2a4eb15e21c558510920ba9688107f1a44bc910aa4ec28a4ec9e9513125499125e2ac968c215c4b4544c72764f46a8f20953251511516a358326b096a2be6f4a18f330e58c5b9515155912f29667aae2dcd296d29e51c2dd27096a9651c6491f11aa89352fa1cc2a4ab0b512d2ad2f1474dca68a598216149d3d2522a24f4979aa2963acc18b9926306968248c21529e8cf51482826ebb946694b695f2ae33c5984d87e4b49a87f1610b32fe58d8349c21c831262763984dd0547c60a2a16a2bc4489b10e2941c98d1d6504b69352161470f293922ac8a38c716e4f4254c128a18ea18548b7182968a5a3e2966a86a8a526e16e408658ca1824a85bb1e978488c1196234578b30632dc6794d565095243a8aa8349526246a8514b718f2bd2f1022ae4d831c7928c16e4ca2a26630463aa225a5a8c48e61361824c9291529e8a28559825250510528a1529a88d0ea5442bc653123545aa961aa5144c9290d25b5590b50f22a4578cf18e4f48589f2b257ca790e0872046586f15e2cc3f94d15a264608b593e1821fc931494d42ac8d14512a1545a9527586653316a2865b49d94d15a9688713547c5ed7903ba5a979890a35648294a17b514ba889145286b082b5572c628cd382396619e4f8734dcb695114318e6ccb196f19e5ccaca9e2f6c88c492f47c2f697a5228a438b195112a50cc8a76454354329371822bd4b13b42c5b49b897b2e42d2d42571))
(br 154
(k 9 29 0x9f156ba9871163a4174cf102124814cda9161124289911e62bc5a93b2e22c64cc7593b15e14a31cb5081144d8af20ba308714b418e549612e2c084092d0e2cc84b421ce92be4c4aa9410c22ac9e94b31c7511a01094a2d4409522b44bceb0e931c398a28e9124439961d22c815a4a92f2a43889688b3a49e8f715e3486383a449da731c5784099614a389b10a966430a5a302be8591d62458902a44d98e9686394a2e2c088d116154308748da1e4488af1ee05d28a2aca097b2765cca91226793d524254af93d0ea3ac2d4792dc09f3a4d4a8a12f5149993715e12461c969d21025a859b62254a90e91cc58c9698e18e152748711e425a2c2999d231c1e83911a2d4a0b321662a4b19ee27647ca394b26e1ac978f70ae254328730eac4831ca9604c5059cc5244d5018a488cb2be938cf0da31ca1a8a0d259c799713522dc578794cc2d4eb5645841d6b3a76524679920cb3dc9e97519e25e648c72ce52cac8558ab96131c79a6616a4cc7b8c5166254d50cb1641e640a5a24e4bc59d2d23e11a489991aa25ea493b1ee644ac8595155109315124e4f8628ad3cc419470a29925189b8c558c3248f0b5584355331560c558c5a9592e66785699627a2d67498e145254b89412a23dc628b1a925643c8d547c19e749610e25642a86d16a5d4a88678f216a478ab09132c5197d27a0d2638d52cd15)
(br 164
(k 9 29 0x2c211a6081ccf725a4241e494a4e126478ee1825582e90916a9e87b84f49514a938822121e4a889714a4a4b703b98a6785a93629a23d1f13d1961562944a8f720a4dc254b510e4c810c9911620c59a4e28a2944385520a254469572d249c7b9d220a2acbb0518e92ac8285508423ceb10931e414af0a328629c418892de1dc9e89b2c21bc5d8871d64dc4918f28e9482548f156554c10ab2dc194748c10e94b4c52a4136a29a92e6414b482114a04250d6132a5544793b3a4b295117d514468eb0a51048295220a558498bb0fe848890469d254420855176248758da35a2cc4f86b0fa21cb48891765a83c8e920a28cd49090792643684125a1a84bcc52524dc558b50b53dc368790ab424c492d17426c9516e4082a2979025cc9e862a7619f2642e88315e58d270814dcb48a8a8e4c4c48f7045304c905aa4e6a852c4b53728c948849d20a9624a59a947cc98732be12d59ca598350c28aa196356428eac89ba967590514b1374253d0b7212418d4aa22169889e8e91610c92eca38549091849494528c3065d97f2cc2c2598ae0c217659aae0f61dcc50e91fc358c18518a958cac8b327a1ac559062be53c3593d33e324730b71d2545430848a960c6287f30252ca894533e28660b269398e0990b1a0a254204f71822c2208a34dc49da905e54426d3b1561024ec530995043dd2d26211a51d3d0ab102b98938c116a6a96653c58d1f0a332515)
(k 8 27 0x1591453acb765cb092d1d29997f29a52c5196b14517514a99af625a28d8914524428c13254966848ab8c55b40b73044b0c6244748810f62aca94ccc59832121ccc497f29a61c4596b57c2b4b093d5444b42eaa295115a50452ceb09f4f44a83e891112548c507d4b53314a18a2549e8e630684a8634e4f429660abe534cd85853351c4dd931335ec488b504b15f2c2504eb34a17c4cd7b3364b4bf94d2ae22d450c91cc3ad512d62e2544cb89527aa18549434247f05998261c968a316124484862ad6545151090295634b4359052de564bd96e4cc26607b2e2964cd6d13331458c7f07d1cc6149992225a4cc359d65451f1332c2424a094d28a29a8f8ad27a9489690e14a146549050961ccac93d12d154368b51223044585196352c2945852d5044b52916321ca88332ba8d52ca254c996f50d0914b47d0b)))))))
(br 138
(br 117
(k 9 29 0x136664b12725a5412ce25c4289115e24e6283a8f254449c8716e25449ca0aca2829d89d87f2ce5184e96a2342c458ca989b2dcab88f9462bc49d6b058a4ea09921926c816240a56324ad95529e5bc9e8a3a6628c2cd4123e2bc9889f11e2ad590d118a11a939961025d84a8b7132584628b316a2aca0887272638624a99925446c8d12e29082ae28cc92f29b9490ba64459cc72b26644acac9770c51929d95b26e51c3194f0ad57d5316718e9c8b386c52b26e40ca794724e57d572924e54514518e9082bc6d0f215a349512624853711e5b4ac93324e06b2b4c73244c438afa2a254c499632b62bc518a711e47c8703493ac486481cc4ea9e6a4a89592545194133247d790fa0c54dc4aa922924885d0b14e40ea9b8d13657504887d28a28cd1102292638b711a558999711330632cc5a89d3143444793e1625b8689462be8188719616e344658b349c2ecab18eb0a6a06ca6e524579392825644c93b1754cc58465314478ad03ba76658ab1331964f8908b32dc3155712153c2ccb08ab24ea38498b729e2c4b493928e4f4448a311e2bc4f959276514568991564585589f10e2dc4088b0b24f44d84ea4e2669085530e544c70ab1764cc5b9270732c4579634c505)
(br 132
(k 7 23 0x13f544ac94f292a093b1a23a4b68c92546a8991664fc9e8cb2b63041660b32654118263856ac25f5590bb57c12a638c11d44fcc90c909e8e931d7b1615645655b2fa4189fa760d54ec599a21593556349c5049e8639929885991a09912a9385189547ce50e516e4dc4d93b2be54d390b74b44c503)
(br 87
(k 9 32 0x122a08d9126081a424c499a6e274505272da6485444e9972be3645a88316624d711824cc57527514504ab02ac991662d45ba7623c24cb156424561051a06254728d10c11a22ad212b65044ecb30c949c5a8b710624c324a0a663657d039851a4ea297d2a2624aa93925a2aca08b70fa20c59893127564b79312c2b2854425895a8a50496a764dccf0c92ec48458945266504418b32c26284694111e274f3011a3983b27a26cba942499373125d49e89b08b234509572b47984d8ea0ea688568f2649331452543e95927224422c748591b24f4a49392b24843e8911a2284cf1452cc235610f326e4e4b08bb2fa4e8b50a295a2d4508952c25b84e4911b21227489b9424cc4dc952b20ec5a83893a628458932664c45d89119e484ac9392c434433cb1142564748691762dcab0d111647a6a08d4cc9884fcc149c2ec99a6a29e4e8909374ec304b70c12ac4cc499ca27649ca282aa664d424cb30b326cd10e529226c438931624785587333d05)
(br 147
(br 72
(k 8 21 0x31cac94551c20c870ea1aa409492b25754109f72c64da72be282b1a7e1ee9d8a38731062ec3ca560b328e95afa11a2049b8c7081314e508104ca827b9a20c52c4688b30b132c638658b51a227c8707928c3dc559b11642d6aca762c2514689751461649d97d06293e6ab221d53514516226a276959aa28cf30f7162564951353643145d89d9622d45684398e274609d22762342c4791123cd210d911e4fc1ccc71026240e64f9d228c2c2484c12ac438790c12b428c9d1352c46246c8c1264484890564c72ac598b10f24dc4e9ca0c11612acd9135604a886f1121e4ab92110e2b4d10ab5a431c5653f35505)
(k 9 29 0x14f14934e394be82ec5456b53c3587f3129a9615cc4c86a8c918a798bab1616b5cc79aae1e64185da562bac18b08d51ca4ac6586c9563ccacac60b595a3a4ac8e194518e4f88b2922ac6c88317658c3d9463944a8b518aad82d46ca6a14c3f8d1112264509630f62acc1abe1125ac588589a2264344ad13f58c32ce50a11629086389912a4844f9063cc2c4c5414192518b5864a8a524ab9a2234658632c61ecbe8951ca4849585195631479a761660c75047292d2a218e9e9370ce9ca8286a9374ec90b061469a89d27e1950518e28c478510ea264588a39921461a4d50b328e9d812a82ad64ed590f764da30bda7a324aa94933612cc994f27e2929db0e1924144c8bb16b31ca49355142cc639561fc5fc4dd5714c1fc3545194f2ae1ec3fa0a20c5593b1cc1ee2ecafb062f69a8bdafe18e35863a8e18331ce913b62c630ac93b60cab95f2ca21c3186b0fe2ec399a31453252b0588354648d918e18c19c8b2ec19abe3985d90e1d4568468af9aa5985a93206a8ee3443785f0ea21c4cad62c4568530c655c6b1561ec5049eb062d660d3b05f4bb57c7f063aae584c18f72ee594318ab65c04a6282cd91344638598161fcbb83f11a27c6494f51d7310504d4812ec3a8991352d44e87f354be88919228a4a85d9b228a908ab3cc1b4166c5a8e3a44385a9ee04a6c8c90d51925187f0c925426a6a879abe60ca084a9b25d84d52b5f44dce50b30fe55ac64d933))
(k 9 36 0x568b128a16227c9f9aa5f43a5371531d23c859a762e6658d94d41d4ac8e52ba5244c89a90218e51460a5632c524d554451ca298b10602dcad58c4594f16a20490a6a3944f8c73662c6c989092662ca89394dc324f30598799165895110a2d47b93f27a28c639393544acb98f32641473a4244b14acac9391e631c9087495928ea893f1caa98679aa61ca29bf27e6ac5a89d1a223ca38458614f44a9832cc4d46312b53c3a46896f0cf2cc7b8e61532c6224479ab564538b1a7a5bc4e8b73cc14e3dca389a94927e51ccf962958a116a19e5984ad5928e4f9910ca60c514e906a99e60ca3a9e5bc4e98a1a251827cc528e5bcc18a129e23c9e8a315a2ac688689666c9550e910e29c7b8950244b3272678651ee2543989aa7e2d6c687b9565886d1460e62ccb51b29880c64e8920dca795529216c4ad3f10a4c427c799aa13e6c88f1533442c4731465bcc909ea56728589552625bc2dc9aaae60cbfa6e073314162174a71463cc4299223c7b8d915618a05d3244fd592c47b88533c2d4629595c5214ec292678792ba554909691d22244c97b2da3644d4d1135314a789da7e24c344b70c751c355594149b04d45649f99e4d8870b22928f89d9b226e64a6226e728cb13118e5b8d12f6544629395042ca9d9352a22ec639414b420c9d9510ac98329e62c4789a9565bc519370c9116908629ee1c4484d927a27a6895525a2a698a76062aa69d9d2121192284c516a354558d15144acc70c95d49b048a62a0a0618e99961)))))
(br 143
(br 117
(k 9 24 0x7f514b28a71824c49c93f1412cc5a84ac65a7e3246891a52432455859855aa24dc53982294318b11a25d463a421924fc478a71562744bcbb18231c2d4a392f192a48790bb2545885b5454c41a2bf93f25e4ad29094aaa5f5210b11924841629c94b4a421d6b12a2424e53b12120c325512665d55d2a41965754526e524638a2a761450b35757f29e948bf93b2a231cba8a529e4cd2149c5045887f29a4dc9792115b4a52d04bcb34a45884bc4ba9e59ca692b2765ad2112168cb3624812a25d4b5947272504515990932ec4ada35242057d07958cb99330a097b2665ac58966398a28528810f290ade166514d194f2d62ecb9a7e25a4e85654525421c5489514a6382cc9d95d6142cd2128e5045889518e4cd3731451428c6c8bb166524aca9a244255750d92ac3c8439522ea478908ea13a58895902156126ad8a70d158c909473663246293b25e9b89689b92125a5444dcc55d589064963292be9456645d44fc5d95623c3c8b13329c8588d117b485290274d10b12a4acaea24c5388d332204194be98a324a485590632d6b0408d22b23c817d484ac922ba87936a4b44b951332514bd8832c69c8a92521ac534c931d35)
(br 132
(k 9 25 0x4dca92ba5153f11a4a4ac99729a1fc61529312548910ea25c1d4a72b22ac4a84aa9a5d4176a69592945ccb348436454921544182a69392ca274a089912132c8909f952244ad1650ad4a527029cc122c324770fe2ec318a3142254548813165d4a089915a274b712d28a304ac94d16e2549095114523549081146304d50810b72c62ba939462eaa985b8a92c65c4ada5a3243c8c48a326ea68a094d5b449c6b0a91fc2ba5cd2756428c9393f0fe54c5494d4a42547309524e4c49f9590fe58c2a53929a43824e44ab651c58d3f0732cea989f92956410e519752625697342c26e4e4a48b32aa51c4e9aa2641cd4d0ea2dc6487954449c54c812a22a4e915327e3249b94f484c7010ea98a6558970c124ca2849af633c6587b966182328ba8e624242cb897b28a21c4a87f1961cc329992525185bb2e252938858b31024e818e34a524e42952d2b418e6a89e0a6a16529892724dc9797d102574a28939aa488bd832a521a49d90b312574a90a3126204548b71661cd510bda8a5542b95129a1a4568a5324d10c705296e51856996146598a09761ac345290930c728c5d8a921c204a88b72ea4dc3994d4bc32c4c95152c4bc8d129484e5)
(br 82
(br 147
(k 8 22 0x18a56d354dc5d9312d242ca39410aa8d94dcb98652da2b4a7947282828599ca13a394cb25620ac5862a5a356a7b4e554ad94b0aca42828c9a6e262d189d1054cc4d563135394c182d5755942749f96315a858828e551c9689990562cc713718e648505350f22444a93f10231cd50c71752929a8ba9355045d4b98f32fa4ec6596916e2926898313f4ac908b55645d49a8f31ee56565048ab26a8c19213242dc5d9d229e56c9d8e51d24849b9474e545)
(k 9 28 0x16d29a2a69a9494842cd4113a156344b78c54e44844854d62c32c68ad2153484408ab2c68581ccf74dc32c32cb53944cc2ad212dc234d506892120a3dc4e8a71aa4ec3d96d1062ecb7122364748c9292599a265c9588f0ab2545a88298e3957525a20a6786896332e4ad7f12b32e748870832dab2872a7225e9081a282af633cf31336949d8c92a44e45b8c72424fcac8c95345044cc504954ac9f94914d4849c8cba6e0e6a78908ca3541169593a25e3a46495212d504439872c6274d296d31c21cf3314272ac8438cf0dc6484395261c55821d394ec4e4558932767485193a1634e437a3641d152ba8c91d2998ba824c5d87f15aba86e2dc798cb13a828688371664149d9ee17631ca999313b26e2acd913a5dcc399716e2cd4d03715633c8294d2ca21c5ecf74bc174a68b70e23cc408ad0d2968285390d12a4e50b9854aa6564b8aea4e49b93b1536c45cca69d22b22a6ba8e5272418689e690821cbb0872d423c1549131c468c50e22dc364639421b24e521159254408628a73242446c9d21d2b28e51453512b163534176968ee4ec30ab195314630a32a7e1212ec4c89330628ca0a9e26a79864cc55cc2ec7495a2dc5a8638ab11e18a679732fa4ec4fd052a4408d51ca242414569832b24ec9688132c64a16a281946521473364408712965d8328fe24c518a70b52cc2c65645187f365351875f42a56f1ee4cc9c8e511e12d2c65949fa1623c1ecb515226a1529f92d2cc2a54f2664e4c712d2c431c479920969b829e6ca6a394ad014ca918e4b54f0f629c484a329624c458e516611cb69392666589a9aa25a29e908a99ca29c9c9772763cc418f72dd31))
(k 9 37 0x23c2ba4c4c71b22d49d89db16518638e626a9585a9aa26aa4865b4618e19251a420ae94b26a1ccdf97758ca093b242bfa521214a43644e92116a1ec4598ec98638569463145da8a1634d4564ab2ca4a4ba945282484831452761d29496360c3246a8a2858956689210d14ac629e618e484a7a624dc3189530a3443f8c51022c46c8b52f6ac8b9a8e524b392b1055744689d0acaba414d512712731c4fc8718a274ba820cba94729e21c5695113a938c54142ac750ab3dc588930cb1752426389d1a2be831d6333c2d4a89aa9a841459a4e4ac5896f2b659c7b8aeaea2d6a7979099564a48ba95119e315690b9a7e4d4ba8f715a33cd9126146c1a8210549c49d351aa1274dd212de798688cb18a2b24c8cf09960c468a39351e61665d98b29660cae8932ce52467a0a58c5d49fb2624e28c49cf31266a8988b5182314678a912651ce912726e53ca58931d290a8a0d94d44155109f9515cd6d0b15f4a592b1353dca089917f5542426389919652d451aaa98958d124228a275050cb1a2c48f314e5bca98c599e19e5884844a8d1414379822567b89a9d23553b24429c18e2649b89558c3a8a296616639a4e2c418a5991a24c609ca10554cb78992e64ac608d91aa9786090513258ca59510d53dd4d032d291462eccc96b28a69c5985f4910b3234949562bac1846aca3cc4c9470cb26aa08438d12c49b83c8b104898e3cca393b1625181cb064ac7b8b328a6aa4e5353902b25589920a555411ca48409531c798672ad350c11524e43554119612c7b08294117cad9511e61259d063a6a3a85991a9386f13564c4989a9d2204314a28e94eca994d25e99852d2925656c504b5a161bc3cd3528a968b7))))
(br 144
(br 117
(br 130
(k 8 23 0x4089513f272c294d1335cc53c55912998952d65149b8a70951dc2984a8ca1629784a9332dc2ac448a78ca4c4a19522a6458cb88f2cc51499ae6608598cbae6534554a483b94926a2994d13953c948814cc65d5331c4bc2c5270652dc639350fa2042ec978b7294a1ac20bb5441524685854329e4f9820e6ba89998e1ec4385495124c50c6708f18e528a890229225e5894361c459960fe2a66394a24cc18a711a5d85d92a19c2a8398c70ea5987b1222acc394f1162bc588b726c1ac18239ae613e5b84a94e4d4548598c62be4fca794926a2c55314616e3653314a9d8548af98e16e4d8438a549c53c8114f27e4eca4ace0bb5cc9492f05290229c9c8c11b2598409261754bd535846146092f2766ccc987f18524c124488c11b224d610f60bcdd94f0ca0ee53d334dc136408cb16e5d4368c13322bc9489550cc5)
(k 9 27 0x294c5060ab29b95124e2a42a5450b123c53475047a9a6c8608b1344194b71851432a640c2c4735bc9386c88f60c32cc508f4ccc90b72ac3242a6a68628c12cc7326c6c8710fa5845786d0f25b44b891112654c48cb18a328649a2176304ab1520ca25c688cb152324b10c90e62ac7516d14a1d52d4bc3142b2b08658b89929d85bafa10a31a8a1c45892d156408c704995221c328790e65d42494d0469992ec0fca70f61449d8af052902234ba8951463294d36414eb094d29e21c57962102be8438d2312276a79850a50388ca544ba952244289893321cc2955958414a4090e102be93d29a6582ec6593f1cc578579529c8328733444dc54cb31d457c459372e229c9d85895e1d46c89523c2044881f4af35e1ec40952558b709f8ab204c388b25a664ba94d27234414d314598f22f23453925a204a284fc3316e54855294c70811624dc1e8c51610a69b2cba8a5742c45d9332a6514be8b72a2ba8c70c716e4a89f88f24e4dc9789987e1fc4fd3b2a42c46d15f28acc9929a83485148d14e2245985488b2a64981f95d554c105093e0c1514a92ec0f6a298e1820d6a1893aaa3064acb6ac24f410a99a9a26649d9f27e4bcc90c725c4f424c6962421457849a8a15c359591462ac598893440c94ac2ed4f1262ac538b3292a296114332c3c92d3122248105baaa28c28caf15662459893942136688971023a838927176166608a92c42c43f8930af4cc3d8b31764b4cc8a70811662a4cb18e1b5351552ba5142cc8529a32424dab08d2ec22d2d12d1dc51424c8b28422caf08b142608a98b31264cc9c9552a42a42dca131c28a4092d2565354331529))
(br 132
(k 8 24 0xa29962cc4bcbb0bb0469765445ba5e4f4678e50ab16e1cc9f9a252c544858c14ec4c4cb53415e9d8b323c294aa8ea17642c554cb16e408528c140c57d3724e27e38ea698e1362dc3a93718e42c67ae22a45154518253ca98752a22a44293d0a56242bd4d1021824a8b74ec514c494d10a9885d9312e66249b94d15e9f83053f31c142a2ada15229442aaa16e31d750be8a32b24ed0b49c085534ac8c116e2bd453122c2be85f4a940c0a32344d8cb19e4ed452fa49cb08af1023985488529ab68751a29799214d42c10aa78a798229edc97d12f5345b59d2fe4ed450855745992726e4f460c890a19922f650c4b94b2342153d25a5144494d55452c32493893554a692f16631c9d879146204508ea39529)
(br 147
(br 130
(k 8 26 0x4dc1946383c9b25a43d822cc72cc31c8f0c732c5156d01ccbb1024fd7326e9894a0893448d1552c42dc4d44598e32c589560c70f22a4a531632c185451b2a784dca5196a189c8b14a42524ed392ea1fcb98ce98e254389333146086894326e514c10ab1eccb89b9425b49894f5641748f0c15a42846f26a26c5180ba55ab213e5d87b166638284bb2d22cca515214a27cc50772042a4b124427c2cc589a2182ac87d10228c224cb3325e49a8b71364e420c52cb31466385898a2d24dca193b3324e4ce92f11221428c63996304790bb12f3142ccd111a304a89b218a94ac211a0b3564b08893043a8a50c13442acb70ca2a44fc558bd96e978c19434ec2a448a6a14227c2a4bb27652c3d93f1433cc4587d16628c4d9354a428c558f31764e44896b2c420ca19611624bcb98a512222c598950ae6286c8f70d62665891e5789488f0cb2ac2ecc70c72a46c8a19061762c49498a18e2ad310813cc87)
(k 9 21 0x1b22143d89516e314608c911e6542ac911d2684ae93708710b2beac83986294a4fd3b13f2ac42c6304fc5d256584c91824ecf30ab27659a8a055a5e3957d5b44ec60a7a1462b26493331c3244f4c7156c48a48ce97f276c19a32663cc565430ea14353cb526e2fa50d3d13d29e205690b727a5dcbe93f2be5656114539415eb698b25e332a587b1664dc858daa6610eafaaa1365ed9f09e96e395894a4574aa90b32e4cc64c2ecd58af902b982ed453cc3e8ab91e1ee9d85d9061068582344fabe5ccbe9772a255d33116588752a226c3c8570923a45d88115e48828aaf8751522dc9dae662ac2196325310ae9925cccc8b717632c344d94f40730e51fca516a1d41cd972162dc54ae616a2ec1ecb71569989999215631842c5d95127a3a4648a916e65c43ae64d94b106638af851a9e1d29ea522522ae65cf318e4ec62a6e1222666393716e4f44d8af19725e68863996514a58468a52ae2bca593d3464dc589761ee5585d9e64a43953b2cd35))
(br 152
(k 9 28 0xba8751062ccac8208ba2847286d12a1a43ea6a145174515351d26493909b2143621d4c936412a2a2a99552666486115631c72a9a152624749591425bc2aca98af534aa945256214639221624d4b692d27a42cbe94d28a18e3cc859762ac728a92661365096e0389229a96a0379225543c87125a2a4728b727a5c4649622769b87518e514c10588bb15f31d3514518e2c44799243842c2acc716617c57922194408639361365d81572aa5ad37322176a284096653c9b2726784d9562721bc4198e548a78ab4cc0a64886513f31c4dae608593714e1dcc10a226c9112a4d44092f2f228c5994919e272578e61563e84d96e25e2ac8706f26a24cb78b726621c3e8812e6588598af0ee9da0a15257c554b129a65812a6c95f3647992f0d94d4732ec4b4792063942a8910e232c408a29712a43cc8f0ea1969d8625532c42a44d94f0e24e4c492d2769b823cc925e5782a4cb13e5644096a09b4d4b314313d29a4b44f4b52aaa994516f52c49826d354dc54c9b8b31063cc9e8af65c5149ea061e654ca797d38e6ac818af2862065593b4bc5152b33c52c4dd5308b514b684da862be858c6a7e29eb78ab0735cc53d3b2662bd0516e26e1cc2b9492ae5d4b88e516e29e998b328a50c286ba93f0ae0846c94f4d453cc925a216a6885a7a29eb98a793740c5652b31ca5)
(br 157
(br 87
(k 8 28 0x5ccb79a33062e65284d53740c5497d2661453147292d27a225291452ac27c488891b2514528ab2e6828870ab26e588628b12d430481a8609f4ccb70b323c518ac8e2414b795d2ae214a28911b2295430589462a8a92a25341629488b2dc9f851b46156415730733042ac59cb71529988f15940c26cb33442c45b9e60b34d4489450b329426a949e64b450c690f32c44d5030b360c112528d11662c54d0b31563a99e03991a2849e8a51613646085326ea29351122dc29ca3137344948a913750c9981944da8a4cc449e623cc9)
(k 9 26 0x2722c4d114e234598690f216a8597110a5a4448e91616243452d07b99e9e9490cf1661ec30885156a68a78999ee1334d4748a9316b093d292184448598e51123dc85a9a15296838881099ac29a94927a5899604a99e9a9b216625c488a907b996589373564fc6ca0a04b92d05aa7aa64aca18651492cc0f2458166979454fca18972442cca958414e458873641e4d58a29ee3d8458459669b822cbf8a61b2a696b12a4dc818b32721667494327cc50559a229a5994310a28c998a71ee2c4508e90f20f24096e0a298aa68e911e4f43a53508f2a44299218b324c49712ba2244888d0ea254ac82a56126e40ca79432e61ad3529a0aa574cf2165bcc6abe61451845a7a534c589112a5889a95619e7b92d0b3064a8a254528d92a22247b8852a4294949a22084f4a18b34d4688851b2368a68a50519621ec488e6728ac84a46b2169a96a0de174ac87b30629448a0a1161044487492a2c4a690525a3dc528971563945a96e2ae4fc5a94f35613f5853526e1534d55114f2566acb0937272a18f709aa52728a78a990214a399372e23dc958b54b429c59a0a12a2cd4d12b0ae93553c9b92f14e415532725145a94d1453dc2953f0ee1cc6512f1351929f845a9e60c7bae60a7929192544958e930652c238a65c4a499d29aa98a4a8a2860a62455310a2dc5a8a520a365610b12cc294f71432e29b84292a4f8a294d15154c4289aac20a722c429928198a4d8c1))
(br 87
(k 9 27 0x68ace09e50d7b12a9789b0f61cc5298b2d65bc9a9730d130659a6e26c9e88712f1945489aa9e0caa5883146136a689a9e614f1a2314ce89b2b26cd7b4a42ec0caa796f296524aca5e3cc949b70735cc5189b27a26e0d2279a2a1854929325451430b10a796e27824ca929a6087314333c1cce514626d2f0a93cc1395668c3443442786d4a4508c934e2525658b18a5342ace503b5bc4d49503b4dd3302c4194b74a49a8d908e2953316a0a620cc5136252648c19af2ec6789a94b1355ed450d95ac599731e64f8a78a2af6654c59810e65648b0c908512a288870ea4b4a68b11162cc5a8214c925a5e4a49392b2678891a2312344ae86b1364dcab27a4cc60a062662524687531e294152a2a6a5ac4a4ab26e1827989b897a8a6c86b312252588949922c25ccb794d3562c4ac9330a799e4d4ab17631453d29414a5a7e12211606f60d450a1a8a3cc650c563c9f8a1abe28a39a522522b97512a294252192548f3176a28b32b21cc564954bc2a44bccf1ee40c999562d4224225292665ac529ca2523a87296228a9b93d25a9582cd0505589e9990329a3cc8f)
(k 9 29 0x1c757d6b5d53538a326429b12da1b2aa8afb064b4a48afa7220aa78bd90355c438bdb162be7993d2e654c18a25a6386917659c688b75d44888530e3947b93f0bb415430aca6e31cb88b220aa592b29a32c0d48188527e4acc90b527e21c818a31763241cc590b51761946705f2a426c254cf2ac4fc648b38aa688558519662ec659020c92069a8558735643154d13f41432c8107f664330b304397634465aea0ce5aafa272166314d90d228c564bb1962544dcd11927b8a68a68a91ee664a497632c5a8590e22152d08d292584ba8710fe7287b8c51565ba5e06713729640d7914222c598554d44d57d27a4ac648b510a2dce913527e5cc5b8a13621b2164a79832a6284429735e42f29f8d2286a688b2aa1165643392d0e22445b8b515230e9f88110e3cd2b0592c24b5991353244ad4909126a748c19a11b25b4bb9792aa524409993625bcaf8e95f41a4a18a12f25242c97329e32c5ba0a1967289aa964f50b)))))))
(br 129
(k 0 0 0x0)
(br 130
(k 7 32 0x9a95222c18e4397653c5696d2b22244a8832665ec468990e6294a0a7e51ca895b29e4f458d3516364ccf97b2ae27cc18891522ae999ca09931c31ca93441cab09352c431c569511763a44496929e4880f27294a5b89f935314274548a527e18a26a63ac22ba284a897314a3458b16153cad9b22d2988d5182938294e5051aba4ccc71b229c264c10c74fc4a4d52762525b94319ea297114554cb3949)
(br 133
(br 147
(k 9 24 0x5d84a8e61761cc3d8a131c6885d91627c58d93039976218639522c62d45d88b1b227cab0b098ec18284ab1b252c7488d15a2c44f8399961bcc18a914c252408748ba9a231d3516b60c31c6f1355f42d55913536431cbb13516a6a9460ea12ab190609f13a5d8cb1526283c89f8ad3645a8a89a21a26a85aa562d6314b13cc2d45583c8e60fe5892d31ca298315a2d4951161b21cc1b24392b4d4bb0c768c2641a4c72a43644f4c72ae1fc508e928a2c4c918a1522d64a90618ec985d8b127c5b8ba8b107f2ea5489aa5218e324991591b44186394552418e4296e1aa4d4b512917d21c5887f11a2dcbb28c152ba89689510a544d109d2dc5a8c50c95642c45a9aa0b1324969760ab564969b2798638949610b531c730b568c31d8328a20c2654b2ae2dce526c9985855911a2742d4ab12a2b2519312ea1965887513262c608d38608b54c4d50639aa21c798d9135314468ac9963054508128ac1828c65a6a7492228a13a9682a57532cbe850545324488a28c54ac4b4638913444b47912d2826c84fc45a824f4e912d2c41b2958d1292ac8688c72d413a5585195220caf89f0a23cc3a8d92aabd86586c98a3245b8d10bf956638790a925ab087518113a9d8ba9624f45144593327674a6a2664f4798a31922243c8b11a26a83023998315255d3d0a94cc4089eab25849a89d0731e4a58b1394a50649732da3445b88510653cacaba2bab097d13f282aa84e94b11a0c74f4a516e7286393d1614fd291292ea988a597527a968408b98d92964ec4f983106528639523a431d7d34655c5b88d01caca688c15240c74fd493543945cc519515647494b64d09)
(k 8 25 0x26231c574574608c750d3d1aa2babf98309f5343953b2de8494913b4ad290d52949984c46a96b574b69831d2274b38e524431d5513351c136324286b294a564a682aca54cc79a7e27eb38b094d22c3584cca551c4f52912b4ec0d2529ca28c2b4728a193e204458ddae265cd487713f53c9d99f2de5ecc295d425450e555c192354488b72fa98aa21ca18284a9627a1965695516e2644fd4d13d304ba9490f22545884da823645a9472ae244a89333440191b2638438cf2a4364bb13a2ce628891a2528b3a12266c18a39333062747914321240843aee55c2ce52a762125194b0a395726cba9832965e4cc9492ee59cb12de96825ab39331a21d44e8d52fe53c948c90d65743c95116295896a764f4bb94b1314fd35))
(k 9 28 0x2a62cc518344b715531c3447babe2aa9683dc552a5370688af555430a919450c54aca0ad13d265372962ecb288713b2a4469ca2fe2f6a694318e664969654fcb683957b2de51cbe87296e5b45089b19e3244fd850ca4e42dc9c95b0ee53cb39aa1922cc6d13d30a54872a965c4408518d14b52f15f32e64cce94d34a2cc5194b0b35ec2cd312c6554ad86894f27626c32c60aa629c508bb50c3448b1435fc2b657cd128e29cd28b327c2ce143324a9276978e511627c599470d1534a795b2c65fd3f2ba31d450d50204955044908a6141a89e95a4c4a4894ac24e55d0282c48c1324b093934a5f455985574651615d42e8aca865694653caa95f0e62cc4e8692b6ae9391824c428d290f26a8aa84aa824c89e8cdaea528aa875332584d29512725f4ba93d3a4c7040931354a49852965949e88d1324a442ada031c7d12250d470d54e44a9650895242dd592a2ae8a512957cd10519a23044a8c914b25255d551572529e9414ec0e9504c726e6246893b2523052d18b0bb152b187b9665ac5049d95f52c27659a5a1462cd930f725a5ac830a09ee2ad731634f44f5430bb3a53f1290bb25251c5b96614a688c92fa254ba8d54bc564a1831d412b221c3e89112a52c992ca2a450d2f14329409b284c71cc5782943c9514f45b97d2da554548912ba52c5d89f2b25981ad2912a5642452f0e64dcd10cb4ec2548d39527)))))))))
(br 132
(br 133
(br 114
(br 99
(k 9 32 0x27628a5059128a27caf94726c6589711ea19490e654caa95b0c94942dc325252844747f27e23a44892a2a27e9489f9252748984a543102414a28a112255ca391527e56813c399565249295b1922845b91349c276286112bf99757cab8a328a5596707f51c898ab95a56c57d5327e274a50ad1125044e8750d621ca494727e25c508338a532c1d8510fa1cc4f4a347c504334ad11e5ac8e87924a32ca2913242116a494314a28c9f87348c30a19a44d2529229450c89a5223a4a4a4a822529f8872c6226938a1a8e4d91f09f48c57c43827d2513a9d8a2a3e5045153f15b06b60cbd8971124fc4388f0a62b491a52252898b393b2be4fc8fa425197214658c9e894a265bc3d88722a089a4a4089293d4845294323a2c24f4c90a32dd3b0630f622c358b714656c2b5292d68f8448ab2d6264ab8a552423a648b29025f42b6518b747c9496b51423e1d53b11f4748a929132a085188fa7a4845254320a4553f0359464154713b27a5acab94727e60cad889ac6938c291348cbd14112722454d2115347c224a3056a7a2c69392528449d15163474505291530a359cb930611d204c48712e6494ae8ad1415d455813e0dd6714619c9293619223abe24aa397750c49c9f98348cbb)
(br 101
(k 8 20 0x12714122454a525141752112203f902949322523a8225212ca1d49e94a5583ca4613d484ad9570ee28ca712944c49d152ce27a8f83494655d3f13d47c1b84b20a2c2899431232444a53b17b49c2a84999a1454a4ab14a569250b38a71264f4a90a92444b8559323349291f24615652a3a25225254844a4214a4753d09d2848a864a4a27e4385085494a29e6492347c58d272eca312e27d1f24a324a70862be2b95329e1255847524649c29c3a90a13eb78a88c919425c610a18d6558538519924f42992313e21ca78691562b52909114e284b09432522944092311e448829520e6514418a5146146508872ecbd)
(br 102
(k 6 15 0x5193b325250b7172a0892a8e56c9f89d93f2428f8a90812b4899151530a3274c797b27e9188e9254f42c24848307518c9fa4e0c94849d8ab13247c8a92320a5644689314a4f473)
(k 9 34 0x264b087d0b262cbe88514a1a43c95311215c9489494e1842c24884594e214be84b0aa14e4b85f10e54c1d86914a19c8109f28e294bb12908b244308815bc5b97a0ba96d28a9091d24e4949e84fca550c1d4a311d51cbd16e5644c956056ca723e48ca493d2f45294650430853aae2a63494513223c488712a40c65385588312928c5d09650c5151f31e51c9194f06534428c16128c2994f2f4812d617a4f851a461bc30814ca3174484ab4741125ea260a92924494a06b28c4191f24e48ca98409a25b8a191d08f28c419650de21c4285e8f21465384296e264751765c88f93d1fc4844792915255c3b88b1464549f93d0d22342dcab26c4a8102b09250ee5344c8b9a462424f93d09f12c308829132942944094e29a4497a2a43887f13624647c9293d13649cb72b25085492627426c104ad853a7e59d4311e13ca38948a211e8e8318a6344a79721dca307322c0e60910da484b928cc589b2c620ca994759c28d3f2be53c9f08b18428c8514124a3f83a94a0a30e23442f94f4a4a909494eac89509907329cac95b0fe4a44a8329369e851a2a1471a22a4a348c1a49e9261522e51f09489b2e65b4b929e4fc1ad652465748a89527a47c9d24e13611f5c43b8852e60f43e90249ca9853a8648c298930be1723f8a90931464e89392a4f43496e2ce4fca58a51423065c44995309a284a0923312214b697514a1d52114167c60c9092a08550c3a9533125acb696115429e90ae6252ae891a3e4542865194b4945c42d87f2464844a97522a49479143246a38a5a4e12718c50d5f09b4a55904da8a2849f8a523e2f461c9f8e649c67d294f4bb32410e2ec5185d8d22544f9022644954722a49cb586f0692dc2f4a50bd44c2f49114548cac89e8fe274534930b726cad))))
(br 104
(br 142
(k 8 23 0x4ec44aceab9634eca89592da12d58d4728c58c7313b584b795759c559592a2276a3844abe2aee1a8627651d2712715559c8302dca34ed4f021d432be534a599f116b394f4a41129d94712958c3f95914b2c69696b29e2c693a3e29e524cf0cf0c6b986586689b2dc568c924c22455d4316e2f4a68cf28e24d231475ec584829152ce4a4c496b2ea50caa8a192a9e89493d15613b50cb71062ced996b28e48cbd9271d424e5585186324e1ccc72fa286949590c152c255932aa20aa499f0bd956b985592611e91863929276968529292e521)
(br 100
(k 7 15 0xa516e908932fa9e890aaa564485232e22ba2b25842b543296aa8654a414b55529085574328bd2aeb284d85197231cb59571221e44e8a93544f44f5275d44a51309daea3dc8989d15d4a4bd96727e4f4ab8b792248d1513b2624f51f)
(br 86
(k 8 19 0x3dc8f9aa53ca3863a2a544355230638ab2a26aa8621411f4b4d5554c297b0d54fc454969851065ecaca4e1aa50c4d8638a310e8a8438c1a76aa8a992d2f625ab393f2e45745543953432c654a44a42349b4f44eca78638b0b3e94894a7e2525194d1313328f84fd295ec31c9109f0ea9395741427c2acd919610e4a4a309692928c9887535427c4b1292e420ccf16e5e889955306664c795f2ea49c4f48995f24e204a39892aaae893ab2046c29570b92a6204c59a10c21726c9472760d25ea5a24ebd820d2d59ca5)
(k 9 28 0x47c2544e85596e2844389b1d49387328644c2e2a3a46286968364752f42acb9051484215291462460c65b87f22d6328613c3b83faa64fc4387315228e5c85c99a2742ac2242dd5d2a6829820c158c2f48b23c2dca3ace08b4a4939360874a421c549463344e891972535711232f64fc6688f2ea59c8289d27a26c414aca4e455550b94844a49320c22c11651cb71524d9150ca2f4478872461ec4987312c14d2e48333c294418c10ab274918b195227e518aaae21465e99627e055a628285d4ab58c5089d136584b595729a63828cab2aa5ac524a513a60c4da4e59c274cb13133ca5851ca993f2ac2a6ba96747c7b94b0359aa518cf2f45c51328614691849c5193109a6395224e262a69232e429521244b393f1365f4c487128e1d43d923294479162e44a8830f21b22883927a14a14a5c9460ca5bca993d51cbd14d274194172419471d4c114912923c4a51525a17acd93d0bd51c3f8d224e48ccb1472ac4b49496912328c4544b0de1fc3889d156b88609291274f48d052a9a4a5551262525485c91511a0ea5296e12d2ea52852a264a4c701726845e8212c223ca509b254359852aabf85e8a230ac4a9a17a948ab27a24d210c101552d1161ccb28d929a574c7295590a32ca0f25b9a111a252ac9491962ac81028c98ac65c4a595d2a2be95927a294499551292dca686094d49c6389f955276908ac98f2964549e8b717a24c41055873146418cb17aa1898a9215650c5b9275d449c4c4a994358d474149f))))
(br 144
(br 100
(k 9 21 0x478fe2fad98b713d31c28d871615645457118d6743929e863b0e5d4ce9716242f56d13d2ea2a6429712542e6a19550ca4c45f56f2da6c4ac99d174143254c72aa8e85296116e29c508856142f40fa4792a2dc5498518e608aa93f2964ec3294112a684c497117a3048e9022c22c2554850855752909f9412e2aa9a10821029493b17a1945544d90a5c827ab3a8627e57c9d82155f1a92f434a7a13d50c40a3ac4810a9e8a56249f99e32a4fc9d91f092a089f9132ce47c98afa28628c4d8aa1dc8e8411742f56127a2821a43688a14a2481a82130a328a18bd2140d6ce84d90a64452b42308cdab22be27e5e9312826c8988508854f4a08650be0941c91d14e60c408b71221f4549820ca21460842942644aca520c2182b0ae2a280a357cd0a7627c9e95d2f6a2889aae20c499311451b2684ae96926227c2687509326c9eaa65544f48f9612aea88205670b95c4ab8bd196a1826da9276122208b92ae59ca195552c5f52715156525)
(br 142
(k 8 21 0x116da97d6149d9a5141654bc9612da0c72a4b0a7a29e94851a0a29eaa8c48e60a3554bb9792c24ed9317b2464f573060a92968c19572f664caf9495141469eace28a2e4d1a960c152c9315f0a7aae4ed6116130663cc396b2fe6cc5fd771822ecc736e2be27ca7ade3422dc668bb1726cc4995929e5581ad5727a294538931765acb994b2de53c65a8a18e32c5e85dcc163d2912968c52ca88cd2de3182ecbd2c25bc2f52908107328a9498233421cc70894b464c5384987631d770b09469d8318a519a2a442895176564948a71264149b59d43)
(br 93
(k 9 25 0x2aabf94937a66cc69a532a31c96895262584ba82894b2aa11a2ea8a4f49285588b03f9b2a98770ca6c9590e224a448499221fc8727a0a7aba102aa9a93644a93108b5349e8a21b22ad9b0770cab081cc298a3364dd93d16e4f8409722a4282a191f1535d42b8a326260c1b2a6abe4f4cf92713f48cc7153153504ae87f25a4949e93133659caf94b3066794a167554364b396125a494938dda7e47c254832964f427d310ab33c124389025288d1d41b24fc5652d0d9286525410e920458474a8a0f2928cb2949e8d228a504c28a727a254548b9304106468955c42865343e9a554c9393f0894b43125288faea50ca787911a11a156528a153414d1cc50a8a5056b0a314d1942845325a4f49514d5841f4b76342824f4b0aa657ca6898a7e49c9198e23e34aa79732144fca0902296286a9a4a23e1455854324608750c9398e2059b07329e52c9f8a2896204204ab15f262928a95c4bd0a90b90a797232c498a750c6097d204448a79425748f9a90ee4f44fcc5ac20851d54d0c129a31cca89b33e1dc4496114e1d48d0b8a9e5ea522820a18c120caf9495853f1532e68f8a2a9609310ea189b352948a08a90d94fd550a9a7e2b8615433162c25d4a2aa64c447d732ac62ca98a9abe5d4c7131296928a593f49d05)
(k 9 29 0xb712517a54ca514229cc29731361fc6585192a2dc27e5e94330a26cb998e2ad4d15d16e4b492b12bf88127a1126694515219a1b44b84493e28cba85d04a21454aaa194a69725740ea1d57529212c2c9853161843b94aaa95d19a2a2548b3a5a6384f99618e204910d229e5e85b8c74f431c6ca8aa085f49297a5e45c8928b9224c10918a32e6584498ab1134ec2f53f5349e9452340a51226594b29eaa8b708d30466ab20ea1533046589118e614d1827d5350c50c418ea26cb9afe27e6796b126334554b7414131286a696125a6844b8a71564ec92aea18e5b88130a12a245051361125485ea8a2822e5550c697a554bc90519e20aa289b23416e53cbd0a94144149b30aa884149284b2f44985916e30848cbd0792e4408a09362ac4990536413e2dd055644fc638b08a30fa1b45497266ae205588b5fc4d8a318e1ac9f0ea52c304a714f364a68cf16e13e1431065f4a5aaa234368ea29c548cf3422dc328c12e427c27c5b8c75c5450a1a0a5088297a4f5290528e65ac2184f97a09f2f463a462463d8a10c144c2ac931360ea2acbf99e2aa4184d99a13e5b8638c115630a508bd4a467))))
(br 99
(br 179
(k 9 32 0x2b296873183584b2a5a5a4ae9512da2f46a95916f50423ad08b72c22249685531e3552908e94632c7350c60d550b794d0ac87376c11d633169695526c9d99354c0ad1414b55314a898c11461cc5e9a12ea4748b099143474ba8750fe334528950ee194ae9922523d854828d412525dcb296950cae92d2d65ed3d13b15a4743a96550c2587b28267c459893025fcb09052f6544ae8732aa94abe1ab2de67c9ea768a8458a3244136a19452d66cca997b2aaa389693d2a658d491a128627a96877096116a98a51925d4b589128ead816e564430f61ccb888b1825eccf98b2a28e89d9d744c23a54cb295950ccd84b2a245445b1e524ad9551225f4b58a199264d572e632221c2f8bd3565bcbb82b5872ae3224d851a7a6acb79b34eca8810d710f4b08b889f0bd15d5fc6d2ca3241b5850814b4b08b89615d44a5512aa535130a362c56d4705151316e4594927a61cc9943172a997b03349b2522f4a692d29221cb90a2a76b093d14a398a19135cc28eed95b2f667cc59b316e14522d131fc204204bd14a6582b45b94d44cc10b91ed250a28712ba5d4a691d07f284b0894975545431874b42528eac6286a08950ee28661caf8a125a54d3d20a5548a9760c927a2254309958c9d8912aa62ca48a52d651d3f08b03f8ad90e0bc4b95a898b714d4fc3d94908995a30ab19a910e0d629421c7736e1ed5b28c5547318b2ec685bb28e1429e8458ad1452eca08b18e6524a3892a7a1164b96b12964c5baa60e62c6a6b2e27a4ec8987b5cd1f)
(br 174
(k 9 24 0x54ca38c92c624aa69931275ccc185da462b210e5195a4c42ae9da8610e534469052c6668939532c655d131430b8a76ac8baa2a2c68298315548c9f88f8b9a46a28aa93b24e564b09a932e26d410a317148ca1a6211a1d45086348b0e65289d2aa26c4fa263065d4c924411226c912865c4b093119a14689882a825949e92925a274a92263e922324bd13a334328951122a4aa8a4aea0e45843b87d19a1e4ce89515222494975234142828ea2525692d1132ca98848d1511226c378b727e4b4669652b24a44e898992b88c49291a447c2f52324e44c968a9143554c294505ea4e4fc44ac2594585051134a54106f2b22b4549a72f659496854a461e4948b70d2324d51042a45d851851a4e5284f13f1bc5d444a8e23ea99732860ee9284784491626d130d60bb28c870a52ac60c2847d0d244cb7050a9a4948a92d2525c4a0ab20bd5d4a291f252092ac9920b2a4e9886b13a27c4496f192514a195712751c9f93b131454968558bb28e32451a3e61495075192668a2276306938aca8e24a8f8aca8a4fc325ad06a141564b695122a584aa95a089306519aa1aa28a564ad254244a8961524354565252c2398a393f24e5cc244d54149889da862e20cd22410e8f996568568ce1d4284b714127d132041a45e8ad09f2444e85f0ad234a38d51921ec548b70fa2acc1)
(k 9 27 0x47c9892d13158ca284da5224e2a4a39bb25a56c8fa7a17f415150a0aaa5342a53d28a252968a2a2ab0866d2715f58cbf91f25a23e28c9933456c5315548c1521312aa519934152723e534a282a4a329a9e851a5a2c6ac851a46c589e89f9254b417c9520a27e988872c664cb586686324a21cb1afe0a6b794d08b29a2ec58d7527a5ac9285d87762c1b89f93d19a2448280ccbb2545c8298631dc5f05f23c4144bb668f818c91961282b186f0ee17c9298b11e5bcbb89f11f2ec8a99615626c2b4cb4ec4c44ec5d94147c9e94d4a4b18892ec478971222646089ea621229d9612ee4544d89f2522ea918c919a2e47312517d414c796312a5355f54c28a9f9312822549d9832de4b4a38cd2ea2de92a8611e1dcb18430be16c6096b12532422ca10a51fc2c6bf90e2c6b88438c918c3249d15219f2b49717215a5b8a293d276505550911cd13026cc917a354ac90512a21c494ab29a50415928ac88b9494a894d08e226a093d11264cad1962feb193f1732c24b4bb9632da1e46693f16e50c4394748d5300ca325135145596128e4fd5327abd95b12355493aae47449c2b69397712e4b44d96b1412c2b1946306ab96f2be4c42c651a8e4fc146baa8625aa9816e5d85194a4085192228417652a4a1428a8508912546785589923e6c86b0a512256c5b8951e460ab20bd29a4a8d52c226c318792ee50c178772be5bc358aca7651449d25262b988e828ca9184508730ce9e858d1f28a27a9f9570a34742851541549)))
(br 94
(br 174
(k 9 28 0x22cd51d56328266cbf9430be488e9182284b995327a12c448a919e0a3262504a184b24a4892327a32c294e90a32863dca11822a44491e1963389f9270a30a53649da9e0a31d4770d912448c9299e0eeb5894a7a19e328918d6262584a58e92822a49686b2763dcaf9972a2b88488a52249f11f14b2448993d27650c27d2d0d94a4ab92525c08112228cd927a14a3a8f7276b182728627cab0a52464c4cb9732ae52c9d94327a494a70d5146106a298d2d216cab8490ae1acb70459d210e5489718224455cab0244ab24627ca536427c65ad614210235875091364a30a928a5b95a14a312a29272c228a519251aa102b58398962dc4c46153f2d65bc5b94f1aa60ca592d1ee5d42b95f54c4fc989250968a89f84492547c9893d4a46cd4308faa628aa7898a4e4fd232ec58cba9251414b447d3b146146b094f0b0ac6355270f728a2a26a92529e91892a86a38a28b8a4a4c4625610a35f448d6f25227a4ecf712949cc9)
(br 159
(k 8 21 0x25a4157f2042ec56afa2b6cd97127a27a27aa9a8e51451c519712fe748b08ad6743549492d38aa6828d0522a52c9e94512eb58a299223e1152ca82a623dc7496714b4b454d3d13d0e6a688f97229e1b4af9491ee4b49e96151441453c20a519063dd7d296264af8d525a5146154d4a5632ae2c24a49695a4c4d49bb31e1f4399490ad58424eb09225189f16712c5f439aa60a32b4a507322464b2616528e5c4be94d14a6444a94f1bb29a6c889524568a2a3e172d68a291f54c51cd52529182ec6592d32228d2329e52cc796327a4c48285393d3244b8ab12229543)
(k 9 31 0x151474829432ce5954529a5bca0859d2d58cc583982ce1ccb788911eb0a3a535a14ec52d3d13d53c4ed7d1692c650ca592d4c44f4b7a3e16325a9195f2ce4c49e96f4542845b8a32c627d270b091e50423d2716153c8f93125a4f44aa8e14708123e4b49e85d18d6314621c47c7308b514615931735f41064091f60c2c649d4727c49c4ec7328e28ca50a32dc495432ac246a183ba8a4ec5852d1754c4b589199e12a1f44196e6a84f9231475145b87712a15c6a8810be22a4f4a29921925a4a510e13d27c828812f647c730c955c2a46a8632b422456a2619e14a5692eb194d2d65d4bf94125a2645496f2a25c40951314f2043a8308b650c29c4fa462dc47c8914f5a4292534a293d2dd57027d1333c3c9572ce2545b8a73242946a812cd5286538928fa48c1a45f51c830410832c2246568d21f444ca50ee112304a88a2184409b211f2b46c89293d51c9689f13d454549291ee558494a095610667844a2a0f722d2315250c9116912d1d24f4a182ba5223e5353124aa295f09695608d47c7713e6c8515432824f4491312925844495f29a53c919751ee52c9103e8811aa4b4bfa3e5acb094316f1455ed251b215d4713128a1dc398872ce4949e92929e8a9761224545d95118d4c444c14a3288f14e3251f2de57c559151eea289892d5a428a649054a448d571295ec24489a4a65aa622614f4c52314147420d290a3122b384fa4e1462a6b3a5a09f584a18a8b0a224969291b292828d2529a65ca094513b53c4492d296a38418ea3240d91228994720c5b8a710e204548f7296568a28cf214b9)))
(k 9 25 0x4c9671233246787306495a8a9051b220a274a511529c2a69895f3162244e949286564c294d27a0d29392d30456c5d949286294c588aa9eb7832d2720a51cd18d92a650c67956091902a0874a8a29c4c8a7a961762644899e28a64864a6259cb90bf9726bc658a72ce5146794f2629d853c448d925a534b28499063dc9e9820d66486499e21c16ccb22a28c2fe8289b2b45c8438f720a574a0931312a28658c148d290634518dab1827463264d983790558c6a8a525a564a3837976c689120c14d9310516c245530a9aaabd85188311f4c56b0c950c16d3d05d8b9182949052764b467891282255450a88892aa5954120a7485189695d4a4c986a922346af85193250c4995328ab089685d9462e4504cd1553dd230d525aab8ac84c4b09752ec48d452ce6a93b2862ca6586793e276a38990832dc3557127a11f3552d1820bb4b45c8c12e653cb28608cb49c32c60a761825b8558c11843053d19e8e8274a513621c5b8b90a533d4113f27682a9244ca9))))))
(br 147
(br 114
(k 9 31 0xd24c831cb31a250d6333e26cae92330644ca3879296409570cb2849d11a1328f91d1411664888f89493a548598a91565284f9922525781fcc70d63445992f1065b831cc28d11362cc5b9554a45593b24a4c4ba8a523a504a392f2e4272b194105b8a52746491d2b29e88f91244c579312466685b8cb08347c599432b2a4882852a3e18e948910b648caca7e1522ac578a50a2244a495713e284bd08316648ca389f0ce1f465959252246564b093b16b0915649893b28e8286690219c9f95d1134a41a4b32b42b48d0ad15948c669491224489b86d2bc1fd1d16109118c408993422bcc0913113234598449424c4a08552f41832c61f4ac89b334599325743c8bd2dc2be2dd0513f5949d9471665249189d13d4742ac893440a2bd95932515097855a865cc919129082844f8710ee47cd1a4226c50ca52b62b44a91b13a1365c8a18a619247d730c932c5485657b48cb184f9431161923188911b2844dd2330a2b4a48ab1fc32cb30469924c4a081cc9199220c408ab15a4a8348ab15a1129e97a2864e85653d136234a89471411ac8a9422520fea89722cc57c235630fe20c9c8adb062dd0531cbb)
(br 144
(k 9 26 0x5349b93f2962345541ac1ec3f8ab5542f641a3a608c18ae15ecb855996284638a197a2fe7a91f4a4891052445985f41dd2f26e3d44dd1d24a5e8a184bcbd284328751521c44299530a535290bd31657ca696b1165ed9b0bd2b24143e8b311a2a44f4b5a3a494cd8b6a526385e89548c415550a115f31c9b94d2625282aa6152950c2a4b32d6204234732e648c4889530414a8e8469825c8948a314f5cca59493368f97615d15d50c504812625349192f1414a4b991f2ec9293b32450c9f1764dca88a897a335592e657c1834a5372f2be9571432aa60c94aba2aab5894a464c4a492f27610a252aa85d97a33460a8225210a5549d94919a2244ab0aa685d8bf9562cd1f09b94327626c66a0a2fe508b925e928aa8a59312924fc5eaf24ec4f94a0bb2944693b4f427c654948af25e584bb137294929926c8468b097a624ac8aaa52254828a914d2aa6cca795f0fe4144a9a217a5585fc9f1412e4928950f52845e84f84fa7e4f4b98a929e598949566081d42cd230fe634c191327caf855ae620ca18ce1360eaa784dabe66c5596e1432464f89b0bd2e45592215d48c3042cca14a4438a91022944d89510657c27ca32e611a5c8948832acbb0b0976304cd94d0bd4a45599612a414cd8ab4bc9d89b8a7941316544a69662c29794916e5f44d88927a57c5ada32ee27ab98b99721369484f4a34ec2dcaf9062aa91a3a0270a651877196254458bb18227c55494ac212a5b85c9612844dd3d07d11e5485e8bb1522625c92f29453c3b9612624bc9d91d0ca28481324f7)
(br 159
(br 123
(k 9 26 0x68845ad25544e84c9825cc9c96310e3346a8c914213a559931b750c4d85d8599435a4e189d0733049f05b0ac9663194332c11626c658b92522d8d53265ccb18ab182d88b481cc9f1322e4b30f221c458a097a3244a84e9a250c4d8cd1b42ac598cb1a24c46495213a1592862ccb593e3685997a4e4c68a50b621c6a8c90d60da6589b19a1b8704b30b3504c89310a62b6504a393e1923985999626c5a4d1067304a687d1a2bd99b2b22e4bc9231761bc438891363244a9062b2a88b4a8617a2a2a08d11924bc9d96324629a555790bb13627dab0b31b4ad84f8a09668ab623622eca90b304a9662b4bd28627c5589b0bb35418c6897217664883064aaa176828b92a58d24420a1526a99b2f41acd12fe4e4a38991061aa6489d15b29a53c4bca394111cb915b27c2f4a0834682abe324a194d246564bb1362e53715f4a42e45486aa46298ad96b29a5044e93712a14ccb02993e08e5e95617a27297966518608771a228c5e8494489662525c8a50b32f45686091a4f841871cb32e6344b18ce4a54715517c24a5e9371bc2f4568a113225e6890e26264828d412542ac40936334d9)
(br 93
(k 9 22 0x1471662ac418c127a5cc296b19591661ac968831462844697a17aa1894952282748b494335e97818c5189514a46c4e89b1aab48af9522842da0a12920a2d2a08b958c3257315e20c2d8829660ab214a916150c2ac4a9691d2c884f86a92a6085585994650af615916c458a12a23044dc9525e91828c9e9520a928c812825cc4e89e9422b24a8adac622c354b303197a3256915f156c88b913d1592bc9f0b317a46ce9054abe2244185707328457a0ac685cd5f25e32417a82943634b18ac8b192f2f54129a22a918a0a3e156bc88a9d211f58cb98b18be46c2b897a462cd472445fc2cc28cbd396346b592f24617aa4ac23169b94d15b2c6af89195e13ea189188115c504950a1a52504a399125e55892a360fa2b450895136b984f9726c8828949470834f45654958c414572a22a222a5449c95d525230ee15ce99b334e53ce692535e594949492f65fca30a6ad91b051abe32491ae614a2d6829660772822e4418c925a27d6b0c627ab1882a9a2ac58c4b0bd3a58b12950cc7)
(k 9 22 0x5ccb19292963a458d0525e2b69e863851906a38a393e26c5788289b91f2ac35451ab23a428ccd192304578734541922f4558d50fa304c71a22bc15a518ab106448ae1a231c9d94126e4a4658bd27a59a8e1bc3b89f10e46cb48a08749610c74a4a6a7ab192f0598a503195263a7a354a6831a52bd85a494966295b31471064a4570d515e27c528cd1473445c86a9925185346492d4f451b1a08b30428c414be90618c5cd4114a638519a232458ccb47c47cad895346272505631aa1bc578b91923444f94b2445041128fa0a58c7492f64c2cc732742e455882ae621c5789917a6ac6b03695b4a543159252335231591065aca195633651c9f29257ca69412964ed6315e15c2d8948d60b1a0a6383797f4a44a4b925e51c2e4710c61dc2b831cad0c72ac5ca3e17a57856cc723e2e4504ad334a311f2b64bc608af1432f573106a393d2e6254a595b25e23e3b93b15e2c24a49f0c72949b81793b23e11cd10e92e42948fad62b229a10c565470ae828b925e559662822b22f4a19462bcc90594b919aa385996331c2ccad19228c579932864d851c9f10e2bc4bca348cd9)))
(br 164
(k 9 35 0x25412260a3a22cf7236284528609760c12a49f0f75341410da598953045293a1ea274bc97223a5645da2a48ca59632aa27caf85da3a5a4abaa21a4ad941276534474ab2b222c4a8448bb51c594a50bb1668f857c102c18c65d93b29a268570d627427c4589d0ee3d4504f70d22ccb093129a5a4ab96e2642ac5d982454d50ab1461fc3e87b99626c579590b655ccd0a513a4dc294bb0b92acd90a30fe23ab18871422a428cd506923aa6851a7612c2dd2313b12a304509222e4244a5051a3ec98468a92462dc348a51aa58c9d0e65cc4f4b30a51634746aa721462744555b29a4f9431150559aa122a686351c50860d4722a5452314121c2953d0b0a8e494584812861ac8da3a2b65c88e9d25d860961055a2a4c9230952cc4546517249429a598b91361fcb28cd27a52860cac94a544bb364c713b28e2ac489391062ae254488c105193e32c4584a96e2cc989591b22bcf71b94e54d03954414a6ca7a066a9a4f4a52740a351cd50912951f0f71a413e6a95920418c5194b1822dc59a3a1463347ba2a68851cab92a354658a108615e31d3d0e61511e4a18b31020fa2444955b28c2044888eaa24a88aa6222a254a1861236544be88929a0aa9e8545231e45494212a609762b660c2253d24a284a19512fa438ba8304658bb20c9b9932a244a3e1764f54b1472362a2639d22e447c91a7602ad6128cbea8e21c6082f1474f451ce929616111c4493d11515421877296ad8418d62364951f052a8e45418d252a25d8b099326e3a4d497d236545233642948e86c95656ca387b14f20c2ecb30e61769e841a364ec5c9a34bc1b43987706616c244b308648ca185589f22c658af14609b93e518b7196304578d609119c6125e0ca494488449aa1aab481d9561aa2ad2f2ec1462bd870892ac3286a881152194bc93d1a45852f0d52547494d1615942452509da2a6086a8c11b51d09117f27cd93dcbd)
(br 104
(k 8 25 0x8520ab188288327aa39372aa948a52ae28628eb0856d475fc1a89529a182968a38ca2a2aa9b2105364a89652ea534aa97f2ae5cca196b246294750bd27a6949796b156634a38a50722dc4088d1aa252aa9752b44880fe3055b0b35544aa8e16e9b8872e648c8993d4544a491a62051a464e89eaca5aca38912ae565391291434f4454a6a8e52c979752b264882851a524f4aa836a722529d836a365ac58c3f8a31b2d08a6905166ba8949551cc4157312944d1f09f07f2521924487d27ca68812e44692f20a294a309e1463b85193652c398cd0c932c0a515ca328e27cbd182146294b310519256caf094a5e454b98a3aaa53489923286bd8a38ad27a55460cc91294c451c28561455690a311a1374a4b290527c57955364f7)
(br 99
(k 9 27 0x30a6084387d13628c1d4890b728e1f43495f20a6aa522ca5c8791413a42b46090256452826d43324252204048bd20c4f89490517a234b087d1d4a19591922b4ba9251ea294a112217a2e44a4a085c946288ad10517a50820d416044e4a092214128c658b90f62a4c094a226138a386312c504c90c91523545cd410a3544505131412949693a0a3946a0851a4a1124194f2041065b93712958c298559023546493b2e66083f851a763983488d14f414408a519659a3e4c44a42ae5ad135042b5830ad282a399127a1822f50513d56444c4c444946304d51410bd3558d1052525044f58508748c1447316628e3e88293a5084e9d23061444e9928a8ac88257caa9650952a54117256cb089ca460f4286a090e2b28a8ad93a05c9462f4891372546b0951e42f4e91594941d2a8959534354b292d2824dcaaa5228221c529812c21f43991529a1a492a0a0923a456a7a27a324a69a314620a9c87314a4944f5731635044145294f29a324a0a6e28e13a5343f9564954308a91a5989c93d2826cc4b11512a9194215b4142a282ac651ca78ad8a6a0ac19751051e456cb315b21c51d430a310651ca795548c50c32d5116648cad99b0fa53ca683525428ea0905584749223524e4af95527a1f4568b91d2284528814c4bb0af9414dca78afa7a4c4ad8d095f4ec4c54d09eb1a5cc3f839aaa1585183f9562b85ad631b418d47147252584ad87d2aa252cd94d25a2c6a0925262418ac82b94a59858d412aa59513050b3229492839a76a1828cb188e4c46089f1592ecd49550c651c3f8cd48cd9)
(k 9 21 0x15618241854a825a4b9873246584a88b192250c4f4a38892622bc504ad0bf946a88c1454454288449222d89e9920822044c52905b946548518a21522555117b28e7480571dc8128c549420826a8154a12cc284c10a32ac458a189ba2a5e4a3822505494a794b29a4bc48d312444bcb4a365d8a08812823b88d0bb254478d528e2ac5c85c8ea22c598508b92b41449f28c6082254119227aa399b16353c51d8313d5cc28d2513752c28c9ea861469194d0d51812e4748b6116634288a144d7b095112294408c913e57c5c8b08f212a5098b15e2b42e42b4a311c284569411b42cc208b6b49ee1472ac648d555c1372cc254a325e51c630f620c43846a52146584811122e41062f88d14623c0da448951462e43982727c598872ac27c4a88d08f2445c8a310e4c4ad14a15a48c2887b15928c3042f091b16584410a51943985189f4dc20cc901395627cbb08f1dc1a4438b92a228c3e9314a4584448832040bc7b94708615cac8731252764bc40981282368399765988e0b30d64f85c92266c278239921121d859823afe4ecc12bcd9)))))))
(br 91
(br 114
(k 9 25 0x1fc4e94250428cf531ca19252965649085094e4741023e95211f274a509d26c5788f85198e4944e94d12a0ea90850a36454284a1a0a26c2f48fa7a474579761560ea4091b2769782f4f514e50c8e92525e2a457923544498418104ab18e8e8812a214c1fd2302f923264409262364e846ca74bc07d264a4861274638a79061248d8458932043ca3e4c49292133428c2b45189724619a7aa8e27c5285329e26c6397217a14c9d92f0be1fc2e4549ea48c2a47732e0faa78b327a1c42e4ad22a20a3d49e93a25e348af12626d2912913b29c102928a18a0a6e948712ae2849b05da6ea88585294c4495730a353c4a47712948461c54cbb4f44f42646693d18c334a59452422a45088d1322be45ac20861987b2e68d8ac8cd12a484b295127a3f85c8a74bc26c4a8a114c4bc2363ea524181f54f09926c5195119a2bc9314d07d4a4a8a460cd18c31c9b14224c418aea46564262639462b2948af45414f20c690790ae1b49d17a4a44bc9909528c46c4e94e0ee2a8484772c63e81dc7d142178918c74ec12a63aa21762a4531728f99215a2c63f88ea2a3245789b10533458d3727622a414419312425849c94d16650c429291d41ea8f94215a47ca9172294d1)
(br 144
(k 9 28 0x504598a313620c4f8a187aaa628c5cca095346c5057111a102a784488108126d2f12f1eaac846d435340be978a9a6ebc8a507597a4bd052ec2ad3b22615e53d231a22e41549ba9e498a71d450d1d28a1dc2a8a91661440fa498af23450c3e87b11654c9191328a25c598832044dc8993b1666145494510a24c9f09f1fcc105993b11b50ca99232265c4c11a4224a113608b1f4518a910a3ac0ecaf05a0f22487f32407b27cb395312e23648c979064745098228c548b328a2c2649721d61f44149b94e5e89b89f17a7a8504af94d23a09e3aaaa2845e93b31c27c8d8810a71923e84197a1a44d8c70a90a92f4968853d414682a5e1a92fe4298527a3d5452ed2915302f92954c528a7992978298c950420c94afe153304648b93263a4969255c44a54d17368c53c53b062525182a6528949ea5e9731923445caee08950454cf514aaa84a9660ea53d050a6aaa1fd132768f844d452a61526893d14e9495f2ae4183e9261ec25d4f09315c5188b12947c5d89b25e2544bcab14a1564bc9497a25e828b999f2a229424c2f99714e2957b2465dcb39411364f4aaa3a23a9d84289f1821fc3a89785317a27c3c87f28c2844f89325e578a914e2543457527a1a4c93dc1950c24f4c48f52a2a994b26ea095f2ae494969430a94744753b336192bf92f2465c4cd)
(br 104
(k 9 24 0x28e4748987d2aa10a3a90504686910a27ca92a67a85495e26c0946a8c18fe1161fd4708c4141fcb3a263d9231461aa13c4bca91460f49e87a93d2c2554551021a4156608c71d44286a8c141413e5c85795226c5d1130c14f55304f0f615ca122429e4c46489f12e6a8a386b226429550934f41a8aa8aa07d225050c726c0d6899721360da5c946ae88e85991a25c5c8a512a28c12a8e8671ec1ecc90cd2b428c234499131fc1fc5714723658c9708c20a8985f1ac0e42c91211624c9b92d12e2cc448568b31561caa60930ad18c4e5131fc2d923166126258bd86e53c1fc6d18e2247503c91311d334c68a324d972768f8368369161ecbd0230722cd4917115510a1748e9050a326c8911354c2e4392da3245689ca3e20a5782d8ea2545e94927a335512ae0890951d46315e26c5089f0ab20a3049693124c5188327226e3052912944c27c5183aa0a1468e9454ec44c9c94923a9189e92913e4e449aa612620a24c2c68e99a5157110a17431d5308b5743347f0972f41d4af2b41d48292d2725243f8a310a224609aa0638ea4a4a291d26c3f9231462bcc945415e28aa687517a9195f29e59c9e854cf514358c9e8988b1ace53c9e889a8624d450a95545754709715c58ca9a760ea2e5390a191a1d4518bd1555941b49c9ea2a5714a42f498851a9e5d4b595727a51c9da2a2528289684a5451461d4b487f2ae2954727a2769c99b4bc41494836aaa8f85482b8518612e43d95721420c450ea1464089507d47c9e9150d2649490728f9432d225451cad0d658c3d93b14a14a20d1306328c4a45c93127c5e95703b18227d23093246278155290fa4c45752322c53c5487f0be414978bfa8e22cb3849a3ebd85188b26c27d490608fa26d15354f7)
(br 99
(br 93
(k 8 22 0x5d4208a348c41a8e5bcb28ae8695044d828d37454495390d657cb3851c894b44953d1374c428e9189b9468e81753d1461ad2914108911d1f4bd1367483b8558331750fa2f8509ea0ee749062b46042f9122344589d0c61415744695108c0a154cb991d1ea64ca88beb386b12328c03492a5088d1464184a4831f4a885d0d61b8a994929418c4b47c1e451d1f18523a6c4cd8d50a21f45297159c254a915148c4095f46c0b7942a3ac63a49293126e28d05)
(br 138
(k 8 23 0x8f83e9825545688989f28e4f44d87b224648e914715948d490a09311d44f54932629eb791b20c1129193b2a24e48291d55c19c418c267c9196132e2b4bf82f07614c3da8e4dc4f88b2de6cc259131fcaf826c751ea518898649134ecb79470a347c9c91d11f20c4e51b1ac47c2f62d68f99f0963ad414dca496525a26e8e9bf24a14629e59a8e306ab8bdabe1a312a519872269d844d1f23a64c94b2e1372cd6f11f46c4dc7f59c28e9889b0c94e45092508f8f52ee5647589b5053d0662822985689948c4f8c19474dc6a84f25215a3343e95519260c55c970962f6948458a661c3189b1871671fd1b0259167589f44c1f44d8952be13c4f84d8c62ac9d0459369d84a499139304ac9663a553)
(k 9 26 0x13950c3a53b29e254a08b18a34dc4f44dc25a2607711626c2a6a794320c104c9132899250f613c3c886054d551ea286574a885159c3387914d3543fb062191d09d57c750550fe828598791672ba9eade0830f22641dc3309e5bc5585d53c8d87b20a1fc20d4315c4dc9e8b32861e441a8e036a6eb398f32e61ca69450fe5bc8d95f28e13a1d5430f62ac298d611259c5c8c9132474419469481743f8570f24ecb79470794f4358a34a49291d4b460c2a2ae9129193105354f12a4499327a116599250c19129490506d12c6491d0b615a51c4a417d3d32e08e968418ae0863b8928a6449450b614a58c5055528e5148b192a9931077044916a093923a0bc1c8e90b617c1674a4929392620cc2645d44c3c8950faa092d2722e43886d24a2a47a84b15625c8e88d3348289e9d2418fe13a3d8a6892939224c99462ce12c8d96b2462cc0962747736666cb5863146898671561562fa6e2263581129484a8fe28474ac6204a0848cb188b14a11c4e86aaaa2cd5307f6cc5558f0ce26e9c841ad65cc48ca32ce898a385585312e64c89963224225232e659c5289d0891ec284c90c94dc598be1a351d051392522c6a69053262049898953c51c6b574132494a693d2a21b46093a312c98a88d62e2116a98a31662ceaaa822f48ea768f88d827aa38be71c458a313758c5985313d5b45454f2728f89f0d655c9d9312be50d49)))
(br 94
(k 9 28 0x51c5448e9769b96526218248cab84b1668a8b1abe52c176b182546329c359732be4c457a361464192d24a07748d2f1471ea46c928890a6a182bd2f14f17c259152c623aa088b25a50cf70758c648c519434ec53c1b4890831462cd3d2764c4a8a3e14e3dc9b93e08920c5782982a8da4587491b2462545c87d2524bc20c6d0bea284486e25eab829c8b3ac4ec5b0832cc4a49f08b23e8984584b0be304c90c10f21b4408550b614e6487d0be1dc4c8a10558d255ca28af20c4f83a9668a8584ab8a70b648cad0be50c9796316651c48c9f3dc152758d50b61491dd230c65d417ca72be1aa2583728614a3ac9f0e90b6418af12f1063ac5714505f20cab03724612d1b2ed530c12a45588514a25c4a87915e1ac1b48b13e1ecd28899d623e9187583945415e24aa2282ab9432242d8c91465143d4258a326e0dab184a93d32451ca513e1465c94325e1924944f8a508648ca8a7617c48ceb0e9152568448829823251529c13c598ad28628435820ca19124b8af146112338538eb32457042a524f4b09152be2bcba96b06b35454c98a8223e829832e64b417c29a5e16b47ca985b20c1124a9151460aaa892905b1e4458af48c28ca98ae1aa5454309f10a2bc3c8a311692898831aca4bc9184346cbb0c917f4a427c9da4655c54d2f0bb4b43052509f1925c8a791f2cc48d431290fa2e5133dd5d)
(k 8 24 0x129274978a71d225214c47cac94d1567a93d25e494f70aa8f554c4f8eb2ae4bcbd92559d3713e226419490f758c4a9571d24ec9787ba8eae8a388313e0bc299aa2da4f4671592521726a85b0753ac539251d24ec8fa72414514928d512a3ad1d304a889b14a2b423e6a8558a093227aa28f50a22941eea09aa23e9c8a126224646c66a8623a48d511311431765cc9ea3682851a7613d47c504c11ee1aa8e86a976098aea2ecd507aa89431412bc4f4eb27628646c5da0a9784ec354eb51ca595728a53c3b92f27a3dca993157c4c4144d54b54912325e3acac97914a594a893d132898308279ea3ac3e93d17229c7ba5254848c8f957304a39372760fa1d49520a3a43c9690da28c7589b15a8a8c9))))))
(br 84
(br 143
(br 196
(k 9 36 0x14e1aa10e3a44a9051aa17c2e95551cac8810252844a8a5105354204872465d8970d516c3a4b9276a2816cbb32c06ea29263340bd0bd104bb514515052aa634c58a5156164cf0128ca214c954c1762ac6593b22620a599a154c539220ca15a2ec6328c16c41491192334990bb1227b83189112e44c9d9d61415749e8990b65544992d59c14a4193a4e43f826459aa61aa3346314127a594ab15d64c5e84f553246a88598ab08225c3d94733c3249892d13a4e451ae2282324a11531554f50517d246948ac8aaa7a4a44f5051221669b894a2628d671531672cd3b31c4e4a092d2a28e8a884a57125e5f4c6a8a5d447565171554ac8ac8baa269d86489a2aa252a8ace2a63248e9656842acc1a7a14a23a498ad1513546493d2aa3d53918b20a324528a89aa1aa9caba0f6354f70d5274d113b13a5449c8b3a3a2ec948f525a255070bd2ba0cd544e289d29632cda94f2ce5b46a88daaa28ab98bf966a09791594e441c335414b419243843ab29186a9672822b2a894b2620a741d554ec32461483594575291291472cd3d0569d24f46699e2a230a5158b2c62824e8d116d53cb28a2a521569e95508346d0504893220a419ee9f80caa297b31a59ca88a12264ecc910214e5e84094612629c9104c97a9482449e94e4785d93a0a71425e95a13a4b86491d11a4a4d10438a51422eca32a6274898832e42748d8b933424c474d12762944e9667283dc0e57328252ca798520e20a309764b42144194a0c26485fd4110a2683294f10a948d0a760716353d0bb3d521)
(br 189
(br 137
(k 6 20 0x52a6ea9859ace52cb994f0871669486a9123dc3f8a892622c20cbd1ea18e518aa8b32729e859a5e236234b59710b34e4ac85d05f3545297534415124c45aa6344668cb17a828244cb19a3245e9ca0cf32521)
(br 89
(k 8 21 0x4c905504264349594f4758919aa26e5d51d16b5bc54d4b082a7a3d4aaa7e09328e48d372964fc75a8a1ca2d69f88b67427ebb8eb146c9a3a51c3e95d2a23ac52891172514518812e2354ce99313d5054f0c1151415210bb19e09eb88ab4e42ec608f70d1122272608cb2ce1767596f2420e25087924c13a688c11323dc7714e14f1949e9391321e44e8d526e2e4528279561f4568cf8ee678a307597637833b669789c9531ca204b18792424147b91d18e13f3dd7f0f529c242a799e5dd29)
(k 9 33 0x1d64e8979569c881142544b385b06e2644394119e11e648a71395244fc5588f076a3867aa612c32593149244414949830fe16c6a88f2a6568649ca1a291865a42192242515410c98cb485050c14747a93d28e10e9192927e2929c8ad0cb394bb24c27e5dac62e45e84398e2a217a488ad0da0dc3b88725e192498d508f33432c7f0915242b29c97517a16c97833cd51d25bc948ad10a09c5d57d0e25dc9faa6274bb0cd10e6881715d5531d25d8429929084bcd52e429e438cb31c25e4893927a5cc9093f28e1aa5d84897a1223443f88f22c668c72ac51c5d929282484a592f3ac33c31c6a88e99e3a44a9762a2648d10bb41c66a463184389eaa20c71d24f55128e4144291228421c8f0be20a4e8b90bd4bc3f9210872725aca797128e2543f9233261c49792132427a43ace12113a439053340c74e4978bd1aa438e528e4843fb0611a608a50b919a2a63a412d3d27e639210c12f45295614e18c478670be2943f93919a264568c929e2748b0de1934fc0bd4924c30466860a927b8528c90c6414d99a332641c949772b62b49c855a7e3941b8c19d6252b18bd15931c5251d32c53c2ba204a39b1116a794130a17a568f52aa14f4856b54c4857718e19251ca4afe0bf95a3a4428e52aa51d534fc4a4eb20e28ab18ba8c720e2ac7a8a54f44f5a31474e421c4a8e927258c9f8a12523dd232ec830b18a28c92965257106329c60c7f4e45e8b1b3a31ec582ec6353c4c84dd832ac4090505386ea384fc8320a4747b92127a1fc458adace52da70a8aea484a092927ebb89fb260471563348706e31ca894b14259c9b9475fc2ce439234bc2e458cab12a1fcbb8638b651c9b89f8deb584883710e4980ecbd1234fc3e8a11964a44c9831164845588f0b29aa524891a21765c822cc924c2f4a73aca3)))
(br 168
(k 9 30 0xbb554833549e9050c61ec8986531c1066386128e1bc4091a2827b82b4c711a25450ada18e5d4a393d0ba4144297a1533544799218e5984b09c8711a21ec8727a14c5991320a2f84389198e10e4684b0c717c598a1116a2899020d6b2724bc728b920e18ea490e344458b327465828a6396b33a4bc4c8ad21c898971664e4658ab33c5246a8ad24c4146787b1ee3446589317a3252101c55908b51ca597644c5193d2764bc7b8891261ca689072427a825e4fc8712f4ec919461aaa4820ce558c4bc4b1232ca5fc429070caa985c8be24c5982f8a38ad2f4f50ba97a9084999e32ca709520a194418f510a3944589912629c54c7a8a4976504568931926a8d108728c898cb1fc21c2243f98e4dc9793b19e2c6918931964e4a39d209526423a658c74147b8890a34ec28ca71d22aa908cf3345242055532261442863a8a54c2ed5d13225e6493f13b3940d45144084d132be8e523a5e88eace1464ec978892965b44bd1d56428cb38b5a7e2ceac89faa652c5991d50419e5ea2617a324449854845d4f71d21aa5143456710a2a628d3f2423945e8ba1aa1ec6487f2544bc9d9ea0bb3544a88f1322b44487b8892f41564499e176408a494e1aa498c9a9e44c18ea79661462ccd1414910ab28a4bc9e88d18e564b885eace504524839750e22b51d2525cc28c639a217a8985d9660e22b49d0ad32c31c9909198e344c90991af4a4930b994612ad192327a9f838975484eb)
(k 8 24 0x1970e4394c43f893142a298154cc294101c96b1eab2a7e072504e510557454d7513f564838395412622845586919257497a7207224415a1ca6257450959044122a7832a8241d491592ca5052d17113f1d610e638b91d22de4c843a36a0865a0e1aa4fc329650223d4838211165f53911a282508899ca192978aa8bb28a4e472a9225e2ac1b8eb18e2548992319a6093a096ae2504394744dc4152f4840d21fcc69595aca29a71d63345252f1475042b4c90c75d48393910517a504e514947490a7a19e17a25e5389d5141c4f70872ec32cc71676744984995513d51d1b11b11b4fd7d13f41c31ca301293d5145689d16604c648438b6634b28f52aa4588999d1fc2cea093f0a13d4609071169c89f89f9427582aa60aa63249ea4247529))))
(br 148
(br 114
(k 7 21 0x262a287f0fa0fe5642d93b0a74bc4f45315e23c4f49d126648439a248c324a2a261a25444d8af10e4ecab0bb2b448c2d8a29a2598689122e41945d8c8a8246c5c913061224478ab2625e87aa62439021649e8439765e8510e23243f85393648c9c8584bd1ea2e4c78510e21bc3f8c9246328ab11e2241ecd122624ca3)
(br 144
(k 8 19 0x5fc10222aba1645b4a792320e919532b21a12054329646cbb5141165dae25f4246bfa6e4f417632c8118e0d468840982aa85d8afa862e87d14631d8517f65c27d710e22fe68844a9e2829d8b341450c5650506587aa293d16746c514acaa222c126a2a0e25ebe84b91b5542ec5c8bd18e214a31434ec5149d9668e84289f18e7a821c810a72f4468d0a0a474be93d05f15e2ac598451ea1565d9132aa28446926418448a70428aa33c8107a9763483d4bb19414e11a5d88927a2e4678b32a228c850e24ed1d0bb2f56104090a5741a95504790a2c2408408ee2824d9b117ae28478b09025b45151d1eece8a294e2aa514c11450b42c24295d18229c650cf31cc9)
(br 159
(k 8 24 0x13d15a5f52f28e19eac94f1434f4b189f2762cc91a8a15925ea296527ac2824d4531248d2d0eb52c1b4758f22ca7b8174214419021bcbd13248ca38f713e24c4d8891a251868a722ca042a8654d2f2b651cbf95929e58c9da8a2ca3c9230bb13d594a2aba3dcc915b276634c48a2a861929b97b14346cc79230c941c4b479354246438a327a6384b4989aa48c3882899615a408a10a32244e8205593ac2f45397217a368af13d2cc3dc518d534451cac98e7a8bd862d8f2fa2cea394116756d2f0a32b6cd8a3afe4e46393b13e58ca789c8bfafa9b8578c11d62ec6397b28a51c4193d56505)
(k 9 24 0x1b41b4208af1026344c84d9aa3d4ad17213a6089792320c20c9d94e25e6349e94114222cb39472465d84149e8a70fa4e45788d2eceb1393dc5141062da8e14e75850ca2aa658cbb0eb4dc4f8418a71b454d3b06317d46ccf07948c32c6787b106898f723a5e8564ad0c1a5e48cbb28c2145188708722628c42a8a0da7b91d11e6487f1a12da4b4aa9892622a6b08a39322b2a19451474f4438598ae8f56844c9932a25c4bea9e2a6418a9976083414aa97d2c250d1b23a27654c9e97d2c250d5f08328c28a8993728e4b49e9652aa23a46c3b95b29e54d0504d99e27c6d1130692749906d3d418d5f1052be9d8599961361aa5d91213a0f24146332657ca78872363d84f88727a0e26497d2b22243f8d520c4ec5d946b3853d1314760d2331c14e564b3aba474a186127a3d4448c141c0cc46ca2ada60c21cab17231c324c99452a24e845897b2618e5099e31a9687ba7628a2266a8930cf1828286a9ee2145186a8feae80e4174c703928c1e88b12630457b0619c429120fe5146a94b27a28c449652aa3dc1a43d0af4144f04992f0dc4586a97d1b48285b1d62246382aaa21365186a9ee3d87a9450931ee32697aba52c82841d5d51c3dd3b0cf1ee9184994611abe85d1942ba1b4d52ca1f424cb2a8a1aa6488d923554518828aa8d5574579ee15e51c574831d54e489064aca51c6a8a315d2e4650c728e13e7b8899661f4578cb20a7a82f93b1169683f883a8a1666a92d1d621c6393b1ea34ae228625e9b88b15f46c8393b4749b92f25e89a8a52c3d89bb1a4ecb313e50c9e8870ba226154ae9470d521caa93d3248d8499821fc27434996182448414cf0ba1364395f10646cc708928c28c3688d1aa7b88994510628c2357d0d53dcb959cd1))))
(br 123
(k 9 29 0x2aa57cac8ab2eca89572aa8290314650c4a84094a23c7a88299634429265d531ea50cbd0953253725a1ea9d8b8ac2137554b910617228c20cd50fe07740c9f85315d22432869036aaa4dc3f8912a268481504276528a8992908c48aaaca2e4a08d54c416620cb912a1f4b88cd15e21c274695241726aa5a2da5ec989212e27a8bd891146544990ad9ea28cb68a4aca184509972765449687b2f42ec21cbb992264518b908f2f417cd5276a1a46192071153174a48c14149684090a2540c65d956324324831729089d272102325651053d4564ad12d2baa385d9aa2c24ba5e1922869da7a0478ab2a2a793d4840934153727a6789715a2a24087f121304524830933342ad73040a6ea58acac6182a38b194627a64851a7611233ca4a461761469b8cf0fe1b4968972766a8918d1a6e234aa89f0a34ec195712ca334528b32e41726a8a32ca4f4ba88514a5e855d2f2725bc22d4912a2a214a9d9aa5cc584a8aaa29ea38a891e292b687f12f48c5245853b19248caaa4216f5549c94b29e57cb6a820bd6252d0bd19e57cbd87f29618d3d40c504a49572e62f4aa96328e4b4a7852b1252cb285c8d540c9e9971635b44195159d1d141103354ac8cb0a519e598c10912641124f8612ca4f4bd0bd2b42aa254b194b2c2545412ca344ac9391aa2745452332513)
(br 103
(br 137
(k 7 22 0x26e0d5344274c68812ca82a5e18e9186a9324bc8d84f18e6894b26218c3d89f2b2204479772aa4dcc90a2aa6a082b4cb2f62ba4897a2a64ecc997b126634aa8a889f5c43451b57c25a688912a24ecae96313e5546383fa82b399111a2a2829652b64f49d97f272a28b92b258ca58d511e27caa8a2a5a29e63828a979264f51b40c2a210aa08af14126cc92ba4b45bc544c927a2344993e13b2a2a292d5c521)
(k 9 26 0x53c5bc514c936a9b97917a2825990320e28a9d8ad85e8a528228a27a5e25e524e90e929e5c4b795d2ae545550f214a6682358917a5e4bd8a8ac20c7624a529290813d211d228aa485d0e92943c8cd194324a08978bd0e44697519a2a2ac8251325249c84bcbd5956d48c2f45d9aa2e213e1222155102357b2b2a88a55d537206828354b2b12312a389d25e52c9d937112344ada5a08f4ecaa8ab4f41dc5bcb31a259d6f2da4bcab993112126166a3af6335371711c4525650e9504968bd1653121c46696f282918918a4923282a7aa209325e52cb0a6e214d98bd2e69e86392f4ec48ca889341c1d22a24296d2cec48892924f4528452aa09da7a598cd1922a8598a7aa2828584b331c544b912e9085c92f2c23549e8bd2da5642bd2305d51c5146252111e564ab20a334648ad12f1561228296605b4bc83af611e25e6a8ab2be41c4382252f2bc649261511225049c9a10f24846a92314a9d8b3a8e2ccbd96d20a18ca498e81a3a2de0ba544544e929227427274aca1e4ae84599a9189babe40c978bfa8e0f26a854d374149e95b4fc5c417658c5988b14aa29710876247487948c66897a820d55455d2964fc5450512f57c9d8c4a5a4f5310a38de17625e484632040fe2f9560de45898aee20a468990ad2f41bcaf2d60ee5283192f1644849e92f3246584885bd051365d8d10bb31e8e8811321765284d9aa2f6b281dc449765943386d4fca389099228a2bc1995a05b324cd02f92167ccb24c41c1a21a2a4a0a5548398f192594438cd2962ca9e9530816146315f4c4adac61761a20c6a4a5e5745bca9a422de458749962f6b184999a9181055142f926578ad9553245c8792f620a6689c93127a16c8b0fe0fe558a398e2be4bd2140d1b))
(k 9 31 0x3d4c114a1e4458ad10e2bc97a72324668649963441744dc5195320e6489e8648e5334568bd1ea17a5c89112328c29291939149474eb08e90327e6488126c4fc4a8c129646cd509b26e82860966a384a8e510a3d4a29392ca204ac87295a354a48a091d1923947a97a17a828af166a883251b0833040ccbd1462cc26d372b648d2f11b32ca709ba3a204518af08157c5290519621c5589c91d2ee334649471ca12329c4b14a14e1b4870c926c4b87f0e527e6589c9563ac48a3627a5984c91d3546892612a3d4428cb09654c5993f17a90847820a5e93d1922849b8c128a28ab894e2ccae93f1a2a382e8852062cc7a89f4846255b25e31c55a761a92c65544f937276a99030a53951305ea4654c658b32ba3949f88713e4ecaf9212b62e4408d520a988a193d1462e4b28891262cc4d89e99a56c438af156344658c72262952d01955130a5c45694118ea28810c621ca991d12f2f545156192c28204654144a8be98e192aa8f50a32ba9ea425cc5ad63145102a589ba72156b28b18bd2922ac3895f28a4e4a88c131ea38639722a22929b9aa1ca28a9e85ea420ca9c8b91aa8389d2b614a2ac6a8c113d47420ca18e90c74f547063a6e4e5410a51515152f0c70b198e8295318224c97aba0fe28a9e9372da50c095053941bc458af2a62864192f1025e8574d52864e4529411531d263820cc756c5e9220a1ace4dd3d25e90a361224845049eab627ca3863a0a53d3104bc82a42584a4aa2282b99793462cc414891ca3d4b19532625744e897a7a2869c863aca51d3f1434b42e2328451ca065484638e52aa2bc4dcb0a0e27431c9faca648df8d25f44bc8394747464c4394a1d66a859b4e2e22b651d2f18e41cb791b12f514525531d24fc2248d9ca22c354a295b56428cf50854841aaa8a3a4b4bd15108a4847a9420932925c4214514a32f41b83f8962364387599241c3547497217a578e55454348cbb)))))
(br 161
(br 56
(k 9 28 0x4fc56428c27e409122642049d0f2638af12652d2927a4bc8291d0839611366493d226244448ad27626448c3065c9462745683595e19265a5217652827d29302504324a327a13cab8912e28e850a0a728b397b282324a9872a3620c83851a464747492f1262ac82a8e1472e49196525e4fcb595911b2ac9889120a474578c91b448c176ac98e6a8224c727a6085142ecc10ea9486d25e2527293b2ea1568e96b0c124c5792513b41448850a7a295210ad91d27a246639ca4b4578ab1822b2908d51324142bd3f27644c952063340894bc8990527a4844285c94621c31c6f08748c5681d4b92bc274559965642ac1fc752a21f44389b24c2bcc94a4ab89119a294d10a128e4bc26ca78ce91a274b1907121554368919720ea0aa2e5453441d4aaaca2aa428aa959242b68304c73242bc6528e948688c925a1743292f4f40ad5143a98e4f4991675d41929192a2268184086d182485250609632ae51c9e8892ac8992f24a2444e89913628451a0a6c828cc996707f11ab287f28e4eca33241d4931293d4ba93d0814b46a905344a093112d40c27cd912e26c4fd252420c90ba4f90309f24c2e4811211a2554b885f12e40c4e8b925e204730c64946a93b3042b4951133342524149d9a2658659372ecf7)
(br 70
(k 9 33 0x17a474a4889226484488e50fe3045c8c70bd0892ac5185ea7e39431c81136324324af0a218e2ac7a95510a908368c70aa51c509721422ac9d0c708927ca58aaa4215a57844ace60a5209f4a418e9497a2442c8810fe574a48953542845289b146544a38d515e25493052894a6e639490a348ca78c10f52a24dd2115918283894a96123544839472ce4a8638bd4f453ca38ab10e54cb395f29a5946094b14a4f49c9492b62428daba0515210ea5942f50715d2927a56c9294b2ce254a48a54fc4843ac5796b1374849493f10e15cc797a2424a89d2722944d93d4142f653c439671592bc51c130d63241398f27e12321ca72f4585491369783088289b236908a39422049f9070a148c2bca78ae14e26c790c925428c9d04d98e5686494a12646c57ab67297618e0c91725392f12231d4740c28e5399a0970832744389b147147304409569485587f28a25c8996724c51957122324568cd0672f4ba8a534428c53d211463996513225c5396f4bcdd99728e27c9d9371753d49c93d15a2761269b857494494d509720440d5b13a29a5c82ec574fc40ca510329e4f5131363341724f82b97a4bcd10bd4a4f71550bd2c226ca78a99a20a148d7f20e5d454d132aa58c165710be52d450ea322106638752c2b3883a7a13d59c4094b1a23a4ba8ab14a2549b89346ca38cd0579712ce534bd14a58c4d8c752426e9485ea7e44cb58a529a57466a0a1533444a94d34654414ea2ae2574a49574ec28a6888517652cae87514a2448293d28e5252f0a4a36818a782f4948a65ac8394f11219463894a4620e2f44aa9a2145357f1725d85cc4d90724631cbf8b929a17a4a97617d950bb1722c8a6ae22e23a8cd09b9822e441c53a52aa8414bb17148ca6aea17626e828c6a5e5c42f8d1172334a51550a52e4f727a14f5c4a6a76146284368752ea2544789b2ae29c578b097a28a5853b14d2947b8638bd4f4c9484d9)
(br 49
(br 108
(k 8 32 0x51a46a88f72be5a4b386d29658c4385e9825c4a28325254ec4a53d0bd4c42f52d12926e3dc6694b13b59cb890217209120cbd12e63cb18eb1462ac9895f4fc27c3a93b19a4f4639672641d29b95f13659c538ab504564a993f4144986fcb397a838609511725cc4993d15a818329251362ac988932c651caa905206505490ad24a19c828750fe2744b8ab2763049493d0ad51c668931369784089d26e28c9508309f4a4aa89d1362043487518e2ac978cd3441924dc81137292a389d1d627a4d8cd2820ab51c9f93d40c4a89ea62176918559a2262344929268d8102194a292527a5e8c925220c4287d1d65d87511e0bb204979560753045592613e4b93b09f31c19227c3a97a3ac4f4951261f4a313b3443249b19a05390e224478971362f4812e5210b884795a5e92119a15a6489912630513)
(k 9 32 0x20a27a55a3a4dc5189b0e61829d9450ad564c789f10e24c394c92ba54c59c24547494325211aa13b474cb2621823949da5e20a9f94e344494c704aa6e4f4a990527218e5451d1262367284a9d64c4a78378a31ca97872a0e12f2f46491b13727a838c124a4152115128e3549890524a4f890a7e5d89e82f54729d2d02e29098329a12c4fca695910a53c8715a224a091d1d61fd51126394394b918227425451cbd1964fc6089d27c17a4f9aa26e28aa798e07f484728c71262f9762646693b48c325130611212f4a385395618228e539250ae0f4a285189f324484b92ec4848e9552723549f96728e17c3786726221c648da26c2249f9211473049709f97621c4789b17220436851a424285395913632409f224693045d95a1923047f0a70fe17a6093208915a1f4c124c2966093a0ad2044f93d27e2ec59c9d91332446d4726e48c3055915628a518448791829098e17231e5e8790de2144189b0fe1562f491996083224bb08915aac820c8110a23ca78a593a4f4ac85d98e2f43e93b2266484c926728638b91712a6484438a323a41c2b56708510221c519512da5c8c91071821d493167156ccb1e4ec2b4204b91262b85684e9561e84f97a68a521921463049f12a51c4380caba89f28c15cf527a27aa38891825e8bb85349baea4a440857484ae891a4a20ca395f14128ea48bb8572be9f9672ecb194f12e2764c88293a26c54c9f9490fe4ec4b8830bb244498991369786082ea2649692928d7127a224a99632f44da261612f46a9051323044189d25e4b4a389e926818cd0649472e49792307a2743a8c119633441893344f7))
(k 9 30 0x4a4b1b6656c6cac661c6396766c968932d660cc795314a59426e364b293125a39a825342f8b1a3a23a5d93d2ae1751ee9ba8e0d11ca2529093d2ac378c90c72de354bb12e12ab385599615649a36090a52475b32061927292d19a2c68d85f41c192484bb1ee25d2f09f0b3b8e909032a62069285da362526a85c99a32c40cc71ee55c8707b8e62ec544e515a32d230568e510610e4946a87531d292ca544ae89520619a40c63a7a4841aa949721725285c9b28984485288393e20cbb12934428d471474f414c4fa0a11e8e8449aa176488204bb18e648990689724e89092f23a44c8d88f12e2646889d25413a509961a2568494b940c14a9092315a30448c9f29ceb00d111529274c91320c4668a512a3642e4a710e52420503009cc928d470e5172368518af4842429493d0b940c2e4d1122414a393e1a26a89892524213e949490a54fc498af2b2254f70810d9282534aa84fa3a3d441ca52f22529e8f74844a4e515a2744a5471294b432490a4a11d2ca7294128e21d1b09f0e6828ac9712ca51ca8a92354bb11d2b22949088109f14a6c8d51a24a4ab0684811562b446d474a42845d14a24a24aa3894a36236a08a0a5a15a1fc4095944c4a52136451d1d0af82746ca389511b14c7495915327c398eb2c663cd999b0435aca78a32ec0e53f0a091b364a39393364b43652523a8198e4d8bd))))
(br 168
(br 56
(br 114
(k 7 24 0x11f0ce2cc3592f13e4c8a109b21c949650ea1ec2248f8cd10e5c82cd292421ac4089f2345182e51f12951c458851422544690522a2884489d34427c930cd2bc3353d0579728e8b785ca522044a94718e47cc90870cd2821264393210e408672ca1443a8c923a6584bc5c8a120e1464bd2323e6488913a2b4bb)
(k 9 30 0x1660b948c13a8289908a1e4508852cc2cd5933c3a43d48132c10259859996458b884f8409b22853f2ec1ee8a8a7a464f4c90bb12327c9517109d2cc649aa3344a43d42ac5fd59236828512465942b529272a997509115a518a989192a4f44189f0e64c42c9291464e44893212a364b30b32a620a7592975428c1fc953242be4a9760989764a9aa19a3acb914511b2549e95f105494948b58fe0aa704b9272b38a392316d54c928568995641ccd502c95a828919b21325053b07909b13b21cad1236a47a94f27e415295c4c723a1420ab3340c624ccd33c2a89d1053ac4895a59419c205412e42ac67a3a1921725685c99a4144d9ee0f72b4494919726a86492313a46c950c92466c95909120a474204c72b2354b327a122122648591463ac248852b22848288913a3349e95e8182b25f59d51427cf50f213e428750cf10a24c57a82176c48e9141224ba859a0a32c2accd0a12544149124a4f42769196b2fa564499611024a49e8cb12a8ea422b45c92f29628cb38a29552eab88d52fa6487f12e26c4bd1b11225e5149da3a47c33cab0af56428c918b931c2b4578793723dc418851022244f8a325e4750511d31247d21064a3a23a82a7a1121fc9508e95a10e64921122658898a330633a28a15e8aace10e6a8b6a7e2e282826d67246354492b45148a91f1eaa992105690a468474612242e47b4a44a4214b298f2e49195912a1729093d36428c468c715e4e88e88d27a5646c8f710a2249c89d1725c4cd1290245b91d5050e6514ac8a291d2724f49491a28c47479102122429650793542348e97214644c9d04ea52514d92ccd1))
(br 70
(br 104
(k 8 30 0x1364ecad23a40c39aea63c2b95b24621c9e8c7ab21fc338555212ac45864942678950ad3dc17225c458c74a49e91d2464f8899d60aa3548e8611ca2548911f28c5d4949b133a44c91921145534518850f72b26948d94b0f2194ae8852ea254ad25e5249e9b211625c558911464bc19d1f08f8aa214ba87912a3d5590593ac47d490d94f44bc4ba361d42152111f2926a91d097224bd06797231c7593a0cf2144884d1052525843a8ae35433d390f2394244638f52aa204518791844bc9d27a23e759491051721851d1551d6585212cc166414910822244186f2524f4308cf1aa1ec478670b321413c9d0d61743c89509127c3f8d90e628c9312110547ccd)
(br 144
(k 8 28 0x9491d0fe28c53907236a291f31e4dc9192f11d2ccae95920a14963cac85b2fa48c41d4d0a12144bd750f252c8e9761d65d5711614949e8285292d64bc4085510a5c4f514d254214112b5a0a13f5ac3a8a726e4f56112f2c2a685d9295f453c8e91327e4ecb9ab229e4dd232e22e2748ac92f4945d42b2509767a97a1422466393b23a2bc5392939420a5d9263342e4c793f2e24746c9752d64f47489112aaa826c19c8325e08cc788b33c6c91f14f2e648cbb0b08595bc1d4a10ae2e4978bd11e5785d8579427282bc9f14249829e2ea8a6248f94d0f2244ae93d2761d45e9753ac2bd250508812ec4d92a17a41c4d8591ee4f49d88f18e2bca312f2e64f47293f1262ec9289517a1dca719d2764a4a796d564c9)
(br 40
(k 9 24 0x728c758c4f8e5292172245252c246c9f8978b086ab585d51d13e9d88e84225e474851d25e89509298e4e88e99a1422e82e9710e54bc4e91b1724c8408bd12f2e4d513b13f0ba2cc25a3e44c4e9612a63548da9a1020bb284c71722bc6a8994a42e4638b310a1725d88a93613e1fc3c8d9252ae8639462e215640cc72742244bcb91d23ac458990fe2147a84e0eb28c5994217a4a8139ca0d52448e9591122ec639051461764e8950672842848b10a364810bd10630e508d917226e7b90325e1ac364e912c31c4a8531ca474979031744548e99aa386a8164412f4ac8790bb14e4485d90e11d2f45d88f2bc23c530833a4224d907925440ccd1422260a62cd4d17a514a4903149474aa8d52e40f61e4758c71425e8ee19a7282f4bb1721466a8f720629c53cd90b091e2ec3b8a733c5c4a68d52cc4a8adb2e0732f4e519a132584448d92bc31c4fcbd19a3942f4bb0bd47481ae6c386a9610b92f45788b16622aa78851d217a474ac9222526c85d8d91dc2f49519a17a728b641d230598e911229c8e99e33493)
(br 48
(k 8 30 0x75ae23a4448a11cc5186525221c4b8f715617c758a70ea4f4244b3123224138790bb1225085d8a112c3ac6a9020e67487b8a314e6482252527a8e8758a119cbd0319922cc9304999244c448870bb19ca58911661fce50458a31762ac6a97a204508e91ca4a8094338a714228cbd5240bd176569223a426ca111312c44d2316f1cc44cc90748ce4e810648a0a6a89496728c40c8f0a117c246508bb21c354b310512a2645093f1662ec9491f3acc713b23e3949192f27a1e4748890b62545188105b2bccd)
(br 64
(k 8 24 0x8282ba3e0e52262b9714bc0574148396b47da90f719e5544f96113a9d856a462e42f46789f9762e415a5ea5e2ccd519a02ba468a92f18b4ecc90648ae224568cd18e8e848c97b16684c18c599e2e45586aa9257c83b1e1372f4ac9132762ac51c9d96529e48c428c947c83853a3a3348b0e50bd28c598f712e26c5587f0ab40c4f8c70bd41448c930bd33c31c9d0c91768e85e8259051365688f14e2ccd50bb0e6448638f719e3258f19a0392f4668c914535491972928828515052f4ae9b217a574bd25e324a289d2467591305d97a20d5319e5541767598e0a73ac5d0a759c4947a93f564428758a7362674aa8a31ee1e4b305e972b891d1592b420c639131ea3384f8f72264bc3f8a31122ac930c739529)
(k 9 26 0x1722923ac6a905146564c704e98e5592f08e9568185190322c40caf12523e4bc828af23a538419031dc1565c905164574a49661ea5644294522a18e828af1722b28e8d52b4292829592ba6c8518518830ce5687b0831ac39845a6e17c27e639371dc4c89708715e7b88195627c1cc919660ae16667a7612333cb902b865d252ed5929246c8e8830ce3ac4b0929723a88284f9721d4d91925e8828bd105274e50c924612c4487f1722bc5d85d8770be2bc3f8b912414e2465d8a32ca2644497a70457a7e2746c8cd10510351c2ed23132272514c90c917cb298e1d24149798929a4e41542692920a9289915e595ad10525e3242ed1f04b29ce50bd0bd3ac6789f14731c575050c720a28d291b23a833923524334930ba25e5d87b4f45797f28e594d693913e40c26e4bd050c751c898b919a9288f8a2a4a6485e8c939415a5e92513e40d1513220620aa392f46c17a2a8750ab17a2c9ad06f33c124d917213e31c6787f172c789d15e22a514c910a9486692615328e4ed050aa4bd490c7175a50bd06b28c244e529224c2ea961d618d1bc4f8f72463989b0bd244558af1722740775644b28e1bc4c98e0dea494b126214b30590c91546c8cd20628e9791311548c41c9f0ea394a492a0c747c41831cbd19a9183993e27ea99070ad44c12c64ace27e8184e9291724e52f10324c51c2f4730ea3ac2744b10a24cb312f0c748c31d1f11e1764e8cd0bd29c499ca2464bc9c9251721fd4961ca1))))))
(br 94
(k 0 0 0x0)
(br 77
(k 9 26 0x8d9210baa098f1ca12622653c9b961242154428639ea554811551bc174e54a444c2053b5ac2cc6ca8e1022648da6210209f1d4b9146214508598f624c579a202ea52be89316746c4a46f19a51cb5a2a12119a4545690213294ab219e31d250b999e27a979252062542bc4889f1462b5150cd3dc19a5c94e276838949ca25e598639768e8931e4b31d4688a310a1941d4ad12a12419c6106896633c9110e09333c338ba12a0ab2cc679221c8a709d0a1184cd0d112a4485097619e2ec56866a4a475590499424847293b292474688929211b2488950cf2748d8a70ad334810ac9562244f9d6042893116508811062244f92133c4a8cd27640c5391d14621c5101fa2a28c2886f2b2644398e525e1ac448931ee29c4552915e4ca0a0c70f2204518b1a62252979754dc26294a76276a4894a3a122224a58b91564bd1b11b254344f720e102494379591262746391b12a818a7354454a092523a4a46c8a70a226429d0312f24c438630ee1224f88112a22a27c3ac8125e6144549488b13e28c8e95734425e4092a23a9e84a49da2a51cac8cd0f22b26787f11b2549e91d31c574d92b42bc5089f12690872872a5234427644cc713221c9786f27e0a240863a4a0ca2644093f10e4a43c93e214cf16f40c344eb0ce354b91832d64c48a92528e46c0eec194d4bc2b24a52154c4f84f92625e8e89b9ca26eb19732ecc9)
(k 9 42 0x6b31cc582347ca694722a4f4748891412b29b94147ca591b28e4f49793111f25494823e7299648c8d8672964bc2289521c359321d48e8a982e843902334cb23651c229a20ea1b8174c708a3a43588912c31c970095ab252639062527b8669b20832448f0204870ea6594610e5384099e1412648e8d1146818196a9a264f863929154ad08735431c9494725e3343d8a31aa33c689ea17c398508cd2623949288295910a22413a72902948409221ca4f48393122a46c9793218e67872a3a2c64f841812cad33443a061226a95619648c8e88ea3e51c48c3787b29a51c4a94227c688ab0ad4f42ad2912652c5192f1b27588e84ca0a27c508a3206254918e552431c2a629cad2ba668950621ec5185112934421ccb0eb27c2f8910e6394c90a148448425454c948872463ad21324244cf1122b427c32523354324830632ac284930759425189b8f50399922b52f28e729492ec27c214c910647cb595329a41c508cd2ea1e4448f50851d4989250e90e948c8991f31c4a5650c90c748c40ae2246978648cf25e8185592f35428a81a8e1462de90a3a10220e6a8c726e47c5089d242a4833d2f0c947c28c891b21464e84398e26e4f8bea266887b91f2921ee6a93211327c538a3091a5210227c509762444c8cd23e6484e91f344494ab394b9)))))
(br 77
(br 182
(k 9 27 0xab564a98c94dd2128a948bd92a5ac54d051ca55ca39391372428e94913a2529685c8c93548184552910e2744a92d2422e4358498872d64b46a9ee6897304c8c91b29b8e925a2527b93d2425cd31057854d054a4245211aa1ac24cf719353424d1d0d115348583129565371594b45056b059929102565370569a24b440ac65ac988a71723a5472e620ccf13d2425049f94525a5e47b89d2623554b0bdade2ac2de688ae8a1242a98a0a8a4e4344c931668c1eaa38af3526344c9411769e9314a45c52d1415aca597305c8992e6324b293d33d1d0d55242622ec48aa64e4418a325a204b996b29629cb39494fc3449513d40d2f0d129a4bc6499a0911054a45d8730d52044f52d17214664894aa62d64a53119a2a65ac96a7e252908ab91d25aac9034dcb998e0d11d45998eac97d1aa24d291ee4c4ba9570d112e9794b2b4504912be282454831292b24bc498d92ba244af9572965e4b2a0a18e4a8252a987329a52c9899e57c4a8f71262444a4af8833449f0731292744886511e22c4a95e126235030c728c4a41672b4a9a521e44a975122564ab8a327a6894b3243446399a192908e544c2e42844e8832c64e4a388111a688a099a28281868a3a1a26a87712a264728a489c92920cd9993242252a993126e0ba6350315369cb991331d1b)
(br 175
(k 9 27 0x4f89d12f364c910a3247f0e43691d1b22348295734445959141394758f7122568678730962ac3284311e11e4989493a13a7287291d25e668949ee236244b294d13a5149c93d25e495030d1364af0cd1ca20a68a920ab15e8a9591b24a86c8569a2394a31033542242049f29c0c9364448932bc24c9f0c61dc818951a25e48287f1223dc13e949052aa23cb886319a1dc8e8a7116678814842b42b4d11ca5289792123a2648982de90a8267890a523ac156819aa09140ca328e0814a44a47b1394bca3851ccf474475573441749495e27e2529086323a5cca396332440c235290fe4e82a64f92529a9094e10e484668a3394b905053f26e58420d2f2ea12aa69a312f5cc554a31ea1929e979484b28f722a274564a590722a7287295349426e4c4e5236a38529492ca51c8a93d24a4bd0509e840adea98930732a64f9632e651ccf0b589f3245ed4711658cb992f2925c456a3a2a66a97623a13927e1a2829034dcba8e929ab19651b262cb595711d4544553112954c40c94a422a640d252e616f40c5592107b4a42b4a3946242b98ddaa6294484b987733d3b106082a2a9b8b923a494b993119e262a99211554a4b58a514759420d3f46cc7)
(k 9 28 0x28227a648cd2e2584688aaaf219e7b93f29a20cac8b90a793731d5329e52ca3b4228c1a53f0992ac5387b9372e44dd7102098eae8829761761025c9ca1a14dcb394527a3949f93914e2ec6ab121aa1ca4ca9a1ca192499592bc53444c5995e2852113f17154d8b13711562c9094529608c0e5390394fc5c9a20c722a2045084e5453254f242194458b928258c7b87f14641a52282a48166a398e5cc499652b22ae9f89494754c41921292928929212ba334a48e529660c484a312a8383254118e81858490882851d0559c5f5210d63343999e64c484a30908fe948c197512a69cb59055c44f4a39ca1713442ed491ca334334934541f49094e3dd371065cc81a3a0c70c72ac6798f15ea0953242494bc9672ca2e44f51d20e1a231cb395522658d290aa9d618e4a56324a4fca98a52de24c7296711535440ca71921a2678a9972a3a36059957284468993646a8832e24742cc911572ba364cd28227a2e457a361024a44dd9b20a4744389311d18cb88671061b45590319a245210bb1664a84a5213241662b46a92509620c668c912aa987f44c2521fc448a51ee09d2bcc90e46694914719e5c851a3a192474a79050b351c5192210551cd911d55c2e5213452f)))
(br 70
(br 175
(br 60
(k 7 19 0x5ca523d5711722ec63929112415251054e451d910912929794d10318e8e8949ca12a3085c8ad1764bc8e85d9ca2547127a12651c9496d14947481848a2a292a688aa721147293d09f94607d28cc720624c1f45688911e578c215a2bc5c93d1c56111d344524b88752962e4a68c92761928e93f1ea49412a64a7a172948e50bd34521)
(br 210
(k 9 28 0x1032a665cc7893494a795b29646c49490976242a697f082af2514ad94d364494c92aa58c46cb1b0614624a40d8d2aa58cac94d27e9e89ea0e0771827b89d19e24c6894d236898e505e8cf0813dc304952ec818528d513a648a4a360af494ad0c956c2f53d05797a8989e9a23952f0f72762ed390e5272b284151b2764f481a8e18e4140ea5191320a58cbd15e2ec494e512554c668b093255428a9d89dab24e44a9812ca5b4cb99253c9ea2a20e2925cc40a7622a9b8d11374bc52d250c74f440d2109f121276a28b91634dcf70bd19a5389b9ca8e85c55d08b304ad98f1aa1dc6787f1b20c95146c94b27a192b78250fe3542e98f54c2c2508891aa33c3ad531829f87117220a15651883172638304bd44c2ac4185e94654c648751ca44cd10509a24948391327e1dc678a715e4985753b14614668864aa6146a588312617a899830d13949f16d1375549d92f13d11b555451456245850529a1a2554e548529)
(k 9 31 0x33c12c33cc91821cc558c6a7a29525064a4214a819ee29e6c8eb2c617619233c2e54f2f2908ad27a17a8983dcbd2443dcd12723952f0ee334688f70a733c5e9a12ae534a4a4258c488e515a0cf2952514556cc7892a721caac8bca9e24ab2851a7619e8993d1452d68aa0a0e558cb089f2ce68c9e8a30ad4ec9f97329e3444dd0351c0d69d92f27a2942accf06b5cc4ecaf13b58c51877067a5e4989097622a6391b0bd2c62b45c8908a69b84096319253820cc71226888a8c93951d0a385d0e6554d908a90e648558ce1763f9630e22244c84395a28a5785e8da0bd2ec2b4af1326081ccbd1dc4e8609aa17a5c8418a99762accf08919e5143f89913a2ec608b930653ca391b11e0eea9843906638ae92144c58c4785e94614656864aa644cd106898233c3b8a713a2b42ec68942498388810c9484689ca2c627e6485e95b44c578930f548458d47090a6ec182f4c96845946498e15e4ec899ca12644c9daa61594fd8f27d29049a360934a4e51ee3444f93d20e51cb182f4a711251c7b89d17264c4787b19e2bd3b0a7192494c18532b61fc6a889126274978d107f2ec6694608f33c33c9313f3dc6c95b236818578ad13e3dc9e96323689a9613f1ca1ed29094a4a484578532a62068a96f226474a78474ab2ce678559ee17a5387715558d3b0a98a70ee27c638e54a48313f24c4ec558a31263449e9292f65acb19834e4a68539291ea5842988312612cb198332e53c8aa8e2ec252a98a51561cc4992123a51c4a9032268d85786497a4a45287f12a204688419460bc20c9093f2ac6c8518d61dc4846494e10353d391ca2b24a47285eaba4e49f91b126254bb4bd87)))
(br 148
(k 9 27 0xb304bcb094d2729b9662463399f23a608790a39664bcb91373242cc810c928c3f8b89b20758d915a828a32ec4c8b910e1e47b89b91b0ce28c5723a0830732ed052043644c8f72ce1645c90a17628c6c8d6147414a70a6a8a67875050ac21b4f50b3354bd05d8cf0bd19cb388522a4e4a117123a4e4b36453d272604c89610fa26e598cf2aa29e5d8310ab5c4284d923a2643c8608e227a2c8898a3324304bd09d22615d284aa882514810509662f421c9d176474770552ba4f4b895528a3043c8509b2568b90a12264dcd08792e27a98e18933e2043252f18944cc7a9e28a48d072b21d441d3732a29e828c68b93d41767aac22aa4bd1d27a9089c82ad051aa3d42086b2b248c7ba8e5544bcb92ce2844b84192331c285130bd28c3dc274a32461f4ac92120a5983f8c716f2745e897236246339070bd44ccf0ab0c11025988513a0327a859aca1cc8387b14633c930b39268e85189f32419e338b314665449849ace1d49b9592aa3548391d2b4d1)
(k 9 30 0x27212228c6c8b9176638f510252c2f56351c58d3747cc98488639820c159d1514e25438a3a18e4f833d1b3444752111d121344b28d53464546491f24cb9a9e29ca59b32ae58c4c8a12c22b4ad91513747c9c94d056a6e4e42b88fa926384dd0557427a8e97118256c429a2354b296626e534909591a272846ca693d2de5944f8b312628c6c9b32aa5dc75a8e564908c92ae3dca7a0611d2444dd2119a28e608811b247c484d11aa83816346c8aa6e1aa9c97351c4e5652d6484a4a8a179484a38991ca27a8a9572fa594b187d1aa5bca69032c23aca2907236a985bd37159147624498811925fc728b1ae228eaa8a3a9a20aa4872a724851f11f41c81a7e23e4f4748f713e2cc9d06a872aca4543049923e29ad087293aa48ac99217a3451d0c723a344752b609f17617c578b323a7b8eb0bb21c40d7517531c7286899a27eac8a69d29c81162bd370be28433d0310e54c1c46097d5548f94917a2b6b29ee5d5451551450bd3dd79485230c12ba2f48a9032ce54c2f521039564b28d923652c47d3d44c3447b864a7a2925e8b89b21dc44c810ab254365470bd29c3dcad95929a4f46c97602fa8e678bb20a19eb78a495d3dcad87527a598a39ca0835945c4608a12f47a89d0ea1d69e9593422a6a686099219a7286aa728f8524c11a220a4888110a3951d0b914514e5bc28d73324828509220bb5c5790d9524b08d10754747a8e54852f)))
(k 8 39 0x5d85d96154c7a9c733e4f4b296712f5a57b31e5f4b79592b61ca9c9451213ad292ae2524bd05054d29395252d60bb485730eb22c4146092a18b4849f05cc72a4297a9212a3dcb798f38e6cc759592d656c41931146a08aa9ab33e5bc4c8d514a5649294d29224cb595b1ca838d99372528e8648d145405e484539372d61dd2f60c4dc474b92b641c6889f1554846491540c4843ad0531c60d470678518e54a4ba8e919a29c4a5711b23dc395150d12525253113d54d37206b189790310ea589491519e196558bb14e0dc54c8715348421c930831263458b15322a24aadae62524e48e88322a58c4a9651532ec59ce51cc31c58cab40d1b0d10cb1ca21c758730fa36424ca11069492511e19e818a51aa09f344b928206927c528a348513)))))))))
(br 130
(br 116
(br 129
(k 7 30 0x4ed6f09118a4551329226492a662049e8d92765f4538a54dc2b68993b54c438489362ac53c89a6a5842260d29c949314998ab2ca5b49ea5e1352ccb586f13a204b49610fe1eca48a910e5049e8ab13e494c704d8c144cad2c62864f45393f29e4bc92a621825e88aa8a262a38588931824fca49410fe21c9e8a52b6364a396318e2ad1b)
(br 99
(k 8 29 0x166d58929730910a2564b30bb1cc1d8a78fa24a2b4871529382cd274c42628aa6e04394693a3e1272724db0613b4e4a4a3a0549762f46289d11d1f46089f16e2cc4da4e1469cac623a05487d58d272ce514ad89920c474bd1822c65088eb6623ec98a0ae61825593f46c23a1529c88eab2534a895d26a4893127a5245ba66176454608d918a2749491b54c2dc9a8a11462b4348991664e4a895d2c652d2910627c429411524d48d92526eb39530ae0fe4389c9251164a498869166ad96f17a3042a46089d0d61745083f95a27c9109d173315331330f22143f89f2723043595724e1dca28a31363984688b1612f44d8b33642445485693a3143587518228c398b723a32d1f16b0de2044a9150ce1ac4f88309b2745496f23e1f45e91b33d13)
(k 9 35 0x4f91518228c9c9252865ad274fc4a88f2664bc8f91b1565c4b38cf2a61220a52a426e9f953266564ae89f88147cd911b274bb2c2264568c125245545045a7e14a3993328628d3b2260a909b2a25c4c50ee19e5894f10222a4f93744c26d2728e4ec2268aac226e5388f0c52261e52909f2845189b82948346c9497619e5588d95a1260732821443584710629c4d9b2134d89910c254426caf2ec56d3920e53c20d130da0cf2bd152c222a4f92915a4ed454d413e2bd3515224c519432664e4979251362949491324e988a0a3a08da6a4ec4e513216494a523a16243885182658604418ad26e9a89aaa25bcaa8555534e51513a534a0a264ecc69691133045188984f89154c558993065bcaa8a727a52c9da8a2a4ad841894a266849b94d4cc122515392b6504a88814bc15e94a7e2762769ca4a51c44c4d44da2a9884bd13099a269a96126251c9e94a0c5564d8843132294479291362a4c19330e644d2709b04895e62a9224e274a29832d666cb796729254c4992f1521354553718a294bb07511324e529960af4551d2cc2529a8939665b893810693858a6a57a362dcac94f2764c485947054a821275842cc5da82282ac88936447d4927a24e5794f2761529889395a1523c8a28e2284a508f27c09f49c8f9b294893a4a2362a65d9073043641466c8cb16e28458a4e161364a2aaa4949895313e15e60a26474bd)))
(br 108
(br 117
(br 102
(k 5 11 0x12258a724589710258ca391324e2365144489713649c8995212641867)
(k 9 37 0x1122c22343894f2c44d52715e24e4a8a11164eca59032865449f8a10fa21c11c9f0812549a834aea0ce3f8632ec0925e94661c2ac9717526c1f425cbd29c27c550a18952ea5d838ae26149a94d31a3c88b09b106578a7a7612a554b316d0ba3a81a4204b30fa2ac998952ec2a87129e534b14842f49d88526649cc384d94226a4a9031164fca894d51c48483a7202ea925744497a17ab090310a234a587f136194504b129a4e4a193f2a2488508409362f42ec9511253d2f0630911c4599371472ac2444fa6a17a2184f8b319c51c8b12e29c2acaf31a1549c8930fe26d2509b24e40c2ea4d9274842ed87081234204b10795bc578235212acb1833a8a2423f850d3f17a4cd071165289911e27413e938b30e223c4952925e59cb193912622c50d032e209f1c55312a514b695f11a1fc09f2ec2eca109f2bc5891a2cc20646a7209f234589030bb2054308205d0924f86f0ab23c4a8930952c4630a10852ac5896b1262bc2f450c9f55427cb31c453827d270bb2c4538ab1163f89c83783791a174588378fe20e4083f9264f8a71541021c4be979342b68a8ad64e475484c109c82bc2bd391121fcbb0e2214650762dac6857aaa08324c518970f61fc5887116626c429565c44098729e0932bc9f0aa22c47a42548224a90ee64cc189d1421cc9a85295e2c21dc9110e22cb9845aa626a2bd631834842f4b111e26c498752728d846d3527a5144d5631821f44483ba062642585913a24c478972521fc5084195217a5888aaa61d4339391368984e5031222241e89d0832a44c89c8912944a8132aa9065e84189c95225890929226b8845ac612a3a89488125c2a44089126c2f46714109d49415d150911cc4187509d4a4494b09021025856309d49c45494932272909662c222424a5994a244468908a72f42f4b0a0e0814dca9081304284838bd1242043047322a21c952ecc5))
(br 102
(k 9 31 0x1261a22a4b591e1b423c770d1284344a50fa2724949a89326c5049a8a7a42678458a91bcb128a5641d4a28aa92f07d5143cd3929e3444e53716d4cc4e46d2b29089ca260769388d87558c22d070d14549295e0d13cc2caa08ea564a292551c3144d8ab11e1cc2c87528e18c3b8d119c16346c3455510e234449590a953cb0890a4e1a289899a0e5785911b22c85893a2a47c929470c633c3b9062a213cb123633c584479e6494209911424ec54889484b494112552449c590ce51c2e8992c651442959161344810cf40c1624d89710328c2ad1f24e514929591a24884784e54726c358970974cc14c8f9422a645873055ac6518345472be4fcc594524e26cc184d45d1025fd1f14740c21c6f20c1365594a09914a40c9b9332c28d839922628488ab28e28e9d8a3494266b68508810e21224e4c4ae29a87f23e5542c92745415619cd114226cb29710e64cc9284b18a1650b06704b20c35873116454929611428985591b13930e548854844e41dc4d96324ea09150d654426c7110626a4e88f08d28c898510fa3a98e0ca1554ec478ab2b241c4285d2444853928a224a7)
(br 137
(k 9 30 0x5293513526ab598b17a304be93d2c22945787d3364cca1a4e5bc4a58d1755c4ab894ace4942ea30668a66a2857d351368d8ba99e418aa91f19e2c4b797127a4bd530aa88d146314508a993221c4d85e99e24c830c531c58a2a0831252f43e9811332a4b08448ce305551628189b8b49431355452717d59c5554525e494b788b15926a4dd1515122a565611416345045e8af46c17a304528c5146979592365fc58899a2a81858d1b25e4ec92aa626a26a5144dc60a8299953068a821cc5895346c305030c162422aa08bd1821c4ab94b2b6b0ae248824c9387d22a4bcab90321c478652e6584398c11121ac2948b08b2bc15e29e389260de3b8548c5294b08a88c531c24c3e8a5284314a89321266089aa4e598104b093a5148d88910e23c4b8990c61fc468771822525496f2ae49c7b04d4cf2cc60cc711649c3f88d0c721c3593626e1c45087f11a21c3e89b2ae50c4c88b24e2bcb108713651a7215e2822529a8bd94b3565ac4095f24cb317a29e518c492a4dcab89aa3e494544b08670fe63c9c9291422745789910e26d270932a615e678991028d86291b2942ccb1062966608a8851962264ba95728a5c44989711659c60953344f3)
(br 147
(k 9 30 0x27c9115610b344638f7286a08504c721c3e8a094a13e4e8494c71a29e8495595e431d690d118ea297d12558450468a2a13647c8a8f31824bca3a521a22b29295e11f28ea28a294711f62d410f313eb0976bfac62b2c995f3463cca598b13a5cc0d6ac91f13a2828595163c2cd4755447c5151556c2ac2a4c51a24d85651f4dc2b258cc9a3e3492f055a8263ca3a9a18f5cc615412c2928ac8aca3e9e83a8559662c4495611062ecd18aaac656c2ecf327a5286385ea8a146688fa09f2f4638bb27a26c6092f16651d2909b976564af2869f8b98d10fa56c529290a52f42ed4318e8d846c3ccb197650d3f13e13e31cc1141174b595928a9c8578bd09513318a508912a223c3b8ce1225185d90227426cb11733122f451099aa2514798a128e5344d843a82688a395123e29a2897d28a4a44a49b13a598948510512445998e10e5443448113a2c6509470ec17a3398515d2cca3933185274a294a2c654447c31d2566447d4519d4a4695610bd1632445089b17631d1513729e57849491554514b19a2ac84895110e1222f4588b31c44d95d13a11b31c5d8bd28e2364d8c51664cc294f3124579521662aa5845995931c3cc31952514a7a729a8214bd05e94620c8587f1364cc4093e2fe584c50ab17a4cc6296617a284d19832662cc528750f2638224a793727c4a8b12d623c599821521fc638a19829c850c27ca3166214bd0ea494a689b14214a588b098a05527c4193f31c31539634102584b585d29aa18770a12865183ea4a26e4fcab09b15e4185089530421cc70af0dec1826d372cc1452bc558775e49f8b33065284dcaf25299843a3e5d84fcbb09f24a5789b0bb1e4204b1182136948609a217a4785d9660a89764d9334dc2951f3cd21)
(br 133
(k 6 25 0xc714513f276504bb2825548fb1a6acc388929e5fc3aa421e4b18909a22746284fa4a2c4a50b15444ecf70c716294858a2a242998c1)
(k 9 33 0x11f11b0bb5cca929228ea78549e627c9c85dca793732e61c8d8d12a43994d48458c1428db2e1cc2a4d157c9e890ac212f2a543149242236b093d0954bc538a929e3442f85da72468484549972eca393d2063444f8f707347c518fe12f26e27c638812c250cab95f146104bb13a4fc9e8f72063449b05298a0a789b4e435a424dc9998e4a4a195b27a14a6892f2c65548f89084d4a52ccf30bfa522f5474ec25e5048f8f71124f43dd610ea2e64f4f308d98e9c83cd1f5644854f14234426cc5294871292423ccb101769091f2764cca9a8a1d44f94f1a2314a541c6249a8998645410ee3dd1f15565ca7852971524a1813547c352d2ba9892b25b4af8950fa2f44994d10a1fca19a2a281428da8a2cc5d88929e9b85ea0e04ccb329a50c3f94aa2a5e314b09150e20a920ea28b318a564a792f4e45895124409b0e641c9e8890a60a65994a6282a94614ed286313d2ac38943162928c113309f294be89b899a2a2662668aaa63ccb9a6a1734d4be8a50ae2a44898a15234465026d3748507121272b594b1290ca2ac52a8626a5ac2f53723c0d227d213042cc54c4a8a917a585554bc4e89b84d96119e25e5e85ea0e13e518549261ec4789f9069089b9164f41745446f14a24c2a25da42126b08b09374d40f6549368d82ed0711b5ccd095d26a53d3308317a0ce27d3522a264d109099e2f49a9332cc50c24c8d305450a7a6a57cb088b1365c46096d2be4dc2f88912a534548d10a133c2da2faaa2aa248bd2ae998aa91e2522e299a86286a888b1873124d4a88f733e57cb79575145149bb1a26ebf8999072d65153f1372ec2b8f34845154b5649286284fae62cc2545e9e62ac4946504fa424483d9521663a850c6286f2d623d2126e5158d27a58c588494bd2443dc9b13516f306909a21212f52f07b97a3455504488d11e22cae89917a2541cab21bc7993d2c655497862afa17a8a8d13042f5074ecaf))))))
(br 104
(br 148
(k 9 30 0xfe24c7d0c207f1123e9461466587319e31c3482c28a9451f48d93f2ba5a4a8844a424c4638cf2ac1b4ad0bd28424cb311a5b85b8ba52c9991b0de1a49d98d2d2574a88c719e51c988ad27e4d47b8b3126548379620b112620ca39521528e9452c22b48d8b714727627c4183695a15a4084189f1f420c891322c23382ab125142b51d23624d1507f1151d41fd0b112276588931527293617b27654d150fe24c7988d1151ca859332864bc8d90723e2242b4cf0e62a4658bd214608498598499ca12656953454468f325e52ca1858a3628a5e8c10ad0fa2f4a58ba0a0a161f4b691b4558f08149c24ca90a2a4eac88d8b11510612b4a28a10552f5150ae3cd3504f8ad2768a83e9275142e28aa3a304b705154358c8e8e54cd130ab1163687b28a20c3389727e21ca90276558ba1cd2122624c9f0a9394126389510560e4238e50aa21c6509323c50c4f8d60e505d46c932b43e82ac931d4518419422640e524cc793b27e5644588f2a42b8750561f4238551425984f8e51324fc9b1512f40e28d94f3dc1842a889182284998cf4542ac554bd2362ccae91515a4fd271551321820f65496313249c4d9451468e8ad09939423627a2a24e0aa4ccac9122b4b887d1362a44849328a3948a93e17b0ec5711b2423dc8b2dc27c32a389ca2a44791b2c424c589610ea2b4484e50694545ea6a578588214a12925c4b495528e2644f9132dc7544f8c4aa251c694d531a2d23688d1322142dcaf0b75141e65ba3e1e6599520da2aa588ea1322dd1d12133c474c70612f4f5)
(br 144
(br 121
(k 7 19 0x2c45d1264d4529ea2a45585dd312cc14a58a4e2669d84dcf50f24c4a68931625b897a3623e1fcaca8a0b72acb095328a23c3989f166266588fa2a2438588b726c13667a3a0b72c42249306a0c4a485b8921cc24c690931744d96110a564cd0891522dcbb95f2861169391d2761e44f8b33042f45588915221c5889b1593345189896e0ab50d1d07949d0b)
(k 9 34 0x61292304ce8b122a534b08753325640cf11e49c9d90b17a1ac3f8c716e21655ab21895454927c1c84685d1ee4ec8d8432920e4a90bd1840f4690ea18f5241e4694542bc49ca908f0e69b8571564543086d19a46cb115947d7f09f28620c54ccc96b27e2dc429890922f2a095f2b27a9611154ec13e5888b1822bc8f08315c1d4488e613e2ac27d611069385b88f122668d0a3644842c9f927544b78c113f24e4bc9b89bade6e48daaa1d42245785589f18e5490b0ea49c24a66112348858f21495543ca2a12226e4c49f09f49c8d84f95e2dc5e5451151a43a93b3dc14a19423c7916e2ac9f2c41535653326e5141c9272165b4a89b9262124588751336642a45922ac68a48a947d9b11b2a218c3c89111a6643989f1465d41c4ab2444985f1165b4418792625245982bca92b21858929a584468be8392b2a888f0af1cc4399e11b2be28c4fa66658578d605d2a4c71332f49d91512f26c938558cd24e26c7f09b91b25e26c933321246394517a524b094d14a0bac496e055952234269510d61cc8d8c74ccc105d5332ac4582ac89304a49312c23169394b0f21794ccc70a52f50b0932f2126608a526631c598ea8e8078af15513325e4c4cf2fa3044991f22a558aa98e16212f5556f0d24d44557d1242ac63b321625645701a4ab1ee4544989d91ebf89f912398638f20478b11124fd7f27cc492f28631d610b154c8dad22164cc9385e4f72cc8d8939565148e86599a1841e458a2a2166385895e0f25b88585ba663dc4888598e32c598af5242cc8a8b115e26c8d8f716e2162c94524c2344795316224c938750e25d4598af2665847b91554410b2ac93897244126669422bc5b83491a2548a98212729466a3e16226c9d9272165642c4a31821625591f066aa66584cc859828e91b224e5))
(br 152
(k 9 25 0xcd302514334898c71aa548a2ad223aa8a664ec978b11361622ac6394728a7290b27e0f514a166489470ea9f869189394bc9970c62dd1f0baa7e565350a8ac24dc50cb11aa6644286927a51460832d3518e7293349c18224c8189716623e51a7e26c63957266514a186325e44c2ad1d0fe2dc991229f96913e4f4304999e65143f86328e65cb096d2be534978e526a50c4d957206a98a893512249c519572d226aa296f2c23546789b13e2dc579033dc4fc589331ee534ab903286a4854d470c74fc558819792d627ed489b8a31ee31d892e21568588b26c9982c49b1562bc99a920c4a7e85857a9257c26cc72f239481aea27e31c9b84ca062bca791d1ca5e4395132e2b08a993b20631d570b11ee2a8658398d52c4488a999a0e620c819332ac2264c9823f8a390b49c5b4c783489942c6097d0c1216a985fd0b2266ac4593357c2645910b2e2bc842d53276c489d9ca26e3c8a99372ca554a095f2ea514b794f1ca28d610ab40c938c62923943a8b19711ca49c99aee2cc3f91304a24c6096e1222921d9570a98fa47c9dad20251e4589262a62c83c95a514be8a498e2c249c6253714f1e49f8ce1371e4514d515)
(br 160
(k 9 31 0x49cc71565c4ae98927e40cb78d518224e549530994dc20489a3616d24e4fc2a444a6625d1b09399a899622662e25fcb1961236898e52bc07254a8a16142d4f1ea0e527e5559915e3d4a195b31653cd396f1aa54cb390328a4dd590398914ccbf96f2ae51c7a94f27e42ccf1030669510ea6a433579554a691b0af50c2ce49a2606927a294b38d52a5710a933d3329e18e938b395719e6244d9271ca9ba3a182514668f51e649cb396111b2c4bf9472de54ca793f1cab482a440a4e5648e943206354a296f2a64dd3b01943910b2c49e94f2a4b08911335643aa6a171266334608b72f28989b27e51c33d551ca2c4a78f527628a44c9924e9782c69e94349c498a316640cb39572b62f29993f0cd4bca996f26e354a289f1ea53c9d9593dc2bc2453325e5dcb293d2b23d4a793b19e5a485a9223a2bc9f90b41c46c4cc3d47f2d62dc6794f2762c454cae95923a66887544a393f0913dc2ba4487f162938608d21563cc9388529623c658cf23a2dc5ccc7226858285270a52dca993b16221c8e89fa16728668e54d42ac8e8ad10e5dc85843a4e3dc5987294a2c49d8b2a2623a44844c930cd16e51855142254428890d21ec599e633c2cc4492223a9e9523124d48d89a96e42d4947c4d4669490aa2149f93d13753c8f91d27623a85834a4e0d21c8b70696646744913d164a88c10c28b727e54c8f8a31562c48911d24c639810925a4b19a11134d42dd3b28ac48668a4891474a29335bc214668ad0b2304510c4922524d50cd22649c8e8b71422245e866982354a2af216f58c2dc1c49b0b71242bcc132e40c2bd3347426c91199514838a4a9e22653d0b27e21c60499a7626e51c9f93b5445449f9492662ccc489ea268f89b9991992ae44c999812f2c28d52d25152726515)
(k 9 34 0x4489e8f51fc2251d29e27aa194727611d225571372449f8cf88eaf29383344894b23658ca7b1255c4094325e3d4b691d6c42254d08f912c6847444891454a304747a872dc84740851519e448091152c589137204a389231c54c44a662764cc4d9471024bca99275a4a2847d370c74fc3952f286236999070cd1cc85893856a3e42ca1a261276153b09fa2a4d88d95e22642c49d1523e25e4393b0f29e89391f0d6664a392f206304468af2865342bd331462367b88f97a42c911450934cca398f11e52c6a899a360a34cc8da062165f4b091b312a193b24e8e93219a1228d9530cd0ec639374d44749a8852ae5144385551d0aa06e6685d31e56c9e8c71aa574a98852c63d49a88d88544d3308da669b844d332a63cc9a91b2de214c489f2c6244438fe1567286689b51c33d3f11d41c266668e50a3244678550e54744393d47c9d8578f52a64dc9d93f0aa32c668871224488ea162367b8d78910d53dc5989b15e27c4f50b23a26527072a6a589520bb8932dc5985799e5445288d1528e85b88d14a2a4799750ab17a8d9732b654d452964fc46c2ad1f4bc1fd071451664dc66a06196a18579ee33e47c7ba762365882e951063a3e19c488bd1662c4978af264a68d528627d3313716d33447d452960fe5b48a94717a8d86691b2c416258d1b3dc9e8528e54ec1628da9a9a820cb72a63ccab865a662f4838a314a31c5989f2764fc589ea0bd474ab95d2864cd0b5243043f91308992250c1e89514632c3c8f54749317a2dc578550c728a678690af2a43e8c591f334d399d066aa2ab95327e16d5448996328e5547aaea294335354cc9d8489ee1123dd2702e9430aa2549a8ad10a56ca58c72a64fc9d93724ea89ca0b8a66334479852ba26cad94b27644c8f89995d31ca9aa24fc9a96f2c23dd0b13341d59)))))
(br 96
(br 144
(br 122
(k 8 27 0x655442e95907f2ac4787b1020a92ec4b0bb19c4cc9f099976418750a99762ccac88f18e1cc4089d93e3c82ec559312a44f85d1022663994f2761d56f09992627c551692442a42ec3993e23c4b8b31620f34cc6f1021762a2b4922318a884095924c710b0962515270bb152112ac91b2dc3cc508750812246905d9524bc9d8750d2152588b72c25385492f0558fe2fa5e4a91792c424a661522c4711335a45e47509f116938b496e245550b58a897b5dca90f32dc9793b05f1c410654b1628aa78408ea162348448e6112938449220e646c388c71e51f05591b1225b45f55110255c544a716614e5ea661d49793b24e156c48b718e5851d1590de46c27d4318e12655a720831c4509272f2554588419531265acab14e1565d8a1a7211c2c44a9270f217c7f09f2dc1745b9660ac912aa91d12240824c36a3a47c9d93f26250c5449d93129c418950ca2aabc89ba721fc46cbb0651a4254b12a4f7)
(br 117
(k 8 23 0x548bd27c628410ce18ab88832f25b46691d0b1134ac8a128a0a717a55848a6e27e4dca59310eeac84493754c2344aa8a5d8c994b0ee2daa98b68ea194c193b15353c4f88314541c54d1b063196ac88f08d1bca09124eca98448fe05510a1fc38a0e23c504832764f85d85d9524084f8ea31e5383596e2c232d6d041194a284fa9e3145b4b150d2908909f94f50c8d96d4a4988a89291524989b827c894a4bc87519a4c4564669269c846d395cc2722da549262986509331411e3b94d17a2bc5594314e25214e5584f8ee2be4990318a449911292a2614a1ada4c51d0890b33143f89f0ca23c6392728629c9108909653c5b8be8ca204b10a8ab213eb69771435044e46f1671a45dcb11021d46689c92265c54553139315072a2b396f25e6a441d3f18a49ca595f13f5cc4fc5306316e9b8488ca2e627d251072544dcb31372ce26eb78ee166cb94d097b2ea99312ed33)
(br 102
(k 7 19 0x1ca8aab22c43282bc499ca2448d912116194a72d61421565388f28a1ec5648b2361bc328b212623450c6940c42c8f8c512e234448cb1243b8394798b11a4448750ca1dc6290211b0ca3945594525cb705b8c56742aa6294320e8d8ab0f36e45386905d5e4588652a4a191b26e4fc45931394319452761dc538970932a44888a96249c22cb70b731539)
(k 9 35 0xbb11a5a43d94f23a2041ec8f12604548949ca190b13b5cc23c3911a58483ab21d419c9323e2a6b580a68a8d2988819274e4262349025583493931c27cc50c72624a809f2254112a8e88d18a20c970a111624c5d8f224e204b105645d2d6206349562546288f0ae2049d8651625382ec3aa4e24c9d8a71622c262893881126468652cc455450a1a52252c18329660d25588f08318512f28249d551292ac50c9f1163069b957224478b34748185dae6494314418e517a22c4a9392ae52c47a0e54c12f1ca49847a0e49c2b8b34a54f11d11e4fca7ad629e20c7993f086504890f657cab88b0f352cd192512a53c59a4e2f655c7298b142254459a32824fca5a0e26e4789bade5acb9953206ac8be8c51665cc79a7624e0ca629222e629e94a8a4c424c3486f12a0ea629392c426e368c527e2cc728a90924ec9389f0931525b45044920e0ba628571664fc9da52286174bd08318a40c4889526220e558d611a3a8559272ae15c928bd1224fc5996d26265cbb0ca1061cc938951664c4498948ca37844ae60ab224b105f13e1272ec652dc16641c9318a4ed531372b254c988a92fa244ab93b0ca41c9391e1670f64dc3b46d3301ec89162548732c210432894a8a4c4a705593128aac8a7a4e4dc94844a762522b29d8a0a6e584a285da622da8381698abc89b8629262c43149f1ca2ac98a720ab4ccb745453c5448e96726e2449302750c17855a765dc6292713e126be84188f2065ac9393b1435f44b0e55b44e54524a4c415207b2244891a3144cd1d53c5d8a193749c2ac9f24a4c43953b28aac8448acaa613e53d370b993ed08a9b1e1264744fa0611a628a609f276448de0e62a65e8938ea272598c558420cb996e1433944888313e272379311292dc4e5451942ce8e93931e40ca9a367b95e0de11549c8e93b56425cc51271022548dad231c24ca716222477))))
(br 160
(k 8 24 0x10b04495923e5a5270ac97a89929574564710f5474988264c73ac4a48993111b2b257c8998e29c5d8b354c2f411d272b2578ac92613b3ac2647598e4bc8d8a108149c8e8bb15e224c511b24ea188984e89f31c4493120e4748591f2a453c56459844a3e116a384893e4949c82251f1b44548f9062b2638d5ac659494a4e24e5484f854a6631c948bb0c52cc2ed272c6564eb11f22a988b492742c49cac8b33d53f1390932a4ac93f29e3dc9d9a11312665647b8c658cb59472b47b9a9296494989731334f4b59470ee44ca796118e4ed1d0a94bc51d1b0a929c5651540c0f34fc5688f0fe3143d92715e1568e95244c928499124e48a82b4ab0de25c9c96232ccd0af1ea22a8990b24a474988cd272264b70911590cb334770832dca1866a1624e3345308aa4e5687125e22a9882dd1f5a4264af0a7a3a9c85b8659325a51b0912723288d8930fe16e8f95714e2ec8e9520a726454a7a15e838178ad4a4e5)
(k 9 33 0x49450c2b4ab2764bcb08b12a64dc15a58a2615655d8940caf8bb0b895212640d13176728998fe2fa9f94507f17a265151432b29389396915665cc496d23a1c42c4910ab3343f82a5531767297147c2a4b49792b2858b70e64949f15a22c4789713a3dcab84994e5aca38ab1672443a8ad1766044e8b1276928f72c653ccb9892ccaf8a1a62394a28998c52d651cbd9450b244d151472625ecb58e52c653caca7e24a83881a3611314e758b31ca1d6999521511332bc5696b2b61dc2cca944c7293b26229c5d8ab0de51caf93f4bc0375bca291514e2b4b0937236578a19220499ca63d3328e2b48d8cb17629d5f1333ac2a4d50eb3151d0fe147156234a795b26226253c9314344cc4899aa214e58898a2a728c513a494cd04f9761e63943acb34fc265592269387b91b131454b70939372b255c4b8af14e264978a94fc24d1b3d5391592e214211d3144cd272442ccf5092a4e5588a93e13a56a721323c8b713d2a44549386927e8f82649142c4e42cc990d61fc9987b1022f45b89515a23c5589f28a7598e17a023c8d286728468e6498bd1422645896d14545483889a4a31431492a7e22a112bd8c549c8d95e2dc3948128e05998327644d6130a13a9e9970ea9289f2be50c224b72625b4a290708949c8d9d61e641c898a991b3ac599311ca47c859521fc174598bd0c19532964ec9993729eae9130ce759312ce0d23a93f1ca2b4c701bc50c933026845ecd0ab2514b48479525445a5612bc3b8b7262204e514e41c5694747529)))
(br 144
(br 88
(k 9 28 0x925d87591a5d4b58b0aaa26a5783d46f2a418c9aa4a42c286108692d69885497f1c427d4f09f31418a578f5252166548628e226c26a4f8913aca6ae22827985a4911ea2243692515226c4f9021641ea494c69312ae5cca79552f44a4710ab3cc409750910792864f8f3584a6a4e1223a84f9272944a449ca996624e4f8a72369c8489260a99760e69b933152504979ea262b88548be534092664a6976184eb09b9522a89b9292864cc75a9e0551c4559492361642f87310e584a692555415204a8d9d63dc3ba7215226e5283ad610e24094d2d62ad2713724e8a8499372a62ec6d32c1fc1e43cca18e61ea309032944cc819431bc3d53522a1b412c4dc9b2a44dc5708f26e50c998cb1353d54f09aa6e26e458f315240caf044952558234f54a48d8a49310e22923c86d1122a45d902678be8628a1a521967b8914e4d08be87315e9b85846f2f41e4810a93cc4e4ab0815ad3b09316622c2b8eb0ea2048d96e06f2bc9a8a1a4e7284481124082158426d530da292559e65c41a8408e2292248af0a313b2245848126a2de9885924e2dc524ab394126524369e62ac6594f06a124cc8af1ca9b8266238ce912799522664d4a196113515250c5ba9e29e628eb24e33d390e51e60f33d4892728d8b48811555e455845845a9e9c91b0408924e43789ca6a3984d9311b47511b40ccd)
(br 84
(br 156
(k 7 23 0x46d1b1361f4b58eb14a25246c5d2920e4c511b144348949661764685d4892ac9883f8a724e2525d8a79262448d89b15e27cf728a26a49ca191b13b4a48f10e09f4ccc391b31c53c2ecab14f2444cc94ab21e47b85787b2be22ca59452528e93f26229c3b8a79661566589f98e176438948ab18e4d82498a1434751b33c4ccb704795e46ccd)
(br 186
(k 8 23 0xaa91d5649797d136504b59352e21fc988bb0a79120bb2bc8e97131ea897d0b3292468ab0bb54c650bb23a1bc798c211d2aa54cb59492bc4749b26a8d8558d221c514564af166528176449493dc32842a360fa1a8418355e41742ac5d8f53dcb891d0ee20c8d85a1532245b88e91628c219431c4a283087d0ab0ba448a72768f8558a28ab236428a30890b43084186a1c88e94524e4c43b8a742c474cf2f454450c7a93b24e33c5197a2bc4185f4bd15e4d47589129c4987f0c24783288913e26ea88388be14a5d84cd9f23e57c9b94326a8d8a291d3ac348448fa6585c47593b194c50528a30fa4dcbb0bb1844389892226c62862ae217924e4fd1f0c24eda711f42c175490e253c0aaa893b1461e44190327c13e20cc523a2ec1748d10a5f45baaa0912cc6289b33cc7)
(br 196
(k 9 29 0x5bd1d0d2034cf23e42c0e2449561ea10a8ea361121685eae21eaa795f30a5b4b49512928e95d01a5f44387d17a4d41bd71142085290711962ac528f701a0849d8a70852f49f0a518426e9490b0a63d4a797129247c7b8612dc26e4291b10640c8f9490861848598e2a26688e8cea365b4c509f2162242acbd18a3341c8bb2442cc498449565c40843897a47c224910852bc308cd23c24c0652bd2911216665a3a1848586797a032aa2184cf1ee22441c4da5232cbb0bb0af33c910652dc42c4fccf31c2bc2a2679692825cc5ba3a3ac6390346c51498a3e0652da2ccc690318e8e9350a53acc505397a47c499071662bc8f08199e5444799a2e85e84d8bdaa242c1d91f1563d485292334f30cf07ba6e4bc9493521615e93823a8a6342cd1f26208b4c4cf0af19e839761123f8a888d94a3accb15140c1965d8b714a4184f93b3146686588318e5646694526233c32c504bb18aa18a1a4e17631447ae606f4a5070f74dc26c668c510631c458f742d1d0beaf26449a95d2da5149887f13611249d971ea16e669293cc49)
(k 9 30 0x17a13e409a11ee2948f9311121a433c8e8c509f31c988669eaac86291d0af33c28cbd11213e4d8204bd3d45b86798e94827cc52fa514348d9a3a3d5a90cf252142224cd3cc2f45d84d99e0a12ec5e8f51243f8478cf22423a94881196504208ca13e5cc438b31363d43f8cb2ac2ac5e89b9122cc0e4cb13ed485d85ea5217aa89060fa2bc5589b9364a4f30892e629cb711d13f2ec3f98e4a52f46c9994f1962944788133c758f50f222c4a58727e4ec9382ed5515e7b89fa1647c4bc9f93b35241cb58a521647ca291b1462042248f10e0ee1167594e112799272f4475310bb1e622c9f8af1365984494529e5b89484da3663b8a4281e89897a252798c214f5547a865244a48ac82ed5910711249a526449d9a92d64c42368e9572d621c8f90b30e1e432c672babc97d09b20417a276a1a5232cbe93127c4a4288ab20c2bcb709f9332169498e17632ca10a18a313e5e86f0759126596b0af20c1287b96e47c66843a164d432c7f16613e6389488126a6346388b1d63345998a1962cc690998cf11661d1d1ee42c8f9311ea2363147599627c5b9263882ecb59590a20b4668c5126448c724433c2dccd1362cca287f08911d33c8f8f5214989e608e87a1127a8de5ac4d83512a1943e97d34a4c4bc85528a4d4498cd184a489382da75a523dcbb29e1ee3394511e42c4d91b18e32c8f8a799e1d632d3110b4ec204504bea361943158d10a252a293b2d61ee8588f0af2ac2cc5d8c519e24ca18a1a36658b718e8e82f49391246c4091d28a634328c714e2cc910a19312d2524478c74745788e8ce54c8f93f3342665e8cd0ee26c2bcb311b2dcf31759d))))
(k 9 35 0x17a628a719e2bc7a9450bd11212c4d88a8910ee23c458792162244389b1332f4cf0ea1fc3788114a216538679662e22cccb1262dc2bc5288b1266293e10a2623c94b1165349f87f143314a0b1a1d41e5a92946346120e2f27a8ab2360c526c3d4734a426c529070791a4ce895156db8398811364483d5291f48a8635590d22f422cc5244244244795c42149895e17a12220c4691531c4a8b0925204a68ab025124ae8128c227e428af3ac3d42e642ab241cb0a8a22a4a49293152426c3a92908daea5e8c51b426e54c97aa250c244f509b33c8d84dd273dc8a90b1434a41ea2dc52ab22ccb389325e17aa990b47c3d43d4488f29a893a9a1d64a5611352b283826c48ab26c4858b729a5d4b086114a3ad4507922a1b44591b0eb1854913725e1e4998eb24e1cc599292bc102678ab0792f43aa62cd97603ca9e50c838a717abc85291214a9883c92214a38898a920f25b8a89362bce50409762b2524bd2de1f45585927617a7a8939122925b85da5221c5791b3cc0838b2ac99614e628491262045e46923647c7994915e66818a63a660af4a46d14f22c4485728a08d53c98a2a29c8d88f1462526585290e11b3144f862a6e4a4479ee18e728234bb0da1ec7b96626a558629262be29e9a8c525e46c9399a1352be15caf28a5ac4cca7a861dc2bd3f1963144392f0ab2946688f18e1ee8d857a061369899e0c531c31d152dd39)))
(br 98
(k 7 24 0x27ca999331250c978f30f622c498a3a362ce27a939372b251ca79334d450d0b07d2cc50c59a7e2165053b2921768f90715313d29e9a94927e41caf2a427c4fc8b24e1fca48af4541f46c4b10a96943f9331425248a9329a8751322849f8c72ba50caa89b2c22244094913a13213a9a93f20c22654a4e2a25e854a0e19c5d92522a7591d)
(k 9 33 0x892f42c651c184bb1ee10e24c7b95abf899050976a88a1083354c714e2dc4981c58932c5548116767420c5d8b72144c8438a897a56a367a94115526c354638ab17a1854906a9273124d4f51965249ea62282ae94f13e2367985d84d8bd10660cc987d2665145b8cb49d0b0a721651d3b0bb17a2844f94f216504aea0e33c0bb2f4a495d16e20ca09271428d8f31664c4af0c197a49c4d4c72c62bc5d8a32a62cc5b8933ac05549d31c7994311229c438d527e8d8933d4a08eb1362dc678af26e53c9d9591669c84e4b309c90e272214b39ea3acc496d0ba32c5198e5644d8af07b13913628a799665b48d88119650426c8d89f31c9899e0cf31cd50eb26a5b90b17a22513046c7aaa21467ba924c4c69692664e493871474089184bd17660428843a82264538b713a24c3f865a622cc9c89b3940a926e9f94d47c3353515e33c4d8950ea2b46a8bb1d62cc3989f22655c4fca9854cbd1aa5351f0fe55c759491eea89031034bc2f44dccd4942a49a99609f33c6591324e33481a7217a26649ca6a265244d9393945849983c8e20bd2450b26e26c2f4d510b2649384c9332926685e9494fc13659a722921369c9ca8a85488988a857ccb44c9393e054275251391362a4518eb2cc2a48a9021d63d4bb1395542da898da2863d4ad4d453d3f0598f51022b44399626a8992715e37841c4693b0c257ca18a92622045691f32c92927136a384f8988a89ea50d471153ac4393b2266a85186a8de20e0791f4aea6a50c9293e13e9982351551c454a38da18441c1506d08a9d64f8af5a4408ad2f427c388ad26a21c4d93113544c4c84d48a99657c8391b24a67c4389b4e4579262264d48d92728651ce54a41e44d8cd2dcb1)))))))
(br 122
(br 131
(br 104
(k 8 29 0x252274ac8452d21643c9390812e4678658ea24c4e44a52b28e52c2e5412661d44c8c123e3f8a89aa29466847521252468af89314655ca794b27e4cc7288aa825643c91f19a5349d92d0c64acad9573625d4a791f27e8a937129484498a3296252998a3a5a189504e51aa0fea688f92d2b24cd3b0a38ea4b51b544919621465e8474ac94b25620ccf0cf1021e4a59722c420d232b633424d470cd46c4e85c894962998c150c46c2ac5a848c9f2c52911f4746a8909822524e95225233cb2833d294749695b13a15248c459622522a51b22a22a4a413e1163a8e51c4969a12ca5896b2b2a894d2bc48c2e51f2be19c8d8729561d423e588cd4ac418cf11f5c4256a892d1469489091f19a28d3907f1ca1569993e0729465892623633c27cb132c32c5ca8e1722ad1d0912f535)
(br 144
(k 9 32 0x3c97a5e48fa7a5ea461cc4995f0fe5fca98852563489e98d1ca4ac3a87f12657cb891a2045c56f122164a49590bd08f2c429cab2a62444984d45d952525553526343f92b4cc514aaaa20bd2a4892720508a71525e899a361cc558651265d8448ea0fa968518aa0bd0762465388f126194a920c2f41e49985497a674539622ec5087527c27c2ecbd29257c4493d2aa2aca294311a2e8548da2149ca5226a5e4b79992924e4ac88f0ea29c3f84f5355c45094a17a8a82665ea6a4a4a88852721fd411362522660f29583c9765885097a2942c4a19331769a85d90a5542a6c49352442a694848962294a49561352ac2b88f2469c99e236252a197311e4e43f95126e26e9185e94e8e8918919434a439865a662aa4a44a8731564cc408932be1745288523abe865aa6454a89250bb2848f82152933c4d8912d42a24f4b10ce5245449127247c4a91516a4accd1710da2f425667a5229461d390b08852721fd2948c2f56f0bd47c26650cb114e5bcaf9233942a24ccc18892be5c49c9ca6689a9292a4294bb123474b9049895844a8655c6588b2c4ab22a53ca593f1432565ad372725145c824d3d34e664c59572de0e4379392e253ca59611162e4479371020fe8aa3a11223a388a1962284538691724e4750558e21bcbd1520a92665d8930fe1d45c957102564a0a461451c51f01264482eab258943292286bb8448ea2e4508bd504a78a895e4e42f4a954cc1)
(k 8 32 0x2be13e3587923a4552b0cf10e4948f91b27e354a58812e411d57c92951305490a95644693528648c5491b4ac36885272514272ac9721629f8458c2504c18162548933541632c49d88b28a214a48932866793eb389192b27e184a088522a274890cf1ac58458a7a26433ca112b2bc2c4810b12d5291460b111b4d4af8991562948e9521ac9f92522a27e439412ba244a599623a4a8504c11622a48f94d14a5445054311a4d4e50a295310294854a764dc46c9a9454ac9998d0b1604468b9246524929572ea574488e523a52c8a97a0a94d4cd)))
(br 137
(br 144
(br 88
(k 8 24 0xa196f3045c9430c13dc9f2c252c504cf0b51529488ab3261c3cabe2769e91b25a122152b887925222c8f93d25a335350a90ac9985993508f03fb362cc318894a405318d352e44d56b0b95c4a309f24c2f5530b926c2f4b519a304e50910971d42c8890612e44592d2361fc22db109f0912ba1653532c5b8b517111266812e5ca6a49c4688b2d254c4f8a516a24c3f89b11272844982aa87298b057554678cb13e9187284f84788b394224c11c41a24f96e1729384591a1e45489a8a92464885c9361ca6689499e578a18af08b54c1756f1694545289d93756419ea988b2763049695724e2a459b1624c91867a5247c28c504b70b7166a98932460c2948cf15cf3)
(k 9 34 0x2842f427c2464d49f1e4204a128213e5e88d14a18e2948504d90a599726793d14117a8a81024f84f92e5c8e52721ecf70bd22c1ee8a96e1ca494af88731e5c9270521249a8791661dc3d8a513e22c3e9ee214468592725189484d99e2365e8790c72943d88e94614a2dc8509f17a7b894a2a12931cac8f722a214c497b24657c469ca22c8904184f99e0a63c8a110a5c8e51164545295e11a2bc33a47cb0a6a49ca999b1122f44d9432465bc48d1d07f4cc7597228c47450caa881312474348790fa5e93911a4d4f70bd2948a92217a4a82bc5c8f614a8e8b718e2cc4d8a32d4172488830d24f446c4b13e47ca28c710a1fc4d9391e62cca904091f2e4cd1610fe5c42c96f15546ca9844a5227c9193532c08d4742d5290e247c519525642e8a51363944189f10e3cc2d4cf0ea5045b92613e286102548af07e2e43a82549f1fc448c722a8e8a29371412e48d8512dc2dc3dd1d4ec2e55305c91d2045088e96632d2309f12e2444791b2c25bc49c4a8911423893d296514919332f22a4a197a17a8f88f88aa827998207ba721392cccf15e1a5351125f4294a89452b23044488550427c7b8892f42f41e6ac99eb785fcf715933d8d1354f44ed3311f0b53dce50570e61245788707d2a45c8c70b933c2dc6909327c3167996a0d2448e517a9482f49f2728a8a595127a2864d4608b753c2e5330cf17a2a8ac8d62b2304a8abe139225290a897257c9b929584548949265cc4a51b0b72be2f557474d1))
(br 104
(br 148
(k 9 25 0x26a204578bd12e26421431ca913212e584cc93a1aa2a49d93364c2a54307e1ac4d5892d24f8468d50ea2046729a28a8d92f09a96e5342e8cf0a931c3a91519626a5982e4d54b53915f2d41664e8852f646c5c8b53cc8e83ebfb164744385d0921845086d11d4546a84587e12eb486b29a6245354b16d22a8d8750b916d11b4744995233c508a193a27c3a8998a94d42dd151892d5391a116e2c43424f92f33a2e49a889174d99590c22a446846a722665e84e8eaa884e8b51627982d4f722a2bc3a8cb18e52c998b92361b48559c16e08a9c9324544197b0fa57c9a9612a227c1e85511a1354e47592d22a32c5791b1024e85b88115e3cc5188d2d25143485b9325084b42c8992364e96262433e4e9aa14b2b2594bd86129e57c468da8e8b097a1ee23a9c87d11a31c4d896972514b086393a32c3dcb30d55a44c8af06912e1bcac98d06e16c7588914226c5189f11a0825992613aa889689f2c4a95c41745344ed1530648cac9621b42046909f1d49c88a9322143e88309902eaa220c3a91247c4e8399625c8c191511646ca587b26c1fc578b51629385189d16a6384e9962461ec499661832c48d0b91af2c440a6a12627425c6909246c5c9592a4e5)
(k 9 31 0x11d4b44d847d1d26a624b48cd11aa887512223a26a24d512d24f4cd98d4ccab89991f514474e523649c2829991f13239425a6794b23649c91ac24f4608b52742864e9351125f4a69890f21d46a93d2ca66c7288d31a58c5e891ab27b8bc9350e55644b49d2826246a86913229a5a8a88ea2a29e91b2c454431c27d372c25148f91b2dcb68ab9364cc5052705b951614a995d2da9d8a89623943ca2a26a5493326a5c88d0ca5748d945091354458a104c972598cb18e28c528e519a06319e8e96a304264a916e49c474968550528e528c469722d4488cd182146284c711d544284750d52cc294cf47c245532ae24e50c2e45049a9aabc96519a2446588d1664cca88750e55148d9371827b811654ae24eca692d2c25b4a19512b65148d93317126650cad96d2a2ac89ba4655ca98529ee49caeb1a11d12d2dd1f266514ab8cf2a65753d11d137097474b72368a835541052a5e26c4f8cb2ca3543f8a31525fc6396723649c8f89d8b94cd3527a454608b99272ca4c8b527539))
(k 9 40 0x272a889ca6623e1524e49d4d44292d0ba5043c8970a9a523a9571224185ba9a1cc6793b12926c4e4a323a1422ea678a308d47c998eb59cc71ee24c544cb0549124d4938a1302514b6854d430e6584928cb13c4b8b396e1943d84299e3dc4990219e528468752825786596a09b25a6782a26781d455244ac8691525c8a5282284af93d4d4938ad12e2dc234cb1ee1964096609c94210e27cb38a331c4d8b906f224a919e5044888135432c8b026c5b98e9a87b3343549912a2a2474a294d0c2604929351962d45996104f9724e88d14a08731d1f1614f41664c8812461d4a688714a26c4f9ee26a508af122728998c711d3dc18e9ca3e57c939820a92662d4394458b71d61e4a68993024492728a47c508752829493d2ea244394c726a33cbd01125b98e4e5411261642045e8932f6b88a09325b43c8e52be49d15033c5999b1463ac5287b19a9a89a9aa4f445a7227a498f717a2042b25ea2a27a54aba0e52862e4758974a49a9570fe24c4e8b52d24b45480cd9ca5bca194b24e564bd16a519873063acb687913a24c57a524b49e9152a6a88564b89671152342896f0fa5e8eb2ae5a44089d25a32c4d5531525989b16e35467895065a6a4cc1e4b931a4945a8519ca1ca8a93e33454d5d0b719e334928b92362a4f3115244b1)))
(br 141
(br 104
(k 9 31 0x1210a947c408175332d45c93504ba5e50c938731522344c9351421d4c688f2429488b0979824e8950b5454668969332864dc3cd4917f2e2b09752ba12b4a4d5079a5a9e94d1713345a53512a25e9884b54711a20499844832afe66529394252729a72ba2e44489719a3a8a4894a8e4c51503888b4a454a425883f91523a24c4a88b09e3384689088d224529352f45ac116588ab4d43785887b27e525231260e24c89a8932442653913f5342423a89aa724bc418911292649b09492322449a3a23a5485e94a578a6896aa22ac3d86728a2346a9892fa57c3a88317a4749c84c88508531a544890a115e908bd12f08e2bca909c8da126428ea126174909ca12625c4aca11522bcb508958c58c3949b0449365a8a915e58a520a39365882b87b12a3349c96347c418474d45247985885d4a49c8bd23a50c238834c44f422449a5291851d490ea4e4b08b128a1369488ea464c44e57519a8a82f9312be1d48a9212c60be0fa4c4a18a912f65c630834ac578b54a418cb112119a2a5350991522d458a5225c631770ccc395f08663cb595b25ed78bd05f09c4bc2382f0ec2c63195f1ec2782423a93518d6706316a1fc5e92715e57c9a99b1ac14aa99271364591f2e628e19c5eca49731aa13ca896b29a51cb38be4e412d351162bcc5840936498118578be26a5ac9c94d24ccb87b48cf72dc28e2745a93f2a617451d4b2c62a5292622541989ea6a2522244a9aa16aa68a51211214cc94a3e23e2989ea2a63827a09e8ea6627a94894a5e27a939563049183f9292d42ad4d11613a528529ee2525e88e8970f22644ea2a09d5443c9312c4cb)
(br 144
(k 9 30 0x26e4dc5396b2a648cb79772864fc9315e2dca910e2522a44892b2c44e4b50b139416e5a4752a62ac9511d11d3044686095654c439022ee4dc2a5330fe1cc9f9533cc4747b8bca664a47288757c204588eb0f312220ca49330ab2dc3c9393047288d10e9785b97226c2a4609331022a64696b31c474a58b92a650c918af14e26c5b8751e64fca51390ba32d35055a6a2dcc59772d62444b94b0e63cc4989514e2d4588a525e8f811a1bcc70832dcbb2f65ac5287b16a2047598b15e21c448f714e1cc498f325e48c589422be22c9a8b519630425e47c4d53311f3cc5d4791754aca715619ca92861552a4609231c4638948a98f329c3d92333e4bc5796e0e24bc509351ac2242869489eaa6684af97518265c2255114b47479852b062ceb789ea6e32ca917d2464d5330a910e8f89506391a508508892a25245786e2661748fb16142286948e65d8998a9aa232c4b8a125e4889193526e26a9995f12a244398a128a2524d42a51d5444a45491a2a25c8cb1232dc2bd433dc2ac5784dd6d2869189890225c2ad2f0a995248ca702a9332444a8a10e21521e8790bb39453a6a26a659625e84bc3a89128632c24535256588e52722546385894e524cd)
(k 9 33 0xe50aa5e8b51261fc4d88d16e2144e9451aa15f4c4918810f22f45a899a5e122659452a40e25ea4a2242d49928e1e69691515147423a7b91f2ba49c999394c43a96d26e5ac4091f2ba56caa8b12fa54ce50bd23a544f312f5144c43fa9a50c1ca7ba4613124e7297d1271aaa489ca5e9e84e53d23e4583198d2663aca88752be50ca5a8e2a22dca195f5ec2bc759472c61cca193359c2c44bc4cd1d2a52d04ba7254cbe88117a54525097a6225458c9728614e5e8af1764752b095a628a89c8a94fcc10a90b72f44993f1362bc5d93522a2e4a111f2864cca693510e2540a6a59766385d85d8890ea4c5690b1ad26c4cc93130250d2b31a5344d5390b7274a4881098ad24588525a454a2831e0e25453521ca387f12b1ec631353cc31cab26610e4983cc870f624c810932c63cc8b15e1cd670a905d87f16a224c18c6438a99161ee3d8639422924989a9e61ee57a9625a2145d08516a3547b8d614e2ac3b88711e1cc578478ba24c918538752461e4479024d44d87f15a3cc4e8b725a2e4b10b70b71565c87f0e62149c93f1366349687916a2c457a5e2860b12aca92462ec1565490e20c25d2f0a20b12ad310fe1523889d13617a5b89339410e6a8c713a1749294d0ae4742c56929217ab08638f263431d3915e0e23685b8f72142ec48c890fe2144e8a11e64e44d9451262bcb525a9e82dca716224c4d8ab1724c85d8be8330bd5a424c7f09311a2f84f0b64bc2ce7295327e4e4c987b8be999450f723a4bc2f88d544758499625487310e31ccb4a426a304b894d0c11e53111a26aa293d1324b44489a8b52862bc5b9650da5ec99895aa24fca292d1122743494727a2354909aa62928c722a254cd)))
(br 104
(k 9 32 0x2f49588f96257c5ecad92b4a462c5f5752c655c2c9a925a27eb59a14ec28c418af19e584499474744a59911d4e4474790b5147147266af96d25a2be27d292c44a52b27231c2d495a3a1334749c8752f260858a3e3f840875a8e4c826e728751514ec4f9212be5883ad375049c82cd3b5ac4a4c70ab474264cd08120c2c4a316b0892c4b511d24c2a29b895a525793648c2043a8cd306574a99514dc5253b25a5e42889ba42449392d22145088e8950d63dcab89b8ab47c4f8a32641268e91f2ae3484c48fa82a3890966242b08831831ee4f49099748c26433a8a2929589589513624c4f8a4902588358a10fe4ac8f98e1393dc9b85196a58415e5189f2d251c3f83893258829e7b87bace31c459b12a2bf87f4ac4e47b8d60aa4ac54c499232c43f86b28a90a520ae0ba5587712a1ac9184a9022642048313e28cbd2dc1d4588a31222f4cc9792b62048f96b2d21472c6a492d1221d4aa8e55845253f256156a882c4ab27e98851a764841129e92147415c7b8b71562823f91f2620fe474a32d256c99a6e1821875244893f2d656c408c12643a95113b1e44493a292a285acab16e12a518b32d22844e98e13128a7b87b93e1fcaa8bf9621ac27c870b21d45552123a0b15ec43923266484e54a527)
(br 96
(k 8 24 0x4b49b8e527e1e611d4dd49142908a4af2133224c7096a82334d09235844eca089d26e584599472c6a8890872594a28063ab28f8af2b6a991d24a4b493823ca9912274a2a764dc24547544349611c452499899ab22b25252b28e48c4842c48ea9256d2712758c3a8fe0fe1e6585511e42c21c75ec7b9372fa2bc5098512a729992664fd2728a54c991510ab0388a393b54c590908e247aa25846394956454c6924e5e43a89393214949d414c43cc52427d274743a9795b4063abe3fa3a9c85394e419ee1dcb09231a45a89f0f324c388cd27a2545087514111616a5594526454c4996204a8be4c8722462043392b16a1d44289f15e284558934dc162409451942468e9672ca57ca898317a58c4ed5328e1412f48e96328e558908fe26489099274524ac84f84f902a998e1562749092b4e4b7)
(k 9 29 0x690e2ab2256be8931e694893a462522c83c8908468f315a26d531ca276a49330fe2ec0b25ea8e585591515042424fd5132c938aca46274f333d71266524c38ab0f3584ad8568a32f4afa8e658e2174558af13657c4e8f31023a8c3a4e24e4f8ac95f3944acb507124e5b4458931e624265949266146af8adb8a2ac591612a251c7988713e1969384e916242498959365d8658cf0af3cc9193367415e5e89baa224c91a4a08b29248d7f266584798e524e3fa521492f4b486115a3cca992b2e225cac84b93733c4e86592b1fc4ec9492328e644b08678ca5c44a8752d22745aada394692c42a249425d3b2c627679846a9220c919472f4484551511fc4d8c70a15044289d22413e5e8569664aca08e513126c499320bd1ee2bc3f8bb2823949b94217a4a86314624cb18f324617a3cc9196a6242f53115a274a39491325b8156126a99ca1a44e82248b27e40963024aa6958ad28e08f1592ac9b95548493947164b296226e3c9791322546399a090a925ac4e945141225272e254c498be9360fa658a08bd5441122f5211d42f4811325b4639790e22343c92215926c468cd16e9c91d))))))
(br 138
(br 116
(br 142
(k 9 30 0x15a18e2dc49959302668850fa11646c10633c898a328e6389315e2cc3ea6a32c166468a73143a92215a16e6691212a3c848831cab3349e92d2721f4628a715e15e5988712612217434981116679291963082acc709b92a48c4dc4dcaf2cc9498a3023e8488ba10431c5152428c15a28c8131cc90c902ed4526e59c898b328e4ec678cb2ea31d351461e4314af0ea23c559222149f09d90217118a184812ea21c3386d12263826cb315646db10c7254288a308127c6487d14e2bc9913b15ea4897244288ab1761ac478a70c21e49484510a2245687d0ea44c5247f0c72dc2b495216334c109b92a324710c72ae09528c4987d4dc428991662c64f85f5355c4b98c131e46c85913266988408732762249495912a5c431cad17627c28a5983f98e18e4c9691762542ec6f0ba11661c4a91b2043a9221022b48704f85699e488a215e3e8488e208118e4d8712dc26c21c31ccf244578b764433d310c087312a488c72762649493315a0ec31d313362dc9b99210e26cab0b096e25c2ac4198e26a67820cc724420c710b196e64864ae618e62856a462c2578628e66681022243f89723e458ad19a6842596b28e558af18a2dc3b855a6615a4a9230912cc6485993e60a5607e1264a4959272ccab93b0fe2ec2889b0468289026292927c2444a4af21c31431523276276438bb1365384d89f26612e608b315e5b85791e28c22c538892724f4a79372aa57cb584b11a24c4f8499665585249593b2464699e12233c4389b17628c5598e04a96661c3398a216558bb146658a78912462cc8993b0b31ccaa92713e4f47509992e26c2dc672e648c2aca724e1225185199614e6289b9450da23c9992b31e5799a19608b2bd450fe19c02b95e48cc5514ba87f2664c4850f24a44dc8909b2dc4685b92a16e6388f07f16e608b7873252514a732521)
(br 100
(k 9 31 0x12b1444988308729e4ccad93d2364a4ae92b2d657cbe8b992318e1d48d933091484be9372521853549c2555312728a2be5085f30a54c4ea8e12654cc111a12a564678750ce264b789d1122850b09390b11e46cd888d2444e893076614b79292c45cc95828cc728a4cc6086749c3d9214ec26a4398321651c9d9331324a4c514529c818b712914f27e55c9492b2422dca3a7604ac732444289a9764845686554d0b10b20c3f890ade28c6c427c2548b18a2153b12b20c399590a71222ed3f514478a49310a618cc19470fe264418851224fc568678a133260c4493f28ea998e2742ec6704fa568389aa360a24d420ca3a8a4a428e6393b0c22243f87928c478b123619cb189d49c28ea992126a41c31d2b2368189326c0710954512928a2a64c490916314468891cd514ec1cc6717f65c2446289e2a229c590a728a3689d94557c4ed070c54dc315590c511a2656d0c50ec2b4448692dc499331290e69384f87310624c2d16746c2b81948b14220646c8d1264cc236369620f20f824c9f0b41453714e1620a60fc9110346c49c7931416e5087613e40cad1312421cc538831653509f2744795e266136638c514f15a1222b49f08d99e24c9b0c7136514a34d4514948792721465889d2ae918639823065b822c9b28a2543d93712632c9993526233c4292313e23c48887146908245351031cc1ac44859c8b19e0b43385907327d3b4844d4485290ec4a5251534c440c194ad4dc21d57062a6a9393308b46c4e88f2bc1369086292285a2604cca713628cad07113624ca14d4488890ca1fc4789d09b51c4d48116f14e24c9099e2064ad5909548c2550b10b3044dc4dca309b4ac60854521224a48af14e1164c89d2dc25646ca293d1325a49b24e604449312de5644844d89daa251c369590ce524a9851a6a12a5693113113a19ca49325b89a99e2844889a8a10f63f87331ccd)
(br 148
(k 9 27 0xc185a8a148cc69630813145887519e3643381bca116e568b514e2c44acc54ecb097b13b48425a5449f87331c448b118a29d5306c921162224558a115a9d8c70fe1e49f0aa966484bb0bb1322dcb194613e2d46c89d1425845587515a2ec5192516e858a490616a8391b1264d84f84189f06933c5b8711322c43f96324e24c51858caa9452de5b4afafe256b085da8e24c938588b32d48d9b24d9334c46084cc8d1453145149d09b91a49862a6a26a2359f0c1634314b509b31a49c5d88f11a5886286293e57c54d2126620c1e4b328a49cd905593e4c827c95aa65145089d24e20c568992665b8a32bc314214469332cc2bc1663993e608890b21fc26c9d03f84f9829096e28ab185996a18a9a89a9332b4518598811826c849c3495a2743f8570fa224274a32624cc9b8c50c51362b4999372dc3984f9821365a98e2ce18e369632e215a6c8c50c72dc99027d7b1b43e92d2624eccf9330c22dc3f89d1463645a8c12c42a24c43e89931c9d98d27224c9b9331352a65b863a421cc1b44996a15a6c95f2c62c47544c31c49c5890e2725988326251ccb)
(br 147
(k 7 23 0x5449f98e4c86391a44c5786390e574478a390628c9995a48c399631ee2ec4889693e13e5a84f881364598af01d4b70872b4c72341444398a11a6589b8d907d25a48ccaa3656457c812c5350b08c751d8313511e57ca284a9328585981ac95ab2638669631d44d4d913732c588c113a9d81d451afe18e5a93311e2bc658cd11a4ed21)
(br 154
(k 9 34 0x15e678c753c31cab12a21c5d8812b22dc2a63a8b32ce51cbb96d27e40c5190b2c6564839360cf102a98ad05a9362a65698e0672bd3716e9d816631ccf1464d8731764dcb089310e2d45b8692365084d9591422cc4091b014c4593e2cc9892d2ca5447327a9d8ad54ca389723e2a69588f9761162a6584958951162bc912ac4c4b1a6e1162187f1691b24dc6309546c9992333c1369d8813144ec9ba062764c48d96a2765b9620bfaa61624398a4dc8d97111e3643b9610ea28c1511d44590e26c9b87f2b425a12a5897d0fa1e43f91b26c499211060c72c24886395a54c9c8271370f4284589b25985891b2bccf03e98e5b826cc72364dc3d8a32b224c6c9632be5aa2618e24426cad1462ec5ba8a15a16e4fcac92d0b0aa65143f9332461eeac8931460c64b443a065685690358c811312e21141292d0da524ac85136433d5103aa5624c710459022e8ac8931a410640c7b8792464ccb18974aca127230e2dc3a8a31065449f8f723626c4586d12a0844b8410430ce2dc4b86d116254710f21dc106b89022a2b188f1261648d12b1b22a24a95e0ad254a70812a26281c5032a24e43c8932565a854c8d08d19d210255592061fcad04fc9b2ac2984da361c43786905320c4388f0672843f88b1461043b84a95a638a712626e24c6798a4899a0912d412a899623142c48d24251c2c49f1060c72ac338590f22849088f2c620c3689318a22c3b8a73342c4bb27a514cb)
(k 8 25 0x4ccc708326c5193241d590b71365ec629451f43a8932c60812c4102488c11b219a2dc398c5292624994ac2653d1264cc4e88f24a8584d96619e2c426cc70e61d4c194510e5c4ae95f59457828e9599a4685886c857cacaa65892525a679452cc9b16a2e2608298c142c6588599a1625185644787126e678aa0a398e4d93914e58c4f8951961d4608c64cc2c4b70588a70c2122409364948f93313a2bcc5033cb118e9592513a4dc9991a9d86092523e23e9891b2668985789b881236628a31262b43f8871b24c418e9d93116a256bd895a8a19ab288715a2bc89932818ab93d24a1f49693326e51c258672764fca48bb27227c8187512b16240c4a92291921))))))
(br 108
(br 154
(br 117
(k 8 30 0x24254c1fd5f2c4344af10e56420d6111a29c9d840c8d31429d3912b176a2898871102176909412c24e44d90314e20c5994511a564ab13923c31455a360d12c49591b28a1dc4788124219c41895334484564b14a42ec1e4989a20712ecb587533a44c2e9024a421cc50d12bc23d1b2d42ac4e4b0889a6e68866a3610333448a82122498af0a32d45d88d2b2514ad09105583992a9b9932761ec7110e25c4189b8c640d752a6574aba624ac4f51b24e31446c4dcbd92313e2a82a8e649c1555318a6654906912415420d490723148dace23461c58cab5640e2b0a8a16312b07a24ab2614ce8d10b1acea087116151c8d90212246c988732ea1d49e8a0a6e54d13040ae25144f4ab484584b192728e62489a525e84d80b45eaea4ec43883071664be9460bd4dcaf11e2765149f07118a409392364a4c9)
(br 102
(k 8 28 0xfe558ea22c8b146439611621568d8b191324e1747f122568558a3266254a48a1344244094ab2b2478284b1146398688c74b42ac670ab3cc12d5dcad0de4182b4c71460ea4585590e0ea4194904898e3686492a1625086f26c1641286d122174be9491061dcac8671425146392e0a23d8589211a23249312b12a11e8183a98e15a3392d126678a08c727a1ec3b8c92b24844a8d21623c846cba899a7218e9f84191658c798592ac31d210ab14c4b88f0ee254498c908312a5191a0e62ac162989610911e450a06254a28b08592343252111e5389683a96215638979242408518750f21b43b8cf2b23cc909030558ea24c3c87712a4d86903f2b45396a14e6289c8a981e4a71cc998954ac2352112619c2ac8309312a798688951d41d4b50752b4af)
(br 137
(k 8 26 0xb133cbd08b204439224dc9499b2723442892d04596242c2a8871063991b0f61a2498f311a2843f89c8f32d428a28a7984795a2b24897a5d4245371262d49c9462724a4518b5091146569452361443488d0ce20c7993604897a518a10e626c4a4b13242444c423e59c8b564079b7076568a789b19c2b49d9530e217c3487f12e49c5726620429e47cad12919c9390614653c4b89b66c604689612ce0fc3494126628d3916614f1a25044090e4cc678b34b43998e122628234c50cf1064ccbd2723442cc5e8cf2b44885e9922ce5c4648c511a266a093927a8d82cd972ce33c468399269b899a4e0e22c4469a32a649c5089b2724dc498b523caf)
(k 9 25 0x2820bd18e518ab17617c79895564ab8aca7a46c49cac8f313f5cc31d7b15340c2d493ac626231c2a88b2ae54d4928e29e95858a7a2628d9361364a48d95b28e0eca49590ba5d5c70639421d43995726e5f48d843b124858505249fac21a731c95895142988790ba256a98b0b12ac9372fa46c15627c5997a49c4d88d102314670a16149105eac217cd4a5a4e4b380eaa99621e49f88133c9b97d0ce4b46384b8872ac4b4d114e2d4629360712f4a98a12424a49e8a716a2c53117524e4f45d0a9a924f4969ab2f26d49f94723e344be84da6e56cb8929624564a9854cb115f324969361369e898a6e136b88b8ace2d4614d127256a7615b564a799d15a1612be5652726e2453f2ae4e44596312b59c25531236a28588bb24228cb089f0ba22c688b32522d4ac9261222844b4d114e2cc6286512a55c56828d4f17a25454c53838ab2d896b2b655c525452fa2b53b09515c3664f93b48c54cac93317a588831a22444a84a99e524cc8ad53ca28a28d61952b0ad2c29882f55f23c8d8a0a6e29e6147993914c41829ac24acab14e2cc20854c9b92a14f4dca99764e453c8313729c2f4b31cc2b25d9362b44c4588ca17a1c4598ad1424e41c4b10ca26cd106b14e21c799392665f44989b1422348f08717d2c4c91372c26289f95b2928daea0b1584a28bb12a938a08c912b15a9b9312fa1268d85e967584154b08612353d12918754ca0967276624ba84ccbb2ac2b8588ca08d2ecb6945276176599234dc1c53d1272627988f1313242ccbc8a32ae5acb993f28a58539484af))))
(br 133
(k 8 26 0xc713e648949762246385894228c4689908d18e568c516a16ab589328e4d85a91e11e26c5192113131cab12908f2c47d03cc6d3121943a88d0fa4b43188f2c44c88518a28c8101fc9f26c4c4c70ba684b589316a1365d8c52464385897d1824cc918b5242594949a218e6644094918a484558bb182a2843963021d5931620d3f09b484bb0bb3144843c8e619231c9113f3042644a4b13442c464a569385f419d710a3325312c212c9188128a24248ca286727e2b4b888b3225d4872a659cbd058853c7d0ad21c2e8c91225e94654c484cf0c712258ca11262b23244797d11a1cc3788115f484a289326c28cb518a17a60a2616208707f344b11065583cc9b0b21e4968670ea20c3e86f2d648c5699e5144496512a15a2c44993f14654c228638b13446788126422c959532c61e43387b2d220c90881126648b296a314cd)
(br 98
(k 8 20 0x21c2d52109f4ec8107589527227cb310e4c83ac4cab248843aea1369e819c419321ec438f31424851315e194ac95e3cca392717626c3089090244c6393d206254508912344ac2bc409d61029482052b29c204590a721c1e4484af0a2224bb08726e4c8a0a4e1322bd130538e67982cceb0b344c911612264844909e9135051b09095e4b4b893f26e1a4288991121bca49471225049f09131cbd13d25612a9089914224c1429487110e11a1044d869126494a093e5785797a46c284a09030af484eb0908a112245a26648cd)
(br 147
(k 8 24 0xaf0af1454fcb088f0ee2cd590ea44c5843f8870ee23c6696226e689214aca79951a25a4b288715e122b09ad3164f4399210c131c9b91b13f28ebe848a6227623c6499f35a664c59652364f4908733cc8997a28a31cce9890be1d44857d09f30450825aa49464c8cd1612b44845e9620f244c4a85315a4b49e965242598af0c71942bc9fa6e3448da4627e2c2588eb10e18e4798b0ea2c227e6385598267c5797a18e5842b4c16441d65195534431cb0a7a27a9b86393744c0ea6399a1594fcc905d91f22649460ab2a28438cd1d63244d84a95e1824dcb1484162688c746d4116529227e908991492c6c1890aba30452426d312b6554525215644842ec4190e1763b8b317f34458c9b18232256890aaa146a38ac8bd24275ac212d5fcc717f0a32f45789944c0812c49b2662d49d94709f21c649e646d29)
(br 145
(k 0 0 0x0)
(br 175
(k 8 23 0x13311e1786512a22422c329929087d0ee252838578c9106958ad90e46c17a90a2611e20c5d86312a1ac408773040af485532c62ec4f94f156594b091b2667989e87951c1e49113b4fc27d03039a564e47983253b484cd18e0732b251d2b0c940c28c3994909640c4092b081a565f4a2ab2638a09312d6524538931022c495a362567588d9e626e46c4a8932825791304eccf4c4959131465985885788f13e254409922cc38864ab2192a28852c219a558c74841d4b5064a623ccbb098a6e2e246c9f88151cb398320644c27d2b2a6484d10909591469d91313b3248d8565634ac484599d62ac166959762fa236c89131a2988a39132d42ccc74a49b0d12fa1f4498988630fa20cb391b51c5a8cf0b1256668c928a30448894ab2494334c710e44c2ad030c125690846d2b3cc7f)
(k 9 29 0x2ae28a3ac4a51314548431d754dc22694a9e5ac18e6694f51c58d590eb41c306b189528a55cb99030e631c5596b0655d48da5628e4dc6795d2ae54c898f22369f89491b3cc0cd2ac81832a6e17631c8151c5794513118e649131475f4102264669472062d49cab23442cc4c4d123c3457d12d4dc40cc9064a6251c4398326e1a43592b31ca2a7613151cbe8a13326449f8ba9562de639791313ccb496131224c408ea0ab11e614598670fa4dc4e4cd28a2d4688c710a9da4219a3cd1b13f2cd3b2923cc358792c220cbd95334224c8391b2562bca293105899e898689461629088998e0588da5689909931c409495640ea588ad32427c28cd12265aa5209b9822c44789b14e2b45184e4eb15a164c910e46d290c62443b88112a3341923052112a15e25295ab219c3e96b0af1924f82c4af2c641caa96b2b647c568ab21c2ac9590213e204910c93ad3b058a925745188f26e5149c9291821629da8e2521292bd211464f44391f236244a397628e1564d98e0932bc639532ca2645184895a2764aa261625643252110e4e48d91313e554a28c71828191ab68bd)))))))
(br 104
(br 133
(k 9 24 0x908e54ec9f2ea484b98ab2c42acc712155c5b84d46392910a354568994ec5baa62a64189312912620c9aa7e16a31d6b09925231c90ac24d8cb1822421e4bd0b497328e5e4568b71069a858a5262c6393d0ab3542c416a4ec5590e9a8c717a4f45b9471aa20ca3058cf735491053c9f4a4af9572aa9081a52918e244b59551855844b53150499a4e04c5291212aea9a764f49589d1aa2644184a4a7a765b8671261fc1fd4701fcd52c4308750d22744a97349c28c51c9396e19c9f92b0e66389126c28e54d311425e9920895bc4d92d26a2b4cc93d16e1226389e9aa146b085590e1229884089092231c5b8489aa1aab3a922922c2b38932662aab78731671822dc8111e5f428cd52ea3e89d8a312149c99a5211626c524a31821aa5b8f213615a6a92924264a3a0c12641cc792ae19e418e50c7474be8a98673241cc570c91942d4910911364d4b096927426c4889da3a2d4af927266448a893b5bc39428cc9089475210b8aa655ca791d1f4574d502822aa9e59d7f17f5b4cd96f2be634998969615c421d3b0afada6489da6232a728b094147459d930b7a625849d92d2ce50453d1d5452944c162448ab18224e4f44895731218e9d933063923136122624b59232b43f13b156128d59261512acc10ab126658cc94228d411272665e577141182398559692c49904ca3a2acb48c11644752126a081544791331332ac6097d274cd)
(br 147
(br 148
(k 8 26 0x24ac6a483e8c25dc37ab1abe322a3843a7e3043949fa425a4a88c1a762425b4a3aaa2da1f4c89892464b4b285331658cb49773065e46087f0d28981a4a495e0fe4d96d0af3046584d9464fc75a6e16352444cccb22544bc9692aaad84d8af98f44d3107f2b63093f282304a88c748c599330ce10e3a83f8e617a4189b94f27e1acaf936146cf848c7d0c2504af8ad32ac6851a8e1332c4eb0ca95f2da9a93331a2c6a0a261627287292348451d550c7a2698ac21ca28e5544e88f1967b8b1a2631c9fa361511eeb28b7342664c29413124c4b687f2ee60c0fe9a8899ee31d5f23663456d492764fc4fd212aa51c99a8a1334851d)
(br 160
(k 8 26 0x122a48f719a2dc98a8e2bc27412a488b7224bc96915e13a4c8412624f84c99a31cc28eb1660ce4889f524438af17a4184f82ab0a5849e9311d6aa9451471451427b8b3136156668af4fc3dc898b20bd224245631363ac4c8b31a4204608b71fc1a4b1a6a146274a89132662bc5fd372aa4c4388952d2264b10668af2ae5a4b991f62431c4c5472463487b932262aa84caf23a8ae8992b4334246a48af2765b9332e632c5e8b315a25a609512d65d51d01b454585334598730f7244438998d61564e8b1264e511d29248c254c726a5a4a2a4227a5d49d93f2261d413e3ac8988f27626cd50ea5891b1966743389509d5148e89912213e5e86a96e2bcc9)
(k 9 24 0x1aa0ad354c926c488b51062bc4c96517a448a38ce15a2ac598993ac3129d96327a554958b52ae2bc325472c4898cd25a24651d8509bb2ab484c8c96844b4e52f22f20bd244c90912c24b4d085918eca8b127a1045a4cd1572be4ed451569a8418c92c62cc918a311b5e51d04e91b26e515350692ac4889a9022be2acd51821224c8648b10c62dc4791b10626d8312a13e51cbd0a30d5324608bd2245d4c1899112324a2aca1352be3044189d10e319653165144c91b2b62bcb99833dc2c4b09450a39aa554418c92ae2feb297a1465a8c116632c6391b16e4f5230b31a732426c9f1223945d4c726e70ca2a7618e0c6588e533448c17a2bc5595f5841fd5760c1fd7329e4ac9d8224cd1914f4bb8bd15eb184f54746c3351f07f1cc59a3aa482b53527e32ca488715e2d4609331663343365d49e8cd2262cc3ea6a5884c8871ac2c4ab0c72e621cc59611562cc6a9331d4cc8a4af211315f3dc588ab14633435a6a21451d8932a634cc9550b3106204668f732a9585aaba32499ad21751a46497a05697a9a83aa363347b87f26628c26e56cb9a6a46c9593d27e6255f29221c4c9993163ca620ea0b722428cc71664cd1d1ee2c4366578a11626747599226ab489aa8a1832664d51d2ad21)))
(br 91
(br 102
(k 8 23 0x3123945692b0895a49e93108b4e45183c8971122043d867106254bc87515c908bc93907648c498a34d4204b4937256349450c1162a482b4b11944e44b98e0a215a3049ca825589b8a309195a1dc448970d620c44cbb83b46c53d8f1531241a56705f151554b18ad0fe408a987f2be4cc1fc8326228cc70a2aa2609490a295a46c54d392762a68f9671cac4a820c688908d410fe17c998a29261bc504a30d64ac5049b276a39321825449092b2921e426d390c11142e846c408f2568ab28a4ecc495f29e9c9372aa254a28ab1020ea248c4aee1e42e2a09672c24b5990898ea59c2ac932c6515512560890f2bba921269881f8fe2ae1fc46c93266514c12641d44484992a4845a8ad0f62ac998791a51d)
(k 9 31 0xc70ea4c95b2aa2244e521236284ae8f71025a4a9827d13142304a988311d4e47b8a993917a625450b1a664e59116346c54c5d0d61824752111d1ee514ae9633129d8e509955456c9da62948518935241fc499692a61a4951390d21e44a97123a9a813e94a2653c558752664dc8f93b2ea55c3c820c9d9429c88997a524d50931464d48d9622429584a88951c1468e822455c8b0892525187713e9d97b0752d40d9612c45bd2112a11d224c70948ba131354b10f23064093532e255531062a695851d3d12a59d1b11b12126e4e4a88614a41a48944c51c27228d634ec22c4fa2646cf7068cc9b56524a38324a360c0ee518c661c554b3aae9d91b1133dc34e9d8ea4ac6b11b1021ad4504a4b544c2153124c2544986391225ca28330d65593614f4a42651d16246ca395512a525231371922b48b0951d42d8a9b6e4f4258670891ec4dd4514225c0fa899ee2fec7845a3608c179330c917c3584f15c3dc831234acb389b8648992362d5290c21323a8b591b474358498950ce25c4186b1469984aa5623a2fe8987b36e68c9986b2823dc22cc493754c8da4612a264474a34ec2d44aa6a3283a84492a28c5087d2c44d82c64a9122f43a8b527654c9889dad20e4a281d44f2a622c9593b2649c8a1153276515291294d4224419465583e8ad116304428b111d162182999121e45149927caf))
(br 154
(br 49
(k 9 23 0x394bf91b0de16ab484f4b3524474cb18e334292669212ac2cc2ac9d28c2ac950a48eb4ac6594111e254498a310e09d1e45253b27c908669ca44cb106aad22c8b48cd28a44cad14f2da0a33ac568f21d65a8a98ea1aa1483c92226ca3846c794742c4ab0a3156504a49610521ec4d8911261563a99a31c1565896224c8f91b2a648c438a33345982449d2a646d1307d14446d1d0ab35454c0f4b88ab162a799e1c889a8a0532ac518b30cd2c4918f722635444c4899e19e4e83890e514490d5162136116669212ac5f44e98e3dc3c94913354c275450ab4753b4e45448e88ea925e8162b08ad0aa254408d253c518bd0ba08315ab08932ea0d432d1b1e419a568b20d22d23e9aa9889d9332ba544408ad2c65148d9372fe3dc9881d6af96220c2b4bd0e51f42cd4505732c9d858a7213a1fcc70bd46c5fcb544c83a5214521c568fe20ca29393ac8d87b0ad24c4785f14526c388504a28792428992a12a9886909d1d45fc8109b33c44cbd03ac7f28d1d06b09d21c9e98e244c9)
(br 56
(k 9 31 0x14664a26254b38b12ae26c968a28823544b53b5445a87d19d09d3522bcd098904aa2895162604a39632d655d65094b3ab882c40c89516a2742098120ea89d626e3c84eaf21a4b686547597f1675152919225456ca8a26604d496b2ae1e5690653025e5750899d6192338d52441ee2c42447518e28c6788112a0ca498e5324598ab13aa08678bd2da1f4408970d228c3247f0ea2cc558b54742f613a2b4caa264dcb493f28e54416a522d2b69752f2244a098128a475611694f416a3a8b12d23ac558b49ca90844c9095113a5144d8a318eb499a226334208ad0b216a2b457cc712466d6123633c2b4930af19a2d45586b0521544d84931258c9d93a1811d62a9d52ca23641d2d08224c1c8cf2c42445685a0eb25a2a82d4a413a668f20a313a1ec5799a104268eb0ca0b4948b51442d44891b1562c2669211ee0b21ac259471d623c1651b059334948752c47d0968a319e2d41c89f0ca26c4983c8cd0ea3e8412c4598c7114136be866866afa1d4b103231c168550ab2445682ca520a45d01c8ea46c89a3a5144a44a4b10f64748d8930ea15a28c6118e23c3c89132539)
(k 9 30 0x1223488996233c51813a4f9d633c3d8830be5e41d44394916a658911e4204a4a8a2425583a87914231c5a86f15a28c2899a06aa925aa3a1634cc5b52b23e46c378c714627c3351d0489d66a88728a44c67a720cb2c4c90b093957c9b97f2924ac3790728e2ad2915317318e2bccf1671fcab8b386b1922bca49bf2c62b46792929e95895889ae63349e85787f19e19c499872fe1dcb18e65dd1b1ee4dc4a45cc7b8c71d401cd52422acaf8810ba4ecb3058966a38830d51221e41ecc910e5185189f19e39444cc928a1468e8951452744187b89d07533c8e8569925783acaf46c4885899a3785cd312ea2724a45a9451462eabca9e4f48d8cd1069f9362f41d64f9311661ec5591b15e334a28cb13a0578fa58aae5ec9987f1462da758e509f2fe33c478af1cab091b16620c3d8f20b12ac751961566681f4b10c22bc2dac88cd1d49d0af08f15659922166149454e42ac1e4af0ce20ca28cb1a44a822c9f0fe4084e98e0cd22628ca28d54e459a3a28a3acbd1310491422751315a2aca28af0248ea1846913332c2844d98e1135149897a0a8a5658963272758418af1d65142c5394852914504903794f1d610e4b4cd1f435877226588b32a21e4509531aa504a2a722f4282758af17a624ad23a2043493d1222c81fc399621132747590e46ca99332421845087b0d216215a759291024f84e98e22626c3087b1ee4cc908791021cc750ad18e2824e8a10e64a8a88512524e430889b0228434a8a0c744ccf0eb2f41d63dc830be14c128570e616c338351461ec9b87913622c5e9211625783ac954744e49132455)))
(br 77
(br 189
(k 7 24 0x790a31921f57f0b3504be8690fe1329c8b14a45aa263344dd7529240c9e96b13713719a3acb986f2b4b386b16a3dd1b2ae2da0ab46c6687912a324569d676ce082c49e8953ac6a8aa68c819450de33cb98a316653d470b10e640d2b13707f16a8992b0d25244486f1391ac948898f229e90846cab24c4088704ca7a5d4bc94126e44c9089315a1e49513725624ccd0c73244dca34744853f)
(k 9 26 0x27a9589c8558b5166a4a3a574b884889614f17495a4226240895b423264984e4d540ca98a994515a4ac4e8d510225428cc732451c276354a32a65cd3131a2d4b087f2060d623d211d624cb112116240c9ba7e1534c513066a922c49ca361374749091b1c42d454c89926156408be9620d61fc8e99251c4ec8da6294828d371490b12642acb328e9885198e2364489fa723668184fd6b4ec19a9b98b10a22ca295327e31d211632762c52904893924c394b113a2368e858a52578908b128e23c3f8d513a46c568c714628a94824a3a244c95042766489691b2421d4d097d126588990c9244b289092b2caa28b512b0913029d94128a1628d9aa276162ba9132a64f4908c70da95e2b4498950fe5146388123664a6222607f07f5f456afe2acc491b1832c646d471542d5a10822ce53c958f7242a28989264e52908909118e4c887055a5a9d92b2422d43c99a0fe2ac174892e22644084c9663342645595e684378cf0cf32446c931468eaa21311265896f18e262b089d95d27ea99450c95449684ac96a7620666858b5a31cb095328a67cc19915942be5d45d0b51eea38812a225a3c8c693152428cc90fe2763dd450e224ca98c89d66a8b597d192899712ce4c49dafa5a4a288318e2ac5a8ad12b584ae9532926345a4898492a2d0849a7e03d3ac4e53b51c1029d9461020aa899311394ec4c9929484992927e40cb992b26254c89a362560953243e8b54ec4a5531225ad2105a840c75242be8ba2264987f2364ac2645aa8e15e3784990225251c4c98e28c2b4c94756d))
(k 9 26 0x5a8762b4458948ce504608b31120ce4895647cb39a93325848d92b2524e49e88da26204a28c9474112898994b44a44c93a0399325a56d1925042a95f2360aa9496222613a598c1192254638ab17c1cc9494523a17c908899663049f8ab24c4e4099515292c216a9c96b44c2cc6720e4f4ab93f25601e13233894a8a2c48d8899269181d894afa4f4aa8ad04a6842584127201e9198112220695a762da2da949814b4276558c924651494891a2629e4991b474af28e05b264a288f12e1143d87528e2743122ae9c97b2d27291f23612c958752c4908910b128a484b291d32c244b51821262c43a849a3a55848d6f31c2c44c9020ea66c338811642bc7933449a6e194908cb11e124a388713e1cc4b88118e17a51c40895132558ad28a0592b43d8730c223c5189333423c8d8f20aa5984ba5213e4a45e96a252334265131124ac9e8950f21d45a93a1552dad69750ba654b097d0c595f154498b54a49e8398cd2245056909f3245e9627585b44393d27c6087597a132598b52d2104488cf13d31c9f9451ee6a82e21d6b691b11f505472424ac4f8732c4438518ad44c678659221d6639450cd4c422654c4398f1122b4498e5132274b105522654cd098f256104498991ca2159519e51463a52252608588a335425215a2546326240c4184b30223c498913ac3a85f0e631c4c8cf28a6486696a20603947c9599a1467589593e1cc8d9134744cc28e558498a32424cca48793ac4c43c93e28e9596246c488989825142649592131c13a589290f246c7b9451826a8870948ad2362454144c678a996a133256558890ab21c568b18eb51c3348112a03b2b44393213e8985a94646d1d0b114651c9b88311612c349450f624ca988f15331cab91b19e244c957c7f))))))
(br 100
(br 144
(br 99
(k 8 34 0x8b0a308b07528d1323a53c9588991a10e93846ab25e8678c21272f45088d2264e42a9121fc4d8a49310b9a625049a93924628d5923a10c2624d9531467283b30a19c999760a308927c9e94f11a19cac8612f46789b4ec6688989d891aa244c949713325182106aac96b26a4f4a488325654cae9910ee4c4a78355d49c84928a112429871ca2f49984d8892341463594227c18cbb0bb12c13e2248b26648c508d217c0d64d8ce3043f96e0899333125b89f10e1cc5d04216e284850924d4b59251533349c89115123a4a49a8b72662a24f97623ceb)
(br 148
(k 7 16 0x20e20e4295f24e44c41d59137474b894506b02a962408b491221ca2848c6b2bc394bb062a4ea286b1064dc3f881081284b70da93e19415c6b26e4fc4795e4285793b29c644514428a72565c59d2f57f059cf317627c538bd1d6c987e1763ac27c4695511e1e43295e0a64fca999d0fe588750cfb0a474be839ab2554479129c84185fc8d2725787f14e2045b98202a8c39d6bf8c126641cac90a0b45fd490824ed5d)
(br 155
(k 9 28 0x942bc671262347313e254248651962ec409331266299709f5ec5189195749c33ca88a713948c5d89320628d41046aa24e4b49672aa524ae8bb14e504628c61412ae28245a2628c6793312629c5d86957c2c45788d54c28293afa4c444ca79074d448c7f0af1453144787719615e5388109125449ca326a4c43fa3a0ca4749d8bd06528cb70b712a48ca29312da54c8e89111e2849389d94e19c2dcaf02524e57c8d0e616e1d49319e4d4cd0b705ba761cca308b314478a11962f43b93102dd855fc989492e254c5e9972562444796b20e408bb0b71765c44792a1ab28c6288d2ea5551d1754d4eb0e516e5b4c99390c61245892b2f620475828c2c440c578a31ac730862045ba7668cc59392f6b789db7e2d61d597058a262042264488649cb695527253ca28a160c3f8254a32da5383192615e27caa88114e514a492b29e5ec3193908960c9887f1268e85791e08544ccf0d1a3a5d8498eb2da5749899b54c175244728950e6d48a14d49b)
(k 9 30 0x42d3309b0891cc318cb2463cc2c44694612244c918f31a53b12355c3f8a720e47c29e5189b14e1542c86d04da4e5acc88930b24ec4eca72040ee2c87f276474851273041222824ed590a24d5272844ed390a313e47823cb394f10a61c6085708f32c28c812f49a8931368984296e15f1369389314e2dc4793d29e5c49595723e40c898874c54503fa8a32c4d8570e64d4489392ea1e44ecb11767582889c98a4c41d8c10bb24c48c672261572c4a78f324652413e41ca291ec488511647c9f87f2823148eade11a5bcb70850f22eceb194544545450a726c508550ce4fc12a539821166793533411a0d22625090a1b9284610830c24ec539250ae1ac314a11642349289b60c5ccaf94f2828186799a13e13c9292213b2353909c98a272468da1266086296e13611a539e62f4478a7a6aa28750f22c4449331ca578288a7822c8f27c5096221c408831e61d42b28594e2729a889a8a1624684f9d61265b8858a15bc9c9032566c49a88732e60c8983294e66c3f8b710241cb112621475845a8a4d824c5b94e05d1822dc4694e588813342441162553b2564d82a9252046584fa265d41d99e0408b11490949a8511124d8874ec8f93324620c658930ae35251444a2614e5087f31411627c731065246782910a2dc4084fa6229cbd13325647c438f30a88f34c49a936504919760c55bc3693910e29c28422c5249f0be5b49884f0b221c369331429d8469e657c26c798a218a538e60a148c571d624c14218ab78e6a089d8890ec284c108b2664783997a1515d49e88f4d4234b72bd53))))
(br 148
(k 9 30 0x1ca1ca51853d59040ab24c433893176728588bb0fe20cd886b27c28d1d13b63459d3727e1cabd91b07f49c0ee72a265149b08b1465e85fd450b724a1ac9b8e52668993f14549c26d6d09b4c41064d8961491ca61cae9365ec9394727e54c9592326660c550b74743064da722ce8d95b0fe2ec6084497a6382ce899372562d25898d27e5ec8e93633a9386d28a3045e8be1ca304f705755b136938a795f132bf99d544b489ab025e4b6853d355c4b3831d4f2f21acb68612b624c62a8a8985eaaa24ea084da9216272859ca2a265545091b18e1fc918c54e42b51d0bfa4659ca99761ee31c5745ea4e394a78774c44ec54c89abe928ac99d32631cb893b2ce494499392a69f82b51d13b54c5da561462ecf305d93664c3689d1461cc798930fe56c918f729c870e52c654c958508929ca1424949f26226c0ea72ad2a881cc8d24a1d44488f2f413a959131e62c47296e11a2f46d0a795f4ac5894124628a9d93727e628729132622b4a7a662ce0f727e57c8b4ad1b12b5b427c5653f49c362bf85e89f1461d4b495a4cc7289d4d4564564234553944cd6d0b14ac53cf730e26c3dd6931a0aaa284e95a0aa4ac8b24629e9b96f0c09ca14826d352b23dc9196f13557c6b0e515a44ca88aca6aa98a8a3a46c9fa7257826d4f17a60c958930c61dc40851a3a838162ac93524e2644686717a4f8194b111220c234772824c4428a12ec2c48115e2741361acb111e20c4995b2de64c6592715e2f49b91626e4e4a30a39371e52515f31c4d4bfa2646ceb)
(br 156
(k 9 30 0x6a81225243ca764d8cf17648c3f828a368e6578919d62a666a5641c8f93328251c0fe6693a44c8e85882c4731d64f8790a4a5613e29d3b35410e4f8a10f24e89194615322caf9ee276514918a2a6654c389790d50fc5f46b1ee898488d52468e8898911d61fc29d4530e4cc7b95f23a41c9191f27e3b85699a9a898ade09f1d6919312829b8799631d68d84e91e0da13626ca391b0d6124369165b93d0be1a4508ea226338cf0ad1423f87b13523c4389f93e282116569331064f44f8870da4e81c5351361364391d28c13630a9223a54d311312ec274910e6304c709d8d514658851a265146793723618a0a7906524498da54c628a720e4fc5891b4d41b55915926ca88eb1514dcaf09b51c2bd231474c412246caf47411a26d7110e1fc5191d11314f2b62bca31ee1c43f88d14e41c8d92b4d444d372b411a579821d621cc740c1711cd2316f2a24dcb48c516e5797d2be50454d4f0c111e8e8504a71962ed1b11b19a474870c131c2265645899a4749b05899a23a8d8c713a11d26d4f14230434a8e0668af28cb393f0d220c2aade54c628b71363045d91b14e798b791b06d2853116f09b16e668beada2a65885518918eac8a9a6218e6091d4ece5)
(br 152
(k 9 28 0x4f42c49b2362a66389915314e58c499472b48989d93f1aa65ca284da6e2ec8f9335b446cf30d528e21c668eb2d61eca28bb1064cc354af9e646d2b08d9368e8a991327e4acaf17518e54ca291d40c394668c73045e85196322628e2bc63839936a9829c57aa633d031130bb55cbd1032e658dad31e1623554910313b4dcc788f1aa24d7515320624c8f93d1aab5847a3a1590eb5cd4714621c8f8fe2a6928b1a36176136958e512b1fcf313b18e3ad5d5444ac30495aa65748d94103aaa64cc31c6339431c72a3a2562649b831a764f8b894624c4ac51c9b12628cf31452bc254bd2265b8a385d97a5643544fd59182394c71334ac354f322628e7ba4e13619446c2c87119e26c408a333489a8a05392a3dc9d8cf33447a6e1164f84f8a31e449c7f0d25685d49b2ec4dc730ba8a226e4991b2c409f4dcad23655c398e511e5782bc334b1176388ad11e15e5a49e8ad46ca10ab8a25e81ca2f5375d43892208996e21c2b49310623c23ca31364a8af0af10e8189f0af2f44dcbb3ac1132b47b8cd1024fcbe87314240c26cbb254488af17527c284e508b23c514bd19c1763688f90623c898af5641d68994f13e40c679590e6244474a98eb2265e8a31b12b25d98e17602a9d65a4b10da0eb2b4a312612253854c912ec9f04593624c3f8a32dc1622a94231c7993d3553512b0a331c498f726618e9e84daea0e618ea999a0f23dd4916913f31d3505892a79831c9b1223283aa4e26a1cc638f751431c8f09109b31cd513547428cbd0911369281cd5344d0b)
(br 164
(k 9 24 0x27eb790b0ce23c9e8732e658c9f1e633c5088728a12a51846c488f70b719cb2aea66426c9d8c53222dc1da8a4f4928514c09752ec478b727a3dc628350f26655905183998e5d84891248c7993325623c509aa0c727cc104a97623ccc8e516e12a4d8cb2c453cc18e514126c9585ea6a9ba4e03f09f3549114653831c9b1464c89a8a286312b354678b3a365d84091a236638930c71ca5186a96e40c3945b90314631c990911465e8658a73051d04581d97a7b8b712b49c9f8a9a6a19c4999b1364cc51449cbd0c127c499350da9e8a294631224423525132304a089b40c1cc2b89323627636839a9e5884f84f9222844c8b11364e83043689b10ea2ab211a22c839352e61ac8f06723a4cccc98b29e5bcc488e8ba2c42a95d182146928572b211a4792710e7295e0ca0652c55113b28a9286732a24c24e47ab247423d711251045448e9250d42bc7287f26417426d0324ea085889d1469a87324607c1c9410ae579270ce24c1d85513a1dc3f9352841fc46c9b2440c67288d0e52dcc104acb7304950aca5640846caf0b140ccf08d2a64cc3d86308d27428c3f15326c3595f08b5643f98e668a893d1892dc1749506292a5bc169221e44989293a1366684acb72644ec5ea6a14227caf0b70ba518a985d24e48ca099905d4dcb79621462649285d40c25616e9a96221c1365149f27a274bb13528c62899354eb)
(br 114
(k 7 19 0x1228e93d23e59c39a3a53c2aade13b2bd5326a15e3384d90216f26c3f89912a4e826d3b564438a798e0c726c5798b0f74dd2713d46c474930a70518499364a86109b1464199113a29c928c12dc488a106524e1cc4e95e16314226d6f1854ecac9272c4cd)
(k 9 31 0x4589f94f2bc538a31cc4a91f0fe26c5b8aca4e0ce3288123a334498ac85646d32226e668612b4564910ad5d415eba8e62eabe8398bb0da2bc488bd08156458848aa64f43085b99a38a6a11354c2f42b4cd1762bc7b8b10cd4f483a6a58d1b033d35216488c11262c45787f1363348f01ac4f99144ccd146544b486133a5e450a8a3145d8a70e6244de9071166242c4af24e9a89924a2146093a08e8c69a88727656ca987320e4f46092535428a4a95913a54c2bd851262fe6aaba1061332bd3f0c61fc8597b0ee2044a95d19a4756f09d1765548d91f26e4949d8751122844c88514617a5784491657417a4fa4e1452361d5352a60aa579690bd5444d91d0c2214ad0fe15e628318bd276494b70850bd54d3d19a7583a89b2364749993521619e4cc8595344c4ec8988523a21c5191b26619c8913f27c3d87312226a30a898712f4ae8aea4e1232665691d1fc2b43f9aa0a8a4a19c3691d23e20c9d93314f4d4ae84f8750d29e8aea4e569d6089a3647c27d3330648c26d5327e27aae88929e2642053b0899aa9386a8b21361d6668fe304ad06742c4893a30659c27c8e8aa46c509710ce2a27587593a4fca997615a4d44184e8ea2ee216b89362261f8759422ce4a817c4d8824c84dab215a26442959142255451531774cd5f3061325e86690b17526d3b0eb574335270459322ea9d86724646c5ea3a304b731c21c334438a39627593f0a344c4c84da760baa265e4b395527e3346310e5144c9262b22764d94e1d65e853d3533c4d53309b46c26a5687f20e29cb393b2668e827d4f2ae4dc4094719a1fc4d93b09b19a92889a36244ac86a8eb1363898e23a608b88eb0732364dc3a85693a2c53514e2240e6458a326c1ccbd15b4cc1c4572bd03)))))))
(br 96
(br 102
(k 8 24 0x4c44b9625ec9993728a2042ac1fc8107f1f4ab5649c8c512e097204b712a0e4bc88e8b12242c44787f24e3aa422742acad0a71dc508459390721ec508b71574ac1b9332bc0523493911251ca993f2f21dc4e8a10f25948d09112a4c8a088ea0e4ac9d927122559321e4328770e22366284c95e0f24a84c9126292b0ee194458490aa5b49d89316e1f44a889216484a70a7242508ad0469560fe29d4112615685845a461567991b11b2dcb105d0b71e5310ab045264989027286283a91a81890855a821944493f0ee1c43c87d11d234a28a09422549889d15a2c4cb)
(br 87
(k 9 23 0x895653b25a4fcab2c248c9b86f23624c224b10b51229c8474588b54844f8b310a2f4568a14a4475454dc499132761949f88f2b22422568eaa2276564b313246c2be1bc4fd594844849323648d2913b40c474950bca425142769081ca8aac848d215244c97a0ba1e4929452a62545653b0ea2c45f4f34cc0fa908b32a65149f88985583a9662be4985997690849916948278932b26349f95326672849a062c44aada15646c588bd2448d13313323a909490bd13d4845993f58417aa08ad1894753711d1e44c844c53cb0a464cd211e694823a361163dc4785d93e2b44a9132664f44c8615140d60ce448b993b312aca422b44a8588b21a94a47926646c710f31422545993326e9584789515d2ccb549c2f449cb1282256a489323a4e4254994c448c25c4cc458f72ac890999131ca604c691d2621f4ac8bd4a42d90651412b54c91a425d82b8e524c224b108b2641944c8e525620c4992a132508948b546cb704e5371128e85253b12658979145564394f30ca0e644ca288914241c9584f11613b394394931421ac5d92b0a220c5384693e0ec0646512b2c483a422d52908b46cc5)
(br 72
(k 9 38 0x2922fa27c339124dc10b2ce634b78d64ec9ba924cc2acbb1668e8a70ea2c22f4b12a624c4ed1315908ea564dc408932ce47cb7933524898752a63f959256554b6a3a0e43790324659c839d123e112654a7a765bcda9610f21d4ae93f2fa54c8998505224c929375442b24ed271063cc2b8bb1022b25a8b312e2ad7906549f474c486507244cd697911254cc5089ab249429c5e8ad1332ac5089d3524950b0bd5e4c285645557d28a19c9b865246908771422cc31c950c715616441855216144b08f714224217855b0a0ba5997a2b4242448f744c4ea4e09f1962ac1dcb30722b45648949cb79621e625490858a263f84a8b113a32c6387b23a1428998a15a4dc27c7f18a226a289d2f2498859271d54113326e44c42d492da095504c51591e4d483f9332c4505795c42cc8192b18e2ac908751211fd391270ca13a3b86b2ce44c4983b8b10de1ac4989723a31cc527229c3f86288241c9587926415624e7b88b11e44cb89670722744197927226440a82314638972a61e49587f12642c539033545043cc4c8bea826550b09949c2647910b174504750992f40fe0fe58893164d50bd2be31c9085e8f20f2899030792cc2649090b2ac2fa5894116646cb09750ea2f44c91328a7988e25649c6a9750932646390313b4845748597a3188585f5591aa54cba8952365147b8754ac638e52064856d05689fa822cc899210ee4ec818c72a62146a8bd5643a8819323488585bc51c85b16494ba815564b10ea35551047ab2254638932262b4598bd2063951d029895aa62f4b594123a27e1784116f31d0b0ca46c9b87715949c4ec8daa251431c459aaa4842c3fab22e26a8e22429ca622262aa156097524b31065548392b1760e438933474b89131275e4a98651272c4be8559134e52128e3548d)
(k 9 25 0x12725618a2dc498a70b34dc6585397616e6388f0aca8a24ccc96b2c24ecc493908913b1ad4910341c08e2ea6e0d6199560fe22414c6b49d210999029880972dc6b12316e538794844785b89e1c49397a12e2dc4984f0c61dc42c4b87f18a5393916649c8196a1262cc990598a61669589494e16e2087f1210b308224c8d84f2342ad3910a2724c9ca24624c8903f9323b85b8c524e13c2cc6711e29c7286113216c811211265a825d2b4c4485033dc564a28598b7524c2846ae641c951590fe11a23d1d1622840ea2c49e9664743f8c51212844a88e8b23544cd4110b1ee1acbd14f18a638919324f84185e93e1fc8eac607f564f30672b20b34a49f16a3cc4e84ca822428e8a99aa2425882c84b32d3902088d2841788111222c7992614f1ee948a111e272b09e64987524e20438a525989c8ca03131c9d2e616e4489ca620b724cb50b20ca2245b9aa23a54ccb16207525c448f32f431c951390ac96e638c524e42cb988912a2f4991f43cc0e23b81742343925c9b9332be48ccf8398e249caea9e584499665cc4489c91d4f448ca10aca66544b096b27a204bd1514c4e5039a3a2d45e89c9892a231c4f9414ec27c630bc961484448b557c98a062b513))))
(br 142
(k 0 0 0x0)
(br 88
(br 144
(k 9 26 0x9b89112a27c4d42fe9a9514a4798910715a4234892925e8728539d64084f8911fc44c5994919432d0b1372521fc5192b1e6195270f32d44d8b714f16632c27c7d16e252408a082e8aca4a4a53b05553c9a9751294e41553707f1f49b09b21c4d4408a093933a899220aa0d626c1c4e54a49a8531641c50727a524328391362544682c8712243c8e626e3e81cd5326e4cd2b122578948735842a69d9550ca139164509330af2f41fc9313616640a52272a0848a6a7589a93709f4a44aa4e629caaf93e1949e85715e1842c87f2d206544c910cb224a484f4bd25214c5187f49c5a8b79e617a2525190e4e44989988d26a7589b23c3ac2cc2d53325628d272da1ca9a87f09142c504f31264e44d9562a230aac9490fe42c5b87d07d1962522ad5916e284758a30a61fd270bd4949c8c1ada26cbb04d5591352ec2b29a8f25e86527a6349595512509fab25eae2216a485d8922a27989b16e4e5310f308727c2bc790d21663cc9a8ba93f11e4a4c2955156ac82595e4d8348ea33e5d80b40fc328aa5787908393d605890d22c81dc3495520e2aca78b2488579030fe25c3493f1164ac558bb136b08b897d027d8954c55935189164b0ab24dc9ca6208d18754d5929e664919372aa4e4b0929524cf0a7a7e1fc5b93d13f2762664ec5b88154c6253d0ba4493113b2da31491a722469b8aa89c8565533cc1749122c558939ca0e54105644696d4e49193716e1a4e51240b9aa69d93119628c4795520e53c9fab215654d3927a4dc54ca7a462c8a089893d2bea986916e23c939372c227695951272a485b4c2a725449e9314d454422d2b40ccd)
(br 152
(k 9 28 0x1491225a4b7ab23cccc93f28e5249e98d2ae4cc1131753553513e1cca3ab2184cc98d2662a97a26a948990b493e4cc5988f0585355649f89aa922641aa48a820f29e8f32f49485aa269382a849d592ba1222c22a89b8f246c89a6a0aba6aacaa624e4c97a1275fcb0a5202f96628c4f97a4a45388f11ceb01565ea92488ad081254519292a617a8985e932564498a742c27c54c1d43dca88ee5bc8f0a648848a7e17a5d9470bb15c3ad3d15a1221d44c8b30e62d41f4bd2ac2ea5253546c21c644eb4a4cb2721691ee948a496a16922c691461e69c89915625c9b0539372269aa060aa292658fe2765992b236664174d52e24a4a98248ea574204ad26c1324d8611f426c870790b08fa564912529a83c8e225226e4f91b1fc27c2e26652b15f574db9c326e5048598d2ea4d49b2522a85388f2d41664ac9a87d2443889925413e85a6616916a9aa2616942cac9570aa4a49e8990e25e82cd3540ccf09e839ab240c898a31d69a84593611e4cc8d9372de3ad410bd3cc9c8ac9511e626c4fa5213525447899272244a889b2d44995e11610b22caba562849986b12627c3b91308b2ec1c8a316a1fcb709a94919e196a38f24e44ecf32a22dc39481056a6a2c92709d9252c24cc5b9ca2a69a9991e647c93ab25f40b71e4811392ac3282e9352eaa491b4ac1e50b02ad2b1e65acc493f54c3e96f2c224c8d88f28e4c8554e5504cd)
(k 9 24 0x27c56ca323615924a314539070fa5e85e93e13b3152b1593ccaf1b324c2f4d5045ad2276204928f31b4a79b133e1e45789326c0d54ac7287707615c8b0d646c9193324e28c4996e1ca3f89d09a9362242c92b1e648ca384387f3145b87710224cb50ab04f90e18c399a30fe3cc99a4e26c4e8931425d818d3cd2b5645687733e0da18a5793e63c319472460e69a84fa665ec5a87f33c08b26a5753b24a306a98e55a4c686292e2ac22cbb1463dc499660ea27ccb17f1362dc629530e6196458af03e89b5ecb093331a28c354b51891fc2e21fc3495115a25d351025b89d0af9362bc348bd33c658678cb1612f4448b08fa4ccac93b15eae93e2a656499aaa1332f52508b46c354f30b308129e2343c8ac8da1364498a06d314af2663765189d395130a39332c6b08592b64dc4cd070ea2568d89a94613e5444687f11e26cb8b061369c89308f0fa26c3faa60bd164c50552b23144e91b5742a65ea2617a41c4d94932a5b49b91b22617a959024b85913223cb78932b61941793307960c8987513627c354bb09f49c9b85e9463023089d2cc4cc54c318c52661aaaf86b0fe9583aa46256224bb33e166899272364dc4096e13a2662cc9b9634d48d8a7a2667c235831595743f8c532ceb)))
(k 8 22 0x1351d4498b50c72ac5641e45852944c308a7ad2216a488991208d49442d132d21c4e513b4acbd5c47296d27a154a29350b21e439494a4e4ac9c8933145387996e12e31ca485e91224c3f828a9497a5ac1acb71266284489f32c544628815049c9d60792f42f43c95942d3104e485a6a6387591311e1bcbe9074a44987290218e958791e64d85e90b332514a493910226c9194115f112524759230eb091b36348791023949597a12255a4e3cc27275a525d89a88597a09f2f53129211a9c8f32562562d5290bd3144c4ab14e2eccf07515d12a394b9829166494799492344483b16e23caf015e9c9564dc79881234a492b112494cd))))))))
(br 116
(br 142
(br 131
(k 8 22 0x5c9822f66692914151439862ae624c2f5231474d430433d2b16747c1ccc5159594bc9612da1612f4a3a6a4a52d0a1a36326ac96f2c60cf58c52a96152b89572f64a4518cd1c44ac33ca92441b48f8549225bc308892ca3249e9291829c852d8315f4ac27c5d86289f1553245e9454a411a2f9521722bd7d2a4a287f0af2ac3494f10e4dc398c91222e43599e3060e61dade19e668b392aa18548bb25618c46cbd14527ca688f0732443e8811822fa438b948c4a4548bb28cb98a28a2a561612e53529a2561dc5d99f2f633969123554af9492de15f4ad4112b0b7a46a291652c2ac19455a869e85597523c61c5f5452de5ed2942d21)
(br 133
(k 9 25 0xa90c505285ea82594a92e2245353162fa4a89f5a4c88c12de23e524998bd0e21eea09871352665c4b38a49ee1b74d4435e4b293d182a28a28c16349892905ea8ac088505590628a1ee1fc514928ad304ab1221024a823096998418a29769385e8c918a1e45b8ae12a1325e8ca14a39810640a4e48c8b07ba8a4d84cc2ecab514cf0cf15624e5149886358c919435f4102998732924c45d833c975a4488c10ea2644d9272e41726082ce305730da1344186b1ccc993b0b91562545693518cb28670a651c9194315253d4527c116a2a529587b9270a29521ee5ea92214b7a960ce01eac253ca310a3c8c913610a5587f1260f25d82f49f33c448448612542f4339962440ce2ac4b8a32f4ab96714e2dc5c8339751922dc5512a244a50bb0aa2dc19c6797a26c5c95210a9394f16e52c9e9232661d49d8a72ae59c634b9187215611875bc1e4528aa0f2948429762be4a98a18a2accd085122254498bb13617a528314812a448ca70a528a518324735d448ccf14516e668528a70a7664be92912226c8f13b2ac8b1290a79029996f1293429d93129a5242454509f19629cc289311a1e44d89119e2e25489d9562465d9495e4514b0a6a1262ec4f92319e3253d0810a52ac204b91265f4948ea10a1b44d8912fa196548c92542f49495514a1b45485e9725b84f8832762dcd19352de16e898b7a464f49998a7b84684086d0be1fc478852e424ca295632427c548930ae224348ab0ea5b83e97a29c29e5c8c695629c54aea2564a93d30521)
(br 141
(k 9 23 0xbd1fc812f2194b886d1222d25296509b952a292514517a9e8a08c532a144b39912e2204a29652549498d2721021322ec5ea8e122678679560ab2ed3315a19a9e8a392d5044f57103ca5a9498e19a5143e87911a152409292721b42acc710a254514a08a25c43dc9122c388a392d1025148993729626e7b9492aa25ab489697a19a4cc328793142bebc85499e1525e92310e122204f716722c3aac22f24e57102ec499023dca39915144cc499b919e5fcaa9870fe1e52d12a1529caca2829ea6a169296684999524e4968a498e988578f727a2b46298218a0832ec9a9732f6266a1963116b0867895116c88b498d1454cc314cd25aa083354715e52cb49453265ccb1a9204497619a62a82594a2a7a19ab882d25499e314505450bb4b47102a5694cc91099abe988628e61762f4c10870832bc9987b0fe25c4c8c48429825582b4cd26c4cccf08322c989ee143304afa52958aa8204a2a52252628a912a555431611ccb496b1435cc156a1ade4dc27a22d672d60c69b8cd12a64c930a5b062faa1935346678a48cf48c31ea492b2d2294b593126e4e49a94b15248d2f0a1ade26c3188b18e59d13197064aaa5b49b99757cd19732ce0bb57cbaa6a2be9592925a4c44dc1fc9a99f26eb396d1715ec3b98b246b08af95531c4ad690a92da6a43a9690ee615391674f464d2f4cc524b78bda6e4d4bb865a2659c9c9410a94ac57c555414cc58464d672de21c4d9772e6458b0a7a2664dd233dd21)
(k 9 23 0x8919a0ca16e4496d4b41e4610974e427cc105b9123b84587f2b44d84ccc52444a49699e252b08b08cf59419a31d332e2332a597d18a05798a488613222b42a88b5149b851466ac2564b889518a2e2388bd3dc19a2a4f720431c2454517a4dc66a3e19a1eea297d26e47d41141137161204bd18a29e8f8714b498a6a09511e3343a93517a514638aa2522522a98a27c1f4314a910e2e42e49f14a408294c51fc2e49b099a9e25249831449a52d08a52fa15e9a87f2ae5ac9706098a1265b8bd146c493109313e3142bc9513630a5c87f2ae25c6b0349451614dcaf049a524d4b30cd4b42cd3311e31c4dc2f48f18e5484c4a917a31c59c831664ccb914b29ec399e126b98af96b2ee5f4cb85c8d2aaa57d9f0a95845dc9714f2dcc485ba5a2ea29e9b8c9272684be9974d45553115514f4d4628b730aa0827cb953455446a5214a458c111e28c498950c91854f17b2dc4f87f0a662c9487713557d45141172b98b9867ac25dc4f87748c2a45c88126c2e49b8a6a8a5f4b088d0bd2dc998a7a6a4a53b3dd21))))
(br 144
(br 129
(k 8 26 0x4f8cd2fe629892fa4c45293b0ab89f15553d3525e60c998c12de10227c898a90fa53427d6f1124ecbd09f63427c409331822c9b226625e545351124185383ca366942a8950fe23c438a115254c5585d18ea8a6a2245293128a5f4910a786293b18e999994d48d9371334bcc096b246514be98d3064c5390c72de2a44085c93e2245388997a46c578a798223620ccd05e9b224d515042a2628cd0fe4c4a689b2fa2052b09b14e2a29d89d93e2045192319a4c43f8c108394e5c97d18e504c908d881172628b32266293729e4ec4d4af16b4ac3a94a28cbe8870a5504498409562144484092a236364a91450c25089d9822d44d42c289aaa2fa9585c92b4ec27d7f0b948cbd26211218a27c4cc52a6a504af1421125389b946204318519721723f931126304c93dc18a1564acaf2f463852a6a21c608832ae24cc6849a9e334aa8a1a8a4e53d)
(br 131
(k 8 27 0x1022f431405daf26ca825bc4fd0b15f246949512e42e539514515550cf1d44988d1220915c45cca988325a4f99b1462fe578951261724685daaa11a9c8948a1a161fc538b52aa4f4418931464d8694d40832ec62a8a15542c9f2724aca193511260c3a8558b947c519232de2e4349b250c9a8a10f260c558890ea2457110b172ae8858b95f418aa08b921628a48c5c97114660cbb1562443aada19e9989aa7a2d4152a285712e1ec558a721657c8f885aa61765188914127c3c8b914157447d352661d4bd29412b42c8fa8a504348791561844493327a28a9a9290bd2161562ed4f2e428252cd926ca884f91a2fe3aa9a1454a44988d0ea2444098209b314a288b1822bc304832566682a29a8bd252a788529a2244993d1822da4a4af0fe554528a70ee254c9)
(br 133
(br 100
(k 8 26 0x14f514989361ec3385c90a1364688905c93e938989161229d820c8b2dc9984f92613e2dd131961271bc584a788527a4f88913613c4988b0fe234a305c94618c658c511224c3e8ae0ea4782445d93e13e5083294610c1fc5509b2343385c87f2ea0ec9e9510f619c3e8832144488b11e32c498e614227c3992918a3b89484083a9224d88f1264f45088929c2e41cc288a127c6588916e08927c7d0be1a4338bb14e5e84288f1961ec4989b1462ec939413921fc4f545172528898a73041164095f182668545130bb26c9386294a28a2f45b8a526a328514b73341cc890c123c95)
(br 93
(k 8 25 0x9f10257c9e8a78e650c3f90e17ab094111229c508a289b2be1d4c512233c6096f15526a1fc928408d25d43c95132a5c8b71261252e4ab0bd172a689f97524e24e9a893a9e1b2b78989ee5041643657d282284388910735cc2548115729e9a89f98a5741342454d26acc8a08c53dc4c53d5144fc5a87b9525c82555324e3c94a17d13e5c8b526a5543b84f9461ee5598927a574658891823145e8b714e24d2914b09fa86949610ce1e4a897524a145262409750ce3dca8a6a2243b93d2ba5344a8511162f571)
(k 9 26 0x750812e40732e54f2fa27e4d54124649c4985c93508f172a98811128989aac20c544c61c5594110a62ca895f24ea7a520f23a985146234559722eab08771122ea3e822c7d1723645a9613142e47b90e24433c4088b14e2ac498b724a4d82ad432462f4c5a7e252afae229a4ec94a920b52be9d97f1ee0914ed6f12959ca4844d2949c3dd45156ae82e55109b2e21043b9b22444282acbd2d4498b728a32c608814c49f04c54327c469a330648cc29292825244a4bf93538663c5295f18a4f89b16e61d4309f54d132ae47c9984f8ee13e4492720c504529a915659ca49612624fc489850d926c4084faba262928771252349989fa4e4a58d27a15213e2de519512e44485ca9a254469290b9087214214102289465286d09f50c1dc6109f2a4bd09b14a5389889f11e29c4193d0fe24c4488b12a2a44a5452ac2f4a28ab19c1525e88111222c3389514a5b81727b93e0ea5e8892d44fc49c8332c1445c8a994517262922aa8504558a7141196398b50ab19c93945554328102a195f2de48c5394d554b91355446099a15650c1cc629574ec3148308b60caf8a28a8afa1d44d95f083205530bd2d428a2e4a531e18c3d88153c2e5230b928a5b8a298218a489330b729a1566799a2a65cc9193310657c4d881152244608cd27e9881d46297a4944489519a4ecae93d29a2d448ae21722f46088119a20c8d14d09b4ec2dc91a8a9489995f10e10cc988b2e618c5847349d2b)))
(br 149
(k 5 12 0x16719231452d41302106bd93f11a2cea19371453349995f)
(br 137
(br 100
(k 8 23 0x850c224454535314b784da3632c478771022f49991f14229a518948ea2aa6384f98210a5c84a5452ae4dca787535653492844a3e5853b0c514a9184949105210a948890d22f45291b2621541e45909f18c9985c9022543b8cd0b91021ac3391b2965b43b88911e2549993731c8f99e0bd14a27caf0ea32c1945291b314518b886d22414c951023040a69a9420872f440972116172a28951121424096e0870fa224a994129a234bd1272944f98512219c498cf1dcf7)
(k 9 25 0xa9096598ea3044a8a5262584ae96f28a24c5e45c98a2862555314560c348891021413dc4953506518a0de4d8f74a44a48916111e32ca51291353dcbd2e612916ed38bd26a22c5197353c0fe9489119e18a4487513b4942354d14d13624c3f8b71024a47913518a528928c512aa085e87b99e5486799631c4a44684498a4c4c15c417a07a3dd355c49292d1436243dc5d08d2e2288b8a8a16a51529085504988895449f0a68a526a54c54d5f27c4d52709f1dc4a4890a9a6a4b49396b0ee4c59b2360cf27ca9a4655c8305fc4d9ee5e4c292316d49ca7a825bca59612621d4a688d25a10a2852924ac68d90892a64dc26d352c25cc2364d95326e48cb097317a408b8ade53c1365c8c10bd584448b54a4314a78895444d49189f2c259c9b8892ae2522f54f3023342e4a52965cc8d09f0c1224948b22c24d431d4326e53cb99511b2338246529412525e8c713610221c4f91b25a4dc9a8733146785185e9ee17aa08a094a1b233d350f7136b997217a164504a5246304b9ada26a988225792a2668ea19a126608cf11aa680aa9a99e2041729a9373149155429e9499714a5842e462853c7514d17b57d6155424457ae69a8628ca0b71d45548324a4b4cd86911a4493b4cc2a46294511254c498a547c1551ee9491a26c4a4cf0a25044a469129224234911460ea5a8948ee11a658cd075364ab85e4d911b1e45a94a08f3dc365412a429453c54a6a504b991b26e998b68c516763c5296b24650c54ade08d9525293711a4a51f12930e09b1e48f8a32369a92311f22c234c10b527c1d54131d39))
(k 7 17 0x5cc52aaa0bca3e3644fd5526ea0854caf172a8a8a4f446855aa62e4b496b26e4e51f2aa3dca893d4d44d43649c8c95154315f1775cc9e9614cc26a3dc4893d16aa2832972142a889991a1d44f4bd2de918649922e4cd8a91ee3642ed1f0ee5c424c6caaa9a897b1a0ea3256f13513f5c53d2724cd310509725f4918932721dc54c8b09b20529))))))
(br 148
(br 137
(k 9 32 0x1625a8478a79822d44c8931410b62049a8b515336458858a6649cc50c1584568155390409232c2545534b46c99e5988903989d0ea2d45b8ad2cc77062aa63644387d112166588a10fe28c5691618a4b44484595a1e459442b1a4cc6c86c90b16e234a30b71d43645750b18a2ba4496123641846d5d13eb884184c4d928c628b70a32bc38951020d2d28cbd93116e664b88ea2343e89f28a2853507507d28cb52f42cc5a84f97a6584f8c126a648b68d91123044e892aaa0cf4d45a88524a3684f89c95aa285b8b316a25c53c7513a4dc8f98a15a2e44e55d0a31cc22c7d36e15ab78ae11f2b4bb94317a5551b18515118a27c5b8c130a2244ea9e54cdb96524a5bcbb93717a204aaae21352e4448cb0e6998c094529a5ecb894b2c65448f9322622843890e235352ca494aa97112e4e44f8b316e264428c10fe2742b647d352a65c8519271dc998c51121f44d96f286418a99920b54d4204629452aa1bcb095115b4d52d3420ad20c4e8774cc56d7d0c52dc27c7d161266648468a098a1bc2e85b9711d456487197286c785451f4d42dc3e88b1662d55b0629721cd330691666785c89d3253959cc7)
(k 8 36 0x26617218a10607b21c7f58ca595b28630421d631b24b4d98b52a65249b0a14d460d7d1824f43ba8a2b649c3c8c123e2d4530b91063e84192e17216a3249b12e988508bb0f6918478c511a2853331c26cab14e13a65a3627c4b49aab217aa789a8bd4ec09b4c42e49a9275144b93928e10e918b88ee62c53a362369585da6628e558cb15347c969592c653c9d8a34fc49826cc72464c48b09c93b29e8385397a49c498a318e3982749898e2d49e87712b2f5250bb16a17a28a2f427c8113617a518a2b1a1843c8550692d43a8850856ccc78c94fc28d5512b494365331a513e9a813e2d5454fc9987924a3684fa965c8398670bd2ec6288315117a214b90b12746485e9962dc20c9b2663052702ec56a7e28c938c916e4d916858558991622349b95f0711514d4968c116a4943788d2f44f94f2762dcac893146578b3))
(k 8 22 0x2d45ccbd4c4528cd13f614505273064cc498b388114131c27cbd0b398e49c4f8b118a6484589393e1468f8770c72a254cb32be2f42f51b1ee9aa2622623e4b4999312ee27c9b94931c9fa460a0a7248c5889144ca692727e27c8909aa4e4dd2b0bd4bc5049a9534f41ec3a8ab11a2865e96526a2c547098a925c46082e49dace5fcab98309f50c2e49397b19a33c5b9472aec59234ac2153305e9ee30466931292544ab14752c4cd6f17d4d42e55342d552ce56c4d4650ee5fc226aa84e9925249cabe29c46cf72de1eea693727e26a31c5e8c92b25bca69574c4a28589972e63252f12f4cc4c43dc98aa25eca28c51731622043a8a317a2d44d4b910a2744694a3345658548c46c9191218a6142349b1133649a8578c74e426cc915629c57c774ec0c54fd23276958295234f503))))
(br 142
(br 104
(br 133
(br 144
(k 9 33 0x12914a33c358751162921565b97733e2ae6785bb625aca593111e2eaaf9075f41a8c5a9a2fa2249e855a520d439835a92156cc8968755345653104a55926a558a52ae4796a1312a41c85119e1d5610f205a9523894d3340be922449313324a49e8989265587519a23c3c8a90cd584c10ab2525e82956132427c5b87f27c913162e85f0ae21c148590e211248cb58ea0fe348610751e43683591e2dce506b33426c4515905d50ca30244a30f616e559ca0ec468ca33c548a194b2b253d3514f4c45e462c94aa218421879152224518cf2d41d55507f2942d49d89b2ae28c2e84d96e33c9a8a54b4b905c8cf17b2ad4f25a4a41cd672be1728394904f89329655494b6653d431431672522adcb29e1dc459b526c2ce5c97344c1e650cba9131aca78a514f2ce1bd730c918c5cc774ec504a7864a7648c5e88d0de1d41fcb70b716a2f4ab3460c12c25656729a2a5291b55544a48b12a1dc3f09f19953c53c754c56f1510564e514a4d498afa5443399929a5ec2945ba5653c2d56f2c20ce668a8a4e558558ea1125e81a4b503f2a41f4b70de584c2a521461ac4989b19e5f49489122c28649c9d8b72624f43885117a2a4ab19a2d44f9610ab23c4a9821823c85e992c485a82242e8cb1825a8d22e42e4a31520a336a4483592a09c9a9560b5224430ab1724d44d13b0a32245712905d2249a9611842540aa2e912228558a31520ba2b244b6a63cb5abe0ab224510b92aa2a44a9922862ac1ed3333c4689e8690b744c9a85111a5e44d56106912a648bea561920c94f4bc8a896e2e92d189534b088d13d4d557143192534b0abee58625412da554ac8351925243096129433d231550d64f4b59232569380b927c9b15655c938c917427c4d8c91523486f11e2dc62c7b1161125288d1fc1725b8b50f62ac535292aa49c1ad3314a3a8998bca869883d8cb67cc7)
(br 150
(k 9 24 0x15652c5292b2c6684ac94d1824d472851d571635e4b89722a4aa85492a2d489362305490aa0b5224d090206b225611676342922049a9b129417452881394634c11342545188f0b89464d4ab184254ad14732a5553104ca922dc678ab18e22c4a8bd15a2942cea39312a41e5610894ac1ad7118244c9a861354584ba8534c720e5bc8904d6346a8b52aada8a3aca26612a2252b0ab099b064acc7972408cf16715a304958795c41fc2863f96d15a5c8cb19e304498a90e52e212a959564c4990959ca50cbc94b10e664b88552622b43cb4a17931c398b92626c42a8c1179152126559ca2d59507919528e2e8815245245689955428ca491e2ce31c568bc96e10eac84d8be2643084ac5d0a32d44c97216a398c13541771264ac6559c899a12aa10266855292b0812c872f40f2585b5146524898cd12a9aaa202f4a30e52dd431852e2a596138a286a08a5a765542d54d59c1bd833425645648712729a504ac9671e68f8b395941d29)
(k 9 26 0x151089aa2a194d0c15842eab38b729a6a85caaa17153c899a529abd9850c92f29a827cb912c2a85f0d24f49587d14a60d4913e70c4596134e5e4948751754ac4a467332504608510fa614bda4e0a317212b4cc7916e4a4b2824d331725a93d16744c438a7a964d4b7aa2295590b7156368544a09721843a8931961725b8a52560ba938559330fa4a8c10f20b92ac6390e0a35451313314a1514cca4972a581228993d12a998590a21a43c8d3a92294b796a7282ac912aa16a9393514a594369a727a0ce564a59ca0a34cca49132b24f5612fa1aa6096f6042dc664265612ac9d9350f2194304a897231c918b5146062d2b29e22449aa22a2b3ab22a214ab397d5e45458f30a2b29a9a74cc2f250d515c419493a962a253c449556245656f33416ea88c918b32c608cd16120c394449492e41fcc713d4a452523072aa22825c855843224338770aa2a2478ac96a1e42e4c109135424461252998729291224982e55133ca90ab32e5e4c9877296634659772de28c5b94f0ab33c4785592660531)))
(br 147
(k 2 1 0xaf92f)
(br 103
(k 9 24 0x2522b21725aaa215a48899544269a130a634b88610d25bcb293d15f4a54519916a254498f20da4d8234b90974a4294931aa28a4d93715131ca903c9722b45782fa3aaa225c568a95d44d56514a4f48f84d8b3a6a5949185494a1528f98e1aa9b8578aa152948578910914d5451af26a1524988918e25c5296a9c89693325e9882faa1ace5ec24d232824d4545591515dc20d6d15126a48c9caf214a5b53d13d1895455f1354cc4cd3104aaea0ca579351364f42b85998e1fc5c92d4dc2bc54a5290858d4b286292a38baa6a5cc2c6a3b0e2a2bf8baaee29251c97ade0c74e4a894d44c282bb82d57b5bd211551bb524242c7a8631e899371375ec32494a561362ac3b8af1375ed6f07f0ee22c6394525652ca50a892a44d711612da4c4a492b26e4e4a1899aea9a8bd84d8ee9784aa8eafa3625a2a44e4af1962f45584d5512728d854a520f62565589f26e1dc4786311a22c3f8873262366588d97228a948bd4842864392109514c219232d507025c9907a294369722f4ba84195e2d412c4f5210b508915e25463a422e85d5432a2a39560e22944785a9471fc930ab22c2e4b30b90d25d44493d2ca4e4528c912a2f48d06d0932d4a39594b42cc5c8af16a3c8a188d1722243187b2a24bc4c8af28a25c2ccab91609735479097a723e859a261661565788f11a1e4930d51162949515a166554354b915e51c22c478ad0c64a8b52442b26388f12643863849a36254c92a503)
(br 143
(k 8 24 0x26e5b9aa31c4ba72254b28eb0b75145a899a9a152304398790aa4685bac637a968449711ac2e64997b3224f4638bd16ea8828d5112628a65a0e0da16e5a8871d641c568b89072a45548d4a45946399113312f4b5671515fcc493727a55444d8505b8ca54441cb90e623c24cd513732ca3a7226e21caa96328e272a5a522ac7f1510992e452851992234458c127a0b928d2926e31c5994116e728a59632b2988948b91392aca286b5244e45454f11e4b45153718e51c5593d2c64ccd393b17a9a833431c9b8b91aa9ca2632c9a8898c739444ceb1563a92b)
(k 9 27 0x46c304668a9264a68891e62ac478d525e8996533623c798ab0af57c9194d14553c5194b4e42e68da7a1674bd5514f2c260caa9851e62ac4c820513099514559551e62266aace5bca594d6a416a2dca88970a25353956463d570bda369b85b8cd14a236a292d16726e60c2dd772b2ba889a6a2269e83355f5542bd6f16755d41054aa24dc3f8b72b215c2645695f4e43988f102144c9054465236a29413945b4729390fe5bcb98f324663c1d55f27a53d31050cc78b0acebc9991822869c8c929a4bd1b2b228c4f8b348411e5986695e156609310c118c3043c902156448599aa2d43f8668910c63544c88d28c2b4c940c3241ec4b95f1e60ba4d92b1525c88d196554242aa8812ac1592acc11523250717a1362acb51133540b50f64ec7992b10222c6b26c9988d30a13c4f89915228626d551061130d68d9721165796e0aa2d43243f12e60c468ab1025045b8969aa5189c8b52a23ac59d2d13e2341d4b717a5c4838368ca2a4a492b182b285582e95e2a418c3b87f1525a98b0ab15e4d897a622ce2bd3d09b1cc20857992156658eb03e89f2dc658989465c4c29451062642d5651661c45689b11a1ca6481f46d1826a8236578e519446cd52a43942dc3888d2ca328ad1023547544c50c50cc141c934a40be2061fccd0a52cc648cb16e57cc584c5031967589f12f4a4931675243942dc934f440d2326e4ec4cd2b20e4d547)))))
(br 100
(br 129
(k 9 32 0x7293b14960d4712a1544988b1452a4394bd0ae5349c85c8e6304a70551525785ca421ca1225784893e12113e2544caa2294548a89ca1c54533e17348472a6615e4e4428a515414e5ca8e0790bd22c4a9631ca53902628913948912a1dd3b31622c4682306e266a284f0de44c4f87f1d653c2b8732be2945794d081172568bd28c0c529d4b2825d467ccd22604d98a69c528c15252f17a4d415e5ea42116af93146c438c70429062a221c9114a2b42e45145e906154244c50b25783c8af3342f51b05946d2bc194ad26249855d212361b43f8a2ade594669160491262542b54115119448d2146c9889f2665482724193e2a48d8a515a6399e18a28c569aa1464d4978cd10a2f45254514a44c2b8519725cc2e53315126a1dc6086550428c609aa12f524b3a362e651cb38a323665d390a724c56846ca494e13e5254514a2e4b19411aa2b4a3a560a91dd4f12b0214ad204d38570fa094dc8390e6535610ad2e46096d4c42424f8af9392445184aca8a8a5b4b29791944aca71322a4234628b396f46c5189190613254a922b41b489182152a088d8e2106282729721529895e1520e24188d98a2365e88da824c4568b933cf7)
(br 131
(k 8 25 0x4ac548874f44988f15e19a609ca244244a30e55643942451b0ae56439aa22ec8f9350f21f4528af136315390e2504b90a48c606317672a7224d4b11b2aa4d4ac93b10e2b4518b90a35046d0bb11b27a4ec8f9ca4ad670731dc23ceb0a49766a828e5c9511265f4358c113521d3915223c6293d1aa2929590b27c46c6682a54b5047290210e236a597a0bb31a5944497b2ce294408c546c2926348591f2de4dcbb14a28c919222b427cc117a4ec6695925452c9a8279caab8b49391061cc4987710228c4fa520af48c16146c4f56f19a3ac518c62f54311b52cab94f09197650481052d3d46d6712327c50c8d94b0c54f4528a89062f4578cf4ac3ac4989b2ae53c448a31822bcb988123c2be8d82ec810812a48d84f8fe15c2043d0c52f54315528d290c516f282729752924e49b9350d21b45e8cf99e294b915117219313ea19512ae62ccfac2252a78a32ea29450c8f12a2563665ca8252c9a93d42d21)
(br 133
(br 144
(k 9 27 0x3225bc31d3b143352564a7a8a4c453d7f1431135cc40a863dcc488b061112ab8cf2621459d2aa0a31121a59d05a2a8790e52764889d840972538a2832aa2548a2848aa23dc47848889674369130fa4a8729452866282a8c72945d08f0bb28663ad611e302a297a0a22ec4885c8c22525b84d18a5ac3502e9721723287926a5542eca516e2542953d05caa2564af89531267c989550aa294c709e882548489692f45bcac9412aa2942a8b72257508f17619a638639222f43e8a50d62dc308638349362265b94f14a5ccaa91220424c5905917a62840a5208d28ae59310a7936408430da2f47b8a52e48509309523c538b72521f45498214617229c3387d19e10a29cbb18ea296d02118ec38398bb10a31c8b0bd23c106a2867b0e23c4a4a726c32c3dca71ca4ccc506393b2e59d0b91363f86388505330e4d99d0a73343f96e2be2149307918a2ec5b93e13e10a2e44d8c79ca524530aa8a65b8a70531269a89380ecb914e24d51514172488851514a43d09b14e2ec244f73141342a94a2be2cea1a7a1a8a880849118a408f70cf23c3c8478a326c5293d0854a45b8cd09b31ca915111a3343e8910a89761724da8a14f13e2ae3ea8a52c9993b10a6284d96e0ca44c9895510230e3e8f718e334a9131106af830839145116428410f213446830972334a31874a43945ea7a1462764f84f97a57c6785d94519e334a90e531c23d3d09b10a7052914c31c6288d11e20c3e8cf0f23942a94a2be256a28a526a50c2953d2523f89213611e4589894a3dc3c8b90aa204690a917615c638b7126112334a730561)
(k 8 22 0x2a4b08a3266354388a49021b4398c119e2f45c93105454949c5154b0d64c4911454a4c282449527a1e43eace112898514a91721e4a4a6a15f0bb13227c5ea92a886d282276b78c516e1aa60827c958952445ba8a2b4514a514144c5048509f2e4949ee1ee0c8ac2a2a9222429d2b1454a41ec48a961a458ca78b724624cab935524f728e50c7d1491e427c32c9149c12b584912a43049514326a494a894f2561e49b1451529e8a298544c0c1584504b94a429e5189314ca293d2ea55c4a8691229986387b97a144ac8b9294e501c92714e5e4a593d112a08c70b71ca29c49a66172514f726a33ccd))
(br 141
(br 114
(k 8 25 0x252504a28871524d87f167484a5887095a524094126c50c5ca8e5cc3992325e5d8a69212ce204b292a25298818cbb24c4a4c107f3dc5a4bd1291ee20c3f92f0f73043d88910e2f4898731524c84ca661312ec50d2112a1c4a394908350431cb91261ec4f49b1325289111e0933dc9988f08b2f4a68c10632ec398870bb1529e8892424a4cb09ea8e50c489252622f69b9212665acaf8831432be49852c9e843096b18871261cc8b2e60be97824c1049910eb08b08a54f41329e982306178139122044d89108322d6707d1752c6308979374844094b0c150c9989115f504a39314aca7)
(k 9 26 0x27a3c9310aa51c4a94509b33440848ace1b45682e6678a5aa22ce9789ea4e2c2a3a9227a1d6515512ca20489871262c084a8652aa7b84c8979220ec3ac512d21224098a5485841e46512a2a22e84899a204544f715135463873524a6871322bd9331310ad15f5cc8993d0de2e60a2c7a62262aa89cace0c6d189c93d266d385453118a515952a4122544cf26644c9e98e9a86947b89e90ea48ad1121ac898790aa634ba84198e1b4998952f45d42a29a84aa26af94b36a21c4c9832de3dcd089a8335632d660c4c96f2d24aa7a2246298d0f751449d3929a0f712a9a97aa08548a4a8a50498a520eb0faa497315e2ec4894d24a2242545d8a72625e93315a6088516b1ee594a6976122a897f14e122af9751d6515630f764c49d731372be3989399a17a979670a951c524a3a86292244a399e2ce152a18b91d62bc59c8327a132978a1a8e1cd2914314b4a4678c119a1ecc713719a544a39674cc4ccb18cd286304bf9872526849e8f74c52b183226252254a295114b0f54317d5d49c8aaa662ee224bd0bd9874a4b99a72564cc9c98a0bd3069eb12054a569ead62969a850c608eb1962bc668c74f45c9291295146284d98322ca4913272a68a18a8aaa10aa09312926245554d07f5d43693926a14d4cc6292a51451499b1a05db069498e15245832d432d2504a49312722549aa961162aabdadeaf85e89e92a21c6388b29491833c26c6315e2dc9a8c15544cc9c89b2862ed5f0c54aca28c72d617a18c6288b33a26cb598926a514b7ace27aa5824d3d525370a88279262a4ba96b60c299392624dca596f19e306d99a326a2dc5287315148c999734bc116448c515f19420d2b2622aa21cbba7a14e29257ac225e59d890c522648c6788f2ee24c94a8a2664acb386311e2e54d057ace4bc95aa22264cd3517713d2a4b73dd21))
(k 9 24 0x991ee2662ce9c8b29ee9a92910211a2a4b68911161dc659822828f86084da862e4b48912243dd5713d2543944497a25244ace578cb27a3344d85ed2913649935394ab84a47b9570a64d4429ca5c8eb28a244568b712a152a089c99ea88a08595354e4608e514622c7595731c07b4a4af27a2044887912a29447d4113933c514bd16e62824d3717231ca28408a332e5344d8b928a4e46393b59c4dc5145493926e6288f31e31d4f06b089314aa83d28a1e424c8511e20427cb919631c27cbd0812a4126358b0b6a2f4a34a413e2be578d623c5bca318e2945494f4f453c4cc4cd4f3157305454557cb3b1209f2445293712613e2443695e33a3c8468ee61c6685e92a1364dcc709eb121dcba82aac232c949526786299d0a927aa296155c13d4a48d26e2546581949ea8a4e44a8a294a2dc3c98a26e448771454d42f48f0895841125197214606b2e4b7204224a88b7304052c492918a204a93dd210678a52a4a187ba6a4e4ab9a131a4bc8f899a6e354639792ca4a531)))))
(br 96
(br 129
(k 8 29 0x1060ba1a4a71721f40ad29cb193b22653c4192f0a748429d3d18c5e8d508e3ad4308f1391521cc4a93b27a3ac4587b17a539120a929c9f0a957c24c2ac5ca66224af04c94e5986a8484b927c459650b324c4a98b14e14e28690a3613eb782b8049724089ca7a6285584f9021cc248590d26243c9392761022ccb912a3548d849aca19a315470a91aa2d4568793124e49d91b4f42ad3117a388558224ab484c49490af2e4a388b13216f484358851264f8952364685c91b1954844a941624408cd36255c9985915a2ccb48558811ca20c469721e450559132a885c9255f42be2ba92102b089d824caf2ac8d86d1025a4b28952ae1123e89f0972e4a90a913910a2545491a594a0ada2722724696f27a4ec8d98a27210a549aa0bd2a48d9211725383a89313e564d38a7132654b894d4c4f709908327ca384c8f2254b294927a3acc7)
(br 133
(k 9 33 0xf70ab1321223342e4ab10653c2a52928e48cab9ee5243dc794ac25d4b0a91f43dc994cc4993b2be22cb788f23e494a789f13324a5bcaf93b0da2d44fa522ce969570bb52c4ac4120e2964488d0959ee3e85b55111668c4f8bb062a56bd8b549c58c2448324650c9588d1161ccb392d52453c958b5116234498971320fa538f219a0b914e669594ac14d4b12b4a409a66aa22d44687d08250ca4907514e50694f41ec3593d31c4a816129e664459ca4f8cb4a46a96b24624c5a8b727a89853831c5d8b71f42094920e4ac4f8834a41c92328e2b44a93d2f43344b4950669527b8ad17a4f4929132969883a8a484b8b710224c2787b97a2ec50ca720e948fa048a921a4ab16a2dc59072040a92558292c22ec6388d17a0e5510a70b532cb78c72c20e45d98a2c214e4b8f21852c224c46ab26693d0b7081126728bd11a1024b8728932442448f18a07d2ac4688b31c6693d22431c948830c64f44887311e0d265a262de18e5b92a2b216a16a255491592243c88f18e2465e88d0c7314349224f49488327c14e9488f106154a88932ea27c988bd0bb2143493d0cd314a90e503aa56314298314830f613c3c862ac2408f7062a4e3dcb38d61591ec9107b106208525512ea584c28b707b1d48914f41c4693e2143144495211a224198690f220c3143b12224e3a8470fa2142f9312ec2248f0c51ca2d43e86b33e3dc2f8852ae1044490712e5380e62e89f1220b4e516a23c4693115f2ae3dcb38bb11e29c17879a922d4988a1a0e53c2d4892044c44881d93e234a694f1d41fca92ac4ccc72e521)
(br 131
(k 7 19 0x504958a58d60f22729e91b11a20455891394055a568da7a4e5291430f22447297a9595f0c62d49c9452de1cc6294f0ab11b2ec46c9307331427ca70a719927c5585585a11c810c517272a8622c5ac1d4408e52ae5554116a524a2ae623611a40a9617b4a464c9f4dc1723185c93d1d4d388f0fa91850d291432465d97a9085a51b1ca2a4958992764b4b28eb0fa47c95032c55a72314e512a204cd)
(br 141
(k 9 30 0x1292a5852c21a44c8815245a54128622c3a88516a1ac669252661728989122419a5492922649c7b8bb2821cc488b51dc0d19aa548af5253d13d2542c61d47b8eb4a4918f32662448997a13d1aa514a9122b98ad0504830a91f4f70d61ee31eb39474f42645b8ee106b58244f72044f4950a914e22ccd0a39ee4dc469432be25cb2951296a48798af4bc52cc74ac2562ed5f0bb5bc8997726e31c9ea621ee0833dc264a70d61ee65912112b98b728a22c18a5489726e3b844a9a12658d4b2861321cca18930b71dc791434c44a84e54d28e6c4a599f292514c699a12e298b3829cf34bcb996b2664dca394319a49c4aa5628649c4a8a94f427a5b9272861522e53313d0a6a39295041f4c71412562345a9432ce22c6388912b51c9108d1721cc628f71264cc4a93d2825d84c8930f72a513394664638d0aa2266b49892624e4a285457316150c5c4a1b569e85c45ea86c78448bd5045856b0bbb12a68b3a9216714e124e58cb30668c478c72869e87d1022e54b13d48c29c3065d98f2bcd998b18a3acc39492fe958352548b8aa24e429cb918e9996b57c081584292d49122f4758af54498937256614b9a5e1561cc998538c51ca2344788b12644c2a49587317a2d58f07d1dd5f27a0af1264488b256204224690d61fc638a71962ee44c369712d2554b692f3524cc9c9450e233ea48fa1562dc54972045926448820b52dc5d83e92e4f47759c2242a4930224a959cb71bd2903e8e604f224af12b20c2993d32648c2358b13d5dc4e49b883196898468ee17a234913dd21)
(k 9 22 0x1325986d1025045e86b0b92243149f0c524447c7712a252568092578774a425c8119623c204a296613e5c9750932d43f82245655127c4598b1260972bc2bc1ecb927c658d296694894a7a0b54a49e88d5144e45cae66284689f1d62443f84ecb72245a87731c4dc2dcac973314c492a17327cb58a791e1664087709f4dc4f41cc9f24c2cd5707748c1cd3b09332c1e4953dc25c4492307527c5b8952f52109509a1745b87f10a2aa408b918e22c598612725142425c93d3144c85ba3e2f46a9521ee1524084f8fe2dc5c8c717a988485456a45787b0991ee2e9892da272b9ab22d23a81cad61523b844ac20a7b3a5f4ab8911755111e1ee1d4448a912c11a50d592f4544224c548c1522664bc834a44a87707b2d4ab96d1162f42a4cb2044845a8950c53dc5e87f15223c3144b4f42cc4a4cb47c5453107308d23c2c8a7916514598951292d44c86308f27c488810fe2523b84c92932c22c531294c42bca924ce5)))))
(br 101
(k 8 26 0x411c428a518f72da554459790729128983ea921c48388515a408512624f42f4a2814c5d2acab11e20c4f8673565283dc554dc538bb113204638338559ee0ca6789d91231c478a761c5d424c7ba162ac430a193359c5d9374b41563dc26a1611361c9b84f2249c8969763e84999a2862ae9d97f12252c5854f19e174af92f24e4e49b8f731444c4bc24d5f4cd1b16126e2cc8b06788b29453c6707e6ac5d8a71ee3068d889a6e14a1849a8cf16612c4f9372d61fcab4f427a31449a367584dd4f41c44c4f8ab1d642c9e90712694a420bd19e2be3ac969452924f4a18a5a5e48d1b2765f4938328bb1122550b11b31c44c5255f2e24eccd0ac9225f4a29350fe2664ed5719e4bc9e9272ac94a421023ad071322b4729395441564dc9484cd5f46c102899ee13e31ca191325251421a1615f46ca284927242c538c73342ac8d9070655d52d4843dc94a925844c8ad1ca4c541)
(br 92
(br 144
(br 103
(k 8 29 0x25c3c8b094544c3a95f25e4dc9c8690f2638bb2e267c998f70b25ec4f8f31062f4a50614ac26d4105c56129655c9c92f26e9a96f0fc2f4a29412a21492911205498e18c488b50da4cc4f88d0c50d22147b0832f42f4f31ee266558a799a4b92f26e2162d452a62ac859c4ba262d45584d50b2764dc4493e3dc978d616a18eac82e8da2a29a8a5152be83dc9b0e620c358bd15e4dc6f03f88342d2306287e4d4af86911e2a44d9660fe0890fe4295513e2a49716a19420cc50852f43a82f55114f1743aa6a0bab78174ab17a4d43a81c9351ec3f0670f2528aba4615227cb30acaa2256a19354c503103256838bd94326e3dcb785298e40d1b)
(br 98
(k 9 29 0x2dc2e28986b5048d82331e49d510fe4d98e2527285b97a106b78b509b2bc26c9105ba260cc278470be1fc3787511a2bd330832865385e8e61021023888d1224f88da462de46d73046a262043a9933462444d8b989b2d6544548891024b4a693e1069584093b17a5cc5393308113cb092b2d62343ab06136638a8a463d82354516e1025e8a2b0a12e1e96609113327c2348544c548870972f4539233dc21c919372864cc578c72525d84091b1661ee5492f30e514a513b11b0d61cc1ac972f410a5e9021fc1065e94e18c2e8c718f26c2a41c4910711744693e09616a3dc4193e1744d8811d418e27c3a91a9c89c94a81827caba8608129d2308126c4b8af2de2865484fa064a49b8bd14a8384d855d432aa524af9272564cc9183d28a21cc717b07931c5392e10ace83999a244204f716a1ee1c4a68a52ec584538438ba12429cbd2a45844ec911062dc1247b8e24f8b084d9221bcac8b712e03992eb087518e33426c2114e5045a8b09764084d90a29a13e564948a7292ce9410bb2145d3950b)
(k 9 27 0x6b0439024489111e448c67293b24e2440f48526c3f8b51491ec9183f95267c98828c871cd0b10612e8d83f850d672ea1ac52d512ae4396f24e4cc3993112228c9b9762cc2ce2264a53314d4ec11a2dc9b10e104584810a62ec9889750c9392342c3393727c3620e51d457d8d112564dcac267c0993b0361242e97529a25d0b294a782aa9491208d0a3215131222ac16e518e21465492f26e65c4494925613e234c786f14a4ac733dc2667bada11314e27c8950c9a9270f316e1122196f1224d4918a5085204518918730970c6a8a428a924627d2d0ab14e0a65192916e27ce50ab245610e549c276b08ab256af9310e51132dc4f8a75cc09f25c394ab11e28c28c811ac919272be294310e51464d4194958ea27c269511124a4989491e40a65198f2d648ccb8aaae60e6959ee1221525b84f92e3dc0ea4797502625c4f946a7a165e84ac5d4146428751c4549ee4c4a187b94a4d4bd40c44d39135053d672f65b8279121129583b12d1ca5c4a68a192321c9a9312c21ccc709b2d41c46309b0814acac93509e18c204972f62d4ab08516e538a192b244256ac8ce8ba3684b8d21024682047296e244af94f26a2c22248d0da2d43109696a124d89352a50b20619c5799a0b9a56558a197a40c9a85ea460cd50c9189f20610ca712d17aa5885ade2bc9c9372364a507)))
(br 131
(k 6 20 0x5490312d0c63da0626c5499e1b421ce515611a6696f14b47c94a7215651852c7919a25c518e55246a8bd08f90e394a48bd5044092b)
(k 9 26 0x28e0830da50c999452268d92731a5492d2fa5645182a254842a5a144495410f628d6724e6389f1660bd14514b1c49698a17ab091b44c598a30a33dc46c6123e524958ab16e102538c6a8e2ec3dd413945241328dac228c599712fa1026396a2820c50bb2145a94d4b49395f3425f4c71491aa5ecbeaa225a49cbda8a2ce60ca49132c24094f29a12c3094911244cbd23e5f4a283da4e21c2886f1762c22d2a098a7284f98f24e1e44d85d16e3882dc3998f2f463d332262b44189b2965f45d8cf3dc5145b97d4ac1ca544810e23dcb08d51e65fc9691f29a49ca4ab28584d46287f16e2945698e1caa08af0e6184558bb2520c74d4a3a964bc0c251d612ca2dc948d4961544a08a09ca548245493dc1ec244b31612a43f9651362dcbf8468b897359cb092325ea893714155c5456f05b9521d43584b852a6a59a3e30650529146173184e50948c5544b08a916e234678911aa448f744c4dc29e4f8b299e2b44d86d2de48c9b92f0cf1ca5488f2ae47c394b31462dc668f744c948bb1c428e4d45a8a90f26283da4613e2e8a514621c558512821220993dd510da5c453d4114a44c9a9431666a82e94e2ce02eab2a896107e0f6a38f753c358584575241392314a2c226a0ba5487153c528992cc545410b5494a18a886105d26a489230a629483113089244528a92b4cf40d3905492f28e47c948810d6a585eb462366385bd1b334ac831e8dac67b815231d2b42cb893b2ee4dcb094f4b457c9f0f73945195714719a2644091f2ae3941768598e1ac5e94b146998b31430ca2a415955c99956a88a31472f451c9715e156438a513e2cc5a47b9472de4ccb0843aa250c4189795916a634929432442a4cd1614b49c83195a6786787b19a28c530810268250c254943132678728e60cf2ac4715927c33c391431d4598b2a6a28d4f0368a9102559711464d85484f8fe294c740c33c57d3544d31)))
(br 148
(k 9 27 0x59c9092b2a21bda118e52449c28cf7242b0856b2630e5644c92d50c988aca660e22057d0c7151484999311745f4a28b51ca50c62b662420f710e5e9672422d45fcc516750ca2b422658908909993e628bb11a2f47bb1e1212049308725659c998493cc176a191f1163cc9999e0b5484a190e958c759ca09b30c516ac78484bb13229c7d2de4093d05e88b2ec6f0e52a29389ea8e2427585da5e14750ccf12118e998678439024c4bb88d15649c569e62a214e408eb2fa22c205931ca4cc5688f156498679333dd1b09318e49c9994b28a136a393912b504ac9aa26650c484c52e24c433d2b0de20c594bd2bc4dc3149f3148929e5ecbb11e1bc4b8ab12120c194408ab28a29c478850c249862a7217a758ad50c59d6323e4eca38908931164ecb1a7a0bd5154908115633c5249328e5a88d9492c22d4499aa28d070106b0a162367b885a8617a3c9311f4ac93927a35422ceb25e2b4798932dc5989088d11e4f4448a2827d2d272224c525e1c49b040a164dc9c916184224438de2b25a8a30892f4314af1663dc07b25d5916a2143287d31267840a3615e3145451b102264930812b424ceb08918e5b8a09aa4c513)
(br 103
(k 8 20 0x1f8c516a3125587b03f12621424c5511e1ec23c31956838c497d26a584d99230f66384da6229e52c4392e25659ca4a764bc1ec5588f4cc26cf316615131c5a86905995631ca50c73345f53907b1243356117a31412e528cd1165442aa8a0712acaf09e8f650c8740c15e24d890f618c4d92d15650d3705d09b14f2d48f05a91e52826d891612949c98e0aa2482953b19a3485993718e9883d82eace3dc4694b0c63cc9989325c224bd44c15eb79872fe0934bd4b5dcd399b36e26cd197b14a838a5b262a24f54309344c44d3515163c958b79e648c5bcbba661367b8294af0af1a45a849a2614a6284593621c1125791a31c33444caf18ea88bd57d1b)
(k 9 31 0x15f05591246cb98a313e1dc5d9493dc4188f28a1565145291b13e2ce5da7a1a94f4c98ab1e69b89198e0ab9ee20ca193d21c6394f11b3ac3e9271362bc5193710c0bb4f49d94f0ee5e8910fa28c4d94512ab7850cbd0eb544b70a70bd2ee57c9b9410d28d8950bb5e446852b525653304daa22e84d9432be3f8aa8ab1492aa998d9a8648c4ec3fade968c3a7a1023093131c11263935124a78910a198e4b4670daa5a1e45a8851b55d4b88aa18e26d451611c417a2048911a4d45b945544234528ab16a1a4988bb25448c8b0a788b0be558890c2418449ee1352045a94e1362245a8f729e1c4418ab23d0b0b898e26cbd89f29e2d418e44ade22c4195f0813dc9b8af28a1128da262969c89300e28d90b0ee9984cc892dc458951364984906731c2245a9450d22ad8905d0c648c5a8a30812dc4593711e3f889a722722dc469512761744894e15e29d0333429e1564491b2065e85d0bd0895e5230a723c9c89e8cd2d429d370fe15ea889341c598419032a214e2ed1b12d42c5985290b2a218c419270de27618c7b1762ccc713d14a5445389f161236524524c72f45993948c46c2be8d94a9982e97117aac844caf0a546d37066828a328a2af8a50cd1c4ac82119521c5d2720cab090b2e2498b591311b1765289ea065c45995927642c3789f3dc1232ed2d08b27c28a4397154448c7f08369c3ad6f24e4bc9d84192361c4ed8b1233dc20d3313b1ee3ac5286317a1e50310b30e0fea898e17642c5d16613e8993708725e286b38eb2263344b8449361243896f26e14eaf9a714a16a48c9b98e3dd1b204c5))))))))
(br 84
(k 0 0 0x0)
(br 76
(k 0 0 0x0)
(br 144
(br 131
(k 8 26 0x858216a097126e4cc9c93f2862955925a0c918c439514d46086895614e4cc5197a18a9197210b324528bd11a48c629435bc21c314bd16232c6888d272324afada14a2f51f2aa1d42665042f50b13625cb90b947d4d1232a60550cc946859511924dc9ca6a26ca08c1195314c697257c505831122a62346489b312a68504b95bc504a9aaa2a649862953312234488d11264e54514126a8fa9e1893249c9490f23043f8cb2be42d3d0b10891725350b0da589492a621447ab22349293727205396267c9192d42ca6a6614d42c96ada1569e85898232c628b795e47ca285394a26e0ea2a22665594f32e4b44dca724658972162688bc8d2234528584b694646cc92722666294523e14e294cb0ab08f5b4a79452bc53d3d4d4cd)
(br 133
(br 92
(br 64
(k 8 26 0x1572be545430c74cc9faaa252229a114f61431c8524e162be8a10ea2a228463a260bd44dc51b133460895a7605d1712f4dc9590ead893b2fa5e4e2a821551c4b089d97ab685e8aaad617aa185da9e282ac8a09362462f4c51b155c20d6116b1154507518e2c2ac94a09b2144188914323c9993b12228a4f86294e5a4c885e8308895f43fac22aab88629620bae29412da2843a9920e6176a78998bb0bb314334a784e2aa9391314e146a287f584558a79431744a43156156414c628421432e268cc996b2d252caa8872e64b4a0913314d086d26c28d1f4d457c898a0a76194438f30c72f44183e92d2865644f9460ca5581d4c52ec1d4c117361424e2986517628cb105d0e626ade832af6314ac99a0ca26cb794327669c1061f87f27c2099237a5f4a29272ae1d49993b12d69c7b89d97a2d52b031ab21cc369271e61f45a89f12e304438ab0ea4b4668bd22525)
(k 9 24 0x36e18cc949462a8648c29c508bd4cc4cd270449629d8bea7e2b2a082eb0a0fe968648d21254ec9194f17a4a4750aa97a2c56d07d122a28aa88529420c998d10da2c22695114e2c5351822a65652530a24a7993613e4183f9351ec27c8f1251a4b684f89b2dc2c52d0cd2ac4b4b0a5212d2be5d4b69362a69a983246638929761761543092951427c6397a1126c4a567ca685ac184b72f453d351453cccc8b10b728ca586f2b226c29c438ab1126685b9822523d84d98e34231ca525c4d4b72e26e44d51332e1749197a18a4d8a6b425044d46906288759c1d93f23e1fc9396213b2929291f3242f46499f5b42ae9da565542c24b88726a1563289b04f9222e8b0a9a1a43f9292462d4c2a8a24e4b4c10750928da3148991f24e588439422143488933467c448c513627e948c15644b432559276514515710ab855ab29d94525a5545a95149456448a822e2504948ea26620d35085135334638c928a1a49b6d42c466844ab247ca08830fa2146488f24e24426d5514d23e2c4753446b04d83f8c50d64f8a73244b8872461bc2f4a507b14a7988989f1d41ecb717d28a55825cbd1923486e4bd1e626c53c750de544b59712b231491a9a1793446285d1432f48f8628f65043ccc913354429c62b42565350a115914e4488510e294bb014cc5244a68271432f42f84f0f24ac439851250fe5d83b0c529c524aa9a23cc3149704ecac8ba49cb0956668b72c573))
(k 9 34 0x4d9592922542c88913d4a417a4f8a549c3f8a187331c418930bd25220c3e88d0fe2545288f18e8985e8712c224d450b11362249494612d2a65899a15919a224488950fe28c479622765e94e26a2a60494b15c4532b22344993d23cd989b081314c3a2625454ca7051936948488a30ae26d450a31426387f0a293e245270ab94e2f8514948610ea15c2f8830da1e440a2623c538fa07a42854c49c8b0f62144194527c4987d1a40a6a994310a10cc889310628cb709b09a9622242b93d0fa1d448953584254a718e214cd0554552de2143e94f54c418a30a75142b89311e5299226a26a5897b0f611c4a99a104a4ab229c4786527a1d44d87d2c2294ba82110a14a448224a12f4a285d1262dc5a9292ac49c29a5298e29c3e829252041a8a53cd187527a4fc9a89329628c959432a64d8a732431c5e8ab29a49489145314439760529422a8930d61fc3c8bb14625c628b50a544c23c44c23c8928453809855294328ab1735a4bd0ab33417a2ac4a96713e2ec53ae64fc5294323e2d21e54f0c22243287725a554489024a4cb14907344ca084124e1b4ac8a12c220c0d6949261e42ac951460ea6388503f8a31265591a10e658558c72dc4b47d03491a488162a69355cc42857055162215590a6a925e4b089d91220c2b9591734d5892944a45891e1562dc5355910a28c4d8cb0ab234329613341fc6388f324d104a49f16a5a5130508e66594529228a2d2a692211aac86f126122558949022545d8b714e1252ac29ccd11e44c4992916e2ecb103a88f2ac328c716e3449e8bb12a29c5094917aa085e8fa12218e20c498cb2843a83a94e154328658d218e3e8812522c45b8bb324c1))
(br 137
(k 9 28 0x1722a2146a69250518e69e8cb3242b860a6e28a304116a99626ac658b316a1ee5cafa31c324810b147c1924694d24a21ccd943102649b326e47c3c8c712e628b32c25e4588a19892c2b583eafa5e89689b8409367b88d16151413e57d5132463ab216657cb0a661625282c57d0894b4b68790ba294469452723886483b89991e4dc4998728c4b8499375444587b1060da4d94509313724e358a7a66628939392663f8499332cc10e5b4b13442d4518a51666582f45c8d111a294b30fa24c5187f47c2855114a47ca999227ccb8711061f45984dcb12a6514a8ab24e4284cb27a1fc4d83a88d2f226e58839a720ae659a21a25a91b0792724f4244b131446c9b8cb192b49ee17a2e4478a893628c598c914a63a6a09eae25795925a1fc4a8b51662a2a693510230414207554cab94310621c93992254af0fe0c94dca514524c344b994613e2bc3f8c52e45a82e639889146648b92f4324810bd0892bcb991e0c920c498b3304f705c8c2a867b9311a21dc9d93729e2a25993508f26e9e89ba4e588509962a22f4c748c1921fc49d3d2c4608d116a23e5e8b32b25142344f8c117a2cca291b5349a8a196728a55cac93524cf30c10931622f437844ab21f4af10e1a418a4b9721dc2ccb3afa093554c4abe15e2c4b505d49c3f8a785891221c2587d0b32349684497a1823b83dac2162378479264f89195f2fa564c2a8a093314a19454f4554a28f71262c481048d5525aa191f28a4f4a307b8b32662bca69530d25891f0af22c3d9451061f42e4c51264f5350b91024d80892c22f49a9064f9722d4cc88d06926c5998e19d27c5182aa6a11a4984486b26c1e8469395142253d0a320426cc70652c4a685798246cc90b30a3324cb093034a9a58432989272448b30934d44d44b8931d43685c90a26a3e88d05c8af246a698211aa293d34529)
(k 7 25 0x918ab13523ebb8558e63424385b96252414ecb94926e5e55f17960c468c694150c2f46497630a9488911f17a2c4648f32ce4dc449492829e894b16262244448b129a5049b08126a26cbb9431453245c9232be224cd0bba463cca092916d47d6f2dc668652c2624a68c10f22144887711222c3a89511a24cb789b2462d447d351624f4c50a72725241cc470f60ee9894d3164a533))))
(k 9 36 0x9c90309a99a1315c4be85ea6a5651318a29c5585047ba6244d1b1312dcb117616626c519472b2638cb0cd24e54ca687d27a544be8af0f24bc9d95913948c27c9c93b44cc1066a264482f5330fa6149e93905e9724494513a2d45151b0a7154a38930a71fc44c9b11318a6385896e28a31cac89316e9180e4918b30e21d51311324c9f9450c54ec3e86f28e2046391f14e2f4558b7304304bb0b332d290f726a4cc8f97d28e4bc9e8af2ee4ecac9232a25143e89d1124a5490ab2c2544a08a72965dc9589710a5c8ab13a1562745a91222c564bb27a28c4389b11328a26c4395d13a4f4c70518ad0be2ac348bb11621cae90248cc78b72f421d1f126948b4a6a1822269989323e51c5d9622446595713b28e52c56a4e4b420ccd1428580934a45889713e0e4259821fcab8cd14632c8d8c71026244e89b44c488a123451ca889316a2ec6287d2b62445788732a524c597723e4f48594d19618226d3b17a83829c4f4284a728656541334544b10f228c4cd030fa09b5048702e8b11421cc6293f1964e4439432464f5414ec5785055f13b4d46288708911aa8833539266579a932a62c26d3f1225dc8d90b41c97851c28c17559286504a894b2b6859724fc56523151216a989e826d0b28ca98c115e21c6692f5141369391e47c52ca28cb2468d8938ac97228ca685197a304c75242ce162ac94514526ca595d2e4c892326e51c9c93d15e4fc9791f10e9486449fa362369992713547c5195925e51c3b9514c413a9488f12604fae2234a28c51262c46088f262948448c528a614ac88d1222744795e18f4a49d8a64d4a68a2a5e0fa3b8a14ccb98989362c226cc7094a8a8f93d0389731424d46295331247d6709b2a2614b097228a608a89535bc2e4c72629c89989b13a42d5713949c4bd0323627228ccb44cc9))))))))))))),
(br 128
(br 100
(k 7 19 0x149584585452824c4ba86b98251c4ac8593328e254ab0af1332ad110a90ee28d370a918c444578e212128c4c49095e8989986d24235c59c829332224ac2b8890ea5786346c2a4558fe08926e54c2ac87484959412ae4cca3a8628e26c60a2a23633a9088328224c4856109b1429582492a1fc8588909310622c2d88725655c3f8e24448a99e2ae2aaa9888a8228a959a51115944aca48d2624b69432b22368988892b4dc1a52115742cb7)
(k 9 29 0x292aa99530a2e6a2a42644cc8a4ae228ac09630b32f265cb798f2aeb097506292628a5295e1e4524b0ad22c2554ab8d31165c48999950c5152b2a24c40792dc518af55c528ba9522acd086928a99828a9692b2f2a98af12657c2ac96a5e544a484dc97a8a8d8348920b66085122ab28aa931242624b2852891224751730a89554cd1d42c242254665552ea1443a92b09315ea89312ca8e915142be82d42949faae284224af0ba2cd210925d43c915262ac8228d14e44cc2252d51c156a99372d6136a394b2ae272236a394b0b7272a989b1a69682bd391242a69c8f2113314ae88714657c578ab4fc18a34aca0975b4b184916a2545087713628ca5933226858b69392e252c4e5534ac65cb4ac21022944e89134a165310b316e1d44e8c515e594608ab5442ca9b93f2c226299a9215e52434a3a16a19e9c8d1292474558b75651111b0a112a9688da920894b4989494541a4ab0692142dca4a3a5942d210a968d11a5110a2256ac85989d1463a862a7213f1a4af50415e16667a42584a78d10f2224699512864cca08438a51165b94713342c4849113a1434bcbb97128224cc095323a4dc4896b1022dd130a90b708a2bc599a12e24985113a2445095328e6084bcaf10a5aca09512165646b8b728e1649b94f2ac24d6506ba7263cc09471162044387716e594b095d2b2544a485ba66628598af2ca284559892c2574a08692a25644cd394442ccb984d8c55249989c8529525786896e29229489054a7250599048a72b085b90a2924dd650528b34e5110ab1812a69c8b73044dc2a462a922744cd110c12142ce5495e15268af225e2da9091d26e5958946d05))
(br 103
(k 9 34 0x2484086995e5449a83d8871742888b0fe42c314314998bb9062569c96e15e5096b27e2a28593223c4d43a88f09a1844b8370e61242a86524a314298850fe4d81eca11332dc9d1390a22043496609a90a2230a085265310f21f49a85929e1742d4b32e2144318d08da2bc13650a725944e8578ea1214c44785112e8e89c8d207b0514cc9b2e621c2853906d2664b89596a16a2cc8f0af0ec4ac5b89b26403d1449b13c12e9594f164136408c61064e88d88f1411b44ad3f2462749290b22c25c5aa42889720fe5ec909571114cc4092f216165050274c50a122c4789704a0dc2487903494234caf0c60d2599214448588128a2d4a992f29414a15e4d8b911e52452481484295390812844757325a2749a8c52ca264a90474a916f2948993348428857ac21d4408572161a442971149504b992d12a3144e8b528e5944c8a12244ad330a25648a96f2421d49b0ab95e1bc2c8952ce5247d1021b43493711e1fca386711250c44c4cd2523616c9087f0b21b44a88922a19ca109b1ac31812f504870ee4cca922a15e9084524c1548307744420c470e61025c8224b91524844e87f26e4582853513a2b8aba1623607f2722649d114a484a9161b446c7d09d54c264af2421162bcb909522422c2747715c2744a8d22825483ba165b8484a91361372364da5e2245091108a42c39883294c9)
(br 133
(k 9 34 0x12a4998224a192255151634b4ab08e1364848509d1dc4b88704cc23a90a266096d55cb292b28e1e49295926a29451cc90c122a98898aee25a2ae48559226474d1050c9992654ca3965132a087514a2749a8c924a4ad6712b25a26455d331dca796e08996e4cc9593f55c24a5ba8e16e9888512e5182b8ab9730c10eeb2992156408a51a22244389728405b9269988555cb289d2564c4af94708b2ac9291525a29e5195927e4d448844d411054cc5a40be2b2358772aa5dcb74b4af89d2266893f22a4c8a10eaa8811224d2125a1e48a92514a4c4b71224bc5095f27e4d43a9a608524a9096a1024148e893152628448a0a664bca389d16b2ca958a0a7e4942aca11654d4305811a2324b9096aa64ccd29612de654bb95d2ce6156918a58c488a1146a38b524a2be5c86ba3a56c2dcd696b5442dc5c9314d489869a9616d5a4a396b3020994b4a896b10e6052b11d1e4ae95b147116bc8c0a8244c44d4b55c1d45c8612c22aea8a420b516e4c4ad8aba96968d1122304a08b92c659cafb3228ec480d112a1dcb7264a888112b2d52d24a284488b92ce57d591351474c4899251166485644ac4d8972e4498612c2274608c92ac629132ee34c3ba7e16e3045a95726a56427e2652b5444c54118a51ca591353d11)
(br 104
(k 6 23 0x1412dc3192d2ae4ac9f95325e609351574744753912258c3987b16a04b9264c8b52ac2dcbc91d27e54c9787b1224d44b8ee23c3945a89b0b21ec9794604496e1945a92623cb18a12a45c8a5)
(br 84
(k 7 22 0xc955cb29ae4d4828274af2ca34c7708e25c5aa662ae8e8349212a61f4b72b215ea88a0a8e5cc2829094f2e6474a8a92282448871324b4126a0a3a9986512a22ca9827533264b292b242121282ab926998672264dc9187f11626505093324968a104c9ae22c2392112e1dcad8c916e5785ba8e11d4dcb311d15e9883f956608b9)
(br 98
(k 8 31 0x9ca2204593a2cc918955044a877116a78590952642f9814442647109944c4d9252dc525792651122656cc09052ba48c24896a925b85925e494811111024948d92b11626c829ae0ae1a4890f203c98299a3a1131fd3515b56426ca509c8a394a8888528a474999222ae16e9689b45404d10a44c9c82d87627422457139084a4891ad64c82506e5145996e1d43c87b54416c1825b93326c3987b12235cb909916e1a4978892d42564c93323a6242647b27e2d4368b304d932214b925e224a30b534c1235449995b292449650c25649a8752225782561fcb74445295b12234ca191525e2bc4990e0348ee529532de504a885726e51c3688116a28c4b4c11322e4a1)
(k 9 30 0xea498ee26c5592b16e2bc36935594c095712a5a43493902d9364d5110b728c9292b0af0c25544787125e5041d8951dc26d4906b96e3f99211106e1a43f8d72dc810b74b404ea224d8570d22648e94909b16c1dc7f1651b46983690625c5796e093076408652565598215e0a0902604cb8ef13a1949312a29e3e8590921c43b8498f25b88f214325210ab1de304304931a61a63f9630f225c4c881284254608811323bc3187923a23c698a3244136474c111d55ca79491462849787b11e58c24c304a096e34c4b951142579121de5c825d112d4042448969572464fcb382d95e4cc51932172908870ea15e1dc2b857849a3655c1dca79492865bd332560ae2f6a0a460894cc55c9288a5248dace5b8a18a996e15e4d9560ae274b932428c5987513a198505332262d45992b2461dc7b08912a25c48420c810fa254b716615e5c8b50c1264698d213208d992a796112e35c9f82dd4126cb987b24c9685b9462e448cb316a4ad4703b9361c4699210a19922cc9308712e2cc7f2842ac578971461ec699652a23bcb394712353c5a8b327e5844d8772a64b42e531272ac8625410d25d49c87b1a625cb984c8692ac27222cb92bc1d5511662d4324912c24b40a621cab2c21dc4b8af16a2cca14d5151110ef324a5))))))),
(br 137
(br 120
(k 8 25 0x17a4f86d2665a447a6e1ecb593b16a07757cb692d23647c418c52665983d53748c4dc7f13734c8585a94610b25a60c3597a24c42cbb12a176a989b21c2be598a30b334c4a889136ab8ae8519762cc9193713727c571332fe4f49b96323e48c8586297621c6712908307f31420d1f54c4e8b12164cc338bb1125b82ba67cb723e4cc2dd1b2465acb34e42cd1d0c516222cd704f129166204a09772762f4ab92510e1651025bd531aec18a30ae1ac48896a666284faba16e8f85193d48c2a69493d23e48c478b317a28c4889b93e4ccbb16523e2c6ca93b4fc266475572462f4508a32d24a44591f42cc705a8ac8a12dc9da725bcb496d0b759454c6b85b9268d84992f55c2dd4b13d58c16e5b5392c65045a93e16e50497a4a2729184a91f4743041fcc52ae18a6393f1a62ccb0862a7a0f2204a304fa525ea5a0eb2dc3b8870b71d4488b496a4e84191d23e2c45e92f24653c4b5291822d4b493f42cef)
(br 132
(k 8 33 0x13609791f2aa35d5d24a4b52954c9d8950653145da824ec9b8f50de6bcba92d1824943289b13e55c891292763885d902153252204989664b44fb1213a3c96f16b59418a5b9720b92ca62a7e2441955b06298e2dc5c99e0954b428d5d2f42dc2f5292ae3146b89127228c1829b98e1c43c96519eb682e49f17655c6b937282254aa8a5136274b28c557c33cd30a51761225ea1618e47caf89318256c5c8c53245c428c5289513a22cbe97332214a969232de9c93112d52c2ec28d2d4fc9d894897abe4c4c68c727e4b49f0b74dcab8598bb2aead89793b2ba55c9f9593d418b2ecc68c11724ed5d2b655ca987527e2cd1f1926883b92f13631cb694f0cf18e9691b26e50503)
(br 96
(k 9 27 0x9d91a4bc758c52461cc7a8b92cc1ec470af966338ab9de153059a523b8998c60ceb39261447784726c8584fc96a166388187734c284d710d59ca08b11764955f0ae5545e9312d64f49d9530929311dd3f1721311625b4689361d45e89f92258cb594b2aa4eca98b92529b82e5292a64ed3905d8892ea26e999364745ca5a25257ca0959276494aa95b0ae4f4a998a27a81881848ace7782e4c51223ac499690ee126b98b50c527e57cb111d4044dcaf8fe6b87795f0c54fd230c51362244e8bd31c9f1772aa574ab925262252a99232be5042965048594f09b575332464bca995525a8684f464a66c1899a7605749b53ca0957276998bb1922f8968ea1122842f97a09e93b252aea661dc5d8811162d4589ae21627cb923e09d4b46290b3bc4cc52c9daba54c7d1ea1262665d8aba022e48f8751011f4136b890d2a64f51d1ea688998ef2a64c43252f23a5042858326e23a2ecd109b11d2cc931714342ec3c8a7a5256c26d55162274778b91eaaf84049e93652cad8d723e1f49692a1765ea362522ec279010d119c3b83f1d6284234b31162c44e8979332542e45a89d1d63d4751291722845a8f51a21d41f99b27c2fec1b4e55c34c575334ec2024ec9b1ea4ccc712f0fa8f88fa462e21d41b44d8eb4a4ef1812ae5c4ae92d2461a25d8f523e2e4514e4b7)
(br 150
(k 9 23 0xb50ea0891fc5189498e4d4b884da6e5b85a84a96e3093f2ae1c433c419a60b733c850b726e55c4088b0b731c449330b72d49d09d16e7781e49f1de5e8779ae1366281fccf11613a4cd292b213e6988927a1466281e45912927c43aa616e314698ea1a68183ba3a25e6b84cd3523a40cb507555c0aa475350a134cbd2c43bc58c8327e3144e824c998952ce28c9a9532f45289d1362dcac9292c50b26c678873024ec5e88b2460321245e93e2aec48448852dc33c8f0bb294665350c52ae9c827c519352dc7908528416e28c978bd4a4b790327e33c478872ae0fe9991d1a626a5d96210e2cc8e9232a655c5189b2062ecb509f9362dc999312761069a8651622848e96142c1fc9487913623cab851a1634c5988523a778778368ef28c5090b10a4d45a8bb35cb905299e4cc8e8678999622d4a09530a255c5b487276162b79361465c93f05e4b92ca5b4790c7474a09530c716a9c9a926e2dab4a6a0bb2dc4ccb12a64ecb78bd08756c458da06b20c5d86d2da9483b841858976438eb14a474610b69761364f90a05890e6a45b9762968e8632762c66785d98e1764286725e4a50b1370494e4104792164c44493a06714b2dd0b3bcd1)
(br 156
(k 9 30 0x6885096d09b3451b0b72369a8a313b2463589a8aa4c44f5551669a8c71461b44788b25216e3e8830e615729e5986d12a4d8550b323416650a622ed5d0b727c28421d354044ec55cbb4fc1646494a08db429a8d131629e9996f13347c3455713522c5b49f26e4fc26d3d2c41264da061662dc4d8f51766985b868aba4486489f18e404c50cf1034d44dc2c48e98a4f86291626a5d84e8a531c4fd2309f176468819a613e5083198315b5c50d24456c4dd0d2065c8948cf0a10ce25e4d9a2136368b912223c6b8cb97655c5189d1354fc4d43d96615721c4d98e19e8189783d99e4dc5b93e29e2525b9372624743395762429e9a867a5eb589a8c71663449fa7610e1dc33d3716e6986895348cb5027c52cb30772c48693f27622c6488d09f2e421ca312ab386798e2ed3512f0a7ace598bb1162e43787b13521c4ed3f26c10eb6aae2ce54c4356d1424fc45a6e0b14bcc391f12f4dcab9a635c54c1ec53c4e987236a9836a764f459a52344276b6a66067a66a7a3a34c5744ed351a68f8de84fada2e456cc38b956459859a3a5944d5550b54f44055317119406b61d0d4a49d8d34bcab96e0cf23e5ba463c894864ad24d4b888b1461fcb585b9a234c4ecc708f9625a88f89f16e5c84f9221424f45989d9626289d8d748cef)
(k 9 25 0x5996e58897899ace688891de5040ee6898e21c345570b125e47cab8c71764cceb04ccc72dc404b31d65083c9011761629e8c72622d233c692829f83c8c711259cab9232362845293b1de4883c90140c4f46786790b0f21769ea7e1267592313e1de5c89fa5e26259ca78b966c9d8859ae13f4955509fa7a42d890d70d333d030b7126664af9890f28d81c8368b91792449984898e2dc0293b15f5545e5891e46ba6a0c756459d790fa4c50111b14b23e5b8a7a662e42be99ace4ec3452f1ae9485854b14b4349b9731ae4744d55b24a5549d89aa5e23aa785baae13357c8e92f276554a78d32ae588688eb5644cc80a0619e4d418e4f8d74cc80a7e12218e4fd0116221a689123bc0d34c53f29e55c6b9531de5550b5a413d2669a9421b4792ae0f26892f27626a8eaf26a4574890874c44bc58d3f5a458d8916340c0691d5312caac8d70bd5540d72ed2f16e47c919d6176624344cf1722845e8d746c59c678872ca54c9f9571661b4aa99932a574d48bca066244cd5926280aea5a8c9))))))
(br 88
(br 122
(k 8 29 0x2be09f18c9da7e6082d0ea1a44acb91461824998309f2ac57cb329646c9b10e0f22ba5ca6a13f25e318490ea204119830661dca584f92a6781cc2e53525e23c3e8a10ea4ec332608519729f85910e4f95729646c5511b2dc4d433c790b32dd0f0c24a41362541293b0aa28c9f95f3120c675a562a6878999020c69a9810b35441fc9a8f20fe4f8125494a49d09d1164a48e92f12e1cc608931ae2dc2c8a309b9365d85505d84bccf5244fcc116e4d8608e624c918b308a25c4e8a30b243c9f02c92a24c9483c92927c408a31662dc18c5b8551a4aea6a2522d20d25daa624aa489491648c4492f1fcf102ce4bc678870e656cb907aa89222cc5389509a1945087d0c2164285292d25e818c7921e604cc9891495a42a9a209519eb497510234471)
(br 117
(br 119
(br 138
(k 8 35 0x14f03a93e2de489031462f41f97304e2749f09eaf8470860d62b9c335a2be35d290a321c68a5623c4c49314729c4b89e94f2cca085654f0634ad5309759c40c5eaae09d51c98ab615f2dc4e8910fe25c5395b46c12ea789b2825249e8b35ac2b64b94f2ac40c51d295dc2f45588f12e126ab97713a4ac5c8b347c4a4558a49a21ae519590d72843f88f14e08b306a397f2365d4319532c635c478910fe5c8a49291492ac3fa721568f868a8214e16a6b9292f523)
(k 9 29 0x2469f93b25e2e4a98b70971754fc6b49f95316e29c4ea56112789415444bc4ed2b11e69c68a722b253d670d127ead8adaae1514bc9f8a72b62cc9da962728784987b0b255c9794b12b28c8787f14750428d391661666089d06332468a3e23e23e9792b2a61a2ad94146c276c18b096628c51d2b29256497897a364fc2dcc109d13e47cb093f48c305394a422c4e91f2b655c68a621e252452cc12723068d87892648cb29752c655c488b52824fcb985c8958f24e45592321e6049d82e4a34a43896323612f26c9309b2cc2e42e4bd53c0a4955442e494ac22d25d4aea6208728d1f11f56c4a49c9a2aa85dd2f0fe1ec9d91f5444589312f3244388f1364884f93a2cc5389596e2a27884e9a22721228f8a89bd4bcb517729e604b993b2c640c878d15e447c648d3a72ad89f8f121e2e42752b59451d3118123e1369792b46c2dc2dcdb88f1665b44b93f274a48599e294a6a276246a39a932e6141e4d1149584c09750ab246504598c947c26d310a88c91165d50316e47c53a562725844d91b25678a3a04a89d18c2785b2dc3c43c91648c3087f0953045289109495f224488870662a29d8a521e2544e93e1c43048f03a9471364889313a1fc308f111e4ecb387112e21cab9561493043f89110e25ca709d12a24c8f88f0a71fc3891d14a5981ae27c91224598599e229cbd0a392b27e4bc348792ae26cc10c22943888f23a21cb389713a56c3f89326a2cd030f116626ca304d1221d426c4b84d92224c2248f1231246304927ccc89d14a16e332544188752364d8f21465385397a2ba3883ca6a5a82ad3913a272518953453d))
(br 91
(k 9 31 0x2a229226cb314927c9491521e04e93b27c64a6a2960fe5984fa661ed2912a2aa3a84d4794bc18cb515d3043069a8949514ec2cd3309f69ccaa5aa784ec9790f09d93e43c5da521d54f0b61bc3596710ead88a89b27230454d3310e4b4b9a620a987f53c4d9668d84cc879292b226a9793e0ca1294d4b925c1ed550a6284b98998b326c3049510e2928eb0a03e89b4d4792ce564409312ba09f0d652cbd8a12ce14c9d8f226cb91291a48e8d71763244cc9da9221d61009ea9a1e55c9d94923a598a787514c4386313e4584744b478a5222a9c9660f2a489493546c0ea5989509f12a3f92d2763c52f16a1e23d8874f44492304f93b28c13a35d5f4e48a8b525a4f44d94666cb3887b2655c6b09609e0d8458666cc4ec9cae6116a98af8a61ae2b851a8e1124b461cab8a51474b44e916918518572ce1463581b2964bccb92314a408a112325448ca71532460fcca85b0d215c2f86f0260cc8a90f2ae5cca38a30a6204969760b1a2a4e4518318d212c6091b14f43c8b17612aa98b525ec18a3807c2793512a31853172af9574cc4b44b48a88aa76a382babe27c9c88d83625e31827cc14cc0da2948b29cb316321d2b)
(br 145
(k 5 18 0x53c9e93a1e43987f23e5dc528a111e4fc4a86d16a55c9e8e2344538a3)
(br 154
(k 9 31 0x4cc25cd10a70e214c870a322c3449506940c4886884d97609328e35d5f08e40c4b8a710e28c9793e1f85d96627e0f268a760790aaa7620eaf9511461f93e4bc049720b5172266488a327c1845189d3444e4b312a5584f8b91661265d97a1362445190307e1e43688b09100cd4727e4bc791ae1b43f12a22a5589d27c9d992266172559310874543c53d05a8b91225593d0b521c47a062665d8538b92662ad2907110e4086908716a1c44795d0c21a44e5150b6274d10a30b6a38731ae2d49593f0b24bc8184d90e4f89730613e9d83f9560fa2e4a88d707a164648e21a43085187d2ba16c978530be1bc9f887192368a38870a617cbb13b2a25748109b3c41f49f8a52445387e13b1564fd032ce17c9e88f0d6146438530e613e4b8c193629c7891617608393629c5a93e14c3785f0fc4b88f10e22cc18ab24c454558bb1a21c47887314922c498871151ae948970a329c0723e8712d42d57905188b2e438a5a5e8aa0b523c34421c9993e3e85e92a1a24d84ed392364fc8f96325657c2c9721724acb191b27e29427c9d0e223c3695d2722548f8d111628cc909f25e5d81632a608c2e93120616c9f2e44d9222947884888f2d42192d0e225c4387f1022c6c18931762624b4952360d64cc408bb08621c8d9691264f4968b52f42952935c13e5c8932cc63)
(k 8 45 0x1762d45c8791262542065744a5332625244aabe1a2978999ae47c8d83aa5a25c488f11823f8a791527a2d4878d129222c5d93125246c8f92b10e3193f14e13306b2661cc52abe2043d864a2a2669f8af85663ca384f35c5389514216c3052925a2e45d8a385dabe83a56252bb89995626618c35a5e4f89d0fe60c8d897027c9f92f11d330c66884315321c266688a61ae29c9699331260c4396d15646cbd92628e518a3916018d2b35d5f12b41c544be94f13a1fc5088b4f42ac9c8ea28e9696710755c5449712b21c9f8afaee13a1b44882393e18c6092b12e978a340c13e24cd15ac9b03a9362ec26c2a64d8a51e2274268a127c4a8590d21f44bc5707212c3888b05a0b24cc1b94927227c8f895172558af926a38b094e18cb30791929d8498a108722cbd)))))
(br 107
(br 119
(k 9 30 0x4309e8b746cc393f05623c9b93b0434a4628c61bcad94713e42c10c2564c4478a723613cb510e25c1ac2d63584312a958a992e2565386d2ac9f93b18a3195b28e0f225cb7a16b1885b261fc4e436855a363d85b80f246c6314a4fcad9472d56314e284478950c21fc3d9930cc42d7b0b60f10b651c9f08623cc193b2364dc9794127a664ac8aaa724a49d87509e3249f8621c42c8f109a1590da8a93f2525e86492a10c308a12ac5ba4655c42d0f0a78cf9532464e40f6959231acad9635642b99126a5ec1e4b523a5d43f93e27643c9f90e1391ecad92e46d0313b22a4a4308ab0ba98ac987912340c09f48c9890f2528a97a18a2184b8fe2dc9309f07b2be0afa924f47909b4a4b715f40c4789bad60f62183ba462524dca39572f649848cba963154c504321c10d0f45410c2245289b2dcab85b8ea21c959e22ba978cc9232524d49791d14910e4bc199670be4c45089711e1fcad9370794a4b921e2924749e8afa2a56cb395729e51c9893521e21c9796e9c8959372469f827a4dc6325e66cb728e40c10d3f0afa2a4e4198a10fe4fca3a460fe1d49f2d42a24fc3110e25e1644311e1d42688e9e208c508932aca3)
(br 129
(k 8 28 0x3b8628929aa5a5d49f81b57524c4555125c3142b14916412e6288e0a13155f0c78c660a761a43a8790e60491dc3c89e96a1d49f89dabe10ea39372364cc9b08713c16a4d91e1262443c88115c12e9d8e20c63f82a23b8a10fa224474c524a13c8094712a3053b26e4cc8d8730e21fcc905525a54c8e92527e46c998750e61fc3c97213318c6f15105ac7f45496aea0a34fc9696324a1e59127a3040c6cf86b07b1392d4b782f4ec1e49313b224304c910e16a304d381fb5254c5086d51c21c7f0ea4d857d7527a564a88499820da9689a9150fa26c3f95f2a24e450a8e27a5243e95312a2949f86d26a4898a4f8224c52f4244276ba860d770e6a88aa2769f84314a46c164790c9574508750e22f44a92d063304224b507f23d23)
(k 9 41 0x216a892243c1286d27610c308292a895623c538319e29a843a5a1c418cb718a10e4b8398fe10b26c978310b64b49d8753043048594716e1fc7b03eac654c4e5350b6114268810ea4a4314f10a393925256ca792f11e4dcc99461c43f9071363c41463589c96a59c4b84ba6e2a226e25c9da2a9a87f0a351c83ac62a84881dd1528c2788725e16c789530e225ca38f20978aa41cb48c912a25648aa21e43887f1cc4d44d53b14f26ab18950fe41c3992f4b426c244732f616cc10b19361929a81f5352d44ac9d93114e0a3324508aa22a1885aa5e51d390911734d44daa21362952d09b0e67889db260c61cd530631e405e4d8e22a22b68a94715629ca98710f25c8b193b2f616c949829f818d5f28e2ac09b57c9125251c3f0911920e6608b90b21b49293128e2044784daf605496a7e15c26c3c8de1821e44d14227e2d83183f20e12c2d8731564a46b0ab0d61cca9879252a484d8e2182b689713b2725187f04e41f93f1543424e55f256a887f2447889c96a0fe9492d4d404e9596e9993e1492ba0b68a92d1e251957156204c195b2661c4a98a116a29c478bb2161fd230204afa7e454b99ab07a41ca39370b229c478a112a1bd350fa54c4d9930a8a6a1b5330b61223999224a48c98b966e44eda709998a0d59508925c4fd2925a1c41422a8fe1363c8408770f20f2bd8970b66093e25a5b82d10e60c558bb24c08a9225590f10e1c4b927a4bc5d86116a04796a25d35172948318bb164ac889246252498790bb26a2845393112e2e52d2da3042d49684794f25e54c2e5230e2558790a743c2acbb12a14e14ea49820479122457512a204608794cc2a625cb384494e6086d12f2449883ca524d42bac39754541dc7124d0b0a71532acbd9592921dc4089513e1e43893f3061ac608bb11c54425a448910c246c97314bd)))
(br 142
(br 120
(k 7 23 0x2f44598f18214ca790b1f4790b33bca8ab225c5b88f0ef0cf5649b1123325284492d2541e4493aa7041154ac858b75647796f3222544485ea7a5a4a09556142b252cc39574ac9b9252a24f4b08779855e4545c103c8fa5e88791e1de4aaf62f20ea778a312a1824f8731562b23e89105933c5a8bd59c1a61a64587f16e3bd5925a4ece08891a45848a8b52169a8b191f11f3bc4889b2de2244d5532a22a6bc877a6e4f539)
(br 138
(br 92
(k 9 27 0x2ce53c4b8da46cce91f25634c969613321c42dab08f22c24085b584208592ae59c558c90e26a4be83cada50426e4f8a72823693b4d4164165630631de26c4bb560a6bb91b11b19e57c4dcd120e42c8f8d4a76505671a6a49310188894e49a8108fa0e455836a7625ad88b684a10498871282c881366446d2ae6348d89f15659d491492443229caea23c3889ca5a4c43d0488fa2042093b2fa2ac4ac3d3525044587119d5d55101b53b1e45d8b699e0daaf84d90e6c43e8ab2621c45388911e348cc9390fe1a4818ca8f2544750d10794ec9c8dab69a916d664958b6a6a4b4988890e21d42629caea31a6a59709c9b920659c6d06d6154116d21e4c49a86521641c8f92b5f4664ba8711125bcb389aa5a504489315843bcb08d333246c8f92b0e24b4cb895a621e860d4926aa889c9312924d4bb0d106d1e49ab2213e0f25187b1662ac634518c646c4e4a732e1466983909f1c46644fa6222465d511f43f0b39166283a9990f2544989913525e83444e5911e4a99571670791b44896f362645490e2075644d896337254cab8714b43443d18a1125e8c8afa0e2a09312a22489886d0620f24cc989391f40c52d06d34c524778926b461cbd18a54559)
(br 94
(k 7 20 0x3c9632624cc9688b2a234c674b399131a564b78628c6544448599873bc6991b52434da921618561c998a30e23c9911f4969412b21d42443d2621de34c85a920d430853892b48448910da344599350518b23e8612ac34cc1)
(k 9 28 0x16a1542990b25619449881139151116a496926a6291b1822ec368a709a9371e432214e318b3a6eaf88f23e306918c183ca6a42c6995114e3053b524999311490c64dca98c184f93357d6703f30457ca711e4c4488ef09f0c68188185a20644a720a9a729d88f0b70d130e40c399512a629d3911eaf8bb12230498aea0838c6a795312b524a8ab21d915f18c59d3b2aea49992ea4cc98b2a0d327c3d90327609f1e4699162ccab82909f23c5b8a733c7d0a313b22c598cf1de25c5f1672ea2ec47828d4960c3699207d18c4489da063bc18c8f1a23245d85d99e0fc4b8731a41de3f935045a7228ca49591223225d8a72a22d49d8c11f44ac2622c9a25644b8be32441c778d142c2564d47d1cc304b30e25581fc688559de4ec518b51223e87116e34ca88490f21b47516712b18d9116654c999312dc808c920655c539071220314ac1f83ca664f88da822661929b93120e4ac77851ad216e36868a06305750a7292168a49692664e45988f0ee40c5a89109bade2449f08b16a3489313734c538c12a29d8545491391571822d4a8a92af8714f407928cafa062cd830550ef20625ca39570fe23d490da13b224649a21c45995626e40ca99312562ec4acb71de544750a48792625449e87f06e3bc5394130223c49abe2068392d2725aca9847956ac8409590bb18c3b93d2ae1cc9a87f12613b2dcd13062ac99a161692ee27c632ea4b49e9512824eca385b0fe1334d5390ee13927cd32ae20e3995919107e4c45b966679360cf18c5d8459a630e4f8730bb28c27c7f06293e2c8358d324c4e42ed4922451c9590f17633ca092d5641644595616a16a3e9851165642d46d0ea2042ac890b28188195730e2768f83ca92146b192b0d24b4d10a3026cd11e44491f0ee164988aa1b428c8789323e46cbb0790f4308a711e206488c532487)))
(br 96
(k 7 24 0x1369992b14e22c8d9662768192d11e25c0b726c6312623c5383191606c810314b324c8392b16418c9d92a09526c819121492063ea7210326cab11b206648a392d12b4cc988b52921fc9c8b327c524a3a0625c698812364dc9893615c2c82724fa066291f17629c40ca8a662a24a84daea18a878afa161fc911030da42c9695112e0fa4a8ea292244bd)
(br 90
(k 8 25 0x488a319e3c87515629c3488927613cab94b11e4cc13b57c6997b3324d5692fa2922484fa661d49293d40c2250f027d491a15e43491f4d4276778da28e81a9e6a43a98b17633c8d97d0c65bc968775a45252326e6d49893d4e46643bd395642b29e9630775f454c9c93b2061361129ca7a55498aea21e348a79312c240c6789f4b410ebc8711561a49b97d2aa52cab9a94d41569c90119e1951b089092528bc935524d10bb2362ac219124b4859a20fe778448ee17446c912a234ccc824a6a13934c558a329c308688e200aa4d922a48d14e4ac8ab0fe24c478190521b49f0ea0e8555750ee5243445ed4912e4d49284799e4f503097ad24b51b21e2061335a53519e528879de12d1e444aa21884d855a5a27ca485249b27a8184daa21a68d8a71693bd2b0bb11b3bc1e49f0ea4088588188646c23c858ef1a61c45185190334479151524bd)
(k 9 30 0xa488931a17d2ea9a98d2566e4cc83d1165c85509d98d0924d5493143a959040c27c3f0f49a97229c256c6a3643c8105ca1e5d83e9332066f4c188b16b5246285d236648de8892542565c90305722440d8d0ee46c4a8552925e8344d189f0873bc598734f469851cd143c51c6994960c6943108725e60d3513d52c6bca3a362beb79231d50b4a0661cd795753cc692f2a69d8b993d17553d5102aa061f4d693b00d27a27a77a9227aa88155492da615350590fa27618cc18ab11e33d491492e43d02e50f2d25f49d8b2504448752a2de89dade2541de1cca996353d752442464f4d130e34ca98b49de314324ab12a9b821e4ecc18f22060f2878fa33c9191b14e2ec5989518519e688678d14dc02cc890326e6f45253b26ca0a8e3683c89ab064ec59d5f18a5446982aa7a07f26a3cada2ac5444d8ab0c619e2a8c51a2819a914e255331492f64f4ac9230ea1cc1e4ef16633c628d31562545255147c34c8da629c88183b93d1de6894648c4b9530d21cc998bb14a5446782763ca9e68c3595140c6982c98a2ac538679661de4a9a90824c5390da2045e8c221612e1334d48190b13533ca992b3224d8f21361d43f8d318a42c731b1147099a6a679231354ec0c49aada42c3452b2a60b71366888f10e174a8859206dc885838a6a5e8f22ac1b42669a96d2a20da1fa9e246838438cf40c4d4858d32f42f53118acc89595726623c2acbb10b28c3f9031d4b90688a324654c858652a21ac958591e4398750e224c818ab17a136478a718a2a89b86b59d2661dcc3a5624c4783909216623c9f15629c5e90318ab489515913b0cf2e43b90b1163c87314f21c2e50f12a0da81853c1b5474ac9a90318ab48d209f27633d3537256427c43b2e5bc3b90b2941031b4871a2308368255692b2858493822f41e5a510b54c256858aa26ebc89f2a2294818c522426c2e6d0a6a18440d672a234c629314e52d)))))
(br 92
(br 138
(br 167
(k 9 25 0x558814dc2ac2f86551c1124f8b31020ca6792e0914cc45a7620eab89684f8f226a4888f15c22c12c972dc8781e47793e1948d9510be4ec3989b12e0fe1e90f11e9483e89491213c1b95b0ae2049d9571921944790f1141b44d8488c62ccc51420ae07b4cc9193e1c43c8ef03f88b4d43c88f27e18c5321e10c11e4f8e655c0c52b0318fe4ac678408da26c398790c922c87a060ab19e1888b2ae15c0a8650f217c388430e643c9707b1165b8aa21c574750870f62aca308f0be116629510c62243a8319de204389670e642c0be11ca30a62844791b21c27c2ac9141c22ccf05f1162ac9708b2ccbd07312e2c612e67a0613b67c9f04dd632624fc9154c2064fa8e2dc09b4acad97351c192c98ae89b40cb79514ec8f8b3a7e276ab96312b42ca310b13e5d83d89d87f21c3a96723e4a44b87655c9b8c52562dca314758c2dc2f04742ca984b0a31cc5d8430be8784b9661f8649230e640c5987d11e1d425c0a6458aa1f45088f2ac4e4590438b326cbb09743c69)
(k 9 27 0x2720ab4ac4d8cc8ea1a57509228426c1cc4d49f4ac948cf2662a83aac2204a984484b89f0b221c518a619e488298ea2564cd8304b8f223c999230fa28c488ef40c14c1d5032841163c87b12e43c5387111e284408590fa348818459de4c459b0e0459221d48f8a30e2544ef2ac40c56ca495f4cc85844a4654441c7d1223bc9891f1fc41c818488790915452b21e61c6457328227e9685ba460fa9c8a892356c21d1f0914c41a62dc43a924fc878751494a4a09315843d09106152b26636a724fcc502290e41c47c4e479139614929311034ccb58b5a921665d8348b34fc0f2958590c46d0893144889224a42c26ca757d0758c858b713954c5084b8d20c62fa5616c8f8a38a748c48d5721e12227c5ba6614e25cd309f2ec4acb194609615621e3691639862c4d93351c7f1555910312927e4c4519de1de699371922ec1229b93641c9aaee07f136488ca18a47c18c9126a42c28e12e55ab240d2b26e116838ac9a62a28797a1661494fc3c93e272989a909f0ca48cac8a7216488af94125a6a4a3ace1a6818b1a4a2ea9b91f10355c2f422c519670f22ac5b93e448a384893e4d49c9362061c49891f2ae4dc5b8c2a6a1d44799211230a81a1e2be1160c65392251cab8572461a45984f8f20f255caf8aba6a818ab96e136948c883c96687829c6d142698918ab27247ca34ac13e1cc1547b2164884325a2e6458244550da44829d49634ab9910910458e640d2b28e0e2c083aa663244909b1e41ec9ba1e83a762760f258c3889b27cbd95705509a9033024c4a0a765192911e64824b621d4879990790532dc818ef2c61d5390b692e1889c8fe2ecd1))
(k 9 28 0x61cac9812c25dc538c6a7e55c43d2b21e2ac3f98106e524478bb2e6ae9a52ea4fd4f29656c2769f96313f2f55520e29253c77a3e0aa5648fa6e2e68d87791b48c51c5e9590bd4ac9191b4cc40c206aea56564ab90726eb68a095b2a22562762768f9deae9330972ae29c4393f1a646d350cf1495448f9a52361de948ad8b3a523681de5b89f0972cd2f19e23c27c910b31a43987b17612b14c8b19955c4a4ac93323e525c90a312eb182f8a79de3449f93b24633c8d87317655c8fb0e0a33bc2dcb356c25e9d8439de69aba097abe689291de1de4385099e3f82cd3b0914ac33d1f25e0fe4bcd1097a664aca39812c64fa6a3c833c60c67a5e10c7788b12f57ca986d28e3148793f53cc598115d58c9d91b246236ad93740d391331a52ba81a4a5942ac538c693e18a256cc90f11217a4f84492e4d4224d31244092918d0fe564918cf09f2cc689310972dc5389b11242c69b0219917a2494610227c4ecaca1e4d43119916d604a79352ec112628d112b5b53908190e4fca992f3722ec4d49f1352a615954c3992f11e21d9711241c45a5216eca82b907624918ac89ba662669593f07f40c8798933c12ea793f11e40c4d49f06d21c5d80fc7f14651c819366249190758c13e3a8bb2a66dc3886320e2066792926aa8828cd142c0a34d42c8872464bc599550c6a792b0ea5e84f8cf0532dcc68ab93618c2dd0b1b91369985b9330ea42c9595113651848c8b41d3b1e52d))
(br 152
(k 9 35 0x2ba34c1b41143b8e66489311e1f4c11491540c86913f25c218d305b46c4fc3b9472743f8a326c928870954d4308b504a8d24dcaa9352360912d4a72ae0632ac4999252c9189e93e2ae5b90f11f34c519de2922a63487306d3249e88714116e2d4388a12d26643087d19e9aa2a09f1332549b16a43c0c877ad24d4508710ea33c439150c2564290d317633c8104550b4ac9a85b94726e55c698210fe28c4f9361345088a9021c43081b43e8d228c2ac9514227c9d06913948c699de1821a44a8610a48b0d316e204308cf09b2d4a509507304d9de4cc4f93a13e8a99921eae81b52b28e2ac9f8c919e4cc4f9233aa29c3987f1a69c81a460a5643c9989f56410e7796a2ba4088a89d0ee1fc5a8ef04b284275010c1255490ef13d46c19e4da7e43c999250679361d49289d0774fc9f09f8a75749293328e858aeb0227a8a8a391521648c778a316a4087f14934c9111533252c26c348950c62ad691154f467a6a24825d1514e43c136454711420da4544e8924f82ea92092c084598222a324ef0c29484bd5d35a67cac96d2aa4f4ba88b0b546c0cc892ae936604a38aa0d2368b4a2a43c28e16a8a87312e4d83e92a16a5b8650da9c8ba8c26881472849d124c09752b2024368390321f41262eca383f19e4f4458a51421749b4e4274750808c10fe24c678368ea52c979364f4928529150ee25c3f8371a612e1e85b8fa61cbb92314eae823c9d2ec690ab0ea398aea1e184b317a17a1564d4399731165a49e90b45442cbb2364cc3483ba720c65388599e1de4e4a509c90f26621c4e93e09f3052b1762f49493522a698a10ef2cc3bcd10e214e3f83096e2c84d895043a5633c9f8ab0c23044090f07a2d4690721fc859791393445b49f0b22f52d)
(br 94
(k 0 0 0x0)
(br 100
(k 7 21 0x9b3454728c9986912b2543e8c11de41c3b8a709b27c308a72aa4d92525e56ca388721647c918932964cc5448a9471154cc9191f24a25ea5a7e28c574bc8952a24e4b094b27e9a84bc9f40c9109143c3bc6889525e0890f61c4d19812ce54c498772661a44f8aa27460a2a5b86d)
(k 9 33 0x4f2ad0316616625ccf0f62c65b89baa615653831a1625636a524e4a08ab13a4fcc69551de4bca58950b4939274698caa7e58d5d27a12aa886986e1a28184accf06d2dd2d1150954b5750398da1664b90316c2cca320e3aa6289f83ba064e4a392925a5a84a8ab9de788ea28e54c9fa6614e21c049564550da3bc818d307d52441ca38f22529a96a5b426a369030e629c8b03c96e41c3b99114e22cd48293044a86084d5392d44110316e4bc998369823c42088712a4493e08b24a4cc5b9123445a836859a063c89560410e9c81f4a32746885ba163141663c87710e6789311e29c1e44b44d52927a41ca490b0e629c8fa5612e788c51a22584e86e1a69988196a16a7784d89a92d25661c4a53f2d44a451d333c42aa23a5e12633c598a327a4ccb689714e5054b1330b51e5030790fa2064d8c51a29c8678b20921e41e4771de2d44793a13f3c4779124f89502dc9d112ae89596a42c7892d2061292664b44396e25c9e8cf16a40c478a74d42cc5a9022526289512919e2cc2495911268a1e5283068a94f28e314bc96114f2d2694b18a52bea493f0c5a720da266a4a2a5842cd3d1032044a8d1564bb8525154dca593616d26d4121627e2725988b1a22ba5b89fa1631487a52272aa82d5292ba4544a53329618ac493d139524878954d43152f09547d010494a711e51c3b9824bc9993512606094726d4b09b1ec0ca608895fc26c471473bc9f14614e4e44bcc12662ba3c43187d26a929a609b2721dc3a93e21c3e88f11242c2aca894712621c699de204b523e48c4ac9c86b49b09b14e5d478a564fc3e93909f5554906d4d440c691de62813e3994e40c2b88f10e4d4458cf13a2ac9992323e1a49509581ac9b2561888130e0ee608608da1369a84d9de23cad93e47c918a31e44e447cc516491)))))))))
(br 151
(br 132
(br 122
(k 6 15 0x11233c2552327e54c2242249f4a43989313a13a5b433cb912a5984fcb329c49421e4b8b92dcbd12917229c529a610278821cbd2a61fc8f8a31362944e8952442f48f9492b65ac9f95f1a226cc1)
(br 142
(k 8 26 0x5855136a5cc9299730a08ec69751494dcac84f94621cc989719254cc514e304559731362942da5d5510da4a85d8e207114a2e48734d2b028cc50de24c608892de54c5597a1e42ac9b0fe295830bb2a2bc8498a709322425cb91362943b8ab33c146a88b924a5bc439492be34c4d8ab1922043b8c140c544408bd19e2945589312a564b30c115140d391471a12dcd115714e5ec3989117615129255cbd28c558a51a618a598a98e22a23f8ab9a217a9293947c53c4d8d32c25c52d)
(br 146
(k 8 20 0xd327e4487f19e47c3090b0b0a8e67c2c9a90891462de48a561ac3f8610d25ccc509f2045582e8b32ec449572163c8628aa19e4889d9a637a276ae85d90247d5309f0b34ad8d1534b426c5993f2be1fc8f90b1a6368628bb16657cc28599361fc6990b0fc47d732e42ec958b726e25c98947166664858ab09a1a4b989b27413e52454c314b34ac4f0b31dc9d95f0b334c4096f23e56c859821560fa1d418c6d11233c9106315d27cd309f13f28c859720ea1b4628c22161dcb986111a24c7906b30424c810a31825386990b0f4314b30b325627c5583e946204d28bb1821842eceb1ae0f4b70d318a42c6ba5a5e833c4f9722ac5e8b30f2305030a5895a6e4f9572ee4ec5453f2625ccc9)
(k 9 32 0x29616d0b353d532dc2dccf2de56c54451c8f9512465b8469465045397311f1412525b8b793e4ec67c48ca751c1a4948831e22444493a112408ce92929654cb08b90bb2f42ecf112213e64aa29584a89f4c42545449f14a0bd224b72e6a482e42f4c1a52a79672da5bca09393220ae9884aa925cd5f09d1261a4304bb0f2204b30b30ee5cc448c92ce4ec5289d252ad85d9290f23f827c4390f2be65c4b8832ce2e4b0aa24a4598e212b0be5e8b333c14654cbb16629cb98cf26c65ca313664c4b8a514f274ac9a31475ac60c930b752c20d534a44a4cf2ae5d466549067a92b784a4a316655ca98948ea8f84a54f272274b696f29243d3127630654c878892ce614c89792b268cb992329655c9c94957c5b52d147272ad9a2ae81834ac8fa5259cb998532229e9892d15f50453d470cf12b57c4ad1f5242921c48f9292a633c654b916695aa256d5d2dab282ae449650fe4e4398a51362ec53aba2441121e4bd2ca4dc5993e69864ca48644a79461cc9189194e31a29d732f451c9d13621e5ccd10d156429e544b394656c388d713629d2914a09d92a6895125211248cbd13a5ccb70a7246678275492ae51ca593b09b4c4c10d10a3244b38d1a8e43c3452924c2ce689924b55d0b734c5ca1626e29e2788731456c55c9697d2ca54429d8d2d22e50b0e215d64c9b2a62ccb997b18a9f80fe34d5d166678c90c524d03))))
(br 120
(k 8 21 0x2344d8a53ac5292a959554fc9691f5644b87f09b29c1594fc9f3145447596913e9a8759351365590b0bb0a53acb71a62aa4ad3b09f33c5443f89326647c9e8d32f24e460a3a0699824f9ea0fa23a3ac574bb1e43ad4904f88512a17c399992923c84f9222eccf2d21592845da521515642a92d1a64a49d8f51291f4490f529c9a90b18a5e84ec9b26a35c3f88116e42c3488923a5a8c1851a8e2d4554a71390914749491b47c13a7591f2e6608564b50a73045289fa8e5cc918409462acd704b836982214d709128c9a98a34c3ac9497a42cef)
(br 96
(br 53
(k 7 26 0x86a6615681a3a2844ed2b091156284731de2f453826d3321a40c8d97213924d3109b101474629772162f4778770fe17a53b0623a9190f13109ea668e92b2ec2ee8e8d10ca418858b51233bc1264f96e5cc3ba8e5ccba94124a4749b93d2aa4c48d96b306564a893b3264b49b1722ec9590f35c13e5d8b716a26c958ef20647ceb0ef0bd474d30a713a2f4f5)
(br 39
(k 8 29 0x136262318730ee1f43aa0257c69a3a23a1314f4a70fa5945cd014e44f4c517a1124e58d11d5642f55d11d47c9d92921609307a1263b9412ea51c6296726d3f079272224249772b2594ae92927ea888ea1e09123a46c8688129c8f9470a72cc474a798a1665b859a1e1426990b2e44fcb4a4a07791242c6293b23a5c8bd27a968378a109b27c1762f42f87754cb721643c9d9ae2964fca38ab13e68c9d9530fe11aab8472be0ee21e5996e1cc2f46308d47c54cef2ce35c27d233ac2ae8e88e98a8182683712234c2cc2446329c34d3f0f247c4085397a344f5)
(br 46
(k 9 26 0x53c4fca74748692680947085134948a118d4f44093614ed28688aa10d206499a61a62545389f1564f4bb23e1762048e8570c21d4558a71721723faa20bb4a4558a12021269d90d23426e4749b0b35448693f12e1d45c8a71ae9682e49e94e13e4d8d70c21bcef09c84f97243c34a3a14e6b93b1422a29e98a25a4c45c95127a8584e4931a67a84a87789b0ef2e46994e3445e84353914e34c5e90312e35ca492618429c6894723e3486b89f1e41266ba1613e284c9049a7223a3f9032a280835c9b21a62826ceb0754745393108d2ac1b4d717a5daea20247c5d8a711d27a878a88b928e5253324617255875a7e2dab28499512da2846884492a2f52d0eb27e4ac4690f35c4b50b0a49ae52c5c94f4342ca868aa9d6988aa90d0bb14e48cd70b91764688698a34ca885a8499ae75875a5a13e404a89334ec1225d8b30910e45a91f14e34d1d4e426c3453334a7abb209313f2ecb312925a8690317a154958499a63bc53d1f2023144350b0911944b4d111a0f2324285294f43ac5a9292624344a4b90bb4b42555113d4cc2e4958d147c2453b1654044f4c50d10fe1f44884896a8e8989a69c89c8b93d435059a3a23a5c85452926647caf8573ac5447f1de27a698aa91d29c4749f956004aa275aca0bb26c539511de968d72164c426c18d1d11b4c45ca1a0eb12a2453d14e3148d97312e1a43e8b52061ae4d8ef0ab4c46981bcd71562850d0afaaa21ab69511d65c8558949d64c450aca1ae968ab8d71d6154988ef4ec1a25d8a71a68ea7226634c5451f3d5bb)
(k 8 34 0xa8a3a35c1266b8bb2dc1440ca9c8b72922743e8c62be9893614e2dca890f25a1d44e86ba563bd8306ba62509030a712647c858ef2625e8aa8b727a4b4858ef21e47426cd12062f450a760821264d96616627c24c9b16e4b42dc5907f224284bd1de47ceb0b311d0bb4cc3249ca7a25c9b0b315cbc85d87f26e4949f95d30a19440d4f2563bd51151184544bd0ea16a4ec3a8bd1de1cc69912594ad85ea8e4a46ec27cbb2ae2445093b2e41668e8971a68f849a16125252474959572dc26640492936bd886a364b4879510a21849d8752b24f4b39732be4b49290d2f25a41685f0fa244b682f0c21953325243c8d8732f49f8ef09b0c643c95a161364b8b909b2d4d70b716616e5d868818c771ae2dcbb2064d89f903266244570c21763a85d9291fc2cd1b1de1de8f9d63c8448a116e2be3f83c9a22f424cd31727a8ab))))
(br 90
(k 9 24 0x9f34c3acef13f13a2dc9587710e1fc4493642c216779ae1ae5e90d26a09e9de53cd71354743bd1b21e0ee4f5030a493e3bceb07783e97647ceb2360f28e89f93335d5111d11d13b40c53cef524aa8a130a1d652852aba13e86875ab214e6ba7214e2743087520435c388cf079564778d32f49104d8b746c4f90b1494cc4755521e4e4b293d26a1aea889d1734fc46d2b14213e9d8b340442c1229c93d28e42cef10213a7586d09b2cc205010d32922dc9a8711d64f8598eb5d44e50f17a988988eb16e0ee4d8d72020c42850d0c61b413e5b91b14e2cc398d32165ea522b2272bc87e9c97726c26d0317543c4cceb29226ac3a3a4fc4e84db2a19e3ac4e94a13a4d424aba1567789a8a55a451d290894b43bc9998727e4b53b0b8a66ac90f28e59c95aea1574e53d2aa2568d90d1de4d4b288e8bb4b4a495d2525a4b70a342c2ec318a527255c8f8cf21e274124ef16e1fc5a535236475313441cd3f27cbb0da46c528970d638853d511ae4fc759314d4594d109a93e2689f9530f246c5586d1464e4538d11d41a23fa521c4a9863122214a488712e28c558a730aa8b1a26a29c94a1a0a529c9b87910e26a868ab26c26c345392242e2a89592ca634449294b43451f13540c1cc5393912221c819a611d34ca78eb2be4ec6b89716623e5589f3bc28c6988313f2ec9993531a5244890f2564c4a793b42c26e4f84f89b10a538afa1a4ec6986ba161a44d44f90e22427e859de1668f8bc8448f21d4d12061de42c5394a16647c2ec9f27614e778d31129c84ad352a2564bb8509a60e2c5848a6226a68855a7642ccf5d4b9)
(br 156
(k 9 29 0x1063b89f2a24f51d27e2a655ceb13d15160ca309b4c46b9232ec9d85c8911463243ac5b84f9532be689571ae5d93b4cc0791765c8cf12686a521512e49492e126122679421762e4a503c9a2284488c206d2e427cc9276294948b71a255868a3e1313249d09d17625c2ec6b89714a2444f8f22849a85d9722a68684b99e958d30791224c4a78d713e26ca984ea7a34c47c5ccab12a24c7f0b93444a52d3bc26a4aa02039aa60e69184330616448c9511d1ea5649d9514ccab0ee26a3188692b26a5d83692625c244a30bb34c678b710d4b4a714f01fc912e44e9568184d85c8499762554f1a65949e84f8b94ac2e55919e21a8e93f11d1361bc498a140c948488698a31721543693327cb88a14ec23a48c6b94e254508830a73244494f252778b705d50d2e52d3144c41fc0792746730e20c328a391a55c308a5344698970a147c5b9ea14275867a5a17426c6d0e64741fc4d8eb1562344b8a32624ecb90ae9425383c94714e4c43089d2ec4ed0112a314b3)
(br 128
(k 2 2 0x4749d8b3)
(br 98
(k 6 19 0xb95e4b29592522485093ecb9724f9594fc4ad0f1593bc2e5032361725089f8a3a0646c5193611d2ec4d92a4885c96e2cc94aa20891246d06997a2ec4ecc90722dc598592521a5690911844e8a5)
(k 9 35 0x14b5dc8d852464976236688ef4c442ca11a60a13acb717b21634c778ab6542ec324eb5b426a64a1e1564489aa661e42dd3b09133c29443ca10e613cb304f8f243c9597110e2acf502a64f9ae5a49aa664ec6784729628cbd1022542ecab0fe42c27e4d44f9ae2491f09293529247cbd2562ad1d13627427cc9055a7e538234bd1363d464a3614729c5d87f1065b4aa8a329e42c8e85d91d4d49590f1a646c8f9724885c93b23a778b709b2cc4cc27c0e2488ab254254810fe19c6b89b03b9231ae4cc91224bb12e0bb1f44491b2ba2044187f13621c6489523e4985e9421925b89f9de1de948949661de5c9d6a8813c224bd23621c3c94b1021dc4eaa2284b48ef11a3acb293d14634c4a9751a226c528c913b2cd0302365d97a488c205e96e1cc6995114e2ad3b08597a6b84ec8790a344cc9350832a253c214b70b326c9a99e1364f8a39551de858518a735c33c9aa3a5c81463c9423085b8b32aa2ac3483c972474529353ac10e544b927e34c9a8a716e1dc1d6b68bd1126c4a8a9e2f25c51d0c25a46b97611d2dc9a8ef2a229c558b31ae4a88783ac793449d4b427c4b8a71ae134499a11564a44a4248bb2163448905b89b574a48d326642c5752909129c9d8649de40c7a93a36227494949024972ac87d1ea244cf00ee4e8933aca4aba4ec5388111234c6791d1ea35cacb4a0c915d089244bb0e24e8cf1ea35c8e9591552e5750408830ea2dc4b9a224cac8952cc21e216519531764d44989aa3a172758d72061727789d4b42e4b3292324698911ea3c89491a1de42c6b8711a64d4498bb1d65e844826d0d1661dc4992b17a3c94124a1127594923a1f47a88d122c688590d2063bc2e56d0d253c4389d8cf26c3bd1d16627c498eb0891ae474bb252254850c20c917a2cd5d5a46d))))))))
(br 81
(br 193
(br 133
(k 8 31 0x15525653c64a765a4bd8912a25943f92512b22c0fe5c9691154eca8a6a56c3455913a13b3443454f2d44b443d2b2944d496a9619226d5d12b25455cc72be48c2664ad152765445394b2d22546395f5245751f13523e524a79293c411f2561f46289155447d292969d89d97a56c5d8b90c708ea76b889513a59c4d8bd1062ecd112b53cb691524a544b297b09594b47d490a72ee55cb38d157c17d2342431c96a1a0871121d45395f2ce5c95d24a55c8f94b3bc16a224a88d31161644b8c51492f4538449e2404454c94744cca50b55742952d0a54a53d)
(br 91
(k 9 34 0x14f0872e2524ae8b1a1e848a49ea29e77892a824f48688aa6a047454a8a561924344252b10a294419571e22549b16a04accd9691d51526aa39092b64f451cf11713244a94917655c8694127275894a12574bb96351c8797d24a5b4a096f2ca55cad89d1de3c43253d18e5248694f26a4e48f8f552c16f4ac849732b667cb195751c3b8b492a2949a88a9922d49c90d35c22a9494118e63cb397b27a5545290921a574b988a80ae8a972204878772824d49e895129324d72aa29c1d658d1514e1473ad5517a8486294a0892aa8497604668a5655c0ab4ad094941a284a962ba4f49a9251422e4f51090c912a1924da5656c9e87d1664d47584a9424e86b96a1492b69b89ca6a78abe0ef2e2424c789521a17cb38c716726c424454b94ac2124494a10e59c2f95b20d470ef25624cd127a1a25d8f14b44a4106a793718a524959724f44a814c4a8ea17c418a12244ad390893442f4bb0eb3242925046295b1061dcef12629c504811514a417d551924949e93916a55cd718e252868958bb2be55c6b8b31de4346893d16a5286b8c513a22c2c8a12ae2ec9693917a31cf108fa1253cf548c05f454b28d7115564b92d243420d2d2a226c648a512a3c42ac6ba562d46989d18e9990109a9721423a8298448c913ab887710229c9c8ab27a47c5083c89d61c18a8489d1424a85c4b91ea424b497a958254254c926c1e8f514a638b50bd15526c528933c41951d69599231cac87d1ea2945a8930c54247888117aa484e44d95715661ca59550c2c490912a2941e93d2664b49a8b5344256224948d126c9ca020f60f2649812b63d4aa8a52ae48c9293d12629c808a1266204788b535d3b)
(br 105
(k 4 7 0x11d2e4ef21226c284b30a73d44490d)
(br 145
(k 8 27 0x18a10311521240d1d25a62840ca5224558791423445f05f14715cbd88f10247c5e855aae5dcb18a71a24acb909518a2945a8d12c65749689d25223e51c0f1423c4ef09e93331d5f04488529c78881266574bd87722a14e779032725444198724a5eca09632ae4cca398a2be0ea628aa0c45397229454484a5222a3c84497514a20c509032d4234234c72ec40c930c51261ed0d35c35cf50a8a061ae53c239de5dc8f8950ee4ac688c911a0ee29cbd2ae7583144a85713a488a11ea204688b30c52e45d8ab2b61fc6f031d392ae56cd996d24a35c998f127a454a892d1420be5c84994e6282c8c52cc688b50c72ad3b)
(k 9 28 0x8d0bb0a126cad86891a324870bd31431c1ecc512a40d0905f4dc434639ae07b0366288914e4e4239722cc0f28a8ee284479252442393912b2e44e8890c5324408b514726c2950108096a6882e4bd29c4a88a98e2cc4d4469151264044ac4e48a94b53cab8b318e4f424481a6a1924e92d1292847898a0a527a14a8e877314268811423244e831a2a1e480878a5256c689121a226c8196a10317a6288116626d251ed3b0648912a22cc538bd4ec23a9a8ae14e7a8648912e49b8d72be4ad3309a8c516a29c4d8849ae14e5c90e58c7595b12a2cc9b89a92b2523c49c8c91122948089d0b92d44d4d114e254314c716610e26a212948a72965a4ad8b351c45484a3a27a26a8eaae28eb382b8c66fc53d8f0b923a1ae94a1e3d8689090a78f6a39671122d53704498a4a431d152a24f52d08718e2cc319369d83d88188e31d5f5ac2942e48481e56d26a4697a18a59846ab607b3143e8791352f49509d202688468c518ebda3e11a122266468a512a4b4318850874249b97612e498a10911d42724546b98e4485da02089234509e20725a8509922e4ab05d8ab18a4349c8b92c626a8785d91a56c818b312a15d4726e4cc3d862887a063445d877266498631ea3789b821cb94d46b91f12e20402b97259d4f2c63ad3543c21cbb11a176a882e4a896f53d6b09718c4d8a70ee254598c51fc1124a44d8912ea35c51cb90f222c63a2a112a592d0b529c2ac9d1262cc6288eaee0238a39ae4b446a2a4a45e89312e55849abe2ccac97714a26c6294b1e227537025d154acad95724a2cca58c540c0ea214a8972284b08912aa47c3e9691d61229e8d10a71ec9284392d4a44e84e8de2941165c98a31c5993743cef)))))
(br 186
(br 157
(k 9 25 0x1121263ac8499214229c6489d2dc24c224b729427cb50911924fc81853a664d84f9a60b21e44d9092cc424699352c64744f9312565a45a92d1a24ccbd0b725a4d44d97209b14e9589a98e3c43e91d0932442c83c4792f4245090bd40c284b30bd0a11365b9a213a698504989511665b94911e2845393f0d126c34cbd07540c489352e51501d4ab95659c9889b2443ca124d4998c927e24ca792a17a478a78951f44545e9a21a24385b8f12744b49e935292244988c929e24ca50c9075274428bd10e244ad94e25a21e84835a6a25a1883d12253c2f47514f544b916a8588f90f1924e4528b78a7a9217232453aa2584a091f0b92f52b018cd745487ada10a5985253f4cc1392250931c1392a21645e8510ae26cb945452a06245150da724df9792fa24c8595b20652c99895062122a893f2c247d350b91ae508294914f429e848a72062cc9f8bd04fa125b4509724d52d08f94a4e8b49bd2ee5e4b79412a248c9e9672b64549a8b33c4c5)
(br 175
(k 9 31 0x539391a227a43cbb2aa4c44cc9d099a72ae85e9d63141727797b2e4a08cca8e55d3511a21426a5ca66184b489d27a31c31c2845ca626495909ba6a3c88913642c14e64853cef26e5ca3a136474b309a94115656c9b9312ba3bc5d9721dc4d90b10a4f4308931422f44e9693442c64f97311268cab95b3ad151330f22e45288713642cac9392ce5a4758f52a29f88589c88ea660c4ac9691723acd11ae2165395d13a284b50d121e1d4468850f22249c8d32e6564488a718a544a0898a9659d0908a8bb16a8e9e20b94d44495b18a1471fc6b91d18a4f4a8a6652c9f89b14a2d44e90940c3c4848791a2294b284e44e98a424788c6068a665b9a33364dcb79511975ccab93f4545a89c93518a2f47a91d4f41226286893a4242186611535d6b2dca889b1a24c49e85b94f254c38771061cc2b8d72ae16eda8318de16e999610d75cc5c8b318e5d81984cd151ec75a8e16e6986b88a9128185d85d8c651c15c7b0bb2dc6996317310c3156721c1723245d90d2dc9c8f127e244a70f117a22a648a79724250b08aac62122dcd70ae176438454d751c1124ea7a266a785ca6a29e58d0b0b940cab4ac2068a85ea565642f55513a3c45a895a1227e3689c966212664b696316e3c4508bd256639651151764cd1d2620b94544f53909d3c4314950c092a449030bd284ef13f3d45b4989953025dcac8f517255ca790913d10951d5120627e9987f03ca7a8a90b5742d49f8eb43523)
(br 133
(k 8 24 0xa7a3ab18d332648c8695b1714fcaa94b12321a5548f94b52411268a7a2542e4a495112a31cac93d4cc80858d153241162f5154d48787d2464cc8e95921a554a59712ca1d4b90621844aa621924545e8595a426d5d0558755747787d0c22d46888727418ca505597264cd195d18e48c9992b27e0c45e86526a4f4b485ca62968b88b88c51234554905c8c71a29589b51c8794b2ce1a29689594916353c53d510d147c89053c55a56554bd89b2b2a3a3a2a264a1209151c8f9512ee2ae3995921e56c5254f1de26c5b89d0ab294a593d16a4d4f1)
(k 9 32 0x1371e22562d68e8912b216f5acada621cc3269ba9e26d151d6156848b5a5a13555c870ef26a9f896b7e6cc21c165350572f45c8b38fe0ae46977068a6e4ad091091e51f025cb38c75acd199347c4555725a27c9f8c51a66cc8eb1e13558d0f13152c4549591d2ee4b44ad5114e2a28098f0ef4fc87b36256818545710852e46ba662d65ac989552d23c448a1e224ef0b9314ae8c730e2dcbd94921a22c6b95b167256434b185ba662ecbd8b98b1b662ecbd933336198b9ad65444f4c56549f82e6779352a2424ae94911218e3bd6b25643a3e15b2622dc9f90e6988488fb2a4cc930b7136424b302e5a721ca890914a31c5989d18a8188190d2ce9b89993103c8d12dc2dd1510e3d93f2a25ec52c4247b47c16c688b326eb583a89f4ac25a5ca0626649ae211523a4b44691f0ca3a9352f24f4a48590c24246988a9330b2498b50b590e24c698a13c44545094e10a1729690d2aa4d44ac911e24fc3093d1266284988d344bd0779221de448529a213a2dcc907240c3f84e4cc97158c5e95521a40cab95d1994ac1553327e0c440d5125a2d44d4bb2e40689765bae657481a1212b4248d1391762248e88b212284988c916e4b4eb2ad47028e4885927a4489518e294ef16a4cc4689d1761de5747f21a2a20c4cc86d21a2545d9331152dc968611e216e9c85091a2747507f26e244358d72b65544990d12a4f4638b513a4c45d93311a3d54904ac952dc3f88b22a29c818910ab2e50905923a544848968da2549990d1e40ea1dc7595708e8a8c71ea08b2e4788f527a524b707529c2a21e48d2ecbd0b7156434c914914f0c61cc3285ea562ecb925a594aa8611123249e8849ae2749c8a531523))))
(br 179
(br 133
(k 7 26 0x10f1931634ccb88488ab4d492a2a29ec092923e52c434b52b661cb921a1943b8c534e5843989518e2f4ab93516b2aa9592927a52d2d12d0b525a5856330e9d86752d2563248f93512b0754b53b4fc2d49d11d13322a48ad205c9129694a1924ad5d115256698538ab17a2943e8a113a34c5a8c53c4244b190f12d51c8a94f09547c2f52513f292c98d30ab8b8a7eb1a561492f492ab61fd09)
(k 9 33 0xa51512e4345512e4aaa6ebb8852ba53c1723c963664528509153c4b730e34c4e8999ea0a896e9989d1a661d391d606e18e5ba12049a665ba960d62f44cd5b4b429e5bb1e2662447898b30e3acb992522a5589993711d09d454c58f53363acb71732ac4598721234d2b0d114a80855ad62e6ab875a1e0fe4383e8b92d64a4c38d313a2947a90921e4aca593947c5dc7a8a5336274499092aa4049c85f25a4ac4d96329e3acb78a710e47d3f13740c40c9c84ccab30a8e881aee56c4a48184d48716e47c0f65c9de2cc8199b26e3f81e92607a48847c5eac6558cd99126e4a5a9137504b895b4544056912926a2a29997720629cb595b57423a3c94a0754742f88e90e4ac2e45b89353c474a522c2acf10ac95b21a494b69721513022ac5e9725dd4f16b2849e85ba5624c789694b49f89d0bd34c31c16e3f89d3444a95b2be43c31cc50bd24c524d30c54fc5cd2b12d40d0919b08496e3d83ca3a2449f87f2065ac9b062a6e172558a710d1de5dcb715b10249886a7e156b9895080956639091734acb58b192d21224cb79731de57c7b10e136819ae08a97a3448708929c6b8471363243f8b91662125b9d6a38324849031ae1e4c393f25a3c48f8a114a6389f1152ac4983d972344454bd0872d41ec498c4a2a2d48f92d11517ab18a71662122843e8eb14a3c49d1ae2529588f8a75ccb711f23a80835d152565b48e85f13640c3b83112661caa8a391f2b6848951095a44e88192b2949e89c8a5212968b885c97a53858c4f95f29e51d2b2dc2b65b89f2cc10e488b70195a50d644a12638284c713e5245e9e26284b4628789ea2728fb461925389cae655c9e9010eb25a274b9a2a25a4e48f91512656cbe8b923a404c28d727e998998b512a4ac7a8c718a1225c86123e2ba8085d0b729c764c397d252266ab84da7e4053958d350871722f49e91f2662d45995b0f624c3148493e14a4890134d3b))
(br 158
(k 8 26 0x2244ac5589f10e42cbb1a60f27a87f26a2cc16e3c84d1162ac778752744745118a2acc529cd714947429d8d30240c788bd1a612a3c95d15111229c919ea0bb1567a93a1362f4eb244116438d71ea9484ea0218e5293105d89313e6b94f23a40c7581168e92b13a628950a25745594a26c6984e96e1fc4ad011669c8244244c54e44287f20242c3a93b0c510a224951854543c5290621149a8bd1663082f4ef16e34c6290b4b43c4b504e9d64d424cd711240c6990b1364044d4b50b71fc1ec5b8eb2cc4d4c5284126758b312a26c4a50104f9d648cbb0eb2ac294c70ef2f41569c89b16e1fcf5133199454c38f50b22951d3442623ac55853cbb2449d14947431c8e88514e664ad8eb0fe8a86109d11a688488851566b89d94a156122988eb23a9c818c8708b26c9f89a92235c428a51e4c9)
(br 172
(k 9 31 0xbd1e41c93b0ef24c949151652345393908d12a3d4b188b1a642c538b22ac6286380b253c495745255526e28e9691d2244a4a497a0f2c6915053912112858da19d4acc50c7154216558bb0aa1e4498874fcad81ae5b98a1cc438930732f4ad93f1022ac6993e40d0903152b30a5b49b9290fa5448e9152b6494818bd4256915f18a2f48512b2162161125b821cbb01896e4b42d87316426a560b23b87d11e2564d85b90634c4284487b2464ec4a93e2d26295b206848932943f89ca02455092ec48d4f27e22a9d9873024e47898a4cc2ed0b0624342346293327218a9f93b352a886291612b314d71d64c435cef202095314315491022be869312663c4469252ba3bca50528bd13e5d8f20752548a8872022eca710b26c24a434c526229cd324413e1fc779e229c8a8c52cc40c4490d25a4c4758809ae5a84986b0b717c9f88705929c4a45a9ae1cc2dc7d11a31c2249b0891262f53323e26285886a0217a4885b8fe136698494d73141365b9663d4a108590f2244751f08e9124242c9762cc5e87593b1ea28e5548ea1247ca09315e442d6502154f23eae9552924cc5987f2722d4508ef136434988f50da9485aa02688868870ea43c9d9912aa0fe5d8c083f8c525234c8913b1034acc08311123445d8a895627e8590a2162eca510b2843bd390bb12b1de858bd1e41241883d8f2284818c56752d0bb47c27e8595f2ba5249591f25243c43cd11d64cc14e778d14e41fcb327640c6649f2d414f24a62a1a6945593b0d63ac1890f2665249891f103474aa98d30221a5d95d14e488a78a8a062b6af8632ba4cc9293123e2f425a8198a29e9d8a7851d4f574b71415844ed490ab13b1471229186318aa78871ae29c8b13629e858859a61669f815cb714f51c2dc5514710c9989b1a642c8f86b17629d2b454b9)
(k 8 25 0x9c8b593e194969372d6629492062c6598438c6849330a8a3aa78b51014d41633143c93e5c93112b34c3c453c9c98a29424501252206648a10b093e53c8f8d316a574b90c70b9292274649252ba21c6390116a81912093294d14ec11aa38b31724fc8f853a7640ceb0bd16643cf509b9a261c538772ae524818631ea53c8f8fe07911231447cb951cef05a9034ec29cc71662445d9362762724e8199422724b4eb1ea2941e4428ef25657cb913b47c1424e93b43c0a751ccb94f4ac5d868a525ec4f9a70bb2f4d991f2ee24c9b862a7613a598a38fe8482f529139474b515d26a3bc8f84d9d64248e88f9427896e0bd4b44888493a25ab28c5266494425490914ec5753513b2f66391d1655444744d868a765a88f91d3c42766895123e494ae93f2b64482e5312da55c96a1a0b7424aba9e3bd0b))))))
(br 158
(br 53
(br 117
(k 7 28 0x5aaa24e4949491470c7274ef2da0e65384f89314e6084f8fe17a2d5350bd1de1494d4b534413ac195723e29c999762521ae5d84e96a22c508304c09de5387f48c4cc5d92920e1bc4cc931163bcab89d20660c8d8a126c1764f87b10e24ca399222a958c158cad9672ae51c4685325a13a788932722d44d91b0ef13e948972e62ec304bd12b29c13e5ea6612650860d5f31c3f85448a9922f4538b54d4b7)
(br 122
(k 7 27 0x558a393e1366085daa24ec8f89313b29c6783f89cac624cb715f26caa8592523445084b20e2ec8f9565ac2acf121e1563891b0d720c3f97709d0fe12c3293e51c26ccf08f906304b731c16427c791825e85e8c113a2dcd315d17a4ccbc8b714954535)
(k 9 31 0x4492b09123c50957575334e49692a6387723643c26c8b23e51d3107361427611641c39a561fc9b0964b49b90f28e4f85b895a76228593060558b72ae8a85398e9d94b12a43c8d8f116a9a818e9992531a6494b1e24b44cd59312255670f105aabe51c63a2aa483985598e4389a9060d2498d324613a4b41066093928e2144e48d95b28e47c8593b2ac9683496a2dd3117748c24d831a6314ef0c116a1564e90126a2e29989518a8182d44d93b2441365a826d030c131c91883455490e20b54cd0b11609126c950953c429242c4d9730ee22c9124624cc91a616a524544c93bc31c7790b28e55c9996e22a3244510b1641764a8692922a25a8b71e29a89c915236214458ef1362dc2ec9a9e234c870bb1224e4779033026283054924622a7788d8b234c4987b16e115236a48932b25c5510092d43085d8d30fe2d48708a0c5244639831a64ccc88b70b21845aa6a1228086090a1d47894e8e83f8499331155e4cc8ef28e56423a5589540c4e8c926c26d4b0b74e43051b0b543c2d51f09c91b28e4d8429921842ca622b2969233440b2224564a895634c27c79149304ae8ac9e2488a11a25e8ae92d4a42ac398950c726e41cad93b1942d5493062ec244bd046a564dc5aa1e12c3f885aae46c42d9316e2562165a93922a1e48d92d0c73c4608c50fe2dc5d85597a9994709998320e5e91b20c2444a86293e918948b724c2d4448ab0a49561fc3784f0f21dc4587b08b27c910b22342286090b156224c90a72543244a90b2e231c4b88b13621c9db2611e1e42587f2de59c878c71cc948930a391b1264ec9694e30442929112628959232364b4bd3bc0c7454910b21545a8bb0628bb454a895d12a1548d0932f4878b72529a8a393326a24c5ba021822023049f40cd7)))
(br 67
(k 9 24 0x18c1fc9f2ec8086784889b27c498eb11d13134c452161d6388448ef13e4a41d1871420f66b8398fe29618c8d93b26c13e4d9061364050301d3bcc70d714a474c095d136404308a48a11a4988cca529a96a069274638b209126a24c389764e4950448cf12611a5092216a4d4eb2621222c88512a2ec2d4a72525e85a8cf21629d2d09f1261a45291b20227e3bc4d87f2022d4a883f8915242842749120c2442c8e6638509160e2274858852544545a8bb4d41652d08d23a2d4224ef26a42c5392d2625e8419014a4ab0779ae1dea49350c64ec1e87129e31c284bd12b29429c528c24b44e8971364a4c504d8f51ae0f241895284318851a622c7796e13926c3c95929e2342dd3b23a29426c3ad4723e2624753511d1fc4748a96e1de9693f09daf2154a59592624a45090f27e858758890894749894a5a8ac8cf27e0cf31d3b40c474254ef16e5e82ed3921e7a9a21428f9d657c3b8b71a21cc4fc9f1161220e675a561351de2255d11a18ccc9772a223e5ba3623ea784e8b71426050f09d1842625592b2529c8454b71e42541e4911de8e81e4eb0e69d88e98a1226b81cc910c63145b8610b7454a715d1262149d8ab294c90711423bc4d4b50a72a65e8418a113a1fc214c73d429ccf18a42c46cb708910f2dc3f88b17a33c4e90b18a2987a8734ec3bc4e89516a33c5d89a9ea4985e8f505a9129486909d24c9a87960447c6b8f511a24c8585aa7616a5e8790b5274628c627e1fc958cf2162169d8779261e49b0489ea2ecd307104a98e26c4f92b2243c935474f1)
(br 46
(k 9 31 0xc942c22aa488f27e4cc216a48ef3044a84b0e20c62548d8c15442254f14911e9d95633c468d3077a622be6394f2764fc6988d27c499030818ef0f2a496a284475350a74e4bc8ef171272989035d4ac8490aa12a4288d18a2cc94853a762724a58d0244c928255c24879166314312b217644a2a1152164945d90130a4a47910a244b51392842845a88a22a9a85a818c2ac89216608bb1161e43048d99233c6883d96a2164ec8d903176b189547454d750b54d4a58b9a6616a9292927ea488e83c91d1662552b26a3bcac90316b2844754b0b34e49f867a364955126c1e44acc1122314228592722f25d92909b2d4f117a04493b12a6083d0e21d49b0c247c459290f233c788609762cc228590690ab31c7f1a6234304a126a033a664d88d3445d42258923648c678f109256c4a8b315629c9a9592924a4bd3d44e4a4929112324c68489ea12a3445aa3a528b88c117627633c859a23c45ea5a0af936958b893b0c148cc70de5ec136538244c94549485525a558a50348fe5a84697624c1828798128e454a79232f655c9988f10624c454ab176294304b508a063455490ee8581d43d863126608bb14a628948791155247a9312364fc4f9592f4564a4820cab21e49498922112968692720ea5a87914a13f304c91394a4628931e27785d4c122a4b423cbd16a8188a85d96a9a9ae09b28e266af8950ee1449593b304508a50c640c6897b0f218e4b5290933c430429c7f2cc5451f0e21a28a88a8a709b5444e47525215c3091f27648cb51592f416427254c4f92312a5386f13618c469822e25a844a2a27e2d4931151c427c791150fe7886089f3445649c88d4a45285396677857c7f2562549d8609de1e44692932415f54c9f98e41c6889323e43c598af89b51c2cd2b17a5d85d8a512a604468714d4eb)
(br 82
(k 6 18 0x4f89f11a3c9761428188e99242c2d49d1de0f25b89198a4c45384e4794041ec698b70e22341686107e144808a72624ecb303896a4283c8b54b4558d1)
(br 60
(k 9 26 0x13322a55480895955202ab88ab1216a4889998e11b2d424cb7024c4f9a252cc496a3a86510a1664a84a9e21351d03f182524448fe23a2cccf26c1544b97a027d234cc932063bc9591b3043bc5b89594218485a2a142c492d2f42549b0a13c43f860a021de0aa1d49f0e613e5e8612d4639ae0b5524b693a11d1332cc9b0c14544885aa0247c4e8a14e424c0553444a8b6a721bc9b19e3c49a84a89a93e48a3a2f45989d2ec33c2a64f93509b13e959472ec474970cf1ae54caf89d12a344639350fe26c9c89f28426c698a111a25c2743aa761fc60834926598c486993a2f4ac98149434d1b048895235233d431c1145d8c112d2f4d726a135284f54a42f426cb512a3044484ccd716655434547048a2a8791b24c4cc599492563448397611546c81ad611527c2d49d4ec2d42d4388611121fd1523615c468951822747b09f28e63812cb31428f827c7728e11a6388b0fe47c4e87796a9182ecc112e1a43f89d13616d5248e8c10a1564b309d31c4ecef26a22cb70b3176059166789491364aca596e15f1deac83d1160b4a591b0be1944188f0d226c2a8b30fe6082ca722d4605354a4eb09b09b2546885f0fe4d457c3049f2164fca99712521d43ad472ec224d71de22a4e826cd7574c9)
(k 9 29 0x13e25c8e90327629c890fe09b2721124e84d8d2136539561fc27cbb31c9a8c497942c4e498826d395749d99e488c51422dc5985b89b2021566b91f2b2475490910f64e87f17642c3190f0deae97728e14e8e855a7623a2ecaeaa20bb0e216c3d9224f85594224c6289996e17626618c9d0ee1fc8394b21e51c9d81ed813325243f86f1125b91d0b74ac9c85593e284eb01cd3924616ca393b21e4d4a714227c3f8c535cc903a898a16649491ae474389590fe314498a11662dc3d0ab0a22967790b3121fc8790313e33c539990e2104a481591de55a3a35c8590f27e3143f85594e19c9116ea88348b22845990a0bb09b5ac2998111e4fc288570de19e3189f1424887f17a48c4985911a4d45b9591667a83a8429762845e8b70d21c4d10a10e65643bc0fe449d641c35d0b18a2c88095d48d5911a1fc8d89d16d3244b8b323e2162dca990f23625cc08ef4c44ada9042d851de6baba2c94b21e46c818d112e234c0b320a4410c92621e8488a21221042887354429c448ca0b71942c9ea2a607f0fd5f15f1d4a39830eb28e2f83d12e6042883f8890b27a8779221222dc9d4e4324c49032728e837818ca729e0f47593b1948e903126564599360b25b42dcf511a5443acc90b759cac8970eb4ec8f91d52424617a758919ea4048593b23e0ea98aba09426c3d8510ea4e8ae9310fe2cc8f87b1ea3aca893b20643c12ab24744930413327e40c910e21fc468eb5444e8d118a3d45b8930d213a304304d71d6235391841390826b8930c52724f90b13a2cc4ec9b0a2608710d22b242ca14b42141263d4a113a1ea5b8ef2164d45911b224c081de6b91233c35cb71a435c9aa762762ac8d9220c6001305391261ea448308d22743bc9117a17aa49353ac19e13e6b8bb2164ed2b16e2cc9b0224972ce4ccac98e2cc5e92b06917a429354742dc5645997633c1a4f517a2b28e951236314ba89d1c4f1))))))
(br 165
(br 67
(k 9 27 0x21e3c42750927e46c838489093143c51f0b713619e5a89d0f13145388e90213e9884d99225a23e7882d87f424879764042ba9890710a3144fd0906929c4789717a2d49127e4d4bb16e344638bd16a294bc98d0cf47c2f529202d982ba84887a3aaf9792023bcb396b23e5dc4750b1ac5b8d147cb390d1a743c638ef20e2a68596b1364fc43c9f10b59442d015cc544948bd14e122629650693244c50122c474839771de54c4ad0f20247d8318c1536352d06323e29c9fa1255c29c9109f2d458c859765c89485a88e92929c43c48a160d63249b0a710c54d8318c2b854cc747c8094719e9d8638bd14e2440fe449764ecf505dac61fcb38432ae41c9f93b2b629c4ad4723e7585a8790e22147888f0ee4d44d87f27e1644589112a404344bb0d1274344c911d31446c85a1a21a5285e8911e23244a94e4982951d04e4d126c528812ec2d47912e40433cc189311a4885d99214a3443449d122848ef18a2121b49f9351de0f42a95111a23c388f10b231c5d8791225e8638f510b26ca1026c9521a5acb095b14a43d8324a31c5e93f2ce3bc508971263068f9d61920912d4218cf25a324848b71e22ec6913a56ca705b1292a2968bd27246c8491f18a2124b4b711a23c5085a94e14e489720b916aa390132627431e9599e15c5395b27e41c9f20c4744ac9114a2e45b92d2721721765e9162562f56917b1729a84f8812d429cef03aa0223a5e8b916e298778d217aab85ea0e23a8695b0fe16e2125ea3627e2f50b34c23a9a9510fe1ec07b2e4cf2124f89a98e26a34c358770a6344318c725a9d88b0a524c7788d2a62544d89d1d632503)
(br 53
(k 9 30 0x81a8e64cc18d310a344ae8b725246c5084053514229c998ef2d4345310c13d44e825c8917629cab9311a69684dcbd1a2849730ef11b21ea398311e31c7a96b2022444582d42318e046628508234d434818ca73d41b818c4b2dccf03d99e0dc430b713727cbb0b72566984f8a608e93ea3a06b188d85d85b94e23c4f8539161094ad070b734d63266af83e9350bd2448689d1a23bc63a1613313a3e8a70c12845a8788bd27c3145389d2ba4e48f85319e4c4849221ea266638cf212348999351165c8ef083a3a3049686918e4d45a8ef1a22348089d40d3b167305312c2af96524a4e49b94926a9982beb8a3a5944289d2ba13e5c8afb26554751314b44acf116346c2dd8320e3d424c4f84f972314a495511646c575631e24b529163424b58524a71121dc408a10a727c345631294d427cb908614c29c5c98a22c4a84d55f28e14c4a9412ae344498a72dc4d5014ec060a3a4e45c860af2af8489391d5332c64a4c19592d64b48d9074340ea59d332aa3445d8632d6574a492b1e2424b191b5cc43457531292404458c512d3c4948c910d15f4c4278f111641ca49822e484a161762dc244b908616cbd8c728e5ccab9930fe2846899e3bc1721729d82d06e2144e8633141f89da0260c8da0634c9b12901998e2f4ad84b0332521e44b89312231d0d0c75dc478d105babe4c456ca711a1fc9292b13a2ee57c969312c2948498cb8b70cd6f27c31d8315f55c9d9491592da4ad07013e5382f57cbf8665bcab8a3b06524478232ee20cbb0b70c726c8697724a524b392d12e31a66126878ef0b72be31c5750721a59c7787f2b629ca3ac61268f84754740ceb)
(br 74
(k 9 28 0xc70bb424424f513f33c628bd11d2624888ea062cc31420c20cbb25a1e4478a71372cccf0b351c4dc5313940c2ed530f12dc4dc4c4b72aa4b4598f53068484e85b9e23248088d1de314848911a45249889fa12858528b314e54c8b58c2ecf12ed5118e46c458930da25cb791f2025ac59a3a4c4968c107d1826288ea122347788e93319e5b83a8cf18a5ac489091a447484a160754743d4a517a3142a25ba1219e294468c52123bc6913319e2ec910cf5ac31d030ef42c3753c54499899a922f4808a11123246893f206206528ef0c50d26393515718e9685293e13e4247a89d14e3bc8f9229d8498a70fe13e4ac5292d2ec4184f91a3bc2cc5b8a518c2144e8f61e232453cbb1a416e99ab61268f8a9883244eb08e98a13e2cc8189d11a2663d879304848eb1ea166638d111d33c4186487924c4341b5391394c418cc125a3c4545091513d451ceb13357c42507041c9f266af89baa62ccab88b106959762a6182598a746c4dc55ca7a76524418510ea4c44e4c910d3ac4cc4cd3157c1d5831ea25a2cd09139051304689651ea424419630eb0ea51c3acbda1255551060a3a628b34ac4e4858f133c29e575090a24d49699f19e3c40c6b49ea4c51b2dc314266958ef1264d4225753c4598c912e3441e9012949b)
(br 103
(k 8 22 0x2725c4698914d4b923a24c57559031837166a793b0ee24c4eaa231c2e4788a12f42445c8b30c62944e9ea2a255cbb0959a64b49f8d113f2065ca122763d4690bb05b07a25a3f8850d25c87893a2449b1631a61a50b07f2e55126a1d49d9010d20c64588f04fa3a488f501a4b32e49b08ea6a4ec428692ae9689498e1726890b1511363449690b26a40c488c72745442ccb92d45107f07f13909e2883f92e56cb9135274698bd1262d41fca118e5b88e8528b326c5084d8a53d45c84da0e56c47418cab87720e9588ea6a56c4acf50dc4cc9490b2c634ca49014ed5f0b521204db1e5b90706e1334ac9aa8e136af8b51222f48197242c2cc9d20214a2444e89b26a788b189b93e2f4a10a510a2449991f1262742c2599a62125e88196a20234899a169d8318638d21d43f85c9a224c31cbd3d433)
(k 9 33 0x9d05998226c5291d21222c448911334344750313a3443ac6895708d1d626d472ec2ed0712925c6492613a638b90959932a6759031250932e2284968c943428e758512b2bb8af97a4acc794926e17a1b84b05b0c924d531614a53311d58c4a483ad611d2ec94a9e0b517a2cd2923a61c638c94ec2d45d93a0a12d420e99976528a3ab613653c3f8c91a24fcad82f5254dca493923a57c8393b2064b5091712564d4449292be22c3d83731e61cbb8bd0ae40c4b8832ce53c8396b2765c93e13a28e4ec699263451f0c72b257d330e21dc9d9810d2182599753acb689493a4d4aa8758fa2723f8604eb27264830486a661c43f8772be2d44e93517a5d9371063441d63455f2764d43f87725a1a45e8b312e8e84cceb17a3bc4189d3c42a25d89716628499a1e1928d899ab61668f8458bb13e26c348830fe325090418eb0bd4ccab87f0f63448906634c598a12e41360c44293313a448a10fe474cc8959761769a90d09d204ad8779725296e16a4b447d3b1420634b4b90ee0c653c3a95f2d2574a491f3442e50f0b93bc9f8f12121265e89d9a685809b1d4a8ab220452965292554b509f2ec8597923e3245089d25243cae93f2364e501)))))
(br 172
(br 67
(br 149
(k 9 27 0x21618d632a60e64fca72ae53c6b87d2ec29d3b1a213e5c8538f618e116538861511ccb50a713e18a8594214227c9713b60c276b19932ca4a4259832a67586389f14c18a45a8e091314cf0529091723199328e55cb70838a61d61b45a88a96e29c778af9ae59d6314731cab9362020890f52846892929e638b520216a5381c4492ec730358e65c85a8fa28e4d84596360c22cb72ac524a7884a3e3ac878848f164c7793127e306948b1abe4042ecc1a2a27c2625284d9723acb50b195112d4fd6b16e57c80b4627e4c50b1571574c4a490b54c2f6d98430ce62ccc9ab1422e42e5510a51e4a78b39e24b41d64b58316e5a9db0bb2f6e197518322a3e826d8325c5eda32023b6aba8e4189f8bd0c627c638951a22941acb51de172b285589713e254cc8851162a23a9412aa2946885598e4b484a8e17267a0614a1472a659cbd1421dc8793e2d4858a70a71a42950313627240c8797217a5b8489691e25d8538c5404d3)
(k 9 24 0xbd5749f8d341c26d2d16a5444a53913f25434cef1471294fcd70bb0d151d0b0ef20e5cc2122d4bd216a987793e9289c92d27e63814754c69a5a674928c73065a4ae94f42d0d1293d42d50112214227e5a8d30d14a4488bd2aa14a2c89f9723d443c8a99353cab9394c41a6859091d621660d155244fc6895350417a9493921255ca88498778d742c678779a629ea89091e241d2d1512be5b4858911a68a83bd2d13f5a4c51293d4284b48ef20e2baab8b94942dc628f11222849889f17a1d44a88595615c6795128e6384a53f4053b0b504da8e234a78ef16a5ecaf9492e4758c7212244ab833cd31569f8d120281840cc1a9e54c14e45483931212879711e29698d18a50451d5121a55c929012928e84ecf12024a41125c87f29e31d153064744a50f13b14e2443693f0bb1dc408a093f14a4b893424424ab90f1d658cc187f1535248091d2543bd3114729e3d4ad9732760c74ec7327e24d391390792d42ad0b3451f))
(br 74
(br 150
(k 7 20 0x1ae2ec4f99f0b20449365ba121766386388243c26c731d62120d731c892b627c868932063bcab13b2cc314bd0811362166b844aa24c48e8eb0890fea38609262cca70c52162dc3c94213b26cd10d714f0d12ec9b18a124538ab04da56858a110716498a662562ca5e478a1618c1d53318a29c598810b31e4248a11a41123144907a56cb490f2661fcb88931a22ec224792944746888e91228487859262594cf)
(k 9 39 0x1412acb19652a6644c293b0c62952b1514fcb389596e84800a448449225ccc7524ab9691261fc778a89662840f4d111f2f45244895130422451c5ba5642c3f9ae10b4ed0f2061762244d96520654c4993f1de57c6ba72122808cf11f04d95f216204b2947424bca920f147c6295327e3bd3915b28e42cd70c714a1c43c8752ca598a09391fc2468494740c47d0f2d24055502253b2f657c7789f12329254d2b57410b16e8faba5a4abaea5f44e56d11f24cad8a8aca1fc6790318a40459480a821494acd726ea7813e488a52ca3c52b2725245b93b12640c678538912ce5b48397a2cc6890123e9980c42acbb13e256538a522447c9c86096e26c46b0a272b69910b21a41c4810c12846883d1391767888b0fe06347c9309f126838a78da23e4cd490b721436a7789b554eb0910ae8ab26c2ca022f47794910a27275826cc71a4b68711023441657921e294b2a6217609da3e9c89caa21a4b710a5e45085b9e223ead90f27e075504710c14cc4e4a88f123448c7f1392461fc689260715440e5390fe6783f93327ea486095f4c4f502e912214c09392e2126b38710d2124a4860a062c640c958a3ad21d6a4844a72848ef1021762128589ca66524818bd19e488ba9e221258d7910920617117a25684aea214bc8ef206314912726a47a83c98259d5108592b424cc9691764e4388cf2063bc598f11b41335d4c130259caa91f2e22ea9886d29233c559414051d02f4bb244838a523a40c538b318a2144988119e42d0d))
(br 79
(k 9 33 0x3c4bd09b20e3325ea664e48797b4a4598bda5629e0c820aca3bcba96d0b74b4225553046986b98e21e34c730509d61ecb51291f4246499ea2762cca50c147435cae8a52da4e4ad93f136234b28b34242d45b8fe1ea17a8e9a20fe34c5289b2442729587f1de5249990f17a5c85c85e9821fc689531074fc3d478a92434525550b756c555390b72a29684cd992124b49c9492a68e84989b8c61d69985bab666425699a3ab8839aca0a989e5c92b0a53c4848b70969121c4398599ea5e84d9a61e2cc8d796a949761ae07535cbf9822443687111a1de1d64494f0e22a24887d2f4544310915a46986b8732924a49f87b27626c698710fa5a899a3a15116e5e8c11a61f4f10b51fc2dc5a8c12cc10f3bd4f0892dc53c9b09720c4cc1d4ef1fc0fe4add124a1cc418170ea6646b13b1060cc918732da6644b03a8ce2dc5e8972ccb90bd2564fcbb0b70779225e8819232665b4758409363bcb90b72d4b482e4778ea3f83f96634c2f4f111c4a49f8d32a251c819395944ac9d96313b40c599691261ec6990727e4b50945416a244a3a6616e9d88193735c4ed290d7284204a50d74fc87a020890f68196726e1dca482e4470ee4349b0e2404698f10d30ee25c839034ec4546997a07f2cc5e9ea17a25644a121364b4d10a531c4741c4b92d4cf)
(br 77
(k 8 36 0x2d45453357cb52561dc75a3a6544596d2ca5544092525a60c778b32ba5248a899a522566b96e41c7885b8c722a508f5212182067304930d731c778471a29d85b8d11bc24c3acbb2342ec8a9221151169590d26e1fc998d120e40c9f8b51222ec699722762025a9552921dc8a94f10618e5d8930c7276778459720754acd10934fc2e49fa1a3c484a1611523a1a61572dc8b0b72cd2b33a5243f82687334452439a0e5c87718e16651cf50813c4808912126784ac890b718e4596d1721fc1729688524a2d4a49091e21dd571a61ec3c4b312d3bc8185d926204a5)
(k 9 34 0x2cc8f9511721cc358d31161722d90f0f65a4279332dc4094916a1b4318710ee1fc818f50ea3445e95133c8a8c701fc4088a8b513326e3f99e2f42d53b0e25c86f0fa34434c8b0ee1027a9661ac398890bd1a24984345990f2dc3986f1064e44a4c110d1fc8193f1a241c4591f3ac2dc9d8b93bc3acc728431c3f90d42c808a88a89824aca48ef1a642c638b91128e80b21dc3f98e5e4b284b08217c1a83d0721b4268811a2154758692dc4286b0ea454a8a1208797a5ecb29390621643696e3c49f90d206204999092021c42387f0ef2d43050b0c61cc3585e9726b851c404c70af93f1ae459332925c8811265291508b18e789510ea344608bd2ec21631cb888128e33cbb17a2e43d8698cf24c9107f1a61ea4988923a2ec808911a24245a90b0fa3bc6b91e078a522244894a2f4689252a24544786b0ea3048d0cf13714f4e4cf9771d617a879490b94cc4091f1de2841b4b30ea27249822c698b32e41e8690ea2853b2dc4e48f94923a0e43a8bd12668822c4196e2528693f0ee40c2e86f1663bc498f11f42f44993f0ee40c408751423bc3d9821cc0fe599ea4042dc7891f294294c7033d2b23a54c8b28e4043a87f1261dc319331e23bc63a1614a4880eb4ac9291d2924dc8f8cf07a204688832dc2a87b0e6244bd14a8483bd3b08e1ac3188d35c97)))))
(br 179
(br 74
(k 9 27 0x1412660fe3048799908242d4720612b42d3b2b61fc8793720e1e5090c12ca3c49fa9e12b42ca390f10653c810b33ac3c46b9412a64d44f8ab332295330bc8f2508858933452d1333244245390312d4cc4983ca165e49aaa22be4ccb58af9095445993f1563ac4dd4727656c68a72050a66539ea5241fc284348792aa4dc418b6a9e5b8bd1a23242cc7306892b3ac968f11824d803326c3993a18c5ea66488a5212256628a390e0c64dc998c11561cc819ae14eb5a360793d4b28c52aa20c8195125a2064494933c35c60a0228e2cc2cc5b89aa669d85b9822764884cc9d1e22cc5e88516e558558c918a3056510954c4ed0b09133c33c5b8a898215668831912182489ea8f85b8f111b2ac498811a222c424c917a2ea598af8c48752e22f49d91b2dca49822724d41fd1f0f41c4878912562f4819491a2678449472928588594112220c438710c63bc5587f20616e8f90f0af982998cf2144cc6488510640c498bd1021223c84d4f12dc32a4ac5e90b5d4819821922f43d0792cc42c42a125255104d91216e998cf21e40c26cb30e2204348871926283152b18e216848b319e664bc9031de1a49a8849a226a9ca5a16e192225334051d)
(k 9 33 0x3694e2448b16a41c8794f32e25643ccf0fe47c22c878d63d41fc5b2f646c0c90ee4584598a3bc585a31ea538d70a743c4fd9329e1fc8d85aa3e3442f44fc8a92b0e25c89f8361fc8f89d19240429c9f13f4341fcd109caa6d18b1b263d4ab11d1a263cbb89f21231427cb91ac2f46888b13e54ca78f51de1fc3d93f13a424528c507611646c8f89da160c94ec22d1d4ac4ed0917a204448f529c4ec770ab25d7310d13e0ee9f99e398558d718a4244e87f23e2941ae9d89f19e2f4358ab1a23d98e29e0c758d3b19ec184586b94a4ac29d690892d40d8cf2f61ac4b96e12b33c6283494e35c359362b60e69d855a3e26ceb28e8d95b20e47c929412521ae7892b19e0b6638ab25a234244bd27e1e404492e5e96e8488493e18a4d81a56334426c4f8a73242dc8390f14742ca10b520e324c391f2564e49fb6610f3bc4d9411921e4639d619e4249f94164c28e4ac8790b23e494b528226a9c863a52164468779921225e8a38f2314ad8cf16e17a84b060892d4758ab18a164848d119e324a50691561d44885e8d656c468a514221a6b8a993e21a5385b89f0e6294538a10d26297218e344a78b51424e9060b522429c9127e42cb695529e1125e8790fe1d64d85589b344948788910732acd712922c808a50bd10a2744d91d3142f4cf0f121e4e4459ea14e848778449832a641cab11d4543b9092366488d8eb4349309f8c924a33c488bd1428a8eb1de23aa89652b61de6b9091530ab0fe1e4a08cf25a43c9fa8e1129d8b514f3bcad9092e452855a028189c84f96a274a491512225a8181124f9572f426d03424868ef12d41c4250f09109f2d45e9032ca5448a9072169f85b9e214a2e44890f0932f47787f21a62884a36404d3))
(br 132
(k 9 33 0x5045747d336959952e23d43daa21768d96310e256398b8a3a25c418a39364ec5292d262136046958832764c4b712d06d52d05d956a884496e4ed4712e58c538d58e695895a628589181d4bb2ac4f89714a4b49893b2c63185d8a394e6082ecb711e25c8793b26e19d224ae8c12f28585d9ea41c51d310f25e82f52304ed0b22448c5750b544224c14ac98a9217642c930bda16ad85e8ab0ea4ec5b957256598958488a99765584294e0e28e8930fe1e2529310a55241c49894f3065b48e95b2d6594bb9972ae51c5b8832460a9aa24ecab2ae43c988b74ac49a161763c829cbd3040c22eca887124c3f9668f842cb70e655cc089f20e43c3093906d12d31cab26e46c31d1f2b62f43189714a688ad851cad9514ec418710ea2ec8d8528831e25b8930c12cc4e4b888311a56c8f99123642c498a516e5247d0c712243863b02aa8a992b5b427648ce092d5545397112627c9b9490d230463141324b28bd31429503)
(br 156
(k 8 25 0xcf0c526c2249f1061e4918ef2444e87b1261ae3acb725a05d8f29a92b19e4747788e8d71d653c9d86f10e25c5b98e0f253c62859284f104f97618c4e85d276234378931d61ec968c50e43d4474a992312b3d43e8c51227886d13a4c4758a616e1d42089d10e284529310b74b4d10672746788d9060729a9030524b49185916e638a1126184122679e21d63c51f17616e3181891a5587791e14e2ec4d4cf13a26c8e87518a1b4b3034a6240c499832a6164308a114a1fca88b316e1e462a020bb26a4355f2e24ec23a999351d6559552ca56c4383c94a314314499ae648176958f52dc3985d9222344ed1f0d73bc6289d89887e1e449898a025aca39362b63152d14725a4c4224f55c42246897323e2be5d96d26248c819471511d51d07a96e2342cc9f0bb53c868d73024049691d144c1)
(k 9 35 0x13518a26a28e48cf10c23bc4691f21635c5287516e3c83c8a8a461ea8f8a526ebc8314f11642ed0d17919513647d491ea1d48798209d1e43acf10c22955520226a12234a62182a082944d48f95526e488595e4808c12066a4cc9312828e8304508bd1e467981082474d493118a9685d817a959355a4208650b61fcc49032464f8c723e3ac2888d0f642c498d7276214598b754478878a5a3c9012824c4710b70d2404a08ab14a524d1013a4fc7596321a21c9f10642c912ec468ef0bb10e4dc6b93b2921acbd16e2d2968c504dcc59852f25cc9d81d29eb488d4cc8595b0959eaa484118a246c49551236044751f15543c81842d1d4b4c1023ab4a6641caa88314e4fc7788e99e47c9d88da462464cceb292a888ea162345b90325a558a509b12b1361768e88eaf2525510bb46c33d2d11d2564b50b095a76629e21414ac8597728e104c08691a221cb290321e56caa93f26e47c52949404890919221e44993713130413b26c42d3f1de989472a6266a8848a4621c48c988a49823bc9d8ab16e75aba5a4545350910d2292988bb18a8d84ccd7434262aea1e1013044cd1b1264c51d206294c9)))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x2008c000000000000000000000000000, 0xd0030000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x402200c040000000000000000000000000, 0x80d00b0000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x1002000c400000000000000000000000000, 0x4d20b0000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, true), (135, false), (134, true), (102, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, false), (106, true), (136, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3.result
