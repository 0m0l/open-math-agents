import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 2 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2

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
    ClosedState 0 238 (0x1000000041014000000000000000000000000000, 0x100000b0028000101000000000000000000000) ∧
    ClosedState 0 238 (0x4040014000000000000000000000000000, 0x2100110b1028080000000000000000000000000) :=
  ⟨(br 129
(br 103
(br 176
(k 7 34 0x26a1355041dcd51671625746a9869189aaaa1aa9d8a3a2e04e879675274d48b9b528e24c2e88d2961d4bc98d2ca5f49e89528a24eaa88511635cae95141c544b34cc1b4a08922fa45caa8db2964eca88d553c135275275245048ba8612330a594a4824a66838919ea4d4b50f54b448d31)
(br 136
(k 5 13 0x14f50c5387b13e1aa9f9330a74bcac98d2da59496899)
(br 144
(k 8 26 0xb50b55046b97915d51c8b9552ec97989362634b895f2b613a30e58a6a5e44bd4b13551c938a5ada5ad1f2761792d53109d20ea48ac9532ba51c55858a6aa1813ac2a3e634b688d18654ca49892ba5345c57918556c9d94153c248be9472b65045a9312862d29a94a11758c4d54f35411728624cb5196839314cc4bca796d0d21e4c49592625242699d31a14a4e899aaa2aa2e8d511a0c21d49530a2b28f8d48ce9851c4a39691225c42ca6a7a85a95308d3d46a8b314d49d3d)
(k 9 29 0x43c14e9192712328c9782cab227628cc30b52ac30c392da1143487710e22c9d15929c8b89911a294a58fa09d2d49506d12a514b896d0a396a45c3d92f1649a96216a43c8b98e8388382749791e4fcb528a524b28d52aa9e8bb05a8bc9aa9e89396256cc98932fa544b28a52824ec9a9492cc5649e8588d509d3d43887a98611a59a4612449c59176524cb09a96a32c579411b65acbc94714e45ca88b31766b84d45895b41c9e8db1562ec658b350c0f69988b31632c5996b1764ec6d94b2a24f54f25a25e0754bc12a919622bcad87b04ca5eb589309928a598cb09922c5d8a2a66155264b51232445b4aab32bc89789510431c355230bb25e3549397713e1ec598932aa594b52662c89783e962254638da18952d4f12f14f0da0d65a9556a44e9ad2e25144a8a55645149189d2b21b4a78e214a07d4bcb515153c166528f225e1663c93a2ca5c5330cb25458832c2c45dd8553c4a8995642c52f1714ccbe9650b15ace08f52aa29e254d50e22ca6a01c94a5944ea5e52cd69891663544a97d0d2a482c43302c96253c632fa5dc5985d8ee1bc9a89aa5e25e2585792a14552c5d8b32e6918359262965ec7b0731161ed8313501f58516420b522ccb685d11a5144295513a1e42ec712960b2368588992541c4a55642f2a58711762f258ad60a51625152f09217c498a71660f6c18a78b5ab250c5d9c10e2524aa99b22c638599aa29a2e8f85152f28635c998cb16625e2c8adaba524969531234ed31))))
(br 93
(k 9 31 0x10630ca186b15a60c9d96113644d1714f23e99897a5a22e458b31370a126a22d1f1ea4c4958b30be43c9986a9e626c9f05889f2865248888b34c4d933186b284b4d53ac43c899960fa5186a8cb1a64381a4658eb0f68f93311f21c6190f146564a70539351064e87f11658c9692313e6d85391124628c908d356c4bc4ed1326e34c798979b6142919412221624388794a565510f313143c898349b612ea08eb11330c1c48d11129c44c4dd1728422687ab609d47d2f15a29e698048a71352c4ac911282a88a396a47844c6da6e226999412763d487887a624ac9a85549a93a5f42f89d94763c53c8b9164c4bc849a6619cbf87f0d32c6528ad4842d4898f514e2ca529311aa4455902847b1265ac46a2e8f88792d28c4448f9592cea89ae24248d3d07114f1bc228551625745fc524ae82ba2e2847722254c910d52ca4bc29c4188f1268f80691a2449885894228eae8d213a54c2085d2b2354229210db1a450831156148a3a8225e618a492123e9e89e8b127c484b311722c195512bc1632a2308a7294988d52c20ea34826a188a512e19c5e4710d21c94223445c6d31c18436cb515e4ac2262351715e284988ea11e2bd5528a4d44d55109721e4aca884195e588a09133d40ca97a7a0ad1ae515171ea5544f9231e65ac4387d1d62d51f16726e35c8994132c1161964790f2c44186595e30c598a31ae234309aa1ea514b292d0e21b4c716430c8b84d49135c30ca127a47c658c715616a23eb186d2a24f8c29a631a3e836c4cd171943a8551ae27c638310da1747a91a22e48c4ac1228f94e26c989334bc4bd110831664c445a260c45949f06daa28786d91335c5094a3425349a96d2625543484d2664f447cf548434c25c913545947a93d26a0a134c4392147cad8d71861a46a9512bc354ae83a84796a295a914213e30c6d08fa5e9a9212c449)
(br 143
(k 8 21 0x132179122658c729d234d4539311ea5544b8a521c34cd518353cb285987b04f9665ecd345c29c599171162c4930cb29656c30e65a461834d54f132a38918cb10624c6a94720e1aa594c72ac2e2294295350b24844a87b29c898874bc142484a727a5442bccb16624432d3513522c2cc8b9aa2ac979d61551232545653528a354cb1262949789922e798afa6605598e45caf03f98e43cd597d2fe9185794e0ea79855a7e2744596a11652ca50de174a489524222c898772cc4b88b95e56c959511962a21324ea6a18e4993d35c2f2659872d645cad)
(k 9 43 0x5395e274cf9572be5ac3a93548c9989f12153caa9412ca14e23cac95b29e4d4579ea5249693128627a9593f14d26653caa96507551d370af5442bc4ccb143c1594f4a49432aa27ca793349c9a9652a21bcdb0b127a79899a2614e888889ae2462429e951226599964bc4c9171261352464fc95a0e5446d94b29218b5c4d69832d6524c296930e5cc4b89b2ae534a994b26627c5093f2565553d1ea1fc12b48d4526a594aa853a660ee7a9494bc1628392b0938a741d614d4be9712ba54432885316594bc96d28e26c568f52ce524a5841ca715a979231b65153343c27a4aca394149ca893b53c15a918851ea36ca595529225c9987f29e4fd5b1661ea25e87a6224e9680f225c41ca7274af87f26222d331666944698527a2c52109e8b1142838972624b4598a724c09d48427d072629998528a5949689592d2a24993d35c55493a2215513b2b49f1362cc4b93125a49c3b87f1424fc9788711e20e5898522289827c3fa262c4508af30a5144cd3529e5251730c41c2548510f3d4c7053c8b94b0f656c31cd712e2bc79a6e25e9893f2a222c4894e2749689b15649c8890f2264ac838ad1625286acc385084d4959132749f0fe2cc3ba6621c5e56309d25e9e89ea7e25e13d2c5070d23ac498f526243c8b95e1334848b9ae31cc309b1242bca72d435c484518a52ca4eca89231212bca38ab2924b48893a24258835d3b2222ad1325e3ac69889a2e31cd5))))
(br 131
(br 99
(k 7 23 0xce558a59422bc4a956484cd883116918698f61a6bd8a1ab62fca9845cd34ac47cb527615651824647ca70fe24ca089f0f6528919424ac9d8ea2b64ecc31360938ea0ea4952323e6792b2a22849f8792f266824ca704d564a895b12e2ac5a93527650ceb14b19a65829c61a464acaf8b729632c48d530d6564a494d2ae594758970fe9e913)
(k 9 29 0x1ec17e8f87710a3d45188f0691629088714244c9524618d2547b2461cc3c8a322654cb098f24a589491ea134bc9652dc5589793511a624ae95312656c92913242534a09234ac52410e5252124c45d2519a49ac62dc1ba2e68cc38a2a4a17ca797708d09662d332b62ad1f05897ea989aa460bf10e6692129a5052b2264582dca395325551048ca72545895129e4943d89b2bc2a29a93a1514ccc315d21e11624a4d44d4918f559d47135555210b1124a89490a88952c49a95d2422ac53a5659412b48ca593f2424aa3e2ba4aca7a760e40ab1469a9214cc1569a899a424944393f30c29ccd15e2fc484ad17913b51c99927059484544a113b47cb127ccb16a16234c9f4cc58a2e57c4787f29a6695315e2ac254931254fc4fccb28656c5f8184a72aa26a26aa38690ea588a519a5252115349c49d3b13b4bc4fd1315322e958999355444ec9984ccbf4bc8b86694e8f9d615e1262748b12305897e5dca785b94e2bc4da2e0f6ad8459865742754934c22c6d13313322c9f09532c30d0f08f89532d270459a62542546b11e5247a91f09552c498254d313a5b88f8f5126a185897e12532c3f8da1624f85255b2d52105ba3e24ca48390e22fca50b516252c9792314a1ea2bc2c52348422cd30f526424e4fa1e524a316524219648c9d162072b09792925599e057b1e47c3b97918623c4e8b548ca385799e534aa8eb16e12a7a8bf2ae564b294927e9e88b8cf0d32262644b869a2e30c4686995a4ac67a6619e4881864ea66184a187f0ce2dc698a121e44c3c92b24a518a515e1a644c8f92f15e30cbf0c312733cb50a1a2e26a4ac5591714a2d45f90f11747d331172569d95109d196679164f4d7))
(br 135
(k 9 25 0x1514ac23e3d49b93133c45d2b4ccad88ba8619e9f84f92b4ec66867a5e0cf4d4952d23345651133e60c469271865744d94b16254ca693727c29c5d97b2e652ca78af1162746194345c979312b67981862749d8b722cd717613e679461968982d4458cf2ec5189f29e4948b9472f22dc3a8a70ce19e618cd0f219e9f8af12a32cc702ed5d4c4509112ae2dc8f8ad2a63d44793322645c65a4628e2ca9da2622c4294f12a9994526a1354cca31331ae5a8a50b12565f8af0898a39e614748ccb0bf45cb11ae9282fcb128e44497ab612a494a295b2ca59cbc8a516e2fd490af12632c4e91727e284518d72222225ba6e07713f44cad9352aa26ca792b2c4cd18e12f1655c42d5231234951305a8c311689b0a4d455d4f14f524889170a895b22e4449788d10e1242c9ae27d2b05d11e2b48b871122444bf092ab6142a895e16a23c6b8a8a5e514ad8999e62a292a6e5d866957226a383ba464bc495330af2ae3a93b15155432c9294224a619621629a86510a08a528950c32742764fa562ca6b8c71e40a1544bb28a3cc919ad08a1b451d2527e17e4aa625cd3730657ca888328e28c9785916255c5794d16749c358b9ab664ca985fa6a16a9893b0b148c4cccb33cdb)
(br 137
(br 93
(br 44
(k 8 26 0x24a12528410c919850fe1c4b531c5685517e2443e897a661714bd2b4bc5693127648c958a31421425b8d50ce2349287d0bf2a24f8ee0ce2dcc314f4b449436cb535c2de6b96624635c8b07598e658282979b62846b9a616a79836c4f8ee53c9788f17e24c594f318e3ac4ccd701553358cbc8b31a6c786b92522c15a998d544496a2e29e16227d250ca4ccb993d05992e1c49795a21c5f89306535c7a84f9aa1ae5a8cb0c722275a3e15723e24cb11e633425c8d1b63d456cb518e35d21)
(k 9 28 0x14c3f9330888fe4f8d993a8b92d28e3544789b45c4e8b5142594691371b4a992b1564f4a895b16631c4442fc25ca78d28b8594692dc30e3498e6cc45c998fe4b41855114f4f45585fab66d8bc8554db0bf56ca99511aaae92b25a4c445c959851a609b8ea0eaaa51c3288d16a3483398e9782dc9d1e62aa6684e8da2341fca516a2b4598a118e8f8a3879872658ad82c6ae87297834a2e1aa8f834a5a2b69083f9667586391f12512f295170a51442a9551aa1665a93113b25a54c97911282534aa8b52ba544db1171a445c8b11a14a0aa189426b82a87a93a13a5886994a4c4508285172424ac5f8f50ca5546a9310e23485098e5440db0e49d15a35434ca518e234e08291846748f96a0c8478d529e2d43e85aac232cae8830b708258822e47d852423549d24a3d45a8750e41d4cd18e1ae528528d71863cc1886d0aa27c658d311e22c3e8e214a28c4e88f16e5688d11436c45c59aba34223eda8b108d5941c55d1550da5089e95d1542d4f558c45c8b0c732c1b49e8b1a426b8368a51222c6908b1117585850db13e23e668b72b635c468691aa2c4d30750c71b45a8f530a47d5103091a0d71c4ad0fa54445cb11144903a86d2842ba698eb0b12f228466a4a4b4b6a2e1425992b0a135c06935d61194574a503116214a929111841a431ca515a22858ca529648ca991129e27432a4211f1623cd251251a4a692d2224bd8507518e1548f87d17e4ac229851aee08f516135571))
(br 88
(k 8 26 0x9d92104f8a399a1d427d1f34c1649516a06707734d331164fc969b61a66a88711e3cca9a2e1b635527019ca134c22eaaa3e5a44bd3d2a64849688fb0a12147ca395127a56c9b92325e1ccc28ee0a134ca517922c9d9552ae2851f2b623e9187b2a24cca993d2829284a8b314b4fc459aa266938b511726c5182992711626c519532423349e9d624c22c8f9171b656c4a9e65b861829e8b96e5bc1e4b310e6142492b34c4792327a49c968f32b654466ac2059a4e5b8a3a6e4cc34d3b2ba4ac6d99612a2cc1b69f85ec772b626c5996112a4dc8faa24b849a6613336c670b358ca58b1a4e22c5541dcb484b27a56d1f34c4f4505614b4504eb04854151c6194d2a649c3c8db32cbf)
(k 9 28 0x1a64ecb582fcd30bf31c4b8a13365ec6a8638d64ed1708b9711425e4a39a64e88bace22e6683f96a4bc918282ab96f22247cb596526e6b86984a89f274ae89b12630d1709d1869394f25e9989795325625e4eab617e13a1fc9f22e59cf30c284fa9e2544c95909792531cab07f0b325cad47c5182696a56c2ccbf3ac2fca38c729a1569194111f4bc47c5a9ae30cae9535441172fc5a89b12a2a29b8ab11a2cc931ea49c9d8504d7276658cd1a64bc9294f36c22e5f8cb1262740792fd1711a59c5094f28e4ec698cb25e6d9271463cc638c31d45949d8d724656434c1344e9161ec2c84e966296668329e615a2cc3b8a11263cc3d8d61a69da2e5ac4fcb508b8951ea2842c97724a698932b64849d96b25c5ed2f08b9a64fc7997e07f17e20d170da5ac598ab354445270d50d64bc558f529e638a79964ec4caaa5dc6d94732e23e5a8aa96d35436d6113613aa792f19a22e5f86ba9a30cb286d8b089f17e47cbe86988f93aa59572b28bae22d636ccb0d51b632c4a92119a36822e698b51b63f8b2495332ba3aca996e0d32fc2428884d9270ee6d86aa9a1e66596e1267595313f2424cc6989991654c24d8719613a61899ad66b9250c348c48c4a84e86994f2665ad1f4449286baa65984ea5624248cb598e5753d)))
(br 147
(k 7 25 0x8b96128e538ea1848b0b51fc9f3cca4899a5629e2d58716e35c57a3e1e6b195324a1e651c9693f2b2a18a79624ec35c9d92b1d64b46594936c12a8fab61332f2584c28d52ca2c4a39e636c9d0bf19a4b4b996f2a6678f52624dc9193d)
(br 139
(br 143
(k 9 24 0x27c27c459850953344b47f05b25c174931631dc438b1b2e08d2c52b2cc22cb191e1d45a8468cd266284cc8932461c4bb0b31a622c499592bc698932b22344f94a28a6687110e2543f8a10931aa5984985e0ea9592d052a425792f1470d66245094f12e5d98e2661664ccd6a965ac578b2a76354cf859a562842ecb50b52ca2ccc70d51dc438b289d1769785dcb317651cc4ab26b83b8468bb35c4386ba5e2743a88f1622bc4b86693e1624a833525122444528650c225e6b88d0ea4c86b96a48cad0bb1162545992b0931842947f16a354bf0589661a65b92f13a4cc334bb08f21c2343a8d32222dc4181263395710e5d87f12e3b89d2664f8698b7166578ac8f60b13352b0bb162538aa8690b25243c8991425cc958950c26a897825e3b87f2ec998d327e124a50f21a4428529324ac2c86d05d8ee6a86ac209432ecb58bc9664acb11491631d4952fc2dc22c5d93315e4f92b1aa2544e96a2662fc508d335cf30931665cccf)
(k 9 29 0x1432764fccf94b09f2429985392a0bb28a9997e4bcac89993a246162a19690af514615590af2766bcb79ab2d2a78b1aae176b682ae58a6a5b4a394b2862d42fc3f9432feaa95925e5149da661712ce2546b95d26663cb694f51d790d32749691107b186234c293b24a624c694f28a4bd4936c4cc186a494e1165793f17755c5d89d25a444f30c2a863cc34cbf0f2354668f313e1fd330479b6284889972c25d92d0d527417f285332a627cb49621b65793f29614b0a65ecb59732ba50c4e97f36c698af2a61fd851631b61b60ce2c87f13a2ecc5a662a6c293f15e3b85fcdb31c2bc638579a65145986d115371432a6b886bcd30b69b6a388f1662bc4589d18626652c698870ee22cd727e31c49499a86a486ba6a1b69d8274db13e564524f355497aca24a2c60a52fc2cc9b25a2ec9f842a862c4638af4dcc689289528a564c58af13a6244694b162a3831d4b5bc4cc2d56518e22c3c8af27e2c496899ac652cabac20af29c5987710635c5f8b114c5bcaba460b55cc6b96112e9d859a9e6d8c333c2fe9b89f18624c588af87f28a554a492b10622c4f8889860de5da664bc25a5394953c9f85d8c31e655c5b8931625789b8932b252cc71112ae27c5b96528a4eca496623ceb))
(k 8 29 0x4f4ada5e2bc29275aba5e4a592d30e30c4acd515a564b689929e9e94e029d232b254cb596d2c63cca592d2ae554a79d69ea8618e6993b1662dc6b9651ea4dc3cc9a82ec9f1d60b527cb30fa6685d95629427e2ec5794b0ee22cb509f53c658ab25e5f854449ad64eca78b58fe6386382c97e4c8658bf2b42ecd51352dc0a14f44c8cd0abad6b98bf15a06931cb5045a8e2cd3f0bf4d4485772b2196a78f33ac5b92f16748c1d49ea5661ca70bf35c27e132638b725e484568d7176bc9a68f8639372863d4458992ca24c6b93f36c2cc4acbf2f252415a758972b255859a7609f3acbb2ba2dc574759354846195325e48c9b84ac918cd1a622c3c96d1322b49a94e6d9471ea998959330cb4d4968a516a36c4c8c32464e8cf))))))),
(br 128
(br 104
(br 121
(k 9 31 0x4d43288991225a4c8751a62c46f25a28c594b71265e4c485d12e2825a51330a54c649590429523246da5e6544bd5509919a228aa8aa25e5542aa462265845b9672b2544499555d43347515735448c978930f22243a92b1929a8498595412ae54c2a54d06f4bc852fa312c084c88a654ba8b10b1354ac855a4628a2a8b28ea282aa895a6a126648328852a296a6e5f81e44992d26a32427e96952334658b712e46cbf08d19624d571b640c458c31624ed4709b94724646cbf11b25cce95910b6042fc9f2b6534b39432061a69d8cb23c2e2979452ba52c5996728625eab875a564ec3489711628a698cb2065389d022a8a14e234488c32b2324514992a25f4698932fc274ab1532cc1122155927c8988988910229ca88d31322365f96e5d419213eac93f2745485d0a92fc5b88b1a69a828a4d43c95222cad8cb59c49854a2604f97ea287930a174bead24b4439712a221627c2bab225a4c8548a72e2264c909930c2ea9f8971134d4bd9453324ac5151b2464b49d9712a221cac96e17e698448c91964e8ca13a13e29cbe85d2aa0baba9232761b4bb0bf34c898851662dc550d09524bc5d95910230c9d8b332a668258b72c41e44c8c912f2747508729a6aa3e2ca55c4d541296234648c3162334324bb2d226a978d506da5e4286682288d2e224c5b97b1a616e9fa3e5ac59d4b0aa2b247d57032ab29a8b488d2964dcc914b286c0a8a1662a434cbf1862dc668855cc5142be9aa7e52ccb15b1a69192b15746d17)
(br 117
(k 9 38 0x13f5142297135a714ea9c929e5ac9f9bd3620f2a898d2fa174da95519a8fa761548a9b914d5e43a91311f28e544308771262ac898db1462ec2a28f89395729653ca8a7628c4988f95615e918afa26ac844c58a3e54844d7945423e4894330d352a62469591b08f8af28e8a8a92b2544a9975624545990c342cb4834a5a50423e4c8790fe2ec0599328f8610b226d351592c46d8ea28c5445d11f4dc6686d12722423e4f8872265043d9372aa534369521525788d10a66450447cab8b128e23e8a88d15955445599196d98891592ac4552733a0c2b8a461155051b0af09f2a52b0a0952544669950aa1948d98116224626e4c87f2e25b4b0a2a564a996b11f32c8992b2ea59493b12156b4848c8542c5052d2fc1e4538454ab0ab2fc3d89f0b342c4b45d0122824d5590931664382461b8da1d43c83e0331e43ab2a09729d2710b2262482751510a535892640f2ac9231560c4c08bb0c2a596914114329623e5f9134d48588f85349948c851261234549aafa2564d5452a4454cd11f30cc7)
(br 109
(k 9 37 0x28214145415ea2a365d42495519a1d44293b3121652bd692969784284dd99504a187910a1d4d498958cb49472da07748c8aaae604af19d2fc5a4d309924ca5855d2f0be335451371691474dc49a8a1d4baa362aa658b19452829da2e246b095d02fc64af2624c0a36a6846c91a2e4bc5f8cb2a65a4a696e065a2e244518550d255c45cc9514429532766e4d498929a1d4ae9234ac2ca52d2f29e51c3c8bf3020af5142b6a2aca624d69852ea6a4668b72fa55d372ba1d4a6ab20b11322754144c2dc4895913a40d5105c4994bc4e9952a64ec919550aa5a52d1572862ae5d9151576e4aa9630acaae58d2335215e564d496353c5153b0af51c4549da6e15ebc830a9654ca88ab9512dc958a325a9a85f93e15922e9b896a5e8588b92f0b11032c65798310e27ca98d331245d3712d30c224a30a32dc2bcbf0ea15e16545d3b28e54c2752d25e244bca6a25a8985152f1762245194b0aa4ecaea3654413a9a8af1962ec8992f25656ca3a462d22dc4bd592a26249190a16e2a228a648a3a464ec38885312164b0869151224c0838ad2578d30c92ec668c493b28a588914550f)
(k 9 35 0xc709aa4624c668972ba55c44ca5a2e2bc4288d011454c652ec3c88793a13c2dc972969a893216534428b291a57559092226348aab32699890852a4226334a90f2354a890f4ac42d1b24e4bc4ec349414546049f9414b4031d2b25a5f4409512b2b29962750b26e49c578b722e1142a91b165614ca8d50555548a92f21eb481229a8a319a234cc95d28e31c9392f29aac9862642748a86911628c16d51d5b256724c6a9e2d28da8229eba879099126a685989355c2d297a961694bd1f2ba1654ad5103552f58c3a9812da85826541564c7029c85126274c70aa2acca8b34b410ea099a08d92b2bc8aa5e4b49111a2c447c9699612b504a78ab1aa24c588af186234a99512ec2ca638505692c2575150ea354409511325644888d16254caba8615e564baa7e0c34bc8988d1622cca88bb2a65f4ac8811264b85353f286504969a60c748ca1854a5a8785450f25a9d858c0ba46d7716658ca6a5e6044bca312609d53559296147505131513544bc959652d23c98e14d31c4ac991aa2cc3a94f42c454918a330242cba99a2044bca8a5a2344890f16254c9da6e2c25a52740c2aa2aa23614e2cc4d96d0ea5c48989d4bd152161e49598e282ae897a3e584ac854a9a4fc554cb40c4f88d17e49c968b722e43c9a9920a38b48274453241565488f0f2328a30a921413a548b30da4c8554bc66a06045224b28a9654c710228e498b113e54c8b89ba7623425e2aa2bd590926850323627c6399506511aa08aca9a1a44bd6922e61832a6a2fc5b88b97915630c5b84925a49ca994d28e504648a932d45))))
(br 139
(br 154
(k 9 31 0x32c1629fab20cb4fce93026ac5d95f3252718e659810fe29cad8bb18658c4d94f22a4bc5f84497325e53c4d8bf18124d4b1a6296a4889a3e2c2579ae276a289fa8655c2c45654319625c9388725e354529791323245f8a912752d0f14b0cb43c7495748c3245492328a50c4b95721e5246125625e2c431c970d20a795e25c8ab2a1964e81e4af324b293b2921a85294218ec084e8588bf0d4508af34c604224649b14ecca8af055284bb0654af186648951ae2fc1a4c71a61d225ca101ed572bcbb2ca5249d8c083599f2ec8794711325ca512c2ec34cc7166a5813a6394e2ec599732ca1492ed3b1a63a46115b15b55cc088312622c4b8b9a762c410e578b132c2c4c30832dc454d70e92fc5e4ab9a644c0bf2bd572ea2644559f1621ac61a462765945f92b25e878ee6d8618598e931c4f9272c260453857af21dc19cbb04ea4625c3cab2192409490c92245249105d9669d8166509864a89389d2c4176918af186524bf1ae3542fc0ce1f9662c44f87b11656c499432e63244793b1ae25ca495218e4ac5d94b09d324508a90a93a422a54971282514a18bb2b258858986659ce15223e64889943186604cb2e6152ab92b064ac26044a86d9452fcb18c305497e5d8548c9186a792b1aa1a89f932224155490c317613a2ec351364ac4494970425658c3513f194618bb11226c256bfa8ad582841f34ca5811e5785051511ed59921929f97f0c92dcb28548af32c564b389311e224be99316e2843d9652f61525f8598bf2926d9130d65d86489d52c2bc4e9ae192284c30af16e2cc44cbb0f6594619162966a84e8c3142698961ce2fc449490f22543485d95235c9f8d51a63081b8b38a2a5e284aa89b29e32cbd86aad656cbb14525c89897897a2635c4a8bf1423553f15934c67c4b9796046185794f2ea22cb597b28e15e515bd27e2ae4bcb28c35642bc649b62544f85112e34d151dcf3)
(br 160
(k 9 31 0xb29b61a642c46d69594d494f21659cac8bb96357458d5b3126d8594db1a69d84ecdb21658c950ae9b6aa88da7e54c2ca508a544c31ce70a119a34c4e8c927e79858d690bb5dc4a99327654ce49bd52416e142668b31322a46baba19a2a46ba361525889d0db294648e75cd3708f52c5955714932c0c2112b99693522645f9651226d8c31e654c08a6d8bf2149f94b14255c6595929e39d150d31e66a8294b32c63541d4b38a7a76c797313e2642bcc70bb2dc524c91451cc898648bb2b229c4195516e59c5f94917353cc390b1652c69d8a7af644c1425d98715b2bcb2915236ab8b1ada2362cd4b19332e2fd4536c5cca5a862761b6ad853cdb2b256d4b2ce50c859131aa2fca49861971863553b39c14946ca294b21659a7e2ae2ae66836d1526e5244f8e72ec59cabade1764285792a30cb68a78db51429ca7a9635c1b66e4af2b24dcbf0cd1ae2fca2a7e2ca5148a95b13630c54a36354f34bc5156101954513a1a4549ce44c5b947057b2a6d8f30af34c514891992642d2a2aba634be9731696a436c739d24ec39c3345f8b1122574db1d252c15d2245bad232c6197622c798509a6b29890594bb0c2244589b652c598cd0b734c5485299231c594cb31210a74a362d23ccd54ac2fc59cf310a4ec659590bf2c4554e9195334554c315544c3ccc59a60224bb37a574588b32c226c5f8951a63a55719631d5536c3285d85d9ce2fc6596f054aae17e5d8c31375bc55d8f27632a7382a55732c5cd3f2bc12cc71a68a8548ad866a9e5dd1531e27450cbb1862849d88518e34c7496d1968d8638cb1b6564668bb2a627469a961761225796d14216755ce71d2528738d335523)
(br 164
(k 9 26 0xa50cd0f342d1f18e2ec0d7694d49592aa9d99609d47c509a62765a4d49732ba26c668f31864a847d9719a3cca7a8a14a6d873a860d34ecd50ae8d54ed470c72aa42c54c7712e2bc34d1b1322a4528598b726c2dccd09b50c2a6668d72165d85151b2fc46cc90ac90b2d2334a7a8a6b42357d07512a53cb995910a3355d10b1635dd7516e2c630e8db1216f5148d90f1ae25c598b72e631c34863b0e14269852932b29b61a62ccd50a98bb17e2e659a162e64e8af39d6528a2942f87512a0eeb39550ce284ac823e2494b142598a517654c6499a1af594a996e16e23e5dade13e25c550bb39c1ec10cbb13619c4a93f142b185f94e19229c5b96336c46cd70970a127c4695334c25cd53cd3706d8bb29e8d8bf12e30c214c72aa32e27c5394f2e62fd0b2b60a71766197330e13b35cb352c5bc9d8c330631cac95530e56caf0c305bae64dc5f8a51066d8a717687852cb355c14ab2a7e37a2bce711b0bb2fca79590fe3344b9872ae5555306d8bb30d431892ca14a308648a72344a8294292844c8bf877564248528a12b248817637b1e324528b31ae55ca93cc54c7984893255c9d8e714230c5b9aa978234b2b4a21ea2ac218e166648911732965845f99608d42c8d88335a2cc739752a442c950755f4a184bc4a93a5d4438bf12e31c739861452eae288d2fad285cd5512a514448c72841aea28bf29e4bca393f14f714a19632e66b4c694a052a5e6b94f2c62165f88728630d651471964ecd50cb43c4ec7494729e50c6195e33527)
(br 162
(br 172
(k 7 22 0x9d8a5a861e67389d8e759c598c705da7613b4bc176cbaca15ebb9b617736cc714342c4ece71e69b8594a51922bcbf0af25e22ca99852762b673a7e55c659a697ac64fcd397f2de57c579972b655c5b84fd5554ca5897a7609d324e70d331c274638d730c17e9f99650d1f2c21662dcbf96711630c5d8439922bc32cc70c350c2ec8917e33527)
(br 157
(k 4 6 0x52d7119a1ae878890aaae26d961)
(br 184
(k 7 22 0xaf2ea61caf9632a634c658b31e629e5796325e2ed2b2aa095b82c8acab48c096542cab82bd6947c0c25d8b38f3126579752ca0c94acc70c932c256638971e68f90b39c43c25e53cc095e14ab2943216b4a360c91e630cae9ce46c1e4959b642c5555710a604b28508c717e8f851c7932c69b320e727452af21ce192579ae2c42166384559912e324791862f2309320a10f242c6b86d10212b1e48d3245886913234c59)
(k 9 28 0x2949b85d9e65845791b3720a44495250ce492b03292b1021744594a49c29442c408cb39c174f30a50b41ad1b12f2bca9029b2e4ac71186196348d30699122a4579420cb2a46d93ab4839d79714102148922863cc2e8959421631165e45d39c2fd270e758415e528a932cc92ba181274668738852945888a0959e650c4ac9b90f2bcab8638f264c388d727eb492615e8f83097619ad0872d2b64431c5908b6049394a30c4ac6d8bf122658e71a61243482ecd70f34dc408930f32cc2ec9b11b65c46cb721e17e49ce7286216638939960b7574359474aca936c4798312e6ecc886d98e6e48d8b72ea59c58d2f27e2cc6591f01a49c618e7052454a105dcdb4dc5d8e719650c9392b11258839d79585650229150cd36d65176738b32c656c618951ae5d46991b21636d610e750ce4887a8e15e8f8c38af2ea9f95307921697887b2223e4dcb38cb24e2842fcc9286aa89b89b9ce1a44a9790671966d9653225546995306923650c4aa4e47d8106d9571062c4ba8d32ca54c4ab024486d8e71e632c8f8d312a4bd5f18f0d32aa5bca78a121e5ad772c619f5dc9b8f32d68d95f2a62a68f83c8d309b9426d8a912a50cb191b42c6b869d370b76756515b23654cb0885952c885fa4e25617e6588f34e56c9b86932230c7994339c3348da7e0152544e9271b659454aea11f3cc35d1b12e49c9f90f0db31ca19532d61ae30ce72161b650a5eb4b2a1673cc458b70b7126578c924e15e324e718627499))))
(k 7 29 0x614e94ecb79231665e5370449b664b0230ab38bf2b25cc4ed4f18647c48cc72ae3cc2cc5ecad9e69f89199618136c659ae1b623eaca8627647d4b0db2ca30cc396f27652d470dea7639cab93f17e2ce7998915231d2f0a126e55c6596516523ea19475a45cc13b32cb335c5d94f0a948d2708d24e35c32d3f5843246b9792b254cba96f2d23cc36c9d8d32eaa594733258571)))))
(br 97
(br 100
(br 80
(k 9 26 0x1d20294d5030a28da2343149c8f82d23651c4694d25e575490dab022e991312206a0818b2a3324d58504e8628588f9e629ee4814120c6d4d41907721e302298b8a066548d92717364449d7d31225ab68b98b8a064b4b699131246c79aea57407d6048f8f30629a8af28e50c8d93b25e504ae879aca42d490c720649ce289ab2a5b48d89d2ba959c91d45cc14e25646d4d5144190b2262ea2dd2d23e49cbe8a390b65428ecab0a28a658aa25e5056511f3cd6919a10b085a4e47d6913548c40c518a590b53c1918136c3029692744c6588f9e650425ab4b0a2aaaa12f14166443d8139c9394523644c23e4bc311136050312732c0baa29652aa32cca95d5a43026644c9434d497a568a81f48a8aa302334b38db02a8ee27446a5ecc88a9d2302454a38c721e4bcb694f2fae488a9271b643c5345151530a6b4b2a5e4b56902ea5ac48921022ec2688d0c7206174ae84d0a2554a482506223c3790b1b62cc7513e3349b)
(k 9 28 0x1631b653808a979272462495e22c358930e726c555490ea28c23c339552e622c5f847a922364d8712be20c228458ca2cc6109da8a194b29150d60043089b0820aa5187512f09b28d490551a42514512f1b62a9130d61842fca31661d4918621e62ec2ec970ea42c358611450c2518b32463680da3aa3657453d1528642c8986132a5549188b12f4ed410e712f0ea35c8316e42c5389f12f40c0a70a54b0ce2dc979691a42bc4b48a94e6d83288f14423d1314629e4081d85329c268521b42a8bb12644c9d91f0121144186d8ca2ac610e704388f1467391b08142d4f13e12f14c3d87332e27c4ba0610b35c268932b650c8d90f14f23cdb0831b62ac5114f44c35c328d61a8798a716125a358b70408a65184091b21e6d855a260e839cbb1042ec0d22bd0318e39ca722642c4589f16e36d2b0f31ae48c4588123642c6d857ac249ca08e714620ccb0d71462343a86f29e4bc4b8c715e2ec5bae60c21468a90f09e25c2488329a0a31d44688222a53818503116328102519692364ad1513436c235031021342088b23644c4512f0ca43cbb1564d93a0db049c2f53c2a8652ec9593b13e10e6586d8d29a86384da163cc7394123e18c958ea25e2984acc0a6a654a985312f5d46b0a21044bcb70439b60926ba260c20c26b9560a71d48dad214e4684faca2cc7d06d93a46c968a32aa40ca285d08d8fe5743985d22a21c4d8a724e50ca28650f42bc9390f10e4b412c6b0ba15e6d833a2a22c6649d0aca5e5b853a962b259496b121668988d97e249791351e640d49141049c8597e16c639464ac87853c6721e1245f93607c8f89192729242c8993b12647c8187310c28d1b0a325c4188f1d4a6945103114174798e730a2fc0f92b28a10c8a88d10647cba8730fe5382295606729c651792e6104a494f1464e8c24c8cd))
(br 116
(k 9 42 0x4a893a2a4bc514a8a5619d3512a1d4af8af0be2cc478a72ba554b494928e4bca594112e28c4d8498cd23e1743e9670930a32bc0f4ab31c49c4993e23ca78971630e723e2a95515e5d89d92f1d42d21dd2f1564ec738b3069614a709798e4da06176a185192709b4bd1319623e2bca796909628c8188712e54c5b9d65081768f8b30ce5fca195520652c4d89d89d94650ca096d2aa62d4f25a1ce50455a8e08f10e2cc959ce4895f19a32c31ceb0a74bc23d532843ad270c719a5043e89b0da1fc458e71a4284b7226918488eb16447c979132ea49c3388b1844ec8989a8af29251449b261ec5b94b2864b49596908254cd308a9271154bca996540c9d87f19647c75a360da01d8629a8fa25c8f88f1812bc388a18a79d615e9582c94e10ca589b28248c9504514e2481dca30da22ca095f0924ac9791f1d43ac4b8bb2dc40cd323644cb101d45187b28a22d4f29a24c4394227c2295b12a44cb084113650c9d9152562dc31d1b1d6184489b609392f53c4d8cd0ce53a1628a3280819150ae44cba8db154bb0dab489394614e698cd2848d88b0fe0924f8910c24085794d123554ae8972360a339d270ca184a4941234146a88c721622c3e8610898b35448588b0c2368450ca244990e712d12d4d4a09d65f8d7)
(br 88
(k 8 25 0x1741fc20c758e72062cc5388d8ee26c490eb0f47528a13a1b41488a09a518738e21f4564504af13a39c91075a6207a14e26426a759311d45f88f9a62487d06d0c45754129a181235453ac5789784658cb68cd11f34ca68712620342683d0fa22ab2077234910494ac5904509592d6649d84d04249c2c9312641881e89909a3344e871514244296e419939c2d90b2964ec8f8ea2842685d029244a6b5212248c9897529a03a93223c2e8322743882106217e12e3a86a0a5352c226c12af21222640a8720e60ae8eb1ce40c538761222b9130eb23d59181624590754acb087713646c4e92a14605fa6a5b47991b31242cae88aa821647511a49ca285b92acc94d6c424469)
(br 76
(k 8 25 0x31c3d1d408a0db12d4f1ce5349593a5944388d0ee0f5511735145cc958c206d0af1ce36c36d2b5443493a13a9785d0c21dc1ea2a26c2740af1b473aa249c3f89f1d46b86128c031c5387b1d50310621c5b91f1e639c3e8590ae22c2e8936643d25408a94e2286d8ea44c2e88d0da22c75a9e1ac598a89354ac0823a95e1dc4d89216643c1b41b51f0b31844b81fc196646b9272928185195122c19ca709a95e5444094b11635cf3053a5e21c4686b14211a798926a82066b90b35429e6a94e2ac418b32561744d92223635cbf10314f24e22c2589f5648591e24e6b8246a7a4e1d66d94e1855148d226104a98a58912ac9d031c4f1b6538410ba44ca988d1d61b47d12f11320c2490f12e50c2e8931d636c57ae614e12c36caf0da54c4594b24e958538ee2542ac3d0a726c4bcbf0738a72744d8bf18465)
(k 9 31 0xa38b39453ccaa9031ce14721ca711f2bc4ac8d11536c8792705ccdb2dc8f94128a58c959432964c4a690311a39c40c8d8b717336c2748d2bc1ce4e95659410e579e69782ea6394e52c6d9132ca8581b69794e1270f31143990b142084a0a8a2d6a689b274274930ea0f32842ea2a13a4586d05393a988612542569790b30a1f4899651552828a9273343cc859aa19a1d4bf0a11652eaa7885ae62166a84897e1554bca387729a42cae8b98d73466b4c49a92c29391f29e14f4bca2aea13a5cd31047ca727461065142b28bf0af354690978cd46cae9311ce25ea29430c279898a8212f1a46993b1d614b2745d8af0821dc3ad6725e938a31e609549cd5332332514b0872504988db17e5453504d8ea53c10ea795b23e50cb889b0822ac5b8db4d42dd550d75cc2e8bf4b450c43cb089b29ea584e8d71b642cb69690756243b84e92253479a5e25e1dc5d145234514a5a3e25e40c758f3216174c497d29a13a8f88d0755543b8db21c26c9799a574a084ea362fc1d49784d0ca144a88692d21845b8db1025048d98d216054208250da11446aca2166a892a487381bc8d90f22635ca48e72ca40d6914d244524bf0b29790b14935409d2964bd4f16e3cc418ab1961dc691362fccc8394d4a8846d691d642c738d550491af221e3a96317e39c7990b01bc7515e2fc4949c0697d012a485d2f2614ca9452ba53412f1035d49d53d4929a58ca296530a26ab08921944d845146654ae8772044bc390e23540d529d1f0aa22cae95326249c518b71024a84aa2a504898244668e716e4aa460db2748d2a25a559)))))
(br 83
(br 121
(k 9 34 0x14109b0d64b52f48ca894528e25ca497e50c458ba967054a9e25a5d93b18750cb3a5e0ee25e5ed4f27636cc597f292514a199f55c39c972ba2ea12e29e5d9871635552f08126c3585f9b657440c6d8af5fc5048b0bf5b425e57a765aca1a2a1122fc39d2f10636d4b0af11659d5f12312f50c508932ba6acb388b0a34ec48d8b10e1acb58bf29655cbfa8e6485d8578bb48c4f9511162748193b2864b531040c2b9764eca595139c4a8db4dc14d4bca294b2fcb58912c25045085493a22a6d93125a4dca8a5617e5589585792b4549685d2d652c9b8932c451c9197d2a44ad150d61d4ac8552a24d4e714a27c6d88b12b4b40a92bc359591b64b44f97e988931565244e8a120650c9d9d601e5874ad2f2f2554ac9312924dcb30739765b8518bb0d26a8648eb1768584b44b88910e1ac459832ba5244096b16e52cc90a0a76524b5887116224599524dcb090b10a254558d52626b89194112a5749a9312d2564a294b1aa2465f90b28640c8a8af2926982b92b11e514a189f282116af93b1b6524858d312e2bc8199617e2c4a189f26a48c2bca50a92ae40cbd90b5e44559527615eac895a5e2542a48b156284408b30c38c2843a566595e1ac409921d64b82a4eb2241dc548c95ac2bc6485f95221c5889f0c64ec40903116a7832c872744bc599ae17e6a84a9a626e4ecb7040ace19230ea495524627d2f16650c1129796715257864b220bf58c919432762746b2ea17e658d31aa29e5084bcc909210e4883b97e5d5592ed1f)
(br 117
(k 9 39 0xa38a09752aa4d4c59451374c43c97f2ce15d571574fc31ea0aee20c58d652922969698e2344389f0d598e4ad8315627e4b50b1621474ac57a9a224749b907e52cc296d27e214aa854ac2564b899d1376042bd412a24b439d350af19c20cc71560fe4fc7394b15651c9694a919492fc13f55cc0a4639cb707390a1543a89326a5245792d162274a30db0c748d43095ad21125f8919413a42c5352b2524d30e72cc2c49182b92b2fca28548915d45787498e2849694932c152a0858ca94aca48b1334604ae863a821acb696119139c658812964acb2891a6a0e7504a316624669969141564a2891a864c5150db14f1ce57d2315623ca3943106264598a929227c5793f21632d3b06da6a4ac29e14153c1948f15e9b8571414c4c598e18e9a92b2965ad231474b431d0b12b25ab497f14623431cab16632c5893b27e8184fc5f92d48c5596529214a418749621064f85496e2ec206a2965334a386694605748caf93128a5248187313e65832cb74ec14c859661329584eccd50d2714d29255ca594527e49c5943d88d1766256b0bf61c28e9a9124ac6254f12e20440c9f09197e31ca289f12b40ca58812926594309f34c2466394724c5993b16b29e654bc8ab3340ca6395130e48c698832922465f8919762cc9d96b1492969694342c1529198313e2045589511e2644b8a112650c4e8b339d1f)
(br 115
(k 9 39 0x11540c235230419ae48ca50d21e41550b0ea50c4989d94126e294958af2b2454358310925d88b12b234a3a0652c5f8528af25a1f440825e2a9062048913652cc58448ae4fc3c97548c1ec74a161d2498918097976aa8ba1d45503e0f42190f27e094458af0f25348926a514a305527c02917440a2a22a4687d26a42c969520969062165f9760f6438529d21e49fa3e6489191e0469525d95f21e27ca189310240c850a192f29a5bcaf94727e52c8f93b324234a925c4ec398770c64ac9189728624c478a3244136093194c92a4579320991522144990f2a255c52a465b82a42dd233244b97523e176ac88f1613a43a8a3132244859660299125d90f0c627c9f8b316e25c519aa0d52164ec358810aa2444590f48c4d90314a4a802eaea5d88b0a511a748871262a93f0892bc28cb32162468f92b324a88a91222144a879262508b104594a5585045552329a20648d352b22844489f10a124329492ec348991521e41769186926e27c3f95f29623c4c93f10a4381529a976234b0a2a0a90ca224c92bc3251f08728267cc393f0fe13c9d94713626457a5616e1122463b91f16e2946b8449d225c3589b0e91243292b10a5d86495e18d2f07725628d0b1562545993a1235d4878bb0baa9abc96b1234d40ad4302b4549d89d94b2862cc5f854a3e42c570a15742a53111f57c57c2c50f4ac4b491a8228652c9d90f524cb)
(br 129
(k 9 33 0x9f94b28651c55cbb26a4c4a691525624c5882b9311364ad230894dc49cab12b11226c31887126574a78ab11f2ecb59a61a64189912712b15549d231ae2249b89b1761eca194f12a574af0a7a3e66815e294cb2ba4d4a584b4cb2565888313221d2329e27c4996b2ca2ec6ba1e25a2bcae8b5a4e2545592316233495a7616651d4125e28229e2ec42881122264b089b4b4bf9432f225e0a350cb39950af5e43f92313e648952c28a88a99a25e988b12a25acae94b2ae2ac698cb36c5dc5aca78504c912b5c4528aa14153c4489b36c155791555252f0972ac4bc2ad2b13e5846b163296a6853cb4a5e554668cb12a5348a9612a2c48a7ab2256296b59594c453c53d452f25f435965137554625492a236aa695933e256989972c252d6712b2965ac699510be58cac89596b5a4c197f2865355713524c24c50ca08aa50a5a0845199319a1852f12d26cac8892c26d88aa6211e3594b14b4ac50ccb09787f4b56704981e3784b4db17c17759d2f2565581b97929ebf89588a9b61bcaf51c4d4969ae03f2acb589f30652c2984f28e12e3c8cd12a2d29589347c28c5d89b32e584a789343c2ac53cbb26e2cca19832ee68c6156b12d6a4359972c232c95a4e26eae897859c9bb760c2d182a90614f14d3111528cdb12628220c98af658420d270a55aca58b39560a34dc53ccaa5e4d825ea785f36c558572d64b4a592762c136bc93525a5b498897b1665c5d94b2d65849387e29a2cea093157453d0f0af2cc4bca69572a252c20d0f2ba51c43c931569584790f32c0e63b92b15e2244bd4f47d2312f1630dc95867d4b2aa08c6698b12a5151f03527c518b58e625a6b88f14d2ee58d7912d65cb085591f25e4b4a4a4e2565fd5d0cd13e48c9b42cc7)
(k 8 31 0xbf2462ca59a8a2bcac82fd275fc5b96d14c4995109fa8a8f89f85e0b3524771362d61b64e8a11622a52d0bf5342463c9451aa204348a113a2a53104f936a1813e93a169d99622428d3722a4d454432c61d3b48c2c53518e1d2a289b11f26aa18a1b2a5a4a4891a6217e2ccb297b28a524438af2762dc4d96326a5ac9894322a9b82252318e5a45f9452923355d143276968db34c052a5a9f9492fd411432469785e498a164ec9b96928230e96896a5e5745993522a49d4b06d891b121b6335670b2638d510e28c334bf1062c42149b93210a5486d9921125d90f15e2dc9d92729628a979354ac04eab257cba9832dc968af1b6698c717e23e4fca595125a4d4528cd2622645493748ca08c928e4bc93a9e0bb42c3a45052f15221c4a9972c24fc57ac60c72ac4f93f28251c9b94f15125a499152624d42949a976a58a316e2164b4d30cb26c6d89689f2ccd7)))))
(br 160
(br 115
(br 145
(k 8 34 0x2a53f2066c45089d026ca91553a4ac98e6c45882a2ec168c92da53459cc71464fc5bbaa2bc288bf0ba1543888b1122dadc8a10bf13a534418c90c4749591225282a84a13f294aa8c90d41242c59911455c2fd3f21403e5f86b1261b448845176324ac85f9462c442aba13f5545895d32ca88b683e9921ac5f8611229686517d06115e3acdc9512f222d550b32744888706d254348649122c4658aa8aa8c2748851d4a58d49991553a4a5830afa584a882a5995e45445fab20c2358549030526c4969510a55641b43f1621ac6f09f9575cccb0a94c53506485f95231c2a54b2b62443e9461acbb84da062c6284eb0459d626cb102f2cc1f45b8bf2f21dc4786f0f620c498c910e2ccab9961929d8264c92fa5744989516224442951196ac853cc717e5da2a11202097e2cc2c8a50891b4a3264588294892ec28ccb0bb1f44dc5f8620992fc610892dcd5)
(k 9 32 0x1fcbf16631d2f0fa54cb38a92c2524ab8972b68589b1d252c40d4329e1925793509b4bc2fc214a30fa79a5a26a1525292217e4a84d4a29674b49d0968bf13e2ccf32ba1524d47495911251c57a066b8578749669d831d2f019264a112f2c41925ccada5e59c6b897a8622c5f90b16252cbb057a5e2a44289112a63cbe88f13e24c6b8b11329b85f82bd2f40ca98caa5a524ac93b4c4584a38bf2926585990318e6a84fca5a5a758b7054a5a0910990c25497e22c5d87d59416717eca88b15e094a508a244a894b2ba214870b298e3246b081ae62dc5f95114a574e91422ce1c45b93a085176174a932c52cb109798e53c3598f12627cbf84c92f2bca985296652c5885d96318e5f8549e62dc176419960992d25f9d6a282742844e8b713e1b5692a2a286931a0c24497d2ba1f44289115452c2bcc90eb2fc658691d23a81d25497d332274a5a0609d2ec578b7196584b38bf324a8a6a28a2bcd69913525c4c498d38a1d4448b72fa4d4515512ba52c9f88b0af18e5f92a0bb1222bd033552b))
(br 107
(k 9 28 0x1529786517e5b45596129227c498a532a648b294542c4bc85a9610aaa82bc9d2166d85a4ca8a31b63a4a888b12656d2d2ec2ae649034d427e968f31b66589f9a62dc42d5303092d324b09b91d252444959306294498ab2622ec55d0b12a34c5ba761151031572dc65952565312ca2ec2a4a5192065a7e5299321656c698c70ca244da8852962ecb88c995b296b29514b4324b9a762da13f4b4b718e2ec9d91255418e9688a83b9b623c4a8991e64fc4f8c90f3215570ea27e9d83a9661562ecb705490a5fa5e1d22be5484fd2d594a995d2d25545dac28983ccc92762ec8595514a34cc48952621e65f8c753c0bf44c69a62226979532b64ec4d90b2922bca785f9929b84c8bb12632c1853109225c818af2926a84b4c71562dc9b8a30a540c9d8911a626e42c44d2f0b74ec4dd032a425e598ea2bc4fcbe93b25a1d4f30bf18e2eca98a532225a8586490b4bc458cb1033a42bc4c93f4ec0ee5f96ea285f84ca1698817642aca5845f84298e14a8186919620664864d654b4378ab9162ca32465a761324a93136c096a5e898bc9b65289792a1b65788999229e748a289a0af254690489b6818818af4fcb08a2842d032a5370e932d9509b90a4ecbe8c919640c32c8193a13a578578cb10a2fc488952766d96145428c5b8459761246589729e2bc254f33551b)
(br 99
(br 117
(k 8 21 0x15f5956513aa387b07d36c918918db1662ac6131e27eaa89fa9e2ba515030bf14f275150e913f5951b0a59523328aa6a14748c20d131662ecad97f2d253d5721628a22a899234c4a48498b71c92ac3164295144cab94920642c5f5230e92269a89195f12e23c9aace28a9895508f08f15553d1345440c44c748db4acab88f11326c40dcd292438aa973564236579572925fa6e1b62fc9a92b22c28a1428a8bf4dc4f8752aa5a448ca50a52469588b262564a499a28e40d2d)
(br 69
(k 3 5 0x4549195f23652444d2d)
(br 129
(k 9 28 0x3b8bb26a4c4b396528a454b48558b35cc3592b0af8fe4c48a95b1765bca7967286bb98f14f60c4acaca1627c46c1bcce95748c579b6051ade9194f15e5dca48691b64d8a7a2613212b11220c28c992bca790b2d6b3891ab2334c182bc8324c56cdb0cd1241b63b8a61b64d84e91e52c1a4cb1672b227c7d0891964ac21c59cab2aa53c7d09526c4b4a306f146298749260d24c89d07d52ca90b191b21c5589b21636c9a8b7a462be6584991e3088d9632ae574a8a26a3830e54a6e28c3b9911b63544f92d2da1d45284c9565241245983995613a58c348fe2da969af12d35e178a306b36c2ad670b186d8d615cab1465ec299573068988993eb98b184e8a944c2ac9b0ea1245a4acb9a27c284670aa524969121464b46d82996621c858de08d9155cc1fc9b4dc968472bc0ee13a3095627c3d87510e28c2a46b34662c2396f15e41ad261cbd9892e26449196d2ce5ac9a8c1b8228c4185787f6ac61c770830bc2b8b4a1614ac68a2ade2ce2754704752d2b037a2615613a5b4db28a28c1f44b11314c6a87b13eb989bb9a0924d82c6b3a8a9594925a14a10e4d9665d89596529a524c59552da4dcd58b4a5a28c655312b244d4304da364b4418b32da4786484b49f284a496508726c2ec6489d26a5b4aa98932a254a90ea0c24c8351aa1325786ac852aa51c264af0a23b82ed2d2362bca589928c3165d8db15e23ca553d2f)
(k 8 29 0xb28559372c620caf86f2b64d4a596f02ed570bfa36b283ba2a73495a261cc4aca34bc1425d91e2269694912b50c284cb17308d956a38a365c2ac95936256b08898a3932574b791529626ca492d25e32cb38490de1a44f97e03b96e5f4a695d32e584699512362fd5725a5bc65a4617e579b60ab96e4b45f89f62d3f152051aca448c9137524988491421a4594a90db4b49185498b2929f8309652ac3a86652f55448c969492aa124991662541f4d342c09f595132aa564a88a32ecdb32e57cc18930b751c4b4990bb0851763346487b1363551b64c4b5350db56cb7847a9650c9891516f0aaa262145197691814a5d89b13a2546a94b46d2b14b52464caf27e2a54f))))
(k 9 34 0x1522466997716e5cc48d5726a15c4c8959352aa2be42d6525a7592f4fc42d4917624c3340ca9683699642c4b51b2a425632d3f17625c228612b24b4850a9254a48930953542a4b13ccbf014a4549a9552f2898b125a5bca296e58c46861292324bb12252c858f3146292669b6113256196514aa93525e4ac5890b0558cb2a42986326ab28215652624d4eb0a921696a7e1964bc9704b4a92b2798cd14a1526489f11648c3accb12a518aea92226334931b65f89d51c135142898b31e65942a85b0ce28c2c8b111b14a4d4bc9592764544a8b10b23e9b64fc2955f0d22a436d4912b236648509321921d658c5494f2143a9831562943cd631762ccd894546cac8c92a22364988da5eb293112a4d44d5952aa1568a9231620549765bc772a226c1ecb713e2948a8b1126ab85d829557292308a8932254349b65f824ca32926a8049594499232aa4496e142749791e6354ac88d1223345890b166524d34dc2cc124508279662564e9e62a4b393729e23605484b9aa4c8379129788a8872c4a884c8b3952958959267982d8319329b834858a7e07cac8c92a23541326a8b3192132548830e697a465f81231dcdb17e27c958b11232a52f1062946a97622a284224db14a2c4a19313342ac919960bb1aa14c49a6e5b8ae9161226995e0bb166454773466fc3f9830ca4b4a186d93620c958d50db26503))))
(br 167
(br 55
(br 95
(k 8 29 0x459872a447a162162629191f25a56427e2ec3f91f28e91a9a13148c48ca94ac10673a6a22aa687f1362ec58a46544a294925a4dc9f83b8a6b989f16e7585d9261166a89190b03aa4e15227e859672d62ed2325a739461065cc578a346c2469f93525a898574eb31c2c42c50b34c1528589b2b2534a38a332455c958cda2a65c3c85b136524a296928e4b48f97b30e9789a8eb36c13e7599a0478b394a5d8db42ca895716e3244d91518e2bc9b92d26a24cd709519a1aa5783b91208d46cae8872565ec2d9322563f86aad61063183b99207746d0b0a494a26c294c92ec5b8479131371ec9a8952561fc4d8630f2096654b79230ee4184a94928c28ccd08d897976b387f0bb1246695e2ce9f92d16e5484b4bb27c2642569b94526a15c9f8be9ce5485f2a228c668b73ac224669a636cf3)
(k 9 32 0x4bc2bc4bc8a8612ae21c4f9361fc6387d32436c959670fe5bcc196b26e878cd40c5b840c8798e91895a362945bc6685b8db10224c2b94643c4bcc913e4ec4bc738bd96328c4991b27627d2b0c926c770e712d2562541786126224c9191b0fe21c9b8a526c1fcb713e79822ccd47c43c6384d99a6994d2aa455952fe594b48a52925149f92d24e4d44689f0934acc18a31e650c9d8d310647ceb0d312747cb10b716220cd543c8f8612d228cc49650ae4dc9389113251c918a111a21c4989b25e324818639b612e588b29e635434ccd14a8984e8429a64ecb28a510e3cc5085499a4bc0bcdb0ae51c309031261d67388d15b28c36cb113616e39cc91aa4784d49699258c988279a62768d8649033065642188f1062544989113e4c4db04d9e69784d92e31c6a92735c3250b12325e51448d15097afe234b28e75242256914523e49c7396542c274448852442084bcc717435c9794a0c7294590c73ac43c858c733439c47c3387f10e23c73a5e79825e42c918cd2149d85909e1748a9352843902149d292879a6112524d50ac92311a4ac3091f24e3ac4992d224c490b1e626c488d519a295130cd28c276448e72164ac9b92f2364c4478db25a514b10d722623c9193126a1a658af21ae12f39c8716e43c8f89f2263ac468af1623cc9d897a165482a8969272562869a95939c3f89712622c578db12f53414d1f11515e4b4f309b3340db20d2f44c36c9f0db46c1126d93b43c31c8f16e42cc911b22a4b49591313e5344ac8989f2d6244ad85f1362943190b4bca18a32461371ae575032565349194339c5889799a47c698a6a1e22643cb71370db5fc3687b14a4bc8f89f14642c739494ec2dc6d89a9ce4bcaf0cd24649ceb3a4bb))
(br 69
(k 9 28 0xc096909231c47a5a649152622344389112a0db1e68d9350f348c48d5d2dc40c8da4e18e5089684b4d716e46c329923a4a92861e6958cd09593b11b3343353f25a48c0f9e6184b492735650c468971d252c878e747c31d1305b8cd31c39d2720650c8f8db106234a98f327628c549d61151ae25c9d26a698898d7354334ae93124623c8d8af28e40c6d8eb24e39cb12160e943c4d523142534989452864ac1ae9da3627635c91a3e1a54ec8f8a15242c4d52d226a64898a1649c36cc70c924659cac93129a4eca49750e9276818af16235c1b50b1aa20ce711f3cc34ccd0a69ae4d49594324620c799132a4bb27e738a3a8a16298885a922469a92d2ae0c6a588512e44c698870758ea5342a88d10a2264493e0b151c4d88312e44ca488510e1fcb70b12bc3aca31261272e6859132564544f89726a6a81d50b324112738c915e454969232261fc4297628a254ab87b15e28c438b71265348a93f25a51cd703d95248c578bb1aa3248989325a21d1b08f9ce6389195d24e214a591b29225c5789915231ca3a1e1624c4db149334bf)
(br 133
(k 6 28 0xeb1ce5f4a89550ea2444292312326249ca512655c89893a3e2466a8b12864bc4e92b27616335c9d92b2623ac589762843ac9f0c91aa8184dc979312e24ec9925639caa9591422744f8bb226534f30b136c698cd)
(br 76
(k 9 28 0xfe25e46d4711b4ac4e95252cb895128656426c6b85b2bc0b746d2f28626c9590f1066d841a3e28e7988d09b0f31ce31ca911b5c4a18492b225a6d89aa1e4ac3ccb73244d4548a396e758818db21e5748a9270f64ac738911d6a984290325a8983ad3118914a14642a9a52c2156d0a95745e55515727e5d44194b2aa534aeab20c72bd1507944c15e1ecc736c4d4f325a24410651aa291820c42a62248a492a5f40e85f0a959cf324e2dc15e7985724644c9694627ca883d9220f23a84a8b710e4bca589b0f32a43f94a14a638528772f651ca99632d649c3cc431233ac5452b14747ce70e724c4b8b992d2aa544b795729627c3189718e564a693f26a24c9383da3e6b90f0214c721e224218af294a48579e626c4686910627c4995316e6d97e11525a524c903a992518610d71ce52c968832a24e8911d69d809b4bcb293525643c5b95d664a888314a6d8518c929249c4a8a52964ece723e44c4b8eb1493cc3d89328426c1ec4c4a33cca495b26a50c1dd0312323c28d4b0bf4ac9385fa3e1464190f0f335c4b89f1424ec899aa12f26c8f87b26a43c4f9432a649c9d8e710624c3ac9122623e4d4578630f66e4b290f226624a685d2a49690313a28cb1)
(k 9 30 0x2466dab21e43496515d3a454c7f13e52413a8aa6a698ae95924c17547cd325c44d471060ee4d8429591b67989194a2b6978ac9aa1a613a799ae18eb492712f1d609243c9b23662443d232a62049d8f32a42964d95325e5649d8751263cc6a9ce09d206624b285f09620c40c612361d46b89f0f66386b9b607743cd30d71fc218931aa0f68983b9d6142799462340c719d0314b39c6d8931e66489106496e1143a995334334a68eb1b64ac7498928e46c9785ba6240c368a91aa4b4489271ce5881a69aab226a35c669d220c2c87486b959624ba95536c36ceb2f22a4648c724e1032ea54c6a8b14d4a592d28646c548eb0db0bba0636cc74dc93a4629a20c6b8648a911f3a47593b1021929589b2961526ba6a2c4564d539c3341465498e98969087a6a564548cd1aa534b18832fe28c469312d23ac7386b5351aa4c49baa649d4912d0891b632439ca90c62945098e18e4d8330be4ec46c4e94913623cb70a109255c1985f10252c8d953276234898b722a27d1f073906938b112218e668a49aa35d2f12f1aa4dc3243247739c8d9130b136c26ca93ccbb)))))
(br 76
(br 88
(k 6 19 0x4aceb2f291848ca942c8d9131451154c4f308b47c498910eb5349682a56b4d41d49689322a4b90f08d9152565790f36c46cd52fc5189d)
(br 181
(k 9 34 0x25e4b4a48ab23e6489793b44c35d4b23611525e2ac7740c1146ba160ca26c8589510a5447993e4ac488eb1aa14a3ccab89513e11b28c9691f13ea58a492d2ae47c9588d13e42d990da0ea6485b43b88d1225186d23e4ac2288511655c0f8650e7354748c21d648caa8d526a93826e98927226134aa92b28a3aca3574248739831ae10c5b8b31462ac9587b0988c21ce3ac5d10e244418951231640e94a1d6164851231244bc4d0d625a12a8d8a4a3e4ac918a4a6a7981dceb08e2dc9392d12d39c184672621e61acd7194a92fc35c39c9a8492565b90343c1ae4bcae88d29a428732164d4a590322a4ac308910a3324db0979270ba10a0c83d40c3e86d6645f9565343487b07b206918950921e44384ac4fa6a29a918bf3124b4a49521d42748b07b24c4fc9b096a2624cab896a6e534a494b36c6243f9aa07a50851d0315251825e1fa3e49c9b93f1362fcb3042a2648c5996e5741713a52b24627e2469b9452867586549691548cb313f26e514a389f28c2ba98a4e5245345f9452862ad5939c4bc89873952286918bf43c25e24c4d54744cd71452922244589b21e14635cdb1262dcae95129a25a75a360c9073354524268952da354612cc1847f07b2141d4a489229a0fe5288509a2364992d2ce54824ca91942a25293a24e2a4a69714ac24cdb16f17e518184a52242749f0750751e4a142cc7)
(br 109
(k 7 24 0x9184192309d35c3c81cd2f1e620d57126123236638f322a5789b9132926492322a3c88d2a652c7590b29222c499132a22ac9886d0c24d86b966098a36638eb0af3cc2952326a4543690f1165f89b842a5e48af22849592d)
(br 174
(k 8 26 0x13717e24cac89ba4608a478af0ab56ca188594927e5c4ac8d529a98875a561aa8a86392e324a989f10a5497e5652313e51c449652aa52448d4314d1d6579451234ac4ad030b3284408519472466485f4ca9712b249d232622cd1512b12b42c988811d6559ce10a3a42495317e46c4dc9895528a1aca9292564b71310bf48d130818c948d0f05fa8e44c988932a22cc8190f27e2dc579ae28a454ac9431714ac48c579534c4354970af2844f86496e2ca57c499592066b9e60753245c5151aa4c53b)
(k 9 30 0x11f1592364bc16e21e9a95229a4b87914618448898966545130a940cd706b9e6738738a948c3cc0b33cc791561dcc92bc08a966738af11b35cc90da22c9a8852a22449891326c28c32a163ac6a8498428c22b23ac5494b15651c0e85d11f20cb38e90298be8988585e43c2cc5593f21e6b8b75cc25c6b8472b60bcb391311e14744c8321e9797f11528c0611d65982990628d7339c1843a4254558858952cc9a8a62dd732fe1ce51b2e17324c12f40d1f21656c5cceb2ac4588714610b2acd715b23c4d4ad96e1d6578b9819a5e1d47486ba263acb315529a2e65650b1232cc5ec5ba6a206a381a52314d42d1321e2166bb2e0a325e819231673ac74885985106a391316e43d1b1dc39c4f8a516e11e206578a5a5e4545451b21e918918e742c42d3f0a93ac4d481a2621e6b9366385248d8572a22168f9232ae4c49794a15e15e25ca51227994b0308a3295130911fc4a89f0da22c4dc514b2a369b93f0b75cca59e617cca97d1162be9888d94554c3ad5526a2e69388fa9a0f321432833a3e22c3f93129a4d4d706144c26a79a2a29a9184c4eb07f2ce7988555c0fe9191b0eb2ac978d713657952149097a36579e66a885889885966308758fe20c9a89f15e55c295231466388d92311647c6391524c4bc5789b2920fca888b29a49c3cc93a8e2e64c4939590519aa59caa91f2e2a8a4624c49c328a512626eb38a312748ca88450ea3550b0939462bc42cd51ac58ca28a89234fc294419d62a252c559454c48a851a5e639ce43cbf)))))
(br 151
(k 0 0 0x0)
(br 69
(br 174
(k 8 25 0xe717657d452625d4ac95514232c2a435d0b0b139cca88f16e46d452ec2fceb0bf4c457a4e1ce6a951054c9f97510e5e4b1a4e739592a24c48da2a1ce42d4d12b0c92dc579e627e668d31b605d91a15e6b94d1561f4449924c46d8cb19a2c50328622a1529d8bf44c51c599492a2534578b713632c758d719a44c8d9431b663839c36c6499635c6984296e5543a89518935498a7631c5fa1e1ce43c5899508a1546044ed59354a19272aa28e4eca1a2a262639510d52846689f92732523)
(k 9 27 0x15216e122254bf1a60f6638a11aa24687a6a3344fd3119252431d4317652c14932caf8832ce44c5991f2dd3b048d0f34c93aa610f1769d887aa6146598c710f34c21d3f031c40a6a8f8a329a58c698852ce24c989566b8324cb2ce4c46a8cd1d62ac9189d97616669a0602ed2d4ed0f36c2dc2dccb1422444a9832ce26c6a9492862c45f8db2761b68784f9d6334454c72d2a384ed2d29a514528cd2623249a8a924e47ca3a560d736c7587f1aa21ca990318e8d8938a91765fca894d2922928f84c46a89b18e5fa8e23e9f8a116228ca18cd11f40c9189f9a61d2958db42c09da3e89a3636cac864a96196818911d628c698cd12d2ec4d9432164ac6a923162798598748b707a21ccc9511271e448969142524598610b311f2c43f91527e0947994b0e921e52d5f2ea524a910a6582dccb11a24c8f889122254599ae11a2465487310e27c5986b1262c4958852fc49cab0bf12a21c588a110a17e51a16196454d510a5d44d8ab2f658c2a8d52aa4b444895a6a5f95129a6bc9d89385faa25a485833a962a296a3e12b54c398bf1364f82469ab3e6bc6b95b3164ec85aae0c390647caa9514ec48d2d2ea59c565312a62e66b8564b14d452cd543c42d491573ccbb03a50f112624bc8a92d2554a99512ea564bb15b28ca594928e4c4558969ae8185f8918cb2a49d95b2a25245291f25a4544e89b15640c508b33ac1668594b1461fc6585da463ac48c5196e27c55895a8e0a33245989f10a1a45597e06b2ed0f31ce7))
(k 7 31 0x2a4ba95712640c798db1a61243c82d0ab284749592a24ec46c79959276a486388595235d650699420725496616e22654912234488798b49aa6583488a0f21647489115409d9428d9531ce2fe95979332234488e91a6544ac8f308ab29752ec3a83c93b256594448e92c4142a8a2a292668c9058a2a544ca9710c94ed55))))))))))
(br 133
(br 107
(br 105
(k 9 32 0x1bc1f8a753cc389326222c22c2424ad0353c8b89694947c47d4b0854bca512f2344784ece92b245c498ee25e2e69d93725a4c46d08914a8984e83e853c3a585295212aa514485150529d295a060e953c3f0cb1344847724a1968b92f09d04d0ee3c9252568f8b0a5a598178379171163c92a112184112af8988c228a599731455242094a41c3b87131c10a978a723e0c44b829c892744a8930a2204488539962825d92511e558c31490fa2243a8771e61ec478790a7204748cb1a412b30c1dc6187d13b22d4f26e2b230c438e922a4ad1712d07128a959264e97d0bb2042e89d91b25a4dc8f09da2a594a694928a4dc8b8408894bc1751f25a25e0ba90a56538598959865588f92f12e166a7a4a2922ad0712b0722623089b92b40c6384586324c15c5b0631164b49784a68425a4593a1a9206a796b2264b489045a9ebc845ae6256838639730854b4958e945c5ccb3294b908509f1721263c9551f4298598de1729286710a45cb484b2421bc9588f31c2795d2a64c4a094f0b23f9150971d424c5c91a0a490a529212564c4215412aa54ca792d1845d8379221b44a8c31160fc268770d25f84096b0c30a094f63c438cb274498a7149685451516cc5ac1859511223c3a49d17e28a4092a19525498afa29646c8b96b2c22cc9b9450b94c44ed4113732d150e90a75148f8bf25a2445c89517424432cb325610483865494c1)
(br 99
(br 97
(k 7 26 0xa704e93214e648ca2144bcb5a5608512e45ca726c1a44285d2b213a4c9562263b84c87514e6a86094913e2749504ca562c8274535cc8988b08225c2e88d14ea38992de59c8b91b23e494a292f29225e4393b0971dcb90b923e32449a0e1732e4bb)
(br 129
(k 6 14 0x2de55c55d5f1674dd4111b5744ad6b09949c26496afe1664ad1f06f0fa1ec8f92709e2549f1b629249c9686dafe4ec9b86d89b4c426e498cb2922551f1214aca70a72e44ac36ca708f292a091f1aa2e4bb)
(k 9 29 0x538a08a089923e4b48909529cc3864a4a558359821521cc7f22e0bf25e2646083b8318c24ac4c95255d630ae29c0d63993e12c3f93614e1cc4b8871d41cc5384b14a1dc8b0731321fca38a70ee5c80bf5246308656c379872be46c9594b10e1a56319655c4b85312a3044f9b612517e4bc219412ae45c6a8a092522e1bc1d9a310e54855a5632c5388f0978c64d82fc458d518c5c88f14d6312e5d89d12d2765443c845ad65bc838a8aae4c44a8459374545448ba3e22ebc95d0bf2f6958a5a4203c94a52cbf12a3547512b35a644549590b952cbe93b2fe28e2fea589528a4ecb994d47c20ecaa4234aab97911f0ea184549072ca4ac5653b165504bca4a24a98ac628258c4b957132274458b91562a4538b191f26e9289ba9625658d210a3a4218247d2522e9d88f8a685fa929b92122a36d75125242ac89292125652d3164c930b99325ccc0a6e57ca2a3e5745389d0b694547c3797f2be61c4e96f45c2a4ba95113ac2854ab655c2fc9528228290849a6213221c54a5617e9384e85cc3f30a8f94d2625045292b4bc4dc3244d26c5cc909512f246c9392f14509d13249453ab24ad1f2623c83886b256104a088bae6574a489b4ec4ac909252e41e56109699223619ca912f2fc8f8439160bf2825447513b47c9912f2745ac57d252e47703792a2341fc9d1792568f8710653044844910e6596625a2a2bc84bcab1764dc598cb12665c60951504308a09164ec58d5d1414acb085e55923e9384e88b4544b48fb0e28e2fc379a12ea4b4b791f0bf4ac32d2748428e4ecb1ae6584b392b25e61c9392d196988558b30994ec52ca916b4b4b894125e25e9888faa223e282549822a222c4c88f9262ccb9494554a59792e256c4f96f0c2234b496333e5049592f12f5748f947042a8e938b945d13)))
(br 93
(br 92
(k 8 25 0x1d2ba96528a45422d312a239caa9872fa4dc4ed590e752c4dc9322c5496310e5d43886d29a5543094525e2cc2946f3a42a25297ea78c588b0da958ab014cab14f484438632aea9814cbf2a49783d87717d53d630e72c64ec97b0608c0da1263b8721848314f17e8a8a895325e9582fc1dc932941648311a0943691525e4b8548e60710971b44685d53c979669281068d94a5644586d0aa4b44b8ab22421c10e4685b05b0e23e8438c20a64986d04f1054f27427649d2126e4b4a587310e4bc5982ba565389091f049477256559954bcb587f2de52c40d4f173274499861672769289da625349589d12b5cc9b88944c25e418a52fa4ec9b94b32e1cc21cb318624c4b4a71250ee53c8a92727630c4088b14aac844a264ad17)
(br 84
(k 9 24 0x1450e922ca08bf2421f427421c2092d1bc53c44cbf22c19c53102224850490822362049097926226889574ca82d82884a4b43285997e459130ce594ae93b0bf4846108520c1f44287204f53c9d0b328220c8fa5e1060c20a64e92b40c0c23396668489842aba174684891bc504cb294184428d493a6d49092d0d42c2b2aea12122c525410815744492d55457440c9d91350449c98ac211abc9a1074a5e52d6b05f1164bcd093b5145052108d15721c818bf14139c6584bc85166484c38e72ae40c658ce10eb58458b2a9e93ab28a89683e94a0fca3830896a8e2997d10217e4581f8ba0fa22c630610979062fcdb8655046f0851cc8f95611a17e28eaaaf22b210a8aa96282da9ad1590e4055951592049b92d09694151cc48439021b44bd792ea25ab0937153525650c22ca6558d0832824dc9893b0ba1cc6588f1362fe47d2111f21c2346102fc8523e4183b8c64dc958732ad7d0b28c6076a983511f1943988108560c10ea0b6a2c28a8408c22eac6ad60ba22a304871964b4b303e90a2cc184245791dc3289b0de2341bccb116044a549424e4c41252f14739c9b93b53c898ab25a52cd505f11f22621d251754ec0ca909130cc4954b047a4a18825096a4a24a8f8ba29e4e88f8a78de504e911524a6088f83f8ee4acd09164981cc8990a23c2e93725e14a9d91f19616146d2d09d1965981fc8f92f0ba5286111a1a8a08bf25a2828d98919444c439020ce09215c8f96b2fc9793b26e18320d4b16364c21c730cb2cd4904294759473a2a29651c899aa2260deae9268b83285d0813048192d0832144549d08b234a7)
(br 85
(k 5 15 0x4492f0a20c444c9d0e624c4891f24a29c6188d11e1b449481)
(br 96
(k 6 17 0x408da5148908b29e6d855122102599310db5241f5250e930c4948d0b2a3e40d690b3206194a492d29c27453d1524a49844af21122c82d91f26e25aa589325e1125f8b32260e4d5)
(k 9 26 0x959d20774bc969065cca98b588d1cc53c4696613721c9792d1f421ca4a4214925e4dc9693121c59a8211289826e2ae9788d1ec459472c252443a8261c9593124e1d440846d7313740c4394b2824c495a9e10a8b92d36c454898a094f4ac930e90810f6448a496629eb086510e4aca70db30c0822758b1022788505e1d48906110624c458b215c4dc979b6584cc93111f09ebc84584593a2f84b4891fc13a7486225649c9691322e494979310895045511f08723e408db0fe3a4b992f166a48204499472ae22ca288314e584a495d0b2544e9112126224611bc0c23e9251660aea497e2b20763085346aab246c9085528254420c7b12f5241dc85224184570ea2740c22241b8ee21c3a8330ba36c818b30fe29c3908b2a24ec3891f25e17e3788315929c2c95d11229e6d9d24888f80a8230fe214a5a9e1022d8278410ba418598ca23e95913153149141484bfa0645c40c9091747c89912112978bf093a06544a297326e4c4ac86713a13c9592f36c071534a095d3a42c8db3422fc205510c440ccb124a50890ca154209590ae524188408722a204f53c8925e684491496342247111f08923e22cd18752c25ccc193120c2247314144c07e8f94e4e874852a3e5985384ea5e2f82a86848928a2492d1491842246d8b9a9260c5381dce92cc22c598e64e8de2560ae524418de49c2f91f2624bc1dd2d14f14f3a44487322e21c47d5322617c9d5bc1024488bb4a154c292d2625147f0892fc0a63b92d23c4aca79752b222ca491322e25c8a83f23e4b4ae87f11e4c49318b2924b4b2861354554c35a413c3b8b30320753a4429531122482581d444892b48378ee13aa98248e920c125484a58b325ea48c25283a92213a5d4ac9152624b49b92522e52c931861124683788723c10e449aa2fc9b)))))
(br 96
(k 8 18 0x6a44b54912547c50450453a421ec27d5325a9d84f9e630c5acb31474c46d80949db9e66cc094d1aa4c4969261574b42cc968979861aa49a3e1aa348cb2c225aa0847d4b4dc5453114144c24c9892f098a9651465a768a83f94f52c5f8aba3e4bcb31361661360d4612a44c86588a0cb1fc651530e41666754b45453a4a4b8658659211a47489da2a186525451251aa988a4a5a1b62747489512545444ac213e326538970fc59422c54a4a3548a89507e2ccbf04c9251a48a96b1664b4b949c13b1ac9285f8fe1527492147c2cc5484c8c312e244d50ca584648db4b42ca5484d84a1b42298d0aa36c1c8c313a348a0a2a2422824dcc294527645cb320e26ccb09906aa76549128d851d9513a988a5a824dca888d45495895abe2964dcbaaae1122c28aa3614ec289b9aa26e8f84e97911236cc2a4e4b42d64546188f292748d512d52c5397523e49c6daca29e23c5496b13e5a4a489924e47c5ad2d2e503)
(br 106
(k 5 16 0x11645c9093b2561ac4a92f11223c1ac970439165389b156584ae899)
(k 9 26 0x2b29d94d0de90a9e5242089926e47c21c4b87914e96853a5e41c53c598a74ac29c52d4f0de4bd632e425c8a8af94aa084fa2e03ca9e4bc7488720e5c88f22e2046d94146c1323a453852a9e1d28b97508d0aa4ac3c9132ca485551032141664593b454b92c26546da4e2543a89b08b96b0ee41cb988722624cb395328e2f87f0b355cb7874a82282348a099223cb191b32c1851954b0fe1cc3592d1270652cd730a4a4eb0881a56242458a593641c2e4a09272564c4a792f1042e51306924e4ac649872f622cab12117244c97ade14b2063592b13641c2088b09f20e4acb913229e97ac60d22e48709689b22e4aca725e2921049786520e939510e212740c838932643988b36c1669796f13222c3f88f20e53cb588a97236d1b09d9964a98609524a2157936a1e496842aca564c69152cc899212564b43286f0c61ce9389511e12c1849922c1c84792d1324b8890b31ce44c3192729410621cc98330be8d88b16c22c9f03e88d29247c6b05907225c3cc612945f92d0b320c22a4791208b23c7994e12b3a43792d11e4988d8a517452c2e8731122424dc3992f5e43e86f10229422d27214b911b0a522a1bcb31124ac4b86322622a9385291a338b191b0b306746c4488d89e1322b97e5589689b92d24247c9892b1562941025387f49cb32c623c1fd1b12745c4f99614e0a65284b8439d24c41289313129d4f22e32c5586710a19412125d57236a08951324e83c85393a13a0a713a9da96524a289312124ad59162fc24c494a592e5248b8bf5d45147314f14e978595251fc455373324ac274d583f0e629c3f8c68ba1b426a5a08b19c2cc5d15332c3985994e4bc898ab49c49c4986b2aa0d455d4122e0ba09b2947f09a095250cab789d84f8ab17e939411e644c4eccb126069504732ae136968352564bd630a508fa4a3587911f1945049d1494bc5052122a32d1b14512d52c5f4ba92d29229d2115955503324a9))))))
(br 115
(br 99
(k 9 26 0x136a3869019ca52a48917e4ac8f87327c2f8951aa3e83e9961965084510313e5584f88711e37848413d2b504ba866a36544468a11564b48f87924c2862aca514235812d2b13e4e8468691d424c5589b11e2742a49f1121d433414128c7551c4388f0fe1ec9589f1262ac5497e4c83ac26c9b89525a4993e1d43997145c0931d44f97e45851c498a324e52851a8a0f4259492e25540e4ab0b29284c84c89d23e1c435a562842654b2f2564b30928549361127590327c598a310a264b905293624a22a4d9461711d44f93209b2fc26c4795b0d60e49b93f28a184bc94a1b44b8459322caac89289928cb304c97e3342fca52562251705f83c9362cc56493256929452d21b44c9720fa4842642cc61ca32564b4a52fc2cc4f22a1a5410b189b2fc4b8630e622c3590319a27c7f14b23e1dc959670fe224a113a07f2643e86f11e2cc3351717e28ca932412b4845d53727652ca185f25a2744ac4f1f42e8a309f19a1526588b192524a5837946a085496626225a25648c594a294a2ac49a8ea088d15d4dca89271315d46a81b49b91524e514c93342248b2fc51d1f1720528933242a22b9725f8cb18b47c4b85f9662ac4f84f8da1121365caea17e2cc2cc870b926c65a9217e5185c9211c417c5909194a1124d8cb2ea1f43884933423e66942928a1849a5647c2e49f19625c438a1b061cc2e4b30a93245089d45cbb)
(br 101
(k 9 26 0x5995251c3f9231d25244a9530ea28c50a4e2ce2aa13e939761fc1fd491265e43aac624e4b8508aa0ea262214269522ec8a8a49d25c51b1372aa4aca4aae11b262589652aa5243085f8d624c4b8754fc2425d9922362364192b0e224450a361f47f11e4a851af23cc2752b0ea588548a127c1cc6f09d1242c44287514a2debc874ad222a9084909d21cbb0bb2cc2ec244b127e3cc3188f12621c4f8951465f85d86f162072528908ca2541f4ae9221562c44385227e2ec969651442a49d0e254424ab20a54849891b0ea124438a11764b8548c38fa244328351d20ca30e3e94a1d456c850b10fe454aa87510a21c610a92544b8a116410a909670d62549586517e21c3a8e912e3482ece92624b418545236664b291512e5a44505d8be58c3785f82c4a32a53f10e2cc4fc839372564f83e8fe1472ec4904f976ab8a892a1664b8549421a45309dacaa4826e4fc7f2a49593b2ae25c59cbc91526e55cbb03b97e3a86b1663a42a4a10a9274c95044843a41fc5f92b2ca2949191b15f0de58952a09271761643c99a0c917e5289f0c923426c6d1420e91dc5f94602e9412a65549d87d2ba564bb31e47ce911e57c969621463c8749661a45842ed2d236164668a12562e64dc958ce1a41fc588f29383a4b10f246c469491022148392b19225c27ca1066ade41c9117963c4795f55c236748a12ad25028e9f8ee968651363cca18bf22a1fc4789f09b12d51c274a32ba56c4fd4327623cafac62be5844fc7f55c284668a34c44c5370bb06335624c598732f25fcaf8ca8f85da4a1764c451a461929585d8ae0c62c4274a341ca7095aae13b2c52710e52449c9512b3a48f97b0974fc8d83c99233427c2a51b2fd17)
(br 95
(br 117
(k 8 27 0x38be9221241dc391769193726250c8f9271635d44c53f0ca2c610c6107d2825289faaa27c514c39761125154f14e03a3c95214e53c9b9232ba46c908490f252d5105715652ca794302209c298791325152507f176318548992cc0fa264a914e4a84a81510a1945393f22c674c389911225475098a8e03722d23166262a994b23e23693890aa250c9b84ca7e4b43c8ac85592a4889f0bfa462b25048316627c488390966041287d025224a58350f2338938c492726227c9908b484750411065281f4892ecb10a892d494b58630d212c4789b0852342c852a9e46c9f87908927c294a916210627c992e41d45143f8870f61f4939591dc1c8490c60ea4f83a8a51e4484a70a71461fc5292a0fe294484952241e44a8d207528c8b03f93218c2a8871361443287d0da27c4a8912ac0fe8a8a529e29c4f9522eccd)
(br 102
(k 8 31 0x6506925420c8926216328c53887264528498989468d84c8f316428d6f07f0d69399b28ca8883236504b88670f61461464c8910961ec8b91f58c3487910a2542b92b0ca5cc58cf33021f4438418a31d25585194e1247701d49922e3a43e87910a2544383b22c499432562ac1460f2528430ba32448943264498ab4fc9b0939460ce558c62424c4229250b21f43f86b09922a5e4ab1121543287914f2142ac9514726c2652b10e36829ca30b61569383c8691324585192a1464483f93723e45c3c9e646ca90a310603e4484522e3cc9887d10a1464c8a92a225424c22c7b1944d8ab14e1249f0771121645189b0c622c22c6d041163294368a71461544951b0fa6484d89f0ec294571564c4bb)
(br 76
(k 8 23 0x6f14a2cca0852a5a22caa84b4d548c92927092339272860bc26c3d0f62cc4c44552725a4187994a22a518338ae29c3295207f07f22ca914e24c59a9608b06724e17c9510a28c328a52a4359511262c8a894914926c528a48fa10aa08ea25ab881b89b24e5c89b88927e4b43b91b2c649c548a71721b42f87d0a924a224a58b30f26d48d87d092564a50ca6483a93e2822c45997b14e4541fd690ca9583a88522a134a28392821740bcc914a29e9291723e4ac14d272e61ac2147f16219491)
(k 9 32 0x7d0ea50419ca888324e1d44f91212214110e4ac3ccab1fc2ca7e20c4fc7922e1364fca39532461641f48b9060f62781995614a518aeace17d1b01d13645d4b13e11b3cca288512a234478771062ac4f86328627e2f8a303a3394f24e2cc2345581060c48f11a47c9f9622825592a07c51c651124b41287b10e1124f89fa5603e4291654826c912865949b83a8b1a822983d006166088b383e1e49687b28a08b194a907213420d170751525283a85311e20c152c0a362b8c592627c26c6b18731650c9b87713e4487d32414622c4ac8d32424641c2499245c8f92b10e488b12862547989f156294a705989124659c3787b10627c4999229c3f8528ee5ecb788383e1168d88534a1364486d2e22ad2509108b224d509287f136164549460534942c8a927c28ca725645cb90911561240de48a922cc46c1c822449d6525a3e893a2e0ec45d4f2941744d10e55412443837a360ec9890a0ba214439160a51943514526248c4486d1311f49586f2820924393711746d1501c88d2ee22c7d0a351c938528ba47cab08d29ca90ab07619c1888509251459a4a11a548baa992314619c1883b08a0be278930a9164a5122154aa88524a1d44b4b308d95661d510a75d4418631161b4748c21060f43f88d8de49c909310895e4b88590ee14c8b95911a24c0f47d28a2b2488489562945046108322a1244f86d2ea4b4438128de02a4585287622a748ab2a4b10771410ce26c8b94f14e548ae1124b42c58911a2ccb4917091524538613542ee5294f0c62c41f9430ab28c4d83e93e46c26c4f91a12b61c4494729213ccf87f0a64dc51943296538a795226e2969692b45cb908d13e22a548548ee0ba3684d9e61165992d09f1142a4468f61d426c309121545c8bd8449161ec7994e07f5d49691b24c494338514539221845c85a46c549460aa19c27d2d10646c4684991b09461c8912d2cca5324bb))))
(k 9 32 0x15d2c41272a419c891bc14cb902a58929a9097d0ea59ca5ac62062f8a8ae21722a91753c45c7f2ec20c07f484b91525d84492b1171365da5a2c49f94e12153c93854a564b48b0d225645ca10a71ac28c990f214632e584918a90a494128d4f0a31e49295723c2994312e5248b92d27649c9b85f52c4996647c3f97320e4ac0f22cc45952049c9f96650c8386f10651a9e5cc9592290822a40d232c65186f0a94848b92b23624c2f9250fe4d8890539250f25e44c8ba5148d9272ca134b90fa0f23a45193a02eab2538ca0378ea146b295924e23c2f91f07229cb311246c4b8b90fe52895854a424949f13b25625629245a9e2923e8a707f2c6a08a79275d4505371412565152314146c10452426cb496f4b4aa8c2134368351252c65c4468ea46c5c49d1a113ac283f94f24eba86841758d494650b327c2ea52452a9e47c5052507a1fcae91b3a413aa092b13e8aa423165256106f14e2e4909411374b4508539272245bd4308d27c4e96314f0814b49b2360de2cc278a794e28e9691b24e419465d9921322ecab1432960ee1255142952147ca19370f60a525650c831223a49ba9e29e2b97503b94a50cba94e5d829ca50f2438648da5294526e15cba94b28629c8d86f36e55c3687f10a20414f1dcbb15147c348792849327e1ac1e441a0e07708b324a98a553c408838f246c9b08923e1366484509e2c4428590912043d88706f14547ca50831fd6f12557c24e1420ea368ce5d42a8c399223e4ac8b14e5d8a527e57c3c86b20e20c62c7b27c1dc991431061fcaf89f0a1ab24ec5452147cb493f24e2648392e0fe1d237853cb129c8d83b94a5a429c4d9921128395f24e2649f89f28c29c5289927e26c265151410e4b09212d227c3495605d1162c43e89729cb28890ca5488a8a71761d4b092b2d20ba3ca6266895))))
(br 131
(br 117
(k 8 31 0x13b14115631c698d110ab88cd1725148b9571452362c46689b14652c8b9532ae5bc4387f29e36c69ac62828a8bf0a5152304ad94f2a625c508871463346d8519a62ac504619222e6514b904389f2e625c5ca965f831c5191f29c7549458c24c27cc328a5bcc38d32a28fa7e0ab4ec4ed4924293830c4b87531a28ca79412ba24455a76454b58a517e2fa9f8db50c30c525591a2544be91724a54c4946192634c5489f97e5ac668938c345429c5f93b1aa534518a920c2fc8a95929a58820cc336c5654316222454a7e524ea9c70d16e43b8c390a24c47d7929e6acd08db13f63cbb95f2e254cb58972ba60492973484244ab9435055506394934c92858a4e9b88f8a8a921866691b2a65cc4b89d14a12651892956151334308e910a5c4b08c12be594b49410ee64c8d89d2a628d450d136c514a12ae23e58850a2a50c50d370832e447c5d51b4ec5046d93f45d47)
(br 109
(k 8 29 0xb28c9284a289b0c909316329c93a566189505392731c9d4bc9294126e254b89510fe14e6991b28aa488b09714ea38509060a72844989d2441d49392b21c0a129cc333462c9397f55c28ca595726e284a98831221cc3f89714519a324a788b12e1cca994b26e55d270ee4f9730a72564dc29c9d32c544ac9210e622cb986923649cd108f28e08f5e446a8a534909412864bc9586694511e28c890cd264508951863a4b10b114114b4943e9431165bc419172361126392611428ca59731a65a4a4a6e1122c42288f25c4c95714925428d270911a44d8650932749192f30418e538c929e4bc2246489928442949146528298a72f65bc918498972943f9272a630c41947122126458529a62646889b92b11627c618cb2c424a48cb895512e6990a093304638c946cbf)
(br 105
(k 8 32 0x3c868889494514912c43a9992a6534a792311f4bc40860b1223c3049512332c244c358c5949705892274969060922a48b1897aca5183a49127420458923284334a591f2ba9f8c709f94547c51961050a2ea482455917e5243a8c7494748509251252c5410a486b29c498872a65344094f2e614e5249713a5acae94130227e6595724a31c51a4225e1223a54148d5504a962284978e90cb2fcb48812929b8b492f0892fc668910cb28c47c609d218650a560a331c50881162244a494f116528a08534e9244588a52b22246395616b5149b88325e52c8b94f15149452d5929225cb9)
(br 99
(k 9 28 0x12518f2b245ca092529c6358d4522e57cab9832e22543d8ab25e26c3342598628c295430a51869d89794d06b28cc39572e224e508cb2863789f9262c2224da84988f9572faa5af2156584a4aca1d52512504aa4eaaa2a053a765acaa8ab17e8f93f5445145649da96276498952d230cae9510ab4fca19575049f0aea4e494b591709f925554933460e6b9a6e46c28d23050caaa824f84f86f2ae17432c932922e4654a50b1b5eb5a7e296928aa91f2865cc559630de97923157282b8a4215617d28ca9132312498aaa425c49784ec2984e9265489925e13250851acaa0826c8d50c2845aca094526e398cf96324cb29891435749783789328c24d735a42648f89330c17717e338c1186b78a2a3e242af8a08964bc3aa4630224ea69710a35141e8a126e4ecc192f2e52b1271750ba1acc30bf46ca084534a654c2832a6e12716ca50a31dc49d61050ac69589b895aca4985e52756491829cae94b0f629649a7604f24d410bf46c296a09424ac918aea6e928554ad8932ea5c53b30e5bc8d85199a282a196d2ee5e4b492717e4ac9b89bb028a84992b156ab849a3e1361951dca530a2ae524ab07547c174d107530c50465049a829289294145414ca3484c9)
(k 8 25 0xbf11514d12b505632c2518a3af627ea884fd635bc4fc873025dc15251a8a0de3489529c4e9512da624ae9673025bc4399d2e653559040a4254d5703254151cada4a2ae29c619510f228c418c129a5ccb898128a4b829c4fca324a305212ba54cc09773421d4b295128aa485752522a5644a9572a29d854a2e2569b8b183fad230cc3854afa19caf87527620c95a3e31e2fc95a4629210218755427c64a42618a51495745553b159344b58acaa69f8588ab186a684b9061614fd2b06b14e1d42f9532425bc608870fe25c5fa4a1592925fc588732c69dae648c1524fc4eaaa30c4092309d524b48c114aa28519531822745394d2465a495a6e9382fca28a524a518810c930cb48ab0921a45084982fa8e24ab1952152588518ee07928c871232742a4cd092ac651c9195d4851b)))))
(br 99
(br 129
(br 143
(k 7 17 0x14b0a72eaa69762e4b5899097a9a4f97d0ea17261ab213e4a8cd054861a5e5397932e49c4b42acbb34427d5f48425a29d553165c44c8c32f2594329920afa86688c32ae4bc369832ca49c4c9670d151d2b0b19322f261a8a19722549)
(k 9 24 0x141037a8257ccf9752f22e45649948c2ed8f0eb29cb497f0cd27ca58aca5a282648a0a3652446d310cf9962822e62ea96890a624f96b1a2a18478fe46c26d230bb67c8f14e574d79872ca5ecbb95529a524ac92d4dc3b89d937262584b99671a232c4848f2f230caeafe3793719626e9193130e5e4b58a513e4ec48d5d2964542a4c10a90ee4c8b9186b782c23aafe304548b909646cc29730ee32c4d93756c2ba9096705446f19667da12e64dc4cade16f1bc6d4ac2426589d8ce2e4344a8969282958990ee242618751d6afa8e11e5bc4c8c113a4b4b184783f9765383aabe1494dc9f0995cc51c90a5625a256a394527663cb789594646c4798625659cb095d1675349b8cd0ea4c4d149c136504989794dc5e4a086f1b62d8508a6136608b98d63525197f11e30c1664c85392326c518a114a28698859ae23a96330a16307f1d49b11e2a4608a314e294348891424d8d11aa4ec1d4282484a48a108646d4726c676a458c230751ac19d430d1164136a3ae622ac28b959c1732643f869172aa9671526142c96312c61c9b93107b11a2cc9b8cd18b2ac509a2112ae846d5d52450d6b0cda6e1b42aca717336ca4a8229261976141454b18305152369b92d0a75a451d2102f1150fc2aa86136a488a8b6ace329a512d1710a7344b2aceba846d652942242ce9094929d7f18b1a22f2ac9272cc50d4505555929c619ad2e2264ab94b312594565692f25149bb0a2924dc2cd2d159454455210bb0ea2cd430b3186225af0775fd733244dc1564d96329cbc860a8225ad49271864f83594d0b18c31dc1563baaa0a948ca689908e4d8d3182a08b90772ccbb83052113aa397f12114a988aa84caba8a868aae4dc2aa64a760ae48c15651c675043c8d294d2469886f33634c9b95729c5942645546114e5c44f93a2e4dc9690f2685454ad2f))
(br 117
(k 9 25 0xbf2fc8f84f2ae48513286574149152921ac2482944297e1324e8255472e24ec42b2e4c4264d5079344388a11d422647c358971fc498a113a12c4a87219a5744d88d14250c8984d8ea1e43589d09623c8bac613223e5089713a1ac478790963488f92d0d6514378752242c8599862966089d92512311f494575490675049da8e242988c5a2a2862465a44b94351d2d08f83aa4a504b09491b61bd4755c598af93f23ead834c92896a862629185fa2a3a8b34dc1fc1d51f0752fcb089b5c41663a82247547d171550d130c51d2149c2848f29c5c8a912528e448c10e6534a89310a54fc4e86b0ea8984329229c344c311334c3d849453a8e52496a8625a19c4795f0f634c8998114752c93a4227e49d3b0b924c23c1c8ab1520fe528a3846b0a5385593214e2fc4b18627e17ea383287223c9d8d312d24c2747514750cd147c2e62e44684b2e23451f0c15851727c0a112689949224538b313623c51c9387b07707a8f93728a5c83d8a127c27c538a491e6d84d87b1aa3444790e28226e26e5c9730b925c4fa4a2ac214a726248c479271a22345997e2d20a11fc5f91f294939753344948f8a11aa2148a94b26e48c9393b0534841887f2a4bb)
(br 109
(k 9 29 0x4499226e4d82997f16f514b194ec38cb49450c7d0794b4a4a8e0f4b88692fc17e5288559c4dd570a48930f64849197e3249697614a4b448c6922c29c044a8e428c92941e4cb1165f8a3a921924784d0ee1a45f12505f246539422ae5246489712627c658539423f85392a0a892628e4294b2ce22c8d91514b0fe9695513e48c3497e25a1a48f2641cc509131bc26e538610ee2643f99a2924b429ca130c08f2ed412564dc4d8710d21e44c87f0de12d2926197f0ee26c3794e4e823d3714e26c4a8a51965184dc51d5922a64cc0931126112b18d3296538872e60c90a624c43a8e196918d32fc25a619492e61dc3788910e4e85faee55c39abe17e4b4659820648a612e52a2628ca18c32b64ac4a8791321ac4ac48d8529c11253a424c430c44a922b655ca589f14b4dca1819d59614509132e614e959360b69412361d4308c9b0eb29492944683f2461344a97e16529ca48c32564c4b98d23052f01fd5b2ce65c9b89bafe18cc292b29c6a52f2de44c48c8989f2564dcbb0a724a5d4a58a5ac64843488b2925f8c149c1631924ac514bb2fc4796f1494bc9385d89b8ea9694a13451ccb2aa24e348a48a1ac232c959731365089515f33450c898931a64e8b092d2565cc8998630517)
(k 9 33 0x1e4308b311e1cc3f84984f857d693349511e1fc4b82b29c5e4a30a52465392b10e1f47922e0541589b08228cd086d282428b4aaa0ce6a87109f274688539791a2354598592342fc34a9219a274ab0454cd282b49670790bc209171364942ac429a25084a8a724a2748a9820a129c4acb319a48c4acc11240ea5284a97e28cb888d22a274aa8d5166504558d156408f8c2514a5524389761260124e85f53f0125945ad4124a15c50411e8a9430f2214d104ec4b29ca088a8d24683f8a65241bc26ca18a74547d05f8fa4a84988d2e644cd50650bebca8e27e0a71bd4717e1f45085593a1c84e94a1ec1a229d4711a1a24e87312a1ec52a3e28e57c8d91f27e5243da2e3380d68a97910a23d4709663406a45c5384b2b223c8fa8e499490f625c5916314308d0ae534a085f11e1b5131ac4d92b07b24c4ac4e9131e4a289f832a8a1554fca0a2a668af84f21418c12c478d65f8a289329449c1ad1528c9f0ab13a11e1fc378a68653448f917292494930cd24a17c47af225c0656a4bc8d12aa15c4a87319c594590da10415c2f29246813cd09261f44e94a308378338fe27c8f8a09251230941c97e11b2fc8992b4dc5152725a1251fc538730de1b42152d13623c494930d13544d03397e55c9592127630e4f87b24e8a833a2e274bb2a414c2245093e56c27d1f082194438d512a09e58ca508907929443b0a13a3b97322618b10e528a28f21a4b89552fc13a379562cc58424cbf17f2248a9822e422624d372761262ac2b86f0fe14c890b2a824fc49ad236e9797109fa76988b4ac227eab88992f45c55d2112147d2b34c4c8c9))))
(br 95
(br 101
(k 9 27 0x2ee14a27ca98a3a3661cb795f4b427c4954709ea18b1a463344b91315334ca68bba562544ac28cd110e17b262a38f32aa4ad412d61312ecb115627c5395904f92d14a245931e621c8a97b0f31e47494918b47c3a52b2366982ecb11925a4a48970d134c4f88aa822a434ca528ab7846ca90bb2c4668a510e1a4b58c11b62545589f28a524539411bc46c46cd11b654c9594126c27c698a525a46c4d8698f24c4504c11a228c2364d92b2be54cbd897146548a099236d254dc618bb8699890925a4549772e65ac8d88da9257c609610f29695d14545428213ea48e934c4da6e28e1525da862825eca294336e26d2b45cafabe749221d44d83d12618c6a9691561fc4a85186aabe2be698f21153357509f3042ba699621622d23a4cd11a4c4608d21d22c4150951a6208608b11d2186518619aa2ac6d08f92a14652a92146334d10911560be468c122e1f4c909b1461152caa397726e4684289194e4c4309495740ce4286514e359170988964b89511729428c9f0952c4a90618d151d1b4fc334554a3a463a43a8c92d25945348a9210bb4c462c91a8e4ac9b94e20cb985daa646c20c53a9215254c5299325a4b85485d2466743f8c90da2144a84a9aa2ac969465144b48d89f18219c1fd130ea08f54c18ca512d27c899760a909f2ed4709f514c914e2621131d25cc7f2362943a89f11f2e627c96976176668a751cb395558c594b39460a95852b1534dc6da4a2925149f8a3ae68b84541fc653025a4bc846a42184a69524dc2344197621c2a4850ea0652a4cd1154c4176479626883a49f0c64b49896929a234688479922ac5886930d27)
(br 121
(br 143
(k 8 28 0x46d653425ac3a9552fa50c9288d96b28e264c99133165b4b48bca8a53ca995f1a15ecbeaa21e4092548a39d6594caa5a0eb4b4ca97d22e59c97ac617625ea497d12ab882546128e2a49791712e6081bcbea4a4dc54d2d34c25c6996310a5548d8b59d61d6a395325a6553f0689a658c978b11511a25d8c112a53cb88a915146d4d1992f2668928545472ce5944ca8a5bce498118b6a44953718657cb59432fa53c1d469a924fc4b450d372d62ca17229525544b797d2be53c5553f3ac1733acb29913069296b18657ca79432c61d69f87512a34ccd13f2a2b489b8618a72a275a9a2f65cc5156326e1a2b794f28697ab2176b19553366443598533e59c54d732fa9295f0bb5ac3ad8104952d5eca192e0eb4b45cca995558c3c96d2cec997912d2a2c382ed492d257c379875bc2a53f12a24a668a4a36192618c113f34c2ec529515352114d14534d2b)
(k 9 35 0x12e14e294d30eea495308518b24d4109baca304bb1415ecb19470a396b3069b8c11a2254598c9052a9e324a394f22e528c91823ac5589b2de1a4a585d54f296312a295222e684b68da2cd3714f1aa5d45994d6042eaae94f24c2d652c64a6e534be94f28e9f8c312f5054914f5c4b18b146c5245252f55417649a861650499a69bab21a45144c9871525bca7a8228c758672e2126524618eb0de294b795d29e51d1b027d4b28a42a5e928ae94b22e24c9ba261a633e49a5611b033ab21fc308912de978a712e264758a32ea1e4698cd1aa305652e26045053f1924ad150a796911216449499182236a68a7a824fd372c629cbb852c5053f2642c9810892947557909b9a65c44d91b15658ca18b99765c90a2360c12b23687f1a2b284730e2c4338972ee2943b8b628e8a852c9fa366846197d2e254cb597714e27ca18c152426e26e66aca89aa225606929249a82b082cd1b2821644c8c11510a694a5c4a992f1846194114b494608d50ea29cbba9244ca392b22a988534555a111b1dc4489fa825aca8893524ce8d124a44ca992b302908cf92f0a3a4a324c88553121843a8c9ad2604da971262584a88354d12c45289794e524bb2be0850cd3f187162494349493ac28a9ba3626e122689a630421c5d8772f646c7598b27e44c970674244608d1684c193f4dcda84714ec98648b14944dcdfade1763a98d1372aa164c59133225b4a2aca4ac4ad472e2484b09515ac34c25ca330c51451d3f37e50c5fccba4a13e5396b2a2a08a9864a961a6a491b17f51c6094527e13634d3709709946c538611a628a588a29822486483dab2184428be16234c528b30d21e46a8992e63a92b45d2d))
(br 117
(k 9 28 0x18654c2953f14916b27e28cc599d07564cb3a8e27e3344a8a527c85149514c79432820b4893aaa428c1595370c14c43043b8a99490fe52ca290a4dc5891b5cc5cc4fb0226e2345892115250c609761555256324624614a2fea393709a1a43a8db494af8b30a3a6e68868962292618aa8b922c25c938a2aaa22ca48b926418661d474fc2ecc115924a544a29550fa2c43a88528625c5c8a527c595632829697114714ad588b25a68c494b91622545989f12d61caf8c312d3442954f2d625aa58928174972de5dc919371825c895166515430b9112514749792342ed692fa12aa68a3a7ea8850d251512ca34cb49793425356328a57c51d3f07f30ca7937524514a495549c2aab588b13e5a4a689528a53c30eaa8b150c55466a7e5442cd2710614326e928c31061d4a791e0b15157104891e4dc419711372ed9b04896b4fd8d28eac8a3823d434fc4fd6b13f544244698970852e460a5a16229460abe25a5cc4b8671662a4588c12f253cbb046972b885556b1562ec608b314a1ec4794949c4fd4d4851f)
(k 9 38 0x16b4fd2d13214e9283f2e623ea78b2a9a23e958b2a825744951b0c9a7e4b82951f3344ad3119250c3c9732563a56529a484b886912e304bb9550c12c65dd1f1b63542b2699a22ce514951922e434c25d5922a574959621dc2e625cd30cd2146a814e449b65286d96228a648b92ec4c85ca362cc5589b2629785fcd329e23e8d8cd2e650c9301b69791b494a289b16622ca98c159464825ea09a615934d4b2fe1a48d9610f226464a5a12f1222e4d33a424c25a69a829584ba8614521449a7e12f51474a3e8b858c4786712f13e3241d52d36ca89212621269f94a1a44bc772a647c3682d92a22c45c9f8a70fe5443091b1761743e8c912a50c8f98214a6a83b8609925989b15626447cb95240ea4987907e20c2b8853161dc3d89f30e294898aa92e51812644d9b2ec9582cc499132b261cbb14eb28429a22544c86925a256093344668c104f893146958912f24942d9590d62e4a52360dc25897166b285d92b27e52ca2a5a09f4b53112d236a481dc9594e1a44983f0f623c4b8955dc4ac96a266991f02e42a94e2cc689a62541ad1f2822ac5185ca92264aeaaa0ee14a2926088f24c1f89914e1e43499226d370539123244bd491821a429493064943226304bb45c214d112a2642ec9696226c45a8e25a32410a3248325e514aaa924dcc983b9661164b9131a248c4a8b113229234a4e0cd12a2e4589a60a74bd1f11e4c4a186712f4fc51820cb94b48d8748b11724b85ca922646494724e618a9))))
(br 139
(br 83
(k 9 23 0xc31dc6888d2d229e618bc8e929218244a5e1066bcc99575fc25ea49664fc27caa9962962cc9f93b08951460860a928f827c27d495fc8a94527652cbda6e6989b0a09a618244a56186a38609921023a4a49721665485046691f25e4dd5915920ca38418a126ea585c986584a18b312f1964ec4d8508b352d491922a49397629e29ea292d17f56c338c9a5624aa18930a0a9e24c4d92e4dc26e5d8a79a629ebd8adaae1a66692b1572864ad6313616674a5e12d52c5f1962ae264658a7ab258825c9d25a1a43c8931962c48f36c4945c8c125a2cc2e52b28e08336cbb0f61626a88f2b650c6489b24e458a78524bb0ee1a46191f4bca3858a5a2aea195b1960b118227496a96505371450bb4b5610a7a9625ab096623e4592b3cc52c34474a8265cae95f2d229ea28aa9591729b89ba7e0a12cd610c3027a8ead96749c59c8f9120c321c5c8124c35652d061a5a28e9388912a2946693736c5143452d23e5889b0cd1223044e92d11f28a438f326e2cc548b92eceb)
(k 9 31 0x4784e94524a6491b0ea34c9b92f23e106a78658592ec2765992d24a1666685919250c4cae21062ed850911945cca48e912aa385d9362c232448832d5f11e2992f23e264c289b29e608899252925c859892a3e4b4528950d23a4509412c42ec2e45da5e46c3289928623c4d947166324c30bb12f564b09120ee2262cc53cc90890b3524a11275844bd2d0b25d869ae617632895075334658599821664c8509362aa60451d592362443a91515749c9b92d2c44bc1fcc9294db047cb11d2585550892ec22469a921492844ca4a294236419722a430c5c9aa75826ed4a5e5bc4289b9664fcad89f98657c49943125614166ac94912f26c4b4eb28e2bea196711e44d730c3176b08ab9490f23045489ba7e254cb0b1172698a29491594dc608a92864fc65a3e7981a2ac8ae99608aa99a125624ca08ac9d20b4528a1096234409a65a4a484e87f09d12e1944087f3a4a48952fa1965289104e9a6268409420d61fca099a08d3a54b0e930455c931a25983346ec9125a698ee5a489ab22344e8c1142524112304529a63448715349c34d610934aca592f11e2ccbb1361824584085da923443494730c4c85885d85922a22c9f86b2e632c4b83e8910ea224334a52c4b48950cb1664eab2584514c11861a44c821cbb524959e60b353cb9850a4a59c8994125a25a494d10499664b4c111251c524668b32ec304969360cd2cc4d88925a2c4a53ac0a6162658929d65d8c5ac61cc3f8b0a4e5cc4c95f296524978831d21ac3c93f1163344b95213a2b21dceb1a25c8ab8b318249c25ce93249f))
(br 160
(k 0 0 0x0)
(br 143
(br 79
(k 9 29 0x1252ac64ab293832a7e5147488714a2844a8214d12743a85daa220c27e6899a0ae818971623041922844ca9e5cc40d510e9304688b930c30c13a6195140c528791922a44c94f16255c68a5619613a52d592422e45d9661d223c771511513a45453b25e1765288105889711a5d8cb16619a3c88112a274618589a253cd082ea2cb0a5552127e1d2a6ab21860f2a7ad214f3a4a99552762c52b25a0955a4bc8d26982ec194d330caa92512a50c4197913217651cc115614a598b90c13245486b196a48348a915119a59c459572645c92b14a24ccb8a8a9e5ac286969a214e29a348a9172294bca4219a30a698d114222c468ab16630cc98691721e44ca4a0d64bd493cc6ad251a61494913a2044a8a511a3042ecab11620c2b829e408cd34ca707e2b23043c8771065e4498a51162a8870aaaae3cc9f90325c3356b02b1222742a8ab10252c9f892abe688689522e43594724e2646491214a1d219c608d353c548ab13229c458938508b91dc4c94728622c6089d30c30c49493982182908a517f132598ca14f34c3ccc3352294aa9430d621d4906b30a1dd2d0524a7149494c12761e43592114222c3e899162254428752aa5f45295903e97666912166274bc8890850ea4c8d30892ec21ca90993345c8b1344eb)
(k 9 31 0x7487524a354588c119a2543440c3164c2ab2304344b90d1684d30f21585889157c07934c9114a684498ab1943045889112a3345c8c4abe448a6819a698d52ca21d5124ec5a562aa2a2958ae2ea2ed47152242648818750962ec649661765a4a292d2a21923c8ac8a91921923c8d32be6884890e1525887512a2864fc5d8d325a5152b1d265829a95989296176ac8c3151514bc925025a56598339571dc6a4e934c5652d1922a4a194724e418ac83a8852749902d25da9e254928930d66992727e5ac53d6325a4dcbf947192554548cb524286968a924a4ec0ab5dc4ba42224c096d13257cb38b1276aa96512f2d2a68be95534c59c92a6e176a286a921276594aa852965544b586888b2a296864a8a0d12c6544a1a42514438791322cc588bd9529285c8d313261ab253c4a8a78a79a6a48908a3977316514a7a06959e615553c598ab2be2ec32850ca397d2ca5554f4eca282ed451869194d15949c34d370d54b451c9f8bb25a4dd690514812ec5992510a1763b8609aa2c6698449620cd264748f31624fcc361430d6507a174aa8352e24886108a154928850ea19c244bb1212ac248a13125a46988b1252a4348458d325a5c8599252423c86189917666869962688a794727e50c969372aa1ac49487524eb))
(k 9 30 0x12d14556c9892129a2449589f068abe3c96625ca38b08d2166274c92ce2be548548950a3244244cd24227cb115f15f2a48f0649662b864a6e13e0533244fc750a927c48aeacb8258c30a51622a49f12ec28495210c930c651250ca0cabf92112e3249b98216357c9b85755f3252b32c16430e6592319a52cd124a15298864ac22e47481fccb1dc959764bc16c4842747512a27d7505728e5142b53c1d42b6518ee2cc688648ca2546092b2642fa29eb295530c0a330d9729e57cb18ee4b453cc10c14946aa921763241a41a49d2926595622c4182c65d96113219d490c92cc57c61a5a614958509a216725627ca589ba4625e96976264c984f55c3447911607730cc992e0ee1d24e8652b64dc688519324ac3c90a1590ba584c289f0a1214bb0c2164338951a22644b8649461e44592d2562d8958d20bb13731620c9193aa79b10f25144bc6713158453cd117f56c3459b1494b4c2a0607f324b194d1d2284a48970c928c529370be658284cb24a294349212062144c96317622ccd0a396325eac9311d21a4515031421f44b8c329a60496921256589b60bb13aa7897ac657c564cd13e2b22d2b39490914dc514a68951221d4459472c23385d99a1e468a06176908b0a560f2ad91213b5644495731a5e4b494f16749430d4504f986a48349821126d8a79691825d8a7a420d12ed310ac8b1344c59310f25a4a48db1669680a6046af9226183f17206f18230e619af11681a9e27cab98b2462ad470819762cc4787f1aa57c9f8b91821764b43c95f27e2c4d14dceb)))))))))
(br 138
(br 160
(br 100
(br 129
(k 9 29 0x9b29c688448ba1b4054530a733466c6f0fe048c9b1429794b15650ccb94e05cc892bcdb0a72ac36c931731692242f89794655c9b12f1fc2249f0af276afa6e1352e648caf56c484d12466543f94b59cd798b13e5e4a295b2e6418b594328e67c4bc9b0af5cc4ba9e13a4bd1309795e5982c9910e2181094d6921224598930a72425c4be8ba6098e13613b31ca3a5e28ea796f46c45809f29d2f2dea7859a263169d89130c36c4993509d3042a4650ea14f4eca711a276598c335c0ea30ca187f0f665c0f64489d10e2a4a71661864d8578ba1a2388a34bc2424ecc593524630c3f98e24c4b95313e58d4f0db2446088b2ec14329c379832f25cc50cb329e30c4995e1fca994b0a748c4bd352be22cad9572367984dd2132c28e57cd71563449ba7e14e13a2acdb13225e618208c128c2aca10c32bc29663a76053a5e6189d98224caf8832ce52ca187f26eb183f9962769f89ba3614e13a6d8a315e4fc31c751869a857cc71213042acaf0ea53ca38aea7658c9f8a387f27e56ca7a364486593b27e4bc9a9520c230c9d91b35d070b18bb09d29c6185d8b32bd2f1163164dd3f04c94e62c574af18e1ac26cc3051a9e59821c9b30259cac8cd0cd29c4dc656a451c4d906918578a3186838d703fa465bc9fab60a715227c3289b6a429c9d0ba164c8a4217613657a3614627c6b94b24213e5386118e44846ca313a14f5bcad9592bc5649b9760fe2746b9071460d4a95cce7)
(br 121
(k 9 21 0x92a9e494a99ce1329a855ace1a4224a10b322c3b8db0bf4844fccb2262264b84988911a59c5792529e12e30c3788d1dcd714f2b6304af957152484498db2269d94307702fcc384f1ae46cdb22436c531860ee2b650c479b64e87f2bc274579ce09715e1fc3587b11a4e8ab13f2fca91672842fc4c8a11ae0bc3086b0d728c738c1152124da96697826c2b8509662fd2f31636c9094b2a648c39c59caf2a646d251162dc659132ec57415e3b8bf2f61572bc6b97b36c0eeb18db28c3f84d92e13b36cb4ade9794b0c6097a76a796610645857a861765b94e13533662c4595e2245b8d72ce32c1fc6586b2fc4d44953f25c32ca1b021351225788b296604658c12fe234274a736c2fc2fd4328e54ca5857996234bb0a7a4a8d88d8db19615e4e86b15228432a8d99a29e2fc7f11b1cc458612962e69f8b72fe29e22c5f93f1dc6ec2788b30e1c461cb309b1dc5b86d11e32cbb48c6ec26c39cbb59cbf8671ae67cbb84d8671ae2a43a89d0d6564a58832ceb989728a17656ca5a9e50c2bd1b4bd17)
(k 9 31 0xaf17e15622c4b83f0e2264268831462742d96f050d8131e2449a96f2e626aab89b8e6578a18bf0c61fd1b2961765988345c0c2345372ee26e2245f8bb14e8b9550af2aead8669731464c831c1ba6eb28578a74ec26c9d24c2ac5ccad95e6b92116316635c638398224af45ca1ae62865f839aca28ca5a5e54c31c0e68baae5bca98610f622cbf88316622e5f86b1171fc558b797f29c0af17e4684590e15e4e8c72de184bfa2e2b63f95360451807a16c890fe1ec358b32fe578ab176184a98a35cc97a4613615e538ab0e227c3f8a332cdb1812864ec4d8752aa31c4ed3f0ad9b650c6587527eb994f2ca618234d713a48c9d86ba5e28e5d89b1322dc658d129e8989d92f12f5cd6709d4ec1fc5f0e24945d86b912066b495e3342245d861196274c111624d1704ea2e4b861af608a5589f091045aae8997e176639b62dc5188989093a2243f85715e9f95329e3b824d13196548a1060a7e2443f8871522fcb394726a4dcc09212d25bcab8cb0cb52cbb94f0d4b02574bb94b2b653d1b024c9d86d14e274b39466d89f29e45c978692ae28414728ccb2a49fac60c136c9a86d1861d4564a90db26a4e86909d2dc50aa627658c5494f22e4fc31c6d9212d251c3f8a92de978ee0a32b68d95e15b2bc9a8a5a3651c9d851ac61b6aca868382e8cb15e52c4995329e4d4438bf0772c623c538c09162cc188490e22a43484dca11b428c610cd30c55c4845f92f1262a43b8712ec6184d99a4fc05a22d6314e20c1d48f0ae52c548bb28c910b318e61c5784387f0d61b4c388317e24c3d88b6646182eb6a186488598920ba22ca905d194990991352de23c3f8af29c11e4d8a730c4fc6b0a326eb993a11e2dc28c8b14e55c2a4bf17665a4627e2a50709b04193628cc897f2be52ccb98e30c458c599626e5f85f8891963689d93735c1469b93f2764950746ce7)))
(br 84
(br 121
(k 8 31 0x5d82352f1ae578b78eb2a652c55c671730af24a9785789e54ca58a358c59d3112f0fe9f8b9a4227e898979ae0bb22e4fd571d6248ce97346c58c9f97b2ce50d252d25dcc58c1594ab89f1562966b8b12624857d2fc1732ed2f1564fc4b9131ae6a85799a1823496b0d713f10a2bd572425b82bc8d97e07f15e2ec4d97e5bd1716761ca58199aa1662ad3f09b16c0e85da4a22e4788b19a2742fcb71d61a451a4613f2c44fd4b19a31620cbf07f58c9094326244ccb0cb284136669231562c4ce9251423ac20ccb1464c4908598cb44c5d8d524c27e4d4d740c29c9793f1262c4918cb1769d85f8eb15e2ec59cab2d654c4f84392f12e4fd172062468d8a11261312464dab622c16d3b06d2362bcd50b397e9088d9ae17e56cb31232dc4e83f88b32ce7)
(br 117
(k 8 22 0x2ca3e85d2627395f29e2ac4f96221c10eb18218e7244af48c39d4b33212cce8ab30e20ea184c4b114f1fd1b16327cbf0185072c4d50a3a3626e5f99a0a739d0307f44c2966589f45c46c5794324260cb595320644c5588b9ce598485072622fc519132dc0834845f8d50ba3349288716e46c9a93151c48d8d1212964c4bf9131649d91709f2428393731c08d2c4329732bc4f94f05595e5f8a328610e639210c744c2a68bb161232bd2526222e9d8a793740cbb)
(k 9 30 0x41c5cc495172fe4ed4b2c25545d9961ae9794f2624dc2ec43826c658bf58ca39792d235c1843e9560de4389939c10eb1a0e5ac2766b9823441565899a20e5b82ec6689732c609172d61acaf92529e4ec438af08b2ac5b92612f35cc746c58c2c273a0e5546b96b2be224a7851d1b2fc978bb0b13445389d96e23651cc728c554236979670fe52c4f96327eb293114749451cad84126e5ac4b88313eab89d8c217e5955f0d24d44ec5d9371731845584596e31c9305ba7e65846c8526a5ac46cb711627c3f86912616ce693712e32c6f44c2aa1068d92141c9894f26e44d5312f236254b994b27624c44ccb26e5545089915e2365649286ba5e2fd170da54cb309f11a9d88720cc586d1932bc35d6b28a5944c8a3a361ec31ce714b18228c458a72b22bd3506b98eaf89b96611331caf95654c0cea391b1214ec9b95315e6a84c4c711b1690ced48a11463047389715e29c29c9f51cbc8b312258d2f1354fc58813e4d93f11659cada8e4eca98a39062ac488c11666689a92f16239d070ab10628c498b491b2ecaf84b12f1649887b276634839a213e2366399615e5944bc8d1594ec5189798222cb195320e32c6b93f1075f55540c2d221c3d8932624d46592531c9b95314630451cb4925226cc8b12762cc51cbe9552ae54c9d8c12ecae94b11628e8d8912fe58c8b8bf50c32c5b88195e31c26e8d8ca93a196b188b09b1ce32c4595e0ce4386596e25e608a58b12fc4dcab51c16c4e8a72ce264438ab18e9f8b1af20589ce658651322346a8499662ac6892215e236b1a2e23615e20c3683d92f3543289313a29ce715626e5b85f9961964697644d23)))
(br 93
(br 188
(k 7 26 0x97825eab9651dcd72063ac5595313e0e69b95e55453c57a461449d0651743a82507a165274798d71d614441897b5a564918bf0ea1748506da2e35c358a329646c898c72341dc8195911e2446d12f18e6b4ce8d71e622c3398d2fa2fc75a4224c9283a99a3542bc2365795b2ce25c5b8a313a3cc8984989d1f4db11753c6a88311322c3189b93e1ae6986ba0660846c9d39c89)
(k 9 39 0x4211e6a4b089329e5cc45c9b09311a5f8c31aa1b6758cb1172dc1644f9ce0979aa589222cd5914213a48c598bf196354a898e08318e39c891aa2cc65a062d26b84bc8b9622dc918eb0d61dc5648f17e104418db18e154cd0abad2484659532464ec619251aa2c46689117e89931236206484d10909b645c739030109b640cd319a35c5f8d54dc3b885242664799032464ec34c594db2769781094226c5a4e71817145a4d709f5542bd8d0b20da128578c7206134d10c70f4674552240a82d1951445a4710fe15e1942985d16632c6b8710fe1440a82510a468cd0622fc274911aa2c409022e34c771aeb493b24620c890ba1ac5a5130a22d23880da898d75a40c99104a21c2e86b27648cca80dab49120f42a99104a174358ee4c4b08410a22d2388de2fc5885648907a215211aa0c44bc9111754c11525057ad2668c31a21c823c329575a4508acb022d2d68b4802584024d10ba0140a82501a0799a65090306da5e48c8195e4ec738b31ae2a83a89d0646a4b49ad484484510c70f4388311222fc6a873962162668520c708daca3cc5096e1b64384ea060b42e91254c0f64dc9097310e449a64ec6589d9ae1b6654510ea30c5647984ea261449091a12e588449ce045224bf04d9ce6a83a8ae1aa3886a92216234ccd09d3444918202c66d8d745d370b98d719a5acb495322e6da3619a928588c12d623ca995b2e66992113e0b70feab8d744c4ec4698e13b5548b89d15535cb5973242674235692b2978ac99d22e54cbe96b15b48c24657b0224c45d1b16e44cf306d94e56c288eb1aa24cb09132ae27c8d84698e22d032246580da5f88199a56c978a71ae4496939c27c9099d21589))
(br 68
(br 196
(k 8 23 0x2465548b91b0e73ac9b9621ce2c4bf226106638930b118e6d8a888322e36c5892a2342c4d513a08718e9798220e1ce819232ac44c9f8899a63ac4e96e2c646c928ea45c258591564c9071b65643acd52420af3ac2c8ab1aa41c6d8bf2c428c3350320e36c2a84b2d245c308851561649513a242608608db44c10329cc71ce1d65f96b2fe44c2fcb70e74fc3ad1711713a22d070b11062346a89b16e19a739132ae2751b0d10252c52519d4706da0649440d131a64fc758e722e3549f0b715e27c438ab2b234c4987510a12a21c49a2e40c7389b9aa2065384bd132fcb09ae1732bc5386d85fa2e609532d622c758d312f18224c558eb27e48469ab622e6b8588d744c48c5fa36214818978e74ec5e435d212dc34c66a4a1ae2dc9d0e7354f3)
(k 9 29 0xa798e11b13514e52c27cab16944c4ea0663863a4218e9284d8eb2862744595b15644d2351c51d7f1624fc334b4a2e08bad227cc72ba5f4c098d1262c4aa96109934451ccd2766d826c7599a46c978d51035a4c093b39c40cb483ad552b652c9d93524246cc71ce8388182144f95e0af2c4e70c141c90b323ac6a8ab13a44d6316334c2c64ec4b9212866e48b88726c6988d3522c45389d15622e608d5226798758b11823342365a4af24a55c5b981246484f30f324a48c931a62d212a518ab30227c759ce5f83ccb109205395e0c9692466991320e2ac4c89d0dc969274839172fe13a9a98e1d6334b297e2fea897d143117554538972ba55c4f9136046e4c0a760f3555210bf1340a309f5fc3b98e5842588a4287990320e2dcd50e70bf34c559131d666463a4aac8334bf1d635491042aca5644397311a26a2bc6098e58c538cea962d24a88d8a310e234a599d29e5cc979e640c738932762445f8d535c44d1b22e52c908c731a6d4a98972dc418752c648c7586989799a798419260611267997e41c48ca71071d6132b19a21952ca2bcac8a71a24e88da0e54c1e92315720c4f8eb12a6344996317e5587591b0773349105399a35c83812a7999a31caf1d648ce70af1631223cd2f2468186d91a0bf264d5035c12d353ccaf13e54c908a70f344c4bca31172364988da961e61b646cbf48c9286b9134dc1468d98e2c635d070f31b64bc41cc740c41c819812ce6a4c697f2aa44c9292f26e48cd330579))
(br 107
(k 8 33 0xaf1044a8db2744682093631c0c9512624e857882134228c301213a0c85d0411f431c9b0c44b8250d6a622a83493e22e1647107a2140ca9a9652425583494e1443086549d2c24842e8988821f4558250aa70413a578d30ba13a4a88709d29c3e85b98631c4b8ab6a42ac7107a1442ac610a44bc8989526e39c839030a24fc8db321172dc2085d0e21ac3a9250fa242558510c21c8584cb2065cc739c10ee31c9d8510c21c4468921352dc2dca79164fc27cc711a25c4bc9b94e0db2dc4b87240c46c9795e182388510cb1842b6584a593a4aaf213a46c9293f26e4ec898852f2c48b317e28c488d5)
(br 180
(k 8 18 0xc329632c356a592f2dc32cf312f3443ad1306594320e5cc6736c41d2111b0af3cc9b91320e4848192a11b22e484af26eb185851734c25e79853a0644ccd11318e3cc2bc5ba2e39c4d4eb1134c43350327c13e2bc618d112a28431d031ce28683a8e3cc4dc8392658cab0bf0bf2bc2fcdb14f0c750d030d12cc5b8bf8639b68388b8a3a863cceb0ab8cd1aa30c5194b51c799032c6898ab1b629e7595f2b6544c72ae45cb18bf20e2cd370f313e2fc8b98716e41c4e89b9d6544459ce1862fca18db20e2dc738b33162264bc83ab65e4988339aa5cd1b2640a140c6d91720e344c71e63ac2362ad2f1d624caf10a19a17e2cceb0c740c334e71e64c8d50c709330c9d0d148483063a6a1e658c358ab20e2cc4f8b717e979130f32064d44297d35559)
(br 188
(k 7 23 0xa9a6e52c9295526228c4e88da5e40c9f85f9ce10646d9909d31c5b8488bf0c3175230c325e4d4cca0e18e2fc61061ab26a8668598b715e4dcdb30453c738eb1034dc8b93e1b63ac4bcb898e8984983b8fe1acce95b0db45c5388b1461a422e194c12a25b8eb13f2cc544c30aca5e45cab8c1354564a890a0cd5dc978730b229ce711727453d033cc99)
(br 196
(k 8 31 0xb2001164f30fe4ec06883304304cd155274368d48ea2144bc110b72aa20889a3656c9284ea620ca44c53903064e089b8e718631d034c475913113554334f31312fc0640d13a1824686097d1943e8798da226429d90c11a4498011311640f55108341d99018e75a4636d4720e4ecad9452fe1b69289d906274d69a21362fc2465f93b24a4dc5388512e4bc4e9ce166638950bf18e6685f9823089783cc81832988e71d64949f2642a225eab875a464c4990eb51c31ca3a261345646a90a4fc27641a3611b12e4c557116214759e6604698758c72b2354668d31e62cd031961310cd0b12fc4e8820eb2c44e90627c2fc590ca4c8690991f46584c9aa214e7124c8961)
(k 9 26 0x8b0cb28d072c45f88506596239c6d87597e29cc683d10a554af22631c32ad494f39ae492520e2bd4703245c9a8712620c4dc9ad31a13ad896311717e36c9a93128646c8990704e87531cbf8b718246c57a5e4fc081a5e29cbf9251265444e95e6d8eb0539565ccac8a326c478591063050317e17e1dc8d97f3acc727e17336cac95b32650c6188314329c5f97f45c28481a260898bf10468aca5fc989232dc23625e588ce22c40d351352fc6a828cdb3049f8b741d470dd9362cc25e618b713a186918b31dc30c518c715629c988b365448d7f22e19a40c8d9d624a838d50518b71664c4411621b4bf08da8e1dc518b273b32184990234db08b39c3694716313b4949aa0e14f30c9aa060da0287d164898490cb26a30c979132066a9c10e22cc6a4cd2c227491056cc317eb19312464fc8988518e69845cb11b12644299131a6041321c4af1210fe4d4928eb19a5f9222cc2fca713a1320af12a4c9212fc1c4b30af28424d130bf32c5384ca06605991171b62ac690428a3264758d3036cbf2761c499099334508c11d62cc6989d2bc658ee0cc99a4c8c112410aac96e17e3343343acbf53c29ca116627428cd516e1226591b39c0e74bc5f932304650cd0dd8db264334b70e22cd991d6234334588872ae5f9810c20b73344919625c488d31824844e936584f310712f5644bd1327e304565311a660424a839961329d8929ce1b69b807729e988a11e63ac59b321c4334e7264b0a0613517e564738b72a64ec9926e30497a2e1132c4818c318e90844cb124c9f)))))))))
(br 144
(br 145
(k 9 30 0xc90a32a457a6e5fcb882bd474acc89ce57c39d2f17f5b4b989baa63445c87398618e39c418cb0d117258cb3a562c6bf9813225c4b996d3ac2255b01466048d1a2d48b91826492f0f22545887116e3ac448a953c18e4bda91d623c9d95f29e56c60a961534dc7594f5e440c979b629e9385e45c8a94dd1313b29e6989785f92f5dcc08b32da15e9d95f19644cb995b2f279831ceb226a18b381869daea52cb58b330255d4f0f2244b197f1162fc6585fcaea76104e09952a62fca58712f25ac206a38910a70e25d88112a14e448cd1d625ea58b10a71bc2ecd517e0b261999126a79ce2e652ca994749c17f4ecb595759c5f873a96798d30f329e1d4429791a658ca3a7e206ad8db13b30224cab93f17ea18b992744d5916309d3445f9792d65c42ea97a9e14e5b8b10c725639ca79733ac66c7399654c53d4b1031ce204b995711251c7d14b22c5bca5ab213a2bc192959ce5ecc9834aea57c7598112656cbe8cb30c18e819b629e4dc40d2b34c51c579e628e1d6a78b30e74dcbe8d114e604ab8db49c5f4938c750c2f261a7e28e4dcaba26aa8958bf26e09d31c68955296448738d55e4b594f053c591aa2ccb189d39c44ab21473a54304697e30cb582ca9e54c1e8b71aa34c685ad10658c899721ce5553f09d3cd51)
(br 151
(k 9 38 0x16b5544ad4b14b5645757314b4c45d97f2a659cad9370d34fc2bd430c34ec2ed570c32cc538ab2aeaa9952ba57cbf96905394740d2b2ea60cce93131e1bc5793b2b60de4ec57a8617230cb301b94e5d93f1035cc4ece710334cc709ba06bc81ce13a618aa8aa334af8c3a96ac8791820c72ed310bb2bcb18aea560b31366482a8b258c429790c33a4274c11621ce58ccd2625a43c8d55c430c3795d1aa224588b91d26b4b48c214e0de579a68195b031ac389b172ac93113e2ec699a526e53a76a7858c335551592a42c43a9ce162b88ab0c75743c8ae9a6354574c10151722343a8b119a175310a72cc17229cc71865da066247d0af2dc53c18e5ac6699b30e818ab56453d5715958cb797b2b615930c40c1a663ab258d4f3262ed4b1032d6378548b184fa06aca8629e5b8e726e0c930d3b47c30c52cd32fc40c11a818891761f4408791a621440c9d162539531864ec988b32b62dc5f92b36c564d70d34940bf30ce715e15d2fca70bb4ec51c6f0a72be54cb495559c9f89dab62b24ecb397b1764fca59690bb40c3087d50c4ec2e46aaba6b8588a70ee54c3f8bb1122fc2b2b1a8e694cd9911435542bc852f62de7394b27e92851c59c5999b2bcaa89513a39c53969564a98acade15e3f8973265ecab8c38bb40d1f0ada962ccb390323e1dc4d8db5e4f301743aa0652cad98e224488d09b616b28e5e4a9b421e4588911b6dc98924a192244ad8ab16629c9894f29628cbc8b91aa31c549575742ec6d90a2ba9d89f0aa8b91125742759531c6993b13e36d2b0a947c554b70a96b45f9a21ae29d27)
(br 157
(k 9 31 0x4494f29ce7324b18d311657c12b29e469925799111e1c43c8a790235c31c8910a1f435c9540c588b71d61924ad270c934457c24e659d644ca90e724e6a86a8959ce798ba90317635c4dd1316334c648f329e5c81662e4eb2ae4fc5b8c318ec38b1a966c43cd730758c747c59ccb1765d4ad94314b5cc1dcc35ac29c448c734c30cd70c332e19747cc9039d1f1666697108d324ad8a917255d850c350c2a45c98e0c947ccb07d1121d4498ab18e52c189a61e66ba4a24a34cab8c72e63cd130b9a2634d5d0d3a8e39c6982ed1f2e62cca98a313a55d712fe2d6648b727e35caea9e1923ccdb1360b10d76144594b2aea79a936228e15e6b8ab0b12cd8714f18e54c519b91862e49b2d614b2ae5d45d8d353c518b914f35ca7336136be86bab644ce094340d5901862c5030c425c891723acb985ac5c90a2c4619532865d51f0668622747d2baac8a799d2be2e46497d0d2184c887d2a43ccbe8be94ec4844a6e3445c52b1d2b682c96d15e574a595f2ae2dc1e89b29e11f30cae881a5655c47d4f0619ae898539962dc53cd33a46d8be9e617329e8f87658557c4d8c3afa36cab8b705c986898a7aba1d6b5ab21863cc5796b4fc6a47491f4dc334609751aa124798b162436c206c494e5741347d10353c8911f0a3112be8eb1e65c4dc88fab22b25884e8f24dcae8d539c1065c9a2a886b8c71574ac9f89596b44c35d252ba34439d4f0cd5c42fa5c9a51966b46d8eb1ce5d4b69894dd31)
(k 8 28 0xa388fab2194449270f3624ca96d2f255d3f0f35acb98f327e35ccb16620cbc96d2a257c4491352cae87394e26c6390320e15e9b89ba9e34c1694dd5d0e74c48f8c329e494bc8e90b99312fe34d530de29cb59632b65446398115e40c8fab22e4899d65c46d8a587988b49c619ce5793718e35c498cb172ae85ada12e22bd1f1460af186738b12ae2e48fa0623e608b5b32206838db0d49521aa32c8fb561c4e79bd2e23343c8e93322e44e9d61d65fd4f22629e1ceb5957186274588c1172988668af1622a45c8c12ae928638e929ea8a8e2269f96d4ac564b19b132228ea896b13e5b46996f0974fcb49812ce40c989572baa18d1))))
(br 152
(br 121
(k 9 31 0x55c63cac94726a2e62ec9d94338a57c619b515b4d42ed6709925c59da113a16330caba8e17e6d8668b91a6928a7892ab25895e03a8a113a4d44bad2ab9031a6304bd93b29d2f1355f4a58cb17f13b2b2a795f0ab94e978a78a358c4bc499a60c34d4be87f2be172a395925e2fd3f12f46c2e52535c30c9292f13217351c619530934ec97a7e3ac30ccd12f274588bb142898658575130de4949a9ae264a987329e3ac4b8d31762bc8d8a12dc26a5f95928e5ac929672b653c4b85b95e2cc2fca711632c3588d9ae24c186979572ce5ac8d8791164949a83aa9e1868195914232ccd0cb4ec0fa5497629e4ac5f8579326a854861a5e25ec48b327632c5d89da36564468a88a90d23546595d29ea98a78c30bb26ca998914e2cd030d5284b139c16e29d4719a13b32e53ab25cc2dcac8a728639c578d5264564c317315e32cb39136645ac50cc35a430cbf0b10a294b5845d8872a42c559186284264e7494929522044288711a2545089d38a6e4d69a128a2d6b697513e5c45795f1b61364c85798634c6916b1a6276274c324a5c85d8a31432a4adaba0e72dc54963296654a189d10e27c664c335a1765c8a72be55c39c4589d10a27c538b90e235430c872aeac8d317ea797914f17e28e29cc304997eab881b1e1a46d8b70a159c2ae2dc5fb3636caf0baab29d89d8a116e8984a9ce14e2fc738c32965cc6097932d3516729650c274bb15b29c4ecd30bb1dc264db0b91522fd250a740c2bce74bd0f)
(br 151
(k 8 25 0x17e3123325888795736c354a9264334a58a926e50d6903b93289887ab21b654c89af216b36d4701dd572ba5e4a5a1e2fc3493e27644ca594316626c8d93a1b644d250af1622fc558b32a650c5194b12b46cd11132ec2f24950f34c2bc9d8b72e444c8da4e09d43c8991b0f26b8c4899152574739571562cc6d8af29ca7819a579792866d95922621e5c8a39822766186996628ea7843c3f9362b2b983a92a2cc608558b30e446c6f09909927c9d17609d27c4182f36e63442967276234438a39361ec2750f2e42aca794b2ae5745389d8de2ecd104d947264db31c2bab9861a1e0ae6994f31e14ea389a9472bc5a54b0f295853c959893340ce9595e186598958c743c9b8bb2f218e349ce26aa791327650ca9906204e29a131217553c5394b2866b4b1ab214e4d8b59562cc14e28c558af31c308b30d62740514f2e42bcd10c7514b6850b1a3042e8b12a503)
(k 9 28 0x659671711692d62dc65b061c453d6731252d2b16958c49d590a718632cb396b43c928578a71910b167cc18a32ce49ca5a5628e5c8578933443ad792b209f09f5cc5d98711e32cd18d151d131130e71969597e22649c5d96329640c5895936c40d3f1a61022546089d06944c5c9ae0a951c9594b336514b18d32b2a182a52b28e0c35cc95a961ae898771021ec498a740c9588716259c578b713655cb917e02c94512a3345798639d030d72562dcb394b2a43c8bf53c28cb58cd94b51cb193f2561943b86394e2bcab93215930cb49a61621864c8af2066d82c4db3445654343d35039d351869597927e44c226879ae624ac8959b612b3ac8791328a52d570eb50c564851a60959d624cab87751ca889d0f243c598d111e4fca18b91a644ca157c0af39d273124fc3ad5910644c5c8d31275e46d943206a985d835ca7861cc72645895715614e73a0634451d134d451c284b1a26b587392754c9289aabe5b4ae9894dc29668857d6b15e2fcb79512ae7393f17240c9ba3614762434c9a87713629c34d592e21862ea3db120c72e49743c4dc5d54f2e63443b8b127c18e5c9761e429c9588f2dc55825666a0630cb993717653ce71660518bb14e5ca1e26c6a9752ce4dc2e54b182494739ae0c16246917d2562c4564e726a5d439cb326e2dc5d97324a3444e95d2a41e4539960ad9375ac6186915e23c658bb43cae9251ae6d8ac8544c72e45888f27e1e4598d30b92dcb98624639324ac6988f176574619b64946585c82caa2124308790ca1d44a9ae0d519626d592a51305398e4acd29912be5cc928d12964dcae8b916e7586b8a946c2744d49910f0c153c738b71562c46a97319644ca90acaea5f460ae2113264c30bb29e30c698db14240c564b1182ae9250c73ac2ed1b15d3442a52b6a53b)))
(br 168
(br 145
(br 115
(k 7 17 0x29e53ac2a995e28c5088110a2ba488b70892ec638618872c60cb1766192b2c42c53714f2dc1dca717e748564c313f21c2eca72764dca787496b26e1fc578aab3232c4dd3f312518ac8992e29299a0b113b30ce928a2bc3ad590f215e5f889176468264a315e30c3a4b795d15e47cc72cc32c1d54f14e5149a8c30f24dc1d49927418ed490f2b661cb589116e32cc88bb1426a8ac95517e3cc4194b28a494b88bb09d4d579)
(br 135
(k 8 27 0xbc88f1b62c653858b3263c11e588a712a3045d95e1a629c870d32fc4ecc31a9284b989f9962ee4c82f268a6a5ac5094f2e65c44698f3426644cace2f2ab94b18951c165430bc94534c4a95b13a14e6184e99658cb384eca75ac9294328e172274871255ccab89956413a5c88717e1a22746095e182539731aa2845d8cb13263847c9d92b28a27e3588734ccf94313255cb985529651ca79d22d65749594f1a252c9a9592c65ad352be1c92e53b332644c49610d6514c32e614e65c47a3e14e4ec4796218f29cb588f4fc31ca78e923e5cc68863a563b8bc996354a98638875dc5656704ea7632d472ae2b66da061a62eaac9453565842fca72d614f2e4d5161664468698d51b632cb097317ec484687b13236cbb8b7296515790b92b228a69a4a09d2e44089950cf3)
(k 9 31 0x1a22e4ab9872e22eca294b2d63a42fa9d9832ce2ee9ba9e5e49aa063326a8cb2b26385897e54c4dd130af58c48815611e142a78ee74989087344c72b23346a95316258c57451cd10e6184268e91162ec668cb2fc2645f9461a23c85baf217e11e498d11321ac3c88b1022c43d8a32c62ac0bb5dc558b12a634449a6e578b70bf20c234c307a354b90b1244eb1e61732ae2ccbf1222846a9ad19a22c9d827a9e5b46595926a5acc38b71a2274a98a71864dd3f12b2ba53c689790af2e44ad3f2c63cc819712b26983a9a631c5d8cd18214cbc86513a254108752be5c4a72aa0c73a48d0a71642c4af12217209a2444a91a5f86382e4d13ac344bf29e35429d351892344ad6b24a44853ce90a72fcb58a396b2e221d250c7254488d11821d62e4c3166354588ee1a213a2fca5972334438912e25e49296b1822cc790419471893a4a5967155684354b90af58ca29d618eb89350579d622c498ab0ab3a4a596b4ac1aa759222cc990c30b931c5f96d296234be94531251ca18d6a4a4fc69ab20bf6ac6896b08b4accb16713529c8182e95668c2e5870ab264488811162cc4e8a7982284658588bf35417eb395927ebc85dad6334f308d26e31c9f8aa9a65ac61a260bba9e27e929e65ac668c3176344a58d518e32cb710354d1f)))
(br 154
(br 97
(k 9 36 0x87a06102838f322654cad97909f0a1162878a78a329c31c9b0c72cc3ccaf057a3ead91b1db4ac29cdb10f27e36cb70cd2fc53cb98bf19d4aca58b727654c519d612b2b6b48b12fe52c5093b2264fcd115935a67c4191b1a94eca395b1694ac51cbf1b68393213631c0b121e2cc898da1ac39a064ec3f853047d592763ac6d054b493a13a958bf0b20fe3b80a926094087b0258d0353c8d92b1663ac4aca70a33cc5b94b10337a638d4b6a23e3588f8f313228cbf087a06898fa0fa28cb491b2566a82c85528429d5b1025c82ea09323e168a7164188fa104ce88392b0fa1c8d51a91ac4ac812365c8bf2d236c65875122254d70b139cb0851c2c58f5cce88af2c628c56d7f0ca26c5cc3394631c5787f0f661c3b9ab2fe56cb58bb1ab47d8f33658d4f14f21c3acb711f54c7394b17f46c2e6a394f58419a7394f1d60a363d071634ed2b05c8911ce6751f5e45984f8af25639cbf0e732c31e8389f34c40c5f4952a61229d82c82a2c68d8b70ba52c659d530441cdb0608d318e61ca38b11962dd1f1b689840c2c89f2e4b883d14e1261086d19639c488650ea6b84ed071a610e6b8e74fce9)
(k 9 27 0x16747c4a95b2964dcc10af2dc8188991f31c275770c741c3ccd51d60b73cc578db18e5c4cd0af873a56758932fe28c6b8db20e0d68189ba9625c9f873a1e1d241c8792b15947d3b1691324089596351c13ab49793466049d84cab239c508db1467994e0a731c51cab2b62cc27647da92dc9f82cccd3cc31c4910734c5d86d84f829ca3a0655c9d93a304c709f1b6798608bb54c47cb10c735440c9d9a64485888394e658224b113a31c959ce17629c224cd29659ca10a727e4ecad8b1256565910a3ad221ea993f584b899a4ecad92b2f252c8d8bb2c628ca993f0c739c22ccb1662c441cc11a636c51d133a40895cc8d8f61824f84a9ce204b48d50726b847ce90a720e6088115b0cb47c898d72f2ac8991422cad61871e63e89d18e4fcad8449ae41c1650310f1672566b8b116e1e459cd313641c54cc10d53ac508c704f98b114588792756b1b92040fa229531622046a9320a313a3a43c89929628e4ec3d8ab40c2c8b10c720e758a10bb34cadad62fc6d2e46a43cc488488898eb224738b9a0613a79b52326af8dcb9aac844b3a3042fc47ccd1ae304590f36d435c5b8b19d619a67c1ae4489b16652c4c91321eb99e619a40c4e9cebc86a9031e6a38798eb206b086a90f20e44cbb8c7184334a10b709f41c2ec608a720ea3863a7e3564ac51d0347c5f85d92b39c33aa39ae7484490207d3cc2ec9f16234c9d88114213a2065184ba9641cbb9471d20f343c872561a6898b10bf20e66c959d60b140c959132c63ad3713716b43c4b9472dc58c7984f9ae13e638a390e2dc4ed4b1421e607e5b9a636b525ca9e26e52c31d1b1662ec58d2b0a3a562eceb27e53c43d130eb17e46c51d132fe54c5b90f47c9d85d93b34c1a65b8b31aa2ec2491b2842fc4c8b22c428e8390f18e2dc439130ab2fc6a8812e4d1))
(br 172
(k 7 26 0xa19e602bc7398634c6b8c71643ac658d33a4598588cb1a635c4a8513222444093a1e41dc4e8bb2e416e31c49a0e3cca184a8c7234d58639722cc2ec6529c35c898f31a614eb19129d81a661a7ea9865c615471666a4c895f3cd2547c41c5f96b1866a8162878b732e51c798d709d39cb2aea1e6c082e5bb5f45b4beb1e0155d5850619728383c88935451ccd4ecab96924a8f88753cae85f53f5e454d03)
(k 9 34 0xbba4a2caa285d1b652ca18326c4840d5d5dd37186274c382fabfa56a796b27e1d25756d022d2b47c2fa9588fa9e5c8b393a39c5d4cfb1224a878db3cc0d74942752b4fd132c61123045c9bd33a3349b8e917326e4fd6551424a4acb690f30e7396b18f5144389b8f347cb088d97258c89b4229e29e7590314636c638e90f3514a59132c6b88494b950c68a8e20e26c428d327e1dc559031e639c6b91318e1625391b12a2346a8c191316e2bcc793730466881851aaa0638b651d2b12b1dcb18eb20624c4b8af36c4791327e29c5984ac899a225c609031aa3ad371e6256738cd2644dd750668f31ce2ac41863cc2aea44b5630a345632e62cc35d1313a0c11aa4c91a112a9a3e1161121325b9622042247910a2268d8d518f5d4468951072361124c8f31aa60cc1574c88b9858889ad630c53a3e20e3ad3721e112aa830caea2646858afa10f04f90f574d744c5789923e3cc838eb087a2661883b3e11a53a5620620628d0f0de2bc8d8bb0bea56a39751d61d6589570a34dc69b062d62268f8d12fe4dcc395d52cb915f0c344c758f321e41c226dca3e0bb44c450b12264e879a9663d4f063a0639c40c991622bc5b873a3e0e747cc30b591f33e26c9f8af4aca58a329e838459962d6698db14e0b12c60b6538b993a4ad1f2aa13aaf84e92b2aa57c518d353c24c8f0de36c5b9032ae7582c6be97f47cd69a11722c4c486713e618639a6758c116e28c578cb2ae4fc818d71035ac6db1e07d47c458698b705b92b22c5196f35c4d89f20e53d6b1ce51cc78991b68784996308a684558cb1d651c4c8c31b657c588e705b27e83aba18e29e574d72cc44c51cae93235cc08cb1a65b4ba8db3426243123ac5d8b72ae5fc3a9bd36a958fa41c2e9ad14e9b82ac5b4c327e30503122186758a7a3e2ec574db19634c7385dad62cc274304c335d1b3a53b0669372d65d45c96729636c879132ee58d472863456917f33649579))))
(br 176
(br 154
(br 116
(k 7 23 0x1ad2312b49ca389f12e1ce5789f96e50c2bc959d6256838739232fc8d8224c7236608759a615f53c839272366b8539b629e898b4b0ea291630459a565d45d95327e58c5f839cb11762cc60a3656441cd314727e6b8cb2861626d853c953ac285130e748c2c4658971765649f94f24627c538c122635c6d8eb49cc302c4eb6542591b2b250c4a8d31ae594e08a194f3049f97f24e2fa659231ce1d441ca11435a517)
(br 84
(k 8 24 0x1e640d691660d69f8b591750c40d071175cc19679af21669395316b48c35d1315953ca79e63545b8c72ee2ac839832f65a46592b0cb1835dd471475cc93893a2648da911325c6a429c61da92c62c68b8f31132ec5f5bd052144b7a8e042ac97916520635865a4625cb99d61076a4938b32b651441d5310750c3289722648cbc93f21e68824c5ba2e34457c7b15f144345530d12ac45cb992317640cb11795bca199946c4085f89390720648c498b30ce35c4094e46c1761a8b11021a4838a11263ad170af1bc4588b9a214e658539172d6194818a103e9622bc368b31426e4a997932c3492a16232c2246d35491)
(k 9 35 0x1e616e04229ccb27414eb584e95e14532d1716620616e8391b14759c58c63866b0e5cc29c5798695873abe1ce15e9591b22e1ed5b07f44c41c8999aa39270f62dcd291b1e659cab1a461d5719545cb190721e22caf2ce0a432c818db29c8986192a28c59a862ea2842cc792265e4b58ab0e409d30c7389510f31c8b96351c36c13aa389b2540d25089b16e694cd29c518391663e813a578578ea6183d0722ac518b354c5fad25c40f230cc19950c35d435d6314659c0d245a260af30c818eb1ce334b58a310415e618722fd4733a594c0b5216e28833a4aa2e3883c9022ec1f4d516221e44c274f313f39c9188bae6204a98d55641ce2044eab21d64b8c33022854f36214527e51c06a5899a54c458bc8669d65f8f2354558a11ae2ec619220db2064895b2a653c5b9820f23ac408c30a98c328a564ce95f246604b28e72dc638510e220432cb116640c9d0619421144d86d0e22cc4087533432c910e753c5d8c112444c2bcdb07a1165188115615e538818bb34c53cb717766451da90c71a62ed690caad26a55714f2fc0f4a98db28a27c9308718e7387508128e2f230eb494e6542556b0b984a154c10fa668799aa1a636c819231d658c5ad732c429c8b94244845c878b729e41c618c7196bc8811420a49f8509a60db5a491b5215631c448b71a41a4084d31b66686d8eb22e56ca284893a53c0c9b10621a4390a118624850a262c4d1)))
(br 146
(k 8 25 0x48c1672ee60ccb186c786b91b55cd097117123641ca59a12be224c108960468a8a1b65c4acae6296b289593f53c45ca7aa614b2462c45d8ab14646ca92264fc8788b9b630c6b8c151c3accd0ac9626c4bc85892b0924588118e604a799916673846cbf22e44cb595b2be2ecbea7e2c42a4890ea2dcb28812b6664698cd302125891862c645c1fd0f0b1514ad9990ae1ec4f8a385b594599961966b8e70a3aee30c73ab227e17654aa627e514c08e717615266a9e15227e659a12a6a5854ca91022ac5382ee5b917256548ab1b62054728a1d4468eb122604698c31ce3482bca928a564c09651ce45d793cc32ca1)
(k 9 26 0xaf9e62ea938a59861e44ace91b61e681839d2b53c87a8e41c899b11a250c59453c51d651475cc234be9072c6a5a5614351cb299624eab8b2b0217349d891ce8b853d475c42c4738eb20e44cb5ab22962cca99431a658ca79132b23cd3f2f22065752b2c644c609b10a953c2a86b08a1d4c09032e618f574519271a644ca79734fda917350cb58d118629e0c120661a7e60c2ad431436844fd7309f98645d47181114b59d2336574688e713f30cb194f6642ba7389d1563cc57975186bc8634bc95f18e5648b8b39e634c89a7e1d6939812d6c48bb8c5a9eb8a461462aa1d640d6929628cb9a561e66195921e304688959691b652c5555918634cb1a2e0108a793a285475a4b99a146c1ceb5af20af45c509121832b66841e6ae8db51cb98c319a344a799907a066ad25cd4718636d954ac28e9594f5acac9795dc3ad5f1953a41ce8b87390f2be2ac6d8cb19a29c59a4e5cccc8d1186284748c15942aa95a86106296ac9732be30c564e92c63cc83903286488ca9735c459cac8e94fc43c548958c09276548b9791914fcd88ba06a4882d3320a90cb4fc5d37aac823c291a522ca78912c42242c5551a2228939590922c422e2ece713f22c608419d640ca90bf22432a54a5653c45d991862848d048a1e45d43044962284489590f453d710564e731e664aeaaa284ce9032f230c6884507a5c5a148d45)))
(br 192
(k 9 33 0xa99651d641ca797108b9252d62ccdb2e612713a2e43cd0f2bc658d50ca595430a18f324e8b8a1af662cbc9652de5f891ace2b661d631173ac24a8baae0a2a2e2cd4317356cb79672d2286ab85cac628a554911452544e8d519249d1f12744c36c75aa617e11617e8785794e48c4d9e65dcb39570d58c32ca7997945c244cb0d344c2c68b88ba466d88798e0a747c448bf16e48cbc91318e5c4a99d649d350c3a3e23e618baaf226c29d5724656cb395d2aa8188b9ae064ab63b8af1ae29caf9670ca23e11f54d234d4758891361d25f90339c10f24e55caf8b717e8fa6a31c26cd31b659c738eb2e26346b95d2c6494ad95541c2465ccb5839cc919a45c619071a62546a8b90b120e31c244449ce34d850f335cb8aea30aafa6a5a4ae97b24e1e616f224839275cc49d431025746198d22e5fcb89d60938fa9a97912226a4a85c9d610e6a8919352c45939a1d69285d9d256d4f0a70b17048998d19a25464829cc68cd122c2847d6b3242914516426a248e230a714e918576426a5958735a26ac28712c66359112313511f5ccc32ce5acbeb461622745986d8cd1241647134276450dc112a3e8b3861d074d4c697d6c449d852863350730c638d31632ec5998334654cb38b19ce186799032262cea28c495333e6fcc1ae6c3838ae262c9189b5541763252726a15e6b52312a17636c658b31d6668579275cc39cb982ec893ac63d0f2c43ac6b97228a328ad9670d74d49b08f98658d0745c5ac164648b92344d844a0ee68d18e28b9614698d720e30a54d1f058aaa324918d716443ce90c7aaa35c4aa2e6b4ab98d2f6734b7a9e0f350d5d08395e2dc638e91a61232c4e71d610630cb91761a6334b30bb35c16e614d32de53c6589b16636c518d73cc2e5134953b564d48d11832a695869)
(br 172
(br 146
(br 157
(k 8 25 0x9786d20e1743a8cb1ce2dc5589307a06424c838fa0b2588a32c620e116738d70a3164910b29923a4cd0f31d639c6d8ab16e3345d9b12c6324890639071e6e48eb19a4c839c8389713e28c5c91a2a83cc588652460b62c92231c698db1127240a9b91723ac6695e0493242ec26cf320e264898592443e86b902192448b19d622c4d0a709242820e588db10216c4489312e28c590821c47384d13235c41c45cdb246648649662e431e58d1f22e48c599a628a42869a263ac790f30f32dc0cc9789f3245c82c99a3369185b91223e5885798e05b3ac8d0cb16229c4597f1ae31c235631723250705d9ae26ca788944ca9)
(k 9 32 0x45cc78bca3e8f8cb07a20453923116264648cd0af17e298a392656c5585d85dd2328e658dc8b11722ec2a44d2de17e538b18ca0a96e46689117227cc482d2251f05d22e49a8a17654c9714623e2e4618932b6334b185c8bc912a287134cf3064a1e2c426446a86124db087a46ab850cdb2ae2a4c70588f26c4409990ad93231c5d88143c1922e922192469ce136172514f31b639c850b908b2c65fcb38699792ce5c8c348cad88f99a2dc4f85ca2e28ac7858d9b16e2acb887535a27d572a60e273861922758192738739d62fe5f973514b190f0e71475ccf314323e23cbf89f18e57cd30eb5d54b03ad1f3cc6da260622e4549ae23e23439d4b41c2e62bc598a32d658c549961ce2fceb28641c89a4e1561851d65cd170f343d5b2de55c3f9870eb39c898a5aa635c6990759434c3f854cf31a6c396f29656cb895720e35c73a9e15e15630c2f648d4721e2044f945031214214c3091334bb0b328c2bd8f11f5bc1e4d33cc2bcbda9e2aa638a79ae0f3594c389916e2cc648cd16248cbaa96296838b18c93326c45589f14e25c518bb16635c3cc698c718627c5b8a31766c49196b0af56d0f2f649c5cd1722641c2494b36c0f252ca99b6ab818e918b3324154bb15e2ac2c44c8911561e4cd0b115e6188539d2f))
(br 154
(br 38
(k 9 26 0x244548993b22d228ab995329643c538668c341c5f8291327645fda107990f45c83a86b28c393f44c224a58a5a0e23ea98ad8f22a6dc8a5a26bc852d736a4b88a19532e25cce49a92ae4fcb196959c5fc879790f255cb194b28a154409232be5cca18a1ad25c56b0abad21dc448992de5c4c992f0adb2213e8fafe2863326182ca8ab98a1bb213a2fe648a917e55ce714344c65c8bace206514898bfa3e099515735e459cbc9432e6b589f9992d2d48bc95b2cea9b2a27e1e631c618bb1d635cd3af2356ab95f30e5fc55d7b0f36e440c799672a650cc198b15e4ec4c9c50a5af26549d98648cbdb6239255d712de2054f09d0a5ae655c4f8a593f5fc5ac8b82459130d430adb225cc3889b2741369f8b9a962fce722627e515672a6ca864b3216745c44bb26a5bd0b920e50cb391f0ba1944c85c86520e4e85c8b26a450c9f92721e48c9d8c905236c668791220f22a91224e5ecb19651ce55cb39532b64fc6e5450b91ae39c659992e26a5695ac192bb875972264275651455a447c57a5e199324e704c93a48a2e2ce54c5150722657ca596b11f4fd790738b98e755c55d030b950c5944919b21e6391320e18e7589f902665c92a65fc2cc89a4e3926ba9e2d2c99632fe41c4396b14f664a18b49262fcb90ca09d13217264892148d494f3ac5185d05c992408b4881644578188b20ba0c8cd2f205e465084c932213a4c95324e5142e87d00a3349130d85)
(br 64
(k 7 17 0x1d643c8390319a172b99231761d2122668d52d22e44e98650cb3823e61a0641c7709d1d61243c8a91662dc6a8b92645d45c82a57540c3ca9e1923351708930a286878d72b659c3346b9532c659c87ae655c9782ddb932e35cad96729c6c444a9e1868b9e61860b30b21c4b497623c538b7112648648cd2a46a9ce12a274d3)
(br 24
(k 9 23 0x45c2caa28e91dc5956b27e41c38881b5227ebc8879362fc43d5316b44ca58638cb11f2fc7590350c43cb49230eb264a58b39b61222ac3a8b71542c44c8f319231cb29534ec2642645895f2965e54f24c2fc388a91722dcc294f2f20a4918c70933cc838eb1ae47d1705486d079274c916224ca58eb15673835d0314f39c9792723e28ab482aad62f291ab60a75a45ad0f2461c4595792961d68b843d654ec29cd52a6192274e71ad9f09303d8ca334c91172bc698db06d93252ca197e1923a8459aa0cb45c5f88bae2588b58af9ae5589386ba7652cbb06a8b11321263c8bf5d4898bc9d65c469a9eb982e841c911d44c87d072164a293f19222c919a921e1749d8390b2488992bc698c709216217e2dc53a9e56cb1877136156b99452860da264e90ba8ea2498533419a878eb18e35c6996325434c411aa0af5cc2094f0994bc589431362541c8492741622ece91923cc6b8dda1e3761c84c89216232479a7e29e3a4411aa1324eb3207d105690991072745f8b11d626c2c93b2e4c3)
(br 220
(k 9 29 0x10331c73ae64bc4c887972a78b717e176539270e718e2ad0710736c658eb16b29e7986acf31a61665c9071963ad1712f10722e4b8eb2ae12f40c79a9e32dcb12721e4bccb9c910f50c2e51708914e1649f9bf39265ce714f14f43c3b8e724e4fd99342cf825c36cc75cd1309d0cb22ea192f24e41ccd8a71ce358cc9431d63cc658950a7a061945f8b724e1d46589312a244a1a26064c31031851d29d9172ae4bc9f9452d26b97105cc8993b206186c388794e1d660ccfa46a799b342ba9696a430c40c879271d664cb8891aae2749f98532e5bd4f2ca66c898abad2ec830c978cb50c538d710f4fca28e724e336ab9a92a65bcb8b82173514af88baae6c46b97f2e249cb7b2208198625c698eb2260d539d230aa0bb39c4b90718631c6985d9223ac6b971336b9a9e0eb39d2728a32d790738b88578aaa7b3e61450d6910f18e4c8ab13f1ce21e35af257c5a4a991610f04ea1ea786b9e67048b97f336ba8a79921cebd887ad2166a989da4e2a6b78a78f31d634c8b96f5e4a2ae62a665843d9f1435fc7394e20e3cc758d3206654ab853a860a74ec5d99539c979451135e455d530b73524ec31d0f2a639d4f1432d654d6913b2863ad1725c30a0caba9450ba4896914f27ed48d50722e45a5c9091164164c8819591275990b71320c89530d1f)
(k 9 28 0xb493f10352ca9881a862fcd48d58e71a6124a99273365fcb7975332a78698f30de36c8ba1e1ceb385d54308f56c579a92de59c8f9270f317543c4bcd7336152bf9272dea786d9171e639c6b97b2de61cad9636642d62fe878eb2ced49270f266ccf9932c656c43d872de644c2a76089af268ccf94b2de5eccb98519634cb397f08ad69a154ca2ae60f347c6d9073b25ec5cd852f23ac8196f18754c938cda7e30a30eb9a7622ea59a90990b713287a2628a47d6713f25e45c4ed1f39c6b13b27e59c698a31725bc9395722654cb98a29751b1644c2ad612f56d4b1b150c2bc4899b16e2fccc85ca26176698d724e3acb7a9e14e1d4d4ad21692965cc739e641c75a2e4b81463693a58c4583d1762bcc930a33424922514229433426446a8410fa6642e640c6692228c9d8af10f164209991264c8cc90f2c4192879731aa2ecec839075164191b10d8922669853220240a839082114738488ca0ea589d20eb1a6b99032e40db1243463a932648d51d23343e9a95a4c3)))))
(br 170
(br 151
(k 9 25 0x16903386f234668755d451c4e9322acb39452de8182ec54a06bc93f04f97652caf93b34c1328195e1327982bcb1af21ac5992328e50c588bb1a65f840cc743c10a5189d3465149f88f23e0fa2650315608153c589660c753d3b0bf2b647c4e8b31765a4f339c2ecd711328e3cc878af0bf2dc589b614f39c2d658d032eca38b71622e4a18d30d32ce8792719313e59c878d33cc56c3254f1dc386a794728a26c6996f23e5e4ad9272464fc6b98e2ca5f826cc913e63c3347b1562fc9d8b716283846831d035acdb11f276a194f28e134b29672c65e4b794b06a21c698559724fd0316e29e5989f94b29e47c558b116e7386d97e49c276648b132e53cba96f1b62fc559470e752cf361ca70324491d43e83d1a62bc428550a7a0614f34d1f08d35c595b10852dc2350f2e42065c8a216521426c9d27e4093b036c839130a4d899243c4292217234c4c8a315e1d459081972244e9036c598ea64af225410f2e6818ea56c7987f0aa2c68f8d317639c1f41515e6680b23b9225881646391a5e41e840ce923e39c57859334698810aa2541249d10a0c8664991460b2362749793341dcb110a47c2a8d309116257895174c30538b9214244bb0525cca98bf1521ae5989da0e0b715254c85186334648b116631cb98bf10c2c66d8731062cc6196f27e41c698a917254ca795e1a635c5d0b104e9a66b9431768f84e8c709b2ccb988939c30e49c5b96f36c7395317e53c771432c656c43c66a9626c6b8d314b4fca78db3cd17)
(k 9 28 0xe70d354c5799b2b6224d5877172264559132060dfa9e18e738ab1321ce6b8c3196ba830d7529654c54ccb156838a1a8a58c30c4d4ec0b9864a0e73a76514439850f22e46b9473328b9432de52d7f0796245fc6590322650c6190a296bc85e44eaa62245c93b2fe59caf99913b58cb788ba8e5c45d97314e1534eca38c353ca2825d3f28e29c44a86798618a740cc33361fc5c88f17e2bc63a9e5e42fcf317f47ca188f9a62ac89a7e1d6b9822ce72de2eca38eb29636d1713f2f240c6e49b2e66585e51f13656c5e48b91f32cb9a8a14f09d059b722eaea29cad9ce624af8d333607492a4897115656c4694b10a2e4c32ce3622a57b1175142a461ac621e66c794ed2311729639c7597b2de2ec45d632f2234cc8a79173cd650468698ee65d3b103176448819325cc5f839d3b53cbc8164912f22c45c9860c329e9d94b5958711706586591a35c47cc908a7388f8ea122618d30f2594c483b83b9ce35c4f975136b18afa8a9d96f2a6b59690e7039db11d22e4c310735c2086180f90f0c914d6b18e45873912264244244518a631ca98b735658c5d8a98f22cc579b61b641c3c8b913232c638b710723c4f9d618730c392461ce0d75ac8968d3b03b9ce17275a8e2465f89f95b5e448c9fa9e1ae3ac1866b8c29ce54c2ec3f9473ac7717359c32ca717552c35c8914b2fc54d3f29e17ea1a2e44d27))
(k 9 26 0x56d0f136654498b32c634c5a5030d7a7687a5e40c488b319226429c839b622c49957196a184f9d62b64ec6996328613b614c48c732a32c499572b6878ad9ce3ac8397145c1a6c29712ae2dc598e724ea9843c9b09b50cf30705654bc498eb1ce1654bc5b94b12632d0f2fc56cc48db1a640cca9992c63cc4bc79a865c57308b16329d471031e651c6b93b16622cad9891969f82e6a1a1e40c7383cd4345c13a268ca2d614e57c4d96b614798ee14345cb3061ae65f84685a918b389115b704dc8c916240c007e2c9072359127626c598290f2224a9132268917145a4310af27632cb495b2ce40c6544d614192978d72ae39cc48c32b6b589193b2d61c42c5912ceb98b59172145d1031e65cc9f8cb1163ac48d5b18652d790bf1711433ac798b33621a16c4c3332c396932a55c2e44ece709140c448b4ace2dccb861a0e9783b96317e50c87aa60c75cc1d6618ee10423465112918698539e652c8788b05f8d343cb9a465fc838eb5e42b65fd3b1e62a6b49472be50cab829ce748c2fe91a7e8b830c738c72a632ca197b2ce5953b49d1f))))
(k 9 34 0x2ca1b61b6a5a5e2ec658eb0de6e473853a0625ea38539655145ad1b10328a618b19452da6148ba8625e29c5acd316e35c658db1d656ca98c36545545795732a46cb195b28eb88324db1a635d130fa2ecc78c911a0e758ca72d6176a98b313e52ccd87d13a34d2f1261d45b9170d350c5f8739ae56c1d4eb22643d4f0554a58bb5dca18b91ce53cb691315246c055954bc8b87d5740ca98681a5e32461cd321e24c7597916e32ca1a3e22c24c142ca98629e1ce8193234c6588daa636c8390f1d61ce52c2cc4c94b09953d2f11721e3ac81a86152a28c38b59874bc839171d6a385b8bb14631c658b90c2634da9b91863342647f0a422e4e8e72062ac5f8cb09d3242a8a312a30c455546d4ce855186194228b92e2168624a7a2e52cb18611ce2cc518ab2a6296b89031323ac28d4709944c275a10d330c8d0b32ee44c334c317628cb18ea07a33253c6253729650c8d1462ec1bd955742dc8b0fa57d2b0a591b17647c898d71d6a387d11629ca795f2c62ae9794326e939ad2fa14723ea29072ae18ebb8b316e23e959530a734c34d6303aad62845194b1662ec69a260771a641c324af11f31c8da061944d8b30a3a0658cb5a5620e4aceb10352c2ed4315b296204af88b12a2cc5195316e899861d61d65aca72b655ca996325634d370c70759868fa4e2c64ac8394b2a646c648932f25f841c6498629cd71531ae40c619962365ac9385d8ea6d8ad91f2560324bb4acb188711e52c5989b19640c47c932de41c539421043097930cb39ce0e719641c7585bae218e64a9651c6d94345d35))))))))
(br 143
(br 144
(br 131
(k 6 23 0xa715e2950331c5ecab28e16229cc30c70c734cb5a562964acb71492fc25c6192b1566b8e74bc4988b23632c9f89f89f98675830c738b49a65c458aaa1a6ac881aa646c7593f29a24cbe88b50c4fd510b1ab292927)
(br 121
(k 9 26 0xb92244acbf09594aca8b18a70bb5649f937292b585245aca72952d0a51535ac750a56d4a885cd6b5d40b310639d8725e2fc4b8bb1d66e4b19512b25242bcb58a9176544609912929685ad4717657d3729c9f9535540a52be5a46088b51ca734a2d6aa8953765449f95332e5cd7908d82ed4d5cc95a5e5aca88669972569f84e8b1176a184e84e9925445d8b14b49d9a50c91555a5850b10d20b2b993b0ee4a9860d225630cb912a1643a8930972c4548ac88517e6543e88d14a53458b0a176cb8acae61e4d50beac632cc098b27656cd494954cac88b14958cb597916e59c17e96a8e14a3282ea5fac69b84b5476a450d7d1634ecad97612f2bc7387f1926844b853a6ec282b661d5914a9d8a499a2fc58d372f217e4dd2f1374b44b55534c56c4eca39762cc619772d657c276a39552866056314754c738b71634b4c985f9435bd730448e71769da362fa112334b1ab2554969d60b198728e2fcb10ca214758c92deacae227656ca9a7e17b2ec1769bac657c8d96f0a9a5aa48d327ea8a4aac9a65393f08f4945587113e0af93e30c55ab22cc9130a1541d4650fa2142c48d09133424c9d0d22a2214b91372a23ac9787927e6a84f985534162928850d22ac9594d2dc1aa27d591874948191b12e2dc4e952324215690b589d4dc29d431774fc2b255ca719a54d2f13f0de24cb593e13ec08a1ac613aa6846882aa8548b1122544b485513a16e428d54b4d1)
(k 9 33 0xa187596311b30c5ad4f2b218629e96a86286978969aaa38a78eb52c46d53166738619964dc12f2e42a431c9793a244be8cd214609b9192aa8b30ab1d6528b112f1d430d6d0eb1863a495052a5ea98ca94b4b46155112f3545accb15e958618eb58c319a32f6a39b70ce52c3ac970e660c4988b2de4fcab93724e2bc2fc959960c319a2a4559492be5343d89f1067396f2c619c459372ae49c57b0e2ccad8c729c0cb2365f861aa260c29c892a620c5d861a4e5cd4729e56c9b9715e414313e294eb25a22c5882ed4349c9f865a964bc334658c352449d5f39c4fd5319258cad8bba362bc608a9166928d11a617618522d6b36a4fcba8a4a9a544c394f12a24a614c306494a958959aa1a23541aa18e3a9a22c45d48b1752541126394a176378e7089335590d16d42c4c305394d0bb344589aa5c8305753a422451d4f524634308a7962d28a480e4c72245d8c12c66d4b8a4a0a7544d2a567582bcd10d52b213a68952256748c918634c4a91b2a6494a49969d8aa83b94e12a2be6487534a614a99470da524c30618f6ba8a903f9862e420956292378b10c72ea5d84a8752242ac5996f25a524bc9592f646cba8bb162224af0ab1862a45c8619763348514d19430cac98930a334548ac8ab2749688929a194589a213a2549585988132e5cc3d8bb1491d44f8a5a9e55d550d131c63da50bb194c29a611a18e6986988329c29c6695e29eda94a17646c2ecc31a22a4a686135503095a76276658ab17530c9b92d12b5544ad9517e2569792514746c39c9d89f15e31c648c112a46c559121cebc8d335c35c27cb127e5445c96d1262a4a694719268c35d871965ad13)))
(br 164
(br 131
(k 9 28 0x13f060a1e4a986564548852be1d2a28d50855945455529614e18e544951d22dc3a4c31752caacad61d2326619322d6b384a9121aa52c548ab15e2251b08918e3ad25016c939862a45586188a758a515e39c5b8229963248d95333443c759831ae52c3ac9353d3b2f21fc818d31031d251c9d8d71ce43c6595707495729cac90f5acb3829a758d730640c9398620c9504fa0644881aa60c32751b11b2fc5ad4310f2f2698a38c92de43c699832b249caba9e1862aa758d728a5ec5e54729e43c56444aa62fc5b843cc346c13a619ce186a190e0ab40cab92723651457d4f16e54c698e71fc2d64a9572b639c5b8ada8a1d6558cb15b34ca18bf3062d68d8b5a760ba54d4f24c28620c952062aa448e910334c55430cbf3ac30c6489d1d405b40ca712e186758cb1a62048d99a11643ce70d31fd871572a224e8d93b49535058cd352ca28e713b13a61864d4b17f3ac5c8af1a612a3b8e924c31c758d35f432d472be1866b46b8c917e254d38cb28ab489f94755c1969daa62aa9a8a593b1cea1a2e1ae1a61ae5b8a528661c4889913e21c64a96494b58e727630d2f)
(br 95
(k 9 27 0x1321d4b68d52ee2954728a4dcaa89f2b24fca78a719608d9ce4487389929e14739ca74d4bc9450ea49c9f20cbb8738fe14739c49cab18c49c4c89aa8e2982ca4185a54727ca29771ce49c29a6a1fc870e71cc39d5911b5344fc938ab12a2145791b30ceb04c9523355316623622c930bb32430cd314535c58d1725e24a1fca389719629c28a978685252a2a997d2d24dc564a794e5d851d635e41fc990cb30c50ca397d2b27594d14d2a6ab85e5474fc55ca29b92ca28a25cd314550cc18c327e8b8594a39d658cc89532ee5b4c18a922e564a68c383346b45c9294f2de544a68d54fc45d433424b56b04ca5e51cb482a52529e9697d0cd24a9a8978d51d42bc950cd1692e25f429a9e494c08de1d69b93f1252cc334931695341529792526a5d8699868d9e613e192bb8a91825ec5452d10662c5b89293546c4a95707f2655328e2d6a184b94729c2b253a6e26a658aca7e16329d4d3cc46c65927126618d711631d0f0538bb1668b9272a23ad4b)
(k 9 24 0x153030c6b9261864fa061d45ac8d8c72ec40caf16e1863ace74d49f8ab8e74942ec648d737e4dcaf9634ec30c9d94d08d39caf8951320d63fb0e43c698608c31471d616e9f9572da34c1f492a764dccd0611861d4953cc30e27481a3655c969254bc39c2dc9316b334a88d313a5984ed3f25e51cb38979ce5f4af9693164b4b595345c5642642b279a4a3aca28c10992bccd1aa14339cc729a1d64a8648c12ac13b3cccd43c5ad0306b52c3cd2f0f335c2ec06b58ca596b3acc728635c4b4f345c29631c798d63ac8d88d99a5348190f34c0fe14c3589727e46c5b8c13cc1ce758ab9e61e69f99a2d618e66a2e24a304ab075ac669879a9a35c978978938d31e6668d51ae1ad030d31ce4b4c392519249c458ab20635d4b0299d634c79a76d491212ad58b928a58ca6866a1e564ab8ada4e5a413e5d8e94b50324a4fc18618575176334b28c94ec30c4b4c752c179334d31d20cc2e96b2962e4b492525a49c639472dc17231cbc89d9865f4e592d0b94fc4bd69192a59632d656d171030c71a666cad9534bc9d9660c74bc598cd2fa24c5b93f12f34c4ec951aa4b49394524a8d8a3858dab29a2cd5f2b255c9f8bb24e5a49694b3ac3ac938b925e2cce703d8c318e2ecab9272b613a17697a5a28ab491b40c2ecb308952c738b724a4fc8b90e13b12aa991729a51c53963061aea51d3512660cac8b92ae12a1ce669650ea30d3f1672342556908b4b429c1525791230c4f93b4bc5a4a38879574d4968a9ab221e9d9761353345992d27e235513cd4f)))
(br 168
(br 121
(br 92
(k 8 21 0xac868843a9e34cc32ea6b4c89991ae34c9d4d42ec4109724c448b18c3097604a78d336ed489aae60689a635d6f0c250c9f947186604344bb49454c322a283d2aa228a51aa58858a5629e4ec91b260a72b24481e559162688758af18235c3d96d1a6cb89a9860e659d2b5341472a65da4a0892eca707b26a1f49f92e5e4ab30e64cb78c329e20c478973545b85590a2944c81bc8916229c4c92b06d4d44995e1550f29a94327e54c468993040f217636a6a3044696d2564f8225352565946b9451d61126085391a4fc2e26892e30c30c8514a2bd4d2fc17e1125585d94f2ce4f8d716e284499534d4429431530eb21ecca4a2c42fca52ae8984694f26a14a9197d31a5d42a8d52aa50d03)
(k 9 24 0x5384894a28a1b43e9620ea25613a5984997e53c2fcb74d4508a51353542fcaf1912c44d5031791a21a2328d70b104d2fc498413042fca551421c852641b458976022845a6a3f84593e50c608af0772149193b0d12c499176284cd0a514e2bc12313e2dc7f15e668a70c254c990668d10d134c5f94f5649f9622f2468669429285885394aa69452dd252c4624a72f21942a89111a184b488705390e4e82c4369a244ceb09f2bc528990a6ace0a75e5350d634c3ad13304564558b111a284528993547382dd1335c2d64c848a4a122246929a626a508588ae3ac5e4af0b9a6aa78489ce3043099a14a14ea393711a514a193f346334294538990c6554a185d962928588931d6264265892d2334d1046a8e4d44c85dad2a7829c2ec6a94a3044c8b11dc1dd3f1456242957d0d11ceb486091abc85584b8bb0f65a45392b4d42ed4527c26e3ba9a5f91216224a2dc9714a5a425ca71792cc6b8928b70da284af2d635464c9d01ccbf64cc1025d792c46b95922c162608b30bf2dc2cc4e9a24c89a89a9130de4946b93f1a656d9329a4ed871930d12fc8529e0a6859a6a6892b5fc6084497e1a248d7914553c2dc8508d226cc85157909d344bb8a10a544c4295529eb4834d250bf16e68aa60c114e598cb1a230ade1665e4a9877112354a78599a2305030489260a98fe48c5288b2449d92b2cc4ace711228416e928cb2561d49d9623045e4af04fbae4ed4f33479))
(br 145
(br 92
(k 8 30 0x2569a8c340cbb9531a2224358af11a2cc4389d14a59cba8ab0c72ec1e8b12964946a8b717e20e2fc7485d8528bb29c6383597e29e2b6bc96e1a2818589868788134c2dc589251164ec598ab0b12ecb588310eaa861a8e0bf29c3394b14a3544988f16e2c49f8991661e42aa6193a73860439a560b2a29590e91352fcbb0e70f41b458c834942fc448b1186ba892a960991621865597eaa84954314a55c6388b51c52c74a0603797e4697507a2642ed352bc29cd53ac14a6987597e20d13)
(k 9 23 0x102449d617e738b71660893ad771420f668881a1e41c2fcd30bf0f26a8ac8608b71162cc8712434c3446b27e2ac9d92b29e5acb9855cd32fca396230c4ac4895914a14a5f8819622b2a38b70c32142bcb30952ac8793217e29a5b8c744c156638264a70ea618699621765b87597e1762c45f895132274e70eb294e90eb0e910631cbaa06162ac88190a29420cab159344598b70929a68786192b2fc3ace705598640c228af21e5e4408bf1120f6608a50e72c42fcd3087162688d52ec17658a26264bf182758c11763d94b0eb224688b321e18e818d520e0e73a4668d113a5e4c317925612292996175624c893b0cd3a5a92261a25e4d31451453a52d0cd0e929caa8bb16629489a6a3085d5030792ea5c47328e15ecf87597632c42858cc3334274bc9ce2c4bb1a251c668c310a32c3345d9ce4fc34d0f16631c4e8639320e72c4878f2ac89685913241c81a9618e3ac22cb10872742eca513255c6990f0c341c244ab10740ce90b144c4b6ac34c13a5d8771022545987f27e7387496b43c68857a0618615e658b70d32fc43cbb0bf39c294cd107344508b21ce0f29296316630434d0f206344491a34ac08134d0f14225ac4883256254a38cd18240c6a91217940c6892b1d23345b8b317e49499226a98448c32945f8c113a2c4488589322549584ca9a758758991cc30d0f10a2cc2249d9912ce2049f99325653429c4299329a359a61123125e4eb2b239c458851666dc7905f8d1564cb06582952534ca788b13a2844a999156a29432762650715928653c39d0f182354b192b2aaa58b19470d343ce904dd455644fd752d652c7495540c4944fceb44c8d))
(br 154
(br 92
(k 8 26 0xc31ae22c558b713e2bc5286386192535d131021ae2ec8921e1561650e4898490a22247d1022dd591634ac57c792ce13a588d10bb2fc1868791312e40c5587491335c508a5176698898c716b20e53cd74eca984986b92e21c34ca713e40c1f4bb1422644ecaf09a0fa2a8b216f1d244c9f0b2604958599622ec2945d1563046982ec7d0c634c2e9472fc1f44f858932554408bf30ceb0c713a2844087939c2263e8bf0d31e42ec8715629e2ec3f91629e4082acd32c42ec58843913274c30790d32c43080a2844ec758b126430cb3a5615635c818d322413c53c9d0bb2fc44875aae4ac508e915427c5f8a106a1844c8b23681bc4c87d3ac438c11ae2fc6985d986344d5)
(k 9 23 0x4ed0f34cb10912fc2c45d89312a2fceb0689a6898eba8a58c29ce75a4bb8972b62dc9d875ab21a24ed530cb256878a3a4a1d63449da3627639c5b97f2a646c959660d32f26896510e61c308c73321ecb59472a65a5131e416934424ca71792ec9d8b58cd564eb16b1569584597946c878b98ab2b283895afe13e3ac49889a764ac30969332698838a39d617e73955494ac96914225c57a1e2744394712a354668c12764ac89aa6448928898d3224d71470a719a32c8b40c22669869abe5ac5f84f98e51c63ce710e19328e75ac6106838b31ae35651d031264ad4f13b083a1e81869a261627589f091344738d730c2be5dca28a514e21e588d525658c0ce4f8d6a56224488a533418663a8e8182be59a262bc638a714a6b86b90f20e2844495724a4ac59aa659c18e18e4e8a51aa20d0316654c30c819aeac8d116e12e5f93b15518664cb18818899791555ac6191b20e668d52ce2c5471471935a44f0cd09f5a4498b3a8e5555f103169334610618ee2447316913f1dc588935bc5bd3b0774aceb264276b18931622dc478cb14e4fc4a8cd39c4f98618e3f9570b19ce12d2ecc317e2946589946c608af17924a1cca78930cd12a24cc30448558a758c9589514a66932196589d61693ac5593b34c3ac41cc31a62845dce725c12e619252ae4fc5298b16e514ac93b0fa3044c8af54c27c9d94713254c5585d96e898a78459ce6b8638c117615e41c5ad2b13e35c32986186a7851c8929c0ae538ab116594228559321ec58823cc31061ec9b8eb2bc25658abe2364acd314a35c770a79223043510712e12a5ac8394e35c6104f98651c8388919635d5340ce9))
(k 8 25 0x214ac97717e254bc93f30cba99329e49464d3709d2b2535430c32965cc32d4325c5cc30d2529ea28a594333450c8d94b58c51c951827591b16632cd48bb1124ac329b10c36241ae39c7593730e184b789914e74aca1ae5c85954b2146245cc61ab26a85d8b32aa50c13e51ceb0eb39c20c770e92ec5649116e618619734ac14d1d26849b8b35fd8732c8d861a1e14e6b8aa912a2815f3ad455643a9b92aa0f22c54b344a7a7624a514959bf36225ab58c115e34430d4d166a9843cc31b13443348110f2945589323625c5b8d729e698b2842ad689903))))
(br 172
(br 146
(k 9 28 0x913023cca98d311a5d45799919949c12f294d312f1a63ac898f361c458af08389158c878d71e60f309115ca994a32a8385507934c2a4b90e423432d2322c3cc2a4cb1ae3acaf5144bca38d755c20e54aea21e234a5b0220e14a3cd371d49383ccbaa1e9aaf217b296648eb4b4a78968a39e630c978528eb2965d8d32a6614a7852ca7a2e234c2897186264648a928e32cd70eb2ea9d84b43939c1d6548a38f32765c84a1263ad1313b41c5fd572860a99765fcc09e652d0f15715232c758b90d62ed3514b22650ca98a38bb1ce9da4e0ada96968cd1926bca796f0ada5aa38ada5e1e6bb8d71961e6739850d355c8382fd3743c3cd351072a6938feb281e8af10e1cc4b95531c48ca71992ec294bf0bf24431d271634d4eb0811762948b2a64bc8785389f0a731c4b85d9a26984f84998e73843cd32dc13e758b71ce31c5c9561552e4990e70a5176758af04a66822ea285d26a2eeab8638bf594939d64bca9821a8622e8982e92217e4586719a2dc9690f2a439c6699209121c898488a90a70de57875b2a152ba97e15eb78e713222c5b85d8559226485796f1d666819c458eb5942fccd14a57c4c8b395eb1827cd114a6981765f89f15222d451a2324b19727991216f17609a5485299a22cad8cb11aa294f0bb51cc0854d2d2be53c58d472861fc2ec9716622cb995b2d68b82dcf330c0ee2ec22cd31663446685bae62354529e30d2303ba8a32cb58a39a214e9b97b302246b78c329e50c83a1e25a89850d1755c2c65bc658b326e56c5589734d3504f9a61725796f1a22cc8b88d4ec54c514a19a64dc9d92f186a589da4e19a49c65836a5a2cc32d0f39cb1)
(br 154
(br 97
(k 8 32 0xf31d46689f1561641c8658ea41c739c91e64fc27d0f2260242e8eb12a1649102234c2457513f0e4255450910657908206a40815e1aaf2194649a212a6a893b425a41b429c1fcf31d443c538724ec595c90458fed08799a220e49891057a0632849c912d21741d4cd3ac5e49510312649c5981894e6a8559ae4c807234d651323e8d117e3ac2e8931025c80eeb28fa14c328411d62bc6a8d119a1d42506588f1a24396912e4bc32c8108216e3cd731ce09faea5a5130a65143996314e50c9191721e3cc6889390e246b793b0a73ac9907d25e21c208711a23acb9064a065fc6b8c728a5cc2795315e56c388cb16e34c43d232763ad0712a4e8758d320610f34c818eb0ee4fc43c73ac64a8410748da2682c88a0b23e8418e22e41f425083334164bb018b024e83883693a2492d0eb13a4c84b89124e58c58ceb1270eeaa88197613240c5d90f19634d2d1d4b1)
(br 75
(k 9 28 0x16f1d666cdf8ab2e235c2bd0f12a4e92f1ce40c43d4f19a2ec48855c89342e48b58d139293839c9d25e538334878d35d4638bb33e5cc8390316b49c7598739257c7392f5e416b57c9f1962ec498a72de196738ab19a2dc5acf36643ac41c55c879e649c759a240c5384ea5e39d6908917929d45055c8b1a23cc4893e2aea98a71712263cc6895521e3d8225276846a8939ce13aa28759572c455c274f334c5ac2aa449a119a68ad2c08a193b2263acaa8799ce8b854c3449d26e56c9788794e354578b5af2798b896231c6b9070599a2698345454ec514e70d744c56d0311353c40c659131d629d2714545d9d16b206244578d33923545f8cb19235c53c68aa62dc32d0f1ce2265ac5b8d317e2445ad0f14e56cf316b1d634c688e70893cc6584497e1c8759171a239cb14b40f62e56b15b29c588c3976334614cb20e2066387995b3ac3ccb713f50c61d3b13f1e65e4e710734c4b4878e753c19a0ea5f83a96e0fa5c9e631c244bb082554938af17f41c274c904e9522eca78b115e879a22d63ac3ad3729e5cca190727639c2754545d65)
(k 9 24 0xa75145dc79967116878b318e35c89834d4541c5145dcb4976758698db9e61226545c9d635d3f079a1e2c4838af15619a759320f35e4b58d710743c5ad9718e10444a065d8b72d62fc5795b18721e538a295221e6389916608b3cc9d8c71322dc578b145c9683cca740c34d071ae206758798e716e31c2c45b9a635d3f09f9e641c344d31ae2c49d8e71033ac40d6306487e1e634d79334ab16317e514ca95324634c758b5a7e206cb85d4ada7e39c5d97b3925bcaa9070e7514c0af22d640c891034b43cc739431d64ed170a71524bc9f8cd1322bc558b718e24c838b12762cc4fc799d6688d6cf85382ecf30fc5b9530892fcbb8b2a2e2bc45c4e9a61435945d9773ac838d7162ab844cd71d639d270969522e42ed4f19a29e34c7396e2544c8449d62ac5a4c90f2244658b32d61a62ac5d8ada06244838a799a1aa7586b9ce32441ccb0b72656509119a32449c99344c591215cb795f2e21d4488930fe21c938eb10635c5985b9321ae649070c939c41ccb10729e614448991d65493a4085f8cd2ce43cbb8b720e2e4939532aa35c55457ca9a4e4ec879231e62ec4989399a24e589810c755c555795ac578d30d3096a5e3cd0320e33654d6f0bb3543ccbf1032766b8cd9553ac6a5650bb5e41e6ab99a20654d2753c3ac1e65f9763344e8790e61d6968750751525885f95e2dc325070bb19a2c4579632864ec918c70e641d0f05da1e89875a4e688938938b31553ac79ad6738798eb45d73)))
(br 150
(k 9 25 0xeb0d117530c30c75aaa2fc40cd496b1929f88191654c5b8488c91472ec619ce1a22fc22ceb5141ecb58bf28a878548819a2514cb48c9b84c8d117e5d8a5122354bb8d12ae27c4b9732f62bc5fa9e2dc58859d451aa1d4a58b717e6195b0c354d2f0a7a5e898a29891032f65c45595b2c64dca2a5e3a44bcc31d6698352dd98b1ce9797b1562069b9451a152ca993f2b6206b38b711643c658eb5946b854d451623543789914e3ac578a93462943a9a930e1762c4658548f21764286892e10f53c5597e0b153c528bf28a55cb751c29c5789f1ae2fccd9631a64dc3986892e1a2b78991529785b94f28e40d3f058a8e2bc978d31472ecc08bf30c6044fcb75acf30a59551767589f86b9751572e6b2a968996b0a79d6ad8698274438af29e6b96ea98c914b2fc3ad230baa966182ecd316f54ca5a5e1573ac52c9f16254d470b19d617ea5a8a2462c45f88926e738b295b2a65146b94b14b39ccb16b35258c6987b0a922c5bd951d655454c588a52ec22d4f0bb4bc1a254cb75142dd813cd17)
(br 58
(k 0 0 0x0)
(br 198
(k 0 0 0x0)
(br 166
(k 9 37 0x918324891e63ac9fa761e635c699271963ac32d071ce0f35acbf29c604a192753c55ca794b16e2c52f02a12341c2ed4f0d55ac53d730c429c614ab818b2a52c3e8952aa354cfa4630ead832aea15b67d812265cc43d6b24ebc84fc5145c90f16e41d2324ebc96b1922c46b93b26406391281ace55caa94b1a66045b97d1162469f8bca2625e8394324e1e69d97502694b5149398122634cca9752aa1886a962689275cc9117e27c3b821164e494b12e1031642ea2c9d6c08150221042545116334cd08450eb264128c71761c42482491a13f244cc92709260491b2a2043e98510a19428a429a2276aa8c92d2354c30e920e22420e188a90a23cc3888921e59cc19735e458997083af25c4d69131622762464eca76045ad9735203ca8a60431276b99c92d25283cc97a066245889f20e3acd11911ae332229b116e0a91d22dc738ca35c58b8a1d2658350aa268438555d432c5392a0956549792753c344bc864b0a2c4d48410e22e4514552d60aa255952ea44ca798627651c1897912753c53d3f26e2c69782694b24e4ec978a90f2538991a2aa8344792f20c740d2f0cb25e43868a2610e5e45b9163364ed6b06594e344f313f53c264758cb39c51c3ccb91a2064408ab18144c289860a731c084a92546c41795158529ca52149d)
(k 9 23 0x9b92f09b9e62bc48ccb18e35c614d319a25ea5848d373ac18e59c458b127e8186697e296738799d619a324911ae4c851ceb65cc0af250c4bc66a7625e16332c758b727e51c8194e35c49a0e0978bf162334638b703ec288d27e28e758a3a1e2764bd07102538539ae54c890192448b96652f059d2f3cc9f93b29619a638a389fa768785d879a6e75869a0eb2844a460b2172165c52c42a82ec2149f10e758dfa062fca989ba1e5e43252f234143155230f30389725d94b0ab41c48a5e09a9f89f96213a235651233ac1e65899aca9a21bf2766889783453b0d11329787127425eb29720e4d08d61dc2ad070b396516e9790e2de9f82cad888d4bc8788b5e40fe5c8a73a44a829c9916e2bc1a89504d114128b308b2ec649233344bc3f8d72fc0f34fca58776547482899919a2ecc08468b2254388e91144896204bcbf2061d68392a1dc5c8b18922ec598712c41285510a1222c4cd0ca3245d30c30a7386697620c2ec6592352ca98c299217939cc32ae4bc5b84489da966b87589ba9648cd304b89f2ce22c3d95712620ceb12a30c699621965f89da860d12ceb186693f17235d5b2ae2bc528af1a635c59ac67244b8a72be1acb79574bc3349faa62b64dc5396731667caf9572de5b85f2462a65a48b0c0ace4e9e6162106759572de34c97897a9615334c7595b5e43ac7f12f22452d5f13b48d0745c0b11922bcc1a76c39a304f8bb1ce9d85898613a4185d14a75868aa62fc449950c35e41329d9ae40d27)))))))
(k 8 25 0xb294d16528a5e46690a1945284c97e43c6b8a2a0e1d45148912f2745e49319634c28a8192d3524dc3a8bf2ae43c9393f196538eb1161071125588712614720e1ed790ab0a71164fad65c4eb0c72bc14e819ae1262ad1b09954c5b8b2a5609f3ac4bd4715e24cb98b725646c6b9532265d8959962066984fd1b2867386482ec7d09341c9589f07f3246086d2e21c4b915e1943a881a8e514cd02a57c3694d2a650c8d91316e2e43284ba0e24c6b9321767384fccd0c24a83a840d47286b994d28a4fc1a63a92e22c668af30a1769594261a6a0c5a0652c8da5e44c5145152d30c498d321e41c939751163ac9fa9e06591351ceb11a1ec5f92f2e2324ad8d72a650c958e720e52d17)))))
(br 93
(br 173
(br 135
(br 121
(k 8 28 0x2a22a4a9a8a92864a5a12509721c58a5a34c45c4944e8894b42a8d351434469aa62a6a88a3a9e29e6689d9b6246a18b9a96ac864ae228a53c3b9472765c8ae94b17751ca7a9229628e28aa49368d89da262ee2ea5bcb2854a8e4eca1ab252c50d5d2ae6152f0a994337660c6a8e751c9796719a44cb095129657465849172b4834425c5b91216e5499d2a22b2538cd98f2e64ecce9774bcc28449656b4112589656041924789b0d614cb5861182294658a73062c46db42969891425e45c8851a6204b3ab22946d8713823341dcc9151724b794b28a624bc98112632c5c8a1494ae8979530c2574499172ae1c4478cb142124648b95a48da6e14e53c545592965e4a493715d4bd4d08d91325e4b4d0854a4a2b8a131a1523698b27629a564b10ea27432ec594a14e4bcaf0968b2515750cd28a818db12f0a9495490d55a531)
(k 9 26 0x698574d33a42dd591925243444d8a54bc43897063931172818af16e2a44ac7d192514a49260d12569785b29e2bc4587720652ca712b32c1f51b15d49c564688d550c9798929a5749888b0b22dc2e52b0b744cb58468aca5e539a62065d5611452aa614b996124ebc831d4f3a43447494b0e929ccb04e98e2bca90ae98e64a4645c5cca98a78e94b4399030e924c379792e25a48d88713b4bc6988b94d4ac898c4aa2226989ae05193a4c4bba4659c608e92ca54c589932865acab9692925742c4af11644d470898b125e28448ce931225eb58acaa6294d32ca5cc48ccb15231c64947292928a38aca760624589129592d28e564b2ac22a66ba8a55445c4794b24e1ac6ba6e24a5eca5a5e25ebc896ae211624e5146b9732ae5d4b297926ea796b5344ec48ca7a8a52cbcaa22ba28e48cab98d2ba52c588612f25c4959370de544a2a9e494979d2256b485893b4c44bc8ba926d851c65ab255ca198929a6049595d12b2ea64a5a68ccc98728628eae8d532a286a6ac225ab89670af334bc94b2624944392f2362c251cab830a8a52c325252f249c495430cb4c432ca592f2e25d48daba1365c8b98b12c2112539712367485649b15e4c46a8cd53c4c4585452964bd2b48c53c4997913a49ca59432a65748d88b196b4856454925514a49552e25a496967276236668a4a5e8b85c52514e2bc5893b09b31e658969ae54cb4949544e7))
(br 87
(k 9 37 0x49a7622c9389b9252aa4ed231664d496819937324a385312e24c1354316f5644bc6b0b335c02e94e44ac2c2a2e5449892103d9432924c49a94e09259858d6155c6b95325e2c527058541091a82a29350b25c4aca2e4b4b492f2a24c49089729211c5591e5ccdb123058ab29386b0a650445d3b32650c978832a26180e6ab86b19a4bc9b8631262cc4d88345c61a560db504b28b13225d49689b19a4bcb89932d2524498c32a6564b71032a4058a46ac8a929214c95a4e544929572864ec5b9960a935c919612a23344492146c22c9a9722066984d89088ba924d52f0d79368d88dac22baab8a292f0db4b49a9312a624a699872b2a7834c6695726d431230b126cb70acac25244d9960d2a9e13696a46136c3848d1b29ed78ab196a38598a3a9e192a089d236574bbae614e1dc479592464959f14f1534b53b12525e54cb897325a5a42c8a9172554a693b2362f290b0a1211dc588b72365ccc32a240cf309592728646c4ec93186819d20b11063445484dcdb1966149a86b1362cc248a95642c46daae30c5055d0db525171534845c8e926250c819d625629e5649b87f1261949582a8650ea0ea2cc532445645252f23421cac94a0da2c85087522cc910312b1b4cd08d19a4d87496214a2d21b4cd0c94bc438491561165889d11a448368498ab16e4bc368a73a4d706f1ae3a4929721d229c1748d15626c4987b10e2c41b88b2a406d26ca908a1544bc850f6194a88710438de5c8269ae0da358a51512cc45875354e7)
(br 151
(k 8 25 0x2b21bf06e2cc1dc6f44d4114e30cc293729226c292505172ae5cd3b04f0dea781d48552c5052b02b29aa5a23c5bb3e16e74a82898b32864dc2dd4b12d2ae5388992d35c44d5d08b8a75649a8a12f255d271135d45a466d27296a486483ba923a4c11414acdb02948507e20450a262ccd30b993b2c66b9352565745b9572923345095328652c35c9688726e51ca994329629c938b71425256916c4b4ac95d2ea21cbc855c93a265b8b915291855d411a648c9389b1b6988649592925d452cb79772ba58c4b97526e2de14f4b54b2c6ac94e1a252cae8c116cc29e60cbab2574a594f0aa1925d4bc8a92cc564a724e2c698a4624e8b82aa9212d26d432d216d26c9d9630fe5d4cf84f26252cb98b18aa2baa7827aae0ee4e9e6193276ac9256142aa45cc28d52ae4d5632da4949d9314ac33235c6645095262498a825d4c59711863245d43ea9226a4dccb86b2a6748b1b0a16e93a3673921)
(br 71
(k 9 26 0xa8ab2a78752869192d02ca06a091329226e4b55518f5dc46d6506d29e3d8b39aa63881afe142928a792d23644c19857162354bb88b1a259c92a6a091a8a214a087526a818331aa2c4649250ae5dd6f2a619209a2989291225c669792d22cc58829ab211242850a6e10a32896b0a142688c112519248c9b8ee13a49a2e31230caa8d1336594274508a3292b7828c74986304b28cd10e538259aa22c5895349c3549399608909a2c65489d1262c41658517219a2249704926d17026a6a504c289b27663858d594dc53ce928613b30ca98db40c49d3113b24e90858d35097505132a2758c78658548a79492ea5387730e26c8706d44c668b112526a1dcae92336ca18968baa962e4ae91b25c26ac78968a12362e56f4dc49a2e54463d9f27640cf31a625a2aa9d95128a524658d332e4c49b853a0622e1dd1b0890a920d4109ab0a2269d9722ae49d9f1472064dc9dae613a5249b05183aa429d9732fa5a4a094926246c4192510349c5b94b53c4844b53b11a4d49284ea2e4c45585936cd7)
(br 63
(k 9 27 0x4d4ab9371254c4b496131a524e71ae2060da9198750458d2b1a2236a98eb1632aa4ad27065d232821ec469732c2334e716e618919b626e6082b29b8cd296494e7196799130a70b94b48d8c314b1526b8309692a646c4d9e61e66084d9622b29b82a877334959130891522e4eb45c4dcd316931a0a140c3251714b44cc9a5a18eb885391330428e63a6e18e30c40c7b146b1891aa216e45c8b0c12424acd70a498b16254c9397540d1b09193719a2c429253a5a44ca989313646d173cc48cd353c49c969450db4d4988872a2484a994b2360b755c4b51729246c295030c32e4d71514ac1491166da2e538638a71d228ceb893a266bc559732964849894d2a240ceb0d516e28cc797310e24c968b323644d231962827495d2aa524a59412a612cac874a46459670a0aceb19790b930c505252de106ab891aea2ce4aca712b3ac28295a2e1125043291735c59d5139c22eab94f0b748c8192126232ca39e634d7f)
(k 9 29 0x46c0755d50327622cbda8e4d4a994b24a3cc52c9b8cd08b1371dcdb1261ec4dcb112e2e463a2e0a736c4da5626e564968f31722a4748a32a24c4908368e94aceb014e8b8a65fcab9b64845191b2a6418c79660c32561d4a4883102818a52364845495716e52c2069d8e936cd70972366985d537159077106564c916e2a474a4626ec58aba56206758a5a2e26e58848d751e645c5898b30c2ea749ae25aa49ce135584b49411694b44b47710e534818e9236484a88d31e68984989092d2d611a919352ae28a5548d26a66d2706e6d8499d68192510e3545884ad0312b2c29d8832465cc5894330c40d410a310e6581f95712614e598d516232d1709187749cc11360c33a4b98cb24a504274539b66b86d89da2e8983d84e91a2c46a86b986504658c12a24b83051709d28cb711746c14921d1712e4b48d93b226798d313b1e62c254498aba0e946c79961504618a7135276b38a8ab21731729b8a7186152438e92ae3345b45b89d1524d85cb0a18e4489690649c30d6148c2c465d670f346c26ccd30a8b9ce0a3a4e539231265049d80f64e8c90b62a45c89190a4ec6a8c129c4ba2e24628c4990317230c749314ac45825cdb206899511750da24e8995708e1ec918baa6e206b194911318d40cdb0a745c51c44c932460f68b8b720c40c95aa222cc712309d1924dc9592312629454a2e2c45c9132cc44c9b8b346c182089284db45c528a323624c818b3172798a48b31624ac749212c65444588312630c8191b2264d89593b09d36c45d2716e46c5c9ae1592a260cb92f655c28ca91125a4648ac99a3ac19aac8c91524c4b4a0622ea482463d9469388186493a2a4ae88b0da246a89692824dce912735c2c52b39c4ecd353c6f))))))
(br 163
(br 115
(br 97
(k 8 22 0x1210852144e8de162a895904652cb911b3345189789e0b12e4a0891146564592f225635814cc916e4acb488514f2842749197253819abaa9e2848d9271625cc62c7717225e95895afe0f8a783385ca86919690f32b29791b24eb789186693629e588a12c64d49294b2562868d8a1a4e7488182752f29c8d88324ea484b4b084eab246ca88539724086d16e31c4988319a52c588a88b222d0f1752c654ca58eb24619cb98b71e649c5fcb109346c458fe14e53c0da648cd1622dc428a71733a4832bc28ca48e912656428d0312226cd7)
(br 146
(k 8 25 0x4852714624ca58e9116244528a499624e6395116146c4ac710bf196ac85851b3165cc4daf22de53c5fa6e0ea2565c8910b6164184a50e213646cc687531c5b85291229c4588148c0de5e41497249c488a511b224af0b12562bc908812929785c855a5e5e49091b0e24ec4088b3cc2f2659a511224ca99430e2878146938ce2bc45844a364ac4ac2d93b26e484558af3a4cd0a89612622bca094a22c1dd4926e4bcac8931964ecd7053d2d1dcae97328a5acab844a962c2409432424dc9393b12d4ac13b26c812562fc52a361121245291b21e6384884927c1d45f95e648146b09925443249b91b31c658b907729c98863a9222ca1)
(br 83
(k 8 23 0x1aa2ae5049d9372ea5e440d5116e1929789d484334a3137554a48a1b0e1fc579412ca5145488b2568189f1d69694b0f32929a895a6229e18740cb594b4bd0f08d35c21e09d93a28a2ea061f52d3249a83e9722844283b94a2dc4f96115252c6b9d221e6589089f2fc2825845094d324a288d2f24c4a89590aa9924488506a9872042c9792063a44e86328a5c84bcd52861fc7486aa5a548a29312a2504908912562146a8a132c1d4a88469525f8818c92bc20c3b8bf36e3cca18cb29440c308a333523)
(k 9 27 0x1d4528c7155524558e905d126548850cb1126a83f8752c44ac9d08312f524548d71aa2c54f09b28a12b2bca912b27c4b88118e1dc51836a062745093b1633547587516e1d8968ae17eb78891422744845098e12f354b59462c648d27276418548d50a349c40c9b17b4bc9daea0ee49c5f99a12f40c1942792b16e2e45fa426482250313617e91891a76748968d52c63acbe9872e2594b58bf52414a3352326a5ac4094916e28c9d8c93cc4ac9787f12e294a192d15e36e294578cd29211b15e819924d8649420ee6382c96f0c22ca4ac6a8a550c8d8af20c1d62364dade27ccb0a90c209e3b8c72923347988d99227cbf5040a681890a821ac40cd51062345f8b71964ec5c9ae378819431aa87850d230d510a9b8e924e664b89872d25b4215610bca6e4ec939595243a893aca55440c2da524a52ca5851b0c5a6ebb8449aa5645dc6aa424c4758ac99548caaa8225a2da574c5a363ac9088da4e4ec81afe24e26c6593e1b75045c98b1413a49093b262958595495d45546d5351aa2a85052106f4b405340c979730aa4d575292334770be49c5d4978a529261c2989f2fc9582fd8736624c4b9712c6c58b28919034b452491ac617ebc89592d2062144b8b749c0ce5f8be1548309b1522fcf309316e4ec2a9aea78748b726e13e3594b1462c4bc8ab13629e6b8cb2743a4a68b125e5cc449790b12750f1f440c07133455521324225890b23544c4a91629597913b564a48b98650de46c9589b2d64eccb0449525449895d0c948c4289f1623545055908d524224cd16b53cbf12b29e49c49d7f17e1c45b96b1964ec5fd4b0c624c29465a926b826cb143c8b))))
(br 121
(k 9 38 0x2ca2921b6c38fa2c4595250db14c3794b0fe18b53c91b1e344539430c654cb985b12525a53cae8c312d143282a493114362cc9896a9e5f8a78ee2f6a28a7ac609aa582f61521dc3e8b938e6ccb1ab25dcbf29e555252da274c7969186344a586486f0ab1622941b4750632a46d97e27461a5ab982b25057b159514439af2aa58d252d263c494a7246b386892515958cb38c12625e4ae94f2829b8b4b2e5eca09b731e144c499d3166149a94d172514b49552da5e4a195d2e25f94f2ce5256518b0b297ea08d12ce48461a369786d92d2e663ca496e23650c4dc7712f29c548b92965089285096e8982fd490bf504ac889a424c45c86f15268c92863246498a084857b226274a9ae6284ae8a7292ab88b0a51aa54c2c69b8282b189d4dd591592c6a29712aab285fd492b212e9b94b16e22d2d0d52ca4b58f09311b52535141126b089b94928453d230b4a9e524d78a72ba61c9198f2bc525430bf246ab85555726a89a2e11353d3b12526e55cb492d2ee58c6685f93724a14348d9f08f5bc48c6f0a6ac891ac24d4989510bf484262c38c111e8985f054b6e3f8a591716ec7875a924eccb14f09b48c1bd432362ad0309a8b2952199544894945c9031354ecab85cd2548cb49172864bc40c274ca9a261c29c8b0a730c528a2a9e5ac2bd254c42ae9791312f574a7a9a0b15452d0345650d154c2296915e22c344d512e1ac65a5a1bc538b92965e41a296957262294378af4bc244a79792c265c498a731e5ecab8cb2968b8a9ace25aa8865a7630cae8224cb9c12e2294c59991652a42fd7b2462a26d8c34b445c93116189324af2ce1626589ba9629c5ca4a2ca40ca9a8614b49497a2614e30ca58db2a224c6588b27628a9194f5355915914e33454543196304b295d1a12f24c452973182544a996b2cab688b12536c29d3712545c2b296a9e1654dd1b1314d453d3b5250f)
(br 117
(k 9 25 0x12715d48c09d2a49588348c48ce91a224ccb048cbf49d131860a91269593114e16e9189d36ea08539250fca485ba7617348c29d3b2ca5254f13b2462789aa0614e4ec1dcbf2b230ea191327c27c5b93b13a544a09132424b83446f2ca35453d3b06f2941ac9f0a913e658548fe0311842a8d12ea3a4bf0933341dc468258773a4b48c3276534988a92843a43a52326e4ed2d0a713666cb593714a4b4a583f22655c5f8a18630d644c4d84f0febb89f0a6594b90a52864b45c8e91969aa6e4ecba9670d626c5387f14f48c278ab1862ea508cd07f36c5c89d8909124f93126a09f5051340c4854912b246246898a1996292a78bf49cc70cb04fa2614c2e93b2ce20c5386b10e54844c9f224968969791265647f07f63c1fd371670fea489392b25a2745492327616e5891353c44cb945c32c958ab1b619c379512423a4b18b91124c4539731371372242dca91721b61fa461069a8a98a622e4985ca762b26195728640caf)
(br 129
(br 107
(k 6 16 0x2564ec618ae81f47f11a16cc328cb395911626a89861a4211a24d4111b27641a76a0a4251496846c9d2424783f0d6242989612265cc9385f14f1fc53c8984793a9a9b60a61bcaf)
(br 99
(k 9 33 0x141214418cb0ca86d2aaa0843a464ec2750f1062ac4684d1f45384784849194a538ab1261bc358b4936156898a08820a51bc3e91a10e29d7525614614c8307a1271946d0851492945588d2a4890528fa38824e6d9494bc879230ae32c95aba594a88cb09221446a825ac8792714e5d49d94d26a2ca104a52ba5c4295210831d498855d2f2c64ec988aea4e484aa8e95242942b92606f0fe4495626a194aa93b08d15c498ab2a414950495931294a288330a484aa9751d22c8c22b22d226e2ce95a8a36d412ea58453d491411f4a681129692b4bd5502c88d21e4aca70fa9193b15512411aa294d16323649c9daca32841819d41146448310a21c424a6a2aa684da9712fa5343f9a3126654ae8aa91a504559a513e6152112126a29ca904d8a73424d4570670ba27c879b628251851867242a494a6482a44193529223c4b951136a793b021c8339a0c4a492d2a43a951504389aa2360cc26c48ca72561046594a2362b853aa21144787d156668648318a491a144498530de14e9a9122a22149a89f3a428237849a6a25eba83d04111a6d9311494ec5452310a0a75d44294127c7514526a1f42504293e48c649632364c4c2935124042449131924ac6587126225e3a86593e15ca51412a4a11490ae1b42e86110a29e3b923136514318411061064985391a5c81d8908978ee27446a262823a49b09b5244c441113584a28524a12824ec439a30931424d9210492744844e99224289823d272269a81dc54513284db0aa8e926c4153c29e32489871274650a110a2745c8a71569583b99a354c30a9015c49b6e548832145645919a2842287515630c484c9163654152468ab186544228c96841d4acaea2d2106a08aa106234d2913312654369752ca5c93104bd692245d551151184358518b211250842843946324559752a44bd7308712f28cc189353c658cd51421c4bc8992b504d0842a425d48d90f354d1)
(k 8 25 0x48dbb4d46d8890ee0fcb5a1e2465789390624c29d211365a54f0d61862d614f1231acaf1b64d4c30ae224ba89b156538a79631d217cbf906978478b11d2324448938530ee1d296a1e0fc36c5f14a11e3789690618cb5ae610e43c3795d32c36c49d0f1125449793e0754b44489b246a0897a3605384f8972252f0d66d8939a25ccb09311aa22c9a88f21e21c3789323626d430c30c34d51314f2c244c9a9450b94c4a497f15246c909674ec0a73245887d1366bc5c92330d2b0c91625148785329e5cc224ab4bc6a9350534b4af22618423c7d10e24c3f83e93e46c9d89b2561bd37)))
(br 92
(k 5 10 0x89a6a479734ecb592f2ae53c9694915e06f2fc8995725e2bd1b)
(br 97
(k 7 23 0x60824c4b4a714950ca58a145c2f89f14543cb992d28245c9291e62c5a57f1a25cc3593124252c530822363b83ba5e49c45d2b0b29921253250f24e2151312b16e24c519450c621c4f9270fe204578a7182748969ae6d843c591425149a92b2364b4b1)
(k 9 26 0x8d824c46ca5957594235252aa24a609cd50449517095a82544ab9255751312524ea48a4a5a08ba265494914a6581d4a52bc52c15265a26304b994f2ae4b45792f11746d3515712f26a45ca929a524a893125a1064d89715e112518b7926282ac92714e6a88992f242524a7865a365ac538af24e4e88b8928a5a2e58cb9ade5ac539272922bca7a761494bc10a4bc28c7759453d2d50458d571372849d8a78499372fca49352ee4ed2512f26a9385891611e5b8968850891fc5f8519821164884d12f2764b4b584387d3a49d14160cd713715335caf12725e2dcd117e18c4187f29e24cb695731260d4928a52c919711651ae2944894b33650c9a96958496841892a8653cac96716e346286aba462c66b94b25aa089195712620ca196217e24418caf08328429846cbf24c5b8970aba8217ea4a8628223c5b94b35c5945cb9824a5788748c9a92d2d246c2a6aca6e5849393110608f5654f14f24e575490b094923c91a761922fca493745c0a6a79253a50f0b2a2e17e45c31d2d2a613a6b85b95ea0973276282325232424bc9889f4ac1311dca08504772ea50c959232d2534a89212625faae4d446d3b04e9266389d9ae1125b811a9789f24e54498aae4ec6b956022c9f2743a89319a4490a10a24403ead25e5412c2624b7aca0fa1255721e49c48d2129a4d489067126648c49254ec19c4984490a35c8b15d2ae8b94a28245c5048bad213a49cc912512f325572764c4a1141092a5eab9752865349a96303f8fa324c709727c9b86b8ab18427d3b092a3658d4f12f5bc93892a1e74a262ae4b49d8acaca112958489575e455c611635a4299490bf11e5c54329cdb)))))))
(br 135
(k 9 35 0x7480a15942446553c2e8508ea13a614d08b6126d185bb0e2d6608b128a748a52a63545c8c4b1e5c52d2ea574074a5652aba5d4659430739d245a9a29ea482c44988d11625c4f97d106524b911e46c3a8651365d4c31453444dd4b12d1376245ca2613e1a26d895986256738bca4a2a69b846c92a6ebb8cb0b929236cb492b52c4ad03061aa659c698b71a24dc6da262ee66cb594b24aa78958959ae52c608d31a22c46d9b91969da6a27639c26ab5a925353101fd251a22046b8934dcbc8c319630e9d96b1d25744b54f1ce1134d53113552ca694356455c2e4bc8af10615caca9e354a9869a5646c5194b2d61821225884494a2e44d8931465f84ac275132244d96e1b68182c9861571461ec5f97235444883296538538a514225659cb92263545f94b31c08753cb90988a52965c8d559cbc91b2e62dc58957116224e7052a8a39cb398f0fa52ca68a72f27485f815e6888b494a292d14a438518b115e2946a8a114e52c749ce1d26097d0e75354308d2866ac8998f32d230b109286d4948914e9b94f24639c5797512d2c4c896d13759c2945f9131244d55713552d593a21652a644a8a1534b58f1372344957915335448ca5a361234d4a99822845e4a793752417e928d124629c6a8a1182234cca862921a14dd5911630caea762761b6ac93a12326a2ca6229e11e2fd2322629692843a8617e44d531ce1461a2438bf2764dca72e44d44d5135a429c9d8cb28618689965534f3)
(br 115
(k 8 22 0x9a85ca9e2de196588a794a2844e81bd4f04087a6a88714a4944dc7f2e407a18e3f9723543a89114a2cc4584899a5f84dc3d9462cc61a9e2bc588a72e4658cd116a2a4626e9297235c4e96331e5fcbe96529a22c9585dd374d51b09189197e274a18c4a9e35c895042e431c11a5f8de22c2946148c0daa094f3540b23b94e274274b31ae33414e9198632d7916f0bf29ea09212b2b484ac45a821572fd6b030922294bf494c398f13a0b12fc66a9e0b12fc8b48c274b5afe17e32ca7052a8257853a9a5741bca78b14ec2463787f14263c9d95329a5fc578d730ce90c324aa4829c26cbf14a91953276244a08919622745085f99a32c619e617e2249f0518de19a55ca71355fc9684b4668a12fa5553b18950422cd50d53cca2891a6aa781bd235e4354959791024d56926226aa483197205ca56a79492a62929d98606f4dc5c97f46d03)
(br 179
(k 7 27 0x8d1e628c698852ee514988c72ca2842de9196e5fcb48b2a364b41ae5a51b1d658c3f826a3ccb29129b9691625dcbf0d731c969592626d809c798aba3660d372e458c6d92d2625dc8d8ab15e3cd0329230cb58958ab8d13464846a9752d25146996530e214bf2d622c6192d2925bc8191b54c29d4b0f3206a189f14133e35c5c8689e622c928c32468994f)
(k 9 36 0x16946d652aa484ab97f2754129644cae84e842a364489b0b24945042764b50353ca51aa282a98c315613b0db53c7594b1468988b1a222622c92a365c42acbf88b08955c4d89328a32ca58eb5dc284ab92d242cc8c30895e426e9592d242354a5ad25ac4dd532dc98814a8192136c2826ba2630c759252864c49704791335c7597f2424ad4d0224d7504459252763ac6886b8929d2898c34d423c1823e8d12362949a97d2f226d4f48c224818d511a3345884d4d744c508cb1d648c618fe0469ae9d8c32465386093e13b36c36c6a94d4845b9231a654c35d571962a675943186578485030212fe749350db5e440d690224469b62cd4f46c2dc8f1031ec2249f12135c2caa08ab25629e29e4dc90a8209e555231562dcb59120ea5086d93e2469a82869b9b6b488b1864e8d5047a364ac438ab16e48ccd0cd3440ca27c228d72ea20613e206a79b6448a091a11a91a6e344928c344c22614f36c8994a1fc6ba6e334689711865acb2840c184378b71d6529129d8b26389b89085cd1b2faa7a7652c659432ae54c759255241b65251b0d163caa95d14e54c4857f07748c4f9e625a44c29e0af2fe42a423ad3b11a5d4a297929a54ca08a78af48c989254dc2ea639a22066a89199a1d6588449233cd5911b0b114a1b63365051b053cdb26a8db1e564bb9530528a72da1b44297355c5195348c25c4395e0af28ac48a9aee5f49084d26a564559431e65a42d9650c628c899d6448244d14b424475996063a82449ae9b846ca797b2de50c4b9872ae52c96a8215336d2329a574b597714e32c698cd11627c639d2524bf0a314a296468bf08d44c8d9650ae2c44b8a29e61fc48ca70908a34ec9f09f304246609aa246558798369aa1e891a4a246698908a32ae44c2f97f1266b83451323648c81aa65ac5ccac98608d4dcba95909e2c45986b1d221c4f88b25a2844e8d32864ec8d9032bcb9))))))
(br 88
(br 168
(br 115
(k 8 29 0x1cc13b1cc2641cce91b4af1166186194e4dc4d8b19563ad4730a5949f94d2c6504aa8a52764c55d04c97e564f30bf2dc5187716611b1b43c95514a2ccb903c96e2445984c9723ccd51591470d52449f9463ccaa99613224646c30d6f2ba4945284d932518759e6254598b91aa3087480ea3f94623ccb0a32645f8890a33545c8f312aa589083a4b392d296a388b1126a4b09732b625448a364b87593e12a07524a515892fc46ce914a244309351720bf574d519652d2b024a4586125a30ccb28c4a94f0922dc958970a326428cd51122e428cf343c1791d49895905388da56578610ee26c9512e0ea969211726185c9662943c88940c0a55051b12548c95975052af2a293b0994c44953511b0d44d448d252ca294bf89f0eeac84493b2461842286d2aa5f43aa426685e45b4b90a59729584684a244c33125644f8772420d4528951413a49d)
(br 131
(k 9 29 0x1450c10c340cc3156514d35042bd8704f0e6c4881a7627c514a706f0c340d6b13528a0d452b321a66a8c48d5344182748c2182a592519a95825644b1213e7494b11653c4790312e6d869af21993aca58cd1a6494790579a630c9d89f12e5c861ab21721b692a1e1792822297514228a7483512615e3ac4e92a534a7857a762f2688cc96e2945bcd5030d41515891472e413530ca59372f21fc4b9d22e46888929e2dcd30d329a878305411a62e52546c2366180de29c689a695895a4a2e4558c328e4997e03aa4a44a4211b12b54c790c2254468c3312124a092132c0935bd5714218613aac84ca8a20c9583506d344504d314a355031630ea24581051a4a50443d35276634a392b2aa65832c8794d2824d4c0af230c69832d7940c610450a38d3122274c3564608a51aa2fc28281996554508920cb5649da9614e276256818379a66187f21e2dc528bf3a42a614268ade2fc418910a524c6a9472e64ec81834d03304a59120af2be658ab0c26ac958b70a2ab24d4db1a655450869912668398af2961a68189d2e523)
(k 9 27 0x28c4b4993ac1a250a260d43ad5312b22623c3f95327e5547712b2ba6649a93f12e494aaafe52c1d4cb025cd31653358913a304a283aaf2294a58cb3cc3cc399135644fc224d326a32cbc94715e4f8bc91325a26424c24a578730f334cdb25a4c424d9307344c65a360a52624b48d94526a5fcaf3ac0d534c75af230865a961e644c554d325c0af48c309353ac5e46243b95e32cf311355c15e4992e08b32d4b4fc44c23465869a269bab25f8798959230fa52c698930d54dc3f97e2849d92d12b4d4528b310627c4585fa26274619721b60cb14624c4a95728e9583aa5a244bc91b2d6574eb08da6e494af1161844b88309b8db24a5b93e30c539d240ca32f244c6588d14a1fc3b89305794e20cc29732c24ad2311e27cbb8a29a23a46a9572a625c9b88904b56f514928cb1794d4ae94b1231232bd030752442649714a2ce4d44b93722652c28d2d5641824c88908d26a27cc788b2b65543a9a29d8a7860a46749b610330cb28c11960d10ea6646191b256094498a11960d42644936d351d22545293a12e5c85c89b9a94ec9189697e50c6584b4b707724c6d889afe0ee5088d2ca2de4d4adaa632c2243ba76398a993e1256246112524621c4f91336e30c19691a624fd790c4a4a5789a8cb18654c6452b1a2354a19130c127d0311b1431ac9d93f26e276a79d22061236248189f2f2538c326e46d4d0aca4a2e4c49372a6312a689d8793543a9651d2ae9a60c32b2918a29a2354ae9350619328d82596e54c48cbf28626240d131792464486d9d22ae928b951c2bc9d9032961843e89709930c2bca70a322cab85f9220c31d49d07532c2fd4d1032942fcd5065a7650c9b95329e30c3a8c4a5a1aa988c093749414e5c8c225a1d50334c6043552d28632c899852ea40ca5835262554c13cd0f)))
(br 144
(k 9 32 0x4949785e47f3325ac8d975262534ac8452fd3f1b65746893b13a3345188b0b74dcf313e15e538054ac6a5a4aa093736a694c29552ea5c41e92b0f22366d8cd29a4bca7a0e49c27c15941ccb112614a51e6818236979b64ec8192720e3a82a5071361c4bc93728646cae92d27628c13e1e4af2564b4b58f30fa23d0326253c9791312e3045f9aa12710e4dccb0f32bc4989f2065046750725a16e3a8db0939aa41cc108d1143886a8f224e2a4d1097206504518a930a24c9393b182448cd09f94132c2bd0710740c498d52e253496889294eb0579aa41c9297209792308a134aa8d10ee52c9f93b164518cd13a19cc29255644d92b23644c5f8931e632c9686930c50446c558eb12611614a4dd412ae4ac6253b0695345049bab24b4cb0eb27e58c9793725a1e44194e50ca912b4c42286a88b2bc5654f0e212a2dc8906d4941aa4fc3f89f24a24a9384532ca187129e224a312e14a4e90309124a46c4589b256184c49410d21f44499a0bf0f21242e8af0a61c4b89d64b46a9311d428c4b90313a29cb9049c91ab23cc9d9032361145936a694c28cd2ea4ac4e86930ce7)
(br 152
(k 9 30 0x8994b2c2534b68a51164b4a79450bf12a32c5288b15e52c6892526e9194114e4ac43c27849a1e25c518ab15e9295212e228c125627e97852aae4ec5092d0ca94b495591792b2ba82ea548ba4b4ab99929a274608d22961528789f9824a866857a4a52c498a12765d44fca926443c4bccd1d4f311349c2ae44d0f4d448c246879a249ca192d0991246091312a0d148c9a96b13a304479962a4344ab03b94f43c6592d27ca092b40c1045f9aa28656449cbf1261528193b2822828985fa6e75822cbf2e426443c958309592b6584b692b282724008ea818b728621e8982650f3cc5f8b90ce8f325a284a593b24630412aea2e449036d4f0d28792b16e3cc5f8af1820941aa8a32c28a939d609292986015eb8927256234be94d264190751e422c956645d5350bf184a084ab92146dc82a47993725a5bc3c97ec483cc5797e2ac8190f5e44b4a514b02b94e2952325a49ccb0cb19a24852cba92725a6586125e2ac4b8af17e6a8658dc97e25c8187919a24e52ab2079334a789917e9285f87d0f22949a92b206494b917127e2fc4598d2fa534b69612824acd498905192f5159906a564ba8b88ea1325793504a95e3492530ce7)
(br 176
(k 9 30 0x65a36564a9893a0629c495072aa0db49d4b083a3658cb99552963448ba7e14e5b4489d626a8985e54520649d2312512532d3b060a4e4fc668668d12aa635590ea44cb6b1235414549cd49132e6595791a26954d28611311732d2727e26a538d5312574688658a548ca1b320cd5e49190329e304a1832cab99a40c6093b514f32563c8228689410920a7494a087d1a2668aaab20f221e6088a6d83d043d555159929a1b69a8911231d44ec8b94d3cc115031892544d4d503c925334e7224112ae90f25624aa594d123179574b297324a15e73a7e50c9a8558db06daae5cd2322e494a1a4e15e24ca18f325cbf14114529679879a82a09e650c59d8932cd095306a5f5230af0bf4fd251251ce5581fccb44c4b8a316324c19692a1e282668504cb3446086591735432d3b0a0a4a5644952329e344609752aa2544945190f2ea29ca78c11a25544aa7602532d790952ac1a8b19aa50c43a0e0e70a71a49509a5ccb2907179294b594f1823454d05051b11b334e730644d350459964acab9552e63549195328656527055a8a2826a89310e44c4f94f2763347983540c2369a860d2b514c68d50e757445d6328613eba94b0f34fcac8aa8a70e7514a18cd1a22dd232062ba48cb59174ec4d5130b70d50bf4d4cb20621d273aca91860eb29aa293b08a1f48d917095654c29752ca12231e49ceb0539862850304528c0ba1245b86a2849715216e45ccb2269a82545d11a5ac918a929e27c2a54114e274e712b15249cae8a722e32c8792311a5f87387592332c9d89322643c6d8a70bf24483891a2e28c4e8972944d4538972ca634ac95516e2fc49d991d4e9)
(br 166
(k 6 23 0x4a95548ca58eb1362dc7986250cc78892ae5cc2549390314a9d89397241c48c87a5e7246888190f1234ec9fa8a15d10332d232aa2944b94b4dc4ec268eb44c514bf)
(br 160
(k 9 29 0x4dd431063449295b2c64d4a98a92e657957036caf45c4e8611521fc4597348c558a30958972bc1a21d4ab86f2bd1b13a56c4f8b72869784955744c4ad4b1251261d425c772ce4ac6889d146334ada7e12e1dc51a0e0ee24cd509597e55cb392329644c8b8b7145304174a50b70c1a2e579aa246ac89a99a758528d5284224608d11aa294758a94b45149a89a89514a978a740c46c4bc20c75953286958b611450d630eb2869b8a9a0619a53854c7999a4bcb70e21034dd790a29d6918970ab179264a3155564334aca4a1529685b92b1466a89d39c4944a92b19923658c0d5231227392d1592268183aa6a36c4ac9a989246514eb1250946098624640c8991726e2c613a2b6554b695d19aa2a4650cb28eb29610746d3502dd070fa5f89f0b645cac8a307d294b288b31a9288b91b11a2546a5230940b2d48a30e767c41d4b0a53ad2b05904a4d4d125a14b5b4b388f13e4fcae9431a94ac58cf31a24dc969aa27e23c46cbf44c4fc8da065499609303eae29a98211a579030af12a5949698627c40c9d13532c254e707392a2fc4692f25a594a908b9962748990325e2dca50c14942065189512e3a8528819961d42a49d18256436d25124e9)
(k 9 25 0x9ba6e8b9652f225caa865a06206939730878f22aa9393b33a688579722465f8e915b30cab856d2739c08a7390f18655cf31554fc26e9197b2e6594528e92a655c4dcf34bc059595372a414a879651ce30caa97327e5eca99831d24ed670bf0ada4e75868a0636c1452bc451528b87d1372744ec54cdb1d445c548caa061529387d0ea55c13776459152538e91ce6583a8e930d2d04dcbf48c60d732ce41c4ed171b62746192a0ab12326e5284d25a25ab39735144b56528655440c5f8ea19a9787d13253c3ac9f92f206274a18e71e643c839a906a164c30cb3549122615221e286798a925e27c3b8a720e28ccd1560af2a479851a961d45d436d452ae41c96943146878669ce187514ba97725a1c9962ae4b8668db2ae41c468a31562784c89f14e0a9164cb25a52c458923a427654c79861ce72945799650c978ab29e3a44492d12e1d49117221e36c32c6d88b94f09e24c6da1e2acf32fc28c2866d8f293822d0f2c612223c5f9531565e41890f10e58d2729628cc30bf44d25)))))))
(br 121
(k 9 35 0x8d17e2144396526ca30ee0dc6887f0862844189316330c2796b16752c15e959ae14b35c6493114268c3b96717e4b84b4a31ac35cab1230c22ac49885142344959b6256659490b7a5e36d431231211214c4b29514ac5586ba963455703a8db2bcab8970fe30c2bd2b1421ac5594b19c2ac1fcd722c09335d4b2dc17e548db17213512e65aae24aae8c30c30fe3054b14b15eb78b096f4ad1714b0d717230caf12e36d3b0b38e72c636c9193b29261ca34dc26e28c658a50ce5f9652922844e8af25a24c558c30a914a2e5170c30fe4089594b146146919aa16e3548b1b61212a2274508931569b8c33444ac5951712d52cc10810c2284a49652ae5449689d1b62ac458d118230d430a78db4ac61a7612a30c973ac53c9192f051a422464bc24d2b2bc33839c652a4c9054a42a18619492a24c44489d1429685784492139c5089d11e21c4a9432d652c3f9161729b82bd2b0c3484c112d2b64d49d9432426d85c9d626e658ab1a28182ba4b87f26e1af2a4bf32628c4bd0312d5ac9b2462b29d8b596e25ea58b28294c916e73ab62960fe25c9b14a2845c8969ce2ce61a4a0635645c81e4a92fc6195e05195e7391615214a578c11652347394b1861744a8d532d0f)
(br 117
(br 139
(k 7 19 0x27d2517258c6253b2d615e4955b2fe53c60ca5a5614b4ad5d15d32658c9aa9215f4d4579495a432c524c34fc0689b66188b14a27c6a8c710e428578b7182749a512e9695910666c7488727e67cc796f32e6ccc197b19652cc3256938348aea824ad371410c34b44953b12a196a293717115e958a0aae35523)
(k 9 35 0x28d2317557cb5830ce750c74837ab2584aa8a10e753439d450e749439daf14367c4ad4b12318b39d6f0c732c25657ce75fc9a848c6f55c4eca18c316e4f89587399653c7f09b0d620c6a8a918f24c738e91461323a4c31964d44395e2ae28a554a188924a2443a92112b3341fca516e5ac559ce256659351865f82dca2a563542a24c8c11865f87394216f39d2528618f4846199324a28c438db2bc989571d24d54114b1ce2d2a1aca5241fc6386f29e6dc57844b4a3a431ca58cb10e28d2b2864d52d05297e4c4968611aabf96f12b334e731e0ac4f9a712d19c558930b725aa593b09694b4acc70669ce2ac3f2ca17eab8578e72962844e8871264c4b293b28c4b56329210a18e7486115224c958b7056274b293b292256739965ac1865bab64d53f12e161524a292132e52c9692316e1469f8a19961a2298771432ba5f8bbaf21963f8bcb162924ed350669434ed2b12353d2712b1aa0cd48ca29254ec6089713a2bc28ca909356c688db2d60eaa1963143256638ab2960ea4ac7494332c0ee32c5497e56cb196b1b63a46a9352962849d89315648842a5a594a4a6e193282564c71522e4458931365dd2330656c9d89153c1583f2d65bc3269399b296245970c32b620ca314f5fc1d2c9a6e186b388715627cab8a89212ba344ac9691355049b8af2626fc43a862b29f8939961a131c9d8c30fe2bc499231464dca596727e958668b939d030cb12b093574bc94f2ea564929ce25c58d450cb1ce5185d4e712b32d5b0909ceb58959634dc146b18b92fe584b899b33a534be96926e5d458d6b12e5ecd28a0a9e282618a0aba544b6a9227e4ad650959cea58658a92b6316a596928a3a4a79494d4544a48b92b25a4b193750c58c498c155c1a20ee608a92da5a4ab9631b64fca5a825d4b29451724d5030acaaa31ea496b1ce36cb193712a52c9a94d13a57c749514ed07))
(br 129
(br 115
(k 7 20 0x24cb93243089111a294255212d61dc1548113e1925483a8b92426b82a4c952c2a4648b6146244549312a291824cc911e2146b89914a2e43b8244af26c4f94b2d6358264c92562a415e1549a94b0b6184979925188112a2149d090931334648468c610a9589713a4d452c91a1e123242518a1204292274a34b4102a285b11e18c6b8852e4c30968ea648a92bc328a113e20407ca5092254a58852d655c8389d11e458ab)
(br 99
(k 9 31 0x4f8e91b60934ad412fa6bcb494d2921b625ac486d9573065e4a48d72ce564b195b5052117f52c4ecbf92b1422825194b2864b423cd289f286534bf8a136c4ac534dc0b656c5092b4eccd9af12125ca498632c4845052b2ac4ac274ab12e938578fe159274548612a22e4429452f249d3106db5e24ecd89b12661c558a7a862929b9572e233aa8855ccd4ac28a958db50430d3118f2824c54b4d41864c53b43c25a053106a789b1d458c51b265fcb38cd12a234db34a05353d6b0a79b64b4e19835c43784489f286074b88651365585952d2d66884d8752623445597552c26e4da1e169146684bf8b92e21ad2d30a344a593128430c485772624d4a2a5611253c68a4e55d2f1310d22a4969212b215c619a70b39560ce282b39b628436c530b3a82484751674c4214d14bc59c590de2ce4794b1873469d86dab61464bc2994511e1bc9393b43c2142bd551874eca292721e418bd9792aa5b43298507a324ba9cb26c2bc576a42f8c2a1e2ce689613562ce9d87f07f52c4784d8b61b64186f126b786190f65c26c26c878c90ce61833b4629423c6192611a57846906146df861b5614c9783a92d1594bc98841853112478cd1855145d49514a6d84859328a584a88930b6bb8ca9455054f2ae12618637813cc34bc5c8af4ac15e528e925614a6d8ab32d23)
(k 9 35 0x65a0e66c9f8978978c12fa594a689314a648791125452b11656c14541ccb1564fc194939865f5590c222c3a96d2f6304c1971242bf82da9e4bc32d2b1125452312f25c5054b0cb25e988a88c12e42b61d26592b1162d2b288949c4f89d2824bc4994b2a29a89395b20e262919511272566594b2822244999a0e924693a5a12129248d271d25c4a896f26252c9694f4ecb39430608cd29e294648b928ab39652925ac5353b13e2924ecb5a0e1364ec93065a6241caf08d22c4c55b0cb0d65ac4393b13e938a7a6a50d0f040a4624e9a9521691523244f8a119a52c87a0e1d4ba9652924c4969354dc418458a30609869692b15925ad089692b1bc4ac9309aa5a548ad93b5244ac7490e09930541064a76418a095e1751869d9550c361495a426b89780ed4f2c62781f2de25e4ec13a5154f14a26ca088912d1414bcc92a291864a860ec1869792e5bc4995e0d148ce193159c09b192b39874bc9096f27607c2787f11e5849a85b19c63c978b7a9e8389f1230c395e9396111e41c2d89f66c0a361c4293111e6194108f25cd703252112e694b38a110a2545294d4bca28aaa5a594318930a34ec9a8872a24c5370246ad9a3336b096d2e24c4b28e929260cbd96b2ba55ca892113e5a57f13659ca094326e41ccb29620c49c968cb2acdb)))
(k 9 39 0x15e15e548c91513052316e5a44f9492764d419215e53d3b24e5ac6587f2be2fd171694b42c624c5fa2e544a0b2628a24e0a6214af234488cd0478cb1d256445a2ea084955b2c664cb78cd20eab8aca5a184a695148c2c647a962dcbb89f36c31ca692e093af65042d8cd12e4ed4f34e18ebf82b07532c32d6f16e19c48d6709152c4ec6120e8b89a9490be23ca69412ba19c31d2d13e5bd6930e07f15ead89f19659d6317e544db1825ac5c98624a9f8504c7a4630c6d9351722dc419462b658c6da424c432c518c31322249d8325571963045494f2768b8cd2ce49ca88b92624852b05242bd651a220d272e22c6a09232fe57ca79370929275245f9412d2344b896110748ca7aba24e4e89f36c45d352562e4548c130e534989512424b4b78a350c254b18b18b927e1fc27e4d97e16c4fcb70f222c334a903a94124a4dca78cd28c3294514a2a4c90649464fc9d0cd27e2a4cb0cd0f2274508991863545c95e9189f1210b948d2b12350c3255712525ce708393f1070a325aac98f1a233474858ce7484a58c126c988672560bf39c5492d2bd232d6524ab89724e36d2f0c110725cab0c304fca796e2752313b1232549692530ce70e735432c9d8772bc6888394f2ce3a43587915e27c30c9b2e4608c717e4dc8b92743c09d91e6198e126658b91523069b95715e18636c9296b29e14c9b8a9172304ab89b58c98861a564844b8ab1464bcd7))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x1000000041014000000000000000000000000000, 0x100000b0028000101000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x4040014000000000000000000000000000, 0x2100110b1028080000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, false), (84, false), (156, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, true), (136, false), (148, false), (153, false), (103, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2.result
