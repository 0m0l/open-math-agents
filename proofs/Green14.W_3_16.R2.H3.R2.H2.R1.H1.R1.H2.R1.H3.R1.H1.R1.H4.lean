import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 5, false)
on 6 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4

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
    ClosedState 0 238 (0x810040014000000000000000000000000000, 0x8000251b5028000000000000000000000000000) ∧
    ClosedState 0 238 (0x20012040014000000000000000000000000000, 0x8008251b5028000000000000000000000000000) ∧
    ClosedState 0 238 (0x20050040014000000000000000000000000000, 0x8008271b5028000000000000000000000000000) ∧
    ClosedState 0 238 (0x48040014000000000000000000000000000, 0x1058b50b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x40008040014000000000000000000000000000, 0x1058f50b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x40040014000000000000000000000000000, 0x5abd0b1028000000000000000000000000000) :=
  ⟨(br 117
(br 99
(br 139
(k 9 26 0x3dad62d6aa9353322aab29692e227aa489e98321c20c44a5e2aa525631495f43353f55c5f49eab22aa918598b992620c57cac9732aab18d310e19aa397b2461852aa9f97b1062ccb98aa9a653d3d25e33230c978d34ac4bc9719f2c651c4bd591ac19cbb4e45cc58d3f2aa4bc91aea1124f4b192f4ec2846489513a2244f49c90e264555692ca272ac8ac93b4bc5c85553d0af53c659474ac4ac9e9352ca3585a8991424e4cd45457c1aab997925e7056331a45451d7513522458d591635245c5871754fc58d7d1591695b45253926a5f53b1352fa6d4d394716b4e55504fd6b18230cb7a9e5553d4841422d4b9274246c3912254324c58f25242a8959a69e96925e0834f4b587916aaa868ab25f416a9ea5253c5553b05caf69c8b799529e224c584493e0ce1e52b3864a4be8c9176148b9853a723253f169029524c0aea1654ac4f555276324c11932b2555631693122e4345390d5484284c92c62ea2c633a922aa484c11551734e53f17d4a45d09514a5c4688c916a554605231aa4ec908992d24fcb195917927a9c92951d4b)
(br 104
(k 9 28 0xa382754707948d2b1122644accd11551c4c8ce0e44e98f2862249509908d13a2bd475ac19a339420ce17852cac93915e498952d430d2f0d54ec2043349f926858630578ce52c6590e246478970991231864f43692f1325c84f4a7234858611123545912314e14e8597e1321ecba8d510242c5a8a112e1e88a89da5657c21d2f081354318b5216598a48d50af4f44e4a59261fc9a92109d4bc6684bcaf2544485390b2640a48d12f216234bf14921626414d7d2c66648d96620426448ca710e95842ca70b522c448550e22745f85f0fe12c3189710e32c5083495e12e9783c88915e15c659aa46d471d458ca48699325581cccc93f5cc4494713a11cc396309d895b2a32a8585929cbd9470e22744492625c2ea10ca717c0ce22c858491ac2f87109e23c0ca3c8e6264b90a128e58c631472bc24ccb022c732eab990b2fc12ea1a5e0691d409c524ba8d2538890fe27457850a5e484d30538be23c0fc7f27a34c10d3b28e11c6a8870d51ac388359722969789730c16a0fe6689d1a6204a72ac9f05ca9a5549e8498c31722fc908e49aa2cd49055262cc92709e8ce4851507512e2744493b13d454275214d458c908b31862144689d09d0ac525870da48d791215642e45917d2ca9c8b49990bf55cba93911a2742cae25d80aa9a8852e451caf2ce4bc12f2aa5c93a2bcc31552349185c93227a5085d89312e4f49ab0a26a2344c96616627c9197e09f274498b910a13a50cb7aaa15e918aa9424e459a2a0ca58c6189307719c348711661b4454a12acc9)
(br 97
(k 9 30 0x2c61fcb99350c3841a5e52cb38caa3820c53ace525390830f41471949192929c5c9972162bc509151262c807f29c5c96512610c9f1563289d06513e5d49a98751c20a7e0ab20d210835c45f5550328fe2848a89d32429c5a8a165451cbb09f16615513e9c94e15951c66853ace0a62e5210531722859520c0bd150538a60bc9d032972284669921420a6669760af14ea38a12922d439cb314756459c214388d54844a8a12922cc9d0a712e284bb1354e49f85985212a3343898724646c9788620820d5116a1645094d1a94d4c894927e3245d53c17659d390a1324578739062b214d470ae28e3584990e2b291890a1616a8d85d8875d42345c9150c24ec5a8bb1429784992a3b8b583f0a623cab84ea8658c9793b28e2ceda860b0a25eac8419ce32439d8b0954a420c4f8c928ea48908b52ec172aa83d0962ecab93b252325350c92528584b8c914220452cbf9472e258cb91761926e5151676241949515156459c908bb354545391210821b4b693b2b2594508cd4a57316f2d661c1944a8d52aa51c29a963353f0a146c3545584a91529c5a8bb48d3d2ceb3a9aab9352ca1c44588715e27c21d3d0935fcb183f15768cd893b22a1ac598a39ce484c19431510a64844387b2ec22aa394b2421ec9d0930e751d1b0bb2fe3f839d430932bc598a707e2965c557099192918a39212e42da388d517355cc491b4f42746489517226448c771ed9504e8af11527c831a725427ca109d2cc1ada34bd2b)
(br 90
(k 9 31 0x608a74f4ac96707910e4e8439563344a8b288a13d24c5588513217ca58951a45f82be409266d41989896729e2183483f0761c42f86b51c8a84993a25c3986684d48307e264498ca4fc61d2b5cc318d68d51651a5431792861c45094b13a698b584914a5246997e08b10a294508812765389d5c42144e9564f83b84386b2ca52caa91b286a385e1aa91824c8f39c4ac27d4b0ee2cc9a94f4bc4fc194d325227aa48bf42c0ee1944a8a519a2ca4c83f0e62144595927e2e49317e1e84c8a70af8d32864f83a5545582f0a748c9daca354578990d22547382f07617c559430e248c3188751c4f53903c94e184228710d239c318730f621cb89550a74e56b06ab0e39c9c8710be254410539aa236738d328623c9186314c19b2766692618cc08ee4bc1ac5989189f4fca4a1612626434a2a14e2549188f22a264bf07b07739c55c9f0c61265989c89f4545f92f286a7829d4b19a4e4335350a74545f96708a254979061151ac4a87927e5243b8a5a9e4e8ce33a4c457c9d8e72164bcc6a9227e5253d0bf1a413ea492f17e4f43caea1b51692046aa62132a4959236694c083caa225d711710f24bc0c4bf10eaa8545711714f445048c990ba5e4acae224c9e8cd0d607443a2a1322844b97d2aa24d3903c9261a49c94725e454b98990932566684f89e8f25382647b2fd351d449c528af84126a0aa50c1a58d524810ba8ea5f8978755c4ac852a7226a2ac4f8e21492045289314954424ca4ad22c6b89752725080934ad3d24e256a59992b2409722c648c850490d62e4b8869274bb)
(br 151
(k 6 16 0x1569189710e2bc528918f627c298a4a86112b1873a562563985087523669852d492d646cb193132a61d0b087274274b3)
(br 83
(k 9 30 0xb1abe49957041a76a189cb061dc25d47044ac65cc5317e1fc5984d55f5c49f17f195732ea5242087711260c6a8e61675cc939432de4183f1961274e4294ab1822747b14709720cc496517eaa84189d1d417127d7364c2a213e90b2634eeb9c734660c64c8317355ccf8909561215cd3f24c312558409aa1ec531511062864e8a12ec33460cbab0a56424c951214f42862e9aa1ecaaac60812acb315528e55c9393127e2fd0b5ac1765cc525632eab593117e276cd8a4ae255420d671514e45253f08351c958d352c204aa8d50ae24c29eb3ae233455849a7e42c5d94748c3546689715f1063025349a91524ca5894a8e25c03e3499a25659a76126294c78571063a84994766c2e620d8930a6b4cd97531e2cca183f5ac12a4544f46a8c29597519a918be8309aa5bc90aaa13520ca48909122641dc950f65585253d27e5ccc78b33061ed65149112173354608cb0f668c4c9632be958650526bc5584327e086a18d327c0d648d3d19a5d8558d32865f89e83aa7e59c5c9290bf27c918bb42d8709f1890ab5249a9432ceaf9830651126a97101d2ec196499672d612c9389702b5cc5d8159062d65584aa86112aa890a96a3857cd5296264558272aa0fcc7845286142418bb14c0b9956668792fa2cd6b1dc50c4d48a8bb2e25544a8a52acc98668b914a4fca499330625c658891cc52cd32fc50c50d471432ac9f8ae1675cc50cab2c61ac2999330624c3b8f60f227e4aa4627e52c669812864849493109f59c4b8bb42d79)
(k 8 22 0x529261fc4849710e58c9a91b324b31720b92652304ca72508989151aa57853c6592635485a7608b2e4624af0a658c3088112e2545091228632cb58d51ce1841dc9309334d47058d6b51ca588724250c328b30a1ad66485ac892fcab0a10ab304598970ae2e439c254ab1664c8558f622a9d88713924c6a9061122ac5786090b0fe2862193919a4548b08b1cc6989327c09f14a4596322420d21142334298b30b324c19a598c252d2b0d6020d21156b99632924f4a589f10e65d6b1822543592b15e2422e4478630f252c2992313e28457a9e4e8bb)))))))
(br 79
(br 106
(k 9 27 0x4844fd4b1431665ac8712f10e9c85a890a92aa813c2f5e4304390e205e0be979722562ec4787f1660b253b0e2424fd590911862925a8cb0608fe5c893072328aa8b31dc1752d4b189e2849f9872421fc4e8933444cc2a2439764497315f0304a74ac29d3315e5c817b2a0fe2c65ca2e1214ad8911730c4f41d024a92688af8ba972cc81f4d15e44bc57d634e40e2959390fe27446aaa1a2ac8978d112f4ec770aa93d125850b893912e1fc9085a9865c97922e2842d4d11712a25e4a38912425644ba96275730b91332ec244c11a22c85d95112e59caa95910618c49912358688890ca2d49a84f0724ac5c895ae21a22e52129ebe8608a11865cc3e8619210d68b8a5a5e1822843896a2daa78a89394d5290c31821f45645797314a2142cca713d30c948b21dc148ab1a2224950c35cc9393a4ac57ca38d324c30caf0aa0772cc1792e28e49c4788315e25c6b1022aa4289591a6245c5390752441471d4d128425e5a94a1664a84987a0d615e6193f07e2443d9471fc0b309c9309a16a5792f2e4738619820c12ccaa86b27215e5c8b50978fe61a2e22e284528930fe1266199622479)
(br 148
(k 9 29 0x27aa792a684418af2be0cd2544d53d55c4f4892725442254b0a763c30ca395f0ea61c29d4b2729589aaf612a3e86512b214458798af1631734f53510657ca894b17d09e94b55d4d0f64e4579514acb504386099a49c5f54b694448952a2a489589e873b5a9a95112b27e5657d0f35244d4d31862ccbf13d5b42d440939179040a9ab497d334a395f15e544b6b6a151292215ad24e55cb495f2165ac4f5911ad059ac6a4a960eaac8a497329616a304e70c132cb588506d4d457a7e14f25632cce99a1423f86917e3044eb32b289a95f33a2ca9596d2a22bc5454915f1f44f48b2b219ab494a13d0c35f53f16f24e5a5911422d260b0a27a2965a4b69514acc29394bc29a608b31562bc9c93b12e0bb2746185d92729a609394d44d4658fa14e49c9c8712b2524c898712e52cbe8d31d4164a799a2342fc714893245ac850b312a2bc5d87f25e22ca54845ac9c869aae5ec5d8af28e336af8ac94758c4d5491475a44e43f94927ab684f5574ac2c6af9654bc564388bb15e6744e8c917261c449491354857d1490492c65ec5d99519635ac0866a9e2c63c8c5b1ab28b1ab2324a38952725a42ed2152d17)
(br 183
(k 9 25 0x32a6185a9a2244348cb10a264938e707b484439154f4138f26886f0665cc9d95f1e61a24a8e708534c264830f65385a94a05f1a614e658d25686197610e29c4a91210e3b83485391220c4c8771264cc3986f0872d4978d33041ce5689922a1f4528af0ee64850c9927a292608950bb4bc498770f62bc4b82b99229479829cc31922944b9271e4264e70bb1824484c8e21172ec344a715a3245287d32c6b04486529c668c92164bc1789a95a25e3b8a78fa0de9f8a114a2fc4bcb99672b2334af8a70b652c4fcbf2d449c42cbf2644fcaf865a763cc8592f17e699570bf14e6243588d1872ec2c8891325cc3489795a3244a84e99610a2642b88713a4bc3b8bb2962fcc33443044e4bf39c20c2924e4c325ea58a515a2247989c9ce4fc52ccb0ee5ed1723c25413aa48b52725389715e1865d8a101cd3f0ee304a726a2b44b85733469823cb511a2b43889d3442151509d42c25e484a88813343e89d0de3445095522a0ac388f30f63f83284695a4fca892f2761c4248a10b5344419152161063f89e0a74e5590c1224176668d12fc334538bf264182418af11250cb188713a649562aa1ac6488114b25e1023c9861322ecbf05f8689764ac498a71ac5783588111e4bc9c9571429e85f8bb0bb4bc5089915e278b88b8aca344790bf27ea68618bf1322bd7d2d42bc618a70af2752107f0e223c5389d12130d1505f9765285797309d29c2788babe39c2d46097e27a4841ed511825d8aa9630ee978b993d13d57cb394d2625253b4d44844b8bf22a2bc3e8b52acb9)
(k 9 27 0x484304bb0c11762344c97e0794849313f42c02a235211fc1665d8a1b2a1fd2f053abe2b4ac94b0bb2726889919226a3f89aa5e26a73868a161929088d17e9a8b50d618cb18f322e3249785f9ce09e6182d4c324c4fd0b1510b54bcbb09a9862ac1e4a7142234296538ca1fc459394f44e4af2e427a4bd351220ca5cca5893304658af1a64486686896a2846186d15e4a85a9492964285385f97652b161124d45f8550ae2349089525e11213c7f15e2ec2d4855a43a82425594b17637e64c459a226a61b1606530c791273244b81e5734543a8a510a254698cb274aa861856a422fc508991121125389095e0cb1ac0d47907722a688990791d4564b5056a421d469061a2a6993a13a11a5f8872ec2345a86d4e4286438830e2224699312b24285c85c93129e2cc6187f4541ac9707f4e41a4bf0691924789090a0446512107f1554841c9491421b48a89916a5c8871cc564568bb1121a45c89099634c8109707f22c3c8af16a2785d86994e27642c4b95722a6185c8da0fe16ab89661869082b5492722e290a2e2ea1942764cce49652751505210e5a8bf2ae214bd86918725c25cd33454b08b1922ec618b30fe14e4e89916a2b22ce9094b1665cc9990b17e4ecd11a65585685390a102598bb12126a154468ad1e61446497e14e5a90b33430c2b5170de1e42f652ccb30a6042787b15a214d10c32442747309a9491a22249d2041e4b507523c30cb30522849c84e4393344c8bf2557d))))
(br 115
(k 9 27 0x4ac1264a88f2b4949152b24e4c30ad2844b8a509a99a5bcaa891106454998ad2ea12a30d6712952c47899272564a7129091334ab176398f32725d48a97d11a2145d891095122559550cb0954ac254c111e1023b87927459cbd939252a78478b20ab204630659023046d00bcc32749708146c30c8b14a90846cad3242ac4ac6189111246c46ca52aa1561fcad2546488f1321165a8631765f82a8652e40959822ecbe94e4543087911e5e49487d2aa9085ca6a18c368a49964e4508b51566a8254a58a5aca1d443afa25cc287716a3049e939060a963cc4592714b58c4b849a7294865922196aa84aa162428a86089d2ec528ad093982558308498ce4e43a86d0a5234478ab08128449c951991894a45a93a17213aa493925c58c4d5391e4252959394fcd50b93245f9660bb09ea66176a593f29c4888f304468a513228423c4a99925e1dc4295a176be89f815a3d94e1243186d13223c9d09d2845c89f9292d4428ac93d25e8a84e94b27a2e4bb30c2046187925c304538bb33423c4b8670f29c8aa91514a23cc9099895524509991725e4aa8a48ee4fc948a5a5e32c9c87908321c29c8f14f1b4d517d25612a52c60d6514e949b50baa4221d991334d423c25c794e43053f0cb244274aca2a59861864966304478a522d17)
(br 95
(k 8 32 0x14d2161e4991061ec438c927a0852e48d2a224460853a7e0fe57aca15e44859b0a04497242aaa14e2a86195a166908858859664584c96a2361a248c7997b2e44689116a2cd150618b29151163cc3c92719a1d4993446098516a484568910c32cc438938c614e3ba56166398b994a24229495a52053a5694861a36454aa85695e19a4c83cc918de25c3e8992665288d9a22d49506683992a46c59a424cc1a8652ea2bc5c8992ca0ce1328a8950e642cd114a19a254858a525e30c851825585c8ab0ad1222d43592b1726185c8b545430ca397712e2d42296510e458948ea10e30c5c8ab12f2249397316a22cb2a360871fc798529565dcaa9669a8468892421d49495116a304958ad122294bb)
(br 87
(k 9 23 0x9497d0cb20d1718223c13a658bb29c325331322d23d8be97246c5a82b92634c5f4698951264ccd515625223c10628e8a93a13c3cc178710ee4a49704f24c5bc591291fc15c5a8ad11e9c899254124479762acc32e49989d2ce524319a713229c4797d09c8d61aa5d8be92e17d25d9945c29c609261727985657d2726184b89786b4e49e98713d55c279314a430c4b93925eb48ad1331864bc9ea365982546581dd152741829e9aa8b84f5174a49789e9722ad230cb11e1b43196719234c5c8f31211214a49e9671172b291a7246c5584a912274484565172153f0bb05aade53c9f94d48c6593b0a64cc25c4bc9193a594c91a62cc2ec5f44c93a1a4539262fa27a126afa2e27a9184e9552641ecbeab25c84ca8e1921ec9e84e97528658c9f92b0fe23c9e87712a9096746c2b4454258971764e8baa3614e5085689d25448caca7a618272508ea29c3f8ac885274274cb03c9265c84392a0b2618429766a8174bb1722422424e9924fc5a93905d2644a9566881262cd7722e21c4888d14a1fc53a4230c454689654f42e5232aa5d42b5591292544a4b505394a2b4479963048b)
(br 141
(k 0 0 0x0)
(br 83
(k 9 27 0x3cc10e5d894840a7a6193914a10e2ecd50875f41021753d332524b9095aca5a4a79d51122b4a38a513d2ecba89e8ad2fa53cb99a70f2b895922aa5852c3c8c12044795b2d4164cd0ad0d23044e9168b8ab0d50d50d551cb188a9e6234b79025542e4bb0ea21c5583c90a2b201a5d4229555244ad692f21e4558b92743048f09a93f2da4f4af9490ca6248588d256408d54a430c57cc12441a63b9352b422e5c8531261e4c396915a2aca508a9ad3122449487515a4d4529a64584599a90822cc11aa454aa9390b2284528bb17d14a13c2c8c12aa908ad19a658c1304730961e43b94b1ec488692fa284528d522a2144b93911a3344c90b052d2b5a4bc93d0f226a66855a722846082144b296949591492724543c83925651cc887725225c2b4f31493052103c93a3cc9494727e0a4244c119a2b425d3945c4c8bc92922a4ac5909d06127a5444e9225644b9aa618558c119c23c7516a4a8668990ce294af9770ea2d430c95a2e55423cb90cd19552c939712aa244c10c311e468256aba5206f45d7d28623c489a62428582ac4c93d2746095f11e22a5c9e613a234bb11727e3cc3cc9592127430d3d32c45c3389713a11a9584198613a608908931d4284590c125445c8706f2ec3049f8810c22550b354b31561ec499170ee0844b88b1424ac3396a484454c30c30a64ac8593f04c3b98b1e44f4bb0fe19c559472742588d0b2224214408592b42b42c93212e2ca52c3d9950d2454850ba4f44487996f15a1ac9e92610a458aa9152ec23cb50799a652c81085264484ab165242cc97210b2d49c8791122749505d93a13a61996242264a58ab0f323c2e9b527a21cb31390d2524cc843892184448358b213ab38a59421264b85ca42254d508d0612542b4991161e43a92b334d1)
(k 7 13 0x34d6f2546189aa424e86997d4544ecb329e172cc94709e97252c618bb4e422c4f4bb1a627a4d4f30d332c4d55b09d224485854a422aac9352922549e8731029985d9331a65cc274c316651d750b34a4998772aa294bb12a1863487914f2e48a852a72224d5))))))))
(br 121
(br 144
(br 190
(k 9 29 0x2343a96b1966d42bc5e457aaa568bf09a8ea5d85390a2cc172699a20d32b25c4438aa30c408b31762dca893f15e2d2674d885d98b5e429c6119b49c5e4af1ce9a864ada2be20c852742f2176aa8af3aa5b4999c510a6d49d0af0ea214ac949224524ad1022c69495345c49d910f26499925246c6986a4ce875154892ee564999690775445f92b27e1b442827d352bcb6b2a69426a4f88b09f2ec2487913534c598d12722058504f9a62fc648af068a6ab78648ea26a3252738a172d29772da524ac88111a3282757929a164e08bf35261491032d592721e49d087192cb8911ae30c30cb3038a729598517e22e22ca988d16e274274b306535cb909d5bc4e4578bb26a5641ac9f2e66145f95611a554814540814d51513a34430d550ea172ac9892922457501e5732662ac4891b1694ac645150d6618650ee39c4588902bd330c2112558b303929c9d2c61fc4589110223c94996614a48290b235c5f822c5395e2043091b1864cc6895a4a85e43892a24c5b8ab2d2534429350489564a539362252ca83a8851244d4610855246889a992252564ad3344ec2ec359a22de1a65f89d1e44e58518546c1ce2ec5393e30cab09716e39c6b86316630c5fb526445cc5f89506991b26a49c61af22d69c94d2763c8c28227041c5912a2948b982552913e5f88b33a5442fd532aa1041e4d11292ac8d8522526a4688910ea274ce95526654ca8a56252a484acc2a524084f86b09f30c8b95911e19c6989712613e688bb17e5c8274bc972184a48912b4b5)
(br 185
(k 8 28 0x4a48593f16d664ba84eb021164ac8588133435c672f669c5b56f55c5ad59276252b198b13b2d66c4e49a93125e4c28cd2564fcc696328e50c51d1517b2d22945c8a72766a4c4aea0c3276a9ab22d25bd9916962c30c599a531a565391534a5272b24ecc59692ae50c9c8ad49cb18c59562142087514a116648b50a73326889c99a2ae5b84bb261a2bd8274a716e14e224618332ae4fade1ce1044689313e23c4b8b71662952912917213e4e8ad10a23c5b8da2ee5f976030d1562c3094e2443a8bb15a294aa8408710ea1bc4199b0fe1ec6196a2dc20553049af64fd1718b15b4e45690b0c22ec3f88f0d72ac5b8d61a25f85d93e2ae54ccd06b96a45c52822d4d29c5f8529352762ec9f1535b436a5269858c7396a4fc9d873ad65b51b)
(k 9 27 0x448aea9a925d45688315934c578771822246483b8a99768b85592a2a24985c94e1725984484f444af2b78d12562cc3b86888315e5c8c92745bc4494916f5648155429d9931612e3163fa661020ad192aa8bb5bc2987d0ca1b43b8b311213f34cd10bb29c27ea9a2e4eccc98b23c6152914d46c1729e9492da50c668bb0bb4d49c8aaa4e664c593b26646c5548da5655c8b0b895750ca697b2a2564272aa93528656c9d8aa91e5b43454d2a227eacade2decc8b7a920c314e5599212b0c33449d1e42aaa19932ae34c5559b27e62ca88dea6a336cf86f53539a6fcc99572d65358122a5d42ec6897e1a2b1844ab25b43453b54c1a4448d13225244ed4d2da8d8a993945c27c7395313a204448c3ada2da208c3b1a1dc56cab9472a65651716d1c427d6b08b69415ab6b6a15e958c88c8a56a6816abca6a1044d47131a2742556d18232446986675295a418f5ad8b0972d462c9d30e4ac9d8c59492aa5e52709714e2d4af0a71722564e49a93b14a1eccd9890fe25c5b89f22c369a61561725a8bf1664785a8569720b962cbb1666245b8972ea688698a18d124ebc989102a985d5991912a69a9512c64ecb6864a7a27ad3895102224aca660dcaf25255326a51caaa2e0d60ab4ccbf0b935c8b82bd532761bccb0ab39c13e998b215eb182e444a66408658658c116a4f8ad2ec366738bb5ac55495a4e28656c9d92712e2bcb59170812eca708122e5244a87d1b44ed0b1532c64ac9d8ab24ec48558bb0b71544f4cd13a68ade2663229a96d2f22f2a894946d5f)))
(br 104
(k 8 25 0x9c84f4a75bc7934c9f9270d325c568870d32ac25cc90b52cc09f216594bdab23c9172924d4568c91552ca4aca49351161fc3586130c55afa13d274c597d0ea30c5988b22e23ccb0b511216a5553d2dc12e438b506b1571e53d54c1e434cb50ea2e85c4998afa6a9e97310a61c21d23332286be96924e5d8274b797b1769c9752924d465a1e13254c1244b8c310a16c3d8b50d30ce5d8992164fcb91662ac6497e17e25c5aa3630caaa724fc8587f10a204339752d209f07332c2d8970fa0bc258670a24e8f224ca485596e2b45f85aa360a44487513254c4592a07f0a12ac4793e2543c89907345c498308850ea27c2de478ab176568b312a5b8658ab0932ecbf01247f1a4459312b22542c8791262644293b08f1d4970a9aea5349893527a27aac9021320ab2ecafa928d84f55342ccd)
(br 139
(k 8 23 0x13e30c6192a57cb687b5bcb18772bc2b497097304a38c927421cb905c90e1e48b17512e5ccb194354c59caca662ec4e4d317b2be55c5bd6b0d34aca199136a4e454d3315362c2da54d5f2925c8ba8acadeb985d53339c2eda70bb23c155454ba97132266c3f8b5a9ea98b92666dcc993932a5253f0cb1022de5ca469e8ab949089126266214aaa564e45a8b707b34c2bc8a9765c97512a23cb48be9931729f8b32fc5cca482dafa50c9599919261ca396924658c4993f26a4e4cd1632ae1b49589cab2674ad9471022cac89531352d69e819a57ad60b63355b1964f53f15712a62cbb9355242fcb797b39c2f69fa461594e4b799130653cc29671734f4409532b632aa39495b529)
(br 89
(k 8 24 0x2462ec4e822cc109f334578668bb2d422d7908b324358859322ac4fcb90991764e8a899322a1ec9d96719a22c5796317255c2746b30d530ab2fc54d2b08729c27459c27e61ab21dc7929216a438618ab16a2bccd15a1862c89908135c2acc90a710e5c86697611e5fafa4d4b999a54c49c5796a35c9c98312e2dc42c564b513a9f8564b521c3089c8cd22c2ad2b03795e2ec24c972fc2fc939ce15e5f49899d1765ec2756530a5b415a2fcb54d422d2b5a449ca4ace24e2bca704c49cad24ec3b973292ac96713f42c615350c239c6142757325c25c5797e2565398626a2ec9fa7a09516a9fa4694857893a9e252325690fa19f4549927e1921492624549d90b24c9a8578ea66845976be8604bf5cc3045f96313223c498bb1729e85a8af59c4e824c8aa9e334b714f0bb19a59cb589713a1f53126a604939632ee22c9d95f61c614b48bf30d1b)
(k 9 28 0x449560fa3f9770ea24c4e94f0ab34c578b727616a27a4587d35c30421caf1a64f43e8bf156274cb05695623c2b4ba90f0ad09d2ad8718559c8706e4ec1fc6f0b519a5b8d32ae35c4b8858ae0d63b885a7a27a0ab3349c8792de3fae62fcc309d1795346096f1722d4b28bf1715445f54927a9982fc39c8b16e5cd672663224b87f15e34c25c6088f2ec2fc538bb2ac9d8810e64ec358cb284c2939182264525512f21162b85dade16a5587511e2722651517e2442ec988992d22057507708f53c931292b4b399a0fa5d4aa819694af22a6a482895a2a6c89830b224c4c98246c9c88f0b513f4a4bf08b16a32c949390d224c5389d2bc32cab05795617e8d9ae2a61024a4cb12922c9d8658d61268d8ab3340d60fe65a521795d4398972aa50c5693a2045c5150af23c56c7b1672aa4585a49d28626466a76173274ab2366192a12930a5c57315e4ccaf9651931534fc2dcbb15e1a6aa8b1a664a57912920457da909f52455d1b1929ea6a11b2662ac9c8419862ee4999a04ca364e4938c32a653c2b4498fe669ce07f30d0b095224334c91532661cccb0a4a666988597235c4e4a488d97254c325334f42bc4a93329c16c578c30fe18c398b514e34c5c97e17d254c08af08b05f9865788114a1841fc579812764e45596a1ce8d99a18635824c8b16a3a813c9f34c2d50b2ce15e214698730fa4482d4bf29c2d49c8c34f52913d08b27a6184a9960c32dc99a4e32422c9e91b11232c4186592a4381962443c9864a95e1331862d49487d59c578991723244394e13e4ccd32752b)))))
(br 115
(br 93
(br 139
(k 7 17 0x1634e44e5592be2c6a7863a9256cc58aaa5e1ec19d431262fa53cd3966958bf0a793a1cc3558732c5549ea46a5858d39286cc8a494f27aa9852cd527a608a588b26a4a49796348448d751235bc284b884ea4258ccc92b0b94d4ad92132c618cd1ae2fce48770ba19c3324e97219ab18c15244d49e8a53240ee5c8a5afa3345fa720a5b529e99918256cb192f12e27a828bf35533)
(br 99
(k 8 26 0x1cc2fc5996a54c658a4a9e284418414599532e6af9b709d62ca48508521fc25e2481dc59abe5c86917e0691dc931314e4b50710fe164349b72a6234b492929e6846488911421432c6494a308668a10923684e9060be20cab4ac29e4197548c1060f64393a0d22387711a1746681ac594cd13a4152b2843f8930ab25c5b81dca11565a9861862cc5085ba7a29442c8b196224a79235e44141429e8714d44f86d102594c08cb3344292f2424146aa5619a6486494a0a52d4b30b508cac8909122fc2247b14c25c46ca18ab30c30c6b02a9422564e9063541ac6709d18421cb30752fc6588913c48c21452a5642c3a8a791218611252a3650c2243a84f25250c97845a9e4e8bf0852e46aada13a0922d28d9232844f8b319618652c91a722fc4e4b509d224ac822d2b48515)
(br 144
(k 9 23 0x13d5243a93510a335331861772e4b522a614c48aa882a92b48b9ab212e244590b54a45552b0ea454bc85aa523481f52b1249a88d92e16a9e83e94b29c4ad332b20a74cc65a7226a2fa8a8852926485922c04a29c3787313a6094325223420a4e8cf26a1d44b883252228851922e4489120cd5acbf0a89292d48a8910c10ce6a8cd192234a989316e1b42526183a98209e6584f549354b88b92754f0530c9a56cc86594b1aa2ac398b954c32d512f230437852d4329c0fe958da5d41dc4e8a897e32c668c9179172324a498227a53c6497320a2d655916998958279122e45387110e2ea8583396a0e61994758c9f0ab19619c4f8932f246c5cc2248da0a6d49aa6615639840ade19e4e85594e2926a8b5171302634a69352b21c4c896d0ba2343e8852f216a5384913a5c84fa722e26149787713a6494a12e414292998a70da184458b20a41c849ccc8de2f23e97215119cb52fa0d5304bc89119e32c3886116a22cbe93a2a6b482e4d54e46485a9794a4b3)
(k 9 27 0x8a95127a6246493913a3545cad650c2790f2f619a24e4f9531262921029e8d22745c8d52d4236668853223242489116e274c314907f30ca9a962365eca58a72fc22c30c8d8ad3343785d28652c278b91aa3684f8b91292046a8c313aa78b4858c48916a48c115a08a4086193a2d2ca8d517229653a0a959751730911ac50d052a62a68794f2c64542e59910509f524af95b29e20aa999f10546c5445d08b5f41f47709f24e14a3997e1a7524a9a969584f9921561964f99a19a4f5394cc2361dc4a4ad0c6126658274c34146a8b90e622453d4303994327c8294e1165fa560da918832ea4395925e0ee1729a899a7a32c948ad17e58c439552d24144888b22a49c4a43da9627aa182e505216be9852462720d553d5129a554c891511649c24e4cda729a7054b1a1266da829afa2525f8be899972454489891165a5051929581262349c9aa326a586d12e36a9a9632e4568910ea2844cd0513a172be8bf2d25646488b5c432620a58d3310e17e2b45a92b52ca7927286a482c87313c3557915113a5c9691794a48a8c954cb3))))
(br 101
(k 8 29 0xa98a9a0a3549e8bf1564a4539394ac8b96f12e458f259947165166608530c64c4c58bea46252b18bea4e13a618619222942cc25cad14a2dc5f92954c27454d3f1fc29ca98a548451c2752923c27d6f0c32ac45c4b9aa1664ac9c86091639a9618230ca88a52de2ac5389127a614959350655172753f2c62fd4313f09f9664ea162b22cc4492b19213e1824581913945c0e58d1022cc4f44933216e12a598f24ac20a958ad0d65644498d2424e54906b2426493a9984d46093a352828c319222c9c98514a1cc5f4568c30ba6d49c8c91422952b17d5641864e9352b29488f43c16e4e85326249c3e9210489862ad2b1aa13a648459422424b84594a2fd1b099856a5248c308fe1bc3e94f22e2449c88d17e284254ab14a1161cc9994e2728a83291e10223d0f0a114a2b51b14f42ccd04ac5093f12e254399592aa8b8958b220cb319a294a38598d66144f84e96e16e2948912b2fc8d90b0fe2acc7)
(br 97
(k 9 24 0x45c648ad274ad98b17227a274ab2522de35caa94719223c5695b12a4a452c973044cc4cc9d54c4844849d49c17e4589515a3f8324608b54cc5c9150ab25c22d5b11e4a42755317349c5247f09745d35055ac63249488128e668a1a1e07717e23cb51222b44689095615a4e91514213a2b4931723244ca3616a2fe2dc939390f612c488a4a0a1a49d0992fc5693d2665a856932624aa9510d2164a48911424a86084a89d2d45f8e616a90843c9529c264236648408fe5693911a15a5088794e4849399a13a4545a84319a13c398530d64bc5094312a35c5f84094e558b909d17261c5a92924e598116bea668ba560b527a6145453f122304b597122a624aa89919295975059a96a98a5a2e2a6478b909d4ccb7a4630a0419265c8c111a614a588b22e9584e52b10a5085549d48c3345087f25423c3f8c219243c9704188f0834acb950c304878a5a568a802f6044193a49c2d87311e194b930a14c3b93112a5646b0c909c83c84ab2aa59264544c8734acac927093a5622c479065985993933c1634acc286922a5cc8d9060963587707a1fcab06b2562744ac5f2d4c7)
(k 9 26 0x893028d943172292999954ac4293919e3545f82525a8999324544cd392d2958cf3343545f8d713322c3393e0cd2422d40feb2a664552b2f233c4aa4e0c10730935accd1ae2444489d28616a93a5654caca7e149266959212525bc1cd391721164f8d714e62c3044f8b52429388da6224e9fa6a19e3045c89928e4b8214b5906066906458530724a4a185f9262d62744498717e4ca566383545a93922e4a49d15324c648534c09262924e85a8612e6b18a58c696321d170932aa5a4989812724554f14949cc706392727e8a9951cc324a702752b13e35c8a94b0972b22ad27304568a1afa4e42044689712a20c3283998216a5c81ac971566b84ea4e0cea78398b26a82543c8e653c568932b66784e8ab2b624c538d72564884ad6b0c12dc3d93922c3546797e325330499821822845c8a50930ea4c867893324604a78752b25a98e1ac488638790e64e8a70b518299847ab69196618e12a399272964f4aa96a59c1265a93ebc9831221265f8d714e0c710e5a85f246184488ad1ae2fd6b0de17e3e81269f93e60cb6b2a1ec29c949271590b558c3e8c930654d3f0de9081ac2647309617cc721e49d2b15319e2946683b9262442849f0fa224568c904f8a64a46692b126324c18ad2fc0e65a9561824f4d712b2425385a92b0c72fd2322c4ac908a9a4e5bc3350f53c1569090614f3326a4cd9a72525fcc10ad22caa89497e35429ea49ae0ea6482ad274ac5549893d14b19c554c90c961cac98e0c925ca72cd0b))))
(br 133
(br 107
(k 9 34 0x524c198b132634bd97755c34a57d535e452563059aaec0a7a6c45f96f0605734f4b69655442d57d0b55a4879550a4a3698898859a92938a88fa0b34f4a708da624a54f11b27a302a8ae22aa524c087d14e5c4d896f2b253c51d275d424ea4973132554bd97114f4c4a3b462369d869cb32aa1668da5e654c384b8c124e1264f4ac98e43cc305a8c34bc5443255514957d3d2fa25eb48cfa1e12f31c9e92a116a78a4a4e24ec1a5612208b58ca483f92957c5385d93d55d4f0e62ac4f4c70bb214525930bb5bc53d2708512a176a996f12e32c4889f53453d550d52de5d425ca50fa58c9384990a55448b0e18e2557d05ca5e0ea938ac9794a42beab97b14f6a4aa8611229e89e9552fa5a5490a3a4e3c96a0a68825a4a39492945a44ecb910a5a8ad12231c5584f4b53025bc979491922259105fa52be84ed6961d1b05cd292d4978aaa9225cbe825ca761c25d3b34c4ec254568790b954448ae634c4f55524e252298abab22aaa485d4d51555bd2f1962528d8c907d1512524a89314e324ba88117e2156930d21)
(br 105
(k 9 29 0x2521e41e49493d2a2908a10a39765c856b324c41dc9e8ad12f4ac5f9995c42acab81652b129484b8858c8b2e44849d1661666a85992f2eca712b43c4844fa8e2fc4b857d292b217cba93f316302b48972de2e4878bf31c2e45a8bb10a25c6a8b32ca564ba97b0a759c3790f12133c52d3f17ecf89089717e27c7d12b19c6a94e614488bb2f65d4c495928e5c45c90f2362fc5d53f2c65bcc5aeec382fcb515917e4bcc727a46c990da54ca485386693f2922e6a59470fa5bc4f4992fab194d0cd2cc57cbf1636cc18e94b3e166918528374c40dca5a5e1664f44852911b2649886d2a631c87898863ac62cc9f1cc4f4458c72be2f8b393f196484668911062244b84f9822b42f8b90b92525991b13154c3e8bf12c604b78cd0cd4f45f87d0da5dd8b5e417e458bf8c9a7e52c4b9472e20ee9088f12b2749794917e4f84eaaa11643cb92de46c1e4958a590a2d48798e0b92921f4429850ca1dca70da4a4ca9791562845f90f354c309896a2e42c9490932b46585d2ae1720e6aaa4215a338bb0b53345f8a69551325bcb89892929589db0a24218e98a5e296565651752f2524538569729e91b0bf43cd1)
(k 9 28 0xb527c810c25442cc8b0da1e4429671322548d845929176594a891b43c3a85a9aa224528358ab0ce1ec6a86310e2e41cc4291e2240cc4c8b915630c8b0ee48c29c938538d510e619290d12e44487743c43cb394a16a5d8689672522e49f8ab14e5998e16552caa92729e2fcc903996a3444f95a18e1564a8a50ea46c5f8ad0c72365990f1766685251b18b3349110f27e1aa618cd1922ec488ad25c2ec8304398e25c4784f97232450cb89761e43457307910e4a49e94f09f2e45a88791b2b4344bb0a7244c30c70952445d8ad2cc4193a0448c74fc2d456a7a354c38399a2555630834bc4b85da762fc31c4489d30e294689630ea14a648ad0c946c2d4bb0bb35465c831771765556b50c58c46c50d2922caa98353c22c4885a97627c2d4aa95a15a649661762e49e9551aa5b42ac9114e2aa4f4ba8ab2fa244a49692744f4c70bb12a688aa97e25266846d8524e554ad30d2107d24224e0e618e49a7e50c10e3986331e68c9ea9230eb3863b0648c4f4b312153c484bb29c2cc6d0538ab2aa5bc6095f27ab194310618e878971212ec9f04a99a5244e8c91aa2444187d10e30431cbb15619a4f8b32f65bc5f93f17d49d2b09f89faca354478bf2923f8be96f17e4b89fa1e25214d29c950e64f4c112146cc30284ab0a749cc71592cc5bcc32362425d8bf0598ea594cd15a324d132c1766883f97e2ac3991b2a230553)))
(br 85
(k 0 0 0x0)
(br 135
(k 9 31 0xc730c9515e1dc568b54ec439292b62e41ae32c528b71260d65a88711260c2e48b4fc3544489910215e354790ee22c3585398e2dc5c88716a6889cab628627c56af61329a99e18632cbb2a64ac1862645394f27e32cd7176959592ca2569f96315e294af8459961dc2ed530ce1862994716e638d52f223c4e94b0c327c50cd141430d6703a8688bd8f2244d48d49124e97316e2046b88314a2d4cf1721dc4589318224e5d85d0d65bc959534cc4ec5d94329a5449497b0a74fc498cb48c1ae4a8d111e20ca781866892e20c4794f2de52c3f8c732ca992b0a4a5623c4194f1964ccbb1264a4b3a3617212e244bb1ae2946596f2522545b85d97514a25c3b93f54c918a711e31c608af2fc4fc8d8ad11b4a49197b2b659c9999a2a62b4ab9430bd97e2ec568a110222a0b72ecac95b54c9199a274d10ac9a29f84e8d132c4d465ace27654c3d8a997e63866a3617e2e4538688bf2a6638528ba13c4089da522ec4e9160ee15b2464794d14a2844e96e24c48ca71ae1393448d94330e24d470b722c618cf1ac13e5f99f2ce57c2d5232a614e6885ca661866a91b18e2752b06088513227e9993e14e618af24633c2645397251c2de539850e658c358711061dc678b70f66545f98e16f18e2b45f86b1162bcb89832ee55d8728e1ec3b9a32c62dcb38b92b648c8f13f3548d899aa618531c99af219a27cc69a511631cc084f95a30c308b1aca13b13e4ca2a14e9885b97618e2aa9d91a0a75543aa46564d1414d3)
(k 8 20 0x2925649c85cd5b2e4b68be8d562c9da6613d2c69d98e18eb783595e1ecbd854c9c96619c5796920a354b796325e1d4bd8894ac18e8a9330c72de6093f32c4bc9e9591591024f4a4a6654c2e4525431aa908b78d52a6aa8aa9863364f53b13d16f2b231d21414284285392deb49761865bc6393d2e654d2916913b0c3a865ca725544e52b1155d44bcac95518e2849dac62722b29dade14362c639552de9f89d8b293d166525594ccb9a42568b32e4578bf11a2dc3d8c4af61724c89f2de244658a1256be81694858b25652497a864fcc193d2b2286b28af9965bd2913d27e4bc6952930a4acb289eade2ea9988554cd3))))))),
(br 115
(k 9 28 0x15629450961112214c59631365ac4c84d8398fe1ac4489492603f4fc4c9662ce58d6b31c4f4b90c11f41fc27c574994f429260a7e8185989e9812d49d0574c126250d3f302214a704598e254568b59828788184f92aa78b090f0fe51c5584fa7a26cd714f21e6585753f324254910870a70a9916438b557c3783fb1e324bb24e129129354a697d24e4a8525032e4428911922ed3308b0d5252998a52c22662664f89496661cc9976264a9845a8e16a4a8a98999aa2d5270598674fcbd9513021769385d99350ca99472466389188b0991d45387f12253c1fd3359c2142d9725f825253cd5089454c1172604939550d5294428aa99229e2e4998ab12d35c6085c9aa5d84ccd517261cb592727e5f89984ea9e3044a5150fe10a3048aa7e266c086b8b940c4cc7909d49cb51272c613c57d8705a9263f8cb15650c2d41593e1162284593f14c61c9f96b2da254309a131249c448c96c42d4c3b4617222c570aaa923798e09516a50cce87f13627c638ab2fa5b4b1955524b48792a6292c8854c9f156448a89492944cca3949252648398c716a35453b5616a2fc5394f24ec3aba9083c84fd912a250c5d8b52ba2665dcae9810ce5a59d4a4c289914331c0f2d699930a324b895d18eb086396951c2d255827c9931c2d529266266b0a9a25259c4a4c728640c4c9334f44fc6948aad225227e639613422555d09949c265a91154cc9e8594c4cd)
(br 107
(k 9 33 0x29a8189b1962cc27d2126654c30290a520878ad4a4a39162e45997e12130422cb949c26c398ab90f2d2454648fe49c4c88d14e284aa88536c2d4524d5244b08999561165cca992d16b49cc78730da2ccb1849d2128e24e99abe29eb789089e0bf53c870b90a51bd031212665f5290a89652665554f25a1ccdb1632a2292082aea4221c5bd9512929ab58b909e266a78b495614936d8f06f61d570b90e62050f2ec30c6096934251c3a88913b454938a114a32c1e4d5206214489552c22ac9508196117e5ed5f16a4c4c08ab2a254c5ad630b95dc55d8f2520bb57cb1b0e59c618992663242d49f4f46bc6d8c91421b65a8bf0afaae598851222ac4c8790c12544fa5e2ae126378bb1212ba538539262e4a68853022ec50c5d10e142a9845ad64bd572f660c4c96720632d5f0908116aba8615ca70d668ca9abe27c8198311c2d85a4a98993024c4c196761c4f57b0e64bc64897ac64b4ab059abed78a192f3025dcc392d27654c5c887176878979b6156b781ec9692630422c9f1762e45997e2922ae29d212de36d2707309916350d2f10e22caf85387543c57c87aa613e36d87087a86378b785cabe3f89e92115621c4d9762862a29792d316604989272a60ce3f96625e43c9397e22a4f5032d415616a948d61365088b13e324498b91662644bc4f94e2de29c7f16f49cc331c51c3425545c9292a24cd5719661c2ac9993e30c8aa42157129574a98a996a2524f9151493cc6593357d3d13d30e51d8f13d1ac2790f0b916730e639530b551caf84f176454908b31e65f8a39675bc2241329d95528e538bf0fa14e618bb0ab0b54a4b3059ad65c85c99965455d3d4bcd3)
(br 99
(k 9 26 0xe62c634844a4e1aa29c938a493a2cc5f84eaca3348a9a21a2224570891b425458c9394e27e5986d1e40a159c98b1254cb78cd0da6645915d29294824c59d5f5a4334a10de2525188a93a2ec6082c91227ec49490da8785faba4f4918a4aaa5fcbe94d4fc51c8513f27c4fd690cb0c3a7e5197f0a35a4b98664aeaee4a5930ce534a9ace2d2b68b3aa217e96859c87146b78a4851aceb184f53f55c3164553f2be2fd2113d13f4853b08a95129ca483a8274b51ac5190e2ac4f8429322524fca89492421744396302f1ac7309f2621ac5397e30e2cc468a313e6c44c8b913a3453b12929259c9d83d16a27cdb8b91322d2369861671ac6895f132b7a5e0bf4c4292ae9650d5554a6a7e2ce9685fade25eb19530c2a92b688aaa20e69da1e04397e096c586d186a38cc9326b4c893d1554ec4b4472ae4a459b02698c90358c3ac61dcb50772641ad5f12f1bc6496d0be2246582b81bcc38ae2d42d8d32be70c2589b2d658d3f25a5384fc248792a21d4b513260810d432a6214c389309b5dcbf06185729c48c9b182ab9810a70a357ca98bf49c13a24c770c329cbb09906b0b18d643953126554c092d2a2262604939510f65554d16f274644239551423c96a28c448bb196879b604ca9aaf931099524b78908b50a330c57c531762fe4d8cb51c524a3aae28e4b4a712114951caf8a31964f86196f2d22aabb8699a22aab58c289d9515549096510ec38aaace2daca8b99551555dd470594b55242c8891a26a8a88b295d525990aaaa25956303ab6a654a389d0a3b3262cbd8c1454c492317298a5e2a234453897a862ec2f87712628665853a5a25aa68afb0630629ca1897949344ae8930ee5353b0952925a8a699a8784ed2f2c64c4c08af9812aa58d5728624c4c52d149354525614f503)
(k 9 29 0xb305398629229a12d2cc5f49698653a4e6d8a52742b4454cb4a44a42fa9393a295832a629d6725a5bca4943262264c195d0e655c5998210f5244d8a30f2264688b32d21dcb504a94e2d460953192264599513344584e8c33cc908879aa2e413a658cd2ac03dac628c2d8cd3264f9b624c274cb2a62ac6a8559662e436c6686f24624c6a8b91822ac598559963986711650c870439490648aa2143a8831325a4a49152423cc5994624e608b519a5395f2de355030968ae861c969631dd2727ca19b62945988b1863548184ea422ac5c97604755c21c10e55d3f15a544a70ce1866d8cb2a6b3821ca767c29c3e96f32a614b89652da5a4ab99a0ee29c5d8d529a2e5331531b6c084fa765dcd327a0db4fc9d8d12b655430a53a065dc4396f09f52429cbb0bb1dca18d54bc62d4714914934c27ca48a31494ccb285746d9492d24fc60a1ea69510db0cd32d4f3020573cd7727a2ce34cb313f354a1859d3f22c07728cd357c5d8438c34bd290d351c21d5313204496f08522c79a7e484d315a10a3b8a52a226c4f845982116c08bb28653cb90618a74fcab07917636c4f8cd1322d4458b349cbf)))),
(br 115
(br 100
(k 8 21 0xee4594b06b48466a5214f142c29660b24f89c932312488a89821424a45387112419a3ad291395c4650a7ace266b2b522ca614a7b22045a8e4e5295b42ccc58a14f452c9caaa0c31764bc6b1961d62ec470892bc22ca127452c90a0617e21c8193d30e2749992f2961165d9171961164f4a11868d8598a10f61744bc990a11fc5b89090a14227a419121660f64997e2a246c3d98116e5d8938eb27c554308a109221c9a8cd2424d8508509761865b93a0af2fc3b86b27e274308ae96e3043acb359cc70af2fa2ccd7)
(br 148
(k 8 25 0xa12dcd52c26142e8930b25d8a5902704d793115625e5988912f2344f830c758ab62c878359022ecdb8a713e186978aea66614b50c32bc4e44bc59a9e0b512459a620d62d44aaee6d4c098e1766b8a78a792a65848cd51ae32c87853a2e16a79ace15f4c422455931342b39a925e09f21d811475b4c10c3089304d49912be234c28d527e3225aa4207918e57c5383c9261164f8bb08dac2c284d892484545a92d422422c7d06a1ac6b8b51664c4c109f12a3889091a164bf09522e1022d45f4952624388b8b38b0a62439734d421c6d2663824e4578a78b50fa4cc5596d4c48b95107d59d6313522e0c826c584951e429c7d18f6746384a8d21b4408bb1142965853116c2bc26c144952d45085b88b29c2548d0af1b42d48105f9165d8ab62c4e521131304cd)
(k 9 26 0xc328430cb50b50b52048d8711962841ac7f1e453829ccd2ac334a7897aa65d83aaaa19a0e259caa86d1865088531c0f25a8cd29e16a758c71356b4a88851240f2988493225948d96130a574a891a236614ae8a9863a369894f0c71bc539321422d4a789aa5e214b38a72a223455853d3138220a3798d30a594539322a24142643c92f2ce53c8d96516d544aead2a385f8c706b334a79052ce2cc3a8a72ca9fb321425b44c93327e1f45d8a9aaa59c2cccb3826446093a0e29093d09304905130ca10adb3a3488d10a1865a8618fa2fc1cccd05b99611a598bf59c54c6a57d17e285551ae2a65b46695631ae085086916a988334c709d30cbe86394213a5584e8622fc539552640e22745f93154c794e431c214a11ae4485a93d2da0824e86d12f27258459d3116b544c890517e4856909d2242d5b911a244609aa15e05d98e58c9f93310a18e57a7210e248913164f4a105a17e608638ca1428d8599023543c8a71122c8a8a425956b1361e41ccaf2362dc5f9992e235c369952ba2cc6188d0b72542046086b31cb489c96a30ab0831c814c44e44491735589)))
(br 117
(br 139
(k 8 27 0x30cd12e49c92909d5bc4f5052be6649784f8de21c3b84e9293544cc9b0a72148d8911162de30c3395f2a64145c89cafe46c57416cb335630d2f34c29653cad9474a4a993d13230ccd14f0b34a4b799622417caa9b61966485c8a592f4a429694a720b327d3d04f93aaa97604aa8eaa8325554ec329992664f42853909d2cc4c8592ba25e5541acb3069b0a828d52e42cca994f16d51d1b0aea5e255292bc1165c86d0b94d42cd5d0aea524bc828d52844d53912f18613ea596a2aa6589c93536c204b48b52544a4cd05caaa19a9c93216635a2e49d16a33450a7a0579722749a9291ac26c6588e2ba5091b166334c92dc5841897130228e20a284af18957cd38db25eaa8992522366ad4f0a12a69d85ca6a0c955429cb91422c8b495532c5542344ea7a52c4a969252296a79660a153d991cf1a632c508471cf2cc55c672fe1a653882a9e2febd8579162a6cc8bb4e4c7)
(k 9 24 0x2e4a58bf2ce53c909710c3554508950a59864a56914f2526a8949953344a4485813325c4c486919a2c85385219a4a4610a716e4482dc235212e55d14b172334335290de2fcb5098ad22fc438890b51122425c8531a62866191b1ac286b4a9e242dc859332284d110516e52c668578e22fc5d89d0b730c2845d32427c324bf172126918a716e30c53cca935236d289d10e4c8a785aa522042c8950fe16e508949922449c85b8bf2e415e5a8b93543545a8c21aa2fc8909b0b53540fe4f97221c4a881344344324af12340c2bcdb30e0e66989119a2cc408b52645a4a79992a24c43188112a36c598bb06b27c3087d04195e2e4b52521124a4d50b734c9d0bb1a62845f8af2363544c4a38a1172344c789129e19c9d09d15e5985daae61868861afe408870f627c830ae13a38859ca10baa78284409061864f97206b274648db11c21ca596e334308274832ce31a3a9a72725a83d8248de11c668872ce1848d06a96a2dc3087318659c439661862a2274b511a2cc3f8ee2a25f85789d10e2846d86893e2dc598bb2a24d86889d1121dc4d8bf19a2d4950579a20fe5c8418a12d4298b70a11dc284c918621c2845c8b21724e8379664c98e979330c319630e62d4b14b36c2c95d19a2fc409531aa2aa2fc8909546c46c448668d2664a79652aa4cc2cc5189d2b65c96e14f27453dab13528e3345f9892ca2cc2cb326382046389aa36b49ab08b2e4538be935274b293218e2365f9921165546496948527))
(br 121
(k 9 23 0x1d5611562ae988988c116e5545a8c3169334a59210b293860c66ad24a4b290351c4a49892615549c9888b12129c148811221658918913a449391652ba4d4a193f49c4588d2da544c128e24261852d2753c5793d12656c818d32e44cc5394f0af22c618cd28e40cc90d30d32046493516727a4e84fa521a65c82e4274c319d4a4a719236cd795315520c6598f2c2a586d8cb16e3789984a4d327c648db1225b44c97e2da11630494a965555716626a50cc18db3324cc6694716e938a394b24e4f45a97746c5542fcaaa96a7825459112584b48b72521575dca1155142a3894a662369a8618da3342fcae95527aa188b15536c10e6989126660c4a8c30c92fc6d89499a46d6d0572da53caa8b92cc9395e8b95f27a53c5f8db0fa608a795f13e4e45f946182468cb0a313e598449361a62e4a11a92be26c3f8b28ca172cc82fcb92343a9391425786998618308d4f4b92c21fc3a85c9121b4b89210c1204484c36240da2fcb914221c8b8c127a36cb799218225251889254488538a317e244498999922cc4a8c32ac16117e36d7d30a9497731251c9086927a55428d5f0b94e413e5c94f12a36c9c9731861ac9fa7649c5596a2662625cc5f97117261ca7a7e4d4a894746c46c2d4368a12bc2dcc488911a1d4950a32044a4cb0bf30c2d5212062422fcd35a4d7)
(br 129
(br 107
(k 7 21 0x42a0a639211824cc4587d0f2244c496116a909553043e93e60c318af89d9461ac3f8f64cc43828cb6abe594468af96b4154718e21e27c4394e20ab986a96a09a8fe58c53a1e4ecb298728e618a392134cb904990539227c9a9991b928e908d32e4810a31aa29cab94f13e1aa4e5215a448495161055c8b27ca38a72e4c59330b930c51da94f44ec5c8a759c30d1b)
(k 9 30 0x5bc8790e1922de12f554ae87d30d0f12a56c4988b29c21d5f0b592343d4f0c315e18c368951924d8b78b955c332618751762445a9332042e4832d20d32e4b4ac21722ecb499927e5f44bca70d34ecaf93e0872bcd50d32465a5470829a6334ab94f28e3245c8ee2de186689562628d85c9661552962bd832d257cab8772ce20cae859a9e0ee1863394f04a1321d8d48d612a284b30a23f94309d2de1ecb49672ba1bdab0611123a83783789d53c5589b2ec5a43896f2864ecb2890931574595390714f44e4d53442aa274ce9853224f4710711fc9c96a1772620bcb28c95bca71572aa52cb59352a20de5383896a27c1dc4daee50d9b0a79361563244a8a1344608cd8a6132308559461dc5c84c9432cc178264af1aa624558a113e6d41784918234c5c96a092618284b92ec3d02ad312aa2ce9e9393441d4b52a20fe59859afe16a2ce5989f0b250cbf8470a62744ec8326416ab78ee29e4e4274b51922acbb18b2ba5dc50c9d0e62bccc95112329662d4f29c5704a9425dcb29710ae48569182544af9d9106142828592961a2b68b91a960415e64b72aa82e460ade50c3d2363542e5611436645dca1850a9e9a850a7a20a50caa8a32f655c6089d16952c49a622625a5890bb94321c55971102234388aa8a8b324c8d519b1812ad6959c26c5583f986304304830af4c426d430d616f30c9d0c91842e4558a196529eb389db3614c2f8bb344224d508d4702f0ee21c4c49a8ce13e449391763024999b1513246a8aa848d4f13620c5da0a60c668caa9628669850d3b29660d5115c20c6089314f1dc3594b1a62ec3d13b14b30c4f94329e0c35bcb39432762bc4f92326c3b8b508c6accb96f1721724e94b1262ec7143cc70508558d222c3cad25943d8c30e6354598592463044889d27e24635539266324cb))
(br 135
(k 9 34 0x1b45d96915e09da7e5bd05286664c097113b5a4999652a62e221cdd8b94e42e5c90b1a0a5b4b486ba862ec359332b654d9f19d0b75853503769d972aa95b0e2724b489f33a6646a933286ae8b48b92862d4508d5644d3192544948998570fe1f46098b16e18e368579762d58309c89313a264b9332574408d52a650cb099f3222849495148c13f21c949892d256c998a199116c9c93134c5549894f12255da515510554c9f9572a24c44fb1e2b66685db06324bf058c9f94313e5bcb4aaa20a9a822a722a6669292a2698639924d82622d2aaade2b6a98a1a6a18c54c6d27e2626a86aaa215327d291ae699230a72a6574694bd97f35e54c5717e1c45b88725230c9196513b4e434d3f0d62aad59952ee62c9a84fcd317e50d313062ecc70ee9783049aa0a324668d11222fccb0c320a1c44389b0d24bc5f88925408b9726895d0a7146205892d24a4a88a1853a2e45850d1725e1b4469692a24a46a95e22e6b8544b52a650caa88d2d22246889927c1cc9499a15e658448b924645c5953530457ca88bf10e14e91891ade5dc605531160de35838aba14eb598e698c912ab394b0e64cc6996d25e4ed532964fcae84c8754d451881126126988bb11a0d11cc791221f432c4cc6916a1243e89c97666430c991c12dc1f5951224e863b9213554cabb726444e4638b25441960ee63841b2a4e95711a27cc88711552d255ca895e2445f8bb052334688596a454c184689511026549d2ba2442cb1227e6083c9515842a232c9d17e3048905122e544618932de2fcc295d18e648649ae1064e4a896910a2663e96d2ba316618ae8c224cce8654b72b61c4408772ce2d49d09f2ec2749a9392da4eca995131c658a8982186262ae96d2665f8590499365449c9ae224649174a4db)
(k 8 29 0xc90b929e8292f1434a45ccb2a8e1a632497aaa5c424d89034ca14bc29d350fe1aca38bf0af324499055a42525a8c125417e9a9634cc55463a761922d46a96f2aa59cad8469731822045a89528e555890c95ec5755f15f5c4324d2a662aad4a7a12f274a99512762a24c89aa4e3524e8a310a2ecb089312a224b5897aba31ca9a3609507f13a9a88546c5d88914e9395b11a25eaa8aaa76334a89215a413d2bc658832968b8618831762143b8cb1824e85797e26c45cb31462aa938ab242544a999216931c8d88b89b12629cc935c5dc5b92728635cd493d29655cc889d312594b08894fc31c3254b48c286302b096d16d2545b8cb45c668a1a462fc45cd719256cae951117304a9897a6216130d3f2769489f36c57c2e55509d0a193aab93d2de08a255550b2244db0b353c14eb1a960db31c50c9d0b22346693b13e2845c96334c31ccb1aa54d39)))))),
(br 128
(br 154
(br 100
(k 8 23 0xa726e4c94711e30cca8cf0aa13736cd124e0d4af2a618e4b8cb0af28c28ca116e1ee30c438db17e344539372ec2ec538771a226c5b8819124084dc5c545194a91030ca14e7b8b71ae17635cc30d732c5fa9e6eca307b30c184810921fc4b8cf2ce39c7b88f0f24ec998bf0479326d86d9a211245881aa629e4dcb71963a801b4a130c5d95315e8189f11e344a30f2a792f0645512852b12b1864ec6b8cb2ea5e4ac8d620628c6ba8615948cf716736c11e6d8d74dc9d)
(br 156
(k 8 23 0x1ae5e4478ac8c1afe20e658d160c699461dd611ce1ceb38ac98e55c6793f1592ce2a46896b19ea98998cb11e5f8f725e20629e5f45895939cd099d38254cb28cf1eea5833caf2ae30c2c4cb35a41c30cd70c367c4d861a961bd585590a9a8a818f750c1eea195117e29cda99f186918b594f30a564b2a761ae2a6b39593165449793f2ca55c2bc588bb40c2752318e52c2c86191e4ec4c9b62a2614e098f0aa55c5dc639331a263d5334a274a587387d3022854f0a9aeeb98b28a89ee9d80d6b0ace54c3dca7942142cc8c2b82142ab8b3a86186a585b95716b30d7d06b1a2675655152b)
(k 9 27 0x206c592b19e4fc918db0839232a61ac9d8bf62c62cf712f40c48ccf081b166d9521b54ac53c496045847b8d350c30cba84915e40c5f8db7042eea99272fe4aca292f35a5d4388d51420d34ac819071b65c4ba8bf6045748f1532862c8678bf1862846a9271e42c262ca91121ccba8d330a354938a12fe4ecc09072aed499167436c9d9031ce6b87394b12a4bc5a8bf1ae33c508a325659463ace0f72a65fca311e2fc9797319e36d510c31aab791e6545b847ac2204a9a9e3dc679851071ad8b06454f28a2046993b19e2bc795cc5f9c10cb27c14e4ec4b90716226ccf0a98f2146839a61864880cb0219e148b083c9861c8584cf124918cb1eea1865ace2ec58c4e9b629e274c70a19330fa1e49d17e18ed78b2892286b38819222c26d89505d99641c7b8bf146264538af16e31d81224274638db35c09f32cd517e1dc2c5072a66146b84f8cb59c4086154f2d46d8b2ac83dc4d97517e2dc6a8d119e4c92f2ce35ca593b0a936d370990b514650c358af25e8185919e10726441d4f14e6a8679a20a331ca92c22de9b8b717e4cc6b8f705f95e6d8919ce1b6b382a4db09f24c738d10a21c4509810aa3dcba9512ec11e3dc538b70f75ec578458d62fc990d259c6d8d1176584d30bb0a939c678b717e284a88d5186658818a189b24e1ac398b091e6184ccc31aa8392f1ee16a41ccf03b95940ccb0cf1a63dca994b34432ca90659a65b857857a46b3823ccb2fc59c919070b257cb292f2a652c3e8b712a264db0db15e40d371e579)))
(br 155
(k 6 26 0x6888189d9031035445f9a25ac40cc72861554ec5f9432e65d86db2a2f2b9955306354b59432963dc5f9a261c5b8cf5141f4b5a5628a40ca74bc6b88196a1a26994f27e0e934c6daba49cb0933)
(br 145
(k 8 23 0x738d34cc688db2ee604c48bf0bbb123d47395929e196998812fab085f8e656c23d530adaa697868a8649c9d86d8cb1765ec6196b2b65d44496f302684a58a9a8625eac8aeafa49cc719659cc72e655cbb9550af2ae7b9892e21367394b11a32ead863a5e1a2b79031591d29d84e9b60c750d5310358450c6a86aa962fc624c71894fc31d2f0e958455d534ad51039c65ab62b6819361b6b69671866e44ccd50bc8db15ec48a998e254bf16f6842d4254c2ab2b08818b69a2234d68d529c5e468a861536253f0c5861d6d354469c131a69431d9d35e604a9b123a4a18a112a9581acaaada13a554bbace1644a8bf08f604554c716751c40cabaa62da1a695a8635aac82dc738714ad3b5f539)
(k 9 31 0x2aa53c554cb1530f750c738539a632c1c4db0538618e6a289916a50860d652da3e82e6459892ca2057d2a636c5ac990fa7493328a5a45a8a93225c4d08a716961cafa561d22b87d15350c6b96d35a6a4c4aba28a54d5504e9ae41cd6ab21d23dc4b8e719e2d4508a728613a5443a5451860baa18cb19e51cd30a294e818d72b2b787b895a725144f87bad241ca18b4903284ac8d72966a85f495971274a8a9e0c9aaa5ad7134e544688b529e6a4a99ad2726253f4ec4785189d0af4ac74895ace2563b8a11071862849b2f22d499828d071b621c4d8972b2544418b12ce25657a061864ec8f0db2ec5543344e88f29626c9596d2ca15d451922d45d8a916e59ca70a32726a80b15156b2f652cb79531922ed032662d4aa8a913a23c95a861a21a2a28a111e3241f4579b633c0b74eca29a2aa9792b27b86182ed2b32a1025ad0734661c4187d16a819331675bc478d539c41caa97e2ce6b89585faa6564538e719e2746b9512722d46a9434fc11e5dcc59992c65e4649b613b36d6532a564578b51aa50c5f8d71ceada5e15f1862865155114554c15150d032ea29cbb12b5dc5454b16d51c2bc5d85d13223c4d8c32ee1dc29d6728e2dd5516b05d8cf50c5a94e4e47b8e75649f8d717e2066d8274db56d2f11634cae94f31c19e9d83a4cb4ad27054a6640d61))))
(br 131
(br 129
(br 151
(k 8 29 0xb915e29cc30af31c50d531aa284608b11922e454ad60c1276aa8b616b30c67b561864d8aa9460538d130c344a314222454aaa2d6438c962c18230d5118e4fcd30d366c15e698cf59c136a193b0b931d7b067aa2304b59331625154b16b19e0b15ad453365eca58d539c5746386993b09f26c6494e39ce90c10d12c4619b618b324548b110e51c6da6e1321720d64c8d51123a42e8c118e2865bcc91a119262c570fea88a29ce958514c28c918254c6389b50c54c7d38223cc59af36a284d497726e36c738c333a5c53516a17931c4eccf1a6192618a5ae251cac85ca664d539)
(k 9 44 0x58aa295a76ac8a730e27caf97d3025c4a28811aa324548b516251c4999d35e64456429ca31625f44094554460d2b0c32bca58cd04e53b196354b2a9e5ac5e55928a142a58baaa6638ac983322334d30bcab2544e71391a6358a898b5a40fa29d5928e4acc88a915932c5a8a79592ba2045a8a925651d8305789f14e6bc4096930c548c11ce2249517730627c9593f2be54c498c11122a426ce728c0e6618a717934ccd18b2f2284c75840910f654cd78a10ea6189f0965844988753cbc94b0b620c358a393b26c578d314f22c52d732d2478a98aea8e6d8ac94716a2bccf99119a5ec4e47b10e544a295f2ae36ccf033d3333e57444983256b096f2ae31633c448d313e21c498c70f62d4c1aa651c9d96911e36c64899296e0862d590d628453cd312a264548b5192146cf9390b12a65e4ac9470d6c18cd29632c678db16535060cc313915939c21c2e55930c4ed710ba2d413aacac22b23a851912a7a6a1e42d46b0fe139276c1a5633c6d9ae26639d5b0ac9514ed6d013aac88928a9994b29e6a4c28d12d65753b1422a45a8d319636ccc9892f25bc478c72d2584a8aaa058ab2264458872d25bc998a702e4b08c72ca324c286b5ac21c9995e28cab8458a362d5909d52c5953b16a6799d13b2669c8518cf35d3525651caa95150cb3818e498890ea5944798b1ce36d3b1921f4bc8cd18229cac94f2de54c5a93916234cb09d212a54c548d119a2d45888728e2ba6d8ae996514aa9332723a537))
(br 109
(k 8 27 0x438a9b66428d313ac599f4dc6ba525c4b513222c3024dcb5ac25954704c92b24d7712b514ac82d4bcada56461861a6a2c44ca7e27e4d4a3ace5542dc9c8649864dd0503a56d16d5745496733a23c6b8774a4458b5aa22cac59592aa514bb8b593251d5b1372ae938b51822ba5f8cf19ab28c91526746b88f15f5cc56d472d22566197115b564a29671322ca9395558c2f29aa9616a4e45b44f86d11e59c44a5249cac8991925152f09c90a30c448c917e604588a924e1a4829a217e324608b718e4a45cc8b0d730c4a5632aa658146a996312213e4e89799e334459a2256658c70a323c6b8930993a493929097252ae89c99212635c9b842aa25c4b18a312933c6689c9a25a84ad292a6624b888f146324c104b93a126948498692ba6394513e16a2c85b9622aa4a44b92714616c571a223c6494730c49c9a95d5653b)
(br 105
(k 8 28 0x15303492912f4e4c31812dd2b1735ec50c7b15353c4d89c9ea23c97a5626c564c33162a2d599d31e6043b85a9ea286498a1ac216e9b85c93526ebd82bca9a5e9c83d8af13628ccf07b53c2725742d53528aa985ba9e9498e2a63d4afac60b7366a987b13659cb597d2b20f6a18872e2514a7ab60af5cc30ca98a72aa60ca198f2f662cc70c73d41ad5926a53c31c9b4fc33a32261a562a22ce554574854acbb94516b1ac3d48126a23c58c4ad452ee509734bc4bc16e5ac518bf1729a96754caa95b1ea3d9a226a2d64bcad8c096e33c4d832aa616e7492a15eac9551ea998499732c2724d697b2c64fc99849a6a644214c32ea26aac9550b5926a18cf2ce3447a916024d5330c4096d4acb79671354fca787b2c657ca897b13656c5b8b9a5e18e5849caca0b7272b28af1dc4acb592f2f25c53313533d051a91a21a2458f513656d470b59470d7414b7182234cb)
(k 9 33 0x16b0d12be5bcbd8a7306d496f26a604af95312a6bc28457116a8882a8a146aa8275355852b12b334ba98e27eac82191e5e4ab96304e52b4142569c92f2d63245c9792c255c9d2ea2fc5456313b5744ac7519e564d7024cc7099254da99d2f22d6b096f2f618e5092b161345352aa5440b90af3244daa2639351ae4ad2f1351265453f049a561424a8d12a282a8615115908b356a88b65943496f31c57866ac22c54f1432a64ad2713551c56433d61256998a780a127539414544a292a958c92f251c479ce025c324a111e63b062189a945654d78a8af614e4d8ce8d75ac3c8cd2ae21c21ce728e14eac9630d74cc1ccb11531ae31cac88f28eb08bf09d133564a391611e4f83e99e5e52904a4a389daaa9f9ad2ba15c6a9672ee595330f633c6182f239d2933a284aa93b17e9985727c9c9372d2544a590524e17b18159c9397f4cc67433d673722c26b8c31424a4a3999514ab83f89719a2840c158529254194592e22766a89d94707d274b09272a4b5a9e28e334d114f32416159cdd9d135a30c738c931e5c49d97f4ccbc9850bb8ceb064ecb8a662eebca9e266b2853d832f26b4398bf19a6895727e9c96909d5445a42e64ea8a544ae9711aa5654b1772761bcb58a919d4a4c9a6e9a813e5788b1822a4b119d3345ac64ace2a25b8619ae2fca58514c326660cb194b32a3449b8d52ce5acaea0a276162a8aaa95828caa82e95924c9392b0a33353b1351264acb0a960a34ecd131ccb))))
(br 122
(k 9 37 0x12f08759d0b2ee5fd45316ac95f1ae5cc4bd6b15531d3f2ae52c1024bd3f51cd097b1431592f230c978c91720bb555474cd030952aaae89995d4ec2069fab60ad96b0bf31d5512a584aeab2a99ad32a206c4853b0215558410b3cd592f25dc6ba7e54ca399535a3244aa9e28a9b92b1870c712b0cf6547ba5e1476150316b22c6657d2e45ad4f1a94ec4ac4ad8928e32c5887d0ea59485891142ae853d0b17618325e3052b0d71b45d89715e5d4c312f1ee21ca5ace25ead87b8af50c5f88f12f4dc40c9f10b32c678ca94f57c22d5328e648619d95643249794f39c654ccaf2206798bc94f2fa4aaa20d718e1645b8c30721a52f028c408bb126234438f736a57ca5a5626cad8912a65d4ac8bf1963cca399d11e5e5513257105cad63125c53b06d30c4a9532ce57ca5ad2057a5642cb395b051a5e22c4b89f15e54c5f54313a1f42e53f16a2eca789531c5b842d4333c478bf544544979431125a4bc9a62a632499a8e2a22247b97d2565ac0ea639922c45b85c99e2eca29811322a4b4a6e21631ca294732cd1063aaa4cca3a4e0659530e6344578e71822e440aaa33c698c31592353f0ba1d4ad829ca38ab8a32ee5e4b915256ca98bb1594cd5534233c4a8b125e819ad32a6246492b48c2a254c548a11433443e8a725e2545a897ace0753449d06b16b4bcc70d1246cf9830cc9452ae9798b17648d030c725e6b85199652c14262c2e8b71ae978a5a4654cc34acb0813b5152f2de684478d711660ca19a624c5d8a909d9a6684a18a919ea98a298b0ba6844794317635c679612a6818bf1960b39a656d890d13dca18bf1221a2678cb1422745493f48d550b72a62d6639572b635c548bf19e52c37a6e053a565d8cb29630ce70979a118e57cbd8a71ae32c73aaa4fc4a9612ce6b4b8af225e9989d8b392f40c4f86d12a5bcb097156468c99a8e02caaa4bd031232a4f31592c25146388f2e625c9b94753d39)
(br 149
(br 148
(br 107
(k 8 24 0x18e276458c113a276978a334ca598308b16a355630f61f44d8bf0a307342cbb0102459462dc58c7521621c4d54b284c08bf30c2845d95221630c9daae1b43d9573dc3587910e57cb1983146184a58bf16e18317226a3e9462fc5b89b09d1824a95727661885952276538a78a114e30cd324c17e324859261bc2d9930d21dc5945f96e59c2dce94cc34c9795e1692dc548b51763a4e704cc952740f25b95259c26cc10a912a538d31761827498f14f4ec28c7713b5ac2dcaf09331c859961464ec5d89319614626c5a8b715e4e9691122a49994b0af186a28618af324db)
(br 116
(k 8 19 0x5d8ae9bb574d34ec9f9232162fc9793716536ca588592f2a627eb584a8ae98e2dcaba761516a49793f2a655d8713f0bb1ac5b8a131255d912961b65cd390c6b025f4b2ac25a8b098f2ae605950579b699854c9d92f133594d30fa48cab94b0d34e422d0b5dc24c5b90b10227c5f8c914b18e5d92327255d4f09d8c757426d4f15e58c4193311a2c44a9ce29e4cc39d5d13342c6d99630a3dc22c5c8c9196ae8998c22d6639510af2664a8bfb2219d2ec858379a62fc30857996a78254648ba55ca895d33a0b44fb6a36d45)
(k 9 25 0x6686192a52d612762964eda909557436cbf0952a41367388242c5185494e1ee39c710954cc55c6186da462146a8cb0db2a4458ab97e29c30cc70274c71a4998b511a5443dcc10cd20424cc31965d86d88b16a29c5f8c31964cc9fa1648d9d14f614b68a92ba3662dd830ababa7b8c19236bc97825479152c8852d3532c2a49a85e0952bace8b614eb185db1e27e859ce29e4cc5a8bf19609f4cce7102388fa1ee1521822d2a582ed5d36c1e4bf19ace88d14f2ba36c608a73dc36c811f48907d2e430c254e702c4bb3dc668e716a2046184f93336c5c8fa31c590f7116254d315d2c234c6681dcf714e63855cb093927e7b94b162334919ce15e4dcb193f2962724196a0fa2d49b0f7116518a5a6616242ccb14f08b2a44d87d16e20c57822cc939c24cd516214e6684f8e732c32c85a660aeb2a538c711669b3a08b2ee26c578b72c67b95329e36ecf98325e0b53dcab8e720c2ec7d0bb3342c53307d11665891a96d786389796e48c9a88b10e324ab86599a52c16a3592f35e1e44a83396229c669ce6182a4e712a18c998699621f413a22d4b30c255832164bc2a4cd62ca105a9a622c2da58cc79230b5216c08cd0872e45d9a63242ec3f0f618e3dc3d9461763785d8fa508ae9b613e285330c92fc2ec6d8772a658c27c7b96aab829c4a9512c65dcb095b42cab87d27e22c9c9352962ae6d99616b26a604d31453dcc996318e54c34d232aea782ba36c950f63dcab89f2d45c8d519217e998a90b527e5dca28a331c5d82ed8f22c34d4f0d332caf04388b2ec358cb09995d32cb10a9334274950cb08d2ecc10731966383d95e54c5745dafe2fa4d4bf9532465a92f39d67)))
(br 156
(br 130
(k 8 24 0x4cc5f55315b4ec2aa548db59440d690a962c36d7713b246d481cc5c9a96646a9572d23244e98612a165554a928a624bf8d51552e40992a53b6d4265690e2734c0ad628a6e46e553584d689f8b2a8a1843e98b2b61c4548e936a2a699ae235cc31d227c3e98125e57cc496912a734e29b52a6332be86135a2a49d8991b45145dc6d4ceb0e54c54cd2ad6302beac218b5855f1524cc5154b1324ecd4a6a2a631e54d8709d18e2ee2a4a98c922c2bc7118119430c549533025cad65fc54d2f2de2f6b38c3a7e2eead818e619654ecd28c910e27ccd92326a4bc739712ce584a715350c5acd505dac21ae18681972186b7861aa61694ecd519aab94b26ec295f16e31c5c94526e744c08afb4ab09b938a6b4c69a91031a6be840d5f2fa1a66598309d28c9bb3a4ec6145bc7d5a45bc5f93728a584739d22fa6e4738b90cb2a55509d9a6a993f0993dd4f)
(br 145
(k 8 25 0x40c59caf0ee3541dc3245388b2861ecaf2065d8b5a5e59ca8953192b995f0ae5dc4d8d310e0e91dc3f0e920cc705d8a7106264c79ee40da30f70d331c931a116b29d570a72962bc669860d62fe344748c34ecb70344d36c45b8a90ee55cbf0b08aa40c6399610330260ca195e2ec508b717e67c9d9572e65a8d18f716e08717ed888d1ac3b8e918e6d86246187922c4892f2962c4548cd0b99d25b4648a92ce5542b8cd32c6a8990c340c604a716a7385c567083206638c31962c49d94530633427439d670d12844c98b3dc59c9d9b617633e688c7132254668b530630c65a863525f439cb53a587)
(k 9 30 0xcd10e3dca594317e344518b71671ee698a9b5e30ac58bb9962e434cd70c2b0634cc30302b39652bc6395754cdb1531965cc4a94b3062e45f8a316e35c1ae458c719a2bc4f9862646887b9a6068ace54c4c8d60ee6b9b63063dcab96550d4514f14f5ac53d776a44cc3dc594db54ca186986586b16e2ec3b89336c2dcf71ce29d451335c46ed5104ab025c4a594514e638d39771a657ca9a9ece84a8498732d44c8831aa32ca187d1422e445831e555832de2a4d728c30c9f09d1927386d9a629c2dcd10d29860fc69a9e29e0b2698489a214e358950af27c14e3598e39c2e46486b35c63cad9532de61ccfae61765cc9b06b36c36ca78b9264f70f716e334648d71461f46584f9a651422c553a53b14b2aa26c2965099912a61c3c93f60cd385d13655c4ecb09266186f0fe2bc549ae29c738cb14b1965886b8b13a457c588cb1ce1f8b595f5cc35d891a659d030c317655c26e698a92dc3b89b1922fc0b3a8ad89a2638325036842dcb51ae39c2bcb39372de20c2d8e91ae2ce2aa9b8b52146387736c1543582fcd363c4d84e94509d3447b85b0d34dcdb0d333a59c5793731655c5f8a913631ca70db32431d030c320673b0e17240c554a2aca2dcd793b2ae0bac58538ee1b4548549ae254594b49516b4344a10d715162cd795328ab882554518e2a4389692be5c4ab95168440c619ce316684104d33dc59c51454aaa614618d72a66d8a99d2b58578e720652c5f8710de59c514d10fa2e45397116a1725cd571576d4af99f35230eb49514d52f)))
(br 151
(k 8 27 0xd31455545f95f2b635cab94332a58ca58bb0c31032da352618bf2645b4f71ae103186b298e0af5b4d515d65418e5544c8c340c9a8b717e35cb90d50814dd571571875946b96b18e2da81ad2186cf8554db2ce35cabb121767398750c432da66cbfb322fcda86bb12206489550bf35440c5d03c9a216448b2a0992cab6ae21aa5c8818ee16959431d031723dc5c4b2b126e46b90a1a2ab8819ce0c3112cc8d10f24a8c599d16959d350db1ce40c44b0aa28ab9450b52bc818e717631ccf9d216d0c72a63a9a26a45b5370c7614346c2a8a35c30c588d1b5216e5ac9907ab281f4d1254192b28795745543e9431ae2ec124a112a1e4590c49a21ac6b89519d14250d5d2245a4b88c2b124689b9031ce31c6d8c11ae5b5ad16a0d616eae8c916f5ac819453a42dcd51850f71a134dad0c935ca29551aa5ca76a88595451ae6545d95f2ae52d77)
(br 168
(k 9 27 0x2842ca7b97317633a6db3240ca58cb1ce1b639d671ae3065c82c2b49572ceb19a7362674ec8db0b2724c094f352c286050334e594b995713e2fc53cd312a32ca58f733a59ca28e71b6c8824c5b9861b65d8cb0f739c32ca58bb13261c9b8792ae39c53a06648588890b70b73445d95d0991dc264c71ae2d4db0db16430c2dcb12e422c498c31761bc578d313627c539870ee58cab89912a81860cd14dc35cc78bb13236c9b9570ee2dc688a7324274e70c49a66a46b8bb0bb35434cc716a2aa284b929e19d1a2518a14dc7387b09955c15d4318b06b50cc93dc0b113e69ad62c6ae8468a61ee2f8639821ac3d8b985a8fa31cdb0d326c648638830b72e4298af1433dc2f86b1922544d9321922bc5d88b0d626d0305d9160f64e96516a6b85a9ce18e5149b9960d72e4cfa9e74a7611622cb910e3045b850b7614e6385d95e26cb19ee2741a657ace13b2ed830d3254a58b397e1a22764c9b631e1466dae60db625570b398e28a5898340c20c5f986112738cb05baa61ee6389b0bb67cc89832962ce5f94f0f739c39cc309d32c1acdb32431c07e9d94334c658872ae40c32c5d94b1324ece71b62fca79d2918818e71965943dcc196b18635c65a8654c40c410bf20cd48a18c317e39c9912a302574659d25a435d63312132b882d6be86d312354b28cb17e246a78b0b2a2ca2fc5188a17e61b32254325710b2ad6254e90e954d45051a8a6d86a4b096d5945a5b134667c595950d15f4a294f4dc1a6344f70d539c29ccb13760c3dc5a9ae14e5745a8b9196638589869d8738d357d0b)
(k 9 29 0xbf145152b295720624e63c5f58736a62c2baaa89d2866a4549320eea995709d2a6738c5a9e9d82ba5da8a27c5f89519a32d0b09d36c276ad9771325942aaa2a9e574ab8de2760bf265554dc6ad4b2be1f428662c50cc330ab499d2662062c4644d530652c5f88d01eb722dc4698162d231b61726b84a9120af1ae39d8b182c489195259c08468aca0db14255c58a16b88b28a924425434cc71ee6240da2dc8b2ca4cc418af5ac42c9f030533316b589f15e738939b6574e91572ce10511a1064146694e344b7a8a49d6b0fa36c6253f26e312b28859d22e25a8ab98610315e918e73b266439ca914320c9ba9e1b6a98b18c4a46a587390557c24c2354529e6046d8c32fa99829c418c31a262ca198129e15c6d95742d695545141462dcb595d62cb78bf07a60cc884e96b35e58cb79ee2e66d8cb0549a232cb78b931e57c508a759c61cafa8616b1ce5095f40d690a9ad29b99d045a8a39c2fcc335cb287b8c31b632c6b90316a724a294355c36cd7ae217239c6990513a2243a8f72cea78914d4829831ae2746a8cd17e59cce8cb4d4274e731e5ccb78f71b618e36d3f31255c53d4b26e3a45ad0b10b26652d652d256da958417e458e7322174a796518e36c2e5051055c4c9)))))
(br 184
(k 0 0 0x0)
(br 156
(k 7 24 0x5dc5dd03165514c19b62965397d1dc9496137e3dc5f8d115b68d4719e2dc49869a7e2cec0830ac096a6745d9572965f4aa8a90fa40c68aa641465809b2f652cc5a0a6a4a935ab29552a634c6b8d12c25b53329e2064fc5a94f1a2a18c31ce3cc9d935)
(br 155
(k 9 33 0xaa9322065386988193e2ec97a0658cb3a6a154b994b3445d8a72e62bcb194329e2d4a30d363cab861481a6a9d88186394e4d46094f16a4097d09b1a229c5d9922ee5ecb39733061cc3d8c112a3a46f05194b31cbc92656c674bc89a86899263c3b9a332a5e4a58952ae9794f0d351c579732ce7b817663a5e8289a8c2aa65b8b99472fc40ccb029d352da5547494f4ecb195b2864144eccb2ce6b8698a31735e427c689965546b863a864147499e2f29faa22aa09d9531261f59d2aa4c8648f713b14668c9a9991a640d8b18b74caa8a9ace688b508917e748c184c88f16e5a46889d2c655cc484badaa9881a961a26597d5e440cd195d165624345551d2674c08cb1264ecb98b551c55c3a53b56d51099414b59b62060b55dc32583286674c78772b620636d8b17b2ba18e2ec5c8b53453b17e515512ae5ac2657342c9982d65d41a250ad2664b18579b655cb2aa61a6658a91ae286575031692f237945060d7954d4f1696a45148194e9a85894f55440c2bc688d511a33cd086d07a204a895534cb91031b68281f46095336c9f9d2625610db05f9b654c60a1658c5b857a6a50c31d3b49c13e1472d653d4b32cb08b08af0b562c2986133a104d34d4ad90b0cb216594bc9832b64fca994f16a0b51d259cb495e42cd331c1524d53b1b41d228c858b119a26c678953069d89d9524fcb18de16742c6785b9a6998b28bf18118913354ca5864aba584c0acabc82a6579d24fca589b13f58d730e91515759d0698612e658c4489d1022546490ab387495d0ad9362544e8f719e579472966758b0af0af2fd270adaf23a46f13321652cd70ae9654cc58d4b26a544cb09b025aba3e93533a16a748748de60ca58cb1aeab84987510a27c388972da58c63816438b0a5a85ccb53a41cc6f1969d8ccad20752c48f36d29)
(k 7 29 0x5cd6f40cc5881a7e5eca894b2b61a6c785399214e31cbb0572a427d970af35c31cbf26642d2f0bb5845ccf709f18e678aab0224c5cca8a4655c27e918a2a06658a885955113a6545c98b2de58d2f2164cd471332d248d0505955131cb58af2ea2bab48a919e35cbe8cb30253c40d454ec58527)))))))),
(br 128
(br 104
(k 9 29 0x13e3e9434acf72065d8c5b52352478ad864a864fca78a1a56c1a766644c8a1a9251c9989b89b93b2a4851ad3244e8b1132276a28d1a92478552ea174292e284d8baaa842b3a59cb885ba566d82d28195b2863dd3765423c9d96746c23ca29372fc1922045543794e51cc58b485794eb5a0656c4f8b717e33cc709788750c81853a5623c5f8db29e6186d84acdb1142e99615240c286cc85d122204618cf3d46d850d61214c888905c5995b499047ada6b4c2b5253ca8a461693dc6d9912ea59c3588717e2c4489991a1174ca8b534c21411e4bccfa92324d6b42192ca82d06399223c3e9551222ed6533210a21ca4848aaa2644dc9f28629c29c5f95533c3244f99654828c6d8c9176205651a652432cad05a174352ea30c28e32ca91222642fcd30bf33c5ccbb1867a81cd6913a5882e8c915a27422949154342a48d31025aa160b140c9da721762c45f9450ad11e1ec524b709f15260d4f28a2044e8b512b17e5886da661b64daa64bc2c53b15348c5146994e0b123c4c8bf12b1cc4094617e12b524db1464bc5889b10229c3c9862723dc5492350c1762d53931c31c584b89751024e9961ee2dc6591227231ccf15f1524e44ec8f24e1ee638cf1324bda90db15a2d49d8b12ca1b65d92f32a5d46784fa869b8274114790b21c4b2971302264db11217626cb193328e2646a56532a30cb88fa2a6ba8478ad28c3dc3c8aa4bc5b85d90229ca184e98e2fc50ccf32535)
(br 153
(k 8 30 0x1922c4e70a334c4d4bf0e63dc9f25e27e2fc9d95f14e51cb89551ea658ad08a858af16e4d424894962194a992f0bf3dc1967393a46c5a9372a42a4e909f30c55430c5485854d0a160c9d850a9e26cad8770c31ceb3992518b50c32c429a739d254c9ba0614e3a48d95f16e59c9482dcbb2aa9790b0b72fc7b9ae0350ca584bf1262c42a95b0ee2143a97514a2045b87d0a95545189d14907d4d48d8d0a8e48ca695b2762ce948a29d2658b39a62ce0c2bb97604d5843895b0732b65f83b95e0ee29854a9e14a3e89b32430c16e4e81aa5228a8d9961ac3b8d314a2eca11ee26a1955b49d17e13a4885b52f46c5255b15b54c42c650a9192544ca9553021a54f1a94ec514e90a9292634578a1186584369354a4d70a5161534a294715e544aa8b74dc1425b8a91ee4dc648bf0a51a94d440ace29a428e94acdb)
(br 181
(br 99
(k 9 26 0x1ae40c399272461d29594308b14a33c6b9431a61cc9b13e2563590b0db32c35c4d9861864181e44ca064fc9b89f12622c9485d19e3dc3dcd31961a627ce90a34ac3994e272624948c59364dc658d712329cb490b2ea2063dd2f06930c5a4949491026d822842a52749764e539604ba9912e22244c8618e649c8195125229465a6a5b445861a4613924e40d731363d52f0c342c14340d2f27e48c9493729e1e49588b1a63dc4bc9f19653891842a5e7494206b1d25847a8730ba24c9594e56c73819eca90a14e59c9593526420c3528c59d4f26e35c2651b11b3dc48c7492923660c7b90b25e5d8518919ce6589a8cf14a4a4db2a448c458db0a942cbf12309926c29e9a9290be60cb194726e4bc7d2861328591b24e2ce818458de15240cd709b30c42c1028594730c6b08593221c4f8db24e5f83d8930a333c5287d1764dca785198622c40cd71ee4ac748bf29cc90a493650cb393f0de2045b89f28e29c418930f72865d92b0a4a52204d30d34d42ec39a4626a9c84d9ce1762729798649c29ccf0ba94e4ac6b93540cb5)
(k 9 34 0xa71961629d8bf28e4bc9389193b13e1945a89b0b2a762729a9690e9292a2827d4526aa69a649c0f72ecc930626c5b93b0732c465864a860cb584a69533a432c6516a7389c85f9eeb78a28cb42d2b12b1ee33cba92f24e4e4a4a6e3064e4196b08b50f764d2b17e4dca392f2864d4a9a7e13534cb38cb216948d70b39a1316658539ce2649784bca71426489b16a2bc5b86597620c28665a924dc4bcd713b2ca748678d72fc26e519491aea989a8e910e1b4a48af1322d4c596f26e54c5fa5616a29ca98bf29217629c5fa4635cf72a40a752418b204a72924d5611552c24f88315e518b51a6272588b399e0b394e524a194f15e2569a94634c3326796226aa6895a76a28275232762c4699d216a3a4528a919632819ea1a8a9789d9450c34d4d70524b50e653c5490632435c9d0ee30d5340c25e2a630a949b51744986b94a1eed699508b5342fd4726e53cb29232a49d8c31a68d8b3853d351160c26595327407a958cb2c23989d843ace53c308d730c5155b1691d23dc5d8b2a9e40856c699534fcc893533e3dc408b154c5689f15e324c19571a61769d8e953c4e47514f21435c26d5b51434c6f2f62a6a489a8bb30e6182a4399ae32d630c359d291531292a6ada8e0d72ce1ccab8e90e2a98d30ea2bc498949622441cd2b14a2924c9552fc54cb18b12ea3024c95b1291bc5f83e8da932959394dc4ec6189d95e21c9f96713e56c4195340c1525f89d27629435cc33826b4bd95128e204b886b8855243e92b2ea2649ba361ae1324196d2ee1d4ba96f2c662c818730de26c3e8a50ee554508a49762c451cc308b1364e8a3196858236514990de1f49aa9256cb19512722b6b78811764a49b9034bcdb))
(br 167
(k 9 26 0x4ac6494a54c35d691b55544c9750b21b63dc568b10ea0e72a4a50a56046b8b0aa62d45b54716d2644fdb528e9185a8994ec2289d0b5644585a5362754e2875554ba836d472564fc5f9672eab4b1214704090a9d8bf2a4b485529a194ba8753a44ec30c9b9b631c7395513263551189045b0a5541766d9523a45a8bf54cb69672be5849b8c72869c8738a530a206a897523657c7a8d72d24dc9cb3251431c18e738c33326a4a9881981152c496d2ea9193728a4fd9505cd3719630c389a514d5bc958d48c39d26e4c48a71325445a8c32043a4548d71ce34ca887911229c4c99f16a81835c819372de2bc56871316b488b1322d5b328e46c2a6c292b206294c94ec639992ce515650ad8e931c2152317b0d359415c4dcbb0d718e5b893185274568d316210a5faa61423323e87b1962b4348b146c54c5da460bb2149c86d15459c6f11b07d08b2ec9baa615a5f86918410ab28ea0a159c519831536dce498b0d715272ca399b2b662cc1b02694b789f32658c9fa8a1ae1451159930cdb0c739c2a628c6b9376145787d09f4fc539230b734c27e6db4a39c5889f99630c3a8b54ed290948a9a8a459771536243e89914e1b65f87535a30a4f8cb1861525a93f1ea5d48192b5242a6b38c92ea0c7325810a3061b06c58e7286818b3a92146c884d93b4a454c7392310e26ca48b516e54854ca335c27cbf12b2a650caa89717e256699ee13a12b59d6117e0534eca4851a061dcb391e206a282794712e4e428d0331c2a4c99756540d4b398b272524a283d9462e6b2a5209940c63861a46aa8519392ea5ecaf9950c258c5f8b72ae66c3b9ae14214d1544d9af1a65d469d49126294548c90c328a2a43087d28c2993f23c9593708b2fc604b29993224c826d8b40c332c2894ac22de9c9ae3264e4c19475555336d35)
(k 8 32 0x167051a162c64bce727633d0316e28e4d4cb0e927e4eca39512064bd23073a5ea4813285946958819372c431cbf0648b748cf710328633ccf8af2ee39d713124dca893f27235d2f2ea4d4b0831d6748c4986b94626e588ad9ee2dc35c9fa761268d8aa93734c1767389f1a64bc9b8d71474a45b93b27e74828e81a5e4a549034d0b1ae2ed951d22dc605232364d44a549272584bf1952164dc2fd352065248d93b4acb51b62862161929798e48c26ce72761a129c9193916a2b4b29352be51cbd88b1364ed0313532c5881ce45962958bf18b12e2766b96725e48c21d2b12b18411e6997e6d8b68bf12b32431ce70d70c48d90b25e2565545888a302c286492b6e4c887394707936d6914516950caa8d22d220464a0629ad486486393246c5ab124a5950b514335c73829d6740c6584c8b3a06958659032c44acbf04e9450be958a30a326cb9881ace5541948f1ae2fcdb61cc3)))))
(br 122
(br 164
(k 8 24 0x62cadab21e6a399f13a33c694d68a3266664a698505fa665bcb894d3362dc5488724e55c799532064ac6bb2219ed08274e4a6657cab8f329eaca6a28e28d75095aa66843d8c919e26c7385d93e29c5a95b31a564999893dc5ac6789318225c8194d34a744529b935a0c2319a2c085d9122b42b52b13e192a882e98e1924b9ee17ec895f18153452b42132c685f98631a3a8568b3aa2294544bf29a264c6b122d6ba835c1f4a7224aa8bf2b6ac84fc3a8aca06b58a91964ac68852b424e8a691b2a6174d696b39217e308309a25d432c5d8b91ce58c8d95328e5346b9120d119635c54ab24e87baa24ad3342c30c1126385456f3450b13354cc391b27249c31d8b15239c346859e6061a164cc51d6b59c41a061ee13540ccf16b266698c31ce19e5f8f329a49d43068c53aa2274d114a564a98af37e39c5b87b14330c8f13317e634519510ea54c5b93f26a33c7b8c335d2f)
(br 156
(k 8 20 0xf32a6684b88a918e564918818d150c6b9761a251c4d5232b26785c55b14318e67a760d133cb78f209f54d370a327635d2b1230d113a564a6ab630cc4b5a0bf33ca98d726e3cc95868a46cf8a98f32066c4d1a5e2565d9353444c98934257c6245b45b8a914a4e87548c34c8f2b22465f89595335c2a4a898913554cad9591f45542ec5ca765843553f18e5385442b53512e5da9e0b94aca8a9a24653cb5a8e0ad2ec2ed350ad53c9f88f13273853a5e4dcf7)
(br 176
(k 8 23 0x7b8cf4d49d92313342c3a9a11355a4684c92b65444d55316a079b32b89351355a42e8c9185544d10739520a948cf718634c27ea69713423442e9430c32750b0f729ab480a268881274b88b51222b4cf18d1aa1744e9722663dc751355444ccd7312aa821d8d0d5274a18d72a22e46497516256d032b22b4498c12d22bc5b8d72d634c7baa653442d3f1a15ec5656716731c5c9890f31ee9a8685034ec4ecb54dc1963cd331a659ca19632362dcb5873a461526489baa635c6384ed5917259cb586baa60c929d2329a81815258ab22e450ab62b27b9690f76254f)
(k 9 31 0x2d60bb4d429cc285d9a2216618a528ca394f5a417685b42744dc989072124a691b0a734c5799512e53c30ad22b44893316a7b81ee9a93714e33c858f313740c6194333a53c34434535615691836e42849a8f71ce189622d64084ad4f164304bf14f6045552f2e21471334ac9b94342c654b113e0a742c678bb1370a559c698932566245788314e6395f12b534998b73dc14d50caaae29d94f06199e2565da6a25e4d4970b5a1625e698b39866445c53b26624ca78a7a6a19e58a061061ee9594f1624d4998a739cb9045b32674d487d30a4dc17132a27d0b3dcd115e2569995f0f25342667ba6a1a26189993b53c42c9d93551c4d4871472865f8519e613b1acb393719626c4f8af2a651c798cf0fa35ca1a061a22169ba5e648a38176a99a2ce9351ce0d159c6589da0654cbd96d2ea5353315135c2ecc71353dc1a62d66790331a535672e209b59d472fe42cd082a44087518281835458a669a93b1355c4cb0a73dc48c9daa614723c5c8d510a5143a97e2762669a92f1ee6b897885aa625e819a10a95c43a93519e63aaa2ce4cc9d899aa61d41d4a713b5c420635497b2aa38345532fca79ad10335d5b1033160bf162c98c136e204498af0a333c6186a9ce34c4585394d27c29d0304e9aa5c49a8c10d12a4cb10335c32c9d8f353d553522166387bb929f8182818c717e2ec15c665331ae549951991d44c840d331b50b0cb27e79854a7626640d53035d5328e4fc9d53c3dd3516a26a674979632a60f25a93b5442a609d204538a917651d670a393aaa840a7e1545b57342c4b8555530fa799ad1534ec545353441a2674b795114e798aaa162aa4789994732cd69351ee55cb14dd59))))
(br 116
(k 9 29 0x53c658a710314f189083065a9ead89f2042c845a725d8a2962312368325855452b16b4dc4c85458536c2b6228b911e46c7b96a26e58453cf723632ca280bb594639452de674e29552d26855b4acbd89f5ac4c9522a2538214a92b61d44e8b91922dcb991b31e34c725512723dce08cb51c9fa7605aab6a7ab223619281a921374eccf040d4925673a662920d75243f8b11824fc5caaa5944f88f30e2925f9851ce224538c71ee0ad9512eeaa9855244789b10249cc190328a206539692ec14e5d89b28a6b4998cf1ae2fc9fa8630e50d3b0c715534a36ca2a926c49c85da6e4fcd30c3a928da5e16b40c9995105496a40c479b646c28e4d91b15a7392b65423610e5a84529a4dc659335242e8d310658cd187d14261ca98930bb07b274b505a4bc4f85085d6b42854d09d10a285a55243a856cc59a31a658cd4a9eb281dcb5654678409491ad53c5959508a292cd92f13635d331621b4db14e4ed2916b1760aab427b87d27e2e4b78991392d6a696328a1995ad514acba85ab2a116678c48db1325d45a93b2a64fce29b91526b4a6a9e51c5393325256523)
(br 155
(br 104
(k 9 28 0x25e25e65463aa65d8d556cb7963352585592f64fca183da061429587b94e1b63dd3923652454cb384c96231c5c8a7256132699492720649b626c538651a65252f1aa8182a6caa5eacaa22a25f816d6555954ca48d512f1953462bc872b61fd030979a65386155b4e459d1b51c65854cbb2a2c39122d4e69c10f2176b084d54cd6ab20a92d250c6995154c9d15168c54cb687939a7044489d36a50cb0b1e26407715aaa89939a694da9ad14255ca19512caa996210a6486488f6a45a462c5089135227c6995515a2d45baa2c280aa614bb54ca38d51325b5391960611754908199536268cada5e1e44c8690f627c7b96b17e354658b71625393f3cc09b554a49ad2a228464aa650d3302a66daaa9796733c276b48c90aa0ad5945a8f21641c8cb132aa88f17e2e4448b10fa04564d47040aca168658b92a2cf8a9ae6162274555640892ec5690a2fc5c9991626845ab0a177325ad0b58acb322d5672865a45c8a911e3280922fc4cb42324615ad06a1f4455240bb32423c6495234c5f95518eb28b2a862cacc96917252458ac2149224698a88c70d2264264891a624455549214548555492d4ac85a8ca2c45d15516aba85d8aa95233c65943142176a88b116d1624cca18a12d42b2b697e0f72ecb93550b13b1555843492f132614b79490fe1845c8c71a646c9585d9e60bb554678c72ea324b397b08f6145094317e26450d491534ac8d84c89d34c309ee276588b089db6262cbd96b0cf524309772c64bca98ac9b62ee8d9951494ac1aa7b92f196564568b73cc6a5655a4146284bb0b22dc6d87915a2645a854cbb324589550b12e4324c72c629c658aa99e2364ec55d732c67995954535)
(br 153
(k 9 24 0x18119d3021944891b36c5096d159354da80db2c49489d42d59159294ad94f36a19b2a62d485a52724c095513a40d6d664ba82b29f9452aa284bf981206b694328e53d651036841af36cd70ac9776953f16a58c5b96d2b653c32cbdb3a0b54a4a12865542ecd5584172a2a562aa27e949451323242a5592ea51d4d0cf1b63541cd550cb1e45a8519762e45b86d8cb2ea53d4d0b09b6698bba562527b86da8e40814f5ecdb0c09b660d5333235458967584b18b2a7e164ba98b2864adad04acaca1646cbf94d6655101461ad290a9252c99bd1a658d59674509672ead29ad2945a92b0a740c27577050a16a68f709d1721727baaa544302ac9992da5d45c9731ae3dcc795117ea2a922b240cd092b1526b4a88305531532ec36ccf2fe13f584a28d731640cb98d6b6a50c1bca1b32858cca561844c8c09990f22bc608f716250c4c95954565159252ca9a9022a8ace86b9aa1b65b885951292a38da103564698409b62645f8acb3a2caea8aa9652fe68cda96d2c23dcd79a9604d68c90c905daa66d8b0a7e548584a11b4336d294521629c548f7392a485a8d09295258b09f50c304564db544f3)
(br 167
(k 8 20 0x2a44ec6555136cb191b27e1b64f86da0626aa68544f71965356914d56c2dc7b8a9a6a5dca68bf13e32ccc96d27eac84d50351c9c84780fa6d98b56c4489b54c4c85fa6a5540a936d5351c51d390ac94eb485650354436d3f0bb27cf307ba762a45b82b65487b2ecdb2726b82d65bcbb35a3dcaca6aa487b89316aa99732c662c568af1961526485297e2a656cd713b14633a6bc1f56130a11eed82d5bb5b451cbf08f60d530a318cbb0b517e32c2eca112e5885d82ed85272564b693f2d2a98c935e55cf71351ae379b60fa33a3245f8a12a6185351ee2b4ad8b103e8bf2a4d78cb1af11e204588a529a6d89a8fe56cbb1653046a85f88f2d45253f3cc0ad3cc4f8b128e9a94e10223ca487f14e2fc308d734d29)
(br 90
(k 9 30 0xc713f09d5242a6a4a5249d0b2c6584a184fa6a30a9d92b1294e442d1b0595352fcf302e6c59772ec519752f65bcb18b398e674772aa0d256d6118549c2c640ab20d209b4a5812b233c27cbb1491f49795534c26c791322a419e3ba7233a584c114914629210e94850a6a26d5316146cb793b0cf58cd713b4ac5842ed391d709f34d291e658c54d550991d4a489333a684bf36c2521cc9d9b6264c491b28e42c9c9431e629c6153f1614acb10f31a650cb19530bb02c82caa628c8d8f32e66d93f664c999706da526a4bd9432a56d17340c2c4d493621654d8135a2a614d25e5b4569af15294879a8e252a98a98d20966b87936cab93f28646caa9036141652b03cd855344c9cd3826a4ba91b25640c54a6a1e618ea8b3aca87b81dc498a9102274d198310e6d8632ec31d030bb4ac2a462d2942c3dc6b9460d7274b91621fc4a4c10db2bc27436c519765b86b9aa2761266d856946678978f723c54cbd93f2a2534ba87ba6a1366044a4bb12627cba90361440c949572da624d0a922a2a189d8db4ac4a4a3a7233a56c81ac20a8b098946c439523e97e10c338b10f62642487f08e164328a30b123c4e8b714e6bca18810bb3542c4c12aa2849f9033cc4eca893527e4a4608ad146206858a19491466b9611e62c45b8af10b33c95867a3620628eb59632ae5b4d49bb32e26cad9a309b4bc8d90b3064ac799b6cd86389a9b61ee958d728626a8d93f14740c5ec9590342c9c89f9490a359d291bd87)
(k 9 38 0x7989aab2649492c24e43488511e2846650b1aa60d872f64a4b392b0f33dc9397624c4c8b916213e1462b99628e304bf1352dc678af0bb35ca70cf1b4a984a4608af12e28cad92b29d3f04bc9d96333e264c1a064a457967256c38f71722c49f8cf07932c6f0851492e650cc286bac25a46797b12612e2b25548536a304992ca302a992742c5853f07d4ac17632d492b64fcb192b1bc42d1b0f72b29a8214a71769d82169795109627c5f96b2c624c9d8a3a6a538d71433dc40d610a326a58c439774ac9f8aca922dc67953236c3881a722929498e052426cf72867996325e51d3505f92f3ccc1b0a5ecad8b10cb35c4ec8599e21663842d4959c4ec5f9354ac2ec6795e286534ac9352569f83c88715e324499851624ec9793540c164d4932079ab2c3881a16342a28b115e50c6a92b654a714a5485f8b70d719e21640d4927e2769594e1e6d8853b2a292659750da34c61054a1654ca395526a49c274cf2c64ec799832b6164b28711624e4db)))))
(br 133
(k 9 28 0x24ca71a6518c3044a0635c528f20da5f8368d52c459ca69721622046b95f0dab88818bf2ae54cc916b0a132c328a517e35ca90a702b62c3693f29a1f4419ee0ca1e4a69b624e2c53b06a8f72cab58db35a1543a885053aca3dc5f9921ee2fcd68c92946655514d6a5331552b654cab9990aa2c4b48b2a862d26a8b935a689991aa5c8bf1b6294d09ad2ca6143dc428bf1b6648619431722795f0d31a299832a39b0234c4e85c96f182b6b6e3323c8648b930a448344c91845156329a6a4514c2b1228ab4839c7bb0e9d84493b28a164529650d132456835cc2991514d6b121ae5ad4d17130a5b5950a34cc34cc31b65d8a285acc29912b6a29462c459d431a21925343b8d71ce998aaa7681aa21812664ec51972344cc89d1aa21c21c731625bc3c8db2d42be28cbf9432ae29c5c986224a88752a65142d4a50f70db1c91741745c8ad392284f75143dc9d0514f7115850f76e42154d09d6b4c885c8c714622c4e94a1ee544b51552ee3aad616b3dcd295f34549)
(br 145
(k 8 25 0x5ac5c8d5102a885398e539aa5d8b10bb2e422c6115a1163e86a8a918e5f8354538bf22cb706a98e41822cc726c2e4a18a10fa20da35c49c9813225b4428a92aa2c4cc8d51721452aab0b426881a12ec8b33eb589b106498a9820a722e42e4d129a15cd313b2864fc3c8bf16e4d45796b2d4f70b68a759c6a8b116a7382ecb1146344cb0699622e25356740c5b42ecc91622a4a695b1026243b8c736c19930aa98d53dc6d8490b21723c8c3b1232c8196365436c19d0ea6d49c9463229aaa236c4e4d516a534f7135204549031ce4c8264648b9544544e729aa78124e70f23246389c9b6192818931962fcc3)
(k 9 24 0xb99891a916910213a9caa2324db1575dc938e7151116658a8a0629e6399f0d329c6b8638c909f0639a650c8b0d72a457ad616e5c864b4654c6d856cbb15b2a4a69550b08aa6b8b09a631236cb086d4e54f1392642725d8c91725a42a9a21a22a229a4086d2ca5d8274b9192b88990d136d4506d15e0d329d8b0d120c50d4f1421526b89935458461d892d4f70b10db2dc5382eca728c354329453446b98613a1ae59c4f8c92ec324274324c98b709d2a4525811535556106ba928d85daa259d3318e49cdb1455a4302b384ea769c86991b0f232c6395f2764489c89d18e2658306d0ee1814e4b487736c5a4bf18228a3089c97616e4589c9960e6448a89aa49c548b92c42a2588c90f2524548c717e5386186bc6053330ca32865dca48d71a68182c830d5115240cb139c28a3456b1931266cc812ee28a22cd31a22655332a68c518a728659c6b0408a917e6889916e1dc5a8a727ccb9330a760c4e427cad18754461da90f22a4094579533244c94f16a9d835c9309f344a194f0d120c524d30354a71a25d94f0f23245aa761a22fc5b8af16222c2c4a716a5193315427d9f0bb1532dc5f8d746c2365b93614f2a40ae4ea92192a8815264a661c49d8a51cc4eda90a91e4638b11490a935c990a129228aa8ad20d154ca783990635d3936c324204a715a1525a9a132a4cce73dd35))))))),
(br 129
(br 131
(br 151
(br 156
(k 8 29 0x324325530a730ca78649722d42ce554c1b16306d39691856d42ad990a768429d7331c3245188316a1649d88d13e564c91361f4d08b514e6393f2c6cd84cd5329e29c5cb560c931d8f14f2a2bd870cc738268c689ad28257cb497127e58c588b52da69d4b0d10aa6cca79a131e1ac3a88f35658c618b51627585cd831bc324e714b2a66985ec6889b1bc678b95141ac5054f1454cd470a7ab215657d8b1d631cbc8b50de9e86486198e9581d2264a7aaa18e3599258ca38549ce6a4588b91a69b84ecc72be4fcb19532ce1fc678639372645a84dca709754cd10a73a42a48f0ab34ca28c38a091e34c5189b13e29c7496219e9e85398618e324619712be564b696768c30d4736c0da6395327a514248c79561645489d16251c5a8d30753445c9420eb54c9f9472662c45789d14e5fcd499f2ee26cb895928236c559452ca5a535)
(br 128
(k 9 30 0x7595633c488254489562246d8850af2a41b42e962156a9859256554d10689d62344889f12a15d3709f1b64d8758c21922aca70759a247861cb1192668b393b1f42a48114b53c509330cf26a58cb514119229c5a9ce14126a53caa89f3acb69a1053564478b194e15e738ac91a6549e94516a4e8244d116a26cd504d969324428a152c9d5443e8252e25d4368330ba2845bc1cca719c29c6b0eb1bcab15113a1ac278f60d6c188f06b27c274a306f1541ed4f0a733c6a85399a13a54434859146264a092a08353c4b99f3162045a58919a256b88f52da0ce9e9450861322845d4493ac504732a41bc59c6b14e28436aa08d554460c9f15253c6795e0f628c958418d652ca98544c931e25cab05d18c5a44b1aa146678b88992045e4b28692d2a29a22d25a98e11e54cba98713a51cac9331d630e132a88478f2372ac84c979274a9850aea2ea3a8a298e276c4831d8f595551734d45445554557c2bc555872a664448853935544555591510f24e863aea9e8b48c76a4264554d116a284d493b3122c42653d2d2a08aa82e95631cb288d14126c9a96d324564d51690b4ac6a298913a324af9474acc3)
(br 160
(k 8 25 0xc11aa30c7593712e26c518ab13a2d4508d113e5c436c638679aa304c78419451564dc5089f1d630c36962274106aa9a22baac9322b22ac4e8d118e63c58cdb26e05d2646094513aaa8a12d2bc863846a8a14e4f8cf0db2445a8aa9ce1aa2e952156284d6860952174c68d3162344c58b1ade5a4258e71aa244890952e22441bc8f13a4dc348ea1a22a44d8db1aa5a4354b11422d45653d19d50c305371ce53c2d2689d62aa664a798652d4709929e544b7975199152515710d2224aca6a071344b397329625c9d8439d62143a93b2966897331a4d58b08936c4dc6b13e13636ca91060ab62ca70890ba26460c9b16950c4689d9460d4554a92961d45541ec53112538558a73d4418a1ab214e20ccf31c33c418a594e21cc58b209f14e20cc713528e5594211229c4f9352e221cc107513a6189b8c30c336d6302e98e5ac4e8cf27662c278872c651d4f13739cc9)
(br 168
(k 9 25 0x2e47585098e1d4b892b1223346489d95e39c26e57863956254438b194734c1fccd12218e4f813cc7274244b197f57c2bcc10af18e5182bccd39c2245752b2c65fcb88b961c3ac699470ae52caf8ea1823ac6b0af17234ccf2640af5ac4789b09d2ac759325885782bc7f2c653cc286b28e3acb28e713a4c87d19eaa84dcaa8812fe51c3055d28a23c58963264db0d36143998b11ac287b3244189b14b5bc1ed4f03b25c5547d2b2095372c7a860ae9598e2442ad472c61b65889590e1361ec4b8ab07a5c8958d32bc50c5bc638995549e9451626785e5452b2324e729c0f6639421dcc78950af20cab11e156a38970fa18c3c9630cf2e46989590e0af3244b88f10e254a288932a58ca38de18e6685c9aa1063a85792212b51c9b98f11e1bc519622aa2bcb38c712a1f4508cd0ab2c42bc750af1ac479d628e5c42c97f0fa5543a86499e34ca296311e334db34432413aaa96532a4d5a902353c08c9f09d5146a8d48ea54c275630e70469583aabe29e274b1053a56554ae97918e354a989f30627439c7512b61c5154f16351cd1b1e1922d6344bc96d51425655979554a78eb1aa1d4a987a0c5992aa93d1aaba83a8c9564324a392b2e4c3)
(k 8 27 0x3acb18668ce25c4498708927c2246d9920fe3587d1631d43254f0af39c6184ed551551d42ac3c99218e4f861a6a52c4dd630c936c324e729c29e618a913e59c9d96214e1060ba1e46d8c15e43166388312e4fc31cdb1ce18b50d9928a538a9a9e2de75829cc905d33c33d654cc29cd30c913a2343584eb3233cc309914b5bc998c328a08a558112228a918e5fd991a65d4669c120430c910c90a4490cd0cf29c5189d1d5550b92fe5c4cd9694d45ccd49cd2d223c6a8b91a636cbf9a332a614ae8c351c14e20d6b63c4f9855546157911e4fc61d432ba5eca78b11722f25744fac669c5a49f8a92ba53c608b90de34c1c56357c132c59aa2aa738335551822a4588b92baa985486198b304f516951d3d06494e214b594f34e54c324c32ca2aa4e8b132a244ae8c593313a3a8a98ab27c5c8619aab6826633c6394f554991725745556359c332164204cd0f218254aaa266a196328e3545c8b11f559)))))
(br 154
(br 149
(k 7 24 0x57c9b8c33225c4738754ecd3999043abab096f3a42753d14e2c21a635d3d60451d3316127a26e74b2a266156508a70b54dccd0afac233463a861d25744ed6915d2a2579570e95dc2bceb1771fd8b18514e30cc88619724dc4ea8a26e0e915e618c1112558a89aa274548749721ce3f89e9964ccb10b115e3249b8b518e50c5156115229c284e71aa14665869a7a808d18bbb0631c998871ce1fc53a72182544c39391475154b)
(br 155
(k 7 29 0x19228e2a674863b521ec51cab0bd98e3249f674e09691522c4668a7b0a18e9e853d4758427cd5172156192579d606493e5093f28a61ca78db32c5fc9f8c12a62fe7395f1d6bc85e4508a928a5844a8b127a6654109f5fc9d8e966c58436d4719a504b508f19a2d432d4f34c29cc936cab93d2961e44b8912ba28cad89b10e62c57c7f28e1925dc518873ac4793f15334c264b509353ca28a8a762bc29ce716235501)
(br 161
(k 8 24 0x1eac233c748c951c2e59d3225e46398b1410a7296bc96116223cc78af1d24cc9fa720b136c608a11aa334910db51417952d3953c4e53b0c897964cb593327e18733c8b29e1874e5bf19a4f5590549b62d44e54b1694f47493314753cc5874a8a1d29d8cd8db18e3249d94f0ea4cd5909f6dcd708916227a6a9d65d541324c717d52c5187927e22c5a8d32722ea748bbaca5741166db021b6b085a9ae14657857a8a0ab0e2679624f45e4d50d329e2bc5894b0a322d591594ed01)
(k 9 33 0x449752660cd8b49961964eb06a388b1ce54433d531335f432d735dcbd96b1833ac60ca9b162a6bc85ac4d8c12665cd472a65e4e90c18439d261c678c75dcbc98b334182a09b633e31ea3a8a2eec88b897f1b62a4808d51a635c65a7e19a0cd604ba8c11d6a3abe0fa27c7596b306266c397b1b654c668e90cf16b4fce710e2a6c789fa0227e5046bade1d235c5c96f55cbf95f56454c272c09531163a54723c30c162af8c7182186648589722b24e8669ce2026aa762d21bcdb1592d2584b5aa6051a729d97b19a644b896a65467c7f0bea76ab9410359863a45c8cb2ae3ac6ba661d22bc8710127639c30c6495311eac9712829f86b8a32e6514bb97d13f3a46688f2d257c638db5e42b29f8cd8d7504be95f13f5c4ab9695bd5b0af8fe4fd4b1450eb664748d52727357d192146658c710634c1d29dabe2bec389c8b99d24a8afb5a3064385c99e39c5cda95445bc6a8c708f5f50102757d28a354b5aa29f8a393967c39c32d535e454caf95d6d41751aebe8d533e5155b1964fcc3ac228e204cd032d4760c47865af2194b58d528a31c75a8219627e32c6395f172c38d32e61ae61ab217d126bf95f2e61fc5889fae22d46d48338a276db8dba8233c5cd0164419ea89b132218e539011522d45889dab25c41e4d510e39ca08eb1a632cbc9452dea58bc95d2ca2a4608cf172202a59611391aeac85d1533a4b8874a8a2b26a85c8cf1aa588549390a15147492a3353353c54435d5915939c31ce91516d41aa30cc5a76b48c3aa62d2c096f04f97f2de34cd2b56b0979035c5cab2c390119651d3f0ac9ae3344897f17232d331595053d))))
(k 9 27 0x9d873aa24c8d516234c24c518873046b8cb02755f31c6a98615eb083244e986c78af8fa16139c658d331650c6394e15218e9d96a186ca8a38619d2584698b498e6654509d15d13a27d4530e62c5f55f16a584a194b1a64dc6a8cb18e808748c316256ca2a7207b63cbf862d8330c9b8cd14e6886493b1d21ce9c9011a632d3f0ab1ae5747f2de1424e4668e925628aa58d715913253cc11392d45153716b3243a55d1aa19e0e60be6593a22c9f8a7254ab2c48359ccb11cbc86b0ca2242c95b2bc51ca10992aa27a5098609c89928a5793f51c618730f6688a984495e4e45d0cf0d114e30c4489b162194af24c33c604b3a725a8549592a66085a8c598230c224c890113e284b109d56c9e839a967380af33caa95629c7395b0d12744d946194c90a399666ca28b527a24cad93f4dc27c2c4af3ac39c5a8c11926b84f85895e13d2bccb1994fc618cf355410d485596b1c770433ca92ceac8b50d13ad5514135c2aa54d5939267d5b2fe0a95654f159594325a71552b6ae856467b169e82bcac8eb5546b94f3a427aac9aa2aa35c7485799ea28688b29710aa2faa399e30c5f54f13e9ca76998106354c594527e16c931a2959752ce4dc4b8ab1892245395929e33c588a3a965c88f)))
(br 115
(br 128
(br 100
(k 8 24 0x9da9e2242664e8a935c9f84e936419332ae2a4539892da5a4b295f2ba62c7993f26a958b38e626659851a822564386e4958b32d25641862cc2752b5c44d91a2b22e9a108d5944ac6514f4d5451129784d8af48c2bc498978919462ccc594712626c9d94e102b48b98a335253c499472761acad95d1bc1364cb0629e748274a92ce30874a562829984bca72ba4cd4b4dc19e5994529e4ac274a909b2eca38890b32bc20c598de0619d2508b34d4142959411acc70a909b2ed53)
(k 9 39 0xa9074a9e5743d95109e6b86b10e5e49c9591369a8f31335044d4b32ec2a56f11e27ca387912a176274b50872bc468a893211e029ab258cb533223cb30ee20c4889b26e26abc88d0d22244c9892d221c639aa0c72ed5303c8b33544387f0aa19cb185f1324c4ba95152c5cc438972a22143f8911122724dcb49510aa224c728e18e59caa8bb2bc1766aa9e1532d49d91e1325489d96b09d2a4610bb20c152ba89b8d5274b18791f45653311a978a58d72721264d93b4fc1325a85bcba86d2a24ec499aa18e4c9661322ce2729b9473321b4d510e5789796f5ac2b25a863af2ae849a7e15e4181524e8af10655ca58552a26396b276a79330af29e4583a54f15222c3f97f15e5d83791a9189782d56b05aa8ea781b966638988fa1d29a82d4c752c27a6389916657cb18791124fca88a7a6a1323eb2a0af51c9aaba26a51c8b1394ec99a5629e2722649b12b20c4bcb31126242ec9f2c41762a4498894dcb396b16a2825ac9d15d61c282638f3146564a993e20c1025a8930c726e5844989f296a096616ab189595e16a9993b27e16a458b111e5589a8872825384c4aa8b51e6b989d15113a57c9c96516252cae94f11629ec785ab4e2a2c485a9e6958932ee2bebe84cc95a5eab8979455641dc4da822562754709d28a5653b15916609d53c9b48c296b98b994b48c9dade26a5e4ac95512b48ca08958af2d258c4689129659ac213aa984d87f09d2d45782755f2cc58ab60b51991145096313a0f2bc9452625a49ca9e3069784ed4f25ea389e966276af91e1462ec23cb535cc313b08148c5144bcab18e2ce6a86f12603c96a6aa4627a5649cac227a4c535161262a59661942a409922ccc94723c3b95f1261ecb52724c4978a89465cc578bb27ea7828cb129e1ec5d9061aa4e423ca935ccf))
(br 149
(k 9 26 0xa10671266385d99a0bb30cab1622d415e49a6e0ce3e8a78f229e45821caf1690919266490b2cc30ccd122166458d70ab0b31066389790221c9e976296515890eb19a5885889929e2ecc102bce936aa786127a4d4a58951622ac3a4c10a130c9d0b353cd390b2b64f4ab8a3a7652cb696731c458eb27ed485086499a2ec608ab29c2646497d2ba304c88619d213a328f214f2ccc194b2da29cc49a727a095574c10992c453c4d89d1622847914f35c2bd690813342bc53976316aba6e18e0ae538649322c4264ab0c222c8954420c639520bb59c358af1662843c93535499853c4dcc10ab334305352a45a851ccd2aa544598d59514f5690a71823c860aba16a2bca789f0d74d44f4a10af9163589a8b32a2514790fa6a83e8a929e334c715f28e618638a718653d4b0950b11aab4a0a19a42d3316b26a58c53d552964fc4fd3d08b0a130c58a8a186d08b390629e51c9f98b5741669a98127a5153308b0de4fca88952ba26c558b113d3050b3a56112f09915e669a92762cc608335691524ccae8813122d41f4bb06924cb090b26a28a4f95610230c590af3325f45a41c4af51ca59450a94d45d9512166384d8b520a3042bd6107151c2cd0b0bb4ec4bcb10af18e4189985d986a29d218229c578f20813a4d74c42d64bc988b52ee142a284ea7e55c4d98618620a9d92f53c2844bc9d13e2cc578b52ec30c9a8ab2ae3cc9e92327e4bda31052a41764589313e25e4394b0b531c829c127a6a8284c316b0c7284e92aa10e54861a96166399921860de24c6492331c4ecd505d2ac990a28a91622ac3f9974bcb093d1d24148313b192176829ae0872a44189f1d62ec9e92f0b22c45ac7316a53882a664dd39)
(br 155
(k 9 27 0x23c668a9182a38e92ba598bb1522ba2a4a2b125a459d790da136379731676145cc2f2da0a9504bca9e3a41dd9b32458c9e96d18e2ec5cce968432e53d511522a25ecb9b324080564f8af28e2a4a094e14e2a4bb0bb5a4308b09412762ac5789b30266cb498e3526745057512f1d23345cd4f18551c2848154450425ea897f2d23aaba152a59929a8264c71472ecd505d8932fe27c5094e27a598af13a1765486493613a9d840a96176b48a09aa6b8a382f2a0976614cd97f18e35c57c07753c5889d2be5d86393e26c6a85d9d61426b9815d5611669a87914726435c6089d1d63545994b276605a11475547d1610a3a6a749790d566c4d57f302164304d70aeac65d8a393228eaa8813125a8578b10a711e548b30f228228254c504996645f5d5147544545953820d73a44f8bb4d414e2ec4f9d242ca98b32a2408aa96a2c2e496d09917635d5d15d26a584a88ab2825b5b91552c252ca896d1025d5890790bb2a5793042c429e4c8731566242654132a684348b32bc5a95d26c2ba51c578991821aca58ce189304508ea11e4f9790c11d25a98e988284614514a95e4d898f2963acd19a927a2349896d4bc6a87d0b22c45a882a9e2acbe8a392635d390b3192aaa9e15ecd93d14f51c2f87f11e10b3045992627ab192f1d60a92bc21ca726c29c598de1555e5611472c4bf83254f0de5d862453a82114ca88d1622a4508bb0f22449a859102324cd0991661b4409852da5743c9a126a3e84c8a91666a83323aa825a85484093b53c5a9d20da1672da649452a4be9613463a49e8591621925da720ee2bc4ec578cd3421f55509b284324a914f11e4bc5489d2cc1f56106f2ec28a4ca72152264e90591825a98e918504b098253c408e914f1462ac254cd51c3354527a2c229e60abe1822ed231413542ed391551d23aca594f1ae648608a354d33)
(k 9 34 0x978b3855cd72c65fcb7835d3359cd51863343555b564352ac94e166a896911e1aa4d833d2f53c54435c448b12ce2d6504f319a1665d85d86a9ae998b5ab6555593429d8142b39665589d8b995b5a5b50b7acec485bc5a94f59c669511ae1ae5cc5d9334d4e91631762844595d16230c7999137255caf9692b653c8289331219a74a8a1aa35d0b0449ae5cc8290b3123a53f04ed4f2e61fc5cd6f26a9798e15953d530b3859ca918655c5157935cae8b39353a457caf2de126a0a661aead9631353cc62d7f1594144d88f3125a4a9ac229e35299a962b22b253c1ac6f0c34cd2f09f2ac798a794e54c4994b1ae56c9f9614e453ca29392a6584ad8d72164ed470adab25e4679452a63543a8c70bf906a7829d6762453cc316a09d0b2539792a630ca78d51671ec5a8ad98e69cb5875a5ea0829c4c96a274274c13cc23caa8c30da4d4548b51621641d4cd3a429c31ca2a9e33cbb15b4e42aa418a11aa3cc548e90a88a93553915b0793ccaa89d1522a2749821aa342b98e91426e4c49953024d4a08c72b65b56109d272618a7a8a2824cc4597f15e1464bca79aa5145397659a460a396f26d5b28a304a58bb0fe63c29d612e627c6784d8bb4bc18e75823cc708f2d43c8810af30c458b78c719ea99514ec56cc12d6272a5827cc72ec2ed4508f42c49857861a8a53829c8119eb0a9e1e614e40a7e14f30466a6605d3044595d12a4fc5a8cf1765584ed6726a53c4594b15e33c1d4539611d625c5788b62cbe8932b642c5853f1614cc5a852d0b2764cc9f1422c2618b0a72162a284cd452ec4d85a8c112a0e4749412b24d4858bb0a12a44998e598a394f3725c41e8552fa214ca8751331e44aac2574c49692a2408a3a8a3cc2cd052ae504518af26a1829d8c316115e5a8858e613528e1fd6119e5ac9986d2824ec4d8af4fc509ae988c9))))
(br 107
(br 154
(br 155
(k 7 21 0xa79722025a85d8a313627429e5d95f11e182b292629e57852c9f5843589321ca18690c2204b48af27a4c4b905389361c5195213e52c5796aa38ae93d2566a43e83e87b1d22bc5a92b20a5c8a9165262b4840a029d8ba8a92be4145d4cb5041d25783a86728655cc59010f6538a92d2649790bb13b0fa5495f1d22d49f8748b55742a463ad2152574488c13241126489328225c488bb12a3047488f15227caf36c2eaa385d5512e4d5)
(k 9 28 0x10116f3a45c9866a42a57730a574c089eae220ac584ea023253b332296564f31512b26a8ac95d302664bb97533aaf9390e9514405732c221c17d4ed312be564b08809aa2f2584c2a722964f46a9e6a1852d435941bc6998b36e262a593315e13e28ccc9832d658cae8584a31393a55113950d5f14b1924e4f34acb79d25844395d0b527ca594f2fe05da56414c30fe58d8b12b56c609831e620cba9591b60e957431c4e9b63cc4054f2caa18a785bcc74ec6d9451761fd3113135a50c574db32a21cb995f2c2478a296133c2766389d0e92e44f8bab4e30ea19611832de3cc6d96b316cd882a9e2d2a5a7a2b252cbe8db1925c45649d2729981e64394b13a13a549a94f4d555c12a28d4313329e9e96914f60433d7d2b6101274db2ee4c4618c918e5154119b2be0c329e9587d0a357c4b97310634cb18a73a45a4549a75d431c5dcbaac257c5d569131256cd95d11623c4e8cf1926054309da62274db12b52c53d3926614e18e578b994332469864abe23c6784eca330c50d650e92d4a5a0216153c304b094f50c4993919e545050959691825d5833542d2654dfa6258c66d811aa53c80a7a0a92021b663a864f4c08d5306414d494527252d4151c3a41755bc8f30c598af2d655ccd8a12ee09898674ac233c584ac8af2ee5498b28a1864f4a593b1d254413a82ab21f4b916f1721a55f0b922411e5a89d40453cc906d887102988a11e63245dcac94540474a86202514afaca08b564d50b99aa9c8608db0fa2d4ad8870ea284448539924e46a8c35053f))
(br 149
(k 8 27 0x13e29e57d4f1512e440a76274548b0b6e13aca98915d0b918e2444089b4ec5489d55c1f4b0a8629e4ec8b13b0fec58619615c457d3909b8d353d4513b2d4e90a2ad228eaa95f1464e5670af93e9f82d6af8aaa7633251a722c29b96d13951434d6916157430cbb0c33042ba3a4a7aaa1b45da8e828af87f2d234c548b512a4e4cf8b335a55cc88a70de10e8589f3cc2bea78611465a4d199514e5744154516d544548b552c0ae16355cb089d2daaf8a31513ccc32ce1d25848b0e95c45385aa6e4fc9ca7a05c8a92cebe8da65451885ae652c1b753ce927a51c5c94b61c4ecf32ae172ae97105cb42538c116a988af96917232457ca31055744f55113b64454845822c4eafa62cb79454ece914f59c51d3f0a315f4f4f30e92d4af0a78b527a6cd0b12a5acbe89f27e2bc6493914652d33)
(br 152
(br 163
(k 8 23 0xaca76204b48b914153c930a62bc3c881046a82608a093e1746784dc6395728a28c67a825d85db4213e5c9521410f25496a1521469b8c165461ca796112a458275412d62bc6987928a28a678e91424e45ca7e159504508ac95e2d4408791726e49c8e94cc10e27ca905da824e8610b231cb4863b122de3c945272565710e92d22849c97334e16f4edc13324cc5c96128a6186389f2c63a4658d32a2514b48b91753054f10a50422ca90d325cd094519f5ac26cc70c732ca70a71963f84e8b929e514c31590409432d6be87f0de1142e8751365c48327a5a831c6f0a791e5a8c35bc5642826395218231cb536c52ca79671d21d2378a112a1fc658c34cc10e10253aea30cd083fa664f43045d13d2d42d4db1425da1613f2e413a6084f2eea784cd5930c61da114b5146d84e95e1fc2bc60996798274c3176266548549723cc31ccb1b4102608952b25a466423c572e4a79410da28505)
(k 9 29 0x9501b53f2ae3c93a2ed050a2124308690b25745a89b97622cb194b13e4fc4a91e26c4f56f2d228c1a8cb1432bc3f8b519e20ca9034ac2799450274cb2964f4598b52a42a4cf1869982aa4e9752a44dc932a21fc5794b2725fcd39712d653cc7169284408b91690cf0cf13e3b8148bb0b91d26194153c19e3b8d62dea184f98e1d2bb8a099b2fe52cc79892eeb38a79460812744ccb91263d5af5f463c4509d36c30d3d08d2d2ab81265989513620d7d09f68c3585d57d3a411a4e8a12de2a46f2da2fad78be99e1d213aac99b3422d5430a08b91a35dc54a9e26c7999b342625672fe2829e8ae88a36d7b060cc717d30d4f16a5fcb78d315d6fc6957717759cd783b95e66c2284fb4218ec4830d4f16a142be9af31259d4114b5eda716f17d12a52cd788312e1e54f09d4fc2d5412d22847506b4e9142a79571160a79d24a982504b48b9176828b48749692ba2e54f2ce414126548b526cd08db4dc26eb48609d22ea762de5a4ae9552fe52ca88f51b713b5d4bf9992c20c15d4ca93d2f25a452d612c632c5a84eade5484e854ac259c5d8cb332aca9e26e56479a662fe59cd094251434cba8c119eb58a28585590c2be9692f2284174b0ad633c5a86654f5bc3049e8732c2a08c750c5f42a4aca9630cd08d38cf4cc5ad6f0d62c28284cd4f17b0a658435afa5bd731591145642f18d4ec4ec770da4f4b9175155564638b51425c406f3a57d31231c9985d4ecd08db5dd0b))
(k 8 27 0x13a09d15e299b66484e95d304324ba94e18226c9314262c1b69b976152ab94b0a9255411662d4404c319e53c28c649454ec2862a49d35a5755919926e51cd513713b2a53d0cf27a26e6d9812ba30c53cc113d28a55c6aab213a64a161452c251cb297f2d650d551422ec29e798a94044f4d513b55c9b844b02408bc842d592729e9720e0999584ab95d0cb27aa785caf230c648c12fe2d4d6a16748a38c993d1365fc678bb2e6a294b1475842755b13b53c51da91451cc50557065a8abc8ab9473544f4e927242d71))))
(br 103
(br 128
(k 9 29 0x14f14f31cba99d2ba5146585a88f296a198b17630ea996b3065dc25ccb53c2bcc70b0865ae6a1a8e296c2a6a2c2d485493f55cc496913102ed3135264cab91e3554f4ec31c299451022ac7a8d20a929cc9161262598a7aaa1594d46d9852fa5a418e9a95752c50d4728a2acaa93b2ce3d5391a22a64d4658b31dc276a79451434d4a998927e4e53d14718731628c538ac96634c194cd16a67c5d85f0832bc51d3b59c152b795126a52caea9e30c264811471862d4428952d65fc2985f0ca20cbc8730ee1e44c94f13f29d730658b159c59d4f1766a82a48f0cb162b386da8e1944c87321c23cb094755c2824e49f9872ae2544c91ea985654f31c2ccc948c2b25e45586b2fe2a431c4b91e324c29571b64fd351435cc9e96d2aa5dc2cd67059a463b89c93f2ee9dabe0b527e58c23d9950c58c668a92ac29d452a210615caf1770a92bc5a98e0f22bc51841af26a841976296344668c708f2a423d231531aa4083c96a2bc2bd3b28ea785d8c716a54c6a8af3464ecc30c70a753c4f9531aa2c45a8bb1dc2766896913e2344a8b108f2a429c1ec5598e4ec5da7a2e6ab86390e096204aca8611e298638ee18e2ed7f099152a2833468a8a3c863a6a11e234544a18c72964c8d1354b30a904fa86638770f21c43f85592e20ca785791a214a98bb3252f)
(br 122
(k 8 25 0x27e2654f2862aa9d95728a31d312c211ea98b8a822164eca995958c275671311692b22aca88c74ed471222ec51c5a8c72ae11e9f8913123445916313151c490b18f265850c2d458a9e4ccd493f102234bc89d4c4c48cb1a453d3905849d0d2624558b55544882755951c5d8619474e45655748c56451c2c54f48c4386b2d2544a19721552bca79922b228e5854f286286a09892725a4a8abe09c8c72cd5512251c2e659a8a25462c590db14753c8f2ba31618e649a11b651c53d455442344c9332ba344a389f0ee274388830eacd833b6a0d1514344b92a29e8b383254b53c6db4e28a2883989d1622d42893d14529636cd68b50a29ca82159275311592aa3e88584e94715e48c588b916ab3ade1660b319c9913e23c6495654c5543e8d116a52cc68c6aca6b4ca86492216a4f94126258cbb94750d2f)
(br 100
(k 0 0 0x0)
(br 152
(k 9 30 0x1670a0a8e23cbf93532e55c2989f29c564a082a49985595e3382993e1e4bf93510e30c9ea8e5a49c996282418b9aa62b24e58b176282478792d64cc5a881132274ac8b90a617c3282754117222ca88792b241a8e15c10e4187325c2ac5c9510d6638b49753165bca8a7a28ebb8a38a090e4f4829ad3166fca8875043a8e26a5cade59c2e59b1475fc51c9d29c346b49672fe54ca296f2e6282bd85f31652c5a4cb2baab8bfaf214e4cd3916b2cd4309eaaa54c588b9152344b594342c29c578c305c9412cc6d94b2864d44b843a8e2ce5785c8db28ea28aa9592c6a884c8b917c1ac3d9351b6639062861321f4a38db59c5489616f5cc4e8b927c2ccac88d1524d436d47186d486886d93a2f2a19691462bc274688a31862d4c71d42cc12c41b16344479a70d151458cdb29651d391472d2a984389716711e689410d12ee639390ee30cbb4bc0ba599412ee25c174a735a1d49a95d2a252c5d42ed672babe89f1435bca9a760835a4aa92f0bb50c276aa8599022c45483e8592ec1e4b513b09d590a90fa9c84e9162b22c4ca89f28a63c2757d2c22584e53b2d62ec5d081040a763d99529cb181eca9ad65f4459594140969d8a72ae584a29772a62762e9432e658d3f09d94e514a99434cc27650cb5afa2ee5d9a733258cb0945266378a596727654c5152f2c62a459c97b0e10e23cbb0de18b2ec688952de5144e8a708215c998a3132a18565615fc2cda72ee858334518830ba9d88712e14e999a70c75dcb195313b1765dd4324c2ecbe94b12f58cd484ea7e2fa5c8a593f0ee458bea769a8664992864ec30863ad22ec23d532c212625e5d899316254578b312e5484d52f0dea2a8214e50c20d2f13b25eb589daee2faa08a193954cd3841ade2d6b094513b4cd4708587d11629c82ab2286378275412ee5449c93351c29caf082a66344a28ae52c2c45d17509d50d3532d4f)
(k 9 30 0x1632e261c5c5391675fc5da4626ad48b89526240ab0a716a5c53962cbd8db10630d230b942c5d95328a14f2a46a8bb20a6597356453c4fcaaace9989c88f25c2ec4fd3550c246ac9334ec50ca898e2b21765644f952a085fd592d6724cd98d29659cc49a9276554bc939282ab818eacace176a78659aa1c4688b9276514a193951c28654cb394514f1aa27caf2aeac853945544d48aa98e2c6a382bd432ac588b19512ec106a89c926659ca38c31512ec689b12e401526457cb926aa894775415e2e4a70ee36c558c314327c5d8aa853aa2638aa93555c2ed470c42866d8ab1761dc3c80915e5d4a931204ca8a744a71592ed3916d05d28aac89c82bd592c631d930af17c565b30ab68458c5585a96362c578bb1a2b38dcadab98aca9e07227cb9167372574ea96f5444e457458d732a230c669565145d94f48c2d69c8bb13e1741755715231cd50d508253c559750e234459cb91710f2244688a9264811710bb53c63a6a2f22aa13ea28c7565432cc58c5493929e34a5e32e5ac998af10e114ae8d12cc5a88f28a5e46aace30c4b9470d254ca0823c5990b29ca08505a9312b38ac9474e44b9963525653517227c5d89c9062aaab981286b08286132598ce2c6688a314f2d4176598b92bc59d6f0cd1522d4578b91025385394134c272b895d1a2a28b79390ea354859471e43557506986259c5daa29796119652d69)))))
(br 99
(br 151
(br 149
(k 9 27 0x15714f52c2aa57cd58bb296748c32ae2aa4dc69b0e59c9d880a7a1322b86996a344a78a75a47a96d1822f6ca9852e4c894b336246c18f52be16d6a5a10ba306379ad2e224657d350c2a9e187306b28b2abe66cb797f342cc85194f52c08d3726a6485c82e8993249a9d60961ec324c3050b2ab689526ab48648aab529d869d3b624664b7ad61661366189f1560ee26cbb2d66244c9b50d620cb79d20ae26e1fc4694b324748891061d41a26490e2bcca8b895f48c21c91a9e2da3d44ed691023a4ab14f5ac10e75a6ac5aa214f2765ac468611aab48b92a22ec548a89551422a4c48d33446549d186a28a79012761f4404671a25b4356b4a8a0fa698748921845c8c11c41a6304a295d15eaa9672e62deab89d1b92ae2bc4e9a9392d08d0b320ce748b79690ec30c5a8a23ac808b58fa32aa18b5aa21a65154f09ead65494b16b32a0bb932aa97f27a67c3596d36e2ee368871d620c2b8af5bcd78a8b4e0d30bb8af156cc9bb345691d65556715130ea78b48b5ae66bca588d51459c6354f34252cb68e2a385085a4a3b0e142a88fa3345a8c115e27452d711572a4575cf14b53ca28a8b6a9aa6213a37e19c5b4988b50de5141b94e53c5727630cd189ab5213a2ec36ad609d344711351a308c3885716a2aaa78a8a6e26aa284d8b548d8305094e2e43d068aaa4ec9e8a8b160a755523165514618b513753c66d352bc0bfb32b593711a27ca734d39)
(br 155
(br 83
(k 8 33 0x6497f286a8a86a0942694919a15dc6159914140450cdb09965427c3d8b32e4b98c4a7a151324431414d4345450b91924e9db13b099545b32da0ab3458b13b2ea5484ed752bacf8328770a64ecb99852ba4d56915127a7485fca396f0fa1fc4687b0de2743aaee4d4808f54c45457906d8ce9c84ec6724636cd310b0a39b619a4a8bb2764e4318b90db224428a2a4634cae8d111a324670c92742746494613e0d6648aaaee13136d3927600c1385d1ec34c810431925cc3d84117634c7f09919225c3187717651c9a89f07b50c9886b0fa2145c8b51021e9362020ab224c91512049c8d31726542e49f1522d47309b13e2a43a8ae9922e4615791d26083d85dcaeaa22d4548a2a022ce4f5412da6d8f51432ba988aaa7228419d3b1731acaf13919227c4ecbb32a13e318d30c926c5792328e62d4f)
(k 9 29 0x61344c921c9d1d22244088d09d284325510aa34c234590b328c48c750d157428cb90448c91512049b1aa1d42987b1565d86893b1bc51cc1050992136548b91a63040c2a393a22474939202a78a389d11228c4a88d10e4ecaf0a936c4f82348913a06719a28cbf93b1024d8bb2a42c8a094f06d51d3913557c42cdb0aa136698a3982282ae8b91d23e82243344a8811b62242049f1925583f95228c42cb92722cc9b07d30422453cb32163a84693a4c84d4ab13242c0fc5c8a915e28c42cab04daa23f8f505e64837a9e2023e837a62136bf84ec993424049893e0ab1fca5a7236c4705dc6d2aa5d4c59511d657c579450de4ec9e8f55046b13913626a4f837a023045d96a2822046a8cd1362aab485caba28e5086112a2aa34c4a9a2264073265552cc3425d8b94e42e4a387b166504a2a6a13a6d85da0204e93ea097f0fe2cc9c83788d28626c809790a65d84d8a3246688379822826a84e89aa9e3349d8591ec19c8110113a3ac9d932548689472bc48c378af2d48f05154127a345471ea54c9d96d3162cc2ba918919a2aa9a10d1a8e15eb99c50b29884c89d36c0875455d2e42ec548b30f62bc3fa9e28e7483ad4726a276aa9535fc1821fc6a8ab1722a5232e6594d093126a5a4bfaf2044932165a91525b45d8b3136166146858409762e4308a9041274a99a21acb98609ea2ca545450b30d69a84387b53c264e90c596d42ca98fe6485ed511755a4515790a94c47a9530648de21d4f17309b48c7f4042bc6ec8709918ca98dfb162a27587b07f53c62d8734236c35a720ea4e41bd010b25741e96909d1d22846687f1724ecaf2d477))
(br 161
(k 8 26 0x13a1692f6538aaaa254caf9ad32a4d4c68a9a629e85395d26a2d25657528a54c29d552be344a88b52ecb285386f1b64d453d995045542c995282634e19b508162c1ed992ca1749a8d51322acb30bd93eb785d8af31e5ec448a73426744e8c10715a4ac96d1726d5312fe68466485ae66e4cd9871aa54d7526a594c28acaba554a8a8e324224a09792b24c43e8a916a53cf50a39322d2284a88ab11a5fc2b2575734f45dcbb2962a2c58bf9514ec2ec4fa9e53826d512be634698c11f45a45d94b1825a85989e94e26a5da6274820c5d98b2dab986892e1455cc57a9e28a53c5da6a15e6d93d0b3ade7a8324ab0cd2a45953516a2bc5d93632a061274c9af24f4a99652d2cf85a5651d2554d08b526a408b485a4d12a64d4c91d21d2ca8aa1761545a8a71021a2b48af23c0af5e54f2a2988a89690a73246695326a2d44cab202f20c748992b21b65385395e2de5a84dafe32aa788f51d01)
(k 9 25 0x9b09d1475dcc39b609e8864190b2ee9d841a8227a9c83aaf211a204f508f15e3d85ccaf4042343d4db32413c648e616b4c5050f50a951c3d5391d2404bc8c917545276304e196530e5d4a88325452762a29c9755acae9571451cc508a2956192d38579a71ac55455ade262bd90b28e3782d69e8852baac857a8e324bb9792ae9184049b0ae14e13a808cd09d1d4c30de202398808aa0ce514c913d3041ecd316b2bc0b5132355395ac758b5956574b783fab226c55480a460af1eca70e914e1acae87b1364089ca760f62ac808eb1d2344c959c2bc67cab16f4ec324eb2fe12c439062ea13159c4389b296654b692313d5647542cb309b0b49410f64e4258372f23ac6a9454f4102989a21924389894557421d0159c6184096a54cbb13e2d61742765396b1d65443ad3d4e4d58810a727c2ba3a93614529c9d94b13621c4f9060c3564379452a6282ba8acb2a186514274274b4897204334508aa30c4f9b718710d9904194ed78cc936544a9a621662d55f2ec2e657cbb28a5ac759572962cc9ca6a2b22ed231923061360fa5495118f284378cd0a1324bb05d1523244c89d3ac3d823ceb2bc274b50870f64183fa965ac2aa26d990c627c0fec586f11e0744f87b30cd385d89b19a174b2a8a13e4283d95e53a0214e1511fc2b87b52c1ec830ee54c29d3b3d40bb5cd75272272d395d1aa514275530493042ed510a734c2a4a2953404578eb14548cb58f551d4f))))
(br 163
(br 149
(k 8 25 0x5f4b095d057a8a55c6a87f37634d612fe1a55853d2ae56c725651aa9a94f5a409f5a49daba5144c9893029b8b493d32a5b4cc9893066055f13128c2842854548c4c42bd615544f4684e92aa574c10cb27a2627493a27610e618608de0a33245cb0637646828cc366cc48668832ae50caa9311a76ec438c1264224d51555ac53caf88315e918d114ea885489895d13a604a29373a453d5f16150c669651aa624b493d404544b493119655468a962ba4ecbb96928a4c4b29432fe5ac48d4f59c2ac344d31462ec4195f3361a23f8b78932ba584538b0b3657868a6e1d22a4c10a71324e8b0981594648d54142d2d08d0ade28c4c882aaa20adb8c1112334a88c913d57d0b)
(k 9 36 0x2b69884f9871a23244b93666cb28d528a52cae8ad8b484d854ad23ad751612ac2a5c90996e4555a9504a58a79d237ebf9a114f2e4a98b507f13217c2e64d93e1bc4f56f09f3a40da5d8a91d2152339452024784da963ac2ec2ed4f13629c5489d1aa658658cd93e29caf17f11e2ecb996a09b27c538b52ad3513113127d3b0a89d25044d99219a5d5894dc101196548993763a49d860aba325370cea6ec39a732655c276c388d28a564aa9a35fcb587f36c0a75046d93b16a9b8bb2025fcb594f59c5bca795920c53c53d372d65048093d4e44c415e5d53114f13138a634a91321b675b3256cdc889504ab9bb17266c6a81a5372fe2d4988751762746095720263d612b62ea68a825cc32d4f1696ec29cb9372bb880aca1725a58119d0af36cc9169614192baaba30250498a7a5b42d298a76554a889a98f13567d3904e8755045593d1d22e49c98d3425b4a8ace33227a5cca7952204bfab2a1812ea78af2d6988ab34634ccd9551921aca598616119311eaea6e61c2a4cb27667cad865a7226e5a8c3ae230c09b0ea578bb4dcd385499626e75883272142b085bd6151415651992a089d88f33e3e82b6b391e30d5915b14632ce90c91722648293d14156c658bb9d24ec419671865c45755953c4dc53d4115b2963a45a9bb5dc53d5315610e658a0a720fa6a8ad9868095748c202a095b2463ac9e96d09ea6a3a54f2aa30c544c49714ec4ed39296564b3abe0b24ec4f8db0fe1d4a893915e654f519f03453732e13ea1b3e3acb99770ee26c17b5d46d8d327c478479a22a2b5afe13e23cb92b611e61a620cb19c4dc8f17127cb58f51722d4ae8770c15dc7593b1862256f2be3250b))
(k 9 26 0x2a62043795f3425946493d1d22bca785d94f4c5552ca624648d98c9342b48d114f60c5a8c18d659c2e8c4864a9e668be89f52c5453d15d514625414ec63c27cc78e930a4f4a2868aa29d953302574b295f19282868af22164ac748892beb08858a0aaa6d828c579528084c86d99252c7589b1524f4505450db1d4304e91721515fc759932ae63cca98127a354a0ad20b7aba5fd514ec27d4f17f2bab084fa6214f2ec264c954c1dc1bca72ae5fc3f89f2964f45cd8711e63c23c9e8e91563258329e574508d50bb152a98b340436c3d89d10e2645494f1564ec1d9410de1d28096a19d15670cc1aa227cbba569a898a7207f544166c799257c6aaa257851af654cba8afaae32c2ec6f28a1329e8a9068976478e90829922e4b996153c6bca797d2a60fe5f49d94f2a61f4cfaaa1bc2355f15323c324db196254ab84ca7a5155d19b4d406f60d6f29e15e8299f0b3aa2af8b099a2c274a560ea5a853d9905bc3f28cba99255c3f8aa99a1a24a83b8de31228c4aa7a15e658d49b658453cbb504052c18a2b1e5f45cd510675845457b0af54c29d050a35dc1bc931532ec264578fe0caab856cd12c24acb98bb0fe23464d7757c69a7215e0f65199f18f1d6478aea9e29ea98bb8db2deb989a98b204146bb8af26c0f6578c495b23c3f19f3029c868c8f0ee14e5792b1bc1dc56ca9b025e495abe087264b30a716a36cc39352822ec5495355c12626c47946224d540523)))
(br 117
(k 8 30 0xa7815c7712e2ac2ac4e9d250c549322ccc90a94f4588ac8aca865a83a811c891dcdb05996a4784c94f4ac98815c0d58b2861bc9c88e6493b4dc50c4314720c26c5f2fe60c3247f06493a95826c5753c2ad3d055962508298b21329882e85910e50c958b11065d82b96a27a54c3246f1ac2649c89ea821dcd50b51924ac2f9311944dc4dcd512210e3296615326214cbb2fe68cc587714620c4d9bf3563543189908653cc196f0d61fc5988723cd10648ab2aa50c3caa23cc5088f17628e5888d1061566a8b313e2d498858a7a5ac749592e44f45645150150c599772de54c3ba661aa23cc3)
(k 9 29 0xa18d515608708719c9b9a263c6a86a9372d45452329e234538588ba1372a250a6a1a23aa5617c6688f0d12865acac8d516214c959761763d83da760b12741d87319a234a784e97625c2b87b1aa2ac2f8de26e1a24c43789d0e21a4748791063544693926a2d52b0ea564a78a72762ec9b0bb0831762ac4ea8e4f89e8a28cd29c2f88d13e1bc558410a627a4d87705da623284c9823242de478a088f0bb1225449d0ea11c58987246538a29328089195f2aa2444c8772a62745584797626c298a29923058b0a92867486889d3d4274b50e628210c4d831833147162558589311323a8648f60ec50c4c4b165c2c53b0be06a5d8590ca6884d99a0ae2ec6f06f1cc344d30988ea5a85d8ae144a193b2c45049d0bb2242ed790660ec2ec530575bc398a30bb1222a4429560793455d11a132698a38c668c8f0bb0593241d42ecc3ace14cda91a08d324a30c91461124e9a21764786482a18c5cc970a92143449112a18b324990bb34c11e50c51a8e514b10b1192ae89c96a53805922453ace11254c97176648648de14c5a8d30c62c4478951ac11e3a8790992c42b8b5152132648651d22ecc14dcdb0558558bb8872847713129c48c73192192c781a63194e4e8509aa9589d91e0bb23c972a66184eca70ea30c4886993a23c5d89f1672764b8a1b4e1763d8b393602a3b9372cc50c274a189b156a298b2a63545c8b329e9984ad452822d4bb8cd306404398d51622242587f13a14e4d4d32661735149e8d52ec4f4648c31ea60cb992e0765bc8f0698bb59c9985d94e4d84acb91524cc4e8b5376a389c8a9132334238530ee13a648c10e66d84b94754c4ac5a88311236c5d88f2acf3)))))))
(br 123
(br 149
(br 104
(br 128
(k 7 26 0x3a9663352f2a2578d52b61a43594f2ba1514bd652c26045fc36c3595e56ca798f5f42fa37ace2fc4d44996e52ca98598c73d43e85d82bc6b59c4089308e29cc58578bb36c2c8cd1522baa98c0a6e1763e8b50931aa5ba762724ec5f95d26e5443e8b72c2428348851ea24c9f8b528e31c5f86b1666982fc851891aa31e598872ae5fc5b9472bc4e4a18855dc28e579262764e46b0d55cc3e8bba7e2ba274b10b354c276548d231e978b895d3d523)
(br 156
(k 8 23 0x9f0af1aa7596b09326c2bca313a13a15ea28bb36c354b709f34c5bc67ceb31c36d3f01496612c2e93b0b718c284eb2e627c2ec518de0ba3ac5990631e2aa8396b1762c44d8831426986a85d24426e599710af2745d8b12764c45b9b697b122a46695710a284498b912f2ec2646f1a625e5bcb71455c45157f0264b316e5786b0af27424545172a98a981f8f628a9798e2d69f82a96218e55c498b928a2a6be89516e5f8c58adace50cd548c0933547aae25b54f0598db2eeb986b27e515610c72c20c7b3eb086c59f514ab8498c22aebfafa2aeb48b4b822feb28b0b5252d35)
(k 9 29 0x75883224af1460eb22440b0e0a4248a90f2b483f9a613e9b8bf29e0c0aa6142a3ad236ca793755c2a4b333a415353325541f4b90af62454c850bf18127a63cb785ca8a50c5995e15ed48aab3a52c9f8a12ae4d5230b909317eaa97f29e13e5093f42c216aa8aa976334488750e22dc5a8d51621ec4f9351b62aa50aca2a61ac3e85f82fca185f96636caf16e55d23264bf8c4a7e1fc2249f05995e654a129e29e27a51c935a42cc55c2bcd5284214c74bc34c624c710a2046d9a912218eaa8590b11e43e86396e2d42bc4c9aa3125d8174a2ad2a9a7605a53b0de4c8bb0b22145f94b2e62c45a95567461d370b3244b683ab225856512f18e2c45a8af3d44dc2bd2315734221cb2a8663c4f8b71434bc7a89190b2cc3d458afa1435f4538b74ec42cad8b713e1fc58945042936978af246225550b730e42d672e458455c8928e4ec9ea6a2462ec9f87f1d61662641247594248ca2a5e194488a785724c1127593e1663983f89f36c4bd370c741c4fc6d85c8de1fd0b0c717642c3a94e13215e519471721bcbe8a708533ab289f16e5f83284f91226535325511690ca6245089b3422148287310231c29ea9a166bc2bc6d8c728628d471a62fca58508b116a12f285691aa2ee2cc930a92145389789f176578499452fd7310b09653c2fc57a8e27c338871514bc5b9720d52a418e3552f5a4378b90e650c4997706d90624d4717eab88589f0a30991eca895717224c9f92f31c58cdd9472bc0f6be98b27e69cb789963c106698a92dc0ba42c8315ea9820d5336d3b0a998f0932ec6d97f0fe152978a29421b6cd89d946146598bf03b1b6154588691022845b8f2b484f9a66745a54b4d531)))
(br 167
(br 69
(k 9 25 0x578a197631c5b8b48fa2fc324d71291a65989493b42c2dcb9129514aa83cc6b8a317694863a7634cbb90b17d3544ecb912954c16673a8a276b880da64b3a55cc98d52fa2dcb89615a4324b0a862a68085caaaae8b396109d9262cc5795317e34d690b4a52e28668f52ba378b715e644cb98327e54485a76272b38cea8a12660c598d52a6c78c995356c10a73ac2be84fc4e95d4ed710bf0b74ed571571e651416673aba9a85c89d5553106b9e65c44189905caca69a960bb1a6c58539ce5546a8324a728619c758a34ec2cc571320ae858739060be638738de0fe1b415c4f35c4a47993b10e39d5320458439c98857afe5845fb0e2e4519431ae42c69821d5128639c39cf316e2fc336949ae59c1ce5097f1aea285caaa2b698898a4e1514a5610b2b323250b1522d6b88ae9836a57d0eb07f34c7a8579ce08e6490b1761f4638b89260bb4ec570f50c739cc096554c34c57bae216a187397e0b29e6579ae38aaaad2a3816c738bf54c6a97728e4ec318d714620c4d94303f0be6990b2ae59505)
(k 9 33 0xa11ea5bc498b78fa2fd0b2722bc5f45a9e610662cc90f326475c6ba6a0995f4b715d102a585785b9a61dc7a9354bc16b20498a162e2978b72ba1f49caaa2aa264649ce1a616e274b38b39ce18257a5216a274b309315c4682b962252508588b22d23495526e18b34c5995715e7489a8fa065664a99ad09329ca287511a1f4aa85aa6a224cd058a52ae83a43c93a3345fae216e13b29cd31533accc8850f31dc3a4e70d31bc7a90218218242c2cd692049a85726420462c9d0ae6b84e8668ca9c92a172334608c91a6828d551cab8e92865ac519652aa62c8596f1663cc3085396e1469d8584d52d4668bf0bf2165c94b1994bc5555313536e9b89a96526e3e829c518b34c4b892f2a65ac5b8b90d73a4a595717e4dc7a9b90bf5956919214b35c14658c599655a4a19832d654cbe85a8ae1f49b86ba96304bb0812dc67c649d617639c52cc11aeb08b2a6a31eb685a8d757416939c7a8c92ed470ab96614e7394b1262c46a8539d628c2ccb719d5945a8cd1651f4f30739574c49a8c916e5fa521aa8284ea020bb1ae2cc64b3e2e45f89a8a31922fc9d8571bca5937137414a9a720e73046a8c92024c9521064e4948a996b26a4dcbe8c911a5989793225e3b86f0e4a8e0fea99261264d4eb1530834bc8509cb0282834c9785f20c2b89b4ec4d4649433665ad570648de154518b71ec224378b739c1f4a18379264e4a28b4a5e2d2aa971013c2a54724c6496b11a56d9325e3b94b09326c1f439c6f0be24c9c89d28a4d4bf83ea9654c9bb062ca2765f44390662c4d9461ce5997606d274508951822a4c089b19255c3f8871666b84d5471ce13539c7b2ae5f84d46f28e26c2cc3792617ea18a33665ac5b95e0f64bcca869aee5ac598bf29cc7))
(br 181
(br 83
(k 9 20 0x2c21169d9735745849515d4dc58d6912f6644f49196f0fe4dcb4b020af5847a95738a3aa4693b51450caa93b1e6be8bf93f25e276b49811e64dd6510b2d22deaea0a28a605850aeafe27cb79521920c9176578992cab486a9ce2ca548b1a762c697a6a2760913242ac99162c585b4b98a1544b30c959c6b89daaa2a25b4aa9851e6625451aa27434991152b88b32b69784596534c9d85d95e1920de2bc5098e50ca907b2ae2bc4e92a0d331c930a130e5cc3f93f1922e4499ae0ba5b8919735842cc2ccaf39c4bcab12f15e1569d9572a25141e8c916250cdb0af2862646d58b4d42dcf30db27d39063aae5441ad452ce5f4b08d4a6a1667386395d07a39c5b89d48c2ac8b0c712f514b099a18e2aec59aa2ca4fc4fd3b34c246638db13a2a44fa8649c2ac4e8d53cd0113f1072a25089fb522e6b3963097aba5bcc796355c5c8449520815149b9cd2c64e4a8ad24d4116aeb0a2a2c88ae869916be84fcd315e9189fac215e62c8396f1a610a6d96350c48c152578de2dc4f87f3cd29)
(br 90
(k 8 25 0x1351635947a923276644b78748de18b4d5810b226a4c9891724bcab93f13b5c41729185ca164bc9d9630952ac2864c9aa1aa9a83ccb91e41724c9021714ed6916d2765cd0717d3d55139ca396f2fa50c3d8b113e594978f327618e2053513a1329b879171354b083cad22a2668bb4041761bd692c24fca90b4a6a156a89b62862de4f9612da5dcc79732fe4dcb386daa61b6db87f09f55cc58a18b0a8e5442c8b91d2284b38b31634dc255572bc28e7990b2ca2ec698b32c654cab96d2e6ae8379730d326cd28bfb226dc34d8b1662c65586b94666c9ba7e15d5cc615692a2978578c748d290b2ad21a697971102172a88a8afa1ce3cc158b717634c9f16136d55)
(k 9 30 0x9b96f24e3cc468a32b624ca394327e2a65b88513f354234b92fe2a6b2894b0225236cd08890f22144a8b727c2acb9a0e2525489a8ab3a4698b198154473882aaa3d48085c81299250c3588709a98e4d8b48638ee598639aa2444e82e9232c42e4c11230d35a4828692dc54491926166798a917336c18e324298d535e2dcc794320e1ac6dad22e49185f09f3cc9f8a94ec2a42dc58891544609ce3d42ac324b697d0e916e55aa23345c97330a4149b89d1e624c548d515139caf0c2ae21d49e84909d9422cc3e9430c72bc738649e62c4698e20da5c8799735945489796d6a45fca98b95f41ac6992312f56ca28db2a23cd891654d436c4a8a12fa30a598a9352515050c7355391730af48c2de918e760439d3728e1714bcdb09b2dc2253b1e626a26a639a62442ca9789f16e3cc9d8db4e427256cc72a45149c9aa2c5012641ce5d86f1560e62525589f35c574f320a5c84714250c519532fe1929189b06b2dc588e712a17666879a4e578578d5264858548e720250c39c498b75fcb30669272e61fcab06612c1f89d13226c5188721624c738b31e63b86b943162335070b315654c9d90b1761fcc70b916641c558bb34c3cc4c85ca46274ad9712ae0a61fc4f9561a6668a916e162598919ea2a2738a2879aa22a5470f30d54ed010aea5248d6106d1ce858514d31ae26cb890132250ca8a0e06d584a893920e35caba7a1723244c93b2ba55d054fc8b)))
(br 174
(br 69
(k 8 26 0x4295731c1dd8b1562ec4a4b928a4c4bb90724e16a2ac8394312628c4a89926a146578918ab12a264324e7166638214c91cc324a99522a650c4f9725f85ca0a166438d79730bf24c918a335424cd31293cc858b495e5f5471022a42543f96e26ca18a70c94d4389731461e65984f94742c27ca39a61d61e6a98871a65c859a9614709339caf2ec51cc09ad2fa624ad9912964f4b896128691873894a1624eb984caae0e6598858ee16231caf0af2a45cc4f9432e4bf5fc2a2859ea1ce48c2b8930d53ac4d90715210655a76192498730f22fcaf13e1fc3e88114e2d44d8d326a254508a928628c7a887166414859ae2ee28c858d32da264839912a22a29d8bbae6246b89271ea4043d54b0e72a29e8db9232e65b55513b2e252d311574153f)
(br 83
(k 8 24 0x684b91aa5c49faa22a21025ca5e5a44c57d1a94044c4b31e62d29a8599ce36c36c6a97f42c4c47994b17d56c9a9b93124dca90a91575dd6113549c3ccbf05f5612245bc4fca18a1166655bf5449a89b9522765c95b0b33cca292f48c4dca297d302624b48b95941662764698e2845b8e707a12331ca18b71764ed0117227c5496924e3cca28ab3244d5050ce8ce87a62cb0a6e4fc1655453b2c6654a59315cc5b9690c4a76be8276c98b526249aae07abb82c43d48c2542166387a36c411652764183acc72bc255450af13731cbf095156738ab84fa162bc6a8b93cc3ac52c649e628c5d8db1ae5484a94b2cd29)
(br 62
(k 8 27 0x13b544599651b62768087f2fe2a45b9573222765fc379371354bd690a8a5e25e98a9632a7a8549e60b726a979631e64dc598c139c4d44fb0215754c9b9731ce52d6106aa961613a553172664c89812a25cc3794310a5f8a8a160349423a5691376645c92f1b62a47994b18139c6050b1eaa38548b948c27c988a95549f85bc5ca6e2d4b28e92fe2cc5b8f33224fc5452317e52c739692c22a4abb1224655d0503112a27c588d70bf2ec4088913b0ea4bc519820b11569d88a10251c9191a18e30451dc52e4304b999d52c36c24d850b32e44f860a6a235650ab8bf1dca90c716a2ae5f8b921427c054ab16e2345a85da6a2a45883596628e9f9231e62e4a10a113e2c4d504a8598e6c58bb093684558548da28441898a5e12f31c8113727c304d539d29)
(k 9 26 0x834eca59b712f54406a4198248cb08638a91029a897951126584bb13135c5f8978a94dc2dc5c8792bc1e4739a90ea7149d90b25e276a8aaa1612d250cc717232a9b90b25e54cc495135a9e84dd6141c48c9a93740434c1529d92f26a284c71822fcb18b30b4a6a554988e21e44ec499727485789f10a6b491965372404cc8b4a6a624a89aa0b4afa664578752c621c54d0b4c4d69352ca624608bb0850ee6b8b32a24dcdb0af2164dc919631b65949785790615e625571632ae9a8c3a8e28e4c4d716d41c2bcab9072cabb8b997f28e2e4508d71aa39c254bf07f2a46fca31475bc6156562c14731c6b95e42cb28e70d755c55d7308158c5fc74aa615e2fc418712cd8109516f31c408a12d22e4a986baae2e6988a90db0a65ccb48a117655ca98c9a6220e8593e1d297a76948578831263ccb89311560ab27c399651ea0b45f8b934c2545a81ed3b13b27c7397f28627697aa216748cbf0874c43ac988e209b5445aa16638ab95106b2bc589b615e594224558e64c424cb92e26084c4c72a44bc6753528655c9e93f13f246739271354c44c57d1232e47a9052cc2165a8a31362625584f9724dc7984bcc72cc4eca890b2ca6989db120b94f4e90b32a44ecdb1313047a9020869da626d45598b2e64dcbf8499475444ecb91512d2b69810596147a85c869aa29e82fc9da62548699b6074ae6a89652fa41421674ae24d45f4750fe36c5499230442c5fd7337e2dc919ab2ca2ca97875b3a2a2b88f52fa5a482898a6acc89e98b10636c548c12ae3d4e096d1662fcb8b12a985094727a5a45a4cc8579261d43098e62431c8917e48c5c9aa21648ca39350a3354468db18262469985276594c096d1ea4fd45059a4628e48c738b9a7a6384f9b65bc31c9a8a154c325451e627a1429a9a615751ce90b70a33253b0b717e5889da622ca39c9d9522764d4d540499))))
(br 90
(br 202
(k 8 26 0x20431c7a8a715e3065ba5e4fca1a626046697d054a46b085592322c31c4caa228c6b8638f534c4bca88e71ea4c4b30699ab2c62a254d8f1ea2e69ea5e5f4b089327c3a44c8b95941691a4c79910f234c5d8cd30a4dc429654bcb09b62e23a4b983d4bf96d146a392f27a5449fa62858cc85c9327981422149fac2049704db2ee4bc7a90239c5f9d50589564bccd1aac68211ae2fc51c7730a2d27a86694739cd88c58d51ea5c810b224dca91691611bc5f93f1b6db8b98b088155c7aa0e02e59152ca998126e6148118d2a5650408c69ea39d692ca6047498566429625eb4937204919b5332d68d68ab8e70f4c2aa22a6584a88852bcd4a5202131c5bc6f2d21422cc5d8e727c4c4db0691221e4508b32bc518d71a60c72ae9497e18e24c5f8d326535)
(k 9 24 0x53664d89912fe0811ea555475c4b196935a1475953b14b6255138a099544b70979692c6cc89535a4045786f38a2a29da6e2d228e31c9b9d22e4598809029e8a897158431cc89611e652c5854736c584a58c4aa22e5232861422e42e5552ee674b69373823cc1649b9672ee5c59906f404a59a9169624594aa9a912a6ac9396960455561246be8a89692c22642ae50ccc953316748b498158435d5124e36d471029a84ecc716155436d350992fc6b8b49354dc584b909f354a91612e2544a193b13554cb785b8c6aa635c8587b2aa52ca8837a8618e2cafa2ae4d4d299d2da544aaa5e10634c2ac4ecd333229cb71262ccc795113b2165557d17627a4e9611aec483d4d313a2dc6b8af1e434c5590b17655c7392f0993341bc3b9432fa26c5989da5e5ccc70af35ce909f2fc27c4ecaf2862dcbf8d31ae2ec5f90b25e6a89d92f2e5310831aa4189f31235ea3ade1062f8e72ee106ab8698b498e35c5d8e767c20ca3aa61fc4c4a3afe08355cbf15728e544429771ea3a4598e74bc34d370abac2a584ed853225849baca25e5f44bd472ce52cb197f1ae2fc4bd07097b1aa9b6e0773ac699651422ec598d71312fc73a6a0b72ae2c46a97e35cb79650bf2cc2fc7725e25e508f5276c584ec5f54327ca597f25e62c58c7f26a2c2a38978521e66b9b60d55a4988931612a64a96314771454dad16e1d4918b1afa4dc13e3c8ab0f62e4428a116e3543aaa22a622d6514304b51ca8aae286286989a5352382b19573021647497f322595352bd29))
(k 9 25 0x4e8598af1b6948458b335c738c10af2cc3f9774a4c484ea022769b9921e639c811622de4ecbd94b2ca26c2987f1165fcc70c913a3049e97726250c2cd3541431c5988531e39c79881142274589d618e6a89d8eb2e469c9b943166414bf9761431725489f2fc2843cc4fa7614c9b8f520a1fc839a618226c2fcd312624e59955176414414db16f4ec2ecd52dc2e64c89a9e641c828bf0449064ec409ce558738234b32e26246a8470b3274828c72bc2bca116762c5fc5f145204bb8b78d62dc07cb78c71bc5fc7d1952fa22d4316752d230d32764c4a29432e2554624bf24e56c1aec7aca5dc91a162a216669c5cc7d63c9e82e58f2e22055526a1924d4b2a6e106285010ab4c4c585995e1564a4e718e082a76c78c7999554c588718f2bc5156518e28a7385cd8f4ddc30b78d526ec7a462d226e48c94b1e3546385f276156554579065dcb989b316ab8079010c72843e860aae20240863aaa3325c83ea522466a89a8c70cd63d310f42de4a4c10b32745c8d51a67987995550d2f))))))
(br 109
(br 122
(k 9 29 0xc489b0aaaa69b95715d3322cd631062ba6b8a5af22bebb8afae22ba2d55910b2c65c4bc87516e9f8a993749d311315141954dd0b1ae5b4a29652aa604c395930a5c49f95d51c808688b518e2ac4688154433d0711213a09d131344b116a2024c89115e9b8a71532cc5fcb3a0e2aa5b89b89916e6985a9ae13a254c7127202244a395518e35c9da7e132b889fab2a089895f2d623c5483ba8e584ac9452ae26c9f85a8bb31c598598499aea588b1062bc5b831d3b41c1166b93e25cc58532f624c4397f0d620e4189b08331c5ec938d751cb509d2ec478ab95e22435c5d952a189b8b32862eca094732a184478890ea16a54aa609d50c5d87715226c9894b1661769393f0b54dc5b87514e58a52055a6ea0894a165442a4a71324f4b89012b22528399213b35c9389120251c5d8b720e32457ab60b716694a720ab32429c5a9412f24e53d2625143253709d94e32aae85492a2525a98e16632631cb528aa185544099264cd493912a4c49b93b1292a45f1430c92cc548c715523d5305d18e2826785391a254ae9955441324192905f2cc9b84928e4e4d316b2ba34c4c8ea15d50cad93708935c5486314e5780e85912a0b29496220256c548b11665b8548b11514dca08d31650ea4e945064a86579710b293215e9bab62624088396e2d4d14bc2745b8ab0ea4e4b78d328e2044689112a62c4c9730a72c429cb50ab20c6795305549eaa64bc4f5733444388d2b207f59ccf1622a65d84e8ca2d45557d0d120434cab2cc23c5c455ace2baa98bb11656cc915b2baa282ec8f1392ccb393f30a5741664bc6795d2bc9912a1a23249c95219e4d8ac96211269859902159204b550c2ed2905d82e6b7a825799257c9798b0de2743c868a7250c9f84799e2542bc5d89d2c42ec7d09919e358a917d584505290a72d42a44a4af26c4e4d34dd23)
(br 87
(br 155
(k 9 32 0x4e4c096315d2f54cbe84caca57c23c5da8e15323c8515333c23cab1472344d8950bb2c46b8a70eb31c2ac6f182a8858cd15a411e9196d33419aa98d1414264b515d0eb5cc4a89f272404b48a92ae5e4b298f1aea09450c7aa693830450d5348cab8b52e65149c9692cab0811219247a4633c5d8a92e624c4f86b2a62d4b4aba49c58c5915d50c6ba7614118e3055d1a215d2a44e8772ec5a85995327c55c591ae25ebc94720a4e5310d706f2ec919472863352904887b3442245194e254238918471564c5570235fc4ecd70ab94e112468b12a6a18688c91c429c6b0cf1233449b0d11364c44a9292a628c345412cc35cc10aa95127a2ccca8a32a61ecd12f231c828d728a61c27436885122194648d712aa09291822ac4691e27654cad8eb20251cb9ad60d235c55d3b246244b508f18355cc78a0858aa25e5810b354c55ca915d50c54c34ada19d4053b2622864f8649314142cd272640de2ba5aa52b2ace0a2af26a5412ba27c3a82a99a51c5fd8504c95b28e23c97941324595994045e49b07535251c80a7a28260826c9f254404b11511e4505610a398527ac097f2a2b48379532c25a4a90ca97f67c9e8550ee574a99a10de26c4f5692c2ab8a0a4e11e4053b17f1632feb4a622d2264989572d432425c9f2a651d29047aca60423d3b35d35)
(k 8 24 0x59ace5a4b295f2ee16656d3912e2aeae9852d613a9d8b193b047ade272b39590a730e64c8098ead9050c716656cb098b5cc4b81765391e26c79aba13a2464caa611e235732d6274b38532c2598f320a31c9d86f1cc23cadaae9e89e9ae1012a22c46389d2c65ac6697d20a585732824ec6b967514246564af8972ce54ca2ab6a38b38c71530c95745a8951365a4b19392f29e8aeac214e23cb79670a74e44f5512c25a459d992c6b9827a91ae6574b08a90f22d4b3139276ce847aae2e66b96550c48cae9790c5a469e96120a2d44b9472ca35ca2a6a2c25146b94730a5752712f2e631ca889330612e9d897a865f450c4bc3a9a222c9daa60d74bcf320a1aea39611574d4b3a6218e35c9898b2ce1ae9d9272a622cab0d716749d29))
(br 157
(k 9 34 0x141028c799ae34c2ba6bae655ca88b4a8631a808aea7e4e4c28adad6674a598b5bcaa9a30c761d2f097ab22b29889d2724fcb5b4e28628250cc79a716a4e46927e9183248095931658d8933a55c9c89ea865ac6b93159c2ac8512f2822545b89b1822c44c93924615d29c608b124ea195b5142dc4e4a19a12ca204a8a02202a293116a688aa9435f42a28093d1162d49caa627250d350a1b1a5b5291261a204dafad48ba834d5b37e28cd599728a5ecc193d2ea5ccb18405675bd23126c4943504d09850aaaba404978979922f6a189b16a24d5115d54c162a88c928657c5a85f51c324349ae0d1545350d11924f45898526a2a46394716a152aa96714157449ad20a31dc6686b28633c6496f1ae9386855d14126c5cc6b8a3286b395326a13e5549798b3442a59718f51d311850b2594a59573065ccd89a318550c35cab98b286b58548a767435d2f2a64c425541141325294dc1292d44a54327a404489592821569389b33c538649292025494514726a5889a9273344a4b714109f6a4c7624ce87d16a55cbb97b2a65d4c29b731a5ac498530c95cc22d6d31651caf9012e229ca895b27ac78b3a7e16a325550a1a52192a091e312404b89a926e688345432ce152a0a7216e26c678a30b6274ac93d14529c638c915627ea08d70c7574428349412a461cb896d132274558c7346505391532d4324a1a529782d8d707d22459c9928e132648a91415c42d5350694fc5049330507)
(k 9 32 0x8086384899e304648aa9560b13444395d11a10c379760cd1cc5597b0de3045a89b27d3702745d94119268a6e584c69350aa56413268a620cf4dd6b2164a4ae85d96a1fc1324a48096f19219ca28c14dcaa89b1d64f9660bb404831160c95ec4d95517356cac99f2c24c49496f10e2b67585313e5acbf9670fe42ca712931648cf307341c5cc80a8e20241cd7026d232c69b94307a5c4558832a25647985485da46a0891aba13a858611161292ecb50a728628ca3a0e26e4c89b9a61372acc917b2ee5649f971165574a29391435444ea5e11e62cb89812c2544544b2897a7251cbb20e5144d9a2176938ca9072dc26e5149c97748cc197f2c662c418f32e641cb29532e22dc26d6708149c29d5955464c41c34d37124be89bace544458b293628c41cb712f2d4a292756c24ea083aa025449c88b35c8509484a5632da604cc96b2a25756130a244808c91856a42eceb132344a294705aaa213a2a4d1169584344b0a822d2988b2a8a2a2a58a8b522be75a6a26282826d291ae3244c8d128a51d0b4dc4582f85aaa6594b793e5acc78cf28a57cc59b320a52c66d6314151c2eceb4dc418910a91822ca949ae32a35c6889928a244a0a7e28264854a021fcb88f35cc252a18c91534dcbc8a9aa2514c698f2da4144d45a5652ba564a298f504b9861d375fcb18a39d626e859710bca523253f17752c4d4d741c31c5893712928622c4c8f32ee564809314fd39137554930538b31e654cb098120a554bc95927251cbf8d71262c68590713550c45864ace2dd5713152c4c53f24649d3d))))
(br 104
(br 145
(k 9 37 0x32457497849aa2b98b08b792f2cc2ecbf17919b544b0a8611e5cceb0bcaa24d8504c94d4af173132274b916d0eb282ab98b19f179544664bcaba5b4af8a3ac2153544b96042aeae94331661455d515cc624a992a1575452f066ac25454515728aaa826cb09732be23cbb0bb58ca395512a2ae5f8a31a62cd674dc27aa99412ae1d66cc531634bcbb94526a9c828c5d9452c650cbb312354b78a310658cbf94760463c5b2c21aad486b19a1762a48b08b6ac5757d1452c6ab855d374d4af0b92ae15ec795f1a44dd7303d95e2c4bd857a6a1acb988113222c478de0a18f65789b8de55c439421761bc9b01ecbb28a20ca38a30d6334be85d8831726a8db9163525e5ab1362c49a97f07b55caf0af5842a62c4af5ccbf0a142c5b8d356cce86253d2ba67456c9b850d3d2ed5117d2a45f58528a4d49ca761424ec58d574fc0cf54cc92c62549794b2760915053d1534e44e54734a2aace8a93226345542b64e54154c29d792c2c48a38c91534dc4498d1521957b1612e41369bada2aac289eb422042a42ec751322e4bcaba2829f8a08bb1522e57d189514f502dcb31a61eaa989b2e614e16a5998e3ac4085bcaf1d62045aaa2132a283a86f16e5444c84c98e5f866c85ae62bc5096f24c5053b4f4abae22aa5e4418d0ac22d43c8a91362bebf8599322ceb6826d374f4518ab8ab89b33c9793f332a198b0930990f4519430a62746a9b326e4ec2cd8712a14e34859a5e12675ae60b355c4395f16ead812ab39814dc9386b28e5b4504bba864bc25ea8a7a2a22d4548952ae2c5850bb55413263ae22f218ea09430c94f4979d609516e54ac2194504548890eb2649d0a895b5e4a185989d3242cc6b1629a83d9410d620cb08871262744d88f25e1d6588b71769c82b65188f2ae5f92f0ea2c44e8cf09931c5b869354af13734c4dc69828d372649793f3526445f5790d25c43c8a995258450539139274328813d501)
(br 117
(k 8 29 0x276a787f2de50c59c9f18e264ad8b317e5fc50d630b3a76d0a622445789361caf87f12a56ca19670ce2623a8992c6204c093d28a6ccb5a6e26e648988bf26ea388715555c5749daa2282b2843a022a613b2a53133a50c698b32ce56caf97917e27d3527213b2025bc9395b2969a89d98e584379410af16a55d4709357c2bca190e2e4428bf21655450a0e18e0b2276ae9454dc54483a8626e9a857a020a9a6a579415e418e8390a1475949a8b913e9c8aea7a06f2bcbf94310227d310b113d0af4ec8f0d64c57113726c18e2ec9a95f28251c378b928a299712ba554c189f10b53d571572ca18954c549010af4d4989390962745ca6e16c5889f2cc1629b93134d2f)
(k 9 29 0x9b89f4ec428b5b322e2bc8b916509f26e6845ba762ccbb4bc12f2e53729e5c4bc88b0811ea5996b17e505530a99068383795b286be855cb4aba5e4538791322fc5997f24c0de1369b8b720e1dc5f89334ca0a8e24454cc91372d6354ce85d25e20c5ba4e2fa554cd8911925153718e2dcb7a76282a383b99e604a78bf1065e4b89072a22cd670adb1254ca79791725a4b88a98871262dcb8a6249c678bf166828a19514fcb085a4b50f52ccb38b1165166548b9155584a987a97e2a64dcb28c71aa5f454cc92e22e4409512ec2849e85056126e5bc5c97d1027a90718e34cb8897a7626ca8ae62762766496950c4981ed3712f18e4d83691e254b89eab9a6e4ec31d430fe17d2ec8713705723c4e8832e24f8b9b522be4589fb12548b890256c23cd313729e5185484f97621c408d319a2c4a708328658c7a854b1e678a38f52641764996626e28e549610ea5f4638d52fc11e6997331e26c23c4d8932fc378810bf29c3d4b30b217e3a8f20695a46689b1465c49f8b316a126176b995b19e2fca90f249c9b92f5e433c2fc126a991e5d8a396727c9f92f2e53105face28251d53142c089faae85863c6a4a9146274a8a6228e03aa6e2dca79a9285812ca6993f106244649272e24bc59a6a1531352865f4408c94dca897129e2a69795b04dcc92ec578d519e3d89a96a14e5b85391641d3b17e25e4d89327e1e4cc97928e2cc4ca020f527aad9471623546487aa9e4d43789f126604b99672ae404578cf17e50c28a69a624dd39)))
(br 99
(br 145
(k 9 33 0xb993b16b2bc548d31564c8eb2ee0af63ca726a4fc2cc8f159286ae8538d214eb08611671bc2adab28e1921924d4b88a90a75ccaf2f652c858d31d6a084c94726c09916e519472be33c559929d8a297309b1dc979532ec12f26d472d53d0a7214ce84fc47ae66749d9470fa4d49308f18b136b39452c25dcb9859a724fc9d94739c10b51c3d8ab1669e89e90615d62c2bd5b0932e4264a92963ac559921bcb084597615e574a70fa15e5a8852fc54c147504bf2b650cc596f2964bcaf945272166b58bb9412b252caf94e2f29f82e89fab25a8b3a769e87d5542ed571791572a61569f95130e67d3917965429ce91762d4a39612aa153324a385c97616ac48a90c95e4ababa02a35251cbc89b2649ca820eb4e4146598eb20a1545499211eb983a8b626c5b54715d1bc5a8ab2c2578a089b2f6136ae8538824fc36a5217614e2bcc90be26ca38ae8cf2645555f0bb28e5a8aaad69d85855d5142a23ac5492966c9da6a9b8578354b59471562856716e2a4a58b32861a440932286bb81eca195e302348ab296538348ae9aab992f0a10a12cd5304e5732847d15f0b314e2156715350c26d470c24dc6a92f0922a4a596a2866553f07b2f25acc39952e252ca393515150c979591aa1d6bbaae17e22c2b65bc9793f12a9e9611521f45747b2aa5e4a584ca725985756d2b66049b1594d42a45f89b3ac56d7709eab64bc5db0e7385d8a3ace3ac5dd430bf54c9f8d315624c5993750501)
(br 133
(k 8 31 0x7a881126a19370b3a96b587525e9485a4f520e62cc9050cf52be94a820c959c5d8932b2614a8a7613b59cac88b12635d7b1322a2ad8a885fc468a313641d291aa30428c4996d32435ca92764997d1925ac7395b27e55cb496d614302949661a65a89d932342a18b6951654595793169b8649ea252c68a1ab226eb0aba2ba41c5a97727652d530a35c40f550d29514204324b99433425e4b4abaaa82ec931430f55fc1a5552b63044ec7a9790a92d42d4afad216a4ecb086d17e23d2912a296459ae0bf2ec599ceae8ae8af9ae2fc7397503ea823693e27652ca2ae20aea524095128a5c4aa8a19694eca989dab20f51bd951435e41c82a5552e2a0ace17e50c948e74fc4ecb917f2653118b0599454bc1bca1a8262463cd32ae5acacaba24c50d532c2126a59811ce12f5548294b13255c9ba7e9e85487734625417e75a8217e459852e22866b89b0e74fc519812ca5ac3d55d2ae4ed47)
(k 9 35 0x4dcaa93d26257c678a32e6126608b92522de31ead8b712953cd180ee74a6a14e6843195713615d2ec9316a2bd29132176a089a8a0b52988989892fa5055503eb364f4c296917329cb586113239a6e053941575372b260c499922623a4cd9ad1aa5944c97d12653cac85da6aa18ac8c92d25f4f54ec9c8979292629f84d43d9554dc5b8978d715d51c64a76404b093d3364e41f52904d4b98f52c29b98d2524e4cd9a62623d58f2024f46795f2ac9f89a93750c4ecca8f50f668cc389b9561a6398590da264a09731525744952c1a651cc78b726a32494aba56c50c94825ae61dc518871ea55c579ae0f5262aea8a276a598b2022ac8309f2fc4e4aa90112616e9aa0e17f13b0ba2ed3b2ae3d48084b2d48f32a0b520c6b0ee9797d2f23243d4b727e4144e5071374a42dc979574d44a56b1ce2bc4dc5d86b24c4bc4dd3f2ac34d4b1352fc5fcad9552724d464883296a085354c2829c83d9ae4a4809050ee4d4b301929b8ab4ecb5aba6644098512a584a584a55d1f45a8992aa2a64dc264732766ec1d86b30629e598b5aaa1bca09a94bc4f8a793120e808101615534bc5b96113941ca2897a961bcb994156c4ec9890625e4c49b1292fc0bb224c09650765cc3394b0be1bd3717e4ecc1a8e262282aa88727251ccb9611362ccab85750727c5f97350c54c5993720a25ea08d3126604b99394f453c5044043a4c90b52ec35aa60aa604b309d5941d86f4dcc193b12f20c4f897a7234c4dc80a869a89a8aaa6e539d610628e2bada85a93666c4f8c92d64043587715613b54c5186f41c9f85a96b2cc56c83a8215e39d3509f29c514a59ae2a254c9a8b32ed2f302b882ba51cb5a7655cb286d0d3504c58af1324144ec2ad471521fca08af2a628c5f97f2ae33d350ab3247386784d93e23c6b95b15639c5f9762625cc6f4dc41873966252a78b71374fd6709fa864ec8b)))
(br 154
(k 9 28 0x4dca30e71924e45f8949012ed230bb4bc26e9d936276a58adb3a0b0a465d88b296ab98313b17e264ce8b725ea994f1694c44dd6504786f2ec66866ae22765b82ed372fc2525f88b156246ab8830d6648e92721230ab4dc9789d17611e5a87d14e7393b404eb04c9592769189193b3ac4594f13d54c574448d63a4988458b720c1ac978eb29caf054c47a625d96f16e324b293f0d64ec2fd2319a2d4f313d24e334dc97f28e17e1d655a6e16a5192f1d24ec3ccc10e71e64ec5aa622761ce79a9e15e6786925428c2a52f35c4f42ec91a7653c6b93f25ea185d8404ab1123045794309b11e14cbb0d529c3e86b4dc798b714b2fc458d724c2dc5787d14e22c588b51aa2fcb2a0e09d3246b8649e62c46689920e5082d29b84c992334d79314ec615430992bc334a10b520c29ce719f26c11e9b8eb52cb78939821466793f1434bcbf8d70d70a749cf317e4f89e89d858d3b2d61dcc196128263cca9810bb16aa385093b54c2648f09b35ca289e9824fa6e246ad93129e2dc2dd0725e2fcd30825897e29d232be264648ac8e65149f9b9156274c08648758a08fa61448d792a21825a9ce2ba32581156316244649265141567593217653a6e2fe0a939c5a97e5acaf87f19e4fc4ca7a14139cb48e9099404ac9391765fc35a5e2ae22cc08e712649cb096b0e63342d4cf2724a45d89d2bc4f819226ab615e5f94524e316ab9e60c939c4f97f2724fcb19590e73cd4b04c9923023353d13627ca11374c42de989711d255c9f93712627a6493919ea785589313e2dc798cd1d21414dd2f162204bf93f29e274678c1142b285f9ae2a653c418d71364c4a593934c14148d811415fc9c89f27e15eac8d71e6594989631d615e9794f50cb3)
(br 131
(k 3 4 0x2c694aca2ac4a8d3)
(br 157
(k 2 1 0x12342d31)
(br 159
(k 9 31 0x17e4a4a28952ae858ab2a25aca0901272284498a090116a284538f52865944f867ad6514a5a6e53cad8b394f2ca06d3162645597e518e92b656480973286285270aa8f51d22e4a18cd2524f49c8c1126548a12ca4d8f31434bc59cb70b535c2dc7a93734c13e09f26c699433165f9371372865c4c5867132354a38ab1a64985a94213ec7a164049c95b04f956798d725e2e434d7316e0e742c9b94349ca79574c41432ceac8e71425f459d7138e63ca8a46246aa8ab1ae27240455a4626c799b31ae6fccc8a72c6574ca9672fab8943296b98aca4e192a080cf39d7317e575232821d46b9431725f4748a158463cb9ab60f516a91a521ae49c49a621562464d96b2b635cc592955c54d4f1292a64f4a889cafa202ca8a728a15255c9c8d706b324cd95f50455c26ce713e2fc6b8b6126c78a124e50ca594f2b64c5371371293d4ab8e759424d0515513133c5552315256c4f42fd3713727c27d3139c29e739262aaa18bfa5224e584ba89928a5c43d54f594262262a792739cf317216b5d4c589b932ab891a5e2525085f99a2624a4d342cb3)
(k 9 31 0x2a275a5e5149929e1ce3cd411d22dc5c8a7a7a4c429e739820ee5d84ca861ce2845d96a29e23c8b0a14141312529b9ce5f8cf1ea0f5504a282b25f85d99e27ce719a9885d85fa52a18acae2173334a10f51924884dd7f59449cf314b4f43255742c2fc608eb11626e6495512258c828992024e45b8cf24c594262aa89f2725845d92915622ca09ea4dc3b90120a6989b97d13e5049496b18233c668931761ec459272bc1cd812da5ec9494127267c438b397658c4dd271822a2979452967389eade57c163504cf1163a4ac94b0bb3049c94555c65c6095527a39c5b1571fc22ccd1422dc1dcd3043a7a4dd5b0bb06521d430bc88b33c5a95d10e272af95724e24ea29290b5a4e4e4b795721657cc587b50c2c4648a11525d82e48f2b26092f1010fead9ea24e2d49485f16e1ec49c6515652c6981f5672524dd630f52ba24c8b0ae8fa22c731411ab2acac88b2965142ed4355cbf08b1ce2ec116678b93d460864a6e0f65f85053d5744e9290b39163b96116a58c22d552bd23)))))))))
(br 121
(br 149
(br 115
(k 9 32 0x2a6588d513635c5992716e404b494b15f13e1169fb120a58a5aa629cc12164ed313025a4990cc9892d21bc4d8a114e548950d61e46b89927452cc30b4a969a8b493f4f4978665332fc4d4910b09522c2b496a0559161564c93b5aca78b52f624c4d8c32ce55c978bf0e613b4c53f1a952cc084fda9099664a9ae24f4cd14f14e2fc998991694d4890a90b522c2542fc378b51262dc4195253c17e54996355330cb2844d853d3329c30e45afe26a22cc30b7186408588bf10221cb9855cc152c9f0b127e53c4fd6514f63c59d7f14f62c52ca12742a45a94f2cc4fc27c5153f2ca9994f0ab162618458ce668a3a5e5a52902d49e99909930c668cb09d26d3f13e20caf89e91227aab9165a4978bf54411aa786f2e227c399692d626653d5305996e35d5f27a2ee9183f97e4ec97a724ecd50da20c3488511a2444c87328e1fc5889e9164c44495328a2ae4a4cd0a72a4aa8499310ca4fc2ccb3b121ea4195527a224a998217e5584d96e0264e82a53f29e61c539ae1162cc2185389d1ccc305499a59c3a85f0e24a4428911422243789d1863545a85894e06f2a4bf08d2649ea66039a62644a793b26a274832aa4f46ba4e0cd4d417c4a89b2dc4993e578588bf129274aa86f0fe12932cb327a57c9785395e0aeae84e942244544731322041ccb503f8c292a21c9d0ca1dc4099f0de2142752f06b2d4254bf27a2449c98626622c204b53322845885a8e61c44389908b30ccd04f96210e5a95f15e4f4979aa7585b8539522cc22c99894a9e3ad4b0a94bc4fcb38c11d61ac9999157425e4eaaa25230e579b92aa6644c9893025a4759392660d66696b2baa2854d514f40a74a4a92fc54424c22d7d55cae9331d6205710b31521992a44d89313a1fc59a8a605010a149cc9)
(br 107
(k 8 23 0x49c9e89397229ea59771465942be4586193d2542785856928d470d32fc1b53f14727e55d5113127e6d89393f4ec4fc7a8a89a6978be89aac2544518db17e152978d309d2d41e45494f25e9f95e2fa2e47a9553022fc2550b2964f5330a78afa6628c57d4b09d4ec5a8bf2d2548a3aa22ae8593d0a91861a52f07f1657114b30667cd69913161bc5393d17e5bcab92f26a36c859924c4c4ace2d4b99bb1562e4cf8d52ca24c34ca325e30cc18bf27a126a584bc9d29e9f86b0fe9c80da2bc8b1122963f8b590e4bc2d4db4fc25ea586f29cd183d4b2a962bc97a9e25e12ab58733465744394b55c182a78ab27e4bc5a9a10ae1b44ecb92e668cb59a629655c378ab28e4fc654db14728c1ad654cc2546d8a908a5cc3e97e0b603e8fe354c498f1829fa962ac378abad2116a382e46f2fc53c5a98b17251cd304f97717ebe8f51aa5953361c22c4a89796a27cc09570e61ea52ca31824ec3b8bf30d29)
(k 9 30 0x4cc4c8932ca50cc49670f22cc438b518653c698988e69f9863349f8d30de4d45a92305aa5e30cab1332de5f4919352c254c6197e1642a47929e24e3a8619162cc1d46512657851cbf544196939511b64e85a49910e4ccbb97d2d649c1d56128e1a4499aa1321d4b094f1aa09930c9d1624cc2c8459521b69f8bf1264f89983e9352fc891021a62fcb909f96926a196618cd1996acc084e956196448c149c408b912628e7a8dc9a916951ca2aae0db32c9e86b16659cc19ab3022249f8b51263d58914716a284d695d1614d5651271ea5b4ae93d26a604499651424c855ae248c9d9512dc544b48a7a5e27449cdb1814cc408b93241962e65a98129e54c2fa61aae4d4bf0b6a7e30cc58a129eae831e34c6f53c9d8618ee684409775a453d23069973346204a895d14297a8e12f5cc518fa26262cce8a11ea4ccab96752cb588b4a42cec394f0b997e30cd08cd1723469a94b1465dc53cc92469789a8fa29e5b88b2d64cd3916f0c32bc4c4584b957c5a5472ca0fe4d4b4a96332625012761862d52f0b55c49489e9293244a44a5571723545597b2965f84e8cb093aae6089116a2a4cc865a9e24c9494b27c26ac986497e9c86a8a325219c3f88513a30cbd87315651c40aa209489d15652d2f3244c4cb1023ac5a9b60b117e4a8db34ca7)))
(br 109
(k 9 35 0x1012822023d43a87f1310ab1124a4af10a22c9d8c92ca50d3f1461564e8d319a2ec2ac5f96516252c9d814caf51c9199619634c668bb2ce3d45793e15e1325f8c10f6252588bb1012ac1fd4b0af27c50d5f25c324658ee1562824c4d72765955504e99253865c3792914652c404ab17e66cc09ae594b70b72041cc80945156595534cc35cb504d49d16a4e49f9234cc4098b2a69e8224d75bc7a95e1c4a398b0ea1ac478990fe28c3d4611060ab35c0f6328ab514bd94b14627a1942986b1564787f0ee5384e98215eca85053d2026545596615e4f8b115b33450cd31851334f4bb0264af17635cab13d0972a4298eb2f652c698bb10a35c8f0ab3045bc73085184565430af29cbf0af0589452bc69a821d44f89d1761522eca71ae4ed310c920459c23c971764eca58570c251d531730988bb11e2144499d28e63458965266578c919a4eca88d75052907a91e26a2fd432ae4ec668d31763042ec9d1024a58715313a4ec948fa1660b9962578c12b6594bf0fa34c2ad4313e2ec324a706095e948811ae2155d15317e2ec408a70b14a4b54bc27413eb38538c12bd310af2249f95313250c588b51313342d85794532441814eb78b3274ae8ab0b09332bc4fa6215e9f85394732e22491b1e658658b7674c28a293f2f6504518bb16a614ae894a8616a9e89908d3245752f05b29657c488991462d44187f176a99ea2822ec505553125756516f13d504548b530e554be95d27e614409292a69d85d8d721527)
(br 154
(br 128
(k 8 31 0x15b24635d6725e2644b8a72b25844f8732ae6042bd2327a15e6a97e33e25cb9aca1a42cc6b9420d6274ae97314f48c398ab0aa1d44493d3243546b92615b39c5990216a35c8b12312f2644f8932542a42a55b2c22d5470a2a669d839cbf12a55c409532b25444e8a14c435cd30a993d28a53d2f1ae16639d3913227c4585a97e3249d94730c13e998c912353ccb01acbf14535ca929e124348812b209515234c3ca6632c9d1421529d89910e3249e93111e2ccb70d717661c6993f2a6584be94719648cc798110255c4593b0c3255430b08892622bd5916e2de9d8771562ec1ac619961a432ca90a9284354990978ca594398893025645588132527)
(k 9 31 0x5f98129e304308b92242caf23545987927e574a99a91a355cad8c095f1026449f95d2b653cc79570f26a53328e1729197113204eae623cc58eb156578b70d52fcad8c58af4cc5bc6b9960b35cc65a4631e55d3f0b5171274d88c1021604354458b24bcd48cd1567384793f17e498b387754d590264a7ade4fc518bb0ee2dc408931ce4783297254c669922a62654b0da92f16a694c2ac62d6b79751755e462d5d16151c5f9ab14156c3554b1a6b4831e918d53562ac4b8eb16e59859a8235ca9835cb357c48d3f1265ccb098129632c45aa210e2dc558a3021c371462bca592f03a93857b0633432c6b2b61163ac559532b652c3588f2e4274bb2cc30c659ae25e1646b90234634c3485707f32c3086b12f29c950d31ae2ec9b1270cb25e29cbb0f224e4a9ce0cb2bc3e88113223c5596713655c22cd714739c6986b3562aead8738c22e53f013a5b9965cc57a4e077176264978cd49dab0bb166544518cd0fecb80ab21ca749d7b0af28429c8f0af60c32c979ae2e635865aa61961525d9ce0a61767386696e13a3c8991292e4b495f2ce28ca986527aa586b8cb4fc29c9b27c29ca989506d2e4dc8d51865443c8b30bb27c3597e12909d19c50561146939470d74fc4bcaf1296c4a98510c33ac2bccd0aea525a4a089b14e7387d12904aa4e2ccaf0e22dc4595b1ae1f4a093f2be054a584d102ac84d9322fc75126988978c78d32de4cca098b1665acad8eb2ae2ce9195e24c35ccb1025f44598150cb282dc39cababe5a559266266b88a111e54c9895b12353c4c9472523249c93f15250d3b))
(br 83
(k 0 0 0x0)
(br 161
(k 6 18 0x1ea4bc4f8eb12e57c9e8d75f4b29572aa1167a95f01bc9f4a5334fc166978bb13a4ccc902e8b32fd0b0b31ae4982d529204565011555049c93b0b317e91947)
(br 159
(k 9 33 0x19698898a8259cbf39c7f15355c54d5914632422cb11a9224a78d51729987386f24c35c668b52842dc6b8d65944c454ce72b67a8659312029d89d95b1ea51c49c5599652db705f83f9961ac9d88714124c4ea622d52906ba6622ccb953156af89906a85f9ea65a16058a669885fa024ec9b0b716716b29e2ac9484aa626ba6612732cab8e7202594a88d5156ba84a54f54c2dc570b5a76af85b97e2644cc6f0bf1671ceac8b90e630c439572d62849d92742c4ec4ed4f21652caf9261262dc6b9364f8548588c11aa54d312ce3d4a78c90de57c4c8b517230c51ae64e45545f832ce717e80a46202029ab62624d94f1aa274498b92a5332d62845b93b11611628c4a8cb35c0fe65a4e2d46195e0a097e2c53116e0f535c6189352c5050113257cb985f94148c1624595e4e49d95b23c4cc6b9271969e810b2a5311460fa398af266324bf24e35c1791326494b276625552725449898f0fa2d4ac8cd1aa808404ab2b63544e8b92162844793b1bc1bd3d0ab0de6983798648d2f02a44d9825cca595b14249c55830d311125b87d3122d464899a025445c9ae4f4859232045ac18f25d7315549cb089eb56738b795e15e5f8738ee142cb86b8fe2c22a62baae25e39d2902ba629d8739732764a4a0898aba2525f87f2aead8b08979aab285f44f8a15ccad96213149cb7023d411164f5272626581cea88b116e2e52314b0fe989972ae594ad93b53c1aa738cb2f62e45588f16e4ec9309489327a6089716a2749d87730a26caa8c917e8584582c84ea8a56ce70bf1e42dd530fe4bc2044e92e1529493912924e25e329921464789392f17e4f84594f2826b8554a932c49c2752f2bc2049496a0af16e4e88b0fe618b93d4b3)
(k 7 22 0xb9a7a53d592a2504b28a11895f4324f507aa9e9485f93e15eb584c52f2041ea97a9625e4c4a7a762b25d4cb0bf2625b49e88711e2b2bfa0214b3d4b709e94f102674b29274bc4597d2d6284a08cb2522dc39c5d9ea52d6704ea622ac948989ea2045c8afa962d5611272aa3ac3f8972ae15949c2fd4b13a1fd3142c27a4c49c87d176738f52825f4b598716e4a55b)))))))
(br 131
(br 149
(br 148
(br 153
(k 8 18 0x5f9671d62bc59cd304a95e29c9f95628ac38558c318c2545f8da0c32543345094e3b8619371aa5dcb72a62bc4992a2fc358a38fa2ba9b83f9d24d49c9530af63c5b4eb39c12ab38e90fe2fc2ee6995e6b9650a390b59c32ccd17e1f42fcd716e30cc38c89d64dc1ce4fcc7a8e3d4b293926ec1860d3754c2fc51a864f8578a197e2ca28cb3a7e1d6ab8a2a8e0ba51ccd061ae65f5350eb5fc5aca19d231e9c8beb762b62eea197f30228c6093912a59c5b9b56b451d5d2a64586990b0e730c5485917214634c748a935c6497f1d629c81)
(br 97
(k 9 30 0xa184f84a9b6604bd8d3276af8cb2ae1b67586d90e20c2d56b11616f11655c9318e2b6146af8ea1a31d53f3a4558ad86b9b64e8c095709d36d9505713e34cb1858d431bc5c95b11655d6915f2ae284cd050b0634c304e92bc57c6d95d1822ac578d30db62ca713b16b4fc759432d251ca299513f1d26bd5d15e6a52f1614fca28791b624c5a8c135cce89faba29cbd9570db3ac669630a362c36c1e8cd50c58c24cc93a43062864e53f28cf51631ea274d30cd25e2547495e19a5748b0d319a858324ae9a94fc119b71ea22c85ad6b985cc699570fa12a74ad636cca8a725e588538951723343e89f2ae35c7584a996324bf074916684668b714e304979471ea3244e84ed9126a60c97b46204e70538d31062acab87912a30466a163242848b1ae0ea748b716558c50c539d613e334af0a13d4352979430573ac4f95b1ae2bc4593527416e7487493e2bc9f8a724c4bce704a9a62bcbf07596e39c7a8af2c587)
(k 9 32 0x27e31c6399a5fc4e89b27e5744398b28e3545c94e3246089f8a728c4bcb98b1146b785397e33e4f834c8b2dc548b59ae09328625e26c4993f146644a72fe60ca998e9d831c9aaba26c3c8952de3044e8d519a14331cc19531522e56b10e2c45b8bf0ab27e2c44e9263e859cd314eb181ccab2a650c498870c72fcb18b155c24c4ed4314615224c538bf0ea3255d1a66d831224ccdb0e6d8b128e54c6a8b910e60c518639d24bc2a4bf192758558b92fa51c3c8930fe60c438a91922dc588a31ae36cf50be89326e56cb09352d6366b298e2dc36ce910e10a2049a85913f254d31431653a5630f551c4fcb695326a51c6aaba0db2ba164a38b2ace2045c8770b1254668b29d22dcd31524bd8b0db2ba334748bf28c27431c4f86b0ce1ccdb28e574298b91aa42c5398b2c69d82049d0ea2fc3f9ae18e1532549c94325e3d4a39a61524d94213e4ec40874aba654a189da5e51c5b49799a3545f9d61b650c4f8811ae284c88d519a20c7589f90e19a538b115d2fc7a94755cb505b96927660c2c89325e59cae87b0ea654b513e2fc46889172304648cd1670ea2742d4e91922243a4a9926638459ae1a63ac4e85588a3247a92f26e4ec3693618e518a912f29caf08318b54cab8932c61d6254408b72842bce910b35c649ce0a9574b993713a32451cb59531a6508b135a116c885399a60ccb)))
(br 128
(k 8 26 0x1652dc6396d2e65f4ab87f296a9aa24bcd118e4dc6699f2ce29ca58d55144ec604b714652c9b8d51522653d1360a316e9d93713b29c3d4c736c10e618c71a25a8594eb1865f813a638639a22fc5793d31e4ed2f2ac272b384f9866589d95313b5456b05792f30c558cb39c5ac5accb51cb08688ab1961d6af8a31b631d5d0c726e5cc7393d2ba3245488b1b632d95199152998d30578c71572c2b99d21865cc6d84bd455dccf85f8cb39c43a722ce54ca194735a2ceb093d22c2d4664a96443acc7abe1395dc758d352c51cc79571ce644688cb6542c2bb8bba9655da907d4dc2e657d391b659c758abb524f49d0a29323a42856b32a2fc658d51a2a881d2998d114eb0899224274639921672843aca295e2ce5f8bbb220eb24c3e9b606b36d3717d1926593d1cec089c8c31925c4b58b72fe2ac6a8759969d8648e949d35)
(br 156
(k 9 21 0x3460db19a28cc717334cd1b0235a658e91a330e34c50cdb16e54c5395b5dc3acbeb5216154cb899f2b69985c4d8aeea58c38be96931e6893316967cdaa8a0e928ac395b196334b9861b3e2dec1967296c28758c18eb31c578619960a331c6d9562e436c66a8a1d65386185557d3453f0c313f36c5c8b162c0b524c5795530c5889d3a53b05b88734c61c4d98e15634430e638861cc519862aa62d3f0bb9a6514588a72bc30aa2a6a1862da698e968c30e6dac61a61866d9a31625f861456cdb5545c98b1d21ea3e877135284cf97b0d34fc5489f63c106aa9532b658d3b07513b3449a9d697832c498a99d6998db2764fc6395f25e4bc3793a116c784d96e1645f8228b927c14265ac631e7485099215ea193f15318e56c538b727e4bcbb8851d2698c39b60c7274af8a11b633464873554439860ba4d49795f27654a0a17b16a4f4978910f22fc4596327e25e6986b30c30cdb15e2a4999ae09a97e9984cd353346b89916a3244e8c798652ccf97f2be4fc4fd3b26e4bce7)
(br 168
(k 9 30 0x952d60891aa57899191145554a19a926e574eb0a12e4558d713d143264c708919630439861ad22be639b615e1f4a199a146316c18b135a354618e719a28428cd74fc2a6638cfaba5c49f98f2c615b36cc11ae28c5881785cac6618559ce74a761d2ca8aeb32030c9f14e518ad853a7e2ba4f98e13f31c9b95e9d829c9f50c28c448b916e29cd113b3343f9672de2fca599234c54c4f4c31aa33a6e4d485acc33a4d309551c34cd10c927c1f4749b616f514d70b998e60d7b0af98eab8c38af16e354688b114e2e44e863b165ec6b88b35e63d3b0a29d2738b496732c2bc9e89f0af0c327c2bcb53a4538db0af16c54c770749863787f0c93442bd6717e32c59ce73ac5bd4b4d432454cdb10e1fcc79370b703c9a22e4af1361dc4487f068a766381bcaf18eaa8c78b716c344db34626eae9d619219263c5196330c850b29d636c4a97e17e6b84ec9b8a72b61fcc71655145c98f2ac4ed3f1431452dab28d716555428eb4971254594e9145624d315b07a67cc599517265c3f8871564fc5396f30615c5f8d357c112688b11422d4d08c30f25c4a186d4c31b658cc91ae7a85c85c9a65a4624db1d23ad4b04e9862ace74bc54caf92f1b65941e8b28db2fcd4863b12172b488b31e1a26582fc5949325e67cb39692a6638cb5b430ca31265ac6d89d31c9e8a70a32e4c496712a2446087d1162c45a8791967a8be8cb2aab18af93f172438448f510a14e5087a93d28ab4860aba25eb18ab0b2aaa284c316d16d4dca28bf33e27e4996327a4c85389b9a2659a627e2ca6989d0da2ac4a9733a44bc30a9799250c28ccd1161e49e8649822d45c8b11d258d3b0b91d25a4649ae15f19a5cca998e5ac6a88513a244459671821425a8639961e4588871ae3a45caae39d0b)
(k 9 34 0xc32aa5a83d2b62dc2588331c519a31022a45bd5d2d63564f88b0c75f44d59909daaaa994b0c313a4ed4520a58c58818eae96f3acb192f0fe2c4b928e26a514b995315e62cb198f0af2862743a94b0af54c9511657c5cd4715d6049e9a6142156578eb2766684f46198e1d436855102274b18db3241d4324c71261266d97e0d35945ad5542c2d424cc31a61fc30d0b0b52fca3863a5e28a5787d35c2bc619ce0a3aaa4f4ae97d13d625050e90e951cc31455c49f8a90ca95230d33065a4e34c458b58fe5c49e8c72fe55c63d530cb2fc51ccf96b2fa738b5a7e858c486d30650cc29711860bf3a4bf8a742cd493359449cc094b2a661c3a5052d2af82c4a11263445495715e3acc687d2be54c5155d2e43a45496a28e1865c8bf26e304698ab899a7a4482e59f20aa28c893d1e428eb4b3219660ca90ab266738eb0b536c5a4c095f3061cea39650a962c6b1a91475a4639271f4306b4aa61830a151cb7ad21e4bd9872be36cb293317255c739c927a5ac2bd5d59c266d4b3a0eb0eb604699735a4a28a93321d61e8db156244b2a861a621c228579d61aeab8c70b613e9b95d0c349c30ce71774cce94d561)))))
(br 154
(br 117
(k 9 29 0x2bc6a9512b64a45c8d30e72fc478479865bc504bcaa627617ebc8d3336574c39692a22cec2991344514a99411d2b089cabe13e2c44e4d12ce2a4a989d99639c668811aa34d4f13b5ac61ca7a9620a5e4738738fe27c44a5e1ce6053d0d3057a722055b2964f48717136c4ec16222caf0ea2e4c32f2664af8db50c9393713a35222cba8578710fa2746a4cb276b38339a62642c22fca91ac2e4d48b21a2c2852cb910e1ac9daa20fa2e49cb321529b8196c18fa948b0ad231e594389371022e45f84f926334549d209158422d81172504cc9b50996743a8b093329e9c84589f4a543061ac22a47498b2769e83b84f9261fc5f9b6a389d8810e22e43f8891525e44e854d392bc939370af50cc715b1ce57cc196b2a6332ac8b38e70ee52d2f0a98d6998d48a91022c82652f5c415359cd11864dccc9711b64ed4713309d30d291510754bc998479564a45ca720b892725e194c719a204a387913e4c83a9224cce91412722525a48950cc905f9161bc5393b1221924c8659622ac7489d91e1926d8588fa2664ec4c94f2b66185490218f4ec3a4af13a4a86188f0ee1e44e979152204b50a31b62fd3709516a6983b862d392bc698db15332c6197926e2fc2a4594ab1862fcc934424c24cab16e30c9c98313e5645f96729632cc70b2ab6204ac8db13e53c639830e75acbd9530af4dc9e95f29697827459cc90a318c9b8a709e1a24592f27a5785795234c6395350d01)
(br 109
(k 8 24 0x1512ca5ac5fd7914b674b79292c2504aba6e4989bb2a296658d727e49c62c6597111e34c7499d18620c9c8d71931964a464d7351c28ea293f55c34c770cb49d5b15b03254156ce398532a5742d9b920a57d3f56434c565572de49d811593029e8514cb0fa31cc095924e272a99831322d469ace18e1929b9573466bc5885a94625c60d272be316c989caa619e544d105192660cc996b19ecf847ab62b6126c9853ae69f84fd5b0be1ae4b97313f23c4f85b30d3b25e19e67c2d4548af98219c2d86397e1af61c8b14b33c5cca31730eab785f8c11062d45893733e33cd31932aea38a590117c27c63a764992f1594fd43)
(br 105
(k 8 25 0x4bd5b1965cc32d6f2d62ac5ccc986b54c4d8579963a49ea8e1cc5592a2ce338b794f316638b982cb161dcb28cb2b6c399f047a8e2fc3b86f18e5ac558cf25e5657b0bc8ea9f851ccb2f226cc096525e3a4508c727abf86893d1d29b9a91471a937a6b4d895d2ea5a54109350ccf9951d24dca89593224f4a7a9615625e24c5b9a25d4ae99915d4a47499114709d255611772523a8b0ab24f533095181284811471475144e5613025ac9eae20a195e4c8558934e4b593d0c313f31ce90a19563d89c8e91622dc57a9e12a3a57b13615e18e15eb9aee2eaa9ab63324fc4fcb0939162a998128eb28b29790930f64fcc71121a54b0a195eac8589330b2284cc8bf27a5acac99680857cc705f25e1acb58871165d48287727a3a4ac98632c4fcb717e12a578659822e4d7)
(br 155
(k 3 6 0x1775e5512824a49f8c7)
(br 101
(k 9 28 0x1a756d3b13b51cbb98330e5ec5b88335e1bc2969f93e63c51cbf08b33c28caf13b55c4e4ac90130cb7827d3b1521a2519411015dd2705193a59c3554b19e1fc28caf2de51c9394553c544a5a7a31649ca39af2e66742d26894159ca7aa65842b69c9010732ea28c35d59584584aca520d635c5849f0de31eb8b222c256444a7a16e564c0905296304ba92959c13eb9863d73282574b882c56115e4fca29292ba54ace304cc95b0d75646684ea7a1716750518b1ae33cae9710b26ec619056442754b1141f54b1ae29c4b9911222248089f09f27e358a320a4e8cd19d63c2a4d506bab29e84e84f95227edd93d126238b386f0e624c6b95b16430ca10a916e27a4f8d50bc8b0ab1ae1bc5f97131e17f2020fab0ace6645093e56c9e8cd1c40a793eb09812fa9c8cd0738d72ac5cd6715952ca7825561274a99521451cc590e71a9564585012242a4d519d2c29493d139415a50809565c40fa2764f8973622445b8a91615c56717e284d6859cd2b3a5f4b898f2dec198109d53c66a721674e5c914f6e4255910d2156448d53441bc68973382604d789f17d09d345670ea53c94939325330c9054a8ab38809a249cb492913f5846195113f15d2a4adaa62024cccf12766c27eb383c99e324ae8acab65457106047d0de22c5f88716eb395b2a29c856c56d394ccb59752ca5c493899a02574505611aa5a4949512b2bf82dc1349f9a2ad8cf2a25846b87d14b56461880a4e6056f161282604939692a29e85b8cd19e16e5488727a13a518d50a12bc1864f9ae26693a9ebc83054f2f21514ecd13265849e88b14e50429e9daa613b35d27153404c7)
(k 8 24 0xa32842742ac53d29254679452d250c808d527a9d84bade19c398cd2a6143254439790ee578ab9a22764f8af075324a8866d3b57c479d22741d29d8af56416f2849da862bca308f41415e4ed393342bda90af2021bc6a9612de2c24f9414f4404cf09e992b884f464b0ebf84e4415592ca3a435d6b1465c4ae95332a5e55b0d7514a096127a9f89d83ab8612a6b83b03b1aed58c3ae212c6ec8b13e1ae4d96b1469489d35e61cba93d20a564b082db1656ca98972829f89d9392fe57c34853ae22766b88b5ec2b22e539102678bda022d6b7a9e6384055929e7385ccc70d72e6b7a5e1ce35c2445c9592e62d8a13a21cec78c7a860cf27eb98a12fa5d4588811164bc9d2f20fa6884a93625e5644c99b5044a4809392b2594be8991725e55b09541427cc91054f53306b95d2b263cc08b91a29d89110e3242854f15e5e4a089f2c254d27))))))
(br 109
(br 147
(k 9 27 0x6399917e3046185599258c9f97b1d254cc28a9bb2a0aa627e2d9a71592bebe8c734a62cd48e915d5a53b17e2b23f96f15342d550d71866c4588cd1822fcd199516a344d599d2ba2442acc956c28242a6e1a2bc859cd72be0c33248527e5149ba5228225e5053b0a73a4bc8d1a6e17c3f8ee1412756115313b50cb189d9862c46083f8ee2a6a28a98c918e2acbf55c25e56cc19634ecd38cf26e604bc9612de59c3f8bf27e9e8539431863a4ae95333a2fe9b8c91432c2304245630ee2c62c8a1a6e28c325990a630c358ae8c31434ed5313b4fd4107718e9e861a8a10215950c398a34ec3b8a9a161fcbc8a0aae2cab08b296713b54cbc8772c66944393d0fe42cb08a1aae286cc89d9d210a4ed6925e418298d62b254cbe9412f25942059916558410ab09a21534ec619632c2ae8b6aa8c185199e0ae638c90b7274398a19865ac1cd631451ac1f47f08542cd727c1f4554505533044e8cf16e116b586104196e2443049f58c13f1cd5318e5fcad93d28a4a4bf19a07f33ea097f27656c858a32c428ca71670b2554c913f13d28c5f9862822c25555326e514828c319a56cd132c58c2c54116314135cb510b2a49b85aab6106a98a709f2645055509f2c2688504b557429c750b1244164ae8a91aea28265691529e8a08c7324f5)
(k 9 27 0x13b2b62fcc596f0fe286b1863af22a45190b1794dc2745f92e10640850d6716a2ceb198d504214c91371634ec8594e14361c7503ad632b260ca98c150d950a31f43256b09baa61fc4590b3265bc51851ac6bf8b0813a428f550cb1af642cc313b1673255d061aae0d354cb5095504cc8adaba32c518ab8bf3ac56d3b0d359d4705a8a18cf4ec65ace58c50d470c75bc2fcc335c3162dabc9912c266cbf97d2d6654aeab627c64d0b0c33244ec2c5955042f23256d50c2fa649432baac84fa8a0a2a8225428c8b09730d5b13e186a18619922761fcb535c3d4518c7ae6196ae8378d20fe49983167162a38731432e62d8a0a7634cb5864a6e07556d392be54d634fc051992a89395b4ae9672820fe339290793ac2482989f5641e49f9125141323eac623409f37ec287531c6b8c92824e8688c65b8c714e68cc5861a7e15cad89b1565cc4fc398ab0c354c9702d986318759064a41cd3715352c54ccf1932a6bd8bd9ae2e6b382d8c119a4dc4fcc725268c7587713f30c6b8a099e5ec9e96728c16cbd8ad9d6a182155d2e252c2d82d99e54c3246b27e5acc3ac69d85a84e9062ee6894511a2ac339630da69816a6192932652cb38912a62a4152399292fc5b9431ae9f8cf09f2aa59c3e8592ba0592c48f15920459d2911216a30cd71221ae5494616e33cab0ab1321cca0951186648324a095d13e1d4a32d661d37051ae614e618618812744a42e92a22428c5b95212a2d5670a9192ae85389509d30c5531c13a165391392d4ca87d28616a949672ba272b8841a8216a3384e98e2965588d112564d33d52f))
(br 104
(k 9 27 0x2aa2accb09215cd694b0f23d4b18a30cb1cc4eace53d394ecae89d9721554e4b894530ccc9791a62fc8286483249d89728c2eace24c22cb1147514828578732fc5395d26e2dc1452bccb2ee4ecbc8a599256c52cb71452fca19610cb4dc2e9522645a8559372f2324ae90b29675859ccb35433c9c98615608913a255673225fcba9052bc9b90b17e6989c859c9b955664b79812bc4c882af2324a585797e2fa4e54516a196162579d60d65b85e53930c17428cc93d45fc5e49d34c30c64a762fe41469ab6a9a820abaa660c5596b21630d4118b28a9d8a29322e482a7e13711e2ac5c9a625c9f8c90619422e45496926e50cc716354c5b8a395513e31d4b0aaa86a2858d5b3525b42d9671865dc579451565ed3909f0c94e4a296b2865043a8b71aa20c9b9670c754c31d4b12258d3b0a30ab34d3307aa8e2dc9c8aaaa662c34d430d316c578ab19233c9997e40430c558a916258c28cbf0c70de809390b951c2e4d309d2aa09e4786198e50c504638ab5743253b1722821acd50894dc4e4bc93b54caf09b93b10154cc91aa51c4ed850af11254d6b32a5ec5d0b91012ac810ab1123244789d0c959c2bd4f26e2caa2850c6f31c5c45d06b2a29d8649521621d5390ab2042bc6485889d102b296b6144e4b3af6342514b39432aaa994275a5e2662766494b32a0a12ac638a9a76758a0a5e2fc14b3254133c5acc30de0eb30c52ccb16b4ec4bd951414dc5c8659aa2823ac658bf31d5d13b6142aa59d414141869daf61964ed3f061a76d080c928cc716a2c45fa821929d8ae95532c5a4998d527656c5c986296d08658bf276a9a1627632c1bceb26654d450578d518e2ad4127e4ec6495b0bf2768095f19e23c978a32dc2d44054520527)
(br 151
(k 8 25 0x1aea195316e27c93aba6a410aa98a98a08ea61aaa0a74ecad986505551122dc5555327a1fc4fa7e19250c9b97328abd835cf559ccd98519e619292824dc4f94f3322a4bc9692ba59d7f1551ea2a63b96913b214349411921fc549675c432453aa2664b8894a825e456d690a74f4c31525bc35c30d5527ea18892ce1fca10b709d35d4b1411414ec5cadaaea76504d9986514d089f8aa986ac96913f4a4276a8a6e0fa5c49dace13d3256b0304c959c62c9daaa5b4b494b28a4dd650284c91cd7302ba9d98b13a64a82545430bdaa23044e9ae17216a7a89f94269a162861062743f9411124fc6b87514166c54aaa59c6495e29e2a662ca09452ee5a4b69992e25e46796f27a5eca798659c54a7228630c5a88116e14315eae912186b882a55d42c20c9d0af1fc4a42e26494b544a283a9595555315d2a66983a94f2a227c418672964ed393ac30cb387f19e56c4d8a914e52c519731ea8098e282998e7)
(br 105
(k 5 12 0x1434e4508499d2156b396b13f1b4758b71022fc8595d)
(k 9 39 0x1410578ceaaa8e244c48750a33244cccd0ab2fc06713aa38a30e61653325439d791414dc4cc299013125e4458950c61d49baa69f82aca38cd17e266ad84892a9f95310653c9ba8a1ec4380de0fa328d52c214c2a4b698f2ad334fc574631061474cd531262c2508999925a4ce8aaaf22669b8508c90b6a8e324ac9632c254d2933a21caaad61634a54f0c119231ca727ca889b86699214e2fc398ab0cb25c5f95d0ae19453ab24dcb694f2c60f24e8e90e74a4164b398219a5aa663545c81cd2904b89f4a4cb13a54c4c8e92e22ac478b932414e9490219a1922ce9d9466382ac9f18e2525f9471aa45a7e0244b195d10254aaa594334a12b623c564a396b59c9d8e94fc5c95726ea289d8bf9534fcb795728a58d511068582853f4e44a41832764fa66b398b26e54427d550ea56c6395d1424e4418a99925b829d7912a2749c93b17e064a7e1d2ad874aba3d48589d074992e0a766444198d35e5e4b084a961334c72aa51c588e730c574c385b422c6394661d292aa2ceb09790795c451d012a21360d505ba661cca0995156739522bc14c4595b0e6519963245c86198eac861a722767495f4fc438bf2166b827e2be6b8af1062d454d3910b2a65045a8932acc78ad864aa622cbb96b5ec30ccd1522fc9d85a8a359cc72c64cca3a52a189c90b33c4ec54cc931a584a294328220c5f9d61375050509f1050a95555915e4dc5b8b91923a480a7a52c2a69d80e49f42c28d4510b2fc5797330657c42ca78e930657c579732a6618aca7a204a18a995f2ce32422ceb1014fc5b97f0eb55435d5b1551ae19257c508b915252c9b93f2b622494aba2aa7496715d3ac325692fe9d8b39371ea22ca593d2ae32ca296113f186aa84fae615613f264c954c324c10c3116274d742cc70a98a95549490133c2b21595543497d2d22e4b394f1024f8349ae2b27485c8cb58427cae8aeab27584ed59324c712258ca1a0a4cd27)))))))
(br 133
(br 149
(br 115
(k 9 30 0xaa8cca625fcaf9821ec6593b0b8a62a78a10fa2666b9651335540caa29373125f8b38b0a8a2fc8297d276595c90939552fe5ecb295d246a389d6a428e5fb722622ac5087d33451cc48811454c429d373722c26a9534f457cb38c155ca93020ae8b2a66608ce5ac5889390e1dc398608fe27e3789f1362666687d049a66658328ab2fce90a927e2ac3f8bf2d41f45a98e13153cb193d1562d42ac7f0bb2ba35c9f15f55c33493aaa26e5f8af8b331d6905c4499822fc3f8cd0d529c2d23a8608bf24cc74c4919812ae4c8a793d2ba2ccc909fa7a176648ab0cd29c3254f0992c45aca7ad20c726c358c113a3545893b29e5a8648f227e3264c4a78f620ca98cb2fc3245fac61762d49b8bf29e176ae86112a264e954455c2c22aebe85daba5b49b95f53c24d5316563c594c94ccb495b04faf62fa998998fe58d450ab94ea88aeb1213367d93053262bf89989993e2fcb514531c53ca99932c655c3e8a74ec32c608574b3a664c42b86d07f62d7d1aa31c4cce90c748c574c908b156324498a72fc4cd4f4fd29)
(k 9 27 0x137266594508d529e1962d86f10620455899172324af8698cb34c4a4a93161ac748b51329b82b9a230ca192f1661960b534d371262665445895516630d451371dca195327a6d84992f196b989f9292d221c5395635454449972196938354cb27e9888b2fc36d570d12be304559ea4ec0b5544539454dcc59432aa4f4a387a8db28e1b6b08cd1164481a6349ea98817e3389d61ca9048d2959c335431525545997135662d3f08d13a1125384c5871661cca9965182554ae9522a22469fa526589e9552a2514b292907aa525f44994712f5cc6593d34c2749f952604c59422e22a4979294ec3445396f0a736c4a4b518662caf92f116ab8b28a88b248cbe97313b4141652930228ab096917e25e4ec1a4d14dcb90a38db594509430c34bc599310a74ec6cc6d8a926e5fca19232d69f844aae4c84e8b49b64fd2707a94e49cc931c2ec51c6995f2aea793d15f13353c53d471455ac2cc9f0b92ae5bc4e89128e6189514336c5146198e0b94ccb59714f457cab9821471829984e9862ec6399628e58c6088b1765f55d5842ed3b0b34bc594b509eb5a6649b94731e18e5ac59a5e0f2369710bb16a2cce90368debe95d08713e4482ec598590e630c5c8ab2de51ce924c16a698979d232cab92a1766daa22f65a4a292728e34c57d6f0b498636897b6e24c4ed4f12736c7493314718e28eb49969886082ba5e64814e63879156305571a6176b1863ade0ae5a8a7afa27c5ac5ad6357c0f64a8fe2ae458b7b0632c34c34c55916748639861a655c931922ae4dc32ca736c1b6b088b16153ca28b94cd291332ba244a88b51a64f49892912a324608c72fcd7))
(br 109
(k 9 31 0xa29766a43b8b53165a4bf82ed574a46098e52c29c478c1162514649555b4598d314625c4bc910b34cc2ec4988727cbb9310574bb18e3249316a61497899ace6b86b8b349d370988d75cd470bd9672a252c4daae2ba9786399e23c24c979514dca19532464c53d099a62b885d8970ca31c5897e19224d3f08525e5742d42cc9388f17e34c548c12ec648991a21d6a08912ee5146b95528e0672fc678429ae5d435d572ba34c9f977167514514c119a998a8ad210a2fc5194316697a6e1294bd592e2b284f4cf12e5bcc295b14648cb895d2a228aab833caba7a9f8cd07d30455c8f2a64a423c9497e0ca35d4309f14e1d46b94311255c1d52331c33c2752734419c438932a61cc0ce3789d13e548a319e24449c599920c949c10c97126254bf18754413a538cf17e3a8584939512526b98218529ccd09d13e304669510c229cb113317e54433ca33445a45eca951d3732c22c448912824bc2a87928e58c9f95b30a25215d2927a514c994312e5649795d4cca889ba8211625c4dcbb1225a97e5c44a4a292a1525643a93213729c378932622cccb05d97e6884cca75540fe9f85512254443929282478c30b31592d4d313713e2445d8c30ee29c999272c44fca31021cc3446593a0fa27e27cb512929c1cd2f12f2242c8750893242348b14730c324948a956c54c5da4e15229ccb31c2642ce518a711e26c9f1220ce648830c950c275731162524b8949a616a1552c4a34dc2d4c7025d292aa5a9272fc0c95d53713a5c4ac9766784e94313622c5d9412d21312822049e9512b25a8752542d4c711e214469710bb2665bc9492f1022cc5a88713e548549122442cc999960a8a6e5a97e16a4bcc30bb18eae84cca926e224c935cf5)
(br 104
(k 9 25 0x1965cc2cc6593b18e938539922a649d470cb1e451cbf09d14132cc195355c32c32449898a8e52c6a97e1929e93b2ae17eaf89d4cc31c1bd8748c2fc26c5f98e458b3ac62621964c4bf13a58c9e9571535049da9e19628e9895729e4f4b1aa20f22ecc30c706927c9d8750f25949994f1722ecb188334c4ec26254996164ad95d2ca55cc0951192b882829b95f554998c32c65c42a45fa622624f85f99219251c4faa22649d8b92ae9f8b59330c727e13e699790d31e451d270ba0d23a8834c451d41102152918890b31464c8b90bb2a26485f9867a8b3819698a8e66caa95f296324c71234fc619572c653d43316594699912ea5a4ae8692665e45397759c6196327e0f22e4f52e65c4a787aa622aa27d3b1472aaa18a0a4e978b393d0d2574bc97529626e3c84e9921554dd4312758c4586497f27a31e91a7e2aea88b1ad21574dcaea5e13d4bcd09532664fc37a7626627cbc93f24e5acb183794b2be4fc9b952276418b925e9884c53313b4fc97ae21372644dc912a2204b08419551221e44093a2d25a8938d231c554a88992d2324b93d4cf)
(br 99
(br 122
(k 7 21 0x554b8a5e574a38931a64f41ae979122844e8979722865485c89f28e56c93a7e27eb08649162bab48db8afa6e948aeaa614114e24e544b50d20e4b4ace0952855d2e25545654709562c274739522aa9f82a49d11aba8564a38b225e2a4d70c229c1c98b0fa27429c69305310a1262274a18cb1ae2543093f17e2e4548da0b34c49e8cf27e284b089d1462e4ad8bb28e554c3)
(k 9 33 0xbb2e6598c32b6978692d65c4b08759362a25098f29628ca992327e24e2e66787f11e19ce71261662a24ec7512619c33d2f27e988ad8e751c39d2912f27c2822244984ca4624e59cc91232ece717f19cb2873a5229c9797e1424bc5c96130254c9193f2b6594948b334c2ba9d830c5753b142978d330e52d3d16751c5f96130213a4ec50a4e14294885126594d71991d616f4ed5d2aa674c295319248c5f96530255d430a91470a31669f9510bb24eae8b3ad207d505534c45fd290c156c2cc949ae166ab854a46224332b795111266cbf9792765546b957252a19960b551caa8b314e50cb98b525e1d6448649765fd5113e35ca59652ae61c658598cf1ae9d9451aa2a43525e49795298aba2aa4e83e89d49c5e44c4a913ab084f97213a49d6914b0bf19c35d2f0956a4c18b519a9486b97f1724a4cd87d0c92642652325e282614a293d2c26844c95f16a2e49da8e608989291822d451c990cb48c4ed551726983a8aa8c916a4f5272da15527d310c95945c9570c94a469a7e30e4bc938b0aba3165d5693024f44482e44154424e62d8948c4c55f13113e51c9793f2ae6046055f5ac14e2baa88811a63045a8a913ed0a5215157c57c9f246bc8a88da3522fc9e9692e6604b58b99ce28e9193b2f249c9907386d0c22e4ab8d70de4a462579544c90a389527a5fc988a1264b08a913132c6253b3360de305270cb2626b82246f1324bd690d75e4664275692ba5e42a8b58ce0debe92317e6245a84499a5d8ab8a324e286978d73245ac368bf4a54159d37))
(k 9 32 0x610fa26e9d84e8aeaea7a8192938812b25fcf522c7489ba7a146438c3ae2544cf29624c758a116b17655457c999162ce6485314b5cc4783e9961614cc204f553c354608c919928c559452765d44ea4e2aaad8aa9d609d5549889f4dc5549b92224e26e49d312b63ad2939c4a49eaae14f2627385c4e727c32ca12b61dc499291923ac4893725c27c54c159290914cc7f2e20fe4a8410da24c1372acbf262518d513a1924b8ba9661cc53c4e8324ac9710ce58c29952ab8a09271921acb88e92524c41462593e1044dc4f8da544cb1311524084f8989969d8518f517e458ac8ea0ea32c57448ca92b2aa89eae25444f84dc9f4c43252909d1ea9385c95724e1ccb50649ea2d48b15933426e514b89054cc93aca1ea19651a765980cb1d49393a598175372a46685996a1ea5f92a1612445c86711620429cb51921d4690a317e1d46a87313a2ac9d86b2ae13e6585499248cc58b9214cf07a95224e9893351c324b082d97e3542fca32fe55d3730a1dccf1561232cc9b1262aa53898ace0ab5544f9311fc48c324559315042095932c14e504c94a416153d554cc27c2657f6342c24f8b38e6b884f8cb25c2fcaa84face45853c99131564659a92f262c91855545324325291a91024889497e09f2a464a6e2b25149b92911a2a4953d426e599592c24ecab98d2fe2527a97156c204999290e613e6584f9d228c938ab24662cad8c958c2622b2a293e2ea4ccb39922d409f58450a662d4a893a2fcad9271612ac6a8655514dd3d04ed3132cab9532463d4bf8811aa56c4f4c951ce74fc262679572763d45188b12e2ca3d4bf0cf62c32c9128e56cc3030ca30649ea1923d56324625c658b0922266aa99e24c50a7e2eca38eb50c33c7a826459c33ca7564448e931e32c9b86f27c23c932529f867a4619c41947142698ab82b2aa96327ab3943129324548c117226cf528e63c156aaa76286618a12b6978d7)))))
(br 117
(br 145
(br 115
(k 8 27 0x16a5f89b14269cb996111a4f45746f5441ccbf08f61c3e88b19620c19cbb08b30c2a89493a6385b94626e5885b8bf18e4e45e5331762d44c85d8fa202458a12aa624a395226613654c9e82c96a6385486a35422ca117628c31c5f9861acaf04c8285510aa275372ce6387d12228c0faa79764a4358832041452a5372025397f15d2c6274585870de2bca28ae96110e4dca12e259c4dd550bf4f41ac3e9552e2c483549b8bb1962fd295442a5011370bf29c3c98f13a3347f15119a354bf8a895e4c8544c73424d43e991112152c4a5e2963343e96127a5549790130c2525793710a2444e9011422a45d9924e52b)
(br 99
(k 9 29 0x282282a18344baa8e689270c22ece398711e29d6714336d3d2f60c08a72cea394f4f55d0e921429ca092629ece8196a08770c25eca988f3028089363c15ea1aa227aa589ea8a4a49a8564b394f5046f5352e2ab86486d8a1544b085b9522a232c549d20cb3a5290e919a0fe658a914e498b7ae620aaba560c62a4378b514e2ae469410fa2ec265011d249c658ab0851ecbf1432b259cd687f28a6249e89e927252544a287b29ca589317e54c9a88f57c9c8b38808a8ada23caa95d282ab9590fe62ca193d4bc06f544aca8e574b39352e232c4f4af31e4e4a088f4ec1a23a8132448a90ea5b4af2be5cc6d93b2f62e54712629e57c584bf25e5d85d9d21523253514f4ac2aaa08aa9925e46d9351723a56f1411611422546a8932f22049594e34c2c8d113232430a8a0234ac265471422ac5d8539d22fc2fc2fd2b2e41644bd470a11d46a83a9a22d424c958de2ae2583aae61d22e4bb1dc2bd7905f0992bc5c84c8fe0ec344a11761a22a85d97e648668a132d5115115e57c478bf2825acbc95d192948132538b50de51c4d8b710e11247943126254af14f312ab84ea4e54c2f23489ea8226c959422ae97a021672bc5f4505510deb9897a565b4a296b2f615e699474e537)
(k 9 32 0xc4945272574a084acaf2665fc6d94b2ea5e4ae9452821722ad5563cac8a98bb023344a285b88f2542ecbf94f33e95905129167021ade979a215e998a719a414ba826d6328a5b44bd5d057936be8d1abe136a98c3a566d82a4bb4d5570db0db152abb5e1452fcb592929e1fc4a8b5266c585f82c4478851012758114629cdb0a093a28cbb0bf3246a8cd172ce85147729e0551a323c574478b253cbf2a617e574a916f67c2645188913a29c770fe1a299818cbf2a64cc02ca32544bc6d8a657823c36ca71aa234a99351525785b0d21dc4e87f0fc36d050771f58f08f2053702de5f8a0aba5149490126a9b95e4acac8c310253d4306d8c92522746a8b90b24ca864acc097e5144e8b9272584ce9a21724183793655c238448d613ab895e0d34dc959291922e45f94f2dc06f4dcaf14626c358a72a44087d51c36c36d352529385b436d512829b8d12e24e4aca7625e0c92769b9b6256428aaa4e50ce902a407a26a299b628c3b95e2ba2521e90a0ee1d82707b2542ae6d94328e2c49c97b1bc36c54a8a0952bd2b0952ba4ac9494f234bf1024ed3718661cb887f0b61a5731b505f9b605d91e1fcbf59c318a92a61ac9986f0d15545bca78d51923445c95f4ed372864bcb8825454a6e5ccb89431d230d2b4f434429d3b22c1572024e52f2bc478b91d25843f93d3024ec538812525cc28222caf27629ca924e5085489599a4982562a537202184b70be51c3788f28616205757474a5623cbf18624e51c21c6528a4ac9c89d186404499a2202458959aa5c4cb)))
(br 147
(k 9 28 0x10113b2cc738a10a11fc284b4959169282ab89ba6a39c4dcc90492d28082e9353324a89a9966389a946166488a089a9535a49b93b141324d113b13b4dcdb12b20a19632432d4f0992cc2452b4d420a9594214226abaace2564285a5354bc4053b0b32564cc68a6e1574cc429b626e36c82a86338a1a52186142404b72860d532d4727a57c29d730910e623cb294526e5e42d57f0991962d44093d2d2808c939c54d55098966978852ae133186244c888112a3346a8b91329a9691474c4a1955142ba8429610de2cc2aa808ee284d10588c94d5591354a455cdb1531594d450c739352aa958db2529d8f20c74c4b59332be2ba2baa99335549d9290ce17e32c9493b4d451d430c73a451c911352aa664548d128e504949920890d61ce57cb108f2d4648994d4c787398e1966888115618ec18851421bf2fc5887d2be284518b71024d5470e718eb58a38b729c2cd430d14ed01063a82286a393b5fc29e658c717e28e4c8829d220a4286194250c53d5717226a2e5651922a6c48829571ce2244c8c960439c638b3aa6808c1afe28a31d3b4ac4f4989b64584396221c5189526e658b513218e828599562ce2d53d0b34bc414b927629e2025998626e488d50b73241acd12522a639d4716b0cb51c9d95b26e096aa95f10a2849494e18614e4ec9f1921865b8e73064cc62cc28d126e57d5325e14e37b362762dc979473a460ca0afe18e51c9da8609e947584a909aac253caf98111231cab9655a455473aa613d4d5011454ec4c89d972324414e94ac1dc2ce9d93e30ca983796e27695895aca3249787f36c9d)
(br 115
(k 9 26 0x49a8e6a9332ba194aa8731022544f4c310e152a5827d472649b82623493716654d3d332164a894f13259cc70bb14f31ca59a90fe1945396326e4cc3999a2ae4ccbf1871674cc668bfa7a644a58a3a6e0dea795709d6243064caa2a28aa93d16e2e6499530d64cc3e91219a51ca58998b351443aca2762fc9b8a91474f4599333241422bc0fe50aa2224c70f22445886395219431c730b1152c48b49511664e816ea894726537063a622049b8fa152264d514716618e5b96a97830d2f1665f4588a713e2a4b09372665146aa7213351465a6655d531476544a93d30e6144f5a932260432d692aa30c4e4cc98e116272a286ab0e554a71c13524bcaa8c730a9b8c286aae2b08639021aa30d8913a22454d5d41458424d453224c46388109892f6a4575613326a98113a15d54c57c930792cc9c93b34620d6909530c6a4910a799629c5d8b315e2fcd481b4a92724ccce999354b114f2624e4638c340457c2ec54ac24ccce9a70a24bca790162c6a4b49120cb5a49d98133a62c988b4b466c44888929e164aeaa218659c99939325350cb2965745384f89d0fe5092f0ee2042840a12ec9d30cc70a5996548a79923064cc5d92f1861423c853aa258ccd15f2d422caf0b106b13a2046a94e0ce5b8a78ee16e9786195e26c648bb62c0656741e4570e631c379631f4bf05aa6616e2d4194a933422cb12d25742dc5f8ae09251ccb0cd11a21c4995d10a2a4830cd2842fc731021522c69997616a22c658a910e1dcd51731166386a95e32a2d453c952ba9784a8870af24c9787728e29cc34c412a5f8274b74bcc793314e3544bd4f0b127c29e9799226653d370bf2bc52ccb2cd29)
(br 153
(k 4 10 0x4e4c0aca584ae9471612ba254e928a5549e901)
(br 151
(k 9 26 0xea4049a8b916a51c448951a62ae4389d1b668c51c9f15215f06731c3d9422cc5c8b192a0b330c9d0b5334548274c31e41329d9a65b84a8ae8ee0ee4f9431a634819d632861e46989d214276af833a6e2c45d9470ae0cecc99b2961666989d28c13a638fe2b62ec5196328630c2f9830c31fc4f94b0b757c4dd471a64d54f0b50b296a63831a9e28c9b0b916a2ec4c8890fe1c45954f10a21c3d8db14f16c2d4a38a9574575670bb1a42a2618ee1666cd5726a4182d4ad8ee51c3f8bb1b61a4a58649421cc698c363c15b1dca88c755c2a46328628c21cd30b3334398b117210a6197e1124ec5188713e1e4548b90c751451d311b61b69c84487563c4c46926a68850830c952749b89b17e1525c8c918f2cc2e44caba1666d830db531c544c7ace2ce20caeaae17630c5c8db2c42da19420c324db274c894329e2caa2aa20d32a69ba7232a9e8b4947354ae815c4eb1e9885f9372ce4e4ab87b2e450c5998e2c6112a895b362404649a930668cae94f322594bb8912866749ca6a05255c41abe0b331d3b3442c41bc5ba9e36c9b8599929480951bc9baa268ca78f20de7489b8b22623484e8ca0de6382cd5d0872c4274954a44dc639294e430cb29351322fcafa022622ccaa895272404c7865122c68b92d4af)
(k 9 27 0x6d80d64dca18749320d661b5e5797b296a38aea7629c2d451c2029d95eae8b9b2a0c92dc6f13e2c65f8639a233a618a8a860cb2ee62cc758436da35bc5755504f99659c2553b4c4276a187b2e628c3a4cb135286624b895559c50d3167c2fc36cb563c16e5f84c8c733e50cc488b37e63caf2de404b8865a6230d530b70e951c6193128654cb38d15fc2542fe50d3b31c31cb32a6654c797317eaf9390579d21f46a8c919a142af829cdb2fc2842c26a415e5aaba7496928a30eb682bce96743f8afa6213a5747d14329c5cccd31c5f94b51c17ec3b1e07d4dccb0bf22d291532722ca15d2e4658bf1d2b08631065c4988a3286a3a0a0bb2bc6593b3461ec4e87312657c4d45742d474a6a59ca595f19aca89a9862fc15e9a9a215f30ca59372aa15e9a9670af67c186afa86276688579961065f8b361c4a5a331c51c51d731472bc589670e61b6a185797e21cc78b329c3c88091608b10657c5bac230ca19392628296355c6b41964a89934cc598e28c458b333e54cb195f13e7498332259ca585197e196a19390d54c427c830c716632c5f8d116222c5384face644af0658b70d327ca98c90c620cc18a351c9c9432c68285a4e928a414a5b1e15e2cd570e930d4f))))))
(br 151
(k 9 29 0xa74e4a893f4ad3f2b66546197b29614e5d9752ca5c4d19791465bc999590998aca725449f94548c21cbb29661c1ccc3256a98a8aba25cb32d22aaa094f06494115259cab8a7ae64e4b88ca95d4ac3592727e91895a9629e49ce91512042cd5914f24e6186a9454ccb4a6a02bd732b619c4e9360d66a85b176599371ae29ca794101d1791aa54971051936b78951d21aa35899aa69a853cae9712b29189d1ec2ec5a95d3124fd2b0a89391763352326628c9b9011ae59ca7a8a2a635c48d5b25623c4d8a312e2ecc32d29e84fd592829d83a45995526e52cad89cace256c5874b2a2249a82ecdc966ac8ad92b2962a49a97328aae83a5512e25545194b53c4ac7d15931a4e4b893f296a08b9a4e14607e4e8af27e2da9584d8a7a565d8850bb2244a8a7859932548338aaaa25049a94f15e2549384a93a5a9374045044d851a9e1f45a8a928e2a27493928a5643f8549765fa464ec7a98e26a2ec6393f2ac94931)
(br 145
(br 149
(k 8 24 0xc159cd58d52bccf8430c22ce4e88916b24cc986b28e1664a4e918732cbd87f13d12a1291d2458c918e24c80894a725986398326c5acd528e32c0fa618fe9f82cc4c8c8986244448609d2166548b54fcb10539860ae27ac58b715e264388c94fcc9845af6116b196726e142408a9334312132ae92931c448b119a2a4bf96328e2a24a44a8b11362245495e64c5b9a314e32c1cc7f2725f8aeb06644c395358417f2a6b0ace9a8b3ae267c5c50108d2ba61cc193733ea893b16b4e450853a7a1664086b14f2d66689493930ca385f9d21d230e6687f3426385987b5ec5a9760c90c331d4f1510a75853f2ee16ea38538fe32c5d9570b1ac2db8c78c5a9e2a6b39470fe3d4a29571969484fcc34e42525f894aae5dc8098f1d22649c9a36854b)
(br 99
(k 9 30 0x4d95507d23c37837ae22eca31062d461c8b0bd93249c508d54f43787d16a2ec66d292c22969c8ea2a4ac82d5670ba6789c93a24c33c20d6f2f64a4a294b24ea99572cc2ec59c458b530e2ec2054f2cca287f3a42eaa798613729e599610b3554ab9670fa2246682a29e93933ca087d1126cc6089328c3785f0fe4ed3f02d9532e2b795731249c3489d2c22a4ac9452964ec2f85727e33c3f88f1d24a830cc90e21a4409591373044492912a5845a87d2729a8b787729ea38146379521f49a85927e1d459c9a9473a49493932c14f26ca307496e5742dca132c4c97312712723c4d83dae624cb30fe0d52965999e11624c4288915255c6194712a11ea795e27e59cad88f0675bc4d94709e91ea783a95e2a4b517b1662a44e95312a2d4179392ae1fc6789327e60c1ece90b359d370cf196574519391661fcbb40456c4c8a9141334a28951aa1364684598221c0f651a6e0ea4049c9411123786094726a3e822c5911e578b509315e28c6489389b2f64c86f09324e5149a93f22c5547d0b5254549661fc5442248b2ecbf)
(k 9 34 0x792d4a31022c434880a7a284749291820cb4dc2ec732ae9b88b29656c2ed4f2de26e328a119620c32c6095711652c579a323c404c94d49d96d17910158441a7a33ec882ed615c43249d0a09766a83a4bb20459c6a96f2c2ac82829f9a127a205375144d4b0a5227e2649d9452b252c998af2b69c82b89b8e622c9d8af095275550b38bf26c1929b8e90da4f4cb10122c498812762bd8909c97e0a1234c915e304f513d202505472a458cbe96128a32c9493f24e6182969c84d8932ba55d59404328b08e632c564830b78af23c499521524a854a6e2ba1269b92226e748809862ae4dccc902122564c11371372c23556f53c1029e860a6e5d85bc8f29eb8829c5d8af4dc54933116648938a9101354a793719e3049d0e95142ec57a5207512630c4f4a796f33caf1621dc1dcbb16f32c7485d95b0d61cc2bd3314f61c298c313c29e678be2c622c6590e1755049a94531a9385d8b9a4e32d011511eabd84583995e5ec9992716224c5d97e29e24cbf89b2dc2de49c9c893a6e5189315e4784e50127aa585d49b9352665b4b7a022bd5754c32462454d594f4b085cc9d17e9c84e84eaa63565f8b0b0e2bd01053d592c69e9aa4a40a933c649364a46a9392663053713d1222e68093749c4a53b09e916554519391aa404cb4fcb3)))
(k 9 29 0x9b9611ea56426e9da022fa5f882ab6266b589996a2c63d49910130c4f4514355410d5152665590658b1404204a29632a5610d766c564d4892164348b795f2253328e5fc4ccc92d24a411e5fa620da27a2c265a663249493e266152b096916a27c255313a415e1962ec648e90c930d3d156ac9294ec4cca58cf15e27cb188930a5855316916a5d4c09991223248096115e274a0a6e9a8ce86a827d0111e6644f5590a251cb095314b3a4cb1865bc4092912a4dd351eaa78182ae8a90aeb1e2ea4f95b2dea99962023986f1862de3b8831922d44c85d8cb2cca799915e63828e2ad312ca2247495b08b18e54ca3a6a0fe5b8c92aa4ec7a898a5230c5e53d17f4dccb4fc352b08a29d217d5cc2a5631225144f8c726e1bce927a2d4558a79331d22ada95853502ad3116a575616342c674b0a1d25cca58ab27aaa8988e962416a9a95d0b558c3785497e0d6156a395e53d690cb0e6354590b50af3a5811551ae52c122578b127a2849f885312604aa88d1027489d30c1d44f94b2021642ed31302274b31615942cc4d4c3145304668b10b33544d49d3123c84e89e9370e91962cc5fa6a60c3a45fa8a1353a4491451e4a385089f29e2ccaa8fab08658c319a355310bf0bb162988c70c24dc4e952152558aa9474ccb2a0a106074a9e5cccf86b17e35c3a55d5853515615d4d46313d6445ad810c20a92745598319a5749b97d296999650b09d2aa8a99470de5958908b0fa8091218628a808ae9472aa5149f27e9d8408808c351c4e86199a312a58ccb524f4262a39a90b21ec5a94f13a548b4b5a614ae98109d3a45a53b1811bcb293213d4045a5473252b)))))))))⟩

theorem closed0 : ClosedState 0 238 (0x810040014000000000000000000000000000, 0x8000251b5028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x20012040014000000000000000000000000000, 0x8008251b5028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x20050040014000000000000000000000000000, 0x8008271b5028000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x48040014000000000000000000000000000, 0x1058b50b1028000000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x40008040014000000000000000000000000000, 0x1058f50b1028000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x40040014000000000000000000000000000, 0x5abd0b1028000000000000000000000000000) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, false), (122, false), (128, false), (143, false), (149, true), (133, false), (138, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, true)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, false), (138, false), (150, true)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, false), (141, false), (138, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4.result
