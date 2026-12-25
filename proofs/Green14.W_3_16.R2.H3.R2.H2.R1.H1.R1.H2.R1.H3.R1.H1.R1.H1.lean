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

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1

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
    ClosedState 0 238 (0x30040014000000000000000000000000000, 0x8000050b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x20040014000000000000000000000000000, 0x58950b1028000000000000000000000000000) ∧
    ClosedState 0 238 (0x100008040014000000000000000000000000000, 0x58b50b1028000000000000000000000000000) :=
  ⟨(br 103
(br 129
(br 139
(k 8 31 0xac84989e9a62ecbe89eaf2176268890bb2c64fc4493e5c82d459880ad24f85c97656c658d10d2224d51012542d49109f20cae841a7a50ca392f08361c9f8c30c62ecb50b92cc3f96d099244938950a62244f49a95a21420d3917525c2e52104196a6a85c94a478aa8b905708f2aa5c8c09322249ea6a27649c979332dad78b0a86186b38aaa420332e43aaf21351f4a51990b9484ad13327a2ec568812cc4f49d94b4e43022b6cc8b2a7213256a6a204b69211a25844e4c90b316aacafa26630c9d8552b633e6888128e2445d8691125ccb08b53549d035aca4bc6483286b2765984bb125dc2d4690cc93b2d4b68a527c2e49314b0966185b42793a1124f8b314a5d84b89f14a05e2cc2c8690a62944491e24c4ecd31862d84789e96a6d98e061c9923c4a9794d4cd)
(br 147
(k 8 29 0x14c9784e8b92ec6386f09534453c9f93924226a9696920a6184a89d35429e5691e35c5a97618c358acaf662c4c856c9d1325996712a64c1ad6b14a1cc11ea39560b52ad3f1471865cd1b09d11e1cc358991ae2945a811966a688d9b6c184a864ac22e45284eb0627c2984e95a1a29c8c18db0a6584b513c13c2ad8309f1e453521262668558cb12e31c6a95d55409893abe95a664ac8d51435844491b0b5266a68a199a165112b18a6a722d6aa86aa022868d8bc9394bc60d6f53c7b04f9122ac53cc916a334224790349565e5390bca9e554b087930c2d49924416327cb5122324998344ab2424e8c32b616a4786394a186658a196629a5ccd71591a22245c89d4b41325a8ab1726fcbe96725c59c4c8c31925685a9792624fc568c92b2808908c933465)
(br 151
(k 8 28 0x15d5a4ac933176224ab1921cc26461933274cb82faee16b21ccd8f610ec5ade53c59834d510924c4124a89c13522e6bc8b32862865599b262cc85db165c81329895f2d64e4aa8d311250c30d470672e4ab29e1463d89710eb3857d512ce5c8b531a58cb29591462cc828b3ad6cc8b38d65a4b695d2622dea19a727a62d7b16f16f1dd3b0b50a509f2d4d4a8e3444a89d8ab2b22249d0bb15c4ecd30a51862d45c9a90bb51cb389521cd50ad13a2d49e85729e4cc6989f1765dcdb02ec9753c6187727a29e2cd2d26a4c51b18325a58c1dc4110650c6bc992ce2e6cc8d305e1842c65d8a616b4b4651555744485c8b553c27ab99472864c4b19a215525a5a9b62729d84b54f46c27c5da0a2864c49c86d8a62cc518989a2236a793b0b52ec34c895a4c7)
(k 9 25 0x9718ec197928636cb894d2d657c5a4599432f2555652fa1022864b84b8fa17d4ccc2a7213a2e57110e52c8086d98e30aaaaee2724cc6394b2fab38a595518e5b4a18b32b65a44195f2fa9d8cc9616245653d08718e5545e56735450cce8c2aaa56c31d6b2e620c9d97913b29632d675bc086438b7ace56c6d8bb8b608921ca30831aa2b4910d52ec668d78bb1b6638a197911e4f4974842beb294b2d63449d94d242276638b30b94f43b97946caca62264568bb11229aa18c909f58c58d6917215aaa9852ba594665511330ad5bc4796918e614aa8892b60fa54447943372694af9551a658cae9692b6b0a6a2aa2ea61b120f29e85a56126a614aaa7615d2cacca722be584b296d2ba50cb382393a564d50bc8d15bcd39c92ce50cdc84fabe2be9d9891925644d5690b39aa9c89ab3229e99a422762761f55f1862f29e830d352646b95120a8da8e1aa12d354559612cc6b88512e1561324f8b332426251a3613a262a388729627223c9108746c4b8771ae6184f819d8330cb90d726a404be97928e584ae9592761b6e295529a4f49c8479c54c42cc910774cc0ea498d50db27c398a62622b446cd73164cc9d9861865196a098986a3965122354a18a52ee2cc294871954b42b4971126984789e9561661a51b3353f))))
(br 109
(k 9 23 0x1611712c22869993a3349185b89d95a8d8b08992cc25a5848d87f2ec8713959c324bf1671392ecb50650832dc6491b12a2249182b8b52ec4d98e0ad2ca2422fcb51a416a2b4694cc46c90b122c28582cd3327c3242d89b24614c2389f16a2fc59a9e09f254858c913653cc70ad0b719626c59863a46c184c92e4044889f17e34c3e8c921c53c9985b93a27c3388717e31c5704e8fe1564b91b3453f0a8a362d498959272554c2856aba1924e4aa9433165585d91e16e4c8a88bb2461fc9c99a16e08d8d64b96a62d3f0ad13a698a892d4cc0ce6985591e4cca78b30eeb384a8278f529e1dc3296a23c4d8892363245d98e97818d2b4299569f8750cd236a18bf1392ec408bcab21e4a785dac22246485589c9062044487d1394d4b1820d432ec53cb711b2fa3d4b090b2cc1a5212742b4ba93f12a2de4e8bf0d793aad855ac22c24bd0b5542de4e4aa96a42c5b8c191263a4e0971022ca2ac991764e48596a3241990ca5456f27a5a9af0a65b42d51b4bc4988911e1f4d709c9232b21c91e449591921f49d1334ec274649226243242aab791e978be9025d8cb0a795513d25ead93a5b85692f2541764e9a218e4c89b0b715a6689e89713a1dc4995b27e4cc488ad0c72ec6b9612d4097274214c918e4cc3f87b102164688cd2ec6589515c5f89c959242334968c927a6249788f2cd17)
(br 100
(k 5 13 0x5acc712d344a394d2724842754f0fa1566686897645c9a91b)
(br 105
(k 9 21 0x1a48f4fc42d2f2fa13228e5a84cc298ee4bca18a34fcbe8972ac334a50b53544486a97e0fe2f23488958423e449762be2d46a95d25a50c2dd1b27652c0f25a8991562fa5b88dac22362c8b94fc244668bb0c24e4a5a6612f5e43b8ce236b59661aa2ac3c8892ec4b8c5a7a4fc5187313e244309890ea2746a48919a5a48105c96a21cb5966102224af96946c1e456881112aea4213a1864bc11c9b16628c8d87509b2948590113e2ac990b91bc6a93f2ce404a393252c2f8850d21dc16c83147294358419722164e82e54746c5596a25e25e4d8a51462ac4487716646c5bd4b2461bd6b09ea721645b8971362ac4084d9722949f889484c703f93226c51cb092f15a26d3d0ea3324284c912102be84da42334584b79472942249f12224225e5b8b50c35e4598124bb2e4484692742d45984910a4b45d8418890c62d43e8b70f6214b915d10a4b599122136c485909d1a4d515928e50c9e8730ad26c618972de2fcc295d0992764bc9f9432962fc4d84e95a18cb90992944846a9013524f821499166334488b29c89789710a4e43f96b0992cc2649b0d629420c6720227c20c4e8b614c2dc8931d17)
(k 9 27 0x2644f51b08d8c1a7e4c966236249210d216c439590b51fc4848f05a92a1dcac9391963c8909121b416a5584ca36224912c224c0a62d5212c21b4448770921a4d50999665c85f8264a30ca244b50fe5b4132938f632c9f02fcb50da204448a50ee90899172428204b90f62364a9271061d4528bf1121b4498cb25c16628d3519624c0e646c5196a1461c95621428c97151484b08b28d21644495a0fe1ed1711f035481224204b945cbc85c96611e2cd390a31f427a2b52130cbb1590c72aa30c9984e85196a4f84f8923353f10658c558bb15a09d12e2b53f2e427c668b213e4485184896625c528ab0921724089e8791464f8ad0b2102348cd09f31c49cbb8c73125e49697627e3085d91290812a559792d653c9f1662fc938aa96a58c6a85aa0229449c8309b2ec44ad20c34fc5f8c72464b4b28a513a23c5ca7ecc8752aa156c19af2da2445687b10627e4d8404c72cc62d3329e4c84842a8b513a638cb10a53c2c88704c956254c31061d4274b317e27e49cb187311226c2585910a5c8ae89d2ec2744b4992b4d10bb35d0b)))))
(br 143
(br 117
(k 9 31 0xd50a8972224bb27c27459866cd690b5c4971aa56cc39515f4489aa2242e88d2aa114328751262144c8a515a2747f12a17660845cbb21c458cd01e49cafa3344886f2a222c528c127ccb01a24b86586627a4393a1cc4bcd50911fc52d632ecb386495a5443c8cd0bb30427c9513220d6f0a10cc9391968b8b325c5a92334c4d42723349f1823251724e61cb389911609714a8b99634c8f17d0fe14f1e661c5452f23ca59331a634491ade22cab8b32fc2e413a32455c8f2725d84e9a22d44589910659c3284e9a613a5684e9661760cacc97208f5bcbf27da715717e3545983f8d52e44393328e48d3f08b93a344668670f261cb589927e2842fcc12a22d4b386a9a65f42fcad1171a22d4be8ad13224c4e8850ca60c509572ce4fc699721964585a92ac5827cd104e81c9124f827cbf2e466ca389713a3486090226697a6a1124a8852aa2941924e8610fe2144b8cd14a4c825c669551a6324ab90b5f4b309535420c598952d4478932ac2ac799352ca2d459a362d61261552ad3513e13e6092301953525e554ab2749914213224e9a92f2e44d4b31355ec5d824e40a8e114a793524626a4e832ad626a3a8b29755ec5ac2b09f20c53d2f1392ec4bcd52d42163b94707f4e44e49f1120ab5acb4a6a2d22d52f1572daa785a8ab25e4e43f88f1962945c88948d670858c4a8e32a422ca3544682745727c508919392425d89c8da16513e5593228648cb916613227c3a8ac97e2e42ad011662ae5d8c942c46d2f344172294354b34f4da89eae6664b497d13f1769a9231854bc4c8a11632d4344664b327a1843a8d51762d53945cc7)
(br 121
(k 9 28 0x1532ac8b9312f642cad8cd156254338771422246590b34a2b430c3f8ae3249d0da16530caa8bc99a53d5313d26a5549ca2e1320d2265532d53f06588325c8bade13a0ab0de5b8912f215c4ca7e5549196b2de3981ccb52ae2acbf0b30c32dc30d1717e5c82e4598b727661caf92e1725f8a999669c1fc398cb17e55982045aa62e4b7216b182d53f22e5acd397d2c64e4559ae62c2d23344caa65f41a2a982ccab0ea668a9a9e554b709f1cc334989592aa1ecc391e13a64855898a0208b5f43d88f29e13e6593a42cc309f10b30c648d12e453c9f8d12e657d6f0c3216224d749c4ec30d352be5ec27c9d935346172c796509f6143997b28e56c409a215f27c284688c115a544a3959262b488954c1869397b2c64786897e16e27d710ab61c1b4af95153c2e4b317b0b911255ca39ab0de9e96929e39a62d3908f61c304bf24658d172ec3342b49d1351012fcb51122a6b589fa9e26ac393d02dd352d5730558fe2744998911a264649710f6224d113126a2245f97612a2d45990135d1b)
(br 107
(k 9 34 0x1329f8b72c6112938d50ab2a234a42d7928e172c09513462cd573365a4979432fa5549aaa628e54cd18752f62ccac95726250d2732a1862f6a98d6272c384f8c34fc4e4a8a7612e6598e08927e2849a87f31c3a8cb46c264910de26a3e8afa6613e1fc858ad0b94ccd30d515608a8d8a383c83f932618d525e2849d98e1863486397205b8fe618d327c34d7b1510ab2550b0ea1162cc8088327a13e6983faa62ac858638ea4096a054d9730cb99422ac5f8750fa22cb687b16e354ac8931352942c8c11222b4449332ec5e48d893a162946585aa662ac1ac8b13324c698998528ad1269e8aaaf21a4be8912ecc485d8458fe9c85c8930b927c24cc13122441fc792722685689c96a3082ec26af242ca889315a2042498d5a427c858d512a4f4498ea32427c894842e4564b188912a5a4aa96d0ea284931862cc1ccc125e5bc5553b0f632c48858d392ecad89eabe2c64fd530891766a85f8892e65bcba93f2b24f4b68cb4cd17)
(k 9 32 0x56852cad9ad2ee46c991061b416a284c71562e44186d2fa3550b28657c5452f0f609f4fc988d52b65ecd69890f65dcaf92f1765b8918debc84e8ab2b64e4a193f28e3545f8b90b531c1325b87b2ee1bc56a364ed350c5a7a5645a5352724ed2100d25a93e558d50b246c5c86d12e2cc7d1210404b72b213e9d9651724e88d5f455cab17e4bc5cc449aa1729f96f2369984fcb70d518e48c9986b0c22dc4793d2d45d85590b1aa165211332e4c490226627a4c46696f1962ec41a1625cb393b2be1bc3d92f26ac38aa85546aa4259d7913248c979331555949d96d2ae52c2021724592f2dc668b31960ee5d85984b9765f8508b917e6384bb0a9c8638b8972c480ca4053931c97ad213a15a90889172ac8c295f27652c6a8ab8cab7852c176acade334c493e1765c88b08b1aa5f947296304508d51962d4d698526a4fcac90533650c91b165bc9793b31c4e4b34f45549a88d2ca4bcc48b6b324f45656f2023548145cd312a54c2fc4a87515a0ca20231c9192f0cd27c8295625e3a84f96618e85880a2e18eb784f812cc7264358a111218e8085a5351ea5d4a693d2de4c4508921e44293a15a2663c9392d41129a93113a8d84f9392fc1352fc8b932234558c71125c9a632412e224a39590852745c85934c45c5ba722fc8d8d52a631c6497618e27487344b585f8d153c3445d89f93e49823631c808c12dc6696f2422025f8568c22364b89121628431c9f1aa12f2764f8b92acd30b70559a6808d609f1732966396a1b41a4bb1561025089ca2e07a956388850f6688638992ce56c3f91b16e1a43d86f27e344479722444e43f9512de46c479212b4658951924e95316624cc3))))
(br 128
(br 107
(k 8 23 0xc92dc5f85098e57c4095d0852ac4787f2646585098611224c618ca17e1572fc2b90327632c5b8c313e4592f2be6a82ccc72c21cc5588910a194408952ba4b8618bf234285171032442cc7d11716640c4f8812d257c658910fa22e458b729412f2ae50a7245c8d834ad2354b08bf2b25d828c9e9593546491b1b645caf92d4cc2ec3a9a613f2baac9851311335749d8b2a7a206478ab264b084caa20c74d4478b316e3544d4bf2863089a84f4810c2754b393b22e354b095d1e555153276544a19a9332be89aa5a1160d66399728e18e308730c75bcad93b09f142114d513d4cc27c184c72ac31c5b84513e3545089a9c9890951022e6988490952fcb092d5a45cc638ab2ecb5)
(br 139
(k 8 23 0xac9030b9a5e5bcaaa7252c9f9472864ec4f5333321b6b089c8d348c31cb7afa1962752704bd0316630ca58cb27e23c489332de2661b4978bb1a225440cc727d391126a848cd31aa5f84b93f2aa48cf3031cdb5c4638f52cd790c72d4658a515a0d32d56f08f1242666d8d214a6a85917627cbe92b34c1fc958cb31c5289fa96186a78698ca27e3992f17327eb78ad16323c13ab78b998e244689b69c82ed0315a2ccc90b193a0b74fca194729e604b7927176bc89516a57452ac216e604890992fc2faa58cb176324449633cc2dc619029a849c4786a93a31c9794b4e49d9752462fd53)
(br 99
(k 9 31 0x48c97891af24d440c545352da5e4ae9432fa48d9909d6044ad2712f1352625a8c21a668893264b489889aa0649c2dc2d5034ac9689308f48c4accd88d9063444b8574bc3682652f11654c499660ae5f8f226a127285691a44b5892d651cbd9672ba65c9383f9471a260cab0592eca18c5aae28e4792b40ca592316e2ee48d3f1232fc4fd6f12322c668934e407f2dca113a2fc9783f9862ecdb0db1a22648905d8db2a646c348891a218c4a8994bca38958db26c5184d49597615c4a8990fe618930a1176274b70cd48c4594b08b4fc5fa9e0c31510bb4d4b39430c21d44d8ab36c2cc994bcb589a8862de9e8478d624ca594d135156a384ca7e22c6899211226424c5a8d51125589f2944acac84f52326427e50a625346189f93a3346892d1924bc5289528649d0b0d09362545089313e36c368570fe53c4582744789b1422543786b2160824996a36c2d4b71e427c598d12fc254ab0971421485f92d2965284281d493a165a8b70aa8972d45592d2362dd2f097a165084793a2a65bd4f12f2aa42c53d6f594156508fe2164985a94329e574bb96514a10229e4994d2854714725e42c4a8ab25a08c5f87f27c53c571393449904f9421665285297e344590bf0a14e4688d2092554890a116a3444088914ac485a8712b20c4cc9711362045988b0832ea27c6d8571e44e8bf04196a6884589d2ac2d42903a96a3343088113a1a4490bf2242d4a785702a5341594ab484b49a9664ac9e94f13e06a4e86891211e5b86b06d284c905549d1422948595d1bc5a9767583449f27e624bc8611b623c6686f2ba29436d4f1762fccb)
(k 8 29 0x26613e47966aea629a94b25a224be9d65849191b15d25e95839ad627e9997e12ea788da8e28e1d65b9561e6858d309f3544e85b9761aa6582cccd04f88b2d2324ac9470cd4c42c8ad8b52cc999612fc4492d3ac958459962564bd1b0c92741d65b9760b34c50b1aa938659352662646690224e4bc49c9c96d2b64eca595927a534599672465f4b794f236799432162746a9a205da6a46d27127344598cb1aa24e85986116236135274c317e2447598b1324fc648d12d64cd2f09121c274669565bcbe9611a66d903))))
(br 133
(k 9 31 0xb54fc9786993e344958931b63541a26985083a9664c8932c61a41326d93e2ac4ac1e49b17e48496895b0e5644e8974fc3b93d36c1e5470d30ac4785555d1594f4a6895a6218418895b5a08ec2895126274969325a86d89513a55452829956448698479462946686b2aa55c498951422cc590bf0a696a958c149c51c688b52e41d417e4c889352979732c222c2d53d29a2e44fc4084faba27451d871660cab58b91aa9886089f1644bd5705a93e53527052d6b27d2d24209f0bf2653106a4f49695924208c2386b0a11e42c8b9166689d60968a55449e89d2644f4d12424ec95927324c706992d2629f875a424ac6a8db1263e8978b928625c49a6612d2625d46a95514a23c4b9d61725a89ea421669988b25618e6d97618e13f0c734cb55a41e4c10c728c31d59026c7f146639321649989faae2cc4189115a256498c917613a93863ac20d65c8ab0a1354c303b83aa4e9f86728e50c438c32564bd4f0c70ab3344e955176284528b318223c4b8ad0ab30c998c929e658559872ee2e4f304a85a8c309e67c39aa24f4aea5615f10aa39331721cc55d3d27cc797f0c72fc4795912e50c2241cc959721f4a68bca865f42e4a6a7666427a5ca6630a5e5591922aa574224ca9551925e5575a5210d398e574ac99910634e598b934a644b9861b16354af8bb26697855d3d2664acdb06985c96a54d5704cd5f2c25bc55969186ab88f2ec6d8b794327659c9098731d2d15d27a6d4d397d2c22e45995326634d310225752ca2d2ae8990c75acc396112b4c54716616a998a69b60b29692f49cd7)
(br 93
(br 107
(k 9 27 0x2b6414b89350ae4ac9d8459565f4598c72ca2245f858d394bc25e9c92b10246c90aa216a2ca6195125e4ac8d88151c2b55f13924e4b4909350c75e44099945cada2e4b49096512d54c9889723653423cb088130c51cb50692ac30c5a8bf31c45c4b89228c31c39a722cc112ae83496a15a5f8479864584091a5456911729a4b48d93d2a218e9c97925e2d4a50a50b209aa2e22d692f24488f1462ccd50ad20a4d4cc8490b25d46a97910328c599821b62fcb08c122e2cc9688111757c8da6628e49c988bf1664b42fd3325e36c3548908f45cb089095625e6382296aac8294ca9592f22849c88d0da9e87d0c32ba5e43e8af88b30e234b19391422d44d51c4496517f2a650cbe8895448d861a5a11628e818c70f6225270559165f85ccb54bc2ac2ae51d5d22c6193b25e9589d8438ee4f4d19872c224cb3040c93256a393d0da4b42565f95613c40d6f2762cc97a6612b59434c771212721a4248a125a1b53d17e2aa4f44995a25a1c84b4a522457c508bf12613c8f45cb9)
(br 139
(k 9 27 0x16f29e13e13e0ee79a6a4ec5745c89d24255c469892b2699392daa38ada4628e27d2b1554bc23ccc94f2a64ed2d0b18d32aaa38a3a9654cab879a4e26a6392f2b217296aca13b56c4854f121554575af1221ecab9392da50c3544b8b92726989da5a28631c9caca4bd030eb2c24b49793b27250c4e4b095d1664b42c87f1aa2765c9a699822c9b07327c6489314a1dc568998b25545992d2b631c4797e29e484b782f1820d64e8d3256a393b1a21d4468a7a72276528b0a0a21c668a11822d24095311e31c9f1533cc34c6a96113c5f92d32c32409d1a43254f25c4696513b2ae4ac8926626aa18b356c5f9892b21649c8c736c25a4849993a4bc488932862b25698b1422cc5a8338bc94b2ae4e84e8e64b4408a986762436c68ab233419aa998275854cc103a912bc8b3142294568b51a23346d8b940c54c668b30fe2944598b0e62e44f8eb4e42a6aa90524652c5b8c930c03140d2d20a0754b53912d36c55c5549d484485752ba32c2e4551554d41d45a9590fe13a75a462aea584f89d2722cd2b15722cc70a5139274608b927622c619aa14b27c5c89a8a991e4b98f0baa42304a19572ba154ac92d57c5654f12d5845bc6f246798ba9532fc1244596f13e4ec668751421422e4810d5102284b78e6274172b78d54e44e45096e12e2dd2f34d3d)
(k 9 31 0x1692b23e86d8a9a5ea792117e2cc9e8624a134409d2dc409b65a85b95127c09d14a46d351a222ccc9212f65c459af23553312711e25e5589d2665f46aa721b61b6ad9272a24ccbe88b2422fc9709995b46c4389f1665644ccd534c2fc36c36d4f4bc4cc8b13a648698d123616e34d2b0c148445a8e1272a255ca38c12467597d24224c4397240c12d4e491896923332a78d11512b255cc59432a65cc4f95d1a2272544438922aa30820d3d5e4cd9992de414b4a0616a5b85a95697862cb995727455d6316e66c9d8de1ac40d6d18b08c2e47f0d119c3ac392563b94335e33613a4e52f0fe52c4d82ba379a2554a592b26a2946710316a52caa9564ec5bafe2fe2d45f0a52fc2d42b93e10647951059127242aa9032725a4688575692464ec49824a56508ba8461264ec8f53c5349a92b0b261c9e8b946d471390c94f4b48872de24c5f95904ea5e5a8811121a4db116638ac823c5c89d08526aaaa8e26a9c9051aa11eb28db2962aa12b555471ea354b2a9e28e4c44796a50c4ac1549a9851025b4a19051aa97a7a13a16a5c94327aac98e11ead93312234cc306386f13e58c8189118246c47a8e324a893b11634ccb15d2424d4f3)))
(br 95
(k 5 20 0x2dcd5182a38c313e13c3d85c8ae194598730b31dc35d5712e3448b89b29e32c8d8b5)
(br 168
(k 6 23 0xdb11b1721060fe818db2b22552f13940c40986236a786d96a6388b12f3ac36c698eb18622cb093e1b69086d9924cd3d19357c9d2ba32c27e5c9ae1822dc5a8cd196484ae96d20a52c8d8eb1a6a38f3)
(br 58
(k 7 31 0x3c9aa0b316e09f5f4d10d22548192f182272658d545c8d8a3ac24b4988b5132344969230da484d48952e21261a64caaa2849598e29440ccb07912409b45cc729e32c4994714a69c9796f2a69c8599461a26d8a995a2724bca98c1236354498ad1362044a8cb0922c2ac96e0b74e46913919679831ca596e22c5196f16a22e81891092604568c135275a7a13345d5b2d209e2dc4bcc73241669a85b9b640d2727430489)
(k 9 32 0xd312e11b51c4c92b2ee5bc485571024b42642769091b2e4378891a611b20d2f2da2f24855725a4ac64caa92d1429ca0622c4bcbd9712561bc909d61062063ac9aa8e52c4f8b325a4ac4c9a220623697a9e1ad1a24ec96a06ac834d233064bcb79532c253cac8974fc4e49586712f2acdb31c30cad12216e22cc90db256658f30f316a0a5a0625c5a9863169a861ade5c8584c32a64bcb71121727585c8c5a064b45a88112a5d46996f3044e425d7934440c166a993927e30469af25bccb13f10330c9d9571714e4bc94311e304584d315348d5909725e27c6199207927c818b51a24ec458a1352224958691826a85b8b5166264649b613e272aa84f9555949f9530db1164eca9ab23067596104fa062726daae166b6890854cb940c91a8e13e6589c8b91664fc528b734c4e4759614ac2dc4b8a12726498e8b81e4b308b8f216e3053f1324e464845cd72e45e4b9262af8671324149c8c3296a386bafe2ac8d9260519ae4f91b0f62ac4dade0b935c558d11661265e46491b1566597f18259c6b0b718411c27c5c8b727232c4192616c4286115646c7710328e284688c91061ec4c95713646c558b9224585270ab05c97d27c9d16e146b78892364b82b49d1221844489e0d708e2cc931863042d88329625c8d8ab11249c7f055c9d2964f96a1bc9794f19a095a4e324ac93a484668d52ba4fc16e4e8b08658c12b22e4a393a172bf93e63c57466a7e27a9789e9aa8b8979561929c84eade46ceb09f0c10b08fe4bcb795a4fc4e52b03fa722de9792d10a32c298c10d22de4c93e8b8bc9226982c22faa78d32565b8aca7e4e96f25e164488619922ac6b91b36d33))))))))),
(br 154
(br 129
(br 103
(br 97
(k 9 33 0x41c3594b28e21c478651020f652c4386b244790ee25c69851c939070ee4cc478f210f1e47b2b60f23a97d08f13a52cbe8d56a42043ca6218454d8119350435d3b2d40f25a90f1ae248a899a079564b1020e8a8910ea1747909e504a307a1bc358650ee124408b312e043d272747922a544a386f28225c5892a6588394746c2c42be4f96ab48ab06a89f0ae1243b86515625c638fa2366b85a96612a35d310751ae2c453cb31024e8332b99012d45993b23c49c2f9072d6124a787b2a652c9d8c712d1a641c751710ea518c58ce2766b8558d76a449c2d479404404b105aca316a31d7343d590a30ea5c4d490f27a194988b10b21ac6b87712a18e59aa205f354ac8aab26326d09532fa4ec879515a4c5ae65acaf93b26654c2094114614c9e8710f61643a94b23656c9394f1622444988392a554534b521e669322022ac4791b0da16a4889d16635cad0551625d810f584638872e615543c790b65197d0cb23c568478ae13a6b8299aa1c813e0726588f2746a94615c5d92229e2b4490d61dc20e35c7b08793a6586b0c223c6384e95a0cc9514722aa586a8b21464eca58911ae1dc4786b2644b8569a609d8f6838410491aca58478c72642c81049d3541ecd715b4fc5692d2d449c27d4f0ee4bcb30b308721e124568b50ee8385906e2ec358d32c4132aa9150a09552d2838f52963e8d327e2aa968b30ad49cab4e42624e8a594720e4ec5988f0c66b84e95a24c564810d490715a4ea1e1663c85a94b1535ac8393e12d2644b95616a24e16c2b87f12e13c8293e1740ee2790213a438388d60ee6b83695a0da5897605b2964f83892e43c2e8990ee13e838b331c1ea4b84ca7212e5d87927e15c439070bb2746390f34cb9)
(br 90
(br 156
(k 8 19 0xfa164830ad2cc13e809151a651c9d89688717c56a9e18e49d730ad43c25c5695d2f235849c6b4fc24e4b4ad35c26456ca58ab37e35c6996520c51d15276478a79333162acb294708f0d6b98d54bc25c25c498a91ec6d9470c756c9f825c7b15260c9f8c709f36d2708a92e9d8274db2766b86d8611331f4549762984b8c70791f42c83ea8e23c62cd316b4b453cb31532766b8c5a7e14f4b55b1dc7b30e4ccaa98328e24c61d3b09356c9384e9b630e6384187d2ac31c6b15a2e636d2f0835a4ae8978c734d07)
(k 9 26 0x605472aa25a58cc89410e220497a02106939311992c62ac838d51a65893f29a2aa998a3a360db31cad8d30a61ec1ec9394624c3284f91e1b63b841d1535436d33236041a624f8a39464b4aa9655a42c46d94d2647906d90f24e4e93b27e46c519ae31c9f5343e89920e1dc5e4930c61bc409692363c93312e2c40a880a822f254d812764a89e97f25e2c2988770b253c5d8d7266604a096613115b4046a9431560ee598a0a0e5344c56927a614990e21f45d8922823266a449296584a98a9aaa15631c331872de57d97020a4e2f83d94b53c64c8aafe10e4bc3a8b198e49d770aa8f26fcba9412865741ed4f3524fca58ab11534d0117618e2643d94b176878879a935c54c204bb27e34c20cb312728c49c9512624e478b225a4ccb093108f4fd3b09d22a4cc9e90124e57c9f8950879326b9a93265a4b08ab25d591332624049392d3420ee69898a364f4ad0a9a7e57c3c8972960931e50f17517c1a1595594b453d3b0478f22c29689527e2c44b4ab1aad486b9471475e51b1a12ca404d494727a5e58113d1762a6a388d92725e35c6394f2beb190101b16296a8208399aa98a995a2ec06da15a412e202979022543e89311b1dc6a4d70490844888d8f610e588b09aa18e878791013529db0e5484ec4ed552964fc2c6af89235c988c2a1eac85d82185d93a1e46bab234d731735f45686b97d0334bd6920e0a7aee3d93d28e0421ed6511e1744ec47893354558810d55543557d1472aaa9835c9d2b41ecd3584b9))
(br 76
(k 9 37 0x4f8a382d84e94f19a29eb798723cb126619abb9b615c9682749f49c23cd31021628d8650a93244cc51c419932021743893b1dc1dccd1141287b11e2a42b9430d319a8392706d4f4b101b224aa8544a993b35246c409010e222889045334a1992152334951222b249ca88ca13a7a95613a1b6a186b0ba46caa8591222044c43585309e2442c8452b4548274ab1f43292e0b12748706695a4549303e82593a14724e3e956164449621928d8951025180be4e8fa20c2992729e56c488870b219a244ad12a28ca500ca3e90607d20c490e24e8988c21561284b8d62b27a86991e1340ce199260ee3f8588ba12e2c8a509720427434c972a650c6489f2723697212728e4e498893274ae94109314a5687511e2444a87f0d646c519ae20e28c14c9d0e21624184f0a31644885f0d31dc3285592a23c408a92aa35c498a535408213a6ba7a21ca193b29624e35ca58871029f893a6657420ca8a9e11b1272753d28c4049d8873d42746b88f16253c8095106e1569f87712221cad09d2362363c9a6598092a095514113a2aaa88d51f4ae8184672544495625c43841c6723c2187913124c1f54f08f126968969432b64c4979720962acd3087106878aa88f152938558970ab5cc5293129e224968530f2518939152622ac5452f30a598544c946cc7)
(br 62
(k 9 28 0x1470774bc9385cc9f2c449ca52ec3988327e36c3c8a38b934c4982c57328c2ec5e497943202449221622ec2999615628d07039962668939ea2543d4b30ab12a274658a51d52cc28c6d8a38892d25648395d2be20ca193f0a19964fc3b99262caa95656c9787519a27e598599aac98638b36fc2e6648a50825a4ac8592b633444aa22e611b64c8a93951c5cd5905f3541c4c91ea4c4938a1b7e112668d72a25d8448b3044a8e1984137e20c3a859033674838bcaa2354c893113124e1d5590893d41d454a0258a820498b931c4f82cc9d5bc488951792c4518a55449382c859a722c4751732a42b21d4809392c65daa615554561095354564554b90b349c8394714128e58847afe2a29785d8db31c6a8a397f4542944b8d518e8084b825d7720e51c9f94127425d2718e648418411aa2ec1dc910b925c548d320e31d3964c4b4bb939159554d795d2962c4839471aa9d89391515b2a49d94b2a266a9e09316125caa8a8a8e5d851d612ac2ad2716128c324d712728e6a85d9ea16128d0712d1aa2c43aa821761aec5887ade4ec5bd0714f644a385cd8b544879473246d86306232636c3f85f176549070a215632c410ab2044a88789e1768a82792224c53cd68e21e459429e198f65c85d946b089d897a9e59832c3b94b172879bf15656ca78532762cc28eb08ab166a88752c441c2ac3a85d8beb08b337e35d410b127267c2acbb28e204599ea13b5843c9753021c48395906b976449711026a93a33533)
(k 9 28 0xbb224a187f0f220419420a4f8811072a4472e4089275550ea5dc2e84607b50cad14a0330ba5d94135c398548bb36c2a428e6b95a6589517d1b65883893b2aa36c398cb0f21d444895282204590391523543193b22a1e44a859162518cd0ab17d0a92acb9a721246b859112204b79392f25d93327e52c23d4f0ea5f42c8cd12a202568a897d2c449cd7059152598bc94725ea189c92d19a224838b1962a984e83d97319a5594f15217d2749c95a54c969922faad867483a865cc9f8b111e2cc9792746d410589332f241c6994f4e55d0bb0a91562cc49a725c85188912a2cc7918420e4bc9faf235c3a8b312f50c588ad5a43542fa595270a9454bb12a11e274ad0cb25c57c9d8b33325bcac85daf211e4b8598ae36cb10b141c454355552e24e46d90728e5f4bcaee2f22d2a1835864d8750c6695217951d771475c45993f20235caa85d88f19a2c25988d8b2555271632024fd5915516150c5993f29e648aa8d727e6d825424ac23344790619624e588d541c49c598ab5f42b458cab2d61fc528971461cc698a393a3549698309d41ca895b1554fd3950413a2c4ab17649c2747719a25c1b6a195a29415c2390220eb78aa8475646a8950f22a45546d8952ba544408cd2241624e846164139584b7a4e3249f8931763545496605d2ec6d93b2a21762285720e254b78b335d3308f0a24ec398db1a62765185d8d62865586dade29e838a1ad6152aa855aba15249cb321e638de0cd18531)))))
(br 131
(br 128
(k 9 40 0x722a62c91e16c5e50f2e657c23c990d21244e4ab05594618c4589521c28cad13919449ce90992040812748709d2ac3286d0f2648879ae61853d39146324a1847a8e5442c4932ba4ec9992b112b093f09628ca990f09e4e84595a14c2c8e90f2244218770ae24c4b8d709d2543a88311e2245889b2964fc5093e1fc528a90bc887102a385acab0ce94127e25d3351c458348c930c528ad0b22849f08b1562b4408519421657d2be13ab78549394ac274d732c2744bd4121e1e4be86f2b6584b784599625e6194f2ba35cdb0ad16f1ae5496124e28c454cb102574478b11164ac998e60ab4553704e9560e92ad5127e32c4bc6590e5bc32d4f0f225e518910fe2c4ae88f116758ac8c335411622a56c56d2723cae8d593212713a4c9aa0b2b784eb7a618748d55d4274ab0e64fc9b8811523acb5061869274448559323a4648619462721566494f12e5744c8b52842d65749f256544658d5296224ac8c91e41d25a8aa25e224a78992942646189f28623c9c94b29e3384e9392c252c338979565bcad8b52a412e618ab24c2645449ca5e154ae8c336cc714f1622723a4a58cb2f2a388912e16a2649c8c711e5fcab1951ec9e9591b62b4d3)
(br 138
(k 9 32 0x4e4b48e90ce93e3a44c89726657c9d92f2c40ab21c4e4a112b0a35e49f3224e8771a613a6084e47d23653c378cb08728421c772c45e45906b1940e921c4f9462ac3599d2046a9862561d25891233a2ac7f02c9861621fc30c7d1564b8831aa2046088913e5c8a3a860b10b12744c9691a61626089c8a35646a4a39726183da5e2e65584e8c1296a095d0b92243f88313e3548f02ac7d27cbc9525589b2765dc8d9372864f4a589cab65fcb595f2565bcae8c109b08f0b11d23e92b2de6188358428e3a97f5a44086197213a6a84d8fe0d64f8a92d411e2c5612861cc509372764bc549511121fc658ab3342743a86b26e2e4c286192e3a4669431526487484f9962e4669d604b8b5136304750a319c11613a9da9e878b0a7a13a4885acb513a4f8b790f4acc308d942648a90fe498132a395606f132559922543a89b9622c25a8ac9a61fc504a399616aae86744c93d2b651c9d2fe27c749792e2324c30b5334db05586f3244bc4f986254504a911e142b88548fe2b63a96104e97219c3786b14636c5584ea5e13a3a8d34e45fc44aba0fa30cc10ada720ea699911523a49e96b0d3584ae96f1825a897850a7a52d2b0b912f5644acc31654e4c88a9ac21bc4bca90992d46da1e6382660ce6193a5c8751025a4398952ba244a088f08b0b913e4e8910ba1d44a8810e9172274c109d3243988f2f22bea094613321e5c9520c328d6f03a4a330c5c87f46c57c30c519723d827cc135423c509a61bc324cb09d972638a08c736c2745c95f0fe5a4378d310f1ec46cdb0c331c4e53b2d4d7)
(k 9 42 0xb613ab989f1262b4bd95d1514ed7743cc31061dc9f94f13617f18327a6183f34e714488a34ec97093146294548de1cc24c6b9710c21cc37883136294549aa1ed3310e4bc6693711e31c2e4be8d514a2a4568a10ee534a789710e31c4188f26e4fd27050a4eaf82e65195f30cc187b1aa4dc638a515265953013f1ac5189730cac98f0c98fa9784f8de4e87719a354548b91d2284a194b4cc478c72ac264aa9b62b24cca988f25e54456971256324cc8e95bc0c335ca593918e4ec9d56c17231c3a94b15a4aca890f2724e8fe0ab27c5842e49d2d64ac24c6f0a15042e43b0952ac3b9860fad38509aa50c7484ed552825cc6594325652c379ae19b35c6a8fe4bcb793d10e4dca98cd11e36d47025d332ac659531b65c49c9d61566989b94146cb4832c638639b646c2a52b21e1826b93a0ab1464f96f1421bc4995f21e4ec4787b10e54c6d95d29eb086599213a568d31612b257cbb8d52a626c978eb0f634c559723a46696922446c1b607e43ac265c5857f2864dc26ea8a5e23641a8e0c319a50c51a5e53cad29612e3f8a893e12e758b9a722a287830c30c6f13e4f4871aa61c549392961fc668eb4ac1a69f9772d620cc397f2961fc4b9532b253c9c93b1d636d5b12b2b2938d791b33a2a41228d89d2d654ca58a929e5fc879390d6bc95932c1fc2ac21eb098b1f4ac92f16a50c5c93e3349d96f4ccb1)))
(br 107
(br 128
(k 7 19 0x51cd311657c6a89314a43c504bb0db4cc14d3108b49c6585a82086509511e5aa725bca395f0b091e748cb15f2841949930c26649ca90cb43c3893714264865861a4e9e8458732a61ac13e6494326e2545093b27a5485710e24c2d4a34fc2a24dc24a7a2a4639660d28d62743d96a4cc6593b17616a4cd0f19228e548b790e1969f84ed3f2cc6d8ee09f50489)
(br 138
(k 8 32 0x6d13e4e8951122ba03b9725189530c28c9723661c2e49f8c94cd470c132c6985c98e186478619475044f44fcb92842964acb793e23c274cb08f31ca908111246c6996528222c4e8c90ea982324509431a69f8ea10e11eaf976354618570661a42485f1f4be8711470a330c9d0ba204449411222546983098e2ec3a84f8690ce46c6994110e31c479421472e56f1963f84e85d9523246f065b065985d91b2de30cdb06a95f51c2294b27218c3795914b1391d23f8b92be2ecac986272a0818d4723c20c9f8a313a36c4793e5a861851cc36149593d2669d87b0932be28e1bd5d1925e43d85a9b619627c7f27e2824fc6129628236d310aea8ea893b4dc564b09390c62ee3d86f10e2d69889f9261dc448a91764dc9d832c9c9864c45d96112a1a4378891aa4cc5a8a92ee4dd2b0b550d0f)
(k 9 32 0x17315a28c4a8b307eb08b093e1fc9c8b916b26443d9d16b306aa859af2619a73362d621e61af614606530ccb15c2b54b15f1a9584a5977272958584c34ec1f42d4528659523543a8832965f4cd97527c2f93f1614ecb7a8e2be13d430094b58a64f81f9865045296f0b91865fcb78e90ae4e4c38b58be564c597b12e52cbb848a765189589f32429a6188b34e52c57d2b2f23382c2bfa769f827d4750c4ecb324c3545854718c30c30d4724e20c548810e6224658b31bc13127c8d96116b49c51d3f1962cc49d5f1274cc4c4c30d4a4eac88d93354427e9892624e3793a4ecb4a7a2369b8ac8b92a64ec7b09c94116a1fc4e50f2e2192609632a22249698b2de5e43d93703b95a5095914a07d0e61bd6112619c4a88314a21c5090f0fe2649b95223c545312a624e6393a15a8d9b618656430d332624e4a197708f08717f30d6111b5c4528d5175504af8154c28d530c568c111628cb18830be2444e8891522952726614617c639532c65a44793724c186b7a6224e274a99634e54715d2625dca98a92b22be999394ec4dc7b1332e64c446d372d2172619592824e447aa2051a6618e4acc34ec28d272d25e45a8a510e54c9b9431b64c50f2ec2a427a51c2746527246c569312566195d15218666d8f15f5bcbb8d5282294bb04e8de6d8989261764493f2a22725aca197714699828d3f4ed5b)))
(br 99
(br 128
(k 9 28 0x925495110e2ec4782aca10c92724e83d4a12a4284d50ea9785d94a684093aeaa393e2845588932262d4113e27258d552ca56432a559755441e4a31413541e4a54bc2a48f0ea3e853c3a5514bc9899712660c1fd6b14150cad897a8e25e8a89ba7a4e4db0b99554bc5554712a354529432fa61ca586d8a234d7f0544b1a826145457929a5c4aa96b4bc1529b95b2865ac4387f36c4bd8f0be24c3a97d0bb5fc6a81aca90ea2948f1841bc6dade04fa621f4a59432749684b4b19b619ca188f04b27c554ab2a41f474aa23266a86a94607f2aca512624ebe8750a52846993204f9514dc9896f10225a1ac98952265bf17f2ac978930b18995e4b59312a20faa08a515623ca109f5f43aaa611e4c44b4a896329619c659472d649c518d5262294978fa1bc6992b43c2ac2d6749270aa1e4bc88f1b643ca785daa650aba1062563c8e91521fcac86b0e625e4ac26cae9811524e43593d51c0a93e0f20f24f9d60f249c9583f0a62a43103f93e2a89793d32e6a4c29612b653c93873256b18978978eb20c6f15322a498a989b10e24ca595b3525ac40a5a12621e419762b652c959a61263a43f8a52fe4b43884c92d4bc409730815644bca90aa1584e96f2fe4b4ab2d44e454c1568aa8eb994d2b2282a888f27a5842ed4f07d36cae94b0d356c2ec332a396a988a892f2ba52c96a5629e54c4792f15b5ac2043e97613e2ed9b05b264d784e9569384c9470865542649b0ae2563084c93a0b51e46b1021322489791524eac89791e36c2d4bb05187514f21ca687d284c908f1a50f30c6a44c8c30de2c6c29972d64f4b08a6a565741ea97a4e2862b95b29624cb3)
(br 138
(k 9 25 0x15314f182132cd8a8a565049f16a097286a78608b523c23c9b19611e3046b06f20c19c408832e41f4890c319d286a79411aa2d4bb08f0fc324a78be0a330c1f4a897226453c831515741f48912a2a24c4648aa142a08748c91062649e8891bc2e4c109d2d4224d327c1062746f2361f45a952a389b1824ac9e8d512a3249884795229ea08be9d20fa5084f9861ac3047515d29e37853ca914f2e4bb0d3182104b551c8706093e1522d4b493951ca88c936c1d407d2857713a26453ca911e13a52c8d8c35044188d9515742e43f14136c46c4f9bd2d427c618550de69a8e2cc7f04e8ae9410d35a49f30e6a5472f25445acb79924e427cc32acac84495909d2ec615471923aaa989e8b89754c4a11314ac504cd04ca7a4aca38e19a930a9b9415445aca9a720a12eca9828a822ee9c9432d63045452b12b34d4f4bc6492f2d6a89a90e2594309612864c4ac88312a1a44ecb992b2c226c19c650571ac648648da2049797210624c398811862c2184412625bcb50a35a42e55d1b60c34c452d2b2f226c28ca11b64c89d97519636c6f0691863520841c5392e46a8db19a1b65a8619925d8a789f05724cc79521721364c8a131636c548612250f)
(k 9 29 0xa88930338ab2b6a08931422946996f1462cca88de54c9d87918624e5c8ac8699725a8598ea1529586186a495a5e4ec54d3914a58c2f29793b12f60d4f0c94dc0fabc86522430c4dd5d1371bc309d2a8861a4e2a44f45e4c889f34e12ea78449694f49889ea56112b98aa9692a4274c34bca195350420c5a4575414bcb50db2ee54c3fab61eaa7aa2534c08d511e50ca99792ea5bcad8691525a453c1b63ac6a9435e450d3d14153cc28a54bcb7ac60553a453d790c23555d0e92e409b58c959852a69795516349c5c95b2fe5bc9d21e21e24e43cb18fa10e4194330e19c9d8db1265456112f05c8fa29497aba8d85fd1b29e50c4f86da5e4ac4e95521e5a8735412fe60c9d8ab1262945a95d2b650c5cc672a225e6da7207503bac654ca12aa56c668b193a2954117243c959514c42c2ba89d25621e9881b52f5441f4939d213a6d86d96a17923c5ca3624e9c986a397611e46ca58710ee34c4996f2b64dca893b0a09b64ed5911250c4c49797212659859a5653c99)))
(k 9 31 0x1765a54706d0b990123c3e961262324b5a8e13a1b57718b09d5859708f18c2645c8c920428e478de8a85d84ea2a1ac4596b19a2b47f08f2a65ac21d872aa97853cbb12f2024b96b27e9692b08aa8e52cd504e48f04e91ea39760a65188708226451cad2d64ad2716f454bd91e65c3d97f2ee5549692f2d6664c585c93b58451cd51151fc6992b24e272568cd19c30a64c5196b2f257c97a8e62cbb99708f49c25cb90911b4959620bb87d26d610b249cbe9554ccc30bb2769b8a90ee09b0c1454549550ca4cc43a8e11e808a516a182bb8c908f1dc698969472624cc1dd771525d8978b0986cb897a4e11e1364c880a9e2d5370e66d89c8a32be5e4ac8890ee4dc5295d12e194b59330e6266548ad1023545d9962021021022ed1512a1d4568b0a0232cc334e0ad585270bb1dc4ac89093a662565a887112286648b095229412cb902b4cb4cc9708b18660819c584959725e465986324a188945457c3e8ee0c30f6b09430c311c9797d27662ca993116a21c5c97620c9d0cb0bb13a3d4808b515a20c4ca8e2246687734e478731692ea24e584aa92d2564fc6082993a1467a98628e304671552243b9aa1764b48084b8ca22ccb8f515a15a9992b136498368bcabe0fa49cc58a10924e5331361bc5692b2625885644e9761126087315a2c4c58a38a3ad215cd519569c2c46734c2763355d20225c568c11922a44e89314654c378a393253d3703b814c7d0bb2d4a7aee22c6188f2744c48707715c53c4b19769cb484489b1322b4a7899afa2d4328a11794c423d532725a44c52f51c65c730449762b25a94f4dc4cc2c43e8bb5842c931316284419690be4dd2736c9f)))))
(br 122
(br 123
(br 104
(k 8 27 0xa34ed0f2dcc793f29e638a9ade5843d9230919526a81921a44f96e638aa152a384aca1926328194c920428c9909533c4b8910890f257ca396f2465e4ac89113269824c4f98e48c67ccf2742cc4d95d15912e5b9470c22a4b10b113a13e59951142998a092b2962746aa4e24e9b85b8afaa28d8132489370951e4ac91b1922a4a3162236598750ca51c4b8d318e5f8418154ae9472d2674831626a8970a912720c9d13931c13943d2b2ee4f4a195b2c225cb79472f25f4498cf62c274b096957c5a53706b0cf54c6a94f2864dc1a4551629685856918e5fca98d517e8d89b857cb746c25a4f98e1c4519922c23244e98b564bb)
(k 9 31 0xcf12722496879122564568991411321b4a38972b22b4b793729e69855a6615a3b828ca996f2c24dc4799e48c9384e95624c3b94f1825881f42641f4c1354328ad1a64dc7b2aa51c4b88f29625a4d8ab2fc2dc24c1a64a96e2aca7933122554b8969354ac85195a2845889722c2fd1b04a96e2249985b9325449b8b12362acb78ad4ac2664f87d1222fc4988f0ca2848d94f32456425cc92041623e88b13a2ba698ad12e2dc5083c9825f422c8108b2ac5044599207d33c648bf4ccd324e21c9e84f0be23c9f8b70b2284a792b2025f4bc84ea821acae87912730453c8b12e32425c5597e08133c9f94f2be1a622c9585f2744b8bf28c9915146cb30730cf11e4fc419473241561fc45b3e2549fa7246cb789caba2565acb30a52fc504c1007650a721164e8732dc4093f141224b78a09822fc6908b28246c6f08b1e42dc9688153c0e640ab214b5757931c18e9c89f3222723693d2be544568b10a99271275dc9b9512ba04aa38b11824f89c97e72cc994b2b613e6782b13d4ac4192350414731c4ea56a7823c9f1222c44e8c11125443092329ebc8a784789d5046391b13e598598c115aac9760d614617e559592de4dc4d889126ae8afa9e51c9d864a5a1466a86a8de04589f2fc308ad16e13c4993b1422255d1aa51cbb14f10251d2b13912d28e3e9a92d2564bc98e17e3051b0ae98e51c918ad1372fc5589313a29e5888909d564256639792362744da1e16e6a851c7d3056b0ab4cca9))
(br 121
(k 7 26 0xd79520e6c19551126652709e48cbe9592dc2fd370bf3246a94b40426e504b73265c4b48a0a8e57463d392962e4ac89ca465d896ade13a878c30d116e49d1b09f1526082fd370bf11e6649fa365ac6094f28e594a08b354430c54a5656c2fd2f)
(br 109
(k 8 22 0x1270ada4e51cbb14715b28e5d89ba025f89391227a4e44c947274a885d9474ac61880a5e1234dca892b16630ca392f34c5853316f24c9692f132a0a6e699512fa584282968de54c3f87d07f2c429e2c89d1125d84e9a21a6a3815453cad1965544493d12e2aaa393a1652705893a3c8969921275e4969913025444e4ab282282249591614fc2757d0b22644e4d31924bd3333c2c25f93f11227495971186264978c946c4dc9592f2c227ca98912de13733cbf1262c4b489709d46c46ccb05893a938c941c27253d2f1472ec4bcc90c0a9e544979392d29689b93f17e498528c925a6786795b2ba2252714f13f4bd3d13d25a45809d4bcb71a4c30bb46cc7)
(k 9 37 0xcc9464f88904bca32a2ae93313a5844b8610de30cb116e0a34dc3b92728e1244b8752c24e4278c319612e49c3b84f1272ec4493a2044a89b96e6885d8ca07927c4e93916e264a50969762649109f3242744a9372b430c27cbb19926c358771025c84b45c9764bcb58c1a7652cc702ac588fe26cc196f12628c4e50f2a252c4088912e5646485489b28623c5096f2963245bca58b7a5e49cab09f5742dd4f0a924c504a512722cc71273550109d2565c45495927e574808379925bd3d1321512acb787f4cc274ad172012ab7a5e24c45a725bc2d99310262cc18832f65e4ac96b1168794329e6389710e2b5012464fc2753311e5a44c8b91626185597d26e5bcae93f2a64f46496916ea380acaa8c909f1563983d30e5f46a94716113c5c8564cb276554a69511226050f0b79a23095d4ccb48588ad03e9962244c93a2dc5ca4e03d2ac398a524e3249d879172638638b116e24d4b09d12213a4aa466786893346d070b126630cb78450fa56cb894702993e31c5689125e23cab1922dc308b91326080d516f2547d33ca1946194558970cf554ad887a6630c8d94727a1dc458b11722665486887d2ec638678c31964797e2cc20c2cc4f9412ca1562dd2f12e15625cc30c343c9b84f87907930c3554131c4bc4b4c72e4cf11609f53c8797627e6882dcbb4ac33c6393d28257ca59813165f49b9612d2a385b8c746c2b49786a96604aa38a1067254608b927e25c8d92b116345331732aa43c4b87b24632c5594b15a244b494727e46c95867a66264458d141c1664d85293e1dcc58bb2b651c608a3a6646c5c88b18e344bf023c4597941ca894b25a25cc313327ca393f1472fc9b89197610726e4f467873176918613325e4a89471021244c96e13e2ce5ba5616e5984fc9d26e33ca3959141254c7404d3))))
(br 101
(br 104
(br 131
(k 9 32 0x46c1521622dc55a0246ca693f49c4aace24ca884e49d1aa3343489112a46cae89718e324498b72e630c5f84e89516224cae9522249ba2a0ab16260c3d86f19a224458d359c5b8c72e62fc9b89348c2a213e4e85596f1a65885599212a408b723612a6a86a912b3a660c32362c84e93308a2dc638a94e459c6506a2b29b84e9926742315a2662669c88709f324b78cf17349c51d1b0c95a446d5f02dd53454bb96b2364cc21d6f0a313ea3858abe0ea194cf5e4a312e324bd8731a661c2ac5b8fe43c4096f10e2669395f23633c638c5aa652c585692762b4d799d5fc4045751518e4eca888124e18b2ac588751861ec9d94b1aa2a44093a21c12e4e992534a9851d155bc0fe28e87a2ab484ba36192af8ba90f33d6703550f4ccb795356427467a463589b86996ea7831c4712a2a46488915a958ac84cd0125633cab10115248c4397107328d391716bc272248590f21a46697112a1d5c116124c638b70228a94e4438952ea22ca894f0b22043c89599231c6a8b72361d59d0548c934222cba8d31122dc8d8d54cc95a8e19e2a4bf05493a34c9f9712ca51ca88548f2164275c90d22249b91b1aa58867ad212260c4f9712ca1ec699a11235458509d09f2a43886909d40459c33c28d5119a3acc393f1a624c458bf0315a45b84e90e5c5393021a48d8d52c430c4f8bf15253cc09221642748926e8a85489d1391528a8790b222c3d90f0c3a66648690ea24c0c931eb087b2965bd672be6fc878752465444988b4041464e98653c43ca3a6e354758d308933422487049a2a638549011165b87580e49d5048796f26e34c43d1b1aa1ecb15e47d0892721126388b19a2744884f8892ac4559115a10e2562b49d1aa2dcb109f13931ca909d324a1)
(k 9 27 0x5098e2fc0fe2568a8ad12e2ec5f8912462ac5a4c706553cd32b21122cc378bf2b29e9274dc34c8aa7e24c2ac9d14724e8093313f36c24e4dd2b0b719cac8910f625c31c9f0eb4045d8ad13a5487589f3241765f82a50149c3d8c31aa27c4a89d3cc4544d8bb2b24ac458ae4e416212c9d36c488a927c5f851cbb1942dc7319248c6189715109d27cf31591924082a4db0d22245d8c30e62fc5b8c94cd390f25e43293b2fe28c3789b12248c2c8c32861a4449271761cc5f8b7192808a3a3631c6aa1e0970e62b42b9561c44387b0ea6a4b887f2622c4a092728e1fc4d8632a61742b9371f44a8931120be5f83396228e9884b96e2b416e558894043d95213a49c8d8f20531ec3542b8752d20a64e93e192248950a32c49884e8f22f22748d986192568b716712e4fc4fd3716e49c50ca5a2a15a2dc3ea661462ec4d89709f27547236404a943c0bb1526f4c3a6630c5f8ad2464b46da1e36e25c9694621c5b8ab2c61b69382acdb0d61f53f2a69c89b89ca4e5982554353ccf))
(br 97
(k 9 30 0x27c9388f0a34544b9923544a80f24e93e19436cad1aa8383e9562cc11541c951925b80fa6493e1c4478771422cc6d9311242668788f1fc1468a8b22fc093a2a4eac254c508912de5446b947192354568ab17e7983cc5bcdb3244b895262354488a11561fc5f8d20ad49c8d8a31b624eaf8932ce5449f83593f41c16e564b797919222ca58f250c34a1e2cc35cc117eb487989333424e1e50f09541c5f9620569924f87f2a622c478771024b4ae8f32961566b8a11623542dd2b1222fc5985940420e26c4387729e4fcc095d29635c5f8ab15a2c44b92a678648b385bb168a8ac8a34ccbc8870b619c14c712468387f28623c27cd7043a0e1a43d8632ac43c4b8923241e4a10691424fcdb0999ae1ae6d8872b412e6d82495628d010db2c40723f96628e21e62c9692b2dcf32741272a616c4b9ae3cc4d893a0e0ca3249f10f5a4488a115a0b6588a32745f91612a2cc3c87729e21e678bf35443ccd4e41228d8cd20233ce9)
(br 69
(k 9 27 0x2743251527e48c07d5d14709596e59c3d857182285150e669a1e52c455270bf54c4084e9150e623c4b86f2a217e4f86b30624ceb0879b649d1b029e5b969455612ba54c51d0119a1ec608d53cc21c2748d88f2be27c5296e28c454c109f32412b2dc608a35ac50881236878ad35c14b21e4ea2a4fca888792b10e34c9f87912a3297914a1ae938a324622a49ca593f4f4224c10972045684549193a28c588db27234c95a022fc24c7306baa63555d23683821e2249e86720211c4e54f2dc9d17e5742720f43995d2dcd519a284748499661e44e4a531c53c34c54a1e21e21c479ae46c5f8b318e5d89188f14b0b70b72464e8a3142b0a2a1d6af88aaa61972dd7d13f5442a5270de324b72a252c508b30b71b61b4ae95f65c569ab12228c1926b91e60c69a0213a4549302a4d72dcd514713a5fcd596230624c36caa8eb24e24c6aa8e5f8a58bf53c5448d82c45bafe09d4fc69a7228c2c8bf2365c45085b9ae8a84e91b4f44f52309f10e35c4e9aa13a36caf9230e665ca394b1464ac69a0283823cd717f3ccbb027c3a834907404b72746b8930e2354668a517e2cc748a117663a821520891a43c8c929e33452ca92dc354a304e91543d270b325c5882749534c41c6b8de05193a2b49e8af9270298664b85b0de13c69ac26b8b3a1e53c2b24e93d09d49c3048114233456a0e4f81525b8ad2721fd070c91dc599af30657c7b1832763982be4fa4e7581dcb71d68d893893a1e17c3793f0fe24c488a12ba4545285b96221e2c47301ed61274a78b10be27c37901126548cd36c16e6a8db2fd33)
(br 55
(k 8 28 0x31c31c50a7e3547993712633443cbb0d53ac152254568db43c758972a21b643c6998e2c448c638f34dc4055f53c31c9b8811562fc75ad6176404d70b117e5184e412c3b96ea793f25646c64a0e286b4858c8795234c5444545a4d727e43c799075742a55530a21e808fa324255792724c54715920e36c555014f40e68db11e53c448bf1f55d3425d46b887a0e4e42ad230f65ac6a92d2a4cf07597e27c1fc559a710e2fc49a022ccb48d528e9f91b2a24ac3a8a512a638a310134c27e404a91a626e638eb2d627c2fd2b27a55491a0e22a798968f32ec1b68d8bb20e6b84fc8da8e1dc278732a24f4488d314624c968971ae28e5dabe17f36cb890125a58c338d50fe144aa94317653c919472721b4575072fa5445199ea084a85ec6a8b2a362c4cf28220e5592b0cf1aa9f8e92721ae8083550727ca905b93e698878cf2ec544cd0aa92a33c5d95f29e1dca197e2367582b4cf1ae27cdb13f2cd33)
(br 62
(br 153
(k 9 34 0x9706727e5ac9f4ec938b3abe5444092e2444d85b0fe1ae39841274ab0a928ca787b21e3345d82249d04fc9709f35c8393a1fc4fc3f89b1221ec4f9565484f94653ccf17724c10727e12e2ea3f93e20e8a9412744d8ab142b0827e3990f2764e947126204d70d72ec6696e21e12e5583f93e3a433c731775bc3a8a510228c6692a3042b213e8793a41c528bb1d23346088134c2f283827d0f16e2c227c558a314234d07274749622fc21e1fc608a36645d8932a20fe304668a3126545071514e47484f9a653d2b055857272b092b0f62c4a796614f2f23a49c84727e34c5f96e75819d4716e0aca1e2c4938891424ac3a891192b08878b124e3242dd9705353c4492b09726ca90a94041fcd70b6544498b30cf13b0922dca88930e226c9725614c509564e824eb293f1275049d10f1ec12eb08771562845992b24ebb84e922398e90d73042dcbf19a6d81921924ac48a1e27e838b7abeb089d2a4a896705b912294b78b117e3045d8a313621e1b6338cf31e26c5f95f2a4758d30ab41c33cb35e49d8549d28d827d071121566b819c9f34c33cbb1273ac5985ba56204d5)
(br 167
(k 8 26 0x564d312a4e4548c127243ca38a3274438932965bc48858a6e35460a0e18e59851cd32fc16e699d20b727cf34540f34dc6d4acaf92d10f1420cd2dc9d9594549c9230f62c42b86393741c408c91e6a88b287590f10e2c451cf35e451ce91aa21eac8c92729386389394741c4550f0b652c9d820e5496e2c5231462444386391e13a6a8919a6152b7869a5a24e51ca525613e5d8f34045bcae8b110e25c498b31824ac938cd17e4dcdb12727216c9687711e58c5f93f1022cc4dca907b25ccf)
(k 9 29 0xcd04dcaa9b60892a52727250c2a54b1362c449d071aa2a251aca26e3b92333c2c48392a2ec82931036d1b2a44f95125619e2dc4387725630436c9f49c798eb1a63346a9390d72ed471612cc2dc4f98e36cd58b99e66bcb5854afe41c58d535e4a384dc67ad26d4a9b1e19ea58d5aa213e3cdb11b57045cdc50a94c41990b76d4838eb2f65acb3923584a9296b88a99631e633d811616f42e2b086a922b282a5733065ec919b93023049896b2a250cb3b221952e658c668db1562ccdaac22a4609512ca6049f99119e248a993116435c5484fca927c3a943262164798bb5646d49f883af29c8bf8a5ac65c4798b8a8e28e2c6c588f4e45e4591071b631c3a95126e5fb3a8a893aa631c4ea0e26c3a87b2be24c27449ca92dc224d51473244885494a28c4fcaf887126244518a53ac49c559620a935d2d13f48c31d310b2a4e958bf97616b35ca896603f8d732e9394b1361ec649524e4f316128e47828547112564a19832462442cd3f13e57c6a8bb34c2dc62cab2b21c4648bb2a21b4588d509727ccf02dc12cc70b735caa9072a6548c94fcdb4042dc33d4710e23c878810821dc6a8f30ea21e519071d62ec36c2a4d713612e878749023ac6989119a3544387546c5fc5fa5617650854a4612e98843c9f19e10223cbb544224c10cf24c564b30cf1d611e1144b88104519c208891361369892b16110c3c8e92a448c959b613e6aa0207319e28e6d8c12c4348f31ae41c3a8931021e49508913e58c918ab27646c83afe958b331e28c87893246808870821dc409472d223c4d86a4142ec550891d46a8bf19a254608a531d692de4fc3b90f2f248c4d9070e61d21d2b487131c248a31762fc3c88f1d63cc678592b22442acc10b136c5986d8bf12e21e46ccf1ae41c798478d727c17e9f98e30435cb301fdc51e64049d8aca0e228678b62cc9b891162558678671eca90369622ccd54555d)))
(k 9 30 0x4f8d70c109f41c3d81923593e8798f29e12a6793f0f24e83c88134c13e359aa19e3986b8b213e5085d8254d319226c518a527e57c4b8d71822ec6793a1cd79048946ac9124b97d07a4542792d19e26c408585592b44a848962112608a11aa4f8cd0f61cc5b84f9a613e5f9560d727d2b0d52765cc282aa9651024f4aca7e4ac2ed5f0ab13e2949d9010ca1743489302749735c348d608135c771761e43f83b89b0f21cc2089530e2381fcd5276244648bb0f225c4a94220e27ac263c3d8204ad09d2acb89152f21dc3c8b10f611c5ec3ba821644d89533ca7835c4f0951dc62d3f31e20e9588089d27d0f08789f584274cf14652cb193b31e53c6aa722fca910f0d261cb19471aa2c46498f27a4acaf95117e15233d071a68d8b58930f67582ad410ae4ac4d8a1122334648c131e1a43d8b129e34ce90bb8450f64e855a823244989b0d727c2aa4ea8e2c407f0d727d612741dc7949c35c9129e1ae6091b17e334db))))))
(br 150
(br 123
(br 104
(k 9 24 0x932748091b18e2dc35235849ab225c30952174184ad19d5442a4b11a92842c4250a315459c2745843d154808651222a427cbf22433aa98ce95a614b88a11122c8284a91d6164698bf0fa2c4690a98c75641290f11218e5b8bf19346cda92b0ad6a49b879b0a2c4808a12643cc9d95b2ca644b793f19e5c41a50f50c1423e8448878ee4dca79672863d8830ce5c49d04a1c42a4b709328c154a12ec50c3595a0aa244184452cc1423e8b31220d4b88a35445841a99d2fcc907910231c5092b15a46c249410d228231ca90c2102a89012d41e4134a917e2e24884384a13a27cc90ba0c927455035152508a98d31422dcad39a0e631db70c73025c4c394f54416e48c4f8772e234d8b2c42749902a6418aead873126094b28b113213a3298b18eb78ad8c729e2c48098b2a22dc2746395b2b25a42b52b54c2b5610c707e1dc588b767c454e459c67c3289d2b22d5611223cc7584097618713a1fc5095b3424cd616d462daf159164ce91b17e50cd5)
(br 99
(k 8 20 0x33ca59922d44f9020ee379a515322c33c550cf14367c548e62b62b2a5b1e1425d84091e2fe1766793b2568d8bf0e92025643985509f1accfa6e30e20254445ad687852d414fc2a2b58b48c91d22244d9bf3025c46a86908961cb09025656f0ac81fd592b6c88e914250c3484ec9d2aa2aab28e91a65bd610bb5445454b204a0a9ec08a90c9504a69552ca6545050127e282a88791a95a4284e91415acc59a111b0ea4c9a50749925a46aadeda86784188b28633c9d8d652cc784ca7e2fcc290f2de53d39)
(k 9 30 0x53c29e22c678652dc2dc6b564a08cf06946c50489169654274352ec50493089192b59521922a86487e16c2dca10b729423633ca91dc08d992548548ee564448a113670474a8255819e5b8519061fc3d893142294a91221dc4da662564c82745d9332a424ccf07e2642a9ae023c351dc348b7133114c91121745186494226c3292e3421012a4b08e929eb285507756433c970cf2044e8752d42ec5a8f31360fc2d8a10ee4cc3499b045256648ab2b4758798b712e1cc4d8a51261765584ca3650c6a8752fc43d510a193b156544cea366d42d89307e154154d5132564508e915a588a790f34c0459921fb3e2946a83596e34c4d8a10f32a43a4b504c99e324ad0b509916acf88b1e66d4699ae0692aca08d50ad4dcbf05b9924fca19372de1126785689e0d2939021aa0eb3246b8c094610254ac250416e548ab16a35851aa252d3302b5612744787908b3ac5289c9621fc1d65f922266678d314219d22cd50b72662fc568a11bc49cb526e5bc550bf2c24acc294d27652cac9552ca354b793734262cb89752ec019ccf2ac5b8ad1d228d61132294c90ca3cca18349a65bc274bb26e6141f4b50264771122b4ab0ea294418a128624c9b8651e634cd719d26e5f92e4f8568328a08c24e4505010f6684a913e14f2825184c99e0c25589f2661f41dc958a52a4c90a91ae1d49311b15a5885189315622c9589b2dc132a089b1624cca792e266132a094f3821e4389010cf1844593a132564b09391614cc2c54134c28c8d89b13e34c559372b22a453cac88d95a4c89714f24c325332fc2c41cd531e6152408ad13a2b6b7854a6e36a9189f2ec1e6a78a9a820fa4f91b0fe1165686bb0e4cc5b89b28456c1847f12e46c4e8d72d228224c990bf48c508d31d227c27cab2d4b3)))
(br 128
(br 116
(k 6 22 0x6398e9f9952a25acdb1421d69794b1122444c88111649c22ca0844976648a316134c1d631d4f1a64bc5099533a2ac938b33429b8264549270e26396a4cc0bb31cdb30c24e5a85aaa24fc13f2dc49952b08b09924dcd7)
(k 9 33 0x15a2aa43c6b8f32d46054f2b60c736d2f12f3ac4bc7590f61c5456b056986b8855a664fc25ca9a822ca53c685552b693814a33cba86d0d22fc5aa7eb09373021aea58810db31c4cd3b21e0cf5854f00d66ba82134c98db18eb09950c76045ad6f05092ea792f1731e629ec0a4e30e1aeb284b9b687833cb0a821657105bcab35d330cf205992a433c584d129e19ea89331d649c618892963c8b5843d6b3462852f12e2ec798b18b535c614559a230e918638d730c33c63b0213295843d5523c3455b0c30a92fcc38ad2562a66790f1a20a9142b298e3cd271a64ec5554329613231635d874fc6045bca899923ca18a9b6a65ce69a934a194ada9e0b1152605852de152638aa9a953cd0a9a0b38d343ca595b614d893f1525ac2dcb786198e694d497f1461f45094353c31d270d73cc9d0c71b6a0819ea987d1a630e6393b43c61d431662ac5aceb2b62ca9f88f0eb5044fcf31271224eca1862c6db326153f35c4fc2dd4124c2dca088f12e244568bf1a443c54cb396f28634c5f9411a45a89319e56c3b98613a34c208b50fa1b4a18d118e5fc518f31d649c43c8315333ce683f93f332d69a934a56d4f5853903ba5e43cd712627c409521566395130a08a4494b3026bc9b94f0f63444fc879362b435cbf06ba5e4dc6888111e27cb312f49c35cc30a924e5b84c8b2a8220c5f8550ea204448ad26e5445b8b324e6043d8a09ae52ccf02ac991161ec9b93335c569460d129e4cd0f18e11ea089b17e2dc938811125d80bb53d0f19e56c31c991560a92ecd12e250464d3f36c998b725e49d830bf0a631d2b16317e16e4785853f26e6b88b0bb49cf314114113e978810bb2cc56c8b1275ac274d126e1a23589326615b49d3f3acc9))
(br 121
(k 6 16 0x2a24b8bf1594dc6a843cacaa2704a1aca36a598a791616e5fca792f3445f88f166294aaaa2648c32821a454927)
(br 103
(k 9 28 0x10e5a8830da24cb388f24e2e4448d70a31362ac3e88f0d62aa448971621332745689b1912644cc9311e6dab21715bd690c91321644787e16a584b49020b91264eca59952d25a8498db4cc9f04d0d71262c493ab25a44d8992cc1726b8bb30c30e274b51326a45c8c9112654c716f16650c2c88f0fa30e4994b1614fc5c89b18616a6b85aa5e6a53909c9af1325fc5b8584ce99556410e4e96136d6713443c59a6e68436d3b0b8ac243d5f161534a585c41e99529a4bcd089aa1850c4d4cc50c8934416a6d8c7102224a588f16634499aa207f18eb78972a24bc99a9e0c89b66a45c91b12e2046396a26c4485944d3445ad7112f4cc344c3ac230c6a4b0a9e5455b0b094f4e4d30979ae16649c6996714625c3a8891ae50d610d34cc56d1b2a631ca8a821614cc638b9132184135411620c26985844d6d42c226ad21629c9a114f544619d204f8db5542ec5a96b0d126c5cace33a6aa1e2ac59cc71a62aa9d82b5511a216ab5a6e46c478978d32365982a4b50bb2cc4f85aa726b835c4bcb9564bb96723699814c24c7f1a626c9d85a8f633a544a6a66878bb8d52cab88ab16623c6bac21a62664ecd74fc5ac6d8d30b312f564589670f634d331a261cb093956c2a4e90d730c4bc69859a36a089c83782c8fa34c5a9b61624e8791122649984b99230c6a8b915b2043393f0b91926384e9a22a54f1dc13e3988f2e25849f8bb0994e40d64c86396646c4196a33aa084e4c730c2ece91413422243693b1866b89730e2825485bd593263249d94b302354bf9412aa27664d6130e204a7a660be5052702a43c93b26e31cb9aaa6a4a8ab20ad6456919235cb89391397042ec639d229eda863a822828d8379271665cc748d70b54dc8d9715842de97a666d84e4b329e25c2ccc9344564a88544c35548d8aaa761a22c9a10c765c9f861aca35c12636cd74cc2653743c5b)
(k 9 27 0x2744e4d11665a46188f1462ac43d1b0970e664c791122e41a225d2f3ac2e4e92962561d22aaa88c925624e2dd8736c36cbf12f1b65988906bb0e2c4a910227c0d731d8743c35ca886d986458654b4987156585db2b650c959a208f36da30c385936d3705a50f18e23caf8e9544548bf0d116c34b0630e2dc9382fd511224e4d111e27cc79a33ac36c31d5117e18eb9861afe5d45ed9915157c9194325652c5451b1aa54cb0a822aa2f6ce8e92e648cb394d1aa54cc096109782bb3a9b85298e26e3086513a1a4a99b62a436c5c96f2c29c9750599b69385bcc730c18e97a8250d4f0b093715646c11569544555650d22e44dce90b968c6188b1665042ccd734cbb06d823d370ce46caa98b3225a4748a32fe2e4448b72ec4594b1aea88879321b66884bad62a4a09264fc324549ab2361b61525ac9f10f2c26db326c46086dbb6184324910ad6bc9d087926448448c92be35449a82165504af8b92aa50c4593b0b75843a8931865d8156b093a27e5043a893564b3296152c08b08b35442a45da566b887827d3f35cd30931b65f81dc6dab2544648b953c664564db1565885b8d519252c3b8c597624cb09d60a91b61d43f8d311253c758991362052f3a533)))))
(br 157
(br 45
(br 123
(k 7 22 0x2c5312c2674bb56433d3927e41cd10679a25a91b1a74ac5648d939256b58a504f92b5a4528d525427cc104c93e748b485aa6246c959710bb3442ed0f09933c2953931c4ac1bcaa95b2723b8c71154fc31cbb12e46cd189899e55862cd13244ac5d88a9a2a78679394cc5646394f0c73444b8c922c7985a9591d224c448458b531c9c93316b3248784997633cd7)
(k 9 40 0x14f41cae8d53161f4c711e2d44889fa7220ebb89f8d61dc4b9432d2272a396f0f629e2b2699911223243589329661869a5613e34d371628a9232aa584988bb0a882e45da2a5f4c30de1ac4786931c6a85cade20eb292b2aa5849887714a2b4549370f60b91763442e4c34549f162262a3a1e0b59624f98711e2ac2d49589f2d643cc729e20e919b60c3324bb861aea20cb595d1222b4a39552d25849892b2de2ed5b034cbb18687a020c74551b17f2b2404989af1a252c31d4f4f425d331660b14c4638891762e430e989664e411e59a4626e8d93317f115169574aaa8e15a16246d472b2555870b52ec9c88d8de1629f8b09591d2998998ae11ea99b60c719cc31a228e4548d8619a20ce266b087b19728c31d7f35e5548d8fa2025653716f09709c5349f1621ec5684f8a60a63b829a6e2a25646a87a4045a5474c50f08f1722cc6d92312ea784dd8b02f69c8ab455731925c4569596744d96120251c1148788336c9e86391e18ea785593e0771523ea6613eaa8a7a468386390756ccf0a8a8e4fc4dc9f8d526250c3d89f08b1bc4fd9727a29613e9fa0e8a85a95d0b533c64a3613919e2ecb54041aa5948b17634c56a1e3164fc5f4c39312745984e9560a66a88aade1dc9e86f15a5844551b09f33c5d98621e16ab7a5620e17327c545555fc8a9871a62ecb78db0c91862d4ae8a8972454c3a7e5641826d88317630c6a85caaa34d0f0a393e186878590ea4fc4491525433ce904f96a2ec27d0727e8081fab623659867a7a999ae2de28e23c4e53f16654c5d8b54546894f2464acf3))
(br 59
(br 123
(k 8 22 0x668c15446b85a9d24f87489d6a459c98ab209b305871312b2689230954e452868895937334a98c12365686892b22c27ca903395623cc70c116a1bc9f8d12be1c44b89f9561ec568b113e498548c168c64843c8d9691012b68a8a8a464e44dc9f3445584c4ce8a1344b086887d2a464c548452aa1c4e9272ae84f8ae89b8b4a2a68abe4e43546d236d184fa561466381bc879a2458518ce02b2d48f2ec4ac648c12b223c4a88a98ea78698af8a90f6b091b2fa998b49511223528d8a527223c344cd22a4ac4c96b29e3049f8953cc25c1ae5596a2d25644c4e92464e4668a55742451b15d0b55ac931650a92d4ad0748d32c466a6615231d4f0b5162688c989f0b546c689232ec1569988f2462b434553324cf)
(k 9 23 0x4e43d86ec9f11535458a622e6c284eb160fa46c9113112ab086a90655414713a554b731c3d8972022c426d5d137264b11022b6254d512e2eea78a398e27eb299e272958bb02dd154dca784ca7215c9586f27c2ac639a216e16eac93918223c9589c97653c5bcd109f22aa38988cf31c5ca1e69843d15176458678b784c95945463a1e21e8d9670c9a62a382a287a2a24495b4623c14734d0f1232455d0aaa562844b8ab16623cb3a721326484889b8b08a533c48aba2d49c88b3a44ac5650f53cdb10f12209d21e6797d166698878ca22a0a62accf1422cc9f1551cc33d3f0ab3242cc811523a43a51b03d94f1d22accf2e53311b0950952acb518e1ec33d4f18222c518a11622ec5c92b1a22dc6d8b330c13e454a3a1e3549f95b2022cc619e61761222c29f93904fa8e57cd31721167491b4cc639531aa27e46cc32b628e2de4fcada720b34fd512b28a93d1150e94fc454b527a405310f61b6714cd84aa2a1ec2e5311aa1aa63854aaa54d0f0bb13945437a566b84d82c23987b30e6789b2fa4fd331331924b8878d71aa33449a3621e45833d3313e26c6687316146cb713f30ca78399a212227c568ab186304329591d2324db04fc4fd3956c20ccf2ba2366b834a1e19e9b86ba7a19e748d545408a30c8795d29aa88d56acaa98e15131d2b0c748d07))
(br 52
(k 9 26 0x1ee559925bc748a5a6e2c4688cd1822d416e809861ae799531aa46c698c71650e90a936c2444a8a935d3306d962b4836c478d55fcc30879551863a5ab1aa8082449b9ae9e835cafa363d85ba4621e53cc708d9927988d93334c18e41ca7983202cf93e2ec748b718636c7995b1ae18eb790f574af97f4ac57c5a50f27ea9ac21d24c84f92b1a22c4878c71e6454b90549ee36cad8b48d35740de35cba8db2d62c5694f42d4589d20b50f75756921e4fc5ac9b0be96a574d31692c4a985a9d23051520216a0e922cd71a626e6d97616a2e28a93d28edc861c274d7346a394d20261805e4dcf75a46194d34431c23d4715a27cad93d1a25c82dd151693dc9b9013cd310a597b35c6d8a90ca5c46ad611929994d2965a4ae87314d354a195343c5ccb3ade16b43cb894b2ce27cc72b618e36d4f1473cc302b089b2d25745d8d518e53cf70cd18e2acb78d397634cb28c32fe36c5a8b920e35c30eb2a2a56d2b0b4a8e2d2ad94f2023dc8f0d30ad08f6acf748c3528a8931ee574b09014fd39)
(br 73
(k 9 32 0x33c9f41d151872a447a1e57c29a5a92e22a518ad27a16a8d8cd18232431c2541468a98e8794b30c33cada7e04fa2a63c9c93f30e67a8e1928086395613e5d887a562c431c3786393e18eae8ae91e1868088797628e454cf1152369f9b616946c1acad94727a6385319245830c4dc6d8c11aa2c53143c458a32464ac5593f68c33c2a47b1824ac9f8c91322744f4c313e68c808bb1625b89f8a127a2c4bd89f06daa28d92b2de2ec989a215126e60c3d8ad2e235443d6515254c31d392b64f4a38b12025849f95541c6da9e17636c43c838b70f65645c88b5545f45934e5bc8d84fb16316bb9010cf25c7486b142998b30db10f27cf30999522666d8b918e0b93558f19e1474ccc797b2de4f85fcb0a669f84a8f61723a49fa6254c1330ca4e9721643d82c92a2ec4ccdb1d26184fca396f2a44a8910fa30c608a31762726d8c72a61ed4d0bb10731d2b1612cc06131c6d8b315a618ab2c22a43e85c8ab13a43d3319e54cc910f09d30ca98a31d21ec9588f18e4c8809154dcd70d129e5946488b11e2a634427c91ac25749f90f12a102668c10c119a2b848d0731c43d1b11e2ba5dc992dc13e548c90cc9b8a689598e46cb29370f65a85848d86f3446398705f22cae88f14d2d49b8c12ec2846489113a61cb5899266254528ad1c44dc4dc9f3cc1ec8d8990a911b2a65689b11228c3885a99a137344bb14c5284c8d11375aca79392661e850cd161c324b70b71692d49527e07a6399e18e1bc6795609d18e20c9f19e4c4b79370fa2ec4789993254cd7044ad24f42249e85ba02ac9152720c222c3e8991822ac8d93116a244798d71761549d0ab176389aa0892dc4c86f1a25bc28c3c93e13e9b8e90953045593f2c4f7)
(k 8 21 0x13a8a82e5150892ecd30c73a46497622ca38d513e3244e8c31474f44496b1326b8ae93d1233a4b58992b6224db063a2a4f45495b53c2ec878749b69986b8639766b8db1553544f88f12e63c4cd4743c2ac6b08f324599231153cd391152625a4454d74fc1d21922b69c8e928e1d5510e24dd151aa5c4919331b6585070c31665bc9b8bb1aa1aa8792b0cea6e6986b9e64c501061cd34dc2550f2b62ac9c83e93a1c4598b92c431c4f42acc71764f84f99253c9985a855976324999ae18e9185d8c93cc35427d3307b344588992dcf7)))))
(br 80
(br 185
(br 107
(k 8 29 0x13f081274518975849797d2362e4bb2ecdb0fe1c43a87b1d218c4889714a24c798a31723e88d87d0fc4789b854a8243c3a8971e651c9386314a2e48a8811bc0d24e8930fe4a8878a910f36c4a9160532dc489aa12a6988093e11e3548393f21e4bc56c419072ba5ac15ca3a0224cab0b797643c3f88f1526d85c93e6380b65486a1545287512e28c4486d9d25a46993d0a922c4f95a16f22a23cab12b2e45b89f0352a48287514a648558ad9832a651cb78ab27a4bcc70c711643ca095d0e234ca694b4ac25451a661461ecad9332ce2dca395f0774bcbb12f3a416f1265d98e124cd87b1aa41c488ad1564784bcbb03e9764e9b627cc3097a0231c990c3049cc314a4e48787331caf87f15a5d92b0f6164998638db22c34c6d93e28c4a8a91aa202534b707f3cc2040d24a88111e6181c8ce1446a87516e4049d0a3264b5)
(k 9 36 0x15f18e52c2dd4727256c31cc329e4bc4e4a68d31925ec6a96f2be9594f1874bd012d252c4893f19a25ca3a0e2023d8a59a215a8d8b911e04983589311e6194721e4acc72d4488cd1a209c9a61544094731cb58831221a68792b1aa1fca30e20ea649632362c4449230c31ed150ca8404bba2a2d46a9552462dd5b08f34c24d6b236638838b752ca386992e2b428e5b9621cc9d0d30d31460e24995f0de1ecb3963454a3887a462948d8c915a23c448b122c4bc224c72029e827d152a40fc8788f1721dcb391b2562b4528890fe4dc31c9f1624d80fe838528d626cb194b28e4c41fc839531070fe07d4046b4fd1513e22a34c64912638b592615a9e8b911e2c4ab06890f11e53cad89d2025b8b91d25d897897a0e137192a894712f34c548c31391264dc448a91921fc6893a53d0f11625e4053f0a8a1e4fc61a4612f2ecab1014f44ac30cbc8b5a82282978a50aea465449c96f12630d4f4045a88793f51c458404a94c41bc9789311658ca393f56c1e4a39320e94acd317927e9e98e17616e4c8e919226e9e8a92de0b74c52f46c2c443c978b71865d84c5691163a46493915253d4720e2648f36c1d43a4c325614b405410754e4b49610a592b15280837956594479692c24e88a8fe46d270a087f0ee6644887b2ec6192f10f204b789327e23c4a88b1524545c92b2b627e80898939152334a793f25e1768a8ad1722ac9f1aa798bc93920e2ac6a82ad391325f4c59510d3584275072dc43ca91d24f41dcc917249d33))
(br 152
(k 0 0 0x0)
(br 178
(br 123
(k 8 25 0x9c8de0c92ecbaa820fa9c8791d20fa43d8713d2644554f2f26386b95a2c431c518bb34c4aca78ea0fa53cd551c5558316b0ee35c9e8ad049a1e958b129ea982652b07484227469c4787f0e91bc5a43b27e605471532363c98e13f04d24cba88f31ca91462566b87b2d42a49c9531322c4b48bb36a6449e9790f668827d2b1a253c5d91b2cc0a9344649762d4528871aa2645a4d308241ca78ad27aaf85889f9569982d46893e4fc3f94f1aa21d270c70871922a6a794b4ac37863a7e14f4ad612be136294d51555a49e8648d149c31cd313d25634c3e93e0b531c4c87d5e427c49c6f23c0d66395324e5849d0afa2a1ec9589d0fe5984ad6113e3444d8e92a2998648c72ac166a0a365b84ac9f9922ac5b95d0ea16e2745d9a219a5a8549ae354f3)
(br 107
(k 8 24 0x15225628c618691b61dcbc8c90ea4e8618a925e2562dc4087b2d443d5d0c35045044d1395a41021caa2272528752ecab23619c9c85b8e62e44081a95228ca58b798e23c24c7f13e34c9f9d209d36c3b8812a213a5992f1d2208998a90a531c8905aa3616e27c64a8e2ac498348c91724e86d0a0a8e4bd3307725c3a4a88532042a4890ab13e4bcc716907d12274aba13a21e4fca097f2f250c3a56131cc34541863cc5188f13e9c8ab166544498269391765c84e95213a648e90bb224568a522c4bc50c9792708f5042b98643caa94b2be1fca994714a2b45b89f41c4c8518b317624c31c891b6112548d34040da4483a99235417652cc088f266a0875102164b513324c4f8992022e53d)
(k 9 35 0x1fd2b2dc5586b2b62e409b5059d1725a426d7932210f14f4ac7516627c5584da7227e3fa022821fd61099156448a531c21e5b94b0d628c568971724fcad8c31362acb10638fe1b4af8ad17225c598b122c13f1d434c9916e368932c227ca989fa9e2d2ba9510ad9464ac559868a85b8de1390c34051512430c8b1aa25e0e94fca588b0e28a849b4e27e5b89f9a65a89b9792961c47931c2d4a50932e4569471628380829c98e244568c90d35e4d105598e324568b318624c5299a1a216a4aca593710e2acb09752a65c452d0f0c96443248131c588ad28e1624b8b311203e98e6443a94f1922043ca2a51c448ad0ce5b93a14711e324bc9631225bcaf88b45451d2f46c102344b72ec5483e81e4c712e4fc3e8ea26e5888d94a2cc34cb512222c688c919a0a6548b48a8a724e8688cd24c18e4dd9d2aa22c689911415e4648cea1e16a5488d8a8a1eb0897ab62569c85452f404bb36c1995043c92b3025bc4fd392c646cc714a354689611222b45c89d19a2a4b494716214f31c66ca796e5d8b349c5742828d8732749f86da4e2a418e6d9611925d9014f45444e45488912627c3f8a519a34d0f09c8a92745989f2ec559071022e474a662a23449f8b910e11e5489f2561769e8b32b6404f3)))
(br 123
(k 9 24 0x648a30b22543d86492e244668b50d13cc4ccd70a32244f4a782a9125d8649331521fca893d17f5a4b726e27424c911533cc2dca993e1466cc3f91268822d1b2560e24f98e28613e5d89b17916e1fc4f91228c598f345411253d7916a4cc4a899992cc85d8c935d611691162743f8950b2664518b308f224b108796e454449271223cc6b9aa0d1674c387f11e2545a86893a12b24c5486f2361065d849b1e28c598aaa9e48cc70b73542d4598bb2566ba8219a0de2564f84f03d2649198e2c45986396e06a2822a9924ccab0cd18e1524f41bd1b2be354aaa822d2324589a2b889b823d6116e58c878b52de382349792aa57c2cd435a4b895129e52c5852304c946cc8a392b1645853334c5aca795d12a2d422c1a44f9322dea784f96a6385a89f34c588d5404674a884fa82404345791532c2a18cfa9e21eb58668d72024c8a9a9633a264a795a08f2dc9719f2de53d2716109553c68a8e2de62cd0951246aa852cb728243caa8d74cd39)
(k 9 30 0x43c13a1363a88096e09e479411a753c5449f11636cc70db1fc36c458cd2245bca89568395f28e1b68d85ba962cc41c28c568ea2cc4b93716e584a084c9151463f8cab060ba84aa02cc961454a595515a5e466a8e26e20e8a8b206941ca893a1471d56916915651c4590119a448a3a361162d24ca7a0c74543d97269866d0f0de50c6d98e63c8094f09d48c2756f13e2b4488a910f28c5589711546caf8b4a9651d0716649813e0e68793258413e1d48915c459a654c5594f1aa274478c304dcb72026995329e2743788f27a3346a8d213a36cb188f4e4598b92c4101324568b51522e4b48a7a7a146a08639011fc9ca0e2cc58a4e08da8e3f92b15653c479232de4f4a889389d15623c3793d0922d4a19b66cc59846d6931c1bcc333a5c428e6da721b62c825d513243250113d16a548b92ec21e698a929e49c49cbb1022e4648d54cc23630c37a93a825d89515112a8a88a99a24e808d53cc30c5c85552740449ca387b2ec4e4ad26e0c95444f9394ac2ecd305b9a613e958951662ee5d880a4e18e87a2a24e4cc2d2c799f2de2cc9994326e504a8a2a26480a7a0bb112478a9266264b790f46c24c11531c14cbb23c6d8b32ce618a3a561f428e5dabe1b680837ad61722dc7f1411152e447951272404b512b156282af8c31b699823d410bb57c5996f17240537274d7)))))
(br 178
(br 138
(k 9 25 0x7f27c5d8638668e22245f87b2b2136878448fa0fa4784dcb517931c879326d863815cdb1124aca594717622ca1a1e548649d218e5182fd872cc43cb117213e75857c2f9d65b8758b913e344588b325656c5d88b27e50c5fa9e21e36cf30cf17e06b36c748c9102638b31722dca78a330c16e4593f0de324be9512de2cc5f8a098e30c5c8a3061af24e418e54841a723254107743c9593a0ca1853709d2c23a82753927e36c408910b23a4af9371123e887aba6b85f91b1025646a84c99e2ac2acc90e223c448b90b52dc1f52b1d21865184e90f27e5bc6a9ae478ab2fe5c495973102564a88c30fa27c6484e9460fa66cd495b2565c83e84c93a2acb70830692d4679590e22046b10f35c184a887d3a44e4748ab28652c9f89917e45810cc907a448b49412a28d98e172344b141c166274d116e2ac5e4b51d21a2a386d10f31c1cc750b092e6a44794b21e21e9b95216a25c6885593a3cc758d71921665b8d627250c8795926e3a4668fa0632d45f87d20e8d8a388d8d63245491613e2fc6890f4ac22c689022a25655d0c92f268cae9592ea41c4ba9e13f2cc7595918e3462cd4f1532dc50dbd0eb1ac67435ade0d653cc2a564c81949917e2ec488549592c21e44794333a26e3e8ab1d25a83e86a1aa1e86d0b518e1a49c87326e3a84b8a79792a43a9928083547d2c4f7)
(k 9 26 0x2de63c34428c6baba58cbd86f1872bab78b71475dc52d8f3dc2a235c4f94b31d0f0749ee10f3dc5bcaa98e4c8ae952316668b913a1ee9c97b106b595f10120e3446b84ea8e6d83d8a99eea78879861ee5a4a38e917230c8796218b5fcb79554f42ac564564f72dc3553f0b75c4588c5966166af8cd29e19e8784b81acb75049e8bda7e33cad9ae5487d1622d435cb318134466ac203335cbb0f710f5644b8d71765f84586b93e618bd8879aeb78324f70b735c3dcd519a2fc5852b10f30c22d072b62ac2b6839a215659a7209d08b27c5850f51c5854f0e64f433c6ba7e2fcdb0ab19e41ce90c905b8ad1766bac22726d9d90c9132d49630f734419e4e8f2164324891d2565510548992ba19cc18731463a43095f2566b93f17e5bc6a87917653c5f4b52e53314f14b4dcbd89d1ae36caf8b93cc4cc4cc9f12e3445c87b93f53c2dc4b8e92d24e49f96f13628d0710721c6d8c711e7582fcae9b62a20b536cae94b1762a43a851504c396b1071ec6a99e27a6188b0cf2dc28e6d9790a21ac5c8811662dd331d617e58833c548ab31cb797b2662045988b2fe2f6af8b716154c152a096911641cc597f2de54d3d09e87493657ccf16e22c5698517e41cb795369c4cd511070d62a47496f4ac2a43e92b2de519ee1375046d95b27e7986386795216461c890b574ce093729650cb88c32565744c96943d1b))
(br 107
(k 8 21 0x5452b0568808bf52cc31522dc30d2b51c1fd3710f28eaf895ac60a0aa25e54715943c558a519256c5b8fa14716b27d150ce2dc5d95d0f65ec7995f2a628e959162964dc52d692a65ecaf9632b2574a8a7a13a1922e42ba6198e36c504a9454404b729a9f85d8a914a2b45c96f21e574618b5a563cc6f0989462ec5499e28230cac95529a404d387b13e5dcc396b2962dc4fd470de54d0710118e12e4e9810b72a4488c120e4e4990c1354c927474a565fc28cbf31633c51c9f0cf1ccb784550f33657c4e54719e5bcac97221e488274b925c2557b2b617e5584a8ab4fc5dafea3a7e5ecad92b13f57c6482f1062ec116b08be1845585b99e13e1b8990de19e176bb94b3364548093f43cb795213a27c3f84aa1e2fc5496f36d33)
(k 9 29 0xee13e1bb1ed79454cb98728e2b46a9af18631c1eca30bb5fc4084d9522663393f17918e8d9232aa0a351c25c5d49f0f6a58bb15246c31a6215d23c2826397b4c431d631a25ac5695f17e0359922b49893d504a696f2a68d88a88f15c2a50104ba7e5889f98619e3d8a38bf4ac30c3e898a7e1ec4796b2be4f846cc722c23c1622947d12e22c891371a48089b8b25fc989552b6564549392ec4fd3311554cae88f15127c8d8b115213746d4d0c75bc46d3f1515c4caaf22fee08bcad223d7718e19ccb97f192564a696326e4fc1451b18629ab7ac22d64ccbf95929a575390bf26680899a8e4ac4cd5505aa8e27ebc858ad25645a4651372ec5347b09f33c31d2b23698a1e6d83ea9e2a23448096f2b628e8a94f2464ac2f29ba7a1b64e8673cc2364049994f0ae1a44788b13e8793d1624ac4dd4117630cb706392b1a236d3709ca023cc518db2b646ca38b14fc8a89f93e25cb79333ac2d618ebf8cd2961fd372024ac9196f2be56c6189891519ea38a914629e5b8b126622ce916b0cf31cc798311e66cad86a8c746cb78971822fc9f88b05ad0f1f44a85f8b9674cd83ea023244e44f91e1462c8a913f2ac66d1b54c18e678a92827486396e2a6af82f25aa1e22a548ad11b2745055b31640422c3e8cf11e294c711b3a4a79b61b654c5f8ad15228c52c9f2be1065b8594ac4046389f1822dca793f3ac3ac8d91511e3a45194f2962e45b8d52c42568796f27e2b42f8591622fc478cf30c2fcc58db0db3ac4797951c05b1f4cf15618c9f92b11613e518b115a146648971822fc618e94cc19e9989993e2fc6190111e5dcaf9531b6aa830c6a89114610c1998b33c958b148d07)))))))))
(br 138
(br 160
(br 129
(br 131
(k 8 29 0xc1099274b48a90c136cb193715d22419936cab32433c25cc928cb09530808a94ec4dcc91061fcb194746c27c13a584358c32ac5a95533c6d96311e4dca785931a5c49f85895222ca9a7215646c8703046716a559a60b5112325331612a46995f11e6b965545432fa254aa9565cc9b98d3022a4404665552fa565752c22d45555d1594e40aa979511674e46093d26e5ddbf0acace50c8f2a655ca784ed8363ccb82a53b24ca595b1ae638564c719251cbe96126e57c518932a636ca788f1332a45a9631167589984cc9d1920cc4686b2ea2669f89f2a234c509563544589c89c99e618d709f3045753727a36c438c72a653ccb)
(br 156
(k 6 27 0x469762e22349d07a86393aaa96935a5c4cf1a226634c59d614ccd18d313e5ccda9c135226cc086b11e3d48093a284ada8e33269d4f14f30e9b85ac64aca254a78b12b2a88594cf35c2ad6311631a9f953)
(br 103
(k 8 25 0x147095564b081a2c5a5e18e1562ed47166ba97b2a45d54b0d15f44f5532a216230c3b8b331624c3a8911a2354bea7e12e2f2b388757c1aa2eca902149d156254c795220c38a8e4f4bea6631658c6a8c7286544668ce34c378932ac3548f0478eebe851c3293f2acbe93a2aa9997b0f613151d4b09d27ea9812e55a5e52c80abe4c825caa97718e2352f13351cc908f262674599792a624ca59432c22eeaf8c946c266549ae1672864c48095511e27a6389362ca98d708f46d3b04bc992acf509d9920c946c4999540446c9713b59ca395511b4f446d632a65f4a58cb2c24fd4f)
(k 9 42 0x8098e2f25d89f2be4fc589330b091b1165945a91e354b38b30bc91b3126a52f0aa9014bcc684dd872e2d494f18265c49aae56ca98339572d6594c388d27a274d482aaccaea9895b236a386252f4ec36c8d95b1314ecb29772ce6b98e189116a3a9631eb193308d57c2cc98a7e08f36c31c9f32c13e989993aca90979824c4599531762d4af93f0ab12f2a43d95f46c588639264b84e850d2f3324ec458eb1b662ca90f65844983ac4d93b1572acb08cd2c65487b1269b9531961752363795258ca994f3025e4bb0fe184a586d9d618e6095d12a1ae498cd12232c3a89711626c6987b15647824c5588f11a638eb196604488d311650817531c6f2a49d98912a3342a8832a634c458c127caf84ea7e1162ed330c72d4588d230cbe821ca93165f49b96b2ee25c699671661522369b898842aae62c6754327a2ceae96b2a234d2f0bc9014bd4f1374ec53ca395d0a94f4d499d0a94c46993e11b2a4598c335cc706da3662c459632d45895f5a4152978ab2ba664aa96b1551fcc18932fa584b195b18652caf93315f1aa9f953024ca913a69c61a6254cbe8d52be4fc4895d09d4cd470a953c2ec6ba762c55916713d51ca983b84e91e5e4a8953296b985589b4dc51cd10c11d43048914753c29ebc8a331650c59a3613d51d970c156c4f4a79262aa9d9320548a897b274aa8c33061c4508b30b31d4274c1199634236369120d118627ca1112234548688da1861aca1aca36cc589ba365da5e24c6b98e06f53cc5854a6e18c3d8db13e5644995b4ecca89bafa4fca995f0db4ccc9))))
(br 109
(br 122
(k 7 17 0x2c63cca38551965d44689d12f06713a938979a64c85d8cb0bb344890b55844bd5913711e2c82ec3e9122d4c493b2aa574b898e18e5f81325a89511e2cd2f4e44dc5f85ed374e5330479762cc31cb88c311e4fc4c8b327cc9)
(br 101
(k 8 28 0x5b89d0ab13a6b8592ae1fc8097127e54c31c0fa638bf12a156b38971554dc27c6f0f616e4583048b35c4fcf32a41529f8d72fa1343687112e33d590a92c5310d12b211619e4fc6709307d33c2dc7f0de4f422c9f35c2c851cab26e2c4459221220ce8d97e17e4ecc793d16e8081bd3f2f622d592a53313f13f4dcab95332435c9ba0e0b725cbe9472c622c0fa9b8ab19c308732361121654fc4f87f116549ae2cc6184e88b54c17b584a91167985588da8e68ace184a991b0d227cd685327a1dc4487b1625f44388b186254910b23242a64b98227e3242ad4706527cbf08d16614c688c31162c45b97d2a627c798678bf13e4cc6897d2ac3055957413f1f43f95312a4f45f9520f45b85931d2702749733c4598d17e9c80fe26ca999e5488b0b2224ab85447d0961644592731c79831c6083e344bf1920ce9ba4609f0fe338b1031ca927c8da4e4cc808f31224e4cd)
(br 157
(k 7 24 0x1551ae1370b9952bd9b517b2866d4b398e344bb2b69789b95f33c31cc91162aa574d31555c44bc63a7e132be8bd84dc9b9766b8935cc4153d0bb31c6084f5371265c4ceb122024caba3ccbf84caa216e9f86899250c25cae96957d1b09118f404b297f2a256caa89d0a9324ab97d1554dcb389f41c1522c45d8932be34cae897956c5ab233a9c86493f0d333d23063b1220e4f51b2b24e55313f0cf46d33)
(k 9 32 0x2fc17e558d113a25c368c92ec5744e98e0fe4a95b21615325ec489d2b223c6493915548d470ae97e54c4e93e2ce4dd3312f5c41124a8b5089574d719f2be8385849b85ba3616e3388d9a2548970a925431c9913f64c49c8b2fa544618a396912e22c489390a9254575590a916446c992d431c8d93320e4dc46c4591a26c4fa021ae2a263a1623610ca992726e1ec2a89713e19cbe82fca92dca888b1862b815349c979372fc20c6b96e344a912a17f574e29bd36a4fcc09432a65e4c689546c4b83398e264be951224544b891b0bb2ac6b89b3242546105d846d7331ca912a4e4654b4ac21aebe86b8ee26c83822ca9324618d12742a42d2549a90ee41c6b93332225d1b27e56cb382a59d322369552f25c45d8534dc6b8cf2e61fc1928d91e5c464cab2ce26e9f89f2a217346c339432ce4e4a889f31c62c8d91634c2fc970b19524d8c3029a5e62c8d96a13611b2d4991dc59caea0ecc8b384598e12e8d8d49671929b8979732b63329ba7e3283693918e46d7d0b39470bb4dca90ee41c2a4cf17b31c21c6d0832345ec8f0c711e4f8549364e44b8c31a6b082361ec4388d5ec31d3f08226423cb38ca2c2678bcae23244d9524e41526b97d0e223644a660fa6190727413a414b98bf20e5c4ad9275e46199d322152b09a2b290a0d21064c9472aa4049b827d692ec6ba621630bb2fc46c574c70a92ec4fae6555372e256c2aab297151c5950717b12e5acaf93320e2a4b895928eab89b8ab35c1526b9162ae4cd3d2a627e31c2a4cd1ae5641aeabad2988678ab4e493))))
(br 104
(k 9 32 0x999630de2d45085d16220cc69612fa52ca795711624c9382a52719624e649570f51969f93b0f65f432c5485d16a2769fa6616731c830ab22c33c9341c19e63af628620ebc97e2024eca78b11425fc5f8c946c10116e658cf49c6753b2fa4f55308595225c8d9572fa324c09371ea5a4c495327a1629392f51c085ace22cc08b7236584cb4cc4c95b19a53c9789d90b31c4cc9794225e9eae21925984bccf2a65d8054c719e5ac168450ba1d44197d0cb27e54cb188325e154458b51a49da6218e33c192678891b451c412961cc5d85711653c978a12ae6dc4189948c12f31c939612ae838cb19a2ecc30be93a22c5b9371862b697a7215d2fca194f2e20c30d22dc9da5e52c2653f0d61648089d9126385d8c713e558be89917e4f4b896b25e9989793f41c4fc73031ccb276b4a6210128e65a36698448b28a89232d64c5712d22b651d950a926eae93d0892fcc711b53c2d5530aea6ec0842d575cc324214bf146938b1050939302638fe10e658264852ae32c5592e57c28420c851aa5f42fc992be4e49987727c0ba558b110e28c54cbf0c734c6591b41c13e9893324ceb0549712c62ec189672ba6e4d485d9712ceb482d45d93f2be54c2e8851a431c5d95708a1747595234c5fae6126bea62544c08911371669389b8d55941ccf508d9760bb46c4f8d21222c8d31325ac6250126e9d86a8a3a364481ea93aa64f42a5712b64fcc909b9321a43253f15b2cc5d8b50ca5844e8d50d32844fcae95227e9d85885d9522fc6f15b16e44a462762ae5f8f54e4f7)
(br 99
(br 179
(k 8 25 0x35c32cb29575fcac8c92e256ca18659d69389510634cc08c932e2ecad9572e23dcb714f26e41c8597f54c5acab17f51c296758209ae41c5a81f4cb4dc3388398216e1d6478ee61c698f70eb53ca3b1e2ae23d3b1472e62dc284992ae2246994f1922ca839374fc26e9d94f28e604cf10b0c92ac5a8bb3d49c8565a728e70c5985a93b34ce69692ba4dcda98b0ab5cc5d84ec5756541c554d3166c389d96b1426b8858895ec34c85b1e2762ed4f06d13a51cb88950d31bc5a8c93d43d44fd6549c3325094f2f625c348a92b249c9c9750c2332699d611253c4a95d27e304ba8f52e6aba5e2161ee4485193b216554a3a7e27e698b989b33c2a4eb0d32a2304b889530e52c9f8cf276a78a78a14bd23)
(k 9 28 0x1ee28cbd99b2025acbf9555cc5fc2fcbf95227c5653d35a4dca8aae1552fd8107d49c13e4e8b52fe22ca88f709948c32cbf3ac1324992746c6b448d2718220c4a97110e30cbd9690cb27c8da9e2165fc0e49f2ae8389892333c16a17f665372b64f4aa86aa464c9610b73044bd591370a14bc938d72962ecabae60bf304cb1a914255c8595313e19cb5846da94bc1327ba462dc46ccb033996264c106f26e33c83926322ac95225e3ac4f89918660ca997710b3dc459751a633cbe9b912f06b9529bb329885088d92f20e3dc679525f44f82a4eb2dc13e5092a236658479160a10de22cbe8d54c45a8cf1062fca390724c2dcbe8932364c8b29011965845cd3134c4bd591870d720e4dcc5a3627c7b88b13244ad2ae82acbf0c7a6e7b97115749c4f97f18641c679922ae23d390d70a92ec858cf07726e19e8d9ee132448aeab22b2918c92fe23683864a9e4e53b16516515b2a237942839cd1665ec6b97536a62d2f1960c351d610b554c32c6995d2e256c648b314219cc5a162b6ab8a994746ca7835d8f36a0feb998b28e9c82dd2f2b21a6ad97d19653c6ba762a69b89d9260ea2762d4d348c34c46d6533c5d42845ed5727223d7327652cf70ab159356659cd32e15652cadae633c3dd3b17334c6ba629f8112a9a4e17e304aca7e24c9e864a6e2cc5d94716a33c5756915d34c9d8aaa723dcf5))
(k 9 24 0x808911d627ccc96916e5545d96727246c66898abe17e648aea4e7b89c9e611ea784c88b284618cb05c49948c5b85b13653cb093d2364c49c9371262a4cf276099899a0e44996214618b52e62841b46199210a3548388f16e274a9932312564950cb2667a86baae132988bea762f69786593b3125846b9315c4595390ad85f95b0bf62d33276324a59ae3169c92324e2ae9b95329e2622b6ab8931312dc939ee26c54c5fa161ae4ed0716526623c3588b2625cca790727254c919571e642c4d8cd0de50858cab13a324b394f2ca4ecab828e55a66324c79270826b8b70449ae9b85faa61923788b17524629e939e61ae4ccd509d0a392e558a31921cc9b9531332dd072726595204aaa67a8938b256c5493715655c152678c132c6a8af9ae2ae2aeb08d526e1526b90b2fa33d310d74ec3552f18b1aa3d4b0a662765647a9a61424dc658f71ae9c9660938eba66b097f2b64bc266aba621bc4d9730cb324a793b1261964ed072a4618d346d3f)))))
(br 152
(br 157
(k 9 25 0xb999e312ea881a564dc4d8f713f2565f4c717318940c958d52fa4088192b166a983b8db09b3dc63c5c8b74bc1f46a95f1963cc5baa61265643b8db16e4047993213636c5b84dab29f8564771bc31c4d9a11520ea6d96a1695c5d10b8a7e8582985c8ee9b8d885c9932166389b9b66a4a984da36376b4afa2be35c508931725a4a59552ae4dc5d9531e632c6396616f21e4d8b10de14c9f8639a621e6788b17d35cc7a0618e5a4878d51bb2e42d4931662dc22cd74ac56445897959116b495f2ae9eaba0a931c5591b12e12f33c6d9011822e69baba51c2366d93759c4dc264c7b2e2e4508931525b8879963cc274d711b18e598132b79b69e851d6f31646c13231c770facba0617218e6d8879a613ea38a91e632cc786396635d2b04eafa2e6678b734e52c4d863a6e4f44e5572363cdad0958b90b531cbaa1e162ae98f15264ca596715655c3ccab9aa1ae818b323645ad625631d472b2684ae9552a6414be997136818c3b1e2ba6d93f2be13a1a66396e20626cb31963cc33c9f92b28e8589c89cafa2d4609032b20ab1dc959b565c5bd3d15727eae8598bb21674825c931766948593d13a5c8a38aba0657da716946cd709b05452b0d2be89912b5a49d12b63c4ac4e89b2e46b4b896d2b226c4512b5bc2e55d1392ae50ca39593550f30c2742ac274b39775f4db10b2a41dcb317557435d0307717f4fcb93163548d95727a998638bb152043d034e440afa2a43a8d51264e8b705ba6e46c558a913a6d8348db32c2562ec4f8db4bcb30d342c4fc63ca8a1e59ca38791b61b69b91b0b8a1e5a45c4db3422ec9e8b91aa4e84f96627e2e50b33c31c5a833d7d13a5d93725618f1bca195b1aa8784f4bb0752d4668a113a6849589920433c50d0b26ea385a49d26e2e4a39a60bb20cb73dcd1)
(br 129
(k 9 26 0x16f12633c4089d26e3ac6586795623c24c5711aa387b10f36cd89792b227c618a98619675bca89431534f4598a990e2dec886183b96a2de5753d5542a2b49721528d8aa9870d6b58bb16b1392d4db2f662cab91b5cc5cc9c969182a98b9af22d2a894305a9b6554d4a6e2e6ae855499092644a88a8ad21025c8b50aa932548b9af22aa5a55d11b16930c390ab16a6b4a8875176644db4f455c4f419d3716d1141685d8eaa395d344c700ce68a8e54c4e95131a4e4aa98e5e4619631d61750504d9b621c668d30db23c638a30bb30c31c51cc32ea18eb59792bab986d95126ed484d87f07b33c5d8d32ae36c2e9633450f0344b58eb51cac8471a60db274772a26386899a186344698bb2a29e85d96623c2ed1b05d98eae8b10c713a2a43c9632724dc2e96a2864d8de1672ae574345511460ae3a8c11472ec15c9d0e21a65453931cc7a5697859869a5e344ab8b50618db33c9595b51cbc9371969f8619160db16232d471663ac6193728665c4d92b14752c9e95b2ae9984fcb58db564d7)
(k 9 30 0x1474fcc31a134c9b863ad62f2af8eb1ee5f4459530d7414296a993f04f8b71622845c89d1e6618bf2724dc548aa9530a11829e93930e5444e96a272574db1fc164b526e5bc4f86d9662e46a9010ae2c44e8a92643826d95d1aa30c79a1e21e5ccc58db16a9f86b8bb18e4289b82644f55d31c4f8ee57c264a10a12a4334db13a2c4eb4bc54c8b0a98c31ae3b86dad6186958b10db4fd0509faba7baae1b6998b5845a5627cbd9330c75747b95f063932a984c92a1e431ca942c02fd0f2362ec548ee4e4558d5172ab8a310a2e24e4c7286978c327e18e698f703498e5f4a987b2d630c978a942c679a218631c54c42c9ba8e52c1f49b84aa8e66cbc89f1522c46b95f3dc4b87b0d75ac5191b0db55d731574fc5b89f99e07b8bf8ea20c3395b25658c559331868580ce7ba16d396b27e46c519392ae25d733440fe575531475acac99b1624ccab92b2be758b59e62cc93099a1609d31ca585497626e99a8e4fc7493910527eac89f9a63ac14cd72ae28e55ca9874a7e6189b96e1b6458b4863ab23450f1531862ec558bf216798939531794dc6b8b718643cab88b574cb)))
(br 156
(br 145
(k 8 33 0x1870b718e2a65a88b21e714c19771222ec4eaae4fc828852fabc83d4b317d2d40961426c4e83a20a1881144eb0ad680fe2c5571665a92a18e3dc598a319e4bc8793f2da6649e8da0da992abae21ee3ac6d90531a554588469ea5489793f6c427e7b8cf1a63e85bcf70d62743d8b11165fc438cd19223c5b94725e2ec878a91e63d4699420c73dc2a9471763ac7992614221e3ad535ac2dc1fc879732aeb58bb17e3ac6da5630a5ac1ee56c6a9571322ed0f4ac798a90b136c6257116623d3b0c710f09d21418eab8ee3d4db1875cc55d792d6256508bf19e24c5998613b0b91dc284bb2fe21c5f4c496f55c599ee2766193717e17e6d85c4b38b33dcb796128e5b49b93f15630c699ea4bc2a67b9732c231c6a8ab1b64bc9b9472a250ccf03b97e2ae7b9d616e2fc5993730e2c46a95b1562ec358cf186499a219e1a230c2dcdb43c5d8c71d63cccb)
(br 151
(br 129
(k 8 26 0x59cbb9570ce18626430cb5b32b985ac4693d13623d5560c355692a216a2ce358a91665c4b1ad6c59d13864ecda93f1650c71722a56b2ee16a6d88d0ba6d49eaaa3246654733c2b219236cd593f30651cc3256c3b4e09d31c4d8bb09d55cb38d52a2bc85d95915933d4f0eb29e17359ccf2c655cc593f1b6544d10c729e564598a12a25549f0a30db1862aa6793a634a895709d21c2a96327e27cb48eb54c4ec1dcc92d66643586199e1925c95328e828c58991362a2678d530e2d447859ccf1ec31ca88b92a69d863a562a22e6a389f11e554ac8ac96a2562a9762769f82b8aa86f49d2e4c734c2ec1766396a2a4db43c3061b65d86b0db51cc72c634c4f94f4dc0b21f4599ad1a2674bc97133c9e86aa8e1aaa79571b69986784e8b11860d6c39b63acb18d32a24dc33cb931e31e30c6f34653c62ccbab226ea38c59554cd07)
(k 9 25 0x1d618736d3721e2743acaaade2a6548b90eb0bb61cc71874ac4ac7d1aa16e4acd715130c9f8758bb1ae798958c919e2ec1871a62ac451510c45daca20e958bc9ae16425669ad63acc713716a164c716e4dc6b8bb0b52ac2d49b11e235651221b42acc936c1e4338d517228c2652b0832742d53f2a417495056cce9a6b28a38bc9a62ecc71676b4648838cf1ac31c67ae21746a8699d6099164359b6688619510d35550521434454cce90f162404b68592aa2a56517651cb58b310f0eb51c9f95b2aa69868aae2f25acd71e65086890553c16f5ccd29a130e414c6a8e53cac9551662acaba661673445d8b999e5ac598689a621e2ce594d311ead98d16f55c2ccd71730c75645ccc4ada2da688adb6a1ae808a9b3a1aeab8c3aa25a861a0a63959152594e8905312324da9833825ac4f8b314655c5c8d71a6aa831cc316665c558d114636da31672562ed4f0559b6998879e69d86783453f1066843389d0de55c6998f2b251cd1883a9e0cf59d6b31c2e47b18b2a69b8699332aa558b396618e554ad96b16654cab94f4ac53ca90ab18619e51d372e254c2d4d69650ba5443a8bf1922344798e2ce999b62aa43c5c94f3ccf5))
(k 9 31 0x4ea1e41c99aae13a5494b2f2544a18cf01554f1a62ac658b518636c3dc9f0c71ee28c2aa6392a284275ad38218e5487baae1865bc9f2b62faa78d543c1722a4638db43c2aa878c398e34cc3156354ad9672de6ba5612b5bc2754f3822566a887ab641c31d8b296b8853cd32b61dc2ed570c762c4b94b15620e658db30a50cd104ea9667a762de35ca194f316664b08d51722fc53d0f20ea386150f1b613341c618a116a9594f2aa50cad8731522ae6a84e92e62c58a1e59c29ea595533c6da7613b29e2e4b2afaa389d9a628ecc8b5ac258d0317106ba06d69991523d49e887b1627a5c8d52c65845fab21ee0a330c1acd12ae3a41aca10be1a2648c39261dcb38871aa2fd0f0b753c3f8eb1965ad5311e0a94cc67895ad64f440d471ae584a8a6e2762762fd331a25988182aaadb0e62cdf9772e655cb886199227c31cc18932aabe9a30d132c6a96f1ee53c30d030354b730cd74ec16a4e8d116227c5f93736d3f13f1873dcf3)))
(br 168
(br 149
(k 9 31 0x13f57c7a8cb27a36ca78b72be55cb486db0e325370d132cb588b069ad63449d15530c14287b1616ea384ea9e40c798699ee0db27d6f19f1ee5586488393a9f84f85b9b634c798f71bc304688c31a641c819722aa1425bcc90c94fc4f8cb1371f462cb919d15540d4f050aba344a79122d613e4c8b8a9e26e3e84a96a1162ba1194f16e2284eab629e649530db30c6ec573a4c71032cc16a16add8469655ace9166164b48c90c7166274c30c926e3c86a49d13f2cc5750f26e324b935d3b0af9aea58bf06395751c4a8db0a10c355c4a9a127464831cc923654c5595f1d26ec6d8b517e255a30a1344ae9630b28d10d136c4e90a684758594d10b9574a11929b8ca82145c8a12d5372e243cd08d48d15749f8c916c31cb2ad612a30c68a7a1420c93acc723655cb5a9e1a234c36c5a8d331c2f6ae8d12da5c4b595b2dc34cb329e14234cc319226e0fa4e8b535c79a760c930c5989113a53c5a85a8d113a698f33d451c20e51c875bcc58cd29e46c5d8b326e3ac142688c309b87d51c618aaa7643c231555ac5ad3d13b17f51c5705726e34c2cc2305720d4f31d034bc5bc87887b025cc1f4bf10f32c43d6b29e1263dca58cb3ac1ee46846a1e34c3a4cb1b66385f8c730c4fc50875a6e53d2f0f73cd230979ae28c4a95f0c727c31cbf1572fe5ecb393d22cb18638db4fcae84d85747f2845985c97e4ecb19571923cc991611ae4486086a5470fa5bc7a96719663ad60bf2643c88331658caf9572ce2e46d9a218206b1126395627caa8b516232c27c7918b13e5c828c65a8eb389f8c736c5545c97e35d070a118632c498992ae2ec9f8db116748ae8d12ce55cbf9951664dc5d8bf09f27ed996107a8c3aca324498bb1ae9b9570d12ceb49550f3116be8aba7ea3855ae217e4dc4dc932762ec74aa61762fc5c8d72aa3a5a10a317e918608b113e67d6b09f2fe4fd3d3dc1165c8b313e30cb889d53d0b)
(br 145
(k 7 22 0x1730d112a9b85fa862ae8794b0ae9ee9f94f0f73ac6188599e0c33453b13727e1fc4790f17e6992f2d62cc324f726e9d87499627e85850ace1fcce8b50cb54c5f832480a6e1429f95b27643cb5ae6064a7e4dc8087f2aa7b8bf2b64ecc396b55c51c9b9d60cb2763a48d27e664689b9106324ce9732aea782d53728e978ae85ca7661828d5d1266798e17e7989f89d96a2c44bc4bcb52dc598cb0b75742c4658c316a5f85b8cb33cdb)
(br 151
(k 9 24 0x558bf1622e461831d693442c65acba8f31d6a996f2ba5fd472364143b9871871421b6878b92369f95f0db16332462cc72361a2698c2a0223cce8e91ae2ac344a11621a21d26d96a9b85b8d12cc284285872d6aa834ca11a258c9ba9e16f0bf0b1274d11472d4aa9b6564b88a998656c2d46d95f16642d3f14202ed371dd53352202b39a3322414af95b2aa5c4eb1715ac798d09a91e6644b595920a5a4aa8d711b4fd3d0eb53d5713f13f2dc4fcc313f564b486b99217530c59887aba4fcadaa6166798378aa90f57446d6b0e96a42ec4d16b33416cc30e90f226c4a9852a661c448b52742cc2d9435649f8ae9372d656c5b9013525c444899214649b66153719e6445c9a927e164b597137642c648b4ada1b69e89f0c950c2dcb30b734c5a4a13445754f4ec18263863869a6e554b910f4fc4a85c9661126d97110f0c331cc39632e241c448db5646d4284c716661cb586f11a304aa8db3243454f13f1b6799ea1624dc4484b8ae9821b64dd470ea28c2242f08613e5889b9a21fd070c12ec27c5709b96227cd323614734c878bb2e45984d85d9420ea4e8599722546189f27a0b95a461ad626e828c3aaa2ea3e8618d15741669baf2186748224ab13a23cc18a12f24f43a8448fe13a5c8c32762aa59932172264448ab05ca86648c11664ec9e97915c57461ab2147264db31c32646cbd8630f64ecb196b0feb489d1824145895f060d4731d3753c57cb484e8592e45d96d10f17261825aaa174264db0c7186668599920bcad230c9f93221e2acb92be2d636d3d2da688cc9691325ac3da9e15f53d1b0c90fa8299e1a2089142688a3ad623c5c4c189b2cc9e94f2b26386393e57c344a30c72e42e4b13ad03)
(k 7 22 0x2c4b28d132d4f31c479a116229ea38bb16a34c3d89f9b629e5b8b314f4dc51c2d4db2062ec5c8a99923129f99e0e94fcc48b72ae27ebf93d1924dcd714f10341d6b10314736c6894f2a655d6f0b1137574a99ee9d8bf06da7607a1b69b8e932a5acba99e52c2b8599862769f88b0db5e4b08bf1ee54cad9671d6af8f3))))
(br 170
(br 128
(k 7 22 0xd31965f46daf2918f321e36c7589d2640b55e53f31cc48952ae5a52f16b51c50d4b050aa636d3d1530db31cc314759c2e663818e6d8b31a62d5231ea55d3f1614f4448e92d2ae86792f2fa1429393d1022347996553c61cae87baa63d49f9274dc604b4a760db2ad33051d59055a8eb8854c795a4c4851c6b15333c5d8ab5d462d570ab58c9f85a8993ac2a4619b64cd2f05aa5e53d371ae13a66d7d2c257503)
(br 176
(k 8 26 0xeb07590751cb296b4ac678b31b62ca9b95f31229e748b2a7e5c44fcc314f5e430c6586b8aeaae32c9f89f4acf313f5641b66195d05d9ae156ae8f717e54cb5a5624e9b89f93753c4fcaeaf227ea58459ea858638829b6a1836c2d65c97f0ea45889574ea9792be2d6549592e24dd3d0b316217633ca91423345950713f2fc2fc3e88b1022ec6d8d32be53c6197d4ac256549722e2aea661b61569596a0e910531c678b953c358813426246d82c55718e28432c22cb1172448be96a33d5d14756417263ae629e172ae8693d40eb55d5d08b1d6c49a91d214c8d2e61ec358cf1562745b9966e4498c49a113a2dc6f2b23d47b8b52a43d56b0274b736c408c71a633cc348c574b58a396931d03)
(k 9 35 0xb786998e4ac5ca8e25c8390f16e59d8714770c51db50255acab9b134e62c574594d34dc16a9b8f230a256b593a9786993b13a5c4d3a0a58cba8b7b46342bc8f7031d4719ecc89320a32c5d8f736e5d4d3a9e52c112b2a8619e30c6384ea761547b975196a9882a4e16f1eea388f1962cca193b0994dc6794f2a685831cc58cb4acda8eb1521fc478ab20636cbf9a733250c8b0cf20a2dc818db04298e3ac5d8832ee59cbc816ebc8c761c990f516a51d8b2ea0c3a7e7a903165156a989517656c40d7930c40d691872a65c57305ca7e9989f82fcdb18e7a97321e3ac4a836ccf10e3ac21cc721e818838f55c417f51d8754c40d6913f5e46bade20e35c99ad61470755d485b3241cbc8bf16e69c99863acaa7a5e20620a6d8d72cebe88590324c25d4b0879a720e2e2b4b0e5d46b90b2b617540d4f1a612e22c5d8c31a65cc5b90f4cc41ca785d45316a4fafa2ea4cd6b1ee9d859cc718720631d3f296276a79a716f36cbe8bf1d654c498cb13f4146b8f72cc16f31c488b78ea6244f89711635d031ee326a394f2f616f27e81aa669c4ccc69ea604498cb12f42c82a7a1865aca78b52665f42c89f8e62ca4788127a2e4b984bcbcaca414c71332cd27043c5ca5e5f44595f4fcc094312a52ca796b2e64f4408932767983d4a7a7e27e36ccb2e659c59d6b48d59)))
(k 9 31 0x152658a11ae2cca197909faf2b8868aae24650ca58b92e685835d2b5a4142959072f660cb898624e1ae51d2b2f65c4bc8659b6b58b98679a25ac5aabe1a23523cd2306936cb89ea0a92e65ac3d57948c5c9430eb284ab8c31e641d530ca8a9312a3a360b72a648ca39a23d53713f1b69982d4a38c131cae8d50699792ae6045998e58c75ade584838f729e1571d658d2f16e3dd530c724c45836c59a4630c838d31e627c638d729e63d3f20a2c2938639532ae41cb493b07318e4ecdb32c17e6d90717662c9d8b893f35d335640972ecb7a5e2be838c713e13eb995320a4cca38d714252c9b92b40c1aaab94f2c627c5f8b7362b48b49575d49593f13a2ad2f14f5ccae8559ea206a18931962de1aa5bd2f4ec2ba478b32c655d072ea614c48eb1963dc5b8bf1123446da8e2ae95943132324ad8f327e6551b11b1ee3cd810b88db15222d6911258cac9951e657c9f9ae2b2276b9a6625e93834c5d8cb2865ad1b26635c5f95f16649c9f8c752c5bc4fcdb1ee4ecb98d518e285230db15d4ac8193f26653d370ae9812f6c58c316a46c9992b26e57cab8f52065a46b8b35842d67b8eb25657ca793f20e40cab9732762e69789da6e1668d8a154d01))))))
(br 150
(br 133
(br 123
(k 9 25 0xb08ca87f2942b4459ea69450587172594aa8bf0b91521762a4cf2d417533d6b2042642d424cd72a42a4bf151054acea093e1ae3a8a08de13245854aaa16a30ebf902059504c917f14107f3d5671aa3681eaa096559d7131c2d65b55332ac2933055533564918a50ab3244985fae234cb48595611ea2d450a822aa5c4988b212627c5c8c914a458548c1b26408408a0a96758d50d78f536a5b459931504c71552c2799854fc081294b524631c59d6b0c75042fcc914163c6a93f05fa66504698c730a2ed6109f96ab7a5616aa09570be264b3afe6a4cd86527e584d29850991762ce4fc378832deac96917e505651535342b25688a1652ec3f8bf0a92d49105694114d5658d0b30b492652cb3b1e2ea10a3fab268457d6b07abf93e2b25945d9e61762045f96d2e659c3785d8bf2625acac995215710850c75acc78b10d327c5d9a12464fc4c4bf4ac2b4c289d2e2584275751622443288905a2a813a0de369762153133e20428cb916a264488eb0d62849593f0fe08b2ecc717e6a831d6119e654ce8550c219ea896d17e2b4448a88ba6485d9a135248c174c9059992b885c9024fc4dc9113217e5485985c99234c5483e9762fd5906b27e27d2b3d4d1)
(br 107
(k 8 18 0x5cc2652726e654c396f04c98e16ac285985f132284a954c6142a45fd4131c4f8bf0b32643a9511f42cc6d06d30a13eb58bf1572a48b036b0a6185cabe2945a96527a938a0ac24ec6196f2a26146986d26e958448b52d6978504b0aae52c6a9a136257cac9a330e5ac355535c4352325374cc54c6385a8568bf54ca90a917e458458a9952152ab8c126455c2fcc761c49c571575842ceb096b2625549e93714154c9d1732ae17ebd8610ee4f4a092f4cc15f5045f9524dcd6a56282152262b793a61c5d5535c42c21514ad374cc639271b42d2565652aa2d4978c730c4bc5f96f0fe5544595f26e1b4a991e06396aa8961614db)
(br 103
(k 9 26 0x2a615150cb593d2b24ec9b8d516d176354c91ea2b4b896b246a896356ca696931e644549811aaa19752a60dab0ace2a2ce931296688b38991a24bc245a110658cb50534ac9434dc638692ec4d95b2a62643f88f3266d85acc725c12e6389dab24f4c30f50bb664b9a820d526250cb094129654cbb1375bd5f0688a3296404295411410d158ca58b4b1a25caaaa62d62ccc70db2823d8a091e29a97ace2b25d4c49a72de3543d56126e166aa86a54136cbd92f18656c584ac931535bf05f4f42ec54cb316a16a6d8ea2c252cd494d6141a2505671aa23d9349c58c2464cace4eca5889172504d3064a6e1022a46487f29a2ecc694336c558a197258c565711aa19ca0a66266344a084ccb8ade1ea6887aabe504919a730a1a2505010812aa9884cc9d28223cdb0db20252c649230b915a429851623d4504a506f1a2504ab07928c69ac20ab344ad9312aa4cc5c8c76d4344528a3266325370989464dc5d5611361943b8db0a925c16625c4c8fe1666896919236ca189b01c5c84d98ec384f9712d2614da9a726215ab0986355671591312be9984f9863442cd4114125ca985298e17f564df95328248859c9f0c22c24895358c24eb1ad21412cc4296529a54cb086dace8086387a90a344c9063ac2a18d51242825fc282b0992b397726218ec7869aaa3553b07709930c704355992fe50cb0a662b22c4309632d2ca90109993ab88c70995043484f9120b3504c91d53f)
(k 8 24 0x26e26e61c305330a95042ccab137344564428892d249cd54fc1aa49c3ba7e978b91851a225c5c9d6172345bf0eb0eb1d4a0aa6068aa69b8cb544584689432d624c618a91aa4ac8b4ccac8c11d66149f88f286264618b52d6504a995f141194df97125e64c3f88b24e6d8ac8558b52643c9530db081173264b50f26155524e12727d631122e42a26da5626e27ca588934413c95b0e16b4dc6d8a51a25a5010c32ec61c4c95227a30c9b99218b17e4f42fd711ea58c938754bc9594b11269cbf8d12a616536cc48f52b2324498752da54c448d14fd410992ce4dc2fcb517b4bc0b2a0a7e1023e89f96b6142d44e8a12023242149912f354d105d9592ea604a89a25ad710cc88149cb596308555ca885f92e5c43394322ceb0ac9a209f344959012de554a193b2a4479711271a29f8c132cc7))))
(br 121
(k 9 32 0xd0aee61ccaaa6204988c30d11ea688c111250c529871560b51ea26e399a217ea191b2ec4c88b0ac8689b68793aa987aad64c4aa88f0d1204a7aa20a13458f28221e46c558a51023549896f11e30c1653447a976295512aab88688a7a5e5ec6188b13a4c53d0559b63449b8c316a1aa4c8b72cc56cb89260d143ca90b5aa653c9da560eb2fc97a7e0db1122cdad2826b827eaa8b33162ac369312e20932cc918652ae2acce98b1b64c48da825f87d13a13f504498db0b5654369ae13e36d6b0bf4ac35ccb16516a5ac8d91620453cbb0d730c16e2cc9d9a930a9b92f3450113f0bb256a98a52d6684599550558b59d712e2cd536fc528810b7684c49691fc2dca093f2aa2ecbfb5665c9e92314136cac96f1014bc8794d49c0b75342a4a096f12627c9c8734ac568ab1320592b25ac398ab664c284295516a5b839a7e43d5314f2822b46d0ab48cbf1415c44e88b15308f53c2cd410aa256459551414fcc913f30e2ac810a093e2a4409aa32a31616e5a85a9d613e59aa6282e2859a7e2862fd7107d6945657509d9261466486f09d89f27aa9ab26bca08b7594564428aa16e50931087ab217c4986f24653c4d8bf16a4fc3f92b132284d5344f7)
(br 145
(k 9 23 0x5685d9852729e8b12822252f11618e2ecc319527a22451ab627a548caa565ac2fc18e9e9d66889f831d51152354bb296604959612b6a78619961412fc9c86b17e529b52a2694c28f52aa204518b3272978979a20d62ecb096a16ab796b1868085b8244bb30665cc388136c6a85d9725bc14d4bc809b6639670404c314a6d91e2e231c6a8bb32c31c59caaa9e54854a7e878d292614f282344c70d62c2c18b91aa534ac8b10c3aa631cd194f13260ca09b627a17640899152664c38d11aa2e4a990f2d622447901146bd89e96627a504b794d4fc404b38c32de534ac8b315243ccb49c1d410661850c85262584ac8b09393d4d10c353432a5d9751325a8a89964ec9fa1e5042829f966202a78ca8b79a23b23452f0acadea797105da9e31c4ca020c753cd30f52b649c54d7550425ea78d12be282698cb10e5855114d27e27ec3a1e6d8a095327e2e4b886da9e5ac688d51869e99e13a17e698ab27a2ccb79670be09d22c7f1d60932fc3f9670de13aaa98e14a564cf0639166a95f0a94049e951106604c717649c4286d2fe6d44882ecb099727a528b09972b65cd712a26d436aa64e44e4d50d52e29582744e571156598d311e5cc6a9eaa0834c6a8b34ac67833c6a932639020cf564d48b115613a5c8549aa0d54c4c088113d564a894135a084c286796721e198a694113a348a99726381a5532fe57c589413a45bc665414fcb50b914d2822ce9889894d4e42e59d35443d2b0cf21e2986a97e1723544c8851a4564550349aa9f86a8ca5c42ee4fc5713929618b2154d54c9e842ac22c4d0b0a19e4ad5328cbb8d50f21ec2a8ac96222c33cb313a2445a85b84e8fa2cc508932ec2ec870534bb6d4770b31522e4bf0a32045643d94134cf5344f7)
(br 151
(br 128
(k 9 26 0x2d62dc0d663a725a45d8c90bb61c5accf0de5346553f0d70c932e548cf5041325496f30e6945dae20c727e224d728261c7a89b1f42fcb59a21325ac810d126e2745449c8689361bcc72d25350f06b8b52d655c4090f1d22eca8b165bd330b38bf31c4d87b146a781926b86bae2638d11ea2dc409861a25d96727a544648d712e3451b11b1a22655313627caa83a57b4dc5046b9220852ec9d09f30eb7826e344bb1ae5b9411625ac6496f55c4dc5489d23623cba99529a8782ecb70bb43cc316b17625c4794f1865f8528d72de544aa8f54cc344a0a7e14a5044c9333ac4e4aa85954f0994e4aa90a1d47a8a788103d10a4c94a15b264a6b4a17eb780d24e9766193f31cdb05556b0a95a46497129a0b3952a693d5041eaa08ccad6a88508c30c628c4c85d9065ac4d8eb53cc719907d312594a08a553c4d96b12218e4c96f0ea184568b106530cdb1b61f54f14f2941f4a32be54ccd93b3165ac5584e9861524c863ade0d6758ad16214a43cb51664f99713d08306f6bd4f2de176aa8639322b458853c8130c5995f49c534aa863ade1692d44494d2a2325530ab2cc2948f27618e6d84786d98e1ed4f064a8226459a361026199e1122a43289b10219e5d85513a2445684b9862c4204b534216a758679b616a599a24cd03)
(br 103
(k 9 25 0x5da866882b4d12d6b38a52662d4aa99313b0c34fc54c9f9a227e998d727a0b54cc6a95623c54c61966ac8598d13525b41a2618d50993d4a68688b32d4529632de2dcdface4fc9ea722d64cce90c7063ab2618e92724cc8d8bb34ca789f8d75043129c8b78d129a56d591892b2ca8322b393761ca196935234c565955942d4ac92730ad18a9843d5318e34d39276b58e924e5a4af9433465ad651a258cbb94d33e65c6995b326a78a69531514dc6397314d56c5454f15123c56ce9286bd8a98c73b23453f10f1a631c9f9395c45ac3a454a9e8d854cb316e25c9f88f2e25ac6992718e46c5acd735250d3d1592ce6649f8a915127a6b89b17e2b22a4699431d22d44fd672ac5ba662ea322b293d2723d4da93f1d2a09b609d1222c4ca93d3445c8a51322aa2cca689d93f1120e29654ed67344b997b07b6545554d0b16756f167545591670b34f46a8c70a566493ad60b9ab25d8db2c64f4a993b53c1592ec649a129a36d9913b5bcdaa661ea3565ad6527a192da87b27636c56933504594618d32da5046a8ce8f62d6c188f29e4f4598534d10b92642b9a10c92ec9f94129ecc93b04c98e344db4e42243255146d03)
(k 9 32 0x2661dcd098f14a65cc396b09f93a6d9891d22d4275412e626ca7859102614b49392a61fc12e11b36d7135c2c88116a614e0854cd72a4c494f0c75045547f0a78c3275390b798e69a7a3ac0c74f4da95b2ce53c9b9b61a6cc8d6b4a162a98a90db35c61d3f04f9ae36c619511a6998852dc1524e8c70ea46c6a8a129e1fc40a4e2362ac4fcb528230c6a8b92665f87a8d534436c11e6442d5851a249c549b6588c727e8786d89cad62a45299132e5bc40863ab2272939991923a4a08eb0d32c5030b71ae31cc28e92d22c456499a064486b819263cd116e5d44face61c379730d11529e96f31c3445486f2fc56d4f18643c16eb39a61a6998a68ad8e92aaa78639921a49c8a9b0e2b62b6a9b0a16a615373822a62d4349521391653245994329ea89a230e10a68ae21d255818eb292731230cbd9732ea6d58b5048d8ca9592765c4648a927230d6f0a88b714a2a58710235cca82a4b55645c5410b73453d0baa3666443d594ccdb044832972554c784ea826846d8a88de1d430ca134a5d46a83e94a2825a817952186b798e0d129e614aa8c354454b2a34c9393340cbb)))
(br 160
(br 123
(k 9 26 0x2c4b28b733c2a4c92722b22ce1666488316e2fcc08bb2a45647509eaea2ecc082cc311d5710a51149caa60ea192a98851b42740733244c89d2cc448a11621765f97316aa98ab3d427cb89a605493207d2a57509222ca50c6aea5a9810ea544b2829ec6aea153404a893255c50d6566459c2a4b506b5948305294b2ca54a7e1991522857527e3683583f4e4051992b3912176528bf16613ab886494f11e2dca10559421f45314b20c1b53f0831752ec6f052b325c44516a7a98e1652aca789b11e21c5088926413e55a766386f1d657c699330a12725b85593d0ea4cc5b99e18413e6396a18e18e54b8213e488549621525d9aa13e2dcb884f96b29e6a85b8835941525b864ad63683985b9aa7a8528d54fc3549f9ad4ec2945a85baca1427a86654f05f952bbb6e1aa3d453d655ac53c8331d2b1650a910a53ca98bf31c13a57cbd93b29622c4884e8b706b324bb54c5ccbf0ca16e0ba5098e7a84482d2862cc5f951162244328451545949726227e152ac9692d45d454d6946c2d406d2ed311125489893e1c42ec910a950c4ac990b72845acbf354d1)
(k 9 29 0x16627e6380c75c49c9ae548e907d52c35c53146354618d3584d3a7e04e4b88c70de14cd398f146355612a53f6656528646c32a6daa627e31a534a196732acc836d7114a69cb19692723245849d13253c53c5959459c9d87531c2ccab13f54c58d1b40ccf2ae27e19329a9f9b50cb88b1c92dcc99ab2362eca55d495863953176b395206bb2e6fcd3993296152b094a6acad8eb1a6b882064e4a78e9584a18d333cb58c30548772fe1a449ac240c9c9691921645089935c95847a3662d650ba8ba9b63ac698c72729f9b5035d614fd652565f8db93906257554cd706b95254d612762a68d8c30591d45a94f13f34c75aae18e27e2c9ea8081265498e0872a6818e926250c4fd0119916a20240ca18d52b6548f511220cc7097584cf23618eab8eb60c15627e4b9af14f13f59459a0618ece91b1aa326a193133cab8d31d668863853c81a0262cbf8b12be6744e8f56642d55325632ab88ab5443d42fd6501b63786d93a4e56558454cf51652acca86d89d1523d4c716546c40cb88b717650c9c9aa6786daae2ca46d511653ac6d16318955cd49692ee30c648eb1a62ae2aeb28f536c1fd8b06d9aeaf86db821b6368ac9a24ad3d0598bb15a4ac608cb13e62c33cc740c6485eca914255cd48b136a604ac9b630c274f50c7952564206679872ee1f49c8b517e20c618c73165fc33d75584116664b3a062c45b8c317e5fd9115f4ad651c116135d3f0b282f8ad40ccf1864e4bf8b393e2fc95881a7e27a5b9a254c1526b86d15660c3d8872be2a61652ce3796b1a73d4528cbaa623631aa9b7e064ac25588f1eac987540ccf0d130c152a996e8082dd011622fca99591b62945a8d53ad27040ccb33c608a3112264508e913e2dcbf9571a662c7580b72561fcb19572b25ed770c225c1cccb1822fca9382332ca8548354a95dd8b4fc5a85909930c5d8658ab276264649b533c1932a5651764049e9b669cb59ae46d33))
(br 123
(k 9 22 0x614106c79652a4af85b9160cf1461026a91b26e548c689d27a18933ab4b5a56c146a9ab21269f98e2ca5d4c8901754a886395b0a6c28548f61614acd353c3a420d6730a5d4ac8748a650caaa9a156d09c12e227c354564b70b732413a3b8d733cd38d34cc13622c548b10559165c86396e9594f1512dc55c9f2b61ec588d54ac5594b0c21a6378459ae25c548da18e35cd096a1326797526657d6b07a96d324879312ae53427c4990f63c1eab8861d53564a6937044abeb38b39871bc28cb91852ca534ba8b913e648b898726e498c78ac8498c95c4c79a11711bc9babed197627224c46cc930655c87b3e13e4d8b294d33a6bca189313a46c9ba9e21e50ccf834a9e2e2518b886961cad98e08331c2a6879af2dc4994f2622d52b1670c92ce4dd8731e2a68789f18e26c9596b5bc18b5c42996e68ca78a126255d3f13718e2d4594b91626985d96b04f8f64dd670ee13c5c49b159192488564f56742b6b3b5e0a359c50c9b35450c6515307a498585715d4214589534c450c5189d1726a48796a14654d3f33cd1)
(br 135
(k 9 29 0x18e4e5711396b4325851332e45489988b56c4ccd50c31ec9b89940c4ad5312b2dc30a23d4f2de704c59892364dcb8959272b29762942dcd713626623c8d9872a635cc915531c4e463986264db0114bb36c3d89f14d544608c32d42746b95125653c549960a935c890db1851865c4399764cc548cb172354b1040cacaa25d93334c5c41b64b9771a63a5331122ca6b8a91714ac6a93730a31d6b04e4ac9312ea5d93336c448999a61744dc6d96e146638d53441334c5771d265cc39652a23d4a19551610a927eb29890f66b8999aa2da8d8c70819525a9372a616140d8514331e4dc50d5b2a62dc614b28b11722d47d0f5564ba87a8ba36c9f8989aa6885c45c8c7aa6638d72664fcc333c09f2065d89b1423243b9c136c6b4d313a5c42dc9c9a22c42b47508f1b66181d4db25c59454d3733c53ca513735c36c6ba663822c44c8a92664dd550a92d42a630cd18670ee26c4b8cb1623243256b14a6d8a31032564dcd31ae1a65a8cf14f4fc36cd161501)
(k 9 29 0x14f0b354c09cab85454f2de5a453d3d2cabd860cb7a9e2d49e95114f6b44f4d74dcad80e95a4c199e564b099d2722d4ad8c127aa795754cdb0c3aae53c588cb0bb34d2b15f13e459c10cf0a89b62dd852d62cce086b9854f45194b0db404698b110261836d3730e724ce8ab0b74acb395b1aa6886884e8e92562c2564598a197f31c2a6acb0e6bc161594bab1ab3854aaa2b69c8b396f1925dc3b95328653468840aaa8099ea78d740c534518d13163045c8d50e614f61c6886892e2e45889b15636c60a0655c404b711610333cd314f1a64f833d652ae69cc5983196565a3069ace6189c98e9f840d6114f5dcc393109703292e9f95b29a5ec9eac269cc593116a28c499771aa548498b227e5c8bb236604d7202544204d30648ee36cd134299803bac25bd03344cf13e12e19630c13a5556109d30cb79ae15a2ccc88cb186b28b94fc35cab9aa2c45d8d14cc2ec6796e46c639a30bb544294679894045bcd32d64f571))))))))
(br 152
(br 129
(br 103
(k 9 28 0xb791b312ba9910c71562ea8d8592e2634202ca8b52a5410952142d456a1e16ad28b90a0a8e4e4a89a524e43c9994a0b0a8eba8b12025648d95b5cc50459d47504b595b2a227eac90f2c21e4ea8b4ae2202cc8b95d44285a8ad2944cc5ab4a2d227e4cb2a12a9384c979162634309892e2b9afa15a51cb39012c64e45852734a5bca8aa627e0a5265412f254443d7509949c4e4d157456c548196a397f21e999632ba4e43d94b5844fd7309d49c4fd5308d27634cb48810f254c5dd836d449d0110f544b7aaa05aa82655a90a95e4c4893ab25fc3c8b92de54c9c9514f4554585412a23525e53d14a4e4b9a9a13d095554990fa43cbc8850a698e5043d96d17662c8d866a7a5bc534b11552e57313d28251d971017145ac9eb6a69415a14a9e94d5bca894157451c568b32f215a2756b0ba2ec58825a725645c8aa90a61861851cab0ba1ec6d91b5d4b88ad1622149c8b91662ecd10558aa2e6a993f1a632e4e8b98a92d24e4ad16f3445acb90974ec57440a1e2aa36ccc9671562746990f14a0ee13a3293d0ea3457332a214c716f46c27a5346898e46d412d52f0569692b22cc9505c9592de99ae217551c5cd272d65345c96f2a45cc5698627e4cd3d1a906f564810c31662ecd713f34252cba8c717234c5d94115a335610ad0ad2e4549752da534b08c743c15a61a5e15a067184a927e1242a9510f22c45c8558a31524fc9734505)
(k 9 32 0x2ec1ed334ec2c4672f22ea12e82aa2618618fe59c51d2f0ee4dc28e4f860882976344bf8cb16a59c1824e8bb5dc25cc34cc5452f0e61864784bd472c44bc7f36c2d45893b34c0d32e52f21c2a4bf92f2765ac3a87f2d20ded698b2c282975031176528d49715bc1d4934f430c7d08514a408408ba952cc81a5412545056721e12f2ed5113d1d20fa5caba0b18b246c9589b4bc2285d8d23323f8791d224c5493b21e2146089912a5a8b99793525848288d2829b828e1d467276214a891b13a5d8b51964e44c895344c706d9760b1a825d93d186344b58972fea391b2de2cc75953266ad86085c9865849b88719623c6992f4fc0bb51c04c9524ea7a9792b2ce5dcbf96f0b53444bd5d12b1552ecc317f156b593721e639530db15a99851d0f282658344bb266ad8b149c2ec27a1592ec51ae66ad2f1265fcb596f2862ac27a378db2d62acbb97f08a24cb786917550d63256544ad897aa652c5cd0f0282baaae978c3362544ac9a52562048789327252cb196b534be98e2961411862d4b58aba560db2d6bab5e5fcc711e978a092e32a758b1aa6152505370ab534be8ad162a395d1a616a9d82ae9789b1572d4b190f2a2638bb1161662ec4d8ab30cad8b1aa652c9995d2fa34c9b93b5541521143a9ad2b65644f45ad412d42749e9565dcc713d6a4be9331162cccb95d17354c5885d96f11623c8d9332ce56ca98772fa574c32562b52719f0ea6593f4040b197655d4129632c9da8e56c208ad04c880952a09a52ba4e4b491b1722ec55d550c341466d274f49597713b1712eca3ade202414959272b6b38a3a6e27a9f8b7aa20c1186276be96f0fe50d3f0de2764992726e2ed330c70498d350451cc11724f89990536c12660a7e2025a96f67c2ec274b784e91e9d861a4e4dc4cd3f13d6544ed6b16b1fc8084e96a5757f0748bb2b25a575056a66aa92b0f631c9b9051332d4bc87f202276c488743cd7))
(br 101
(k 9 24 0x156564aa97342cc715a4acaf8eb13f3cc2fd272ae26e49cb757415d31c7d15a5c495a462026b89d99e2562023548b13b33c36cf343c54c9593f4f421e589530c7405470db4140e2ac82293a1aa588369761766792b1574f4598598db25624ea3849d4721660d5f04aa162ce67a7e27a1355d1472ba57cc18b1296ce8bc8de4ec8d8529b52c2354b49992ea5c4aa9671e65749faae27e4f4b692b08a52ca695d2a618b4fd5540457419c4e8d73522b5271d658cab91b1aa9b9520584a936ca589fae667846c6135c404c711674a820f22a46697b24e6644eca521e2fc42c42cba96d2a4ca91b26e2fc5886906f6653f09e9ae49c5b95721e5848daba26e4f41b649ca92744dd5d13762cbe89ea366e43aa8215216ea095d0ea2142c42a5412548589f966748554b694d27e6b89f37246c12757d6117e5fca69b92dcc796f0f255cbe90f4ac1ae9f8592e234ca881ae549b64a91b0aa214878750571e4ae9a55e428e42c4f86b2ae26c9b90f2f25493b3542e62b53725642c5d96f16226e5f8b79d24f45988b3163550504e96f286554498bf36c4f8a31522cca89571762c49d9371a69ca6613b2748582753910a42d2b31212abc8bf11e25c274a12ba2c46691b082a7223c808812a613d2b4d72162fcdb1010aa9ae9c8ab21627e679753125e48d9661ae2dc49d3d1e44582f21e2c45186d8a65cc4d93a1ae558bf1052b44295d5641a4519aa146204591d211b35c85982618678274a385f856a8e859524ccac8751d634c42cf313e43c9527212442c0fe859523cc759aa17618e43c9f98d10e25c518c315a5f49d214a88678214a942c8d8971022b4c695116421631c951952a4428b72722cc588f31e459c5d83caa22b449d2b2e22dca5854a1e22cab8d3414d1)
(br 157
(br 123
(k 8 21 0x35c404d5574cf8ab1322de5a887b465444e98f0ae9aa214274284d52dc328608ea294798548a89726b82dcd3282958308cf2c269c4d8932ae2ea698b713a624b506996e354574ba99e4cc608f30c135c3a49cade4aa7e2ba0d514aae8e251c5b9a321663c4e9760d516a87b0e06aa7e4dd5d19a23c4fcab19e36a574ac9a53424f4a930e2ed5309e9590bb26c3b92b2720e963c679692e242d5526e31a0b6a8a7e16a4f4d55744e88d95d0de4fc369971322b64fcd70d51364f8ae9694f44f52b50412b634519710a92942653d2a21aeba8e9272aeade08b16a1144dca893e0ea3485a8571843b8d55750f31c09d27c6795213e5c9764ac2ec5c89d28c2ed0f0691d4509aa3343789727e1372d25d4879892b2274bb15754c9f9472565a85d4a90b51d4c70ba9524a81794d1265b8a88753522644e9592724285a95934cd1)
(k 9 33 0x16a9589c9594cc4b8cd2ae344344b53164acae866902878ab1554dcdb15109736cc38b95bc2dca911e16e05b2ae4ad5136c3b986354b384e82e50f266344b72ce354b789318623d5b0619892725a4555a315261c5c8d543d471512cc1528da7a14715d2369e85daa26d8d531c18ea893d54c1422c4c59571a623c24cc30ea1dc63a1e9f89b85ac9d11e2aa6d93712e87a0242c34a5295531660cb08d50ea136b39472821043293d06192e0ee6997730e46cc794716e13e87830d0f2ba5448589d2826388789f4cd3f0ae9369b8518ab1362344c8a927207743c9b9aa2dc2dc9710f15a4a84da8e1716d48534430c1aa638e95742a5330f64983b8998b115213a2c4b543c574b88e94bcb385c56b51c31d3f13d50459cba97b1334fc16e9faba4bc51d370b512a8d8d20832d49989a0991d44dcb51474cc9f9ad15223c5b16b16e31c9793727e0ee2655d15d2d4a08aeace5282b4b5344db0db18e6f45d96726e27ea898723627ea089f9aa30d53153055a7e544859530f619c9e8d12b61b697856a3616e998a91dc5188598e236498952cccf1510d11b68790127a42cf30c71a62ec0c2ae8a099e34c608752164cc1d53f0bb26e4cc9f84299ea881dd3f404b51335c4171695331865aca093a3564985853f1394cc584b91692ec5452b15131c4e5a70994f44fc6395242c8089f95b18ea98b0a6eaa8618d691b4cc4cc69346684a89412d627eae83b9764f4ce82345da662d44f92f06130c4bd3d0cf5a4c485653368c4f54136c2745c56928451d0b5d45a4c497d2d64e44989ca562564bc8591b54c9b94721e2e69f85c99e4ccd50d68b32969e90b414d7))
(br 171
(br 59
(k 9 25 0x6b897a5649c998304998b528e9e92f1a659ccc9b65c49f8d1274ae84ea6e30c4cc9b8d32c449c97879272544a392b2e2334639051722a49f8d71d65f893825d472c4759513cc9182d55543c48c2a5412a20a11726184f55d1511d2cc96a2c65489d1633445453913d61c152ad8e95052f0d13cc4143455143c43c5f9a60591022e4ba96a34c79a6e1522a66b8570da22cb88654b8a5e6d9750d53442a5412be175505051e649c6990f51c57c8d8a91d651cb78b92e2999761321ec4d8b30bb46c4f8a90934dc36c52aa6246ae9331162a64e4998ad16256c4f8a951c504a999a30c4dcd305dcd3504a995f4fc132978c32ba2464aa5614112b264bf2aa798a992b14a93848c619a66a836c5d98e0c7504a8aa64e44bd4d13e2a6548cc9264cc6986da8e2369f84e8db3ccd70db43d0107f12317e1232ecd5166688a51ae34c34c950b346c504ab14d2eca09592b66344d8b3344918eb2a22ac668c11ae79821ea689caba91a5619a18f5744ad6f2e25049c8378bf15629a959aa256438558fe9197f31663843cd125661caf89f282a3850431d5d54c6693934a534b79692569e89594128eaa8504b195128e918ae9aa21cbf88d9473444faea0559aa5d451d5b3ccbd92b31657d3f1474ccf7)
(k 9 27 0x28234c0fe9b8aea7e16a978419521ec5285f9e62565d8574c749d0109554448d0f0d33441529789d16e1fc4a89f1324fc568f335c1a25b86883f9aa2ac65480aba23ca097e2344589b2a21565a87f11e204258b910e2dcc70c7635230b727c1722d4c39772822352351c56d3f0d5172798418c72be528a694130e5dc4095128eaa85fb167b8749011ae534bca660d72ec344c74144e44c8b924e664b88a92ba34423ceb1e62944f819c4b8eb2c4a58851e627a938d71525b85b85b9b622c6188d8ea16a2825488d0ea6b93914d282282a388b554528d31e64dc2f297aa25d84a92b1525745c8d727e5d46a85d9a28782726d97618e698f348c2dc4d8bb18627e1fcb50c72cc4a8a0a7a19a214a912f1b6958d50db3cc568a096934c5bc698d543d010db1ae504688a884f4a936cbb1328286193f1ae99826d231ae4ccaf8ae9a232a56868a8e4f4799a50bb16a5742ecf3266544b3aea1d64f4799aa2aa246aea567b9421863445f95b15315d2a651c2553d05f2a4aa9ae46c2d53f19a1d23e89f9d634541080a7e5b8b5a561ae7987985f9b62d5370a3a7e58854d0512a2cc958d128e2d458aa22ea918918c69772de639391ae294af85054d0b35b420c535416346d5010b0aba9c8a595f27c56aa629a9e8bf8d72deba8574ca96d1562e46696f29ada9a5272b88a085d89f3549c951182334808ad0aa2ac52962246aa8aea7e2da2c4ba93d29a3323ea8e1761a2ae86a95248c3449514a79827cf317654c6389c8b92d261caa97e4fc6ba567b85752320223ca191b26e25cac89f28e3cc9fa1e28e11b2dcf718635c3c8e92725bc5c92b4cc93))
(k 9 28 0x28e63c6ba1646d5313750436d7718605fd5352cc7266b88bfa5612b3ac5f96e17b36c7591b57c7986085498e3445a879172544404b720a3ac9c882a7a2c53f06da162da6389f861182554548d15049586d8b525622cb10f32dc31c6bab64f55d09b94b2c630c6655d42c9f8a3236b7831cb88832a64f45d96915d27ebe89b94118e829b617c6184e9a21b6a886a96e67875a4609cafe28caa8e910b58ca69835743445aa962ba5b8caabe18ea88a5a8e4cc8d863820cc72d4aa8a59a258caf8a550414a959e60991372a54114a5442c8791725e49e93934a9f80ea51ade51c3f88b19e504b490b29616a2565bd5d1724e431ccf5fcaf83a94123c3053312b46c344f30f327c1624e46088f2362f9522f22fa17e589795053f0a090651c3088b0fa2fcb48b929a4e4b73540312a4ae8970b22c25754b2362ecce9595048596f29a26e918e95d4f70db25652ca69371e64fc4fd4743c36c5450f20a504ae8a886d94743c5c84bcb534cbb0db2ba5f53f10f404554a98d54f44ac9f90111b2961d48095126e152a09762644f9ae13f35c2ecdb1a24145c9394cc3cc2ed2b49c57c4f9d60d52a47991b1d64ac9c89911e34c459370d52ac354b919a1a25d8d73dc57c1764f9ee2a49788f12e36d0b0a9aeea9aa68597514c8d97b2a25bc9c822c8f48cb898305a905156a99ae30c13ea9a4e216978a0ace1ee1fc1fc93035d535fc97a1627441054a824d83dd5308f48cb583696d306859d613a58c8d92329a4e42652f14754493a562da35c1b454a825c45744f9ee48cb79671234ac9c8b6a5e8084bd750a0aba4c98b2fa544828c34fc5bc1aaa08993dc8d92727e5d4a890525e688655231262dc6190543c092808bb16a294a68592465444bd391751e4404a907124c47897a16176829b628e27a0951fd0113aa092f29a1e45c95121e4e4d331ca1)))))
(br 156
(br 145
(br 123
(k 9 24 0x1f44e82c4bf254548959d62ec6797109923c264a08751f4a0aba20c4d8b711e2ec554cd19227426547152132b898e256354aa8d60fa2fcce8ce8b25fc214cf0ea688e90770fa5f8a90992faae9430de4297f08543c31c5f9aa1aa478e904798eb3815ca98d52a22c4eb4fc2c47515d13f3545f99d4ac31c2ee354549792fcbf93f29a4588555417e6a8c91625c49fa821262a6958d134661cc487509d254348b12821dd0755c18ec293f1762acc38638aa90a2dd5d0d127e678344950aeade42869116b386391e17d33d410c71d40d12ee29a7e1dc5d89f87531c33c6b28623cd50bb0d513213a5c8bb0d51f464a5623c588b09552d654b4a13a31cc789327e22cd19732da5845b9891622ac47977256b8a7603e92aae8d10da4fc4c9412cc25618e2a4535514ec5e55727aae9411a51bc504831662ae2e2534b69670c73549e97d5e45992b1572ceb593b0f65049929434c04596e6aa562ac3d8bb8abaa6598cf5742a4c9054966b58b78aea7e378ae8d519ec38bc95550417114d56c73092194ce90f54c4d85743793f13639a021d44dd3d0a69761525b9aa5846984d8a913228cb91672f2254438b70ea34c598995b41dc6793a689ea0b72aa9f89f831cd55745c953152154568b119a558c915734c4397f1762cc5cc7f07d1523246889d43cb889589f9a227e598bb2de1bcf507d0c7354a515523ca1)
(k 9 28 0x83861841d5132c668d516a1961cc268751e6354d10cb21e56cdb0db2a2478544b7172414798d10de23c668d52842a45b0c31a63485b8839962fd3d2c434c22ccb31c1612dcb78a943d3b10a24e4bcf50bf3ac2a2368639063cc9e8c32b649cc390f13a22c598ad8aa98618e5a8c297e061a1e2fc850ea544284b522c1525b8bf2b25c4a094a2ba21e63a761862fd050b73442fcf51371869e9b611e1b65750f34cbb05f8a92de30ca3a7e31c8785aa0e56c9312b1a21a213a4793f0d14dcc794136c5192715741c5584f4a130c256ab93f2d426e5bae6294176ab9e616e4fc5299f31e2ac21d6f0db2fc458a916652c2829f9e62ec9784ea1e54c939ea12b55c45947156604a096b24e344eb0b71a22aca98c320e49812a574c49ad2562a49f8a51a26da1e9d83f89fa1e1b65f8b332c5b95b1dc5f94d0ae3349384bcb527a22ca11522cc5d8a313a1d6c08c308b2ae838758d31423489f95618622c4c9b613a614689962d60eb55cb527a32ca50771962d49e8a314a0ee97b4a2e62ec528d30a16050f09f8fe2ac9b86594b30e4ac68a0e2ba878c324cc70c596616e9b9733024ec6585b8c743c9786d10649ca98519a26aa0201dd5d31c2a2c3a7e0c723c5753f2965fcad97129a59d4718741d3b0a308d3123a4c75cc16e9d9662ce52cbd93725e49cae97128ea093d2f2136b586db0211a2445a8750cb13a31c9513f13a59cd51664f4d104e95609d4bc2acb515d6243793f17634451c8097b27ea09b635a34d612d630c5c90f09faba6a9ea0bb27e1ea4e9b652c49ca32d630c1e50f19a2a4748c754c5740c398ead8b626c358ab41cbd8b72fe18ea394b1ea2769f8bb10e4dc598cb24ccf))
(br 151
(br 128
(k 9 28 0x13f2a641a6e8395130e55c368bf16520e4f8a92e61ec5d8d719e16a504548ad13e558b29aa274851860d127e42869332274998c343c54caa93f25405aaca8398e2ec618d71aa5089e8504eb15a4f454cbf12aab8c31a24ccc38cf2cc55c2ac7586d1a2b28d534263c5f96b4ac31c2dc4e8959861b4ac92709b4fc5489929e4cca3a0e2b45f8548b517e4f4d1166354f513f4ec4dcaa8254c728433ca514f1a43084c8a5614d68ab1522a6534a7a762ae2844dc95504614b781bcbb5945cc5a565141714d685b8ba1d45f8509561325298e132678b799a2a69d90a08510f59c7593f5945993d3442745bcc70c730c679ea4ccdb1410b33446a94f16a2a6668b11862a65d89d1424ecb3927256798a386505d96305546761c439635aca39aa2b44b84f4d52ac2ed510b51cc10ca905596a9f81cd6b1eccf1471622d50716b2a64e85d8a51322a65893336c2b2df8cf30e54455433c749b52823595729e4f4275832a60ce545650791d2d08a0932b58b48a16ec2744c94166c5b4b99551664d8b593d12e5cc37af629a2d6a8a562b22942d5a12ec21e4c9bf1695045d8c336cc70548795945998505a97651cd599761c6ed4f12a0952d53d09598e688638d15342950715a2c5370c70871762ac284db166b18b594f54c4b8548ab12a6145d98d336cc95515a2c4d58a313e1549393f3ad03)
(br 103
(k 9 26 0x2ac66843c4f09b36c5554131c18ea88c58db344cc97615a2fc4d95d13e2742c86daf228c3eac60ce274a909918e9f89f9aa1b647863972282748558ad20e1dc4fd53172354618a313e6b8b78b94cc21eb28b3a7e2ec4a8b996d1d26344a93a1ae23cce8c72d4c18b589facaad8aea9a31661d330c75442ac5ecdb5045ada529e05aaa6624c19b52bac3aaa27e6aa761361b615636c12cc30db1aa554530c727c26c5ca7e2b436cbf266b290a2de4a94f34c9e854c9d06d8f215236c9d3065357315a58c4a9052764fc122b295926660ca695d51c2d6a998b5445ccaca7a27aa78c1ad23161924f56b1995442e53305596a544a79b65744f4a990f0c21d4a793b2a22b4c18572545648f55412aaa97115a344bca820e2324e097929a58ca8ada20a69854cbd99b2ecc59550bb3242da1cad620a5ccaa84e8b517220c5489911eb290729ecc8b996336c2d42b21f4a8b162344c90716a294479471b6b2a8214620c790db34c5542d56d2ba53d3b31c59c2c820c0dabcad6b28d60d62823b84727e34ca9956132344b98722f29e85293d0a647820d652baaa8b38831675ad7b15928e5b42b8a517451c19cbb4cc20d4f0774ecd540c1564c9a2a09795945c97f29a2ba9e9850ba27a544daaaa53c594c906aa829983e87b29e828ad40c6b8b72de54c54cdb17e4dcb315d04ed8b2b6b395d27a51d0712e27c2ad270413542e4b318b4cc5545c9a10aa825a82b593b564a68529595441c85d0a89592baa097f342174a69734cc31c5c9922e29e94f0c751c2b29daf61ed030c928e61c689512d65c459ade04f31cb18aa87b40d5305ba7626ca9a7e0c33446489915a294a394d12234c4d8b909b554344d505c9992a62456b1928189da7e16e5549d0c717e2e55b0d11ed0f0ab20e1463da6e2ce25c599731671666994129e11e59d3709708f1843498e3242e64c93a13a6893336cf5)
(k 9 29 0x27d0f0d162c3f8a92ae2a61a26995516516a30cdb20a2945c85299a4ac2849f16f56c43caaa7649c548698db4cc6a96231c36c40ca91a62ac568c905e5732aa5b50330c588639732de55cc3a4e574284d10558a516a28c8398e3246a8b79a63446695d59499a7a1032acb304dc6d93f2a630c688b92c4549424ccb743c818591d22443c96314a5546192711e4ac3993f1522e46a8a308198e53c5c8c913e334ae8d127e20e619c14f436d331663b85c8d321441c6a8cd0a1344eb1473cc25cbf13d2562e4799052a24dc878a31a659c3e93f18650430c999424ecd70c309d36c54413a508509061aebc93d31c879870b50e62acbc8958ce27419c2855113aa09b6b294f05b8bf36cd31734cc0284591524ccad87f24e2fc8536c418c327a3ac5c85098e2ad651aa688758db2cc214ae98729e27cc592b09b90a2fc3496f0b6986a385fa822b6ae8d136c54d3d0bf0c753c36cd12ba758339531a227435ca390a43cae95215259854cb50da2fcb51d25a4c38c761454c832e21f45489e8db3446a9052aa1a231cb994f13e1f4548b324eb3822b4230c20c5ccdb35c2d4a797120a5cc5587d15227c6ba5618728e5c4479b68795d1dc3553355c30e6d8c398654ca78d11874cc5c8d51a69d85f8b290a27c164db2aa23c19ca918611eae85f8d2734d08b329e4f4509273cc2ba36c2b8d0a7a53ca08a395d0592d4830a562c1064e89b142688d093d282574509051b4c70c298e344b88b915660c8295327a164ae9551d66ac970b9020cd114626cbc8b3324ac85934236c9e95d1652e436ca529e172aa8a131d510a88d10419a2a3841a826395514a53c30cdb2ba188aa8aa27a18e4e86749c6993340cbb0618d12b66389e9a649c5995128255440d0f30a3ccf5)))
(br 147
(k 9 36 0x23c594959b74fc2dc6b8cb1622ac9f0b35642dcb49a236c3dcbb0db43c0679b6aaa6623c639530b09aa4dca996329e31d031551d65a451ccb20eae93f0d509f9961ae508b318e16e5d967266aa86d2566b4688678b486f5ac798bf10351c51d3f10356432cb75746b4635556743cc458ccabaaba02081afa4ac6b9071525dd331762342a4d50da65cc1899b5a51c6893a2aa35c649ee0ea404bc89513a3dca5033ca91b62dc354d159ca19372ae31c4049f0d118e1ae428ab3444789f16636c528d737e6bc618679aa5f4638b0a0e0755846d8da4dd032ae4e8999372e6b1859cdb5fc5f8f30db2ee65cc1855a061dc758c31e632d3f0c70eb2a45585e50336cbe83b9aa62d470bb28e7b85f93f1733dcbf9034ac3dc31cb196e30c528f31b64fc5cd472844dc19c40cd527e22c4fcf340435d470c5956998809eeaeacaa0841cb3aca29e8192b0f2266b19532ba3a4b7985095a827ba9a56c4fc2dcdb4f40c90772dc2fcbc976334559b641d331d66146b8c70b75744acb12a60bf15a5d8d72e6176a096b13253c588eb51c5f453cdb2b65746a9852c23345c8eb11e54c838d718e3c86188198e2ac5b8b7a5651cc388f08b5745f85ba9e13e998819629e861a7e2c629e4e9531ae614618b320e1549e9730f24fc186ae82995d594be94d0b953c2eca7a6628e54ca095a14f5641f5472a6595851612ca2b299a7a8199e828418ab033858d6120e4dd8f38a324cf1435ec9597f1164fcab94f17e1567b9530a31765b82c6a189f16e1643587f18e284ab97f116b293f36c19e81a8e2ca79a826945e47ba9a1b6c690f02b463b32a094d11a244558b91ee3245a9852de6344e8a9554d095b1474f4f5)
(br 149
(k 9 32 0x10137e3d44ea7e4ccdb1aa2fe6d8b5356154458a313a63c68832e9baba5f44e9512c2698bf07f5ac6a8cb404a58808cb1d69984f9762024996e2c2ad8aaaa630c0db34ca99631d652cc198f1371a22745498f1a69fa02324aa8c317e15699a0e27e8184e8bb2a66b89ba9e2a60bba663d44196e54d7f1ae1bc5acbf33e4fc3d431a9f96e20c5d8bf3542fc3250727eaa87a8355892fa5ba9e7b82ad3f16234ca782dcbb2020b731c2dc9f36c2dcd517224c5443ba0615130d0743c3166850f35c0992dc4a94f1262a46682f4fcc38b11a214f1061945686b13224c399732dc5f2d616e378a79921aa5d8a882aca519a284688b9152ae83597d2c2354c6a8217c4d8d329e13c575872d6674c705598e63c649ae0c727e2c46aaba5f4c789d19a17c648d129eb782ce5b89d53c7b0648fa35c1926b89b22c35c9909b344668831a62c41b4bb0d31065b93e19a1072dc698bb2a2a08ad17268c2a5871ae7144f95d19234ead9653425ad550838991a651834cb91322848b11a244354a914a6744d8ad0d50be2a43b9623242ba6a8c915a1aa6896f1366845c89f2ec284aa92633a378699d23342a627cd11711a233a614d48e92eeb296b3421bcbe87129aae83eade0b75754f0931422e49931c2e4b58990da594548d513a18c6989535d0f3dd3b0a10b714f404931ae1662824f84dc50a822e53f2b661cb38ae88b55c27d532de53cf702a4f71a235cbf1014fc2fcb90f72745a8c32144fccb1ea1ae20c4fa7679852d5726e4fc61a7a157065aee36cab96e9985b97661c5dcbf2c217eb784f4ab96e58883ae20d343d6b10e20ead85d98e1765acd716b176a08c3a7e0bf55cb3907332a9887a7653d05)
(k 9 28 0x2ac33c5589507f2b263c649eab388b1a61165fa0e1a6bd85aa9e0bb2025e4b594d17e5ed372dcb79a51d60bf2aa3d4bb2022c4b994d28e5647496713a32c32c2b8118f5505051b4d28bb11d6709d5ec5956f2e61a62c8bd8e64f45941bd055542ca2a4588b74dc659613a42f29ba9a678a10ab16a2744a85faaa2843f8cc95d584d70bf16735d5713753c1564f8cf29e9d9b6053d370b25857b0da344db10534c6b98b09d2ce1fc5a90717e35cb09875bc325472ba3d50f0cf06793a09d5f5050a909f19ea08eb0ea5bc6894331e66cd394d59435cbf36c8393d5c45c4b916517e2e4f7028e5196e50c488bf3dc4e8cb1562d45d93d2f6534759aa0971ae3d4b887f2de2fc4dc3f8d32de534d28f529eab9b63ac274f707f4146a8b92cc36cac96527a55c0d5b4abe93a0d1544b89592962b2b38879b655cae95b166b286d8b92ba7a887aaa4141a52757d0b95946d9472ae414d39552b6c3a7628e564cb1995340b0a76574688f5286678cb51cab835d3b43cd502e45a9572746a8b34ec730a5859436c5d9a22a45299e25441cb51eaa395b15b5548294d27459d8b1771cc66557107545410a893e10716b0cea193b18b5442a8b28eea095d2aa25cbf82c2a38688d897111d7d31628e595591075cc9d2a22a2aa8b92bab393d13b5345999e282ab9051165585686d9551361e43e89927c4988296228ca78ab30e3546b8d11722d459a6e3ad03)))))
(br 158
(br 128
(br 100
(k 7 25 0x4dc4bd7b17e2ed1b1d658ca988b2a26d99517548ca589f0d74cc48cc70a9694aa86392f4fc5d4999a249c4ec2cc9d9272364fd650d2194a88cb4ac1eeb88db14a2dc4f9551025084acf728e52c5f93f2c253c4796f10748c938638ab1524dd2f2361a2798b8897a7e678b793b2464bd533d462c264a50c335c599511a255585)
(br 172
(k 7 20 0xa78b0a4e4dc6d98527e5bc32cf32a604ca066aaae294a78992825cc5d98e206b8861a0e2fc798db1ae0925b867a761a35449f8312e25589faa616340c9d8b71ae545374bc2cc9d98117e544b98eb2aa36c6590718e49d23)
(br 180
(k 8 34 0x18e25e36c49c668bb156478b116625e758f52bea09551aa27c6588d9ae33c31cd11a6819511654bcb58a334a354588b329a24c6983799e8187716e2825084bca15ccc08cb2965447a9555ec3458506f2caae830a63d2f28e819272d44bc8395d1b6274c311b25e798236678d10b52d630c5191b31d0317e2dc6b8f31263d4658f20d10c72852f26e9f83dd4122c31c6194d282684b58cf1ae24cb88db42c29ab88f50f5274b09372ba334699552a203699e3425488325e8d96f11252c6d88b14257c3b9a72ae1866b9510d72ec2d5612aa35435d3719a818b30b334455c9f1ee9d8284a385aa5e638b7107116548f315f4ec59459834942a083f8a125e704a393f0a91bc659612de448348a10eb1e6458d119634c5993e0de62c6894d1664fcf70932fd2b)
(k 9 28 0x18d05ecd75056512b694c29812ea3d4ae86b8f5254256a098e176a782e96529e5084ad652d42764bdb12ae282c68af96a51cd29851ea282a59372ea6050305aaba9f8b98409ea1663dd3b0ca31cab859a1616a4794f10b49c36a26ebaa3648c4593b1eea088193b1233d555046c9398eda88105a4ecb28bb1965c47a94216a16e256698db19e302638638db48c49c508d6d78518da2063089392226e49ca91a20fe63a5636c588a912e3cc9d8bd96e46c4dccf0c754c46d570c73dc3dcd11734fc50467a060b750479a4ec583b97e2a66043cd3b2e242c2a44b88b2ae4ec858811aa3cc6d91b2e27a93f206598544818a94dcda93b31654c9faaa4c8a98a109da36554c288b2ba549710db604a890b27e3ccd705a826575504c296d0955c5b90b528412a548bf17630cd28d2294b28939ea1552f035c35ccf40c9da823cc858c79161429185b8f7344604918d31e64ec7b88155448cd6aa20a148caa96513e3ccab93b1ae345531411232ea254b2aba35c818d136c57468a7e61424c588b727e40c132ae85916257c528b71022a49f9422fd2b1ad1521949f8a52762827a96530a97912c4943))))
(br 160
(br 149
(k 8 26 0x31c4bca9574a588b3021b6bf9511370a914626c4598f2965d89315d1b66b96e1762a47999f16640ca58d727c52d0702a4ad8b320e638c39aeae95342cae9071a2194af8ab42cc98c3116334d395316e46c8194b1aa4c8285472746f4c69812ee5fcb09231b64dcae8d716142ca5ac60eb41cafa662ba17641d8b18e51c285c131e1b66b8b31653022cc9d0c746c2ca5089d0bb4ecc59511034152f0c72a227c2a59316658d0b5a42d25cd5f05ba0a13eb497331230c688459666584fa0646c284c70838b7284b9afe16e35c990cb1763cc639ea9384f8b30c7942e093b0de304574b8895554264d71767b85287aabe15f35c651661d49795523664835d37266334a59470da344839a915211c598c90d72aa2a56524e4bcbf)
(br 169
(k 6 15 0xc71634dc7a8c91e6bc9372ba554598919927b850d5d1523acbdab235c48d0729e40cab8678f72862845994f4ec4f95f)
(br 129
(k 9 25 0x9520e18e32c5a85489d29a294668a3b5e67c6b98718222cbb16609d20e32c47b1e55836cd74cc61a4e2c468833961266548b51632543a8d12ea2ea0d6b598e18f0be31da92ea13a6d875754266d4b162d26255d17919620c4b8ad2ba36cc4b7e0672b22f96332655833852956154cd49ca58d32a267883a765c433c5ec839c31822d6938c331e6d4d52ae34c33c6bcc798b2ece196b3463466d830aaa51c36ca88cd1424ec3a87f0b225caa9c3312b884c98f2aada98e352ae827c9d1223acb69891462b4b48cd2ba2aa284bb1a22aec785d9661a269a6e978838cf24c58c28e548bb2e2bc95d31e1765094b2b655c618b18a153c5685696633619e2acaea8e20d430679122545a8a50568da20c6d861116548b123c17951c59859ae219a5699e34c51c832ae4c89314314f31d3b065ad2624a39792c6838b18594bb18957451a8e2445589715a28e6597b24e4ec5986a9a69b8ae82a5632865cc6994b2b6c7854aae1769b97135d1b)
(k 9 26 0x2a52f09ba5e12f06742c8d95131c7994210b156509ee25e2a4b119e31236a62cd13d435c8590732c4bc858f713e35235d372be9d8a39c11222b46198b17e32c7994320e49aba1ee648838bf1326bca198b15533c978d10f33d4b98c948cbc854a660d5344b98f506a9a2c58d75644ec5882d24622c6595f20e51c0e2ca98b19546c9d8771420c42891b5a4dc8cf0a2244ac8248e2022529d50a1654b517762428575574368d10ae9696d4bc9592664a84bca3a364e81969988f13746c5f95250c91893b124ec1a9574a92e650cc4b6a57cbc959192595610c4889022244979d10920b438abaaa8ba9551542e65aca1a362caa79472463285d8c494215a6589b926264b493b29e5e44ea0a2ba316ac9693d427632d1b1ae1694bc5f951236264c70d73525e47a96133c2a55f1612be3d45fa6624c284534dea66196d88c3aba34ca88bca5e4ec7a97517517730e34d5d2a2c484e9a22ea3d5691753022642c8b2af2714368d112a65482865b128da6e23616a5d8f52aa56c4994311b33d4f09da6e49ca8a461964cc9192f56412711b55ca92b6152979c12e25d450aca65431cf51a2554c95ecdb))))
(br 176
(k 9 25 0xab8af8a11a213eaba165cc42d5732a2a4b793f19e6241c84f1eea3aba27e3dcf30c31ec20a6d9372e6c18a396a939712a630e21664850ae213a798950b490508b2fcbfa8e5bcb8aba2165fcc09121ae54427cb78f3284b8ad61e608b2743f8b7166624668b1236618bb17e1bc6399618942c4a96920a2ca5f8b93445a44198b166594a996a14a35ca94ac1a27b9571652842cc6f28655463cb79652aa274a59ae1475bcc305f2ee45833d5d26e838b5afe0c751cb29071ee4795f2b29d85f8798db16e55ca38650f622d272e231c619532b27a84fcf52a2224c085098e60c31cd31e633c839591863244fc2fc8b36c5647ba76276b584593f2c60c74fcbf8b731e52caf9072e431c890c33245fa560bf11233cdb49c4fcac8c31926589387b89f99236c798b71721ec699593d432d050bf19e57c828eb28e498604a14dc2ccbc98e1669d864ccf10515249c7ab125643dcc913f1a649cb70a14dc5fb8227e0ea6787aa4e334a893b14219263a8668a4612b0bb35d3b1625e430caea4e2242849d9a254c5a50716b2a49f83453b4dc33d5940c29a548c92f2564e086d9516b4d197127e2f2564f71433441929f8db33c22caca0e19ec082a53f55c3dc36c7baaa7a94b27606d93b6a4a92f2ae8534d740d33)
(k 9 26 0x818af9370f75ccab8c31b632c27c7ba762beca8afaaa2be5b8266afa166b8af97e9588f10333c574b4a7e41426e82af253c2c46d9715bc2d6b884095d1a21d65d8c494a5c8b5af21729f85c96e20e33cab9922aa3d4db0c753c998638554772e2b790712b42c5b96319a2c43f8bf1a233c284d32664fc33d5d26431c5ac9d099294414b10a519e5c8589a24cc5da060c72ea81882b5a19452881a9e1754dcb48b92569d84d10355435d851ad4cc344699ea44a5e16a55c554b71864bcbc94f1574fcba85d97e2aa6585d9ea16e264db3cc3249589517e57c33d4f08b0c7264db25e1ee9f864a860d6284d1063a76598b78a686520ab9af218e18e6888b25665a460ad2e26141ecb91623dc5a8f50d731c2dd050cf18536cc94ec5f8f306baba5c4bc85d90540c5f8f54bc30c97a7e25e3d52b0d72763dc95907296a9a36152614679372ba5cc9f86baae3445d90b0264a793f15a3245c8a9274688bdaae42d0526e2c59316e3dc4fc8b16a0db41455482a7e20a5bd4d0db5ec7a93b05da4e5cc3f95727e4dd030bf35d332a606b8eb54cc79691a642d571732de276598c6aae0ee6b9435742a6ab97f5941826da661eab895524e1551b67aa7e16aaa8892f62cc913b64ec2aa61a0e5cc554c72d2714b694f0cf344172678b357419eb19762c65a49b95513e3d8275732d2ab81d4248b32f6678bb18e17cab94349c61c83a6681a5e15d55c4dcf52a622c5b93b19679827e6d8599ee7a89d1761ea1d49b85496e274489a227e2a4618eb24c4dd811374bc2ecb689113a30c548d333c8384598e176a884786b14731caaae626e5bc5997120e69cbf9554ec5752748d59))))
(br 130
(k 9 33 0x9f95318e63d0b1326d44e92f0d70668a91a22255d1d2858af9b633c6989d024cc710a858e915a35c448b72d29f8cb1aa585652f227e3455729619628e54c4995141c679620832a4758970a94dca188b1a65d88919653c568c11ae2c4b09552964fcab95f51ca895313236c4995b40c2c29f95312e4dcbd94b2ae40ca88d316e25e6b8b12d636d3b1470bb18e304e936a6344e9792d22c45ac4bcb497551c4189bb1e36cae9892c230c498639d257d032b613733d3f2a614b32c598db1ae31ca6989206958a39321b69da365643ac5542747d1673446ad2b28e57423d8d42c1a4c311615617e26e274cf2d26d842a5623c2564e8d72ba6388b1595846a832d2b2ea58cbc88f1aa3454719113a5ecbca36b2842d2b1d258842c9f37e6bcae99729a53cc695f2f22fc67aa61b634432c31d2b15a27c4a8a39a22cc6184e8cb36c668eb0aa22d0b0b32c47715d17329e1dc618ab2ba2b50b2f61d442cd10cd2245b8304bb13a6b8b155c27431ca94fc15241c659613122943a88915a3a461a162162544e8a313e2449f9ae2c45b94228e18b2eab995259c33d5526e28ea78771912b4958ac9ae176b082865497537e5749789f0ea334528a12ec5e4b59622b47588b182449890bb3a44ca0693832c608b716620c5d9521122b436ca927e2647485896649c214b70b755c2c4eb20e9b84f8851664bd7106d8cb20e9b8c32e24e824c4e8c11a216e41ccb4dc61a56065a0e4fc598cd1769b85d9b65093b1a62f21a244a0620e1121766893f1661762ccb188310a28c5926e26c5b99e30422c55d073ac224d31862645f9aa13a27e8387493f1a2664cf0bb19e5f8b8af24ec33d2f46d33)
(br 149
(k 9 33 0x99574938a91162d4798cd2e21e634cd12fa584334931d2b286892a0a133a698ab0ca54c7994f13a2cc649ea30c2ec46ca14bc4dd3b0f532c3d56d13715d2846994b28e49c1374fcdb1165f4cc9af18628c5987510e53434c99214be96b2161845188b13f2d459b263443285494a10a6482feae88b1326649790a324599d61b6668284db2f659c858c32b622cbb0991b64994b147236a784ca4e0a92ba428c91462cc438c313e5ec3a8b529649c498eb20d6519329e095132274509891d25355129e63453cb54bca592740c0b24484a9a2294939031922ec5a8b33d413f594748a529e6d9966383324489d0d64cca7835ad22c4d30a12d4688bb19649c598c325e3ccd501b69f98e52c7a95f2ac528ad0b493f31c0992855d2fe6dc4e98f08b1a2274f534cb711b17f31cb50af89912267c93aba64ca58eb31e21c5ab122a431c5b8eb15a49c548a531e36ce90c732418727eb298e25431cd136e274a68eb4bc3245aa0610357cc327613a122274529123245499616e31cd509d12f54431d3f1374cc31ceb0b727e3994b0c735418ec99b616a5493e8386981263d47f10e1ea3684cacabf98e2c4649231e62e63d45fd532666bc558d52365b87a98f1bc59c7a863942274c78eb0855849b8f34fc4fc7486f4ec59c1bcc753c4eca99231522d4b297627e1927a9667b8bf)
(br 145
(k 9 27 0x33c648bf0a59265742baabaae1bc5488714a2acc59792fc85049a7ea792f0e920e6781529f92f20e20c618d512a0fa7baaedc8a988395124c6194b0c41d2429a6638555571342163ac1dd8f25e6395309a3cd6715115d2faab9431926885655d06645b97f574be8912a25d4992b23a497aaece85495d15d0a9254668b115a2ec618d355c689b11a42fc0bf42c4794f294c71163cc698cf0ae41c3695d1a20ab2a555107354cb0cb15527e4dc3dc9b0d6498c315a49c858d509934c6892f19e59812a16a4c8495745292713acc8c92aa53454d752f21923086904929a5b44e9121a22fc913627a852c558bb0b515262cae84f0fe6a44186d11e758c321629e575071572ba1b4db8c329628cd331cbf87b96620e978979ea508ae87ba7e9d82ed372ba29e0a916e4dcc697b2ba295990428969f97d55c23d5333a184c71373d453d0712f050a7e344be8b11660ee5daae3d469b1e2ae31cae83f9522acbf1074ec3d4668a933c13a294c72fa33c329961610b21b4689532ba5f49b852aeaab8653acdb)
(br 141
(br 169
(k 6 23 0x5695233c6496b14ab086bae657c5b8bf0bf34459867a7e0bb186ba9913625ad4f015ca90a951c34aea344ae99612a206348b5634264a190a1326a833263a9e57c5a8a9166574a10d11aa9d95b0e95b4a68db)
(k 9 43 0x5cca918e1322a4498550ea224669892ea2842d4428c708533d3f16529537175023c5b8a96643d8c70d24488d122ae8992f62c4648b313f2fcbc8594dc665930bf41ca196d2c218e6647705f24c66864c4995250ca38450ee3294f5942a9b60bf0574cf286644bc9932da584a78c936c5753f214798f720e1d56516206655d3525d4bcaca2ba1283505a1744e9931621d5372da5f464b6a27e598551b436c2141ac50aba638d725e2fc9502dcb1ae62fc2154f2b6142194ba95135c4d8a31d61d459acab88c30f31750a9334ae9b72dc838d32b651c7b8978932ee34c4d8b316a2dca398e2be5d8c31755c4a5aae22c1d6286b886babaab85b96a41c7ba660fa2ae2a44492a2ba5a94316668814735c3798f2be9f94a2fccb15d0658c919e28e638284a935d3f2863dc83aca16eab850afa16a688ab92a2ae33cb349c1932d26f4a19612a234ca795736c3a8b519ab29890696344fc8b31e5f49b833cd4a6e5f4b588b31e5b4ab943136584c4aba16e799071a22547ba761a22645ccc49692b65b55d2661329d9790c75c4659aa14717329eb28a10871322ad750be1764797d0ea10e5a95d31c568b116b28e62c2ac832fa5744688b15a2c45188f1fc4dcb30f629e618978ab18652ca19612b65b4568b11762ccae97d25c29e618379694bcbb87b156938a79aa34c658930951a9142545371ae5f4b682f92f294ae8ab1a6344658c31622b4db2be14f5d4448ad0a523cbe86d0b18a7a4e5b5792fa54456889382b28b6b16344ae8afad62cc5954316b1925a4598d15841522ac568b35d4ae92a2e62f2a796112e1d4be95d2865a85992f3546b8930bca9e6a4b086d1a2704d197d2ba544b896d51ca595b33c286a795726e9d83b9471ae0c933ca3a4e3546994f2b64dd3f14f0b5146678c919629449823c6d196665650fe4fcad9471a63549b89b96536c2acc741d03))
(br 147
(k 9 27 0x10b1ae2ba274678e931a5f4aa8799aa2cccb0ea9aa0d532c32cc709d6b454848b1a13e53c5994a18e2a9835d45a85f92a0e91dc599375746795554c35c344cb1342543a8d218e09d31cc19332f22fc308ad1222d5071e60c913aba8d2594aa885aba19e4c8679667a831d650664c722d5d08654c4a8f530e33c798cb13a16a5486721416316422c990d23a4b48b492a27441c6d31c658f312218e5494216e2cc6495928e634be95515226eb29ee0cd05296e5092f17e758d131e2745845094633c6a8d715d04dd0731c7b8cf17e5546b857c852a5652ea344ab06aaca7982aca53561642ac4e8c92b2aa82a57531c368638558a12a4aeaca0cf594c689d316688519aa14a3099619e31c7b8b53d42b2b295512f3d4b30cf0ab31c798b32553f08f05589f2a4588b52742754f16657c2aa549ae13a61830c4c8ab31cd1055186ae8658bb61c21d6516b1ae2cc5d89f19c51d3f0bb1472aa114618b115a58c469951ea5a56112a564aa85dafa574671125597b2a616a2a8a9886099176c395513e58cba8a512a1245a84335414a5d98e67857cc3196458aa8a51662b4588b519a19c2ccd11462a6659372ca61c9f88b0f657c11c5988f1164ccab3ad03)
(k 9 35 0x15236c598d11763d47581b53f1a22a44c86d85c4db5549f89f9ae27eba94d17e17ec589f87716c594d155c36cab85999216e344893d45947a8d213235e2eab995b2ca73414d3f664859a716516a30ca69c941c41c529360cd1bda9064b267a9426385ec6890a2160b28eebd9932e65a4309761a2a68953062ca6b87f1e6ab93b1572d464cf50c755537179167564b48c319e6a8a38550a51950ba2ec5595116d29458d730eaba84e9731ea5a82c654445043175991635d4664752b2aa84c859354664a882ecc91121a575154544544f518b55ca78d553410c58c9b2e62ac42889132b298e0a32ac2acc195111e2ccc696d16d19a59d6515150caa82cd6755c6654f0cf3d451c5d9aa638b698b2ae36caf98625c6702cacc956a8830c4f963544a195f32e0ab544cf0fe4ecb984362c2a8ad16a51c58a0e05647a956594bd843176b18a3165176a88a8a9a63883aaa3322a8688a92d4568b10bb2cd370b28a90a3a9e5287516a5545ad0731c31c9f3ac1aa3245499e1926d8cd1369fa0615219951cd593b19213c3798f2065486d4fcab0ab16e5d43994b0ea4f85592a3d4588ad16a5f46882750730c35c7aaba3345d89f9a6156344eb0772cc1925d45287f15532a5b8710ee244598c32bab08bb0b7254db08195935c588b317634caf9aa2ae1d29d94b19a156648a11d63d45997d3dc34c5995b2c23ac858cd1a22a46d97e1a60ca3545a9ae1ae5d86d9d61ae5987f0db34413f164ce98b19235d572fc34cf515741c0ca6ba061667ba6e1863241aa2ccab9ae9f8bb0c33446da5e99953)))))))))))),
(br 129
(br 138
(br 151
(k 8 26 0xb18438638a721cb199719e35a866d4514f55ac2d99b0b91a231d0b09d52c9d818e688d31eaa193b5bc18ea18cf2765d8638698d1336334548b12f22d4579350ba1bca2a864d863859d0b29c67b4e1023b8678a1863a163345894e174a584b14321c21c9d95e2ecabb1608598e5645798b27665ca28571eaa191e36c54428c5d87d12a58caa8b515e6888117329cc1834c578549361626d9a22d4b19bf2aa2aad1a8e0db5dc468c714e2e55d0a1902d68a3a0a2ba15d5ccd32961326d8b54d44ed8f0c73d537027ca72e4668db1ea798a29ce30c1952e4a70961c41723394b08334ca89011762a4c716b6a4624548e926a2b85a8d10715ac9d0b794e55c5d8c31514e4548de2ce2ce6395e15e3345a8c10c3684e7063ad618e4095d1622bc4f93f2c655c770618e6204548d3174204739772ce61c748a916a3045c89f63d2b)
(br 133
(k 9 27 0x2a44b8a794e32cc589f1e629e738db1a633c34cb119a1b61522c45a9693a4bb05aa9eaa8479330b535cc31431965e4478e6332a8853cb52b650c588e719a081584479822a53f1671644c8b996108f03735d4f0d75e40f66789f4cc518699e629e618548da1e64d9722feae8c38cb1435e4ae98e0bb2742286d1462042eca912a3ccb48a113311e58853cd32e42e4a58a914656ca1897266458a793227e5a84f99a17732cdb19539c2745a85f31c16a6989b0ce2d26582a4b136cd105bd7517225cd194533a2654f30d472567487729d512ec9d1b61522eccb0811b65186d09d2546646d8d30e21254519e182668328b214e2a4791425746884f96214e344730950db2a56906793a2056f0d70812b2538c10b2618ac8db2d451c51ca70a95a4a898e0f22a579029c8310e6b89308319e27cbb16234c9f92b316106798a313330c50cc7032999205751ad18e368539a21e634c61a8e5c83325c85d31e538439862d44f86b12e22c798cf0a720c31d431ce5bc6d932b582ec5a8b111e6982ec5393a6b86bade1a64f8cd1a2136d38a313229ebb80c8b79ae4acc30c31a656cb7b161864b86b99e39c3445489d1825445649514652c4acc331c31d5d1a31ae5ec68cd12ba9b86b8b94cd3b)
(k 9 31 0xb38d719631c3d8b104da8e6185895252c9b9b10e884c8c718273a8e2e411658ca28995c45c8a394e35c3cc6d12a754c353c30451cc34cc2ec9b83785332cc48a3b3628ec78479ce3cc9f14718e2e42e4c31ea264cf0619374ccdb14f14f18620a33d590ba1bccb3165bc53c651ce26456c810e731c5c9371aebb824cab91e5a8a1860a96bc86182c9722c251c5c9433aa2844c8ac8b22a5051051864088290614ea28ac9ce27c35cc75ac959ad2ba13e04f89b264a72ae584b486b30c6b8db06932c11eb4861932588e709933c39c6d8659592d25bc359471323329589b1626186509d20436d3704e95e678f22f253c698d70c728e26c6b98613a798e71372c4959820b11a4bb0a38f239c678c70c3264a192b2d423c3cccb0cb33c958739ae4dc2d6a38e731c33c990a39966d95207d1261ae4e89731e6186bad666c35d611622bc4ac9f14f29ca18830651ae584cf0ee286a385da6e26cb94d41a6bb8db34428c23c5bcd718f26a3c986724a389f0ee56c608e929c9d03493a2645ab1216a9c84e8db2a47389a8a72bc50969023c9d53cb11710db2a47a8b526a5d8739631b66687a99e0cf5bcd10749ae95829d5b1cc3366b95950c29c30ca78b512b574999590ee6b98b0b13cc4f89a95b1ae102d698208d35c95952186688cf2e42fe61815e4daee20c1480c9862f6df9c90c369d4f0275a713ea7861ade1ea69c6895d29cb598f10cc4819d692a23a4c495d4ac30c95ada27252cae8a33765fc6787131eaa82e474afa1261ed892b263d5b14f11e56d8b0b8a9e65c23cc319e36ca583f1465dcb59552daa38d38a30993a5430af182284548bb39cc70d695d5f4829a11320c72b660c358a911e4c8a731e35c7b1625b4cd84d93e1d25a8f50d762456cc79a2162574db4dd3b)))
(br 145
(br 101
(k 8 27 0x1624a88b13614e5190110a34c4e8690793445091e4cc4042844e9461fc3483d4a32c44583c98228e6698610b23d450a391e248a50bb9672a2ac99b1821e4d12b61c4bb98919a2846083c962295470671a4d88b0892574968aca0213a255452bc568bb061857a8e538bba8a08f514b114a2b4234bb14734c2bd7f25628aad9014e428e15ca68a50fe11e51d4f0f52ecb115a5ac9982ec9d0f611a5388b0de57935029c3b91e1bd6f15e4e4428ad404a905193a2023383a8fe55c3d89b11a09c3788b053952608d319a284528549762b4a297720411e2ec8128a1fcc58db2ee234588624a290236c6944e86f20a4cc369620b123c8d2eea792b3a4136bb8a511a1e45785d85d8a9234a592b26a404a72ba1522ecd112a1a21a255493ab2534959452ba85846a725e46d98e15216258ca399b0a7624ab9511024d4b78bb1a242c2c41fc7930c30cad274cf)
(br 149
(k 7 27 0xc30775344999f2ee5c4828ad14d514991162d4a7a16172ad9570c74e42ed830c339c544af1511ce588a898252c6685384c8c72c25bc4989520a85885976334d30664991822bc3c9772c620c9a93b29e4b4a596f31da90ca93516a63a0210b1455acc71052ec9c8ad16a176688c11162bc589522a2404e9)
(k 9 28 0xb784797619928a2e4d31462a46885d94536c4ecb794b0a362cab9272c25145c986186405ad2eea78809ce17603d96aca9c10bb28c5c9360b556c932c2202264939635cc36c6f14523411e5d87b27219cbd98b13252d671a231626cc325e5acc70bb0bb0db0a92ec45b123443c8c115e17646945172a78f325e4182ec8f1ac11e6b45c9a708d274c594b0f61bc339272eea796b1063cc438e71fc1b6478cd013cdb072a38930f655c23c772ee49c438831761a2798e90c32e54f0b939c398ad9a6588638b91bb2d46882c42744c89e1947391e294568a93063a42f9450e92ec28c831721ec668439a616228c670e71dcb5a9e19930c6d8d329659d7f42c5b53319e1322046988b1d22941ce859822b439cb116a2a45789d8d351c27652cc315e2d4748cc9891322d50b1522e49d0186ccab2264748a92750108f3345c41464da02638699e62f231c69905306584a28b91162a4608cd4d41d2408a511a42c20c8715e0b26695d3465d815caba8e544414bf9632762644a99e52c6684697631242cc708d2bc2ec7b14714242c4c8b90fa18e548cd10e66c568b51822bca31874cc624a388d3cc1e66996210b28e478bb28a2e44d9cead96b274cd88f2961a4528ad09d1a24c88311613a4bc458af0b26095b0b093a4bc3d8830b2284528ad16a858319d20d25d84cca3ac29c821c8587b2745787711655c9788313656c28d511cc2a24e4c309b5bc5795b1164bd8b16321630ce7152176668b09e618658830c9d33c1026185509d33c42c6189919e6985a89d5d42d4650cf21630d051513cc34ca50452c4b90bb2b652c58c6324e2bc418618548a6ac62c6a394b42cb79790c5a16ad93613658c938c315e20c7b27212f2c669cc5947186b9a020e628ccf16b53cc759ca7)))
(br 147
(k 9 34 0x13e6598735666c8f0f3274bd8995d427983199173585590ca16227cb914f31c2b25d90e306d18334f365c748db15928e1765d4bdac2574cd96b1729998b09f322514688b919a2bd4317333c2c45d9ce35c2b260d350ba95932cc18d717662474a9e62c668cf2864dd012ce11ead92b032cbba8e50ca699e39c4c865a9e1966186798e2669588f0cf35c30c29e65a8e9a8999b629e2b5374142665ecb19732b635cbc8990751a25383c8c12d4968b1172ba82d49d2922e5550b90a9274a50254548db13e39c313722145295536211eae98933aa79c136e6b439967654664c714f4143322a4b398d2aaa7ac2149196be8cf17d31c53cdb149256684c3036d492745d8c70f2584748548db1ce35c6392b34a4a8f530429c678c32c436c990b116a4dcad95d1ea334638658c233ca50aa97516a2a4828ccb2a1dc9d1755e4b19a118e2c559534c781526589703d88512e22ce935cbb2c63cc194e70bb574ad88718933c4a8b099a1993226e4969891ea4e982196588588e61623c8c3039a8ab48618655e45a8618812642aab0ab234453c4b8cf0f319e539720a9104ba8990da58c6b8cc969202958d12b236cc75ac29c29cf314617c5499f20a22c35877254cc9491a25a4548f536a69c508a51465e43a56f0bb514ad8ad19913a58827ca729e829962d430cb90e968c6684f04a90553c650bb14e69c3b90519a514b98e965c32c528b929227cbc86510e2644b4a494665c5a8c331c17d8f0cb1d24184b8771626d8e751d0b058ca299eb59590c190129c578f32f258cab90535a624ac8c4a92b3852a725349a85da8e36d2f)
(br 149
(k 9 31 0xa592f2ce2e4738b51352925da6a9797328658d513125c44054d2ee5f4a7851a7624c4a94b31c748c10c756c668979a62b6b085189d2c425e619491ce3a45245acb4995272978e91a6808c192626aa68cd2b6a285bcb494b2ae574a78d313620c53a023045c8b12c22023a53b27c6585a8b3aa22bca494535c39d0526616b05c8b5a662d4bb3a4358791426b8c30ce10e608d10d72544186b99628a2b4528bb2d21863a9331a220c658a94142ec5dc34cb92ce05c35c3f1062de3dad626c3397f0d732c4a8ee334588a306997614559c2c95d29e69c468a12925f48089513a438b098265c5a8438a2a0a6b83996209903d0ca414b929a6456b2fa274379490ae27cc3169334a70544810829825c9015ac2b8731622546689b39c29a5385a9521d426d512fa2ce5c85ca8620ab484ea9229a51493145334c706392655453c618a92aa5244a94d2a23d45a86b9d22c466afa17d53ca50c739c28d5d05ca0a3a5610c363d3b0a703d0a706b0f454b422863a8bb31c29d4513a18e1dc230b598e3884e8d114e4d8524d115c30c5d0b514e2e4a496b15a2c46693f28a28ca50b920c2e58f4bd0b)
(br 150
(k 8 29 0x2b65c9450a396227c4b8e735a524bd98f30e65cbf868ab64fc6098b2b2798c71ae162a18196a397753c564d113e9b84dc544b0945534f316a30c51d492ce35cb78b94cc67852856c62c795649d09f194274b115536c398739770a753c810cf31ca188f28e2b22b258a6e5453b14d0bb4dc6d9712b22d4b38d73162e4b08c72de33c870c72ce35c659371b621d015fc6888b2ee39c698cf2c65bc274b527630c9f96b2666345d89b823c61a8e439432662b45296b59c21d9113713731d83027d3716a634b18c32d6ac93327650d8b03a8a95656116b524134a88c31ae584ba9372664ec2949d2e45aca6a8a09b32c3c89d0e63041a25489d14a524b598e3cc7388b09b1a24c8b5054559132b39860ba5c946152344658658cf2745648f1592d4514b92c41064b89b0b5a8a4dc3d96335c43867ab62e64f8c714723c689b68584d8e0899b5a9d8d728a32ce9)
(k 9 25 0xf31ce31cc18732c65ec5658b0bb30c3d8ac96210e1eccf17b18ed38b994d14a20ca28ad0c73d4cd8ae93614931d590b93cc2e4871521822a4a2976858698c31ce60cc585ccc331660cbb5bc5ac5cc2d4d12ecc59b534e51451cb132e2765685d9ce05c94e59c51841a8a39d6b3365c46395929a34c0b929c4c8d313a59d6b29a6d4d399b51c1ccc596b5cccf0cf18e7a8b794523c27431cb91762a4575bb14769cda9051735142ed970b523c518b11452b42d4f51828585d8d33cd430b8995082534528cd0caa28830b22bc54ace0509ea6189f1323345298e2f2a585b0a939ca717910e3d4c38b10d63b93b067ae62bc6697f0964eccb8ad1ce30cb50c726a4d86197636d010069a8ea29b66886996a61cae87310e2e4538f53065887f18e1470a728ea19e614229cc70a8936554c18fa2763b85ecd136c1e64dae61361b66396a5d82d42845d49d0ea688c11a66386393216a34ca506893a1d58f0a32f21023449b1731ec26c5e4d31cc3788715a5382749b17930462cbb11e0ea689b61362ec4b9621a22b45c8a928a12a6089b19a2944b9e6858528b51525a4b39451b62a25d95537665c588ad40537))))))
(br 109
(br 101
(br 104
(k 7 30 0x1524ac1f4b11065bd151164fcba88d2c29d88aa8a57c9392d10226a8d8beaa211b2bc750b2664454939472e61ad790b793a9c89aa925641e44e8ad16e3342fd3909d2a440a4614548c8d9154cc28c8a92b24682849c46d6f14216ea894f1514aca4a6a4e4ac88d2662047f01ca8e49c9988126a7981524e9372361dcbc96228cba8a10b127cac88129212a2fcc315a11e3a8a4a0a3350b)
(br 97
(k 8 25 0x14715a9495d25a13c3797723623c46c4fa021fca327248c55cb10ab92a23c5695e49c254b70951822285185195a858bc9692722dc5792b4542e24d45086d0a11e4a30c227c5b92e26a5148d84a8791422dc568814a4a4891a72668a290b4142dc4e52b0e22849395f1055844e4b495928a57cbbaa25344ed47102524b392d2361364b495a0253c2e6b88af24e4ac9aa4642c608918a4a0a42c9a8af2b42aa9c87924e5341e5352b242cb104cc57454ca94d12b1cc15c450b71ae2ae4d89729e9a87115a1450965b8ad03e1145189e22c23c454b709e25c338c22f62969a91549c1aeca84f2f651c4b8b72ae4eca49029493a08f2c4bf)
(k 9 26 0x304931522dc578498b746c334830af11a9185891e0e923c4f88d12e51847aaa20240895a0a12663894896923404b896b0d613e29e5b8cd18e9a8545351d44d460d2d51c4ec9595b2a252555047a6a164930a942c4acc10b71592c57501fca953c6393724e27c4b96b0e61824997e03d09faba5496213ab586b13e24c398cd14631c9514f1465cc63b3a27cb49ab2929a92728e56cc690b135252ca82c44e9512554d1295acb6af24147d16314631c4b9571264dd1507d08f2c45288113a51cbe94515e2b4f30b5a964ec15e53ca90e653426c9d2dcb10a296e5258918327c56d6718213a4b87714635d2925a29653cada4e13a828938b70578b724e94aba5c5230b72c61dca788d12e13e608a297e2bc5197911e15c91a8e202304509392ba0e68a98e11a2c44f8bf10231c9692618316e58a3645819c9714b0a946c15249c5b95d1cc4b85514a9491627c418931461469b83b10214b5844d88d13e4e8ad33c49c9314a17cd196329e2fc5483ba2a09d182df8cd24e534305ad152588d71bf6d40e5672929489ba5a162ba834a949629d8a392951416e58a560d74ec8d04a9672c494a4625259c91a3609d92b14c9f4145149d97b2de574a496129a2de9682c24e96e918ac92d2f64fc8097d2ba5244f89329a4ed4f0749514ecb3a361525f88294d4dc5352b5dc0ce498a328e49c3d8a795f2de5cca392d2c65b4959671361d49f09e24e828548fe0ad04128cc111a114828732aa26c369a525c12e6099a0a68a814ca912627cbf0a92841023346129449c6087f28e5d43a95512a5c4958770860ec49873102334508a313a3e89389f11b2fcb142d33)))
(br 107
(k 9 29 0x4d4bc96b13b4544188a91a146a789bab624c146654b5aee0e634a560d2cd8348f629e4d431c7b2641a52d09c89317666ccc96728a4fcca94f2365e44c92d29a4e94930c1868a93529a5d4ca9792ba514678c717e2a452a0215d2a25351b16a5249c9550c3455335cc9594b2ea4fcd397b2ba53c9a8831421cc4555711e5e4cc895ac25241a4b8a5a1eca294d57c45452cb7ae655cae9672b61ec4789929a654bc94929e4dd5924e2924541cc518508b99461dc625632d4332524b520c2e6454ca91649849d9b14952cabaf23d89ab5a14f5bc5bccf5742d53b26602daae58c459332b49d95d2ce2965b8296518b712eb99572842750108a13a328ca8fe49c5f824d350752844097605213b5f4432b2634b695d102114a68bf5241764ed6f1515243086b36219c2687f17e564da96a12655c4ec479468a98694825c15e204b516e234a289b2d66788f18e2ec268e61322b65794614c2d4578bb4ac3dd4b0b61732ec639421469d8025d291cc9aae65645294b2764dcb51466785a98e2925f8a10a32ed5d0b78754a45bd151296c4ac84da022fcc30c11491592a24ec772d459d951465142eca118616c834bc1765a4a1132254ac818646d6f176554ac8770c320c30d332d449897aa25a5490a10694c70a12ecb511a15449a925a47b879714da8408ca93a31cb889b12a1e47489951410e5d95216a1dccf0a4a525ec9588712e63c9392f0bb6542d88f136264b18cf36a5281a529326154b495111a294a288f15230c2d8c71265f8be8959266082b52f12a574d69a132a49c5295912f2364cc7715925ece9832ee1995254d2be236b8aea2662ed1509d1454ccb0849a6e31c2956904ea6eac864d6b1ec5849ba3649c47a5a8584e8af2761425d92711e4dca784c9ee33d05)
(br 95
(k 9 35 0x33d3529e56453ca893f26a46ca288b10b31d2925618eb194d0c714d1dd771860c74a54705da52799050c112b236498698932b40e25d94a1824c8a39864542ecd1097af23a4aa94d2e24fc9594b2b256ca38c48df96258c8a83113e4bca68c34a49c96a1622465d8c314a80aae2a4404514705351525fcd6a520eac49752d223453c4389b2c65a46185a95d31e58cb58ad0fa59d291795d50b10b5dc4d5710b51763cc5b89f11a30426e304b18c731e3cc4a97f116d296b2f231aba88d2025dc4f99924c9c8a953442d55145414ac94714525216a6189b12a534aa8a50e62ba799352a218680a5e2664a45d95526a30c97a4e11625e34cb896710656cb59592a221cbb93512924c858a6ac6554b528a1264c9470b54cc6892733d4915904597649caa97111e85852a460ea6084c98e14708dad634a161f4c68c70e648cac9520aa194d112330c264b88d115212731d59272524b08732d52d2524b94514a5d4aa9633423446994f1320e62944c87a64c9c8a917616299894a4e252a488712b2668a8a8aee22ab884a45d8a913221d1b4d4638948ad1325249c897176186b493311a498a4a9a29e49cab937162ac85892f26a30c9ba8e18e828a89390712ec5451b0b11869484590e49c63a462729682c425cc3292949752aa4544695929a51cb68a925e252918a51294cc9c93718e80846c993ccaf)
(br 149
(br 53
(k 8 25 0x13657aee31cb78bb2a23dc771421a63dc6089d1625444153f28a2ee3dd335fc2845f1351841ee4cad20b728431caf132618978b73449326a27c508a92d229413a9496e23458d510c755480880aee264a28d114d28a7b8bba6618629a99a0aa485a87d27e544308c31a22342d4c759c42d2703898e56c3b8979ee4cc939236ac45430cb10c32744686193e0ee4988aaee1868084a95e0fa7b8991613453b13b14949c7b8d10d148c8da5a0624c72c25acb395f132344969555cd3f20a48c8587710e2ec3a42ce57a526245d92d5349396f0bb12930c8a92712631c68a8a26a42caf93318e4a59d16954595)
(k 9 25 0x1571864ec30861ac22761cca29621512ecc70c327416e5093e18e46c9306388616e9785d27616a2849d20aa48498b119c2ec4990e202514ada5a12627663a2a12f2ae1fc589052b650ace176938938c342c544ab93525e63c4d4d108626427c2355d29e9d8a7a5a14f31d390430ba2fea7a927b8b593315d0962666687b1465a424c6110e2b42847d4a46886696e1629686887b26642c749492522944686912621c344b5274514669022d6133274b70af3dc19c9330413a2b851a023348a8d335624c9990b2ce1fcc30a490b2d43d85fc93184b488d1462465b8c10a4a1661861b56246968cb85f1324b497a76276a7824ca90a12dc96a02202578b589d454c726c2ec27c545570bb3dc93939216a787f0ce1e48d9630a33344c85d92910626c4a90522a4e4a28ae99a176ca8ad13ab984c95e2e63dc858932c21842bcbb05d93a3e91b0954a42dcc734c252a794520a454b992715e60866b1e1769685f52907d1325ccb49a34d4ae88d25e49c7b85da1655482a9212a6984d98e948a30fe2ae4385ba2a4b449865c3e8a32fa63d292924bc9693e2aeb3852529246cd97712f18e48cb39773364544992d276ad927063a9285834d152bc53c6250b25e5c4c78abb36454969ee0af31c858a113a27c938e92644bc5d8b12165548a8993344d4455291ee66cbb92f2e648c9694d304455392d457c5ccb12ce5c4469771053a4938992721ee8592d4cc77))
(br 155
(k 9 31 0x2842c53528a2bab99a21d84b0c655c3993b3622dc298511524044a8a52843e86518e97850a522526081a2979832ae42cad95520a5d8b10e62649490113a31c6089aa9e348688688d22dc6084d45434c4ec19c3aa5e688ad0bb0dcb094f20a4a4af0991290c14d4ba89920a294a28c72b627656c4c99a34c57a9e4549305a49917f344c4a762765a9992f253c2945a8bd95e16a24cb197b31253d3b049ad63046516b26a66d575cc08f56d294fcb385a87363c25eb98cf52424c588d128415a9d8931352bcd18a52f253c31ca125269833cac9010954a454aba59c9a94b28c284669e62e624c6891542c9b19b0da3368a94737e284469772163cc698d10d35253324e17326c9d91b2c62e6a79331e64fd2d036a7614c858a109795e19e859053164d42d53b16d2857313334c79885a5a15b3049691e2ec6b16b14f12f46d0b2a251c608b99a34ecb49631513cc2de94a664e44ec4ed7d157534655ad1a226432a999ad564bb88d2ea1ee79855cf30af28c5d45aa7658d2f09f31626cb697525e5450b06852f0b52c69493b6949c9692a24054957421699a4e2e656ca68b9a1616a948949a64cc345270d326657ace21632a624a8ae634c939572c651cad8a4a66a285193b12f276798931a653c99aaa0d32d4c499511e5e4688cd13a55c56d6318251c99a2a14729a858c11d24e4a793b14d684aca5a1621a65a91516e2ec5795715d58c2d52d14f3041a28aa8e56c938ae88aafa5b4bc96b36a6b52911b2765289491b22a2dcdaa6618f534969472d6ca855cc49692724549d8b4a92304689475cd2f0cea165744a95b2c649d555ec4cd050a30b496b46c4fae6404a388d95758c265771294ec19e8d9a649c5a5154d477)
(k 9 32 0x3b8a118e34c5796713b5ccca87f2c616f545572ce5f4518c715e5dc4c8a90bb5e5352e2918618bb1942bd750bba8a564a6891962ad89a8c897328a5a4b1aae2bc54926050916675292f624c9d97146c0c14ec438c731234c57a527b88d93b1062344f8af93b24c3f9230a12461266189f2c415ea89595d44a55b2542a29a9712cea381a4a2a521464a97d1232762a51b2c628a6694718e8082552326a1734d5293cc0a1514bb1823450b1454b42dc6694a2a24b4b795d1ee4fc9a90b5548282ae2dc9d266b79472ba25e0ea414459426384789c88f1dca894b20a42ccc97b45455c6555d1523a4b595958455d450bea762d6305574a45f497850a5242ca2a7e1422d56712318e51416a639452665a4749972d6ae8bdab218eb393f0993cc152b9a5e1164545a8cd11e2dc639890f69495e24628e858b511e3452d1231571d21953b1572463b88713e1d43f858a5a25a808809a62525784d4b112e21c3f8813442022845a9890c230d293344ec5098e1570774eca58b74a4334a128e4e44c89a8d231cbb88d1a27b90b53c13e4ec0ae3a469a9e23cb1312948872ee2642d515094b126389695d42c53d3311a12923c63939132618cf24c9b0c12fa3cca28a52be11e9d95928e2d4b5935097b4a13b30cb18ab90634c152a2a0228e4984d9ee1465d8b1b5a1466ac9f09f2945fc548bb42d4f4a4514a38f74cc5755514f3445bd2d20aa4927))))))
(br 99
(br 105
(br 150
(k 5 9 0x2ce95a46b79391394ec51d4f09d276689a13a4b38cf28a564a38c129aa8949)
(br 122
(k 7 20 0x1a15ad0b13a304398af1865e45b8a72be3422745ba5e11b25e5bc51a162dc9d88d14a284a88c15344ad3509ba16a3814e5aa92678b38f74544545b8af13a2d45f94730633ca1a720594bc4d8b715e53ca693b11a29c528790a522a53c391a2274a49355642d501)
(br 101
(k 7 17 0x1052342752b08d48c3549497913a2ba4693922a4a9422fc4f97528e4042b89b2924549329c3d851cbf2461ac3e93b0a7564828a31052743d939294274b70a72bc29c8a9820a720228c9493a1465089b1a22945f82c9821ac8b)
(k 9 27 0xaf92f4a47b86b8a8897b1a958958a7274808a28bf4a43dc772b22d64a4a8a7e16abc897a6e5d44dc404bf46d0b09b33c34543068a164d44595b15e58cc599729e4143ba8e2ba0a53dcb59372924d42545289b10a518be9d29492f23615d3dc295a113a544264d51434d48283549329aa787b92f56c6196b4ac1461dc82a565850b09796916a2345c9832b23a55d0be194479431364dc6197f1cc2d4aa8772b226cba94326e53cd10a49354a5470e92c21724d4aa936678388af14230c538ac821ade5a430dbb2d61dc388b626a5c4ad98720a26a95895a5e25653ce914f13e4a8cba864e84c8770e2ae8a78b53124bccb8f74dc10c3ba162d2a385a89a93a16a3e8b734427e4d99e8aa7609b1ae4ac8292f2c23445294d2925753b0b73dc9187ba864dc5f89da8e15b2564bc3b9612462de689512ba9d8a395e33c5f94326e539672f2405390d113512610b534a19012ea2fc4c87d0bf18cb38c20c21263baf20b5184e92b21012163cb321294ed6957425e624369790bf9552543d8a31722fc5b96b2ee4bd5d1515d44bd35184a290528e28549079129404af0978b70a529c8085288da9a5d4aa9350e91f48294724c40567184578a10aca495f11a9495926a1ec578b71264049f94d4ac6b95127e1ec458b726a5644190130c4bcf711e33c4d8959a12529d86552926a9b897af21eea18d117e398354f7024a7619e6a89326e2fd29052a92858858498c253c2753b0a11e4b7a9a16b4ac689612e25254510b25ebc84a55d15d4ad511490b729295a0212f216958b729e405550bca1624c9d94f2a233d050d151c4eca3a864284aca896f4eca395b20251482a7213527420a958cf28e3a4ac89a8c350cad8aca5e3e84ec7d4dc5f8af13514f116518c62b257cca95b3461592aa5a53b3466549b926d283eaf226e4ac3053b42c1ee408922761f4509a216b42c1bd2f0f633d6745573))))
(br 115
(k 9 25 0x1423045c88f1ee33d2309629e5247a92925a9d8b522a22c24694a9615b26a41a3619524ca393b2ce8593f08d9262165ad4302596a11a16a85aba5ad231874d482840a5e0b524d2906151c28e2bc9933c264308b928c4a49193515e2dd010b522c292329760b54a422d233a43dc9694953c25a67929065404c30c326a24d1526c1ee2d49b48c7a94927e4d43787d29e60ca38b6a164054324e4a48a84d8b52ec2ec8b17c0b546c5d896a1616a9485a9d24549b0de2024188b1ac11b0a513f24cb51722dc48cbb29ead83291620c9a83d9462da42d3b0b7454749361cc771422a47d30650c748670f24fca896312a1765285d8a12c6b58c117203ba4622c43874a8627cbb08624cb19390f719a3a4a59635241ac5dabe5a8af0bb2865447b91510a1161f92912a19c6087b06614c578be26a1a74a4b52ce60c9795b2d68d82a45092725a544bb20c2968a84549b2d452d510be50c0d65aa02142b3835976234454c10932e44e50525a6190524d4d28a5244f8733423050b1051ee30883296216a8849a2a60cbe95f16e2169d92f0c34048d9321833dc26ccd12a2cea58770f23a482a9e9581d4498de09694a284a8a9e46cbb20a0a953ccd10522c4a8ba9820a9182499951aa1265086b08b2ed2917542ccb)
(br 123
(br 167
(k 5 18 0x11b0e930624c3492d1bc8d97328614eaf8631892dc5ed770a30ee9a9769d88714951cb1905)
(k 9 29 0x9b94629c5342bc6a94e2ea5f8a51d25bc54946564a297b35630e5c52d48c2a4f5173524524a6a964155b16757c9f84da8e1a25c4a48ae91b26cbd93f26a2dc5aa7609b4bcd7046cb39aa2fc7a949123234a325aa180a7326379633566745296f13657458ca116f4ec5ba461a2828575235dc9a891a5e3d4d194910e518b54ac2862fd2311b4ec6788daee51c9313e2ba09b0a329a4bd2b11e63c62c3689b4dd5d13a9d95f0978932d4a29052be50d490b535c14650c4ad2f13618cb083d9aa1724f88f4ec575a32be538bf28e2520d54acbbb0e60ca592317e51c97a6a59c11ab98b528e0d225626d2f16a9d891b122564f9421420c2aeb2a2ee4ed2d0b8891afa4e94532a276ae9bb2b26940de9b97b0d222c398bf13652c9189f2be5fc67b1e59c48d0505191a204a1054a46514a49370d29682d96e149275471494d4524873441a211a27c968a530e5484694224d3b16a33ca39ea11b24c7a891a86bc976276054ab2086a48cd50c4297b0ee4a450ca1574a385086328ebc84d84328e29d951874b42864d8a1a924b4990b52765a4a29612aa52cac9470da23c9b9952be27e538949455244dcda94b31e5a43e8a133a4fc7a83e92b12b4a53b0bfa9aa1895ae213b4a5592beae85343194e5244d8c113a32a4c8b925a52cbc9ae4985a84797629c5f92d31ec184a429ca91422567a88d0a9169152508529ea5d853ac62655d09592f5742a4bb11a2ba4cae215d3d5671795245c92d1cc26c2855d17e172a184d94e6ac5cd8f2f2918ae8d0a762564b56931248ca38aeab22745284a97e3042fcb911625694850a9214e4bca39232522e44caf2518a489b0aea922aa454bb975204be91b2be5642a52d28c50cacace1022ecac84316a26cf509b5cc4bc9dac622a286a39590de458478b925a398bf15d2869182a42f09b124a497f054a76b88a4a5e1f450d6727e2fd2b3450b))
(br 107
(k 8 30 0x2728a84544994930c3b8850a11d22fc459762ce828a50c31ecada563d45792d1961862561aa3066197f4d44688115d68461d91312524be98d1525b424ca50f23a5290931dc4ac948de1d24acb50650ee2524da5e25ebd8a1816ca306b5ec5084330cae8af10532c30cb51522b24e43488311a2a4578b52545745d9d21764fd2f0931dd1525a9d849915182254548a514241496861a52438991d49a8850ee5a4aa8a929a564c19872ee57ccb8bf14a4dc938af19656c2fd6711653cae92927e24c96a0212e14b24cb93063d424cc127632c549790af9262ba9b9931295245753b10526e52c7912958c5ad2725a12631895a860a69794e25e49c9d93729614cc18bf09613a185432d421c3a8691421844085a8de29c828932ec19cb392b2ba1c414ca48f51765088b10e14eac85d93609d3d4a492b1365a89589794e4c841432ae611e9d8f52b21ac3912b24c28aa492b30459c50d492e44ad2d30d0b)
(k 9 29 0x1a52ea5442525297e5e4269010591d446cf52aa0f528c8122a06b2948d0a5354348a119a27e64d5f2f65fc9bb3e51c57c5f0ee2fc6853b36626c0a895882946a4849d5f2924ed730a4a5656cb395927e6bc9694714749d63159292256afa8625a60c9f91519a1e4ca9692b227cb193b62c2beae94313651d2318b0c24fc2b0958f2334c592324e26c571595d459c94824ca915ca4951182285790b1a5625a57c4f8bf1265495113b41462d5928e2868a858c4d93b2a4c597b0924dc8a86925a51ca8b42246ba891af2c394e13a2844a8330ee26c4ac2a4a72342187b12d1cc1e454a462a26d436849342274a49026885fcc312617cb092727e15eb3897ac64b42990508548c2585b14952c3a43c9160834ed5b2522862549386895e52c8292916e234ad8a914a3585d94646c8588d8a312f30cbc85289697230c56c4b42c8a89312f14946d4d12d51c4ecb711b4a482896a461764bd351292863442589698651c9191526a52d670992862366895e1867a9362760494ecd126a1a448c9327e52c4bc9da924dc0c34bd4924e4dca186314648cca8152d294696851ac2858b089d86b30c4d8b514a2e4549372bc524770b518611a518a510624ca39352727a94e6794f)))))
(br 104
(br 121
(k 8 26 0x12f26e354a709b30c6588f16e1d43f92d13e4fc32cb38751424bc99822d2326e544619ea2e29689688b13e544398a12764dc4389725e6a96228aa48a5a6a13a34d1b1452b6a8a5e13a7a8a30a95f43f8ababa28465861cf51964dcad8d323c5cc971475d44bcba8f54ec4bd3515134234d4916e0ee4ec9a812e5caa252c548bf4dd1b09da462fd3316728e5d4a49350d629c8b13b27c2a43555913e4dca8a5a5d8ba8b12465149a99a0b74ccba92d26e30c9789d09d4d5270bf1a6176968a119a32c2a4274ac996264668a313e11e5f8d32c4524548952b42645894b0e620c4589b24e53c658cd0a72744f9490f2618b89720de17eb3a362cebea162ea246336a297555c2ed3b2b227c85891a6a4bc28a9797d1522544e8a1a6a68c968b12ce4fd3714509f4dc1752d2c228a329671612544ed352fa6984eca39765642752d2fa48c5e5350bb59c9f8a1354f7)
(br 123
(k 9 32 0xbf28e2043995d13a33450a1652c2fc4c8b119e514bf0ea7a85b0f51dc1d48526a2b45c89d19a0632fc668a92bc4d5571429195f10b4ec26c8713e0459369193b2dc17e5449697126a50cbd8a10de919492ae4fcaf88727652ca729e099a5a28d0b26a60c538874dc0ae96e2bd233526643d93910e4d4b494911a2744f94642d2b0bf2768284da2a0918a308e8d96e4dc9d9432164fc4f8a711e97815e95895946979432fa33c968b98575152de4bd433124e45b9710630ee5f55b0f553c68d2d0a91729585494f26a204c4937143524518b92753b097a86af8524a195f2ae56cbc9372a297a0a14e29226e548b914f4acbd895b1e9d85c83bb1e97a162765449c95720a4d4a794b09f50d59097a9259c59d1531e5ecc18bf2ae514a59352b6a385a8852aa1d44e8bbace19439857a362ae46d4b0f5124408579aa3129d95104dace50cbe8272e29c84ea8a10e05b214438b10a71dcafaae28c63d3b0a74b450d0b17e5c8ca8539aa5445088d0872e4274750d22045b8bf4ac1a42a5794d5232ec276524a288b6849f9352b22b27a8aface216a78568b116a25e5c9774ac1152e52b2e63d4b713725e59ca795b2e62e413e9d8f50f64087aab24d89789da56828a78b894950d470f52fc42c5a8b917e414bf85a8f64d47705753b2ee9594f18920cb39430ee23c5f87b3064dcac95f28eab8858b134268c4d8b725650ca79454b44b53312d2aa276ac8f5142176bc847a721eaa285385c9325fc479352b2276a185c96e2fd5748cd3)
(br 105
(k 8 26 0x1624bcb3ae25cc9b8f50cb5144f93f2925d54716727e5252d15925a59c5f93f2925d49b89f4cc39891a6a24659cb98cb2928285893525e1cca488532623cd2a3612f46c7f11b3342c49192d10a524bb8cd20a4ed2b0a48a495b2a2a19574bc2e4b69352fa514359ab33a2b4509051969187a92f4e44bd3b1793342e52d12f46c4ad3305c8c22d41c97e13e274508ad11a5897625eb19612a21dc658b9a8e2fcc695529e68c32ab9ace674b8ad22868284dd3b56cc4832d693722044d4a13521729da562d632c50b322e630d7913728e9c89d97d2567a89da6621d1509689d2e656d470de2049985d94e1cc9d93f19a57432d151492e66545f85f8b53d42e8cb0aa9626852d0b14fd37137172a785fa461231623c8b9292be85c8bf2465f52b09d15b5a46593f33a2b49d8b917e4b5610cb0b52fc2749546d0b)
(k 9 26 0x2c4162918a3a4e454bc93717e46c791762b403e9ea5891e4fc4549d0e621423cbb0f546c1e505095354569521523544e8922364dc9f90523c3d89b0861543b87f0da284b10f224e46cbf0ea30c5689f2ea214408d23129584e85497e1254908113a1715ac5c5492fa266ac82c4d52fa9f95d2961595252725e48c524a89152964bcae8675cc5249ba768594526a0d559caf12e55c292978af1334ec2bd3546c3545a94513a4e44094926a2dc5794712e7a82e48d93614c3193517e1369194720a3b84188d09d48c8291b25e16217455c871434144553326c4145310517c164a312327635891a6a25a22ca295b29655c2591b28e25a9192f26a1467a97e5d842ca31571ea4d4b19752ba4fc5194910b4b42ed27116a18858be25a42c9d8870fe2e4458d602754950c491671e44c93616c26c458d209529259caca861aa9792d24617c5695e0f563cbd8ad13e4fc5c9770f622c5d8972764b493a6625a5f84da366188a84d49d93318652d1525a1745a51b24613a2ce91ab213a14eac9021464683997e15e3582b96e3c8491762b44154906aa461dc55cbf2ce564bd94927e4dc2f28da6a1ec4f891a0a246c692d04ea962766aa2a12d2c48d8d542c4b40ee919713549393726a525472a41e44691b1791626a8750b12bc568831022c84cca1947296564b89513544f97b27e4b4625450a5ae28a8732924dd3932ccf))))
(br 149
(br 69
(br 141
(k 5 14 0xf718330c409331422943a951186658b515e26c2d443877266524748a51ea5acbb1ee73901)
(k 9 31 0x5c96e2521771a4228a314a20c5c4b113e5b9d226c3a46b13910a28c3292a0b10cb4cc6a96e828134829292dd35082a2a4cc80849a52538949152ba1629a90e132162748a11ea6944286911a16282a46133414c30a767c4e49491520a5dd670214b92d62ec2994e85857493036a522e52304990a618d2a922022ed3905b9aa659152fcd30a49d228c4a44d54b31e55ca48f529a1742969490e2525a92710a2865d93913261843ab60d2698ae8658e92ae1e5291712ba2045189b0d6284538d51868aa760b74a454860d2913a4e44c94667c4a4e906934c5392a0c34a4bf13559c2642d6a4976061cbb5156b2be5546a94f14a6ecd389925a498a19363d49d98314213a4a8ae9a522a2844e9a610e538264f512661a1615f2eca48b98b4ad68585ca6a19b1aa8a90b4ec30c9d9461964d4ab98d53c4ca0a6b850cbb20a578239a614eab9ab27e17c5189911a6fc378ab8ee2bca185c96a68cbba762fc3d806b57453a765b853841976ab85aa5a2ae4382ecd33d415d354bb2bd230b563c2ce4185797ec183d4d331e2745a9292764d89d8538b70966994b2ce2bc5193e16e828041a766a89325a524c494526a654b70de6fcbf94311a66cd353c2ec518b51aa6b85a89b0d61fc3b8731064a4918b10f65fc538991a72fc4f8a30a4a9a4ec2d4672464b4399a62762866ba2a8582157316e3d4c78af0e652c549394ccf71291291692bc3d8670b126c569865ac4a4cb0ad20430ca295f2aa5acb894d62452894a924e44c812a199574b14a4b59965482ed292d65c4c18ad135204cc98914a48c2549a8850ca294aa96b28a21c919524e561039996748948c34ec2b6a2a0a1063a42ec748a935c4a8991422945886713615c39a162521366196a077152658d714a29c5a8a1094976858870999964a8af1326a8588a513e2d44987d1422544c9333dce7))
(br 84
(k 8 26 0x2e4d70f64144f8658a48524bb3a450d4f0bb32cd70539968287ba522024a48a8bb14a21ca31292c414e518c99762c55d06f0a735c6f12615c3688111a4b4518a5106658a13542666b8a494e26c8287b13e5ca160c266853c43a162947d12913a32c6689320a4ccb703544ed292ee27cf72ec5b96a27616e6b87d28a5ac668b92029a84ecf72bc196454588bb16a55c57a521766b8870e64d4bf0608872162d4bb0d55745787b13e2c43045796e1f4b18cd17e9782ec9da9a114b18cd18202b94e2c66a97732c32cf519950d0b0cb27420c5089313a2d4b710e40457a462521ae97a361ae4c8574d5024d4f3dc1833548329c185431054cc5a9760e92ed230499aa5883999a1722c49b0bb2668d81bc249620b14cc731334b43e8ad1763042525da361d24148109f96d10a58caba5220c7a8a52d6554b8905276534a4b1a658a2873404e7)
(br 141
(k 6 12 0x9785797e4bcb719a6985f8f225e4c85f93618673873996bb96b0c34cccc8af10a264ae8e72d26b8978d3404274e9)
(br 92
(k 5 18 0x7394f39c439492d6608c326a454978b11362bc4c88317e42c4e8b7)
(br 74
(k 9 30 0xd71aa524518a50a70a7304304af16a2a25894909d01c838942c192f1ea5185691529a2d47a8fe59c28cc120a42ca188524e22a09e28c5b93a2b43f83c89da5249ad26b894a02252296519aa6182b93b5bc6a96d2d664caea5256c60c6086d4544d4a6b321bc59c30d2942c4a5490569ae828cd02ba52738a51621954a45896e2bccb012651a52052668b120242cc313e35414e1866b9572be294738691062146aa522bc5b905162658c116430c6b8b52640a719a9492f1621a44c8b542cbf0cd0a49265f9ee13b1965444388d0fe264528bf15e2d4a68d51ee6ba7213a42ce904a4cd1962945b8af0732c4e71aa404b785b9ee0e60ae6597e1ee348e913a16e9ca4616e28c9995b0c2544b385195f126334c315f454588af93a3dc2c4524f719a2925f8f542c10a0bf30d57182948b11492d42c4af2aa14e7b8b5a2a3d4b89350fa978948b9aba4d42bd451673d42047bafa26aa4ad20c2292408b132a1cc4d52f0caa166446696f1495f4498b122a6b49a8f55acaa971164102b98b709d32c979570e61f4e903c93a0fa7495729a1cd0510b0f714d42caf8999d2b9861aae2d242d0558427c1262c47725e184b51ae32c398a505896a0bc9796e2de3e84d9861152ba08a5a9351629494e9d82d47b9452742ee3dc9d2be5454d0ba2345152f14a9c85889aa2a40499030c6116e274a70fa3228094f1ea32c2c53b20a2be998999320e65a46589d42c4ecbb8bf26642c39899162274f71292d2609aa15d2de69466a522044e8d08bf3167b89499614f2dce9073264858f548cd3)
(k 8 24 0x2521023dc3dc9d4ec4a5331321266189493b3345ad4514f2ba334619711ea0b2538539762768283b9322ba74887292182334f742c2527b8cb0d3264d50ad1ee1965886997612c518658fa304334994d413b4a44a5ab1462944c8af93b29250c4c9064e42761f4ab9c51763b92d3a442d95136698c32d40fe5a8c31965149995e0b594e698b12ee35442c930933dcbf16949c2fd3565420ce935a2d6afa5228c3e89927266c2fc8a8bb14e655050a34ec5dcf734c4d8ca9863223dc228992923d44e85799657c74861a0ab498f29660c9396e081266658d50fa2a23049c96a20c398af13273850846829d295149a8a2a2a0ce6c43e96f1768583e8993dcd30538b526a6993a186294a695d1362c4609ea0e22649a88111a1ac284c318228cc78f53542d47715e2fd2f))))))
(br 154
(br 79
(k 8 24 0x6589da6e1a44c87b8cb4a497861b2a2dcb394f173173196264d19bb3522d24ec9f88f3525453745414e9ba522d232cad19a9b96b2e208cb0955292644ba9050de1f47713b25213ca488719aa78455732b2404438f72aeca8f534c22a32cd32fc136658c31822d44ec4b1321a45094f25ea589487311e19e4189339c50cb914f0a1ae63dcc7a2a52c1dccb0cb39c4c92f1ea196618b928c39d270584a91860425c8579962c25f85c8a33541765c85c97e2c8b39991a429c2f25392a22c59c8117255d45454a49371370fa30c4e89b8b4b062eca49961863584d9161765f849c2745732c15cd31722ec254bf29217643821c572c65ac9d8d2276418a107f1767394e14e34c3687f13a25c5d8cd1460bf28c15d95106a78519ce22c579269485d8af4bc4544d8ad25214b55cbf15e2dcf70bf13b30c578d3264f3)
(k 9 32 0x4e8791a609d3cc658b71263c88f30cbb8812de55c32ce72ce2fc5acc126e15e6b8b545424cb7861a862c82fd693dc32c938771ce3d4cf16213f2865acd695d1628aab25440f239d7919630c6b8b146c49c61cb58cb1a46794f5241a635cc31622fc5ba020a71ee2dc16e4e8a51e47a8d51822b4acad253c2c9494ec19e4e9452c23dc608d52363cc658cd16291826c61a362365884d94e2921266796b14229c57a861ee34d011491869d9470af1868a8519372dc48c9da9e09333d4b13b35c93830ca71153dc578b70ea46cf326424c568b71620c22c4d316a0a34fc35cb78520520c2284d716aa58a79625ecc30619ae21c73b2214634c3b89d1e40cb30d4b16267834d3b09d8b62763888729a6189dac62c829d3b3342844dace0dbad2a58d20c329c59ccf0cb3345b89d1822d41ecd30d31161ce20d6724e2754f1831a5230c10cd34d370cb15734cbf0a79490f64dcd33dc32c13aa58831ee6b8e70cb24c30cd346c186a79a33061fc25c518d63dc4984d85b8c319ad18609967381accb29e3d8738d514430c3d9a64dc5f9e69486b93b2ce50c2b2459674a4578a724e0cf4a4c18f527623c578b748c35c2f26b99e19e9b8a48f54bc4e86ba524fc48c48d4359c5b9ee3523529ba2a0e70b8a2a7b94524e21cbb53c35d0103b9ee4545897e252a382769b99e0b109d8a66789b182b99610e72b41ccbf4a44a4b7a9e246418296b19ce5ec9f93b1ea4dc930b12742fc1623e9ce9388a97615ac184ec479622bc408ad17e274c1847ace8085389d2de40428c408568e620d4b0de6b85ad4b51c39c6a8d750c2ec26cb795f306204568af33d1b32c2ec5182964ecb993719660a521962ecd50e720459d873065385e4d55aca18ac8bb1361ac5c8830fa50c24ccb45424652caa98222c3588f27e20c8d89b3dc2b55d0bb0873548d8a54bc32ccd03d94e5f853d1514e304b704da2a3dc993cca9))
(br 145
(k 0 0 0x0)
(br 84
(k 9 27 0x3a459d4d16a5dcb894b09b8e946ccf17957cc695913310b19e0d65d83b94619e5b88d9cea284594b2d42dd7b0a79ce66830ea288d2c62e86794a14a6b8c110e1965b86093e216bd8af2fd2908d99e5341cce713e61c608264d728c57a5e0bf4ccada5a236a1817e96ad6234be8952be55cc395d13349c35d632b652d5512d14339d470184a50d72d485894a9e2963a4ada66d289493a33460a7605389497e2e65d9470cd4bda52025a89313312928ca385a93624c2fd4f0ca305c5286216969ee17e0950bb2fc8d92f11625e60a520e4268292e257d4531a4b412a8d8979824b4c6a1614a6694718d5547b9e613732c46d6b2be204a394b0674bc458af16e2d42fcd71261ae7b98d0a3afa6095918d0d72ec4689a0cb42c7b93a19625e6ba767a885a0a658d519e6d47496313239cae8a331655c6698916a2e42c51b0f326e4cd7310a55cb6959099b1ab089b0a29ce5694914a2922dcd709f162579961625f8564cb17e59ca599e1ce33cb54a41962c4b38874a4748b917e22a514cf2962d47a85f8f346c31a659c51623d45fab212932d011ceb5832c6b9672c65748a9795ccd49970ca2b47a88f2b2554ca8b557c23c79a5a09d32c124798b09aa33d290a72664992d04a4cb39c438b728c5c88f1322d423cbf51c25a5f9ee50c33c33d2d31a5f4ae9471ee2527385caaa4ec508a29ea1ee8a89d8990d64dc479bb28e5aca49871e64b4c109524c26c9d05897e2d4af88f14224c9d8e72868d830467955286284a716a4b439c7732e1947b9bb13a3d4799373541469d89b2864dc7999a1624dca29291aa574be88518325412629cb12b21b5150249826686ed2913a5689493314a1b4a392d2fc664c198f29e4ed1b081162749968585b828d1b33c7393b28612928e5f9e63dd2f0e74153f)
(k 8 22 0x16ab385783b90b07729c518b917e1e661839ccb17e3cd3351425ea299e1462bc6789b17242c538bf1821cd950cf2d43cc5f9aa32a29279a9608132d3b4a433c518af1aaa185f9ee17e0b653a529d8f313a25ea885710e33c7b84d8cb59c4ed4720a28a4bd0b0e64e47a94334d591e65cc9c97d12633c4d92f20a4a4508b70f355ca58af14f39c0a69484e98226c5f8cd14250c5b95d10b23c9c99619629ebe93913241426cb93125c53b16b1965d45795f272264a1861a0a4bc3b89c9292da9d9aa8a83cc5189d2a2ca8b91363046a8f70e6335332922165a9150cb2bcaba5250c828994dc564429471862e2b08b91ce5cca79391aa1ee58460a7650d2d)))))))))⟩

theorem closed0 : ClosedState 0 238 (0x30040014000000000000000000000000000, 0x8000050b1028000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x20040014000000000000000000000000000, 0x58950b1028000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x100008040014000000000000000000000000000, 0x58b50b1028000000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, true), (155, false), (137, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, false), (143, false), (139, false), (137, false), (135, true), (152, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1.result
