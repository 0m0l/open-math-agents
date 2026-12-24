import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 3, false)
on 2 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2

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
    ClosedState 0 238 (0x12200c000000000000000000000000000, 0xc0d00b0000000000000000000000000000) ∧
    ClosedState 0 238 (0x42000c000000000000000000000000000, 0xd20b0000000000000000000000000000) :=
  ⟨(br 104
(br 102
(br 91
(k 8 20 0x12d09e93b4445251d4dc2225448154cc48958225452052712708920444549282624b4ac22229c82c44498920462d3916a475131371715150515223e12647c2a4895049585d5e45c52d2a628acc8592a253440a3a0814b47912d52458434d372828889bb1211f4dc8895314a58441a72328c289587958434a1623a28a15c474b120a2cc4da6e2b22c9692725352112d11126e4092728a2928e860b124e44dc6505d2a44ad0b133414195211242825251f0a9282102528574b41a54d0494441a4999261d42c8608b5126ac84a8a924e0d64448d0929c8548932928289698720a124568c12a22a5212ac15328299a5a4e4a284494d1452a51f1374842a50527a2a64758910a2662d426cb120a1a4528594442d48e89b1335b4534ae93723a1bcaa8b6544475052be49ca29215251b)
(k 9 29 0x57102534ad92d2c49785651d5844697d0b15ecb787b28e1bc6249308f1cc475452222c22a4a2ada274204444a513723c1e51d0fe4b41fd2123e2ca4749092d165414a91592422368e9392ca9389b88fa4e55c4989d2225043b09d25c248468ae12728c8d87908f26c445050d20f249828e2e957154a91411144e83484e48f2a4b6882a4e46ca50a520ab29625984e88128a438a08a92724b48e88954424e2c4a89051364789d0ae204248732361e4ad09d42ca191d23642c2e89d2b49b87528e5343f8812b215c4d9112921e49c85f11223e1d41dc810f622cb0899a3a1369090b073414568a907716d25d1b082a364749311f23a484a307f2a65a8aa93a5886f11d0ee478670969025148724e698a28a89432729b8891361ccc10750589372c6514a90b149d0516a0d2ac8c49020fea68950b311f1529092d1395944e9432942445a8a0952274389432ca254d90528a396a4149b26e888588a694a4442cd052340d258a160b325a49c3594f0ca2544384996a5488f892166ac9114743644b4b12222345488f92d47459054a0a1ac09992234897414548e220c475650ca4f42354d0fa4e48892d13a608514a395d1621ccb696312e24ca693d23a126a18d20e44584846942c4e850c694b420a3489226ca891b2b4ab))
(br 137
(br 91
(k 8 17 0x9b0caa7a52a2a8a4c8a30ab92a4d88516a2523a9e20a9515350ab9753c455d4548411a24cf14dc3c4a286116a214b39372042b2264a09e25455f09914520462c96a5257c7888fa421029ba4e2821ac78a3612d2a43b88ea422643491116621425ab884baae23e5195b27624e85814c7f09720cadaa61d4f112723e8d8909365285712d09a8922782505721413d2112d0468f8ae24caf89cae6445831450dc4a41249ca5a3056d0c10492a43c85a0922368e89f2d4518588bb55c47410a4d4528994a52d23623a3245a9655144b51108fa52444a6a723284d47924eac8518932047d)
(k 9 24 0x829260f213a6a8a91020a9274a520a46c4a9621526786704a96213a5290510a47cab9890fa5449712d5149a8a327cc394f2be2b44497707607f1cc5293b23e54433a6e12eab82949f24c47c27ca51262548712d2224184f93549c2c48889323635859d3524e2f81cc9f0ea4a44e9452362944b858a4e4d817d3713527624c8723619cd504752d4d41cd2127e4ec4fc7111d5448d89babe42c5485f33cb504d96a25c548a529a414468812822643487724e364ab9221aa24c24c6aaae4a42188d92d24210d370cf1594dc88b0e56c26c44496a6e3383fa3e0ee5456703bad62743395220a2b85749b49c25eab83ba5a46c9491f08e27e54d371390f12a56716749c1522a91b1b29094a126306102b694a08d2743f84626e278938761023494109213e4892113b15d350990208ae4992e1654fc9d95722262c4a52d15b4e4354b29052a2534ac91b1655dc8e86ca42276af92712f4a56d09ca3e9a8528b10aa27c4689c93524c364b28ce10525c4f8e211aab8b281dc6f47d270972a2b785492933d6716524e16ac48aca6a20a488948622cacc94d2720ba2d4b2aa20ae24cc991127d371f4b309b09093614a2a42349328cad0ce2423c89d0fa2c48d91132423a488b10930e22cc4d86f05f1161042b96208d354910731fcaf84d892136678499522b25f5511dc2744d8ce0b2926b392d2224f84986aaea6849491d4d44e48d93f28623a9092923e2a44853510a23a9684b535445371590d923e4b4be99e55c2a4969620de8888e0b156448945081081564d525a4d4a88d949c146908a912f23619c93936152b29113242148f88fa8a10a23e4e99228ad089ca522522c52111f5f49a8829b227c8884f95117733d2d17747455cf102f90216a788d525219cbe88b05891665c978672a23f89d03b2a49321cbb))
(br 142
(br 62
(k 9 29 0x999210b7624524a512a4b45984985b8ab91f30559352594a48490f22929d8608ee0924a9110c14b4244b30951563486091a12d2d4a50ab0ca23c8d82112e6c4aa9452c216e4843d95711e25c3294a1c44858920a2c24699918254b4224216a968bb1823548285a91f2f6a28969212dcb2a5226428a4a4c4a420b74b49d890a92664c495224c2a4f10755645846d2221aa1e42dca92fa59c3a93b1e248416e969634a4c49112d45148d9210ab224549220b74b43a932166236564b70bb4a41d5650f60ae468730b335447cab305af0a50422c25a99913b352389750b5564888d529a264409623120e6ac8608a913e294558b33c455c9914f15147c49ae61669582cd6713e2ac588b525623e9aa4e11eb291b05b8b50fca896b0927142c8990992c4a68c14b42ae5a9892ca534aa91f10246d11078b121525a8b11829d88db4a21c678a313e544938b711aa29891214145985b8aa59488896a6a2c2264828ca137234c391e24e6a8810b0945484a5151242488608e620a132549622c2484c48c111b3548896aa48294a59272ce24c9d949146aa8d286d1764ed210b0a5a564b196a3043a8d520a292a2854d2d5952964c11a5d89f15624c9d8a51511825b85453b15128a4cc97a3e5d4c48a914a5a8938bb0ea24cb30b544454c5d8cf2ea2646089316e4452d12d46c23e5a96525a2ac5988d14a4ec4c8308c12dc4b4194b72a44b51b09916a888b993b222c48a5a92b882042f9294b44b4b724e4eca697d3521d4bd9672b2588a486916216eb094d2b20d2a28ab9375544ec93a52266ba8a52361824a42e82f9514bd2d48577)
(k 9 25 0x13b292908174b32a44489907756420c46d211e24a881054a4282890a5e0b716c4996a0952ac97022cf12924849588316a5b85d47716a9685a8aa23c25c5b8b62522a4b31265183095a1452ed451162ac8f8c1524498f10ce25c2ec4992111217c4baae0aa1dca912133c5287889f24e5a8498ad14633d3b132152156939352963c4479631575d41e51f11f5444c96629e19e2ec5a859a425454928254c95a360a92d42acc11a62944f87909f4ec4ca664889385a86947c1e4ad0ab3044f92903492247cc68550da544678970f22d54903c96a9d96525a26473015238ac22cc5b9272566c52d2ea4f45694d2925646a8812c42b42c4491322dc1762ac2c4b70c64ad2d17519d1f06b4ec16c8b0b134cb182dc24a8a3485592d13411e59cba92f2ae548ee12d4bc9d95712d2d52112708916c268548ee1d42c94d1325655109696a48413e40aa62dc6a8f217654456975152484528992564ec6792224259ca88a923e2dc859260a59769788b0b254ca093d13258c9484bd5147c5445ba7612690853cb71a447c51a4e27649cd309aa3e2ce5a9432ac4f822c5b95249c94a5a4acf121c1e499a2224249c1dc588b308d534558811aa2641246a8ab3041aa93b1a26e25e8dafa0be46c935240c12549a96312e294a78a32aea496e21655cb501dd211522d5575d452455c8da4ea88544908b50ce50c4ba5e4dc939292364acf102d8c127c4c89714a53cb195725e5bc518b31292dc3c4cf1021a65889095312682a760ee4ec564c1156514588a9252152565210f128a265352f64ad330aba4e304949531561e2a892b17352482aca2f2162c18558c11572c4a927654454d291532ae5acb790b0d646cb992b3325144a4892da534a8a420924d4a78c1132205490ab1024d4154f14bd2d060a66132969494449b))
(br 147
(k 9 24 0x1351565d8ad276122829aa1d45489a99214521c691320b52725194a3040a39aa5194a598d30f11464a48296e10e2ec3a93b11a264608c90f21765b9051a62cc450872523246084c9662b8a395516634cab92b2661e49b93b20a588aa843a6a2ac9e8ae957514c089a93d14a324a28874ec55c3c48728a5dcaaa3e13f4d4398792a22eccc8c13644bc4f9220b32945584f90e3245885716b62c2ac4da5e0ab4dcab9222864fd29415211050ba97651c3986d11e4fd4514636412a6a9372762143a8f10ab5144c92228a6483f9451664e8b11a6a08a08a0a3e28226426d472aa1cc3e94915a4e4959b24a45a8d316220a5b84d9928d8a08a09622aa9482c5415242953f0bb4d49d89f2964bd2d0a30b15249587512a5cc408a38bb21c21d6513255c2552d0811625a848496a523245888d0ea254a88790ae1945a96e09509b1a4b73025643989d15a1f4f10a313f2ed1f0c909b0d25d91f1e26a82046a90e23e5a90513a2b44c86a9052c447d592da0c46495612125251cac885085204958b52dc2d52d3164f44d4c907527a2d49f1291e25689d0ad2c426a789aa23e55d05294484da9a70f2544a495d25a2144a89d11a6644c94115a62cd91410d54d49d92114a264294f12444a4558d916e1f48f92d3050b)
(k 9 28 0x4389a887192909a729e2ae5b4598c126a565111554ccb789092e1e255cb70b8962254be9492ca4d4a88811aa4e4a295951c1614853f4141629090516eaf8968b5242304599a74bc13cab92b1a62d4969452a228c978b120a51d3713510b252564549372425a89d085a5a5883c4a49554fd8928610b2d45999e57c4a84852d29a9789c8cf27e2cc9ba5627e8f8b68b112a1946c91122c205050d92b426e4d4a3946648cf93730e4fc458a91674eca7a6a19c6784d4a93251f2be1664d897ab252c9e84e4b521c5689f2862b221c9688b1121cc2524d4b528c3491b0854142d49c95610e4d56117753411c55992192104ad48447c955143065d4558694d4c496d29623e9695f27a46c4a44fd1f4145894312925a85885a661625682d535252ac85a95753d63189256534998b18b292927221c468a32765354547c4b50b27a46c2a5050ea2c458c4596d256205590b5444b729411a4e44b95723e1745aa4206a1cc0472cc6789728e524a54ecb1a6a2429989aa56264ae88127a46c11a52a9a242568a2a9e354858c12822ec91)))))
(br 144
(br 79
(k 9 31 0x24e584948bb226408af8ca2544ecb10ce5d49694a5491265c9e84291611cb729ca8849a262344a8770529764d84094214e1d8508ae1ed3707923a20c5192708b4ec5d85ba5a1f4468673c44384d92725a2052f0af96e4cca288d2bc4c449c9b1cc2ec5789b1e2176af92f0e65a84d822d6d294a6a7e20a478ab09b1425992b1222b41228e81a45d2c216a4996d2ea2768a95510a1d44752d0695149c8e60e63788e96e23aa68a994916a3283991a63cb98a11b224e5784889d8ad0ea234488b123a2ec7315e194b98b731e828364509374140baa4a3a0e463d3125a2c4ab03a94949ca289730e5dc21457a762d44eca71422929b834877105284579ae28a5641d55526e284391454b44dc42c399ae498195490af4ec5a94507624c9696e26e24e5ba269498227e29a4a49aa761fc2b2589362a412e8996a22626c85a8a14e9889a92932e4144d95e2ce25c25d1320a26d6f14513b23c9a95926254cd598f47415e1b29face958588538f64b429c9b07724c5b5970af364365351351b29884c4b120459a5e05251d2244aa5e2844d85088144cbb077131292588a10b144c4989ea763642554516127a4acb50b12b461cba94523a4b4b4929272524468691354fcb313b5453733c0c126c8e9454dc2d64aca895b11a5354929623a5157720a4d4568b71dc4dd671494fc57d0b31e14214e254449451021a53714533c9f867a2a1364694d1314143786ba6a252b38789451934dcb708ea6e3ea7628a4fc5dae613b64cc196b10232616aa9a3a29235d450934cc35d4b27e4c4a6a5a1ae4389d9672865344a49aa7e414998b52bc414525450d72c44ec35d45304398a4a6e23c4a93515a15e5a82d52927a304ba915284524f149cd3)
(br 89
(k 9 22 0x136828ee11cbd8490ae1fc2a49708d54426c2f956152bb957081156ac860ca525e5dc2ba4e2922ac2a42e95f24c9d8af25a6451d1772261160ee9f95226c3f882a4e20a5c48ea6e0ee2b69f88e4b4b109b9262842b927272364b50691052a43a8b115115ccc92d0696442491b11b4e4b70a90a526c9388f2a25d92905716a1572da2b8be2a42b5270962ee49c47d051ad4bc49d3f2ac5dc55a9a0ab1fc828d91262ec9b05d4ec46c46a2611d26c8993b4a446caf3046253508f92b2ae4bc4a47895e0ba9d8b3a72226508ee13520a2c49b15769d3716719c1525794e2a21455ed7726a4e42c49baae2bc3644725623a7886714e98822d5f2dc26c23d372ee11e5ed1b1350ec4c42fa3e4bc54c1a4310ac8d21c45692923e5b49a8a925aa290213726c4704123a4f44d95f2722b26ca2625646caf0b70ba4dc57a76528a48a51021e259c57a6a4a4b506c86c9524b457949276474378ee0a94148e8af69c238b51894e44dca8ab20ee44c1388b2a6b38bba9a26e54454aae2ce338348b10922a4b7334cf)
(br 84
(br 130
(k 8 23 0x29c17832a6e23ca991b2525ec9b2ae47cb386ca4e2dc669a70812b4b78af1494a454d1b11e0d854c9b14509b49c5ba722b44e51b1dc14e0d9670ee2b48f91b25223d9111d2722b44392924e36426d3765c28a66a762be4e4a895710256c56937276c289b8578b72b455d1d0cf62c608cb91f3349c865d5726c5585b597364215490ad1822928e8a5272c285383d89b3253b11c25e4dc3da621f48d93b0a50550f26f44797526e46c9b30a23649cad16e6485d8d34742b49106789367433c5b8930b746cad03b5249c99a0a123e649852ac334a29b206526c559822e846ccd12934c2354533a54c149674b715a4088f14533a5d8a494a292272ce98f33c2bc5290a1452bcab14224e4ecb88cd36489)
(k 9 28 0x2d64ec4ecb52c49793f17633c8991f1562bc3ea522aac08a512215525452a6215e304cd10a04dcd71954ec368e2112608492c44ecab8b0a6e898668a51ae47c1a92f10ad693132233a33a9495115a2145d4b42ac528d71620ba4a9391a44bd750cf15e49c4d8a51aea281a147d452bc859512a66b4ca92f2ae15a938d931225451469aaa2446691a0a2a4e4bc2e8b50939a64bd3b155294575370b535c5087d08d28a60a52244ba895262334a9afa22642c9dabe08e11a27e5f44091b0652566c8ba081174ad05d15a8f82951f4a44a49308f2bc1745790a2922ce56d2909b15aa988e08eb0a8a08f1dc5c423ac22c2948851612f62145252926d55054cad0553221ecd381f9821a46c8ba2954505d254498854ec12a9db126485586984687d1221ec651ae9c832992204ba82bc9c8a52eabd9371e24ec2105d84795e3c4698b75ec350b71922bc3d99e2c22041243643295704d8ca23c773020ca22caf13b4a5610652ac8f99211a9c84d84d976678d311c2946796a19e16a40867976388a195311f24e4c4978811a61a44712e24c8982396e4dc5a95a17335c5d82052734c9c88d0969765692f0f619e34cb51560812ecd9175350a48490b721c9ab4e0aa408930ca23c5686093606c488ab01945893b2262ddbd15721c5d33c2346795e0b711c851a729422c46c4ecf114e524948810fa65c438ba20c529610b724c4b88f15626c579ae161071174a28952565cc46cc115ad3860926668498cf03d9625796910e2442ae5b9ae684408204552c2668650810ba4a4a506794a654a8975182c48608bb1362445695115e4291225615e978a2aae4a42c49b2aa4d4858c7a6662cb98afa2622646ca193335c2bc3354949c5146795a1494a463d1b12655cc111326a19e989732ec4cc9a9292862ae959a6bd86986985d13625c5d8a711e4dc9492629424c4399e16e6b84090a126215492d51d))
(br 69
(br 100
(k 9 23 0xcf5148d8ab0ce42c49c9b09b29c42c3b89b0d21944694a13b1b228489abe59c8faa61826b89f97b34e578bb59cb788596e29c205ad16211a2b989094a4e478ab23624e4ecafa862be26c9faa62366b88e23e1dd37057a4e534608f60d742c2143c94a3345785b92715ec485b8af44c254b104daa68a88fa9a14e2bc40a7616242cad2241121122bc5289b2b46086909b5d442a8a62cc4846a6e0ad1422149b902ac81368588e248b0b221ec204b108953415a2924d96e29c2b4a506535d5355c24c33c9b26a0b129d270c624e608470cf42c5ec899432a61b29b8a710e24c514a994a11a5791b2ec44c4995321626c6695a12626cd70b38d925624d0b2ac7315702394ab68589464dc1425599a176678b690b29c334b70890ee284518c135c156858b70f63045883a07729c6b8aa21628c678bb14ea88284bb14a468a98b71022845587b21c2dc29c57cb70e6a28859ae216939ad16246c5088f25217554d3726c5d)
(k 9 31 0xa288732e15c478a711a46c9b88115e6244a410a5b98b10e23c1949593b3c43c4af0bb2844894a1e4ab94a2848f88d0959e29d8af2fa4142b87896e1241649509b4544388f8a52724142d88d0fe4c4294770ae4889593b2042368eaf62763696214d5148295910215c3d88f2a646c9b8a70bb4c4d933c14a9aa2649c2147883f85b194b691b35c5bca306790212d33c5d1154ec5184a96e1bc9a89311e5146b9a627a1fc3889696e4ac4895604d4859a1126564d9514898710922044387916e5d85715e5a44887520a4ec9391d1624a4ad0b1159058a6e498e61248d8a2a52214468388912b435c971292843788d9292bc1258f0af0912e60fa25c8915aac88e8b104e2150b12615e469560924549b11312e04f2acaf12a46c46c949ae45446d0508926cb708d2262524d8d72622448a8950d74145687b194c103051d2dc0b70ba44a6e5888715e11d20a5ba3616e4689b073294654529ab122304650a52366c8a185295e34c3791e1263648e95512a11c1a48d2fa2dc2bca52ac0e2174b10521143a8652ba04496e52a9a514524b0a0a2345589110a36481044c5592e2443d8a1304554439622bc154a50af23c4dccf0af1563985295f46c3645b91a1625cc8116416e8288f24e254204a50e62bc4d8652362acbc8872b4cd))
(br 64
(k 9 29 0x2f6428d309396e5185b9261a6214952c24ac4b87327e2441aeab8872e64bc9593f13649c8993b12e2623683e922294b116108925223c5397306a524509a6214b523e1294752d0b723422a5895a08aa6246c3886d2c4aa8850a516e8289d9224b4be96111a1054c4c89595342453505d94a2c84fd3b15f2dc9688311a898898bb4a434c890b715a244989572f25649da8a0e60b64389495a214b533c29cbd8b52a659c3c94a6c4ce9891452148997d11e5d85d0e21243a95114525c3e8899424ec6b92b1266c89f9512ac0ee8288308e1d4cc98912a284438a310a49c2491f25a46ca889b16109b2926988d11e1fc8e9555849b912114084651421ae3488e9534544dcaaade1051a4ab13f6240895854946c5252d2c44b45194a29a564528698d22144999e0d220a56af229a146449891641262a234ca32241dd7b14916c46d910588972256108d9122e8a892d2145684b8a523619c294851a4b702dc93474a991b27e112698d719e25a52858a3e284559790ba524564852d46c99a056ab251895161074a888d09b15f54c519330998ee978ab0f615c4388d2144482a2a293621c3c8c213f2549596108e224468ab1622f824e428ab4fc6911f1514c4a28691fc1e41cd131b426e514539360c42e94d276224218873642541fc9d8a11121a44a9152c4544871541b47d0ce14e5246ca361362dc9d95114223c4193f0e6162534c48850f629c9a95128c5ccab1b26b82189b3165f4b788726e2245095311e16293845428d0b2ba5694d0c4a188a9ae062256939561ae2a88d05711a2b48a96e15a3f85249b46c2dc67334c9)
(k 9 31 0x54caeab223e8a93d0f24b44683c93b534428a133c4ec50ade1bc499351462dc578ac898a6a789270b129a4d4d70a50bb2454504899e2948f15f15a514bc94904999e988d346c5585148d135042d752ce11a5785d2669a8aba7e4f4968cb9575348d94a5d846a761d46b9b215903985b5646b97525a5c444aa61a95251b15e5885ba8a1bc4dc3c8a22b23a92730415e448ab16e0a52bc9f8653649b89c9491b28d8b8982244cd0c123e4dc478ab2364bc5793d25a24cb50cab121748a97514e2ec1764ec9396226e5b84d94e16e578498fa1123798228c2c4d308db12174539152ea2eccf0735644282ea8a15f46ca99372b22c46926a0c2174a515623c5a4f10c10c2488a68399823c8624892b42dc164448cf19a624569265a8578529621649697311a24c558b71ae0f2788cd5e51d04e489514999352624dca989114a262224a28b133c5085791b3645146993f14a54d3b0d91829388d86c91b4dcd70cf23c17657956828518a119e2c43f8a7028c731e4a516e16e28cd70b71ae55850d370bb54ccb9272e64ac56883304145304730a71fc2d8850bb49c4385d8ce0bb225370d91d417660afa13b1cd6f0ad28c15a3994a35c26e609620f22164296e2ac9b17b1274fc569372a623c26ccf0c6154448b711a1b43f85b98266828aaf93659c9b829d5f2ce21c50a5e44c5b91f46cc9))))))
(br 149
(br 84
(k 9 36 0x3294b29e1a44f95f2625244096b2a651ca099e2d4358ad3c42bcd91462ea3c4474813149d84da5e1a65b85b8174b714a32849276164c8947282668ab91f2be51c469310812dc57a6608d0a519459c4096e8e86293e4c4a38ba8b598aa08f11b29385c49530434c071314679026244c8b7322504a3a5a6044a896aea25ab28c11e22bc9896219eae8a0a7e28a4fcc902ccb727e16e939471824bccd0cd2c45088506b3249a8b51b25589d95d26a34c679891629c8514c90a2a826689ca5e4b45893a2ca4fc27223e678b71a62ac8725e5789b26652d2914712257ca28c59450cd26c9685accd21c488939322c24b4b109b1343354b50428eb294a262979670a099a29497a720c90de4bca7a8212a5b95e17b1662dd4513667c3c8b12662d529183099a9eba8912f654460d270de5cca995f19724e5789714f21c29c9b86b2de53d4b0a516e4285793359c5f4408af4bd1d46c3345889b12a2d4ca9752ca14633ca98b70a7a82409922ca468518b12ce4c864956156488558c9294788b3a522a627c698b72865d478931167544a487899e304559292668e8648529611424b44f891127314439291e2518a2a7625c5588e96e4c467a6a16a334325294bd0b)
(br 89
(k 8 21 0x2549d94129613c518b106a96523662a4e2769888f96e1aa47cc111f0a5284608810a53644e53b0752c4259690f24c416e5251b2be93840ab26683c4c51672ae678c113e5789a8c50b70d509d3054713b5149c89f19e1dc4e55315326a3044ea6226a6c84f8fe4d8b789d3341626a8ab28a2546c935146b286089d2bd15062a8a4c52904d8a999a585470ae29c8f88aa760cd454d909d31454ca50cd4dc94898a7e2c24b48a93d12a5f49c89fa6e6784d95e19a26c4b93727e2bd1b4442accd62c3343fa4e27c5387d09116e27cc51365d44f4234cd15a52c4a855a36244c127603c9028a8a51565d48d962102968af0ab962788488b115e46c5b93b25a6782ac51a4e18a4d8939223228a8b505727c4b48d94a354678ab9e21e257ad211b3146792f62449c628811273c44b8b71561566083c44899e4d82d4f12bc9916d4a51d)
(br 74
(br 142
(k 8 22 0x182444c48ac98a22a28a6091f2ae5d44dc109a6182132a291b49c2c434d754b56b2924892d15a1ec4188b12e28c4d8af0eab485b8458423482dc212241944099a0212b22bc3aad65582b99e16a304f101c461334a50d30a7304d509113529210a5a892234448f115a2921dc1c84516e1443a8850c2234c10fa18233c5a875102234448b7164204a49590e63044699a19a5282d4b7136236608f115a2949911b175304d518c1326289713e534ac9530b534c2dc9687b1161cccd1122b457826e5b9152961eccd14a2d462ad22361d45688d16e2bcc11e235479)
(k 9 28 0x28aac89d10254ca39712ca15ea08c9159192988a295614a5b82446aa8a53425a5298a34c678c62a625aa09311aab58a68f228a28c979652a62d43289715a34c3643c4cf2825f45b95e2746a8ab1924c53505ad275046089131233c6288d26a2d478866a5a1822d498a721926c85b9352bc334795745357b2d254ccb84e96261caf87f16a5b99f3065fc136ba94e52c54c972de12e9f89694533e60d370a559c26ca282e98a978a28a551c51c979372825353d06c87f162284c90c929c504c50e62443e8a529657c608a08d92726685b95e59c5aa4e8d82f6a29311822143353b3244c89f864a360d678953149334be936045334265591e415f54c9987f0de1d4be94f19a4d8d32ce49c29c8712e2ac468e61623c48d89d1563347d03c8b726c21d4515633d3509a99e3348d8ab27e28a5b9592bc204914541310793249fabe60c338a516a3345189f19e4b44089726cb388714115f14753caba62262558a510e6145a851902182578cf2dc15e8d91a16e2044d9533144e44f55314a5349f92d4ec2bd3508127eac82766295727aa692d13e594589672966249a866ab29ba2219e27659c8893d1aa25c5394a16298896b2e34c4ec988ad2445144d982262b585890e2ac5b85396a2623c826d3f13f4c45a52d16a13a4fd3b099a9a55d4f3342742ae2c56b1aa274c50d32d46084d96e2ac3243192d3342446692d2943247949d0b))
(br 79
(k 8 27 0x2446a83c8f15649c989332574bea4e52cc125a9396f13a5049f9652162d49c84390a6292f08759c42ca11670b3a2a538859611465ac2b97f05d1025392d272504524b5a3a93a761562b4a689d10215c6a8771bc2b28e9332bc16a2646a8790c50d21e50b15a9394b057a4e57c408f1474979391569a8ac8aca5e132938af4c42748e94a12226c5393d3644fc9882bd1d16227e859e23549699e15e22a9f92e28a314b704fd6751499a521820a33145ba9e2745bcaf1a6182988629b22ac6789744418a2444b4a498244426c96a660ca5b8a50b133d1d13a574a88f127e4e4948a125e36537)
(k 9 27 0xcf1e24d9372ae20433c992525143284c90a1cc2c4888b72bc9a8408a29e25283c446857102294b10cf2dc7f022a5393647c468c108e21c859270e6589220b497b454b124e2449a9a62361cc9b90b15e49c9a8852842c49d0970ab91d12211c9b8a725242c8d96249c9b0de4d45294535424424457962294ab11d28c2bcad07899e2ac519b228a24e4fca08b1142354284a326c26c7315652c4c49391528a578888fa03190e2c4a093f49c9e94b1124e8579b20519aa4d8d91c34f48f99f2ce1cc1cd812222bc3e9294ec2144ea1619e2166c8af294c9028c2c4938a74eca9ab259d152522b2578a515d42c3656513b4442954d0b14b4a591b06089124e594a710a28c528a5a5a5445792947456460c5b09d28c5792911d46c9687f2dc19285857a821e2ac8524b14549b9530b753488aea14610e8595d1022146784e96e16e8a842a3624e3246b1a652c1a4294c91b2538c1514c504d89d0e66989f95613649c1d8652b246c4b8af0260944e9391560f26096e16ea282c46d0c61e42d8c513a13a5b8811a62c83a8b12444445b9460810ea1f4579623143288528a2441365896e67850a821621cc408a296e274428c122442c19449c569028e840a22274398a2a3615650814a7218a4894a09d60485830457a8a4f42ad154fcb094d0ab4445155326e17b16ea095329a4451b0f20b726c518af16c42c7f3242b425caf11b1dc67867364cd)))))
(br 154
(br 89
(k 8 22 0x11d0a55748e83f314274d91dc474b507d1262986aa9608149c4ea5e1572943551d25414a6aa6228a12a4bcd92bc2ec354c512654c49d2f2aa24e7889d2624dc4b93618a9484f9292765850512d2c249c2944c9b215c4ba262924a45da7a0d52ecad1131364f498840a3a4a51115609f24447d670be4f44b49b28e4a4ab8a71134e444cd509b07744d150989222b853a3a14a2549c92d28e4dc4d94b13b4f4a29293c459c44c8292f07615d1f2bccf13925a26c8891527a2b45189714223e4e8a90a944cb7)
(br 79
(k 9 38 0xd397d3325851512e5ecba9453061fc5b95b2a629ca594327223a664a8a664dc2852d2622742846a97613b34ca90a92943c44e8a52bc49c578b712e4b43c93744c35c5da7e16e2ec8994f26e88852d114a42265d94b0d24cc5493725a2bc78a5e22a44d050a4a4e4ec5094f2a63c4498a50b54744d9132224bd0b1560899aa4545b96a4b4578a92b42768e9451454b45088f1362268594908f4e4828529134a452c9ca222262bca287f2625244d9874541f44894920a4a44a5114dc4eca705096a1fc5489f92e26c528a726e5699e0b542ca593b26e25c418a113a54c788a72724f4568d72660ab59c9892712e35d153646742e693ac250c9c84ec8ea4e53c9989da7e595451522722647894624e61d2f2ea276a582a54514a4ec9f8f14b413f13f364d8a8a574a589516a2c2389750812649682d48155450a4e8588a8a512f4b49d11513a828998f13125749c9752b2594af8a11b222c4e94320a4fc8588ea76a988e96114f4b51109127e4e44e93b35449ca294316e4cc528d715d41457a52097a3a968f120a4fc94a6e06509935cb51463543689309d2bc244bb0b54dc4ec9689da9e21c4fc938a60d74b55311d2bca914227e0ba938aca523544395326c284b744cc5)
(br 74
(k 9 36 0x498a906057525a644aa9594744b51307724e4384094a4149c9150f12842b9971560d29e8508a626c4e49d2dc156549152bc2dc4e9371028f85791511a3c85795a2446c8be90b35a4f44d959262595a30d6624508d1a4e554295373644fc930f21a62aca90ad12421d2d16a14a4085712723c44d1523a15e5b851421d4f2ca5051f25a42c5a93d1362dc8e9e220a4e889aa65d8398a11321944789d2728888a815e899325245951f0a225c2e8a906d25e5248d0f6504a990b20a0771cd1d0611525d891514508514b5204a388a8499025b88984c96a9b82bd131761543e8631225d57d057932295390ab94a2dc1b4474490a53643f8ee1b25148595d0da1fca58ca0a5474910911045649b27a1428a8b53c442c4b91d0871dc8f099444cf1812a635c2aca986ca268a94d02a8ad4545289fa160a34546b8b71528989391327444d4d5142742b45d9315144ed5323e5355d06c9522268a9492ba53485aea0d7455110539332164bc9b16e44c7911f1750d254cde90514e15c368d73644e87f29255ca58732224bcaea6e648474529492ca24cbb0c233c4fcf10f21768982749122622c4da724ec4c8a135413a3645387920425e4da6e24e998af09d1b2829391374444dd1d17d11313f4dc5789126c2451d2ce3985249b3542dc44c9b23a2a4698cf14ea9820449ca49393543787b0ea4884ca5a1b4216a286b2aa12450893136274a99b224e829111ae28a578a91dc14c648d929e2841025b8a72ce1dca3aa6244274d715e8a85b828d270a529c5d8730fa03a4888d1a6624678750399b229c4685baba0269395e8f89317315e9d85293b1766a8d71594543549b3c4c5)
(k 9 27 0x6793a6489917b09927505126129132828ca5788126e23c358314a510223ca08c19e24bca32a625c2723b85d126414a70872a62345192214a1a44685d2a2126789272a6204479754746242bc652ac14a9798f23a61ca393f2a623c6252912e4dc488a614f10e8e845a5a28a21c4789d2bc82896a4e2ac1c4c909328428d2914e5d811e579924a4a592d2b44dc5195326223c4092915a15e828bb2726981e2578ab0ca114a99312ea47452a3e41449cd32dc29428ca298a4d8a285192626e49c999432a65b8971560995d4368692f654c469a623c579ae11e24e4094b27223a4888f9e22ac6b93f252294b509d1261465289711a1466c84b48733c2952918326c33d3114735c2fa2ed2711a284498ad262978938a54145584a49b34656ca387d2860ee9789327e4ecb38692a65eca58ba96128e364a50d611e8f992093ace2745588315a438a51ae324b742c11d2ecb382f0a6194cf12d4dc23caf0c61ec4588313a15e10ea785331423a26e6299e2749c8672be2bc9b0d91025184bd65023a8a8f999087604275750870362eab29b253cc9161173314d707b25c33cb706c992314554c495e28a9495d25a2845a8b710b35c2dc6b49d13))))
(br 89
(br 164
(k 9 37 0x4dc8d99a1b2505271374ec0ba668c11b2124ba939514578f11aa23a19aa284bc9d94149cd529a4149f96527223a14e2dca086a94a24cad8cf2a65347720a3351b0772bca385294d3c446cab5cc2a4938c10a53152908d8572fa2bc6153b2523ba220a3b168d88d95e115244314a89152824a4b28b72b22b26094531228d1d0570fe668b4a8e2826ca4e13e2d4608932d6594a98b75dc46cb19292ba534b59a520a4e4a395f2ee54c979514dc8888e8c14ed61066a364544a8b51624b49b8bb2be2364dd1d1590ab3352720a2365288d9451322849d8f12521a4b71b228a6aa7a27a2c21e43e88d13227c9da4e276628770de28e4091d3545b96b12a24d1511e33cbe8aba8a28e668972de27a9b94d2a63c49c9051314449492d14127e18a3544e46c99a25d4713f1dcb58b720a19a4f49894524e544a3a6e12233424ea3aea444338772e624c6c8af20a5148e8bb26e279530d928a5ec5a9732a64fcb69872626ec938b757d1b12711d354a28d915e334b596f12633c829532724b5830c491d4dca388e98b49c5bd2d1464fcab9773361022acc389728e4fcabae62a2c195911b4a4a993b4bc9b)
(br 159
(k 9 35 0x204d92b62ac4b95f15e162548c112a2343c8991464dc24d672964bc4bc9b1470d95141dd1f3121e44c8c12c6828b09374e41b22c260a8e0de2823ba3e938b7882a8a9d8a08b1272ac8a08a911a2645292d2b4334a2a7a27c294b50af1372369397623e26e514a39572be20cb092f27a15c5799a26e4d9392c64eccf05d4b12763c44c8af2a4ac92f2be19a26e82a4e2824d828c78ada55c4a84733252858a5a2ca9ea6226226228e9389726c8f9aa14a145304409471424e44e9532b68294b04d9829887916228cac84d90535449c4d98a4b42c53b0af13c47d412c24dd290a8a3e5ccaa95d27a2bcb092d0cf46c54d3b04f4a45d88d44426c4f8c516256c519671452ec498972ae54c55d3b0b14b49c8b50af33c2764d8aca4e989110a9a3e2228d855a4e234cd1592c26aa2a08da0a102bb8ee3669b94d0a55641772ca66926388b516227c4c89d834a6e0dc248830de11e4989690259c27915137504cf0b39522384e94d0ea11cc103d2b62be4dc9d9512724da222ca6a8c088fb1a5ec97852a8a28c8a91a09bab25d93b16a3341b91125a2645784323e56c33551152ab8468af38a2a23051115c2a415d111023649692f0de2b44f89916a26cac92e26e628608cd1aa3152706a86a99e304771261767884312746cb78b2a3e56c4e48889caae468aa83ba5a548c563d13)
(k 8 28 0x989454c49d8992de2d44a9770cf2dc9b20a59c2dd1f28219e3c49113b2a444d4b1514dc2ba2a55720a56c5393b2e657d3911d2268889891536444cc505da72948c49572ea2a22ae899361b28a94509b5b4b78b9a3e969470d92b23548298b18a4ec5394b28e4752f13907744cba9052c259c59d2f27a4a49684d92e0914c51f28e8d83c4cf25e1ec5393727a09f5b4cba5a1e425a5b8fe296584a395927a44c4b5451164bd5713a0794b4584f1314514911372d4226628d54e444c9b91f28e534628a736428ea28c541431489a2252823c55a5a04aa269c89b2dcbb88fada25a44455aa2272a59590b9a5ab788ea765ec4ec55d3145447d4511f59c4544748157c2e696a8e27225a52a5e0a94c433d3925a2d42a4d946ccd)))
(br 159
(br 79
(k 9 27 0x3146084e4989812ca5244b945304d50e623c6cd3318f226378d310e54c9b85d9052c261cbb8971ae17515126524c10a0a4e134b48ab27a5894d2a6182978938d54e444c5798d1b2988b2a6eac8292aca2a2eca58a313254cb99051b25342ed2f26e2ac5690213d24e4cd592d42c24eca98775646c93329a314a089342c24c9394126e96824c44d2d28a6286aa7a4c4a4933105364a513125a5044b89909ba263c4548a52c45ccb29592928289695a3644b4b513b42c20a8995e678968932b214a4ec968935149884592e305290bb151075314a48ad16a8596f2b624c9d82850b2a24ecc897113a24cba87511a52cb38ab3042acaf0d929461c8a9752964f4cf1aa35ca994d2724dd6b06996732e629531b26644b42b25a9a60c54dcc11b26b94113d18254c43a2a282bd8948953124ed311332345584553157c4eccf06093726c438d913a2d4c388d18a22cbb0a9a2a2ac4389729a33ccc8d32725bc9b92242c33ca51771ae244b3848a6e234b0a2654511)
(k 9 28 0x20a4c449c4c50551449d2d145136524988b1145554828cf25aa08b0a8e132698bba661364b8912ae087324988b50fa4dc2bca3a5234c6086b0f254c58894834992624b593b2a62c462867a8228a608a2ade4dc69a0a4e44a4544d68c931216b595411456443c8259625793916a4c42c5750c9204c790b2a651d5d0af4b42ca6488929ea3b0a6488918a2054126e20a4e8b12d611ea98ba9562342acc10c515ec498f1052944c5491415bc5052d13b4e4cd098aa65bc578f113228e31457a8a2945a9392451f094a4e2ec988f12de54c6784f28e25ca089152c252414b89512aa244a095f2ce21c4995b1dc6796f1e22744b95728e2ad2f1ae06532457455862937514468970cd2c45d8284bb12f2accda4e10e2aa648652de4cc4287712a5783257725e21c408d316225cd70c9aea6456b5042ea9894a2aaa5893ace1ae2d252c449392825792f16a294bd89b3224c529047d451652ceb495e25c9988f99a364af866a6e56ca992f093554488b594f26e4ccad95512e2d6378995042a2669020cd51455a8e19aa498f0d911253c6789119a624588c5294364a3a7282a360c50584812ed4112e28a204cd26212f23e4991ad995724e4dc96953043843ace25cbb96f2a65050518a4b44c99e1264dcb117119333c668c516509d4bd3908f1622ed2d29418a514af35c106528992d4414c116505d91e42c4c5532764bc408cf11aa28a992f46c176a293a6240ca28a4d9532ec3186b14520c2bccd0cf24c5148f32e25ebba820ee17693ac25bc33ca2a6e2626b80854525e28a40989081414588a0a6e5bca332513))
(k 9 35 0x4b5632ee6acc997b1225a4aa9732de56cb595f2a651ca1852a3e2bc9d8952625d43149794f2a64dc6b8cf15e4ed4115555c4b46096b2de57cab97b2a6244988f1282a5852ae2544204584490c5264c48af08163c5288d1624a420463c9914a1325148b12f2bc4a8249620ca2e85a91e1a66ba5a304558b747418ab095328651c9790b34a5c4b69652525446c975040ac25ccba8932d657ca19472ae5449baba12905d31469a4e254ba9612d65c54559c4a4699512c23049897528e5b496a6616230ab08588a507f2dd272764c4ae947155504609332ea0d4cd1751454bc588cd2ba504cc93b2de54cc29610a7a4e5852926e64825ea7a3e4ec98a0a30a9c84c54110a304a589914a514d198f1731aea98c2a52252b082fa9495126e2dcb58cd1a657ca5a8a54ca08b153c5d46696951c2c4979410d949cd29514b428a30462a9e2d5670a2a5e58ca3a722a20492fa9786d085694b5897a5ab48b6922254c0852a8a3345b8b393757c4b4d312d362c48b49654c44bc66af65042cea7a521322bc528ab19a19a5ba4e8e89b85789b2b62ca5ba8a25c2eca716721c4e5810c958c4bd1f0bb54cc2853a6619aa089b8cd4744cd4718723ab68514af14a625294151b))))))),
(br 103
(br 132
(br 104
(br 133
(k 7 23 0x12313e5e93d0f65344f4bb13d2528f9832e644c658284bd0fe1ecb797319654c4d89f52431c122af854a7e44c23d1f2ec47c4d95a136a787b9961965284585690e2949197113e5ea629e93111e224b28a10ce554bb89f1760dc6c8cb29e20c4d91513f48c949562465b8638bd2c25251d1510bb4a448d4927a4852f)
(br 91
(k 7 19 0x23e48c4a4bb29a4c4ab8a50a13242ec5708a1526a85795a6142ed4911f13d51d6713d23e8e88da4209b2ec898a909b2b45787b1133242ac498bb12e31c5689195e26c3f98d24255d1d4dc2463d529222534529772ae4848e94928e4f4830931562a43f87b14a25c4d83b9061262a446caf0fe25c3b15d27a2a85eace152204b38850fe2bc8d8a55cc5c45947a864a52a28a8b364f51302a84dae65245ea8e48415d1d2cd2f)
(br 168
(k 9 29 0x579922624a489855a5e3e84892611b5849483d19222c8990204a30a5795a25e284b990a12623a5d9121214dd5911b23a4a4558b32e66a8352cc3c83e84220c4789710e184448590ea19c2149f0ab0c2224439aa44c46c9b0450aa624ae8850c224c8f8d0aea508488ba1a12f44295a166ac80e6499592965d97f4842c2508890e626c284b32e2354308970b2554638c795a94847d2325ea6848a3a23e5648e92f4f48d10312f46c27c97a2626246d3d2ca14253547050a6e8a8abab22a64543d8cb192174d88d51152cc21cad4a431c649472528e8fe08d1cc8a91d0ae354248d912f25c6387b11623c4f8649565742b5711554843e88f95928a51c46cc92ea58491864a5e0ea5989b13e2fe90855d2f2e2514ac89f47418e1748d2b4514d52442b48107310e658b092122463c8f945136364b28f518e3543e87b11a948e21222ea0fa9789092264847d4913e44c639472464fca2ae24f4215590897642144889f2ca32c0894511d1f58909082ada8649750be44c4b89b196154638390840931c5890b41746391a0725983888a065244ad0319761ecac86727e10ca385315a1364989f302594ab90323a2ccd51af0ca26cb6a521560c94dd210b60cea28ad2ae474244771573dc1dd1b12e10a2295e0bb5acba92f36e44cab94f19226c458af21ca9)
(br 175
(k 8 28 0xc088d8a962c32a6e5d9571ea4997709b31c4384d92211c4dd630aa23a4a4a58931752a42a51b18c55c4991b1532ecad0ad1c423653c7b9363988d9115cc4a4830b3843a52324489761228a91b0c61c4bba2615215221cad03a95a318548fa22c4785491220c3991b32c3648d87329a2446392f0ea47426d49093484ab91a25e81844cbb28e32cab8f518e262438458e6176318490bb1d441a461362a4898912462343988b093116ab8cb29415c14c5693e1764188b2362045087b03310a4797a1651949493711b0ca8989310648c5955709b0e448c1d90317a2943a87111c3dc7310e15caf)
(k 9 25 0x47497820a622e294863ace2ae6a95d242252594909550948e22b51f2ba4dc9e822942a28bc98d342354949210ad514ae847d3725eba88eae60ba658721224293f0388cb16655893324388410d61b43c9492ca2ac488ca2523e88d09131c2cc850498d26a88905b13e1221a5451161fc639550a2b5e2453116b4f49086aa521493551d2ec2144988b19243859d7910e2849e85998e214ab89f1965688d96708a94223a484911aa3d4448a94dc4bc9b86d44c4bc870a922a7b86c8c929425eb991d2525689091d55c9b5ec5dc0ed1b09b1131942a47106622c3a8431131245ecb309b24d3704e25233822d2912655c1393d2e620c8195359c252549ee0ca4b8730ae21caf17a15a0d25089313e4bcac8598bb10a24c508ea1762929eaf210ab288d9b20853d4d091d2361b52912e15a10ab38910da1846c88109f22c4b85f1425e8328ab890a8a46caf0af4c417579065122158c68aa12210898b42236a491d27a1a54f4aa94924246c9b9790aa63464b621b44686386515546c9495a0ca594850690baba8948818c26a827a4c4b340cb98bb0ad32c3e85695e1aaa4843a526a4392a43dc9e8c5a525944dc8da3a0a12ec6391a12f5ccb28c61521dcaf1371cc418c48d5149474909222ca6489091b444474b98ad2ae8a854c932964fcc79732ca2a4a39294c420c3683995e5d51326d6d)))))
(br 129
(br 105
(k 8 31 0x4994511a1dca395a15c3d88713123c2a47d0ea4e41cc830892365288b08d95e8985488f2424f85294e06f23c52966152484c51392ae28e2224f48927255d2f2623c827ca915a408569112b6524aa91311623c9c8b33543f8544bd22215caa931226cb9632b669cc385451b47c0387524a4b96710e3dcab84bcc51525388b05c48e8c52c65643e97a4b8a722621c3b8e627c2948d8a92b228a329660bd1243799f14e21c9c84f8caa382a47b96629c4f87520444ca382cd4746c4f8a723c24a5e9412ba564a695b2924e43a9112aa44c4588f3549108d12128e3148911e2cccd)
(br 98
(k 8 23 0xbb9228d8a52e2224548a113d27457d574fcac82bc528bd22a53cac96927a9fa222463284e93d1421fcbd95552447cc7153474a389189709d29caf94711b67c51d7b2ce246ab8244b30f66386396744d390928694e43a88d0f247c2991523a604328510e2444b09231061f4599aa0c91dc9d0c651c9c86b13e15c1dd530af25c494f70498ce539222365e84e93909d29489097122324a107b07b51c6586e19154c4e9131fc29439aae0da244328a513e5c49288d9711fca90a89526aa5e0f753d21)
(br 84
(k 9 25 0x2752324244c1b52512146c4949e97a20424c5049d10227ca391d1470fe8d95a24217ac391e07d324a7494651223243256730e2467b95e1262d8658fe192ab8328ab2ea5989290213e51c8f02e8c946c4090e12211e9293107d194c68812f42bc51c57a362cc6489f196568428568fe4e85798b2369c85c490a5e44c4788d2c6554a09472924749f99aa8811248aa255c3b87f2aa5244f88b0f62ac9c9aa14157c6a89f2ae4c491859a4a6149e8ad226638244850451c415151cb32e232859902039514c911b04893d14e21d4505eaa22bcd39872261a51b1424984891e242668a8996568ba93131c4f4484abaa232c4b87b95e0fa639852acce850424c6918e5fcad0a132411e56a2658caa8aba7e52411ec69222928e8c20c2544d5027db14bc8d8a38c22a28e8d55956d07712222c244d0834a7220897859041325750c70d5104ac95723e595850414942ac9f05399227c6509c88244d3d0ab8c762cba88f196568a0864a8a2f463abe11f32ea291324a12225d1b13a5788d848a7a272a29a113d5051d04283919457cc711e46c545252b25fc5451d48589091064ace55c9312351c274871234e48e82f4931928d86049329c29c9f03f93a29c8d996093324334ad2ee58c3dcaf13e44d5312f13e0cc2f87d0ad29c4893d0872f4630a38811ee59c932c655c3f88d14729c6b1470be0dc449230b311c578cb24255cab0b335453c5591f0d657c5388731d7b)
(k 8 26 0x24c2843f91b12e354388a711e14248c2e95f31c5b48103295a1ccaf093294b285093a3348d0aaa726484e47f1e4484468c62be19a8f9b24c40fe1562041f5472cc31cbd27e17a4f87a8e225ca108d166bb82f93929c2f5130f512c27c730509563d48992f1fccb9870fa12353cc70c744cc58a72ee28a3884b2cc2283f8e66149d04e8a72de5dca795f0e66391318c18c509960811f4c28770c658cc591314e1cc4e99221c09131c598498e61e4ba91a04391a488e20ecc284b09d1422ac238bd0f24fc5383993e648439965682cc4e4a12344f8509926145e95e1566a8648568c92c65088b10e5042353f0ad54c39838a3623c4c4a488f1b26386314e2bc8e99aa88578399470d646c408972344988f1220fe508d50c62945385788d3344585695615489))))
(br 144
(br 145
(k 8 27 0x2da5e9111532c2aba7e61c55c1a55f0c742c7aa6227e2be8595729c5b86c93116e314ba8bd0af55ca69ee08753c4c5451ee314abab618a31c5b8c3b36a4855d310a93dc234a715753c628a78c92dc2dd1b1764fca4a5e292292a8a3a18a2e2598ab53c478850f2204bfa2255c668bf9423d4c095f0c524c544d914e2dc284a9062a9e2a4568a716e6494901b952314569962ec57ca88cb07211cc289317a334234ad08b2245b8c09492aa15a5d8912a429c6599213e6295e1533145e8a10cb5fc2bca919a0e6228488a91a4314a8a5e1312a4c9027d51314c095d2921a5850aa8a1192888ea1167ab161923145495f3022c2a48cb47537)
(br 105
(k 8 23 0x8d8932fa488a714a334628a917626d2f16d63c8e81127aa5e564bf95e6045153129a1ee1dcadaae444aa848854d692da569872fa1522445da8a574ac91115b5fc15aa2aae1570e6568790ea20c458b30a295a4897f19a44462aa22e22825fc9795a2e23891152c224458cd2a62bd4d1452522528d94d30e55ca5aaa2a62ec54ca94c51f14d236a482b4a998131e42c5b8af53c5d94d296444a4844a8a5fcd895511e296948cd2b2b08598c515e2ec5b8f72ce46d25)
(br 89
(k 7 19 0x17f0a12b45e81bd5929246856ae24741c95518d294668a489b0bb11d2145093f31232d51252494c28a78cb2b429eb695d604a90a123a2f4b70f71348f94f15556c7b96f2444456111152c555490921223c92517713e2353f0914bc5d49289b2c2a988f9064a46051d3141362942ca6e554bb92f0c647cb888319a2f4d9)
(k 9 30 0x2dc27c5ad8b09b2342f8b715f53d372ae15a8f85d8d22b6a587b0b713e6484dc9b12e09b2ec4b8a895a55ca914d52c2b44888d1765e85e8e619212262871152364a493e18a5c53f0d923e444a4a3609e29c9f9492ad2f16b0cd18a2a46487b4dc8f94b156aa81561d9495ec4dc9f11e8e84b91f63c2821a4a49452ae52c64abe29e5b88d23a66c559161261ec4dc7b9366cc26d9f4dc5d9492fe324ac9552d6534c79670ee5789ba3a2a2be89bade27c2bd6104dd412ae624932ce32455d1d2c22f9412de604b588eaaa57c6489b8d2222a89b52b2bd89f2ba524a594d31e59d4f2ee42c2a4488c50be2bc4f8488569523646529205f4dca59772ce5a4b095d29a16ea497626e1682acb391f2de4985d9614dc8d9920a55251d4bc14e9b8a90529025b8a899623e5e8558bb2aa85826d8b46c5245e90b23e15a658529922447a8ca14a2b4508c92aa5045b8a90ee5aca595929a47caf514204558a7a5e12c570bb1162ac4915b12f52c8da4a32e63b064c426c2045d82f47357cb58a89367a8c914f11a26cb5b020fe2356d1610c926c448ad17ad88ad98a1ee5481fcbfa6e1225ac98ae24746caae193062a88cd18a1eaad91d2aa584a78629ee6055915125e5e48ea921495454b02a58123a2d6326b093f116498649411ea529514dcd89592967543d5452aa9498f0a892615a32c1b4870be52421cbb0892bca90931cc3a8830a929e112a0949176ac8648c72a22a8568a92965ec284af14a1d47112518e4dcc547c2bca4ade0fe0c69f8ab13636465847c5325c26db70ab29ca68c798123a26caf8d924c4fd4b0891222b5450811cc5bd871874bc4954946c564564b096d4fc5fc5689b23a5497529a1421cd6f14b2aa948cb9962eaa2856aae52452d2542d53))))
(br 99
(br 159
(k 8 23 0x56c928508ad14e1b2454299360d65490b0a2a6ebb95b2ceaf8afae61522ed1b10b2ac494ad9661528f97656a4627c388a12da4f4ad86b0e62be458aba164c4bf96723e4382b56d17a4446489f53c2cc48c5386b0e2af8ae085a4649450ac63d4a793d16d2cc53d5114e2364d8488e65dd4912328e1668d94d28a504a993d2b645439839a621bb1ccb6a3e24685b160c0b165946c9112cc5290b13e1cc438970d62364da26048ada23e5091a1d46c840a824f447d292222746493924a0b35fcb59612924f49c9250732ac29838aae26c5ad5b2ce246a3aa25dc545312be4185e8590ca1f44385d0a61364f8a70ce1ac3c9130770a64e43289b20c26ce911f2925bc9487d28e29c4189d1611e4a895b2ca14c379661c41a45e8972a4c5)
(br 174
(k 8 30 0x29e314c49992845d97f2ee554b29972be614b9865136244a694927a165524a3a72031a9256cb09851669c8b9a9e19453cbd1394f454c40855a469291346c53c64a2a2466c89ca8225213e5084f90224648829aee44c524b3149062942918a91d2292488511b23485e9291ec544b09aa30262c629751aa3a4a6875272245530c91b2b88c08d9122a0892889b022c22dc5486548c714dc4dc2cc89a52b38545373d410e9c9373165dcc186b0f626ca093d22a51c41aae42c15226e3b8b70e63a4a69a7322444b290b6149487129e51446d472e62820e638854cc962434838a2219caa9454f426e5b8913d51f)
(k 9 28 0x8ea6e5dc0ee8e94f306599590b35ac8a99313d13d2cd1f13956c4f52514f57cab8af8b31cc51c8311f4c42cd730a88ee1cc538ab30e244a386535a15158c3f86958457cd505eaa2a789c98a28e4f853d5f47456498ada18a47ca8b0a918364a794127a5144196f22a4a4a10bb57cb982845495620d5723a24626e5497a1162945998a17a4c4595251875cc5cd7b137454544d916355c8ea8e2be2a29b9310b0a46a39772de53cac8d92820a14e5251414f54907724a524948d926c0a953ca096d29a544408bd2ca5089c9514a42ca1bce09a52a25ac629474e5493465544a4d907d2525dc6c94d49431250a7a02ea722f54f1394a46c951246495850771362b4d546c494f503898929220c5c48d2ea106558f50a92b59f17161417aa88cb9526156318556c1f4c291d2ead982b4a92eaa784384181b8c6489aa1492a4b1925262aa82eca90ca29c2a45287b1dc7a8831445c45495b3142f429cc519a2947347c5a42a4baa8a49491931272366545370b346c53d871295bc5144189f62c6284a54f26c4c57744d53151163524cb98523a454b79612ae51455d3d153504bb89b226858a981ccbd8f509b445630ad8e6c98432262a68a96b4dc28e94b3e2a6545872de5a4a685dd375144dd4912928e494b298f22a9c82f46487f2ca8e89b226c19730a396b0fa1cc5389129a614629490ca8f90612250460d111425ccad8834f4568c92a6948c513e61cc19732d258cb79892c22447498b2ea534a491123a4f4a3a9e55caf8a991342d67)))
(br 94
(br 174
(k 8 23 0x28a4f4b08a480ac49152a28afb1a15cba8b315e5d8a29061375c4a0a5e5854511a314a794927a46cb19d20a910aa38449aa58451d8d0b21cc578da4943a5690a124a0b728462ac2648a288b15e194399751aa214369712d22529192527c2044188912e2a4398af55c294a091f29e4f49b96d12651c5989715e27cd905052f16c508baa8e58cb888f91b3a46a9255442dc538af2c61546495111e25e4f84927e36450a2228e4dca99511aa5ccb8961031a5e4dc9f88b12620c2ec7321644862a2a12f0e61243491115e4490b48c2043491a27a3243489f2c62c6928a89255c447d1512548c888348d952477042952284b696112f08748d0b27a2bc8d857a2a2cc2e29791b34d4524412220450a5e4dc245252464fcf5)
(br 169
(k 8 24 0x2de568e91aa0ca4987b12e22c3e84993e23c2445108f3642246c94e093244810931470af0e449aa21bc298a70d2102369662461bc47881284ad5445b2922eca0845a6228ac68c59021ec2b4d512e4dc2bc6d0650d2294438a131a4f8508890b24dca898914e2b44ba3e49450492a3a24a1aa5cd2f2464dc988810d56349103690e4949189719622c2f8a294e3dc9b91e1761451ec8f06d58c29c1890252c0c45b093102bd83198d15e328479961b84091d0b223c6a87b10e24448c6ab6eab9520a15ec3246123a0daa0855c570f60922b21e4b31cc25c4f9aa4898a13e0c24388d11e10e2e84794227a7b8a7a4614aab89e84747d294970a50bb10e4190212e1ec25c9f23a494918f70f724427c872a4474629aa1221224191f0bb35423ca92b40e6648ad28253a1602ba624f44bc489124a51f1ee1dc438bb2c20494a421c57a5e8d8b30912a263cb89592525051d12942c4a49f22a2e215298929494d3)
(k 9 22 0x44451d1b0428a95145ac5295b14e2cc50a5e1b4a78b98f551c4bc8348c4f4a786d06751d1f11b23e58c40ad2494116a3aae141051544890da494505694744bc8f847a8e4dc4f9252ae13d5051d3a42164dc8f166166918d308f1a62cc92a3623646897869a7a4dcb192311a3985490226e24a548af184694b897506a42c57a2a28e1669b98a22226e4bc929312a44684dc6331427cb592e1cc8a8833547a92221622a4f96336424a4f8650e66246a80ee48abe5695711e2144b8a08932bc748489b229c24c7b97632898922494168a124628a2ec8f0535fc24d4706d122408a89251221a43e86b06631816d2322c22c918ad1020dc4892558c21c204910caab95210a48ca79570da24c5392515a64848848926524a39412e6494ab9691aa44cbf96331427c24c8d08d354408a51421aa8985711e4c48302a48725e4c447852906504b4821d1359cbb2ae1ac58c970aba464585ac971922c65d9314a453a1612f2b2488a728e1946a88f2ca122409290c550488931091284b48d92cd3f)))
(br 89
(k 9 29 0x23e2949b92250436a6e2b43da6e8f92f0fa594a901b9223c94f08f4c42444dca92042a4270a712227c418272844dc508ad15c4dd6705712408f2a4528ad29e48a8a14e4dc7a88e23e284368cb14723e548c52ce5ccb299f28a38862ad20658da5445db025d44192f24a474b391b0e6314c79732ca3f85788d89131e239360fe1424d8a53643d42393915e604b187113e26ca79651aa33456857952698a085151f28228453a7a29e989391674bc2fa978fe26c27c44d6761c5cce90a948c544d91630b89223557b1361223495b12f1243f8ad93e2042bce930e12f26cd915132d3709134c770a926e594c79551b22da9195b262314699ee0652bc15e2e6a28cc8c7a82369521241dce91372445382a58b51c302c59eebd85085685d9423dc7a8674a4aa84993e2521c84d8af45462c4bc6d244748578a95943a8d519ab684a53736414e509060812845711b5a40ee59caf31e604b28592ba204538f728e3d4888a38a71ee1dca10ad0e25745715d124284830a91364e83dc9b12229cd90ad5a46a8cd5442445cca928e63c1c4548671aa51c3c85347c51c4902491b22a494911263349796928e26c1243693a20c3e9291aa1151103e952b298a9f8b70a10425641c88da8204923491222274288b690213a6a9d51b2122284a28d913f28e1fc6c93127a4bc8f91d0a90fe3dd25144285b912513610a23e4e91b6c48113707f2851108134c2ecd5544b48a394a2a2364b791b26e26c8e8d333412454d6908a194494748b24e426d370fa2463c9510a208d8f627c528528b2704aa8d3244369411235b59f16d2a46a98a2721fc528f526e26cb70733162dcbf95b1ee67cb189b2ee59cb78b1a8e2a27a94f0d34f42951d11d50454cb295513e504bb96f29634c9f937136988475371654fc98a2a03ca5e66d371370ce8e8c594e5cc62d3f1372bc284b729e8d85b94f0e62744099d18a4dcc288d8d34451f12336416cd55ed49)
(k 9 30 0x315131aa23c2b8810964a46c8629263dca38a0a6e4544584589b95e9186294711c2445508318c988629360c926c4e88d2acb186c94942c216528889b24948a96d2a223c4884d84da2642ca11aa0a61024493a25e42d692ec24ca70bb2fe47caa93909346c5cc6706d10a64862a4a15e1513551f26e634988b3a5e488648c51765044e5672ee4dcac8bba3e89832436a26b188f829aa65dca790b2c64bd5715707719253c932be6046684895e1372bcab0a12be5da4608da4a4988126203124c4daa2126c096306611e14c8b11f2ac24c37098926b28494931b4544a098b25e6042d88b15647c8519a3182ac912c625e5d84bc5592223c2ad9f0bb16c4bd5704bd516a48f95729e1a5450a10fe5d41fd51594314a89aa918614bb48cb68d52fa63cb59453720e4b9aa22845cc692b253c2ec8154c4d8a8a7a0671532ed7b5042ec498b1a6e23c4b8a70631b45584313714c668cb091514578b196e176d193f09114e2dca793d2c6c985b5872a2b98a28912b651c4dca38fe122a7a468d84bd1f11f2ecbf88f0a54e4ab9632aa27cd30bb2462e297a1608b17642c6a93748ca989f12332c6989b4c457cab83faa210223c18d5f2444bcd319f46c4bd0b0ab2164bc69a7a928489a50bb214a88b71412a2558cd0b71b4314d513d5151d524a9049493057aa651c40a3612cc088faae0dc24c5b0931763dc8589f26c24da30651ac5c4c79412b2898328bb29e18d232c60da55c2d96324618c8f83095e6488f9250d2669521cc2b8579062acad)))))))
(br 122
(br 108
(k 9 29 0x2b29a89284cd254d4b59552ea504a2aa265cc48bbaf65c42a6564ab28e2c49289f40c2ec4cd251062c6639031269f8818b19375455f0b1a7eb084cd354e4a485242bd3f162584b58d11ee5c4aa9892964e4a2a6a235291352524fc9c8cb4bc31c7f09f04e4ab09f4a4a11024bc53949095274528cb4d42ec630fe3340fea496215681a4615925215e6894748c5dca512e32c478ab282544a588119a4cc494b12064bd43055a660a131c4897614a588af2924bc9b0afa46254be99928a12f2c6514f72f652c7f14e5bcbb93f12328a4fccb95914e62cbb94b0b14cc688c6266638252999232b292a8e53c4fcaaa3e23e4fd4109f92f1ee62cb096f3366345d95927223c1fd0312947c3e885494aa94f5445356d03a92f2b24e53517657c3494b27e584a098926cb30b1272838ac95129e47c59c2853527a5853f28a60cc72861fcbb2464bc27463a72272658870c74dc388970a12bc2729a92310a18e9988912e4dc4699a1660e29f9353124f4b598d2c24bc919a213f4d49b8bb1a247d7112f1674cd290a8ac64089f8c71232669aaaa1665882452f17725e24d3527e4f44389711a4cc9c8a50e250d0344c13f23c819750da1e43b893196214418895544e4a5097aaa2144a96616d2c45993610653822c3a95e40c4b87f26e508599390fe47cc70334b34e4590b11062243f85893624c2c4a510a0fe26c97966085544cb0579565044484d90aaa8588f60da5389b8558e211c3193f11e29c3f89719657d3905095e4684d8ab12a6393e14a1424d8930721cc658831122cc2385292a0954cc6304aa6e6880d4a50de4ccb107719c26a50c8d3669189b8fe21c2844a43287726660cab94b12a5282948b2c44ccc70a52bd070671534d51f2ed21)
(br 104
(k 8 23 0x2bc4d88d16e524aa8214468732ec5e8650e21362bc5b8972241e88e8ce089214388c716223c5092a1622a84dc9b0e22345985516e3a81623983892a1fc978f2514194c71664a49f1560af1365d8710ea1e42dc951112246d03c97a1d41c489555211424da662c4418552462cc46a424bc8991f0b14745584f97a1c4b89472c63484b8af156284b19472268183489b1ee4fcb488313e2acac8892942a2474b993f524a3935246204978bd1422943a98d04287f0ab13e3889b48489097aa2204c69662a2898a2a3e4882aa428550e64d4a887f31224c5d8790a52442ec5b9422ad212062f459)
(br 68
(k 7 35 0x12f524b79891564e551244459625d49c86512e24c9485d10657c2a95513e25e26c438974442548528a1423084a89b14a5586d0ee2e2818a70a12bc27c8d10232c6691d0bb2b42444697a1622b4714842869096e17a6989d)
(br 88
(k 9 30 0x3d84dc5bca18ca2b47908b0e22348f1560cb1e4814841c823c409291aa0f47928e2dcb312907925c579571165d49f9712c651c5d9410722a85a535099a224c4b32e255c4593a2424a8948551422543e88e8e25d4409570bb5e4a0859079524bd02b439a521d448a42136a48a4aea242a5839ad212e9987d0909161d86511e354244811212541c89d1842cc2cc4691d24a2ac388650c22f41e4ad10723eb485dafe2041e4554844e82cc9a8b729a1e92a2485845691d2c6948b70ad5acad9570a18bb23a9495b3065ccb19572668394b28e24297856a4635450cbd1e43e8750aa5944a9712b653c599632aa55ca592f6242a24d4919332ae58c7923a52ca38d55e44854129a24298899922494485491215d4f7057a421843a88d2c62924849131a5c45694727e47c8994140c16650c49488a6a485493340c222c5588711e5ac3a86f17a254bb2e24744089f8792b42a8cd2c651c26d110e2274690cd092a9226e3f92f161554b48a1a6a1c4669714842663c93a2dd5d)
(k 9 34 0x794a56d2f22987f16e2f4ad957296254a293528205714e1fc26cb317a25c5b84298e9481112a1234a4810c71257f063936294634b31262525d8af2b42dc4689b09b17c578478aa3a84d8c70e418e28245a5230813e8899d3120da5688f12e31c41a520e571484b19471225081b42cc9b11a5d42a8910720f25284d06389128229c4a942308bd0e29088890234cb194710a3483894124ab489285ea7e1a4918a55242f29184fa6e47c8992529a504b89632aa51c355692ca4f49794904fa2229aa4850a821c44448135218ea39632aa9985d9ee5155d04cd493123dca296648c5397915a242ac8af16e234aa99a0c71e50323a1a64d426c9a85d8af27e2be2487512a31a1d53725e2b4818949432ac4ccc74844bc9d13f54450cb7284244d50909426689b8b598e8982864d4438ae26a558b711e5949e8d519a274819425252323a9c827c4cc792e22452125e5247b903246292668ba89fa224bc81a72072a296923a4a531)))))
(br 102
(br 108
(br 99
(k 8 24 0x57c2448da662ac4949a9929c90d2a453a364049b0ab272434539634fc4cd1113540c40c99a4213329e5594211a284999032944043a8379569b89c8d624a3989290d2e656cb091513a1f4b1a1622c1c43c9390fe2a43a8690b618c4686510e1cc3ea461252745384da2a4843f8770d215653c8d08d57c8303291a0ec3597308214c4b8632025445490b14a21c4787714e8f83fa260f613926c7120656c7546c8995123e48c3284447b2821641ec672de4e8a48fa29c0f6409520f62e82449b214152a09232661cc428549221e4a51212463f83c87120226d6507f1521c48089b22a29c450830451fc388531514045489b0ab244a103b8e21cc8088b14e284298a50fe1948f8ae0e22041dd012d2574b096d2b24cc8f88b10a4448a875071484a68831a4b313904e47b54cb591f2b248ca92161d507)
(k 9 27 0x1d48b22a47cbb8732065b48f1368d89b1561cc858a525e4542954f2224d44592248c40d1314229c5795928a152808670a9112498558930e64cc919532aa86842cab0f611c3f84920e25e4d8870d2194398630ea29c2ac9d0f22224888f10a2a640cb11492e64843388708b48c1eca70cb9422952f13f1263b846d532be29caca0e09d0ca1251b27e4bc525890e25649b2160ee21d1f09ba8a8988f9132b25444e9210c29a84e535226194bb9031375640b2588ab1225dc8685d26a18497a92485252a4449922a24852525e4d4389230e640ca69152c26486442e91e4888d10a2742ac670450fa484930a9434808494370ab0aa42c670ee41c4385491e4542b845962214a09421224b84d94a2248109b0a12bc8591122a47c2ad2106315c3dc850d2224a088d0234af10e24c4b88f0fe9084728226c3194a44c83044c412429791f2b658c92899854d6711b4d52f2b252457cb3a4a15124499a7e4548692106947c2448d897a722ca4790d1d4770aca9e1b9230a90b190327e8d853d2f48c479592ee29e8f92522a3388f891abeb980bd4f4d428a8d93626a1945951c1423b88f93a0f6238a507f5043490625e16d46c77091584889150a547c29a02162081524208329252a42e92f0d2488a12f225eb08af84e08b4e4908fe0ee2a84d93514c24c3289106e2847112f22a444a49210a94d4a386516444ca08a2a5e4448a91f09b6144847f4053708faaa0488eea893515114c1fc3d07112c32a6e20c26ea8a0219c571251835cc1ed611371fc4949b145194b6865d6311b2a4a287f15e20d4112505f4d45489b15e4e52f0b1a728088d8b6a5e56ca4883202bb89793953c2c69a9450ae1a4a994f2064dc3f84b27e4cc41a1a246ac9ee0b11263b86529cb3))
(br 128
(k 9 26 0x8d94726221ca494f31e2c51f2722bcb5a7e50c51513145156234abaee2920929cabe1ec28a2ee56a3e55c3f8ab2de4dca18b750453c8999f28e634b487f2ae54d7105151b24c9c8492ae2b4bb93115650c89a5e1632d655cb793928657d3f59c2a22ea3a2364e49b9ee2a611d524a298d46c8896d2b65645248aa622eecb8ad12f11b4748895122a51cac9315cc5251f17530a2b4b989b14946c9788da722361b453951444515694fc2224dd3f2728982b5372964e497949222b38a29373662bcc49672ee5a4a99132c65e48e959584b30c18b0a8a504a69812ee5b4cfa92324a59592d255c8882cd452c253c649112729f87f5741564d8504a498a8f8b70332a45249f95346c0a73153f292514ab87f2be2b8509110a3a92599570e64fc898834e44c48aaee06326ea48f61634fd67085474c709c9522943f8c72b258ca398f26e604ab8548c93dc408a12ba544a48508b29491472c69c8c0a3a5cc558b7192bd8324a92721525b89799d272a4897ac2a289c9490c663a362be594a091d11d295311492624745b90a09b2cc638c910a564b486316e18a408d30fe88a1a16150c3d94f0aa1dc2d649b0654c4748b50c54845abe2863996b1594fc2bd771434bc3b88e8a7a92a9a6e18c2ac57906152638ac8aca922dca691d0aa2bcb696618125e9b95328652422d4529a9c8868ab0fe21c3d8530c61cc419432b6338548ad31252cbb96d08120cd99532864745794d2b2a885843788911631cbf95f18b60c67d532b6a48c0a7e15ebb897a7214954ca89773422dcd99ab53c61ca9a868d85248b2a24bc568a9aae9885791d2bec789f94f34c15a24c65cc51922ad53062aa6a68acb0616e11253ca915e4c4bb8871061cd2f08331c1745689b92f614189912cd1f48422c53cb19311062c28688f9a69f9830a150cb2854a8244c5952f2e64750b)
(br 100
(k 9 32 0x919450e615c3d92f2ca5a4a783894326a4bcba93921a1229289b0e620d3f0a90c62485b1231fc4d54b20e1368683ba7e245250e621a578a4b021529c84d90d58cac94511253c5694d1594d44350714947c4e52f4cc4cd0b04495e0914dc928b72a44e5512ee5848fa260891222c53947423c8693f26a1cca290b1027b82ac3884383ea6644c44c5b2843189c88f2c44344915124c0ba5089314a488a4a7e548a89020635256110747d1b10a03b96e4e93f24623ca391b15628511149152244588da4540f655c2295227220c4fca9a6618ca487307e55855a461422d8a51350fe44457137474272548d22924290b22611646c48c852164748a96e13a15221c8589c98120ca110a5689a8a729244c3491d10e2dc5491147cc712523e44c8e91b21a1f4368851225146393504891d0ae4d46307d2c42c84294a0fe2a83195a2843dc712ae1534d4c70da5584990e22a46cb69131263d81c453a6a154328770b650c3f9161312aca89250fe14d591120e2578409731561562844ea9e13a5688fab2474898a7a360f6284c713f614a90631621b4594c70712bd1109995eafa0605090223cab08322c8d84790a2168683394a1063184293621c10442c65136538818ee136294af09b15e448578b11025b83b87f26e55c9f90b0b126c448b714e2bc4195a1565442148b1572b453d1f29244421d032362163487b16e63850811659d51285893420841a93315a24c588588ca2944746d0d2322929392a521)
(k 9 25 0x7908f2a44389711509d40c2a63ba4a302a6922122b0859a7208f12281925272a38489360a740c750a92bc508bc95a0ce1662c8c0ae20e4309512f263c5782b912166a491f09140c4783d8c088db3a0a8a1a628e24e49ba3a089104a086d04223549103124314a124c4b859a7221c4d82f0891c49993711654caf09c98a4891f11b49440c3298123e12446c6116e568224ad2a215a4891e2a2244ab2a4152568509664544289111242c690ea2d22a41ec45923474116578734e45584d9512461cca69610ea988b30a516e41c8a95b2664fcb585291d22a54457a9e48c2590352422ca114f47cb68ad2c42a45a4499512b222a5095a1d42b4509125244288320521028e3484fc9998a34c58d1b07d26d4907f27eae8525715649103fa92508aca4259979045490a6e5642c497a7e594ae8671560e2a88d314f51c5396641d3908d9392cca39371391d53503396614cc487710e2925398d04e922595711352ac2c443af2122aca062bc116275392dc13a2ac670ee13abb8488f215cab88712e29cb784e95e23c8389b16e4189c8592ca5743c95931a544314a72422ac3f89b435110b884d2f240d5923e21c4d94926a42c20cc506903498a26cbb94a114a887b0692821d43d89d0710d21fc9195919c2ee528a115626d9b0590d240966156b281a4919224d4a74445b85591b0d22629c9570aa47ca909b15a4e55511b4741ec349651e4c7))))
(br 137
(br 138
(k 9 27 0x2a2b2aa648cbb9ab31e504b88b896e60420cd94a44889527a12e99899aba5648182551d4e43243449b1b2638b39452667488ea0207f4a424473139544284811296acbb8288af15a245872ea0fe478d32060b12bc508bd1666c8244c912e5dcb99412f24e85b8671662347497313a63a6a2ee06c95ea99610c624d350b140c2069ca3626a858325312f4255230418d94d4d109501b49b3645ea6a48c8d86ca7262c4b89d13519266c918630e61364290b1a2568c531c3242ee50575565330a12ca234b31592021a2b0939159505674fc54c4fca99292aa3545854531e5956723a122988345290ae2c42cce917a998948bd46c12a68a862ce8193d0989353242f4a11d230ec787f0bd634b48a1864a9eb289aae6142254d906897a8e857a7a2a68d89aa064389993511a50c4e95527a4c4a09591354042bcbd1d25b81a25ba523a44f8b32b291abe2d2564648af13a31c5b94f0b4aa65951b153514348aca8248c99857871166214589b209517648d531264cca789d08d2b431cb73a51f059a6a29e1b29a9d22b49c92909f95e364c9048a6a26a6c9776e4364a095115a4fc8117711a3649c86ca46b288094123a4a49c9552cab3840535196ae81b29aa7e1b24d9872864e46284a4b31fc65951026a4f95523a25d292c42b4e91222ca6484a9b2bdaa60d91d29aa3e2dc12e5889318a5e4578c92a22845b97a2824043785911e25cc489f2da2dca89310a13a4348950e61b2214c91aa4a46291f13a2f4c70369295ec4a533133324594c71315143250114547c31c7d0bd2026c82bcd9244604488850d2142b58ad2a22dd4134537)
(br 156
(k 9 27 0x404588d92e25f413d6523a4a4889512461d24353535e34c4d47b196153494809312fa56427d4f2460da3588306f29e5987306ca7e5289489113f3a49995a15207e6caca13f26c9a89f2668885498a638a78cb0b331d030cb1222bc7489f9b240cb292e15e2a6314818830e63248889131c698a9a6ab58515411a60f29a96e091166474c49c535e152cc9732ca5acc75bc31c8e93560c01dd35196a99ab4a44a99b31e3a48e95d1aa23ac18589532cc20c6c98e2d680899a222526993f53c2c48e92213347488a064956710d151252594809732bc2ba36597136584222818d32c24054f26656cb79452521963643b95b434970952e640cc90972b41dc0932bd972b6314974fc4fc8693e1220ee5497629e112548aa8a9434d90bb404772b6072b78ad1623146995113554c1ec4710d25c1528098d18a27c575332de53c4495132c2a480a7e5945443f88d3122b4698648e681886a220e62a21225d89f95240c770a52242c4d31513143649b09d2b4871aa1b294ace21a0f2bd9312d6594db886931274b703b86c99d2f62c48189f18a34c2593a3545b911252b38b38cb2b615c4895a4f4989669786386390d30aa88639922946a45095133a234499522c4534a0848ad6252a99590b128230a94aa21d2665236040f23a44686c952252474c754d6512909154cb398a1411b25450d44431c2b248cb32ce5bc869b24ccd5aba2d6222b395d2465b8c1a862461666c8970e62465791113d3144d9412369f85793d0a65844487315a25c584868af54454c6d13e4cca294332d37)
(br 129
(k 7 18 0x1a25142a8a10f24cc3f8d313a31c0af0652a54512e31c244b30ad2f4d111e30e4e89f0b318ebb8324a92c5512ba049aa220458d593442b48511f31c4e89f2aaa084f89d2c6554348c915e4c452a2204192e5e93528224c548ee282a288f12f1fc138488952fe58c4192511c1b8aa8ae4f4624b292531cb319616658897935324d9)
(br 141
(k 9 23 0x569370d12444397716e1226385923a5e4928b106885d98e2dcb8a8a6484b87f136204b488718e8881366396f0fa50c498970c754ce91922dc4493a0b1282274688811662f42e8cb5453509f93a13a748c91622f4a193d15a3448091d1e42ec638970d118e2cc9a8b72bea2a5213a8682b4b717763c5b868a525d9871dc58d532fe0cb3449710e2ba4d4bd0bb0a52528f98e26a5053f0d10932dc4384898e3385d85da6a9282ecd096b5046384dd511765045294518a9a8b885da3e929d213621c9b89116e5886392927a53c9b95115aaa8a88bd2ea5bc9b9811625a4748c7474544254b711e26a439922a616e978a2a6e57ca1852a7e23ec089fa7a1661669f942252c7831c5ba3eb984fd372bc6586895111e214c79652d231d1d4042825cd452b631c4055d2865bca8868a664d46a925434a90a50be2844688707310e9a82c4bd0a9aee5485288e65c2a49b1421fc5997611f4d4c904d9355dc648ea222868549a227a4441dc9b08e15c6594b28a3243f94f28615286a0226a498af0aa9222f44d4bb1352942cccb049a6a4bcaf14158c444b105da6a5485d93f15e14b2ecb334418c5995511a2e2bd89f95259450a021526484e8c912f4d50d4dc1664d4a190d5dc6589d0fe2bc498c919c0ee488bb0d61a43e8809362a254ca293d11a4dd6511f21c4d50d08d1fc50494a9e15247cbd31cd9)
(br 159
(k 9 31 0x8683a4c914a405671012ce3487492e2a66384b8ad224998989654dc42c46a3e092a089bab22864dd2305e93128240474b020d11d2405811aa4191f0c61cc18c5089317a5685091226a5298f09311a225730e925e888b98a298e4d88fad226e11a2b871136578c511f2222f4b109f34c59c6053731a23c5292525e1343a8c52824043a51111f2c43a488aba2843148898e1a4b32441a6348494b78c7444348952c2204a09d24dc8f8ad28a4f44452326a2222cd311261512ec5950b18a26cc910b16f3a4a10af0c54448921a4e8262b2aa24d426d992823149295d09b3a41a24d95e2444c4544c927ac092314a282c78b28810de2949a8971222cd691372c44c46309147c5e86a8a98871651591f43b98e59c9b89109d294194af3a418e4d84326e648284c70ad50427d351122c46a98f27a4bc919a25d8544095454c4a089724a498a288731e698434c3aa24f43682ca97995336c388d1a6504599432bea296f17531c1029790d282b384891f326674a186915e9b859d452945058f0a2a6aaea0254859852a6a15e28211e4f43325e0ee2b9370771c4578a887526c49966488488d62ce31c499652461f4a188712e1a44d90b11a4184988f12e42c8688d18e2a45797a12f13a20492aa231c5296121a4444199219211e4889aa6e1ac9196215e15e8683b96615c4b88f0774dc1dcc71064f50117515124c9a8a51424cc198b3892a29412ee978a2afa126b795922226a8697f10d494c7821c86a4a604b882f2b250446aa64f44949a90d11a478a989a925222d998f2fa2bc2598747c54c4708f1331dc5790d4dc54c468ae1521224688324a0ee4091148c21c52975266055244b30a120c3e8cd98f26a4d98e1d226cb08b089b2945884da8214c5088309b4cc4d4a296123d0b2ecd9)
(k 8 22 0x4d4af8ad097434ae868aa25545fd351aa286929522ca638a88a12f416559caeabea2a5215d28a94ab228aba94d14526e4882e29499b344398d52ea5cc8689d4bc8f84892902bc9321a354b189b11f294a89a25485697a1a25898f18e18e515591454d44ea821795145155d3162745149a95d31c31d373a415f434a90a954531074aba2ee26e4e9222a2868d14445545d8479252ea3b98b1222fe5054514f5bc2ec5709d47c344948b12aa176a285d8b32f49ea6e28a28a4356717a64826d412524f45051131e2aaa788d12e0c69a88897f20c9290b31c1751a2a2ace13a6490d4bcd9))))))
(br 142
(br 138
(k 8 27 0x95484b107321c2c47113e1662dc8d89f1e4b28cb28e564498ad23e21463863a02058a46a49690ba51c998932b22b4b988515e544a082bcb34042ccc70b14c44c51f24463c10ea3a628189089b4a426c5891b2665944ccab8b125426ca71572b4b98a199609f2c453a061361fc818c715a5589092342c2c48d98a47c4ccb191b23e5b89089b2361143695e12a389921034e49b96130a5c4498b72b251446838a52114369671374042488518e3e81ccb12622b4ab9230e24e44f89310a40c439aa20e2c44b858a924a42444b95a24c1e4a70d32cc5b84895e28e54d411235c43243252140c6397a05d26c4a93641c918bd0c92ac9997514340c5250b2c20d21dcc712e47c910e217a598b70912bc3243249b2b44dc5698910e8086a84790e1c4b10c9164a080c23695e4841c45e962525290af1d40de9b9232a22dc2a86a8491665e90b0b24cc389751f4d1)
(br 144
(br 128
(k 8 32 0x792c2544ac88b50cab83dc57d4931a4987b4bc318ca674ac8524a91622b4ac85a2f6418571372ac47827d7b5dcd984fb3ec1824d451dc1dca48ab16e2c4d995953c4bd8b0b0a6e23caf9592ce5dc2186352c638b08b129a214b31833425bcbc9a73862dcd18732b25dcba9b30af58581029d432bccb1452964382a4368d12b253d4316615e7b88b3666052915715a31ce198136653c65a621493245250d1494dccf97728a38a53d3109b31a5f59d1c54a455581157564294cb366a9810aa995129a68d4933a2442cc3dd5332e62ce39a33866ccd5a5e126578a988b18e62cb798160c57d432ee8d8a996f14950d8f1a62924c50b)
(br 104
(k 9 21 0x3f83ca8651459ca89122dd590d4959544ce952312308b10b10fe2a45699215e3485883f992528a88b111603b2c428959154a08baa6e034568691750c24bc5e9672825283d28abc86742dc3241d5591dc4494355c2ad8d18146d3328a4d848c4790725ea190e18948c989b93425f4498c91362346545d524524554195b113652457c4996d28ac488390e548c90a52f4294b107123429e4dd8d584184ad4a40e25e44d88904d0ea225592529984da9221ca28da11664aae40c388a78fe4c4a08449572442c86911a2ae324c78b694a0c24891b282372a88bc95a5484dc56891312634a29412a481b0213e2b44489111a1445886929a3247912314f15e99ab22ae40c46c7f11a399290309122943d89f1662b4648470aa23c398b10d224422ca88c6234bd08d9430fed28b70730f4bb94f2824dcb095105b95e24c5986d2a653d455256f141296544568c93024c450ccb18e286948b705287955c489291564c4a18674cc29461c912f50b)
(br 100
(k 8 19 0x236948838948fe2a48730620e4bc3fade1529b883b3a1524a5811031312a49110316f294c093725217a3c98a16215221d5128a10e448a1a7252c8393709310e628a88c51cd570b114e5b82464587b15a5e98b16228a6596730252c32d2942c174369432a221c1a843a9a5849482a4bb06129450c949564288d96e2864c50b52442c42ca48bd50c548871a425e515512364dc21454a521a49b14f0c540c4d848aa232c2c84da6218ad4a662956f1e49493726624cc5092106489751772aca286915a1164d85590a05126e4d93e1162143488714e2443b9032ea1249c8ad2464cc9895215222c9187b0e660ca99030ee27c1c8470aa244418a71b4af)
(br 84
(k 9 31 0x34d3926253c9192f07723c248910ca214c387b11a2aca28b718e544588504910ac9362c4629ee10a4a4a5067477175bd28a0a51dc5bb0e23629424cf7246d88d32a2a489c8bb3164dca594f28a23c09b2ec308ab24653c4888524c69a920511dc4d85514a25c3d8ab124638a892918a598b762414f54c2c4b35245ec85b0e48c99826d895441b4d316c18e4d88b14934c918ab1262925884a4a52cc488d20c2266a88592fa4bc918b71120c2488b15d42dc7104927229e86957051549545230b716cc083ba161ec1dc859a6252348af95723c524b112931c870490e207123c3b8bb116224ba94a08f1c494836b62126628212924c46388521c28a979690ee31ca88c7a362dcac84894316e9b93103894a858696245397a0f712c5154f26250c4b891a0e5243384fb561eec387b916658528a78a794a29cb394b4bca287ba8250c6383dca50ca31cbe87b26250c5d4ab4cc2661945e8c7156214a51a44389885e90ea8a0608f2f4b792f35653cb38b733a40c2f46511b4dc2ecc73021a45152916632cad149032a8626ea98ac95329e99a5226ea58a19375c42b49514955c4a52f1bd4c407129241c97892948ad0b46857520648caa85d891141124368aa9292b45f4c2a722de428be8cb4cc2be9bb020922cd4b14329e051215492462946503b0925f4505495a40ec598ad1361790ec9c912baa361435d4249531295b4b3957262206b794912f2824c5895440471332ce4f881b020a6838e25241c85b8422ea328108d2126338ba0aa4a8110652f44e48d01287608912c552941b4ba8b32465044d84a92f184a897611a2243886d0d214a4a8ac936248388652150d032c81a861769b8a53022f291941194184a882128226d0d10346d450712a2614214ce810923524aa8cb09f4cc3d8a8a062345891210a2344587b30224c99a523024a49b2acaf)
(k 7 18 0x57829caf1e46f14a2cca08ab0a55a4a594d23681859936112be842ca52442bc2bd2328626c2bd3314327c599031a69c827c538ad0da25c999412d2bc8912f427c5e89b4a43dc22ca515e658a1897ade2463685da526f4a8a921232bcb7)))))
(br 84
(k 9 33 0xb99c524651c5b99d2f2144d09431222f51b2826242e6808afa5e624404a294aa48612ee53c83af61c454cbd129494998a493327ab890b23eb495916359c2be35549133312ce9592ca47cd11531411a299aea26e292688e923e2f4c29252b259cba85a5712b2524ba89154da52a6404979892668d86a9a22a6bf88da8642c839a12464dcb886895a252b391f1013a4ac9250a09a2bab3212f54c92868a52c682e29b90728e8d90b23e6249195924a5d44956760451c949331aa47c5b9672c418933aa48d146c5687117a634929592ce5d4589922825249292f3dc28299aae266214a4a6217b0855246296d3122aa9b8510e28d96331a604699330d1504858b2a6241c4c5571aa494949432465650d0d10b14c49295f31246c698c528648cc6a0607d03d244b49570b61241fc92a52a485531a2cca284c4c940c2aca98e2252568a194f15ab8897ace25e46cb896728a9983e98e1333dd0d0c95d454d4105d0af0c940cb395323e2442452f2e2505752921031743eb123123126492a0faa284f9752c42ae5788a21a4a48d0912b431c8734410e688f7236292949aa2924a4a79732862bcb390d1493444952f21621aab864a0e3dc324a39624d88d8122c4a36a4a02a884888d87b93723629c449071f4b12b22dc11e6587732432493050c6997b2c5492062b49e97918a46c690cb02493169549206224a5050cc9524539330c924c9b1030930e230234a362b45b90e1662ac388b72a24c4ab92305a5d4c693326e1240f264a06578838a559c192a4a8a26240c4c46911a638baa1a35454453d0d28a9489490d20e4dca38cb10d1bcac8b72e6244ab8c750539)
(k 8 37 0x40d310b13244a8d510308194d3124f4c92ac8d90710e2344b89f0ab23652420648c71624af3449286897a1766aaa20fe9c89c94a164568a7103314272a793d0ca2b48589b19246cb111b1a61c44e4c517a272b39452e226c85ad20d1544999660d154d7508d9a21344791f12e2541a49b1aa1d4598a514e2b45e8c5216638a29892364e4a4a8223e24c8d8af0d2a7251c8fa927485588f20e554b393d2664dc3882c8d30e257c85a6226cba9413dc91029d032ae47c3a96d18e34c85922234688d517a5046d1452064c413751498992639671514cc2f4f7166164568d50f22a6a090a17a9485244a8598d124545404634989590fa1d444903342644c08cb2ca5a4ba86d2924a4558b312a2f4b89412a24050d))))
(br 152
(br 87
(k 9 25 0x2a21a4ac94123e2a2a98ad29a254b89750d12c5252a21929999b2ea2acab8999624d4325371691e4ac96b056a52324a796b1062ccba87347c47c4a5692ea1543a87910615c4387325e68a7e0ab252a89ee06a4a954d3729e2c69a8b714e2f486a4619215a4e8f740c2661335fcba84525e8f9525ac5c55f11f2dc398f70a8897a3e648613422dd350a930e57c5b8f72965acc4a5226aa1899a1a34c4da8a2c65cc698b113e50d011452d61cc2a5352c263caf93716e50c4f89b2924a4978a8966748b99031574fca78b321a4053904993634d1109b1a21369a9391d22a23c96f2c21662921cc9b0b33442c2aba6a19274a6e31e5b82cc26d3f2a699a5226a26a599032ae2dc9d0e934d1508b27209515a2a65d9521c4808b10f6328649060a11c4549660e2254a49392022b4428691cc12a2c53707b13e54883302244498f714263c5993612313cbb87b1060ec3b96e1361cc688ab95215cb79231422a6a88bd96e535331350548ad0d2454a48ca344b09551424e54540c54ca788b0ae19c4b8489a22dc2a4950a929458875080a9e3884d88b27e454919434e43256109b0a91a24b8370ce3dc692ac29255c4a98f26c3dca8aa6152294a6a665842a4d10a940c5b92317a3250d056a8a4cc808b134d21)
(br 82
(k 9 29 0xb327e15299aa651c458952861528189f5a45e9991975bca296126e13f5a52f18e15714540ca92864dc5384598e184428b748c5149fa6a13f28ab49532464d50b081a464d4f716f0e631c791392064d49f9252846243a8ad2c2534a09750ae20c9a87313e57c7b8baa5e1fc4d943216688a28b1a664dc979871a61c43a8811ee4fc3c8a1272868858b12921e456a020c5942254438910c25d9331065fc2dc548cb4e4a49a10e61522dd4f149554328a7992192688c6842992514408d31221a41e5792b44f8c68a717a684458392aa08312655c818f72be48992184a4853a724d46989a2164d45b86593710e2dc388a7206a18398b326a53d531252a440c6514934c634a69021421168190b26647c6989f19232c328aa192689621771a22a41e48513e0f2a48b721634d331593dc2859725e6349b1573524d45b9b321626e524604b32842cc2dcad47c47d4f15725ea185699680a4211f116584979432929f92521a1e43f8c717f28a99937246948489571a640d11)
(br 77
(k 9 27 0xd12ca2cc4fc5acb30c91bca1a922922d8b5aae24c156a48a709e2929a8b331aa98634498fe6c44e93f4a42bea9975153154c7454929591254bc55ca91432ae62cb597b1a22cd690bb34c1292a53f43427e8a98d1595444fc0854954c508552aa5f55116e6acc6a5e1a258492916162d08a4aea1a2418abba6166e18b0b663dc5448a92f2c265c7b94f50c6998f4842844890d14e4bc928a9025484c78325511ee4f4e99c316e454a7947296ab890a86242d08b29115d4242a993f3a62a492943524418d34e42447b945079435730afa4254ca18d313a2429f890a1a31e50d490a997755c598d513e2a49eab25043249c94959457d730242398a154c8694f1aaab9653024e449549544292a889c98e43469a8e0b4981494a94a4a2894855d3f1215d44fd43324309690554e451d49159075324598a712e2dc948f216e4e8d3454292639432822c455ca8aa6162548933a416626e4f4bb1561849ca2a25c539752ae29224cd116e10c5c56d1150e23447917b5a46998f0a1435114cc2ca324589752929f8ab099a2a63c869b733e544b18a9aee484c713329cc38b71492a62854f14952c54525092a92594f70bb17f2e2514558a75245ba86242978869335cd0b)
(k 9 32 0x25e0ab29e51c63aa264892a6657cba854a864dc8082a46a8b147caf87513a18e16240c772023542593326e28aa7aa250c1dd2f4fc1350c72a45e94732499aa257ca18e948c20420d23584514599332c2534a387f25e34c8196928257ca19014f440c599a131a184af83da661cc4f84d0ea2f43f9433442fe5ad1f2925ccb095f1a213d47ca7aa24bc92a1605d8ee27cd4868a062ac9993d2b224a584a987110e50c698930ae2ec6a93f2eeb98b992f42c21ca15444e8354a95a4a79013dc0b32a48193d1dc808d327e50cb094f4e42f440d51344d499724a5844995711621c022a897a1043b9921a42549a9591021a4b087225c2ec5e8872064d4499424e4286509030c62544f8ea216538555512cc53c3b8bd23e29aa49620bd1a4498d11840bc7114934c254174ab11624cb89391a62cc5d430976204348a78552c4116a797a548589571062aca48a998e50d01484206908698b147c5088098e272505a127a27447c4952110aa8858a46151484bd054a4248cb98d527a49559054a3e748908548f71021cc3f9762f41fc793442a4908f71a68595a1621dc40cc71aa0fe689332862665d8a717a11e1fc9b862432a062549e8b111e5589ba661d25395f176648a994926a126389412d2564638bb1d22b20b14d4e947c4dcb314957c3f8bba66162808c61733dca7820ca11435253f2b23a50b1332864049c8a89d242cad4544d4a49732d252c9992f24640d11))))
(br 146
(k 0 0 0x0)
(br 87
(br 162
(br 138
(k 7 21 0xad15632453d392c21f4369412023a53513f5943d85115a1a4a109f2423643b88d89115c27c851261928182b9660b4364489a20ae568568e63889a815cbb0ab22c8391f4842ad0109546c399031265441691a0ba13e12a8d8e25041486911a524bd08b0ee5b827cc92825ac1c923091242688552062dc6c86892a1f4468ca1924e8d3)
(br 141
(k 9 31 0x44a52484930ae124468909965682b44d9523b8bb8a72cc529492c215a0f69489b0ad2cca121a1212064fc9311a1a4bd11624223e948a534441c55054c97926548484b328424c390f748c4d49ca06344295410a91265a4a1833266524238772462ccbd0d11a42848d2440932b4a92741dc2448d1390b309124ca72ee2ac249521662384693617a344d08a8a4626c469351d2434949211c4298733641715dc27eaaa424a4a093914e14abf89d10e4344d49c892549a62521211122149189d5ec5095a5b8a9a6a5542f93d2fa22c2b9611565ac358335dc11a6ca4619c484732860772a4d108d1a252c9a88e24c2348713f26c484d31332965ad071432429c89a907266524a597f25e57ca18874a4234f70d32dcbb0930d90a992914a2b4349ee498a11c4ae86d0894e47494921a1429083888e274338299372a4206548ad2c25383453f26c24c4591f14227453d733465aca59432c64ccb732413668850c4592625cbb853b065cca912f14e48860d9b2ee90897b460e6b18770f706f4dc3dc930ce1265396617b484b714f2be2d69f8b334d01)
(br 143
(k 7 20 0x1411220d22aca92ecd910614e4ccc91412b4a68488389662b8a08da1a2428a893a0bb2a65643d9522446488b106748648d12dc2f45491a0e22347307340427e549a60b32b4a78d12ce504808d34a42cc838568d10ce154c1871149244448d919220c5ed0119424cab0b32022b86496e26a398808258911012243d8ca15c419832aa1ccd34842ac1a4d115a077194c929a2429a8a68ae34c438a70e627503)
(k 9 36 0xab0ee14e4592910e15114e1a4ab93917a649223dc1c4570a12343250d0e61564d45989ba6611a94859a721a2398c904495654812a388831ccbd1872ae2aa9b85d8a76a4838549a2868a882e84921a5e4449071072eca92c2344948ca6c8a49291a23683881a4a908b4a4544f7344345590c2584488549420e2558570209424690d2142a43b88b2dd230a4a5e504aa94d1c4b094d15a32c2ed772e24d45588b2aa4e4aca862de4048303452f5ec529392a259ca09592aa524f714357c29229c5295f26a554458afa86565830761dcb097729a4e55716713e57ca49b30ee16c45a9e292364b30d962c14a6743b0f6564a693527250410c9b9b21b2599575ac166bd829259af69b87b3162922dc55ad655c570afa86554b897737216ca49c329e2ec1a214e50d01346bd8d90ee2ccaaa5e504c5a1a0d9234ab89b1a2398548d91921ccb7aa60bda861dc651065dcaa967272504a9880966a585e8c93421926c86caa629450d494a42aa2928095337226c5694f50c1925c4da9532b22ed435444dcb314122c3986ca5255d3f0365392e22ec4893750c3893519655cd194d31652ca081d8d90f655ca08775ad070931b24fc5dd0117752c648731064a5810950459b2468839521b2a78730d92f420d5502a5075e4286ba8a912a2cd6f1ee54cbb02b9425f4ad0892442145e4949760d4b099d2aa2447b94d1062b4d10539526485d9a90a9554c68c90a92b439aa22f62a246841ca78ad4dca910721c5386c9ee3244704293e2545e94f2aa2a44495715a1944184192233a688a8a1a2722186889f1cc7112f1164a4a78568d10d653c772dd2304bd9d2a45298134d2109f1a22b43497f1ee28464864a6a5642853907148ca59330e65949e93f40c364b98c921a59c9a94b2664dcb089106c8e21ec698972ce4f86ca0e3dc4a9032824e8e9))))
(br 144
(k 9 32 0x18a26c731a62344a8689561c426ca10d22cc1dc54c8199225459a721562da3249b2de116388bd11a6c82dca10ab224254d11661362ac6487b0e2284a88b327e6c90610a548ab2929b939112314d99532ce3dc8391f1520f69994312e21c4d83d90624c6990324420622c4b87b26e558b3041922324508570a94dc364364712ea5342c4649154e44d42f85eaaaa634c5b876122162558399b22a43693f08b16e15c4d84d8e631443992248508a91552546707113615c2b2548b126a2344195626e6485587b284324670490e620c7707b21c4cc17554d331cd670c9112284548c4956584a19032de52c9fa7234c9f0c90c91ccad09f03988954cc92225e468864a6a2a22e2919150ceb52998d11894d448c648c55242fe54af22cc5ba6e26a6c848d510d23dca18d32062cc2acb11a220c3255322a5a4545791b2b08648a8952568ca09f4dd010a902f06915c3c8b316d2c43985498a1524284594a224979411261432a4652a24f86589705a2dc31a658b32a44495a156aa82843492f126166b893e5546ca221522b45897a2fe314978ad23e48c5b9712aa2f4598730ca41827cab1a91a4979a2136124336b38871164e4a909f29426c730a90926282ac5515c15cb708b0f64cc8a9112c45b4d49334bcc909793e2b44195534c80a5227205d2cc5589b28650856aa22a2aa8aaa462f44583d86524c2e244949272888569293442b4b71110b3284750a4971244b10b314a14a588d112648c888d20d11d4d903d9422ee40cc515611c4d92327e4dc5b9921a622d0146c0d92fe298b89421cc8184709334c564771372cc9f0bd2542842498a2fe24c830999428885494a1515545e9a21065b8ab90308b166529810962a44f87b02f95222c3a8b724c3151112934d390a198a4dc4f9331a211c4dc7727e2ac1dc9b05298a4483a88911422c818ae1425b8314a5136978548d2648a18d34050d)
(k 9 27 0x3244dd1b11a34c4dcb315220c56826e979772444f8b12c62b4d15444fce90e62a240c918ad19250c5b9571524e94d2a6081afa266649a90e6a897f0f2564a9891ac29a8524d13dc2ac8da0223640c34c40ca91665ccc198f5442449d2de56424cb72ae1527b9632c254c9b8732864d54116727e2cc5095523e3dc8d8ad1712ba54cb385e9ee564a499f16d4cc9a8b3099a36a885eaaa6349b92313e54a5220626e8d8244a93dcb78d328626e998b72022a69f93511b4a4c69592ae9c95d2a4b896b2863a4b38951165d4b29612b2534ab94b26e5442b5232822469a91113e2369ca0e1331512829c8c92e2584419114a4222999691392c20f6ae98327e64888b2a2ba5285ba466349d08da721dc4f9931924fc398832c64449a95126e60d01088a465ed5709f2d268a1a26e13a8689792911f25e3897f2c261c9ba6a524a089b92f2344bd4313712224ca910e286445070598911269f848a0e918584a192f2823a4aa8974a49b08fa7eab89991f52c274f72021512222c45294326a94a725494904e5dca992908e14c3991114a48c2b84da7e18f544710751dc4e50d093404a185490e1528388d1231663388897a272434948a897a4fcc946cd904aaae2ac9c89d2522ae5e87d1d21a41a4acad21d25984f8a10ce3142dc8317a2142149d0d12542855913d1d41c4ad1435542a64fa722cc468d31d2998222b39434cd0304993e5442b91f11620c2de8888b40c3a4b32462ee8d89a97a26aa089a9493442cc8d093404910bd0b11a24049c8c92521dc26e2a9429a8b391f1770a620cab0ee55c8389aa6e3886885511c4dd97083126af91b0d10ee4d84a8ca0654d4b336515)))
(br 144
(k 9 25 0x2ec648ad0ad2245985994e112ae97916e124a08248ad0ce2466488913e508b681a50155cc69551122dcd108d9a2634dc88123e5e8734bb29221622c4f8d112618ca087f2245991f31a5b49a9221413062cc499372aa2446890a19212242d3f2f24a5012722dc9ab0214228664a0615a12647c3996130248ca49761c42ecbd20632c2f4b70893440fe5d88523e40c568bd0e618c4910210155c4fcaba164bc318d0a922ae688cb14340c8f8a990b2729a99230847cbb2f22446889f11b14352429ea490a4a5010b31c427c5d97a2ea4043391b32c8fa5e21c6396f2b65644bd5316e4dc9a9412166e4c69890712f4bc9236a427c46ca09762a68fa0e14960caba72272325032a42cc1762484390a4d4b88a1a9a2466390108561c20ca71892a461dbd27230e599161669790323e1b348ca194123e54c8392f20623c214b329e10a6884297a17a23c89059a6e2eca913726a26c8084da1614e978b312320c68941195750a71361dca484d8c953c48cab9012b6b0841a820bd194931a225e2024d9669f85b4b308d1894dcbb8cbaa64bcbb0c74e440c49a8229c47cbd46c2cc649352724044bc9b11a32c4b9ee06f3242e98b08e5544b8730c62a43289511e2342349b19620426cb301a4c90ca20453916418a18a92c2448498892ec689566c827c2497a1125d8b3136204d3)
(k 9 30 0x10116654a7e4cc9e89aa46584af87f1122dc5094312347cc48d25b42a48d0a95242b89f1062a62355f054ada8094d11f27e53cbf93720251c5c5414d457d612861fcd914911f365071412462b4af8691232f44f94310a1fce91891221b250c54aa62b4449033361c45ba721225049f87f2be50c5b9611011549c8549d2978564a497948c9a86120e27250c5489f1023449b96d26a41cd916e404bbb0e0910ca549611a22e2272bc86515a6443e8d10e29a88913950c7490132426a2cc6ca464fc50d6111a2a45b8712d241c365412746245688527a59cc595f2665aca190716e4e497a5226c2442445094929e17ab08a71362ac9e850a5250427d011632aab38b0a6a136569334fc5048f93a1d2658b709f13f5249a9292ea61c4e8ad11f2a45399227e58480a5e8582a51f34c2849a8c90c22146896d0e2234858ad1762dc34450a527b84a4d119250ca0857424ca39a2428951a444856a723a45249497a47c5b89d1a64d43a432ea390729ea08748e24f4124d129216e16e524b31762869b843a7e29263a0212618e4055310e648659494e417c5d8525012cc5e8c9244a905492215268a061734d48093d2c21662461994f4fc838a984d8549761996126a6383985498e1081661991f54c9f9352c2a485704d98e12a9a91a09b4bc8f93312648c398b0a6a4a4469a21352cca49962721cc4391f11a4fc9e9490774d5030a932417ca70c71634d431cbb05f14711ca91613245d5010c726c404572ac24c23ca90fa5e8748a117a5846890150cd946c2022a6624bb92326a34ca08979965498d13a8d93f17a272a396f1ee55c818a121641c9988313e5650d))))))))))
(br 91
(br 104
(br 102
(br 128
(k 8 26 0x204484a54dca49752ba5444dd991211448a8aca8a5a4409121f41643b8c12c216c4291a4442bc931492d25885753705b1021dc4188b26e2251b1ee49cb48f20f24449b0b494a564519472a2504358b31365944987d1024450d08d84d0ca49c2c962162c48448e21142e87510e5a4869450fa2144189211a5588898e23e454ad02e87624c4588d0908e217462541071514114ad165304650a308724c4695611a22c4993b322594858b631224249879302594ae8210fa51457a1a31ca9)
(k 9 31 0xa89212da58c5187f26a4c4ad9570ea3d49d8e5092204b291311b49cb49110ae5d51d10a1e4ab96528a5349d854849a365143e93b10aa89310e5524888434e51de4c859092157474448594dc20c5495a276224498ea564264564c111a58c7287710a4eca48a50922b42c902099474418ad2ac1521dc908ad14a155792b212c24859956214a496324e2247f111156b4a6642424cab88b146039204309271de4c4ae94951460ca08992ae3a8282979490961d4932ae9987292325e51c5688b2c419484889484242498a9292474a2849a6649cab155089484a38e508951422cab2c68da3e212166469331672668e98e03947d14915c525615942054123a07f4dc770c69264d83bc2489b4dc89055926419321770aa4087d2d23c823e40aaa50c9d8ef424156106409472654516718228aa48a0a221f51b08919448c276a091d2624253709923e5594516746c9095a1123d82243a8510f24c8711376245987d15a26c888812d25883391130e5c42987f0c221c3d8b30992ac5194931d1515b10a12628ea09594342b2544aa9312d23950d3022c5211332269d82a5412e256497899a621849d8b162c5649a94f2d244ca692f2624ed7d098932434a395928610a4ed41126b0848c6088525e44c939215850915713331d150a347c03b22c97a124844851f14a26c4c93309e49c418c72ad0b020d492661e4b9a3614a329692164ec8f88a91b0995243c9ca236514ad0991645eca91455648487a9152765248f8a94c4262a38e5434f7))
(br 122
(k 9 32 0x176095524b89350ea2a5230b395257c9d8b32864bc3f9852c220ca39411324d52714925224e57c0e2a287b8224369aab88aa28e17d4906d5a43e8a515e949351322a228a4185b14a2bd2f1515d4a90a49524d55d04497660860ac22c43aa36094ae24bcae952304919352c2264aca260bb5445fd292aa4bca39312e2564a493e4441521523f89b31a49d5128228c8f957474141224ac9760b21412ec97855224ab2c218247d1b1770ab0eaaaa520578ae5d93b14a4bc61025d29124b10bb0e2304ba95712f50c9892726e10e58824b1a176bf93b23e2aca914f352294cc9791764dc14ac688d0dab0931292504ac8b09562542e9233123051d09b84111a2849a9592221d42c97615215d2929e2ea58858a764bc8e89b2c24f85d92931d2104d87f12e2cc8894d23e6a8772345789313648c3a85d2221fc10e549121c44094d12a53cab8a51821b5712764bc14534c671452ecb495718e63ca185da621614bc6a9232ee1425da524ec93a8e14f4bcaa9311465948994d14548cab8b318e418978894f412f51cb28c72c69e8bb29a4ec5192322650c514d50bb49ca88835744dcb387b2ae48c9794f2765748f94d0a95558504a4469761fc498ae4bcab94f2622628f93b0751ed2102be549aa9494d2ca31cae8c127a4f8a193127659c908aa8a2ace1665e8a94a45d85da3e4f4f70a927646c979471214dc9e8a552509)
(br 87
(br 134
(k 8 19 0x265292f25649187d4745284988b2a4ae94502d12f23a49c126c78a12ba48ca91329493e08ab882a55f39424c549921292a2194429812d24c4224bd304ac899921514514c91ca0a648cae93511623aa88d312620c4bd1328a504a92ec09e2eca2a668d824c8902b9425d8ea2ee2242642247d2a4264c114a1d50114313e46cab84a48d926999591462e616cc995129646cab84989e28c3b19b11263cb98572362ed7702786627da30f623653d830419354cc8d94115f13d6712722cf7)
(br 85
(k 8 23 0x9792906d11d19f48c3d8a316f11515cc922450d0122c8d89184325e5d91d22cbf85f26268cae93525e26c8d94523e1c49b96b2464985149325224d214dcc09112e625291845aae504b293d23e58c0ed2706491f2ca5049e91251822c9346c2ec809cabd84988b0f648c8309091226e49a6603aa4658ca093111d4a4c790122c9097734628a1251f23616348cbb24e5ac9984e099a3a13624d2f06b154ac86f0922948912e2763d8870750218d6448972c647c118bb0de098330fa2de4596b2ee20d6704245d8990661ad434a4ab9110bb4543d82251d48c48d1f0bb10e26c3d94f246b982185358c474a316320cef)
(br 141
(k 8 25 0xae35e4981dd2322c23a49ace1bca783b89492606c0994f04e5ad1308b07c4b8509011ec1b42247d0f21d44c87112a2945086f12e1ac1dcaa9630f2324849131423d81317c22c918972d616c9992f0262382383dace12a3b8a512e6989b0c90b64180f66989e03a906114bb23e15c3d836e919352ce58ca084b23e1ec231ac4c85b18326c770bb0cc13cf70333061ee9187b22c15c418808f64f49a96b23e176458752128988091d0a14844d9622492f36e424d3af625ea296f1624d49b977296454938a28c112e19c9397747c574f702fa5e49cbb96b0ceb9849a421ec5d9a311d15a2844a8831dc49c9b8b10f647d63093106a187b84b0f626a49849913177515710334848f85b22c3b)
(br 148
(k 9 28 0x22a09f514979122f413e44982264528594898a51164d54531e524a90aea6625e89af628a2be8996126e5254b08aada4c450d232c263c8eaa228a1322b515296624b58f71ca304b092f17a295690bf92f3dd1f1670da22c3a8e510e1164c8a549c454568a29ca1dc4ec97a661524187d14a2f42a8c116c4544c88e9ca2c4308449161dc418bd14a5185d88504f90a24cc901a23a38858b1206d2c4a9061294224528ba0930a4288a52b4224c112f47d210a103689790a448bd324285890c91c40da449620a32144599d07a528589ca22a1151b5871464c89097f2863dc484a89892aa5049311327c4bc7b0ce1928a890a3a34c215090a12ec458389caa288489f22a212728711a61dc5d8a12b44244b858912112528a15c41b44b899142608ae0aa90a4f8b48c185348453d330765544c89b3244cd31226126ac84f9821824189dac61425d8c6a7a242a59014441ecbb2661dc2d85d12161c0d86b2c24f844a5e1763384295a1763685089b324268a288915c3082eca90e2294518994742ec99836a3a324a88992c453d1112747c2f45fc3d91d2249b85287a4bc8f8ad4244bc5290911d2247507514629491909132514999ca12327626d210c25a4899630891b42a5330ca5b4989450ef25c5085113247c729820ea152648991ca1ca5a4b12228082a47295d48c515490966cc3d90906354336e1ecaeb5e16f14cef4ec28d8f3261deb596707b53c4ed412964bc0ed1f08340450c60a6617f27d633dc49)
(k 9 26 0x2b2324368ad0f21f4095150b64841793d2eec189f09e4586748c1d91f20214560c9a89725e4ecb5a2617c2583243c9090ee1b45293d23e2ec89916298508f609f23a09968d772243792316250c224c19163948494607d1122648b0f24045185b1092b43383689e17c0ec7124c12a5c4a317612c218530ce25c49a6623e23a728b107710112f2c47294328c91a420f26091312e0be49890825a3e84af62925acbb8abb265ec9d9110f64f48f890a46282485331152c4ef09322a2548096314a1bc3bc7b13e1dc568569152ec12a90931214524e509326424ca18baa6644ca91792660cc6487d14693814d15163254254851ca12a5d88995252c8f9160ad152998a514625c444c91165ac9794b1cab884c8a91126085e95d112254228392e23942a51d3121124c4c496109a289412022944bc3243252f26a4749383929a1c452864952808a89a617a91828af229210a4c49a93b1de59c4f849324a68ad0e2294f7282908bc8a9304b484991d26424c3d872a464dca592730609cb1890a7634c24d6705f4cc474475773bc22c5193b1dc60a3e2025b45686d0452a42a54110124cce96114a1464c96b26248d130850c91430d64f8aa084b596106a1f45686d11d264608390ee3bd1551465)))))
(br 82
(k 9 25 0x8e82ea54a8a808ad10627c9190d07f42c268d310d3dc3dc3dd2924e4485714552422c0caba91d2247b88f9493324cc3ba522ac5246709248c5e8a108521a2846385727c434998f720c3dcad1a69084bc44899a3e624a0a8a48c508bd08921aa384295a21a93844a3a8d827c852422f4a48a49334ec31d1f574224868c70ce34c1c91d0852029489515646c3f8ea4444bc859431064ec9196f11628a7b8214f723e23e34c7f1062f5290bd0f60e4978d31062497110247c8ea52524ab89522448c2cd294dc13b27cab9452e65248f91218427cf728c14734c7f22650c9189b10623e4591d46c2b4418a32164745e9561ee28c9707f0771ecc70ab18e54a122021524048e8e25cc5d5492ae15c5694d2c2276ae84d2222844096209b4a46387f21a12f0410b3125292ea24e2b8991fc91a3e0ab265331451291569da022024249d842a522aca2ab210a0f63f94214f47d4528e26caf88331e58ca593324e14685a52252ac9811455cc5084589b1064851b2ae142869ee0fe46ca909093326e9d89516149c22c773025ccab8a12365884dd0928a20c474b12764044c8ab524e5)
(br 77
(k 9 23 0x991571aa448b38a12524bc574434bb09959c2845150d22430a4e16c1e4808992aa51c5592660822cc11461b43a93118e1e53b26a1651aa55c24d0d4cc9da3a1766483c842a1a0c12eca11624a422c638f72ea304449332625643c8934ec324ab484112484c1101214b48c91624a51b05119246c2eca11622044ca9209993d167564639572824ed130949aa31c9f2aa51c2ed31242608b1444514a29020fa138c587a15414d114a459561236222b8898a9210a46c5887512625c3388b2224a840824a52324498ad0e4106948812242d256941242444c095705a0ee5894912a368544812162548d8b126a19c8e9320499452e25743b9114ccbd9211429491b304304ab06497646c3250b085142a49111334ec4049887d23a3a8b3182264c7286404b88c13320dc9986d316604b4845a622848d8932043e92113b4447904fa7649c4181e53b3244091b08518298844a3a1923a8988154534ec154771265882d8da0f2569aa8a86086d2d24c49b88e89d9022c44b95917623a14c4195942d291311e4c08ab8c143410a86ae6202a2893890a1a5084c8c902655706b4ed3342ca286488d23a514bb0754c4c704ed292f627c3b9510c20f25d9152043388524c4742c53b5244c42651d2ac52493a3672814ca10949691065d88a8ea4092123a0f74ec6b0bb4dca48248754444a85084f90244897a3610a4a42053b236a284288112a22c6094f2ae4ec3a897a36234598ee24e4ec3d89da2624e4ed0b13b16c318b3182638a19561564744f8792924f416cbb16942c20557242498859432aa44c9b9272624548e9571294ec2ec8da9217b4a4f71111d44ec4995a12a1e4c935509)
(br 136
(k 6 26 0x47ca693b262524699151aa31c5188b10a4f4b888108310e4a8418c92f420c8907f27c4dc4f93127a32444aaa1494bc4c434d2f11a575472aa564a682da464848985723631c3bcae9554a49e976849011322c4998c1)
(br 67
(k 9 30 0x48c6485595a2544088912e5941dcb127a264a390113b0bd2ae248339122164c89d9a617a2a8a186b0fe2ecc918e1dd151151aa3c81747708a514468c726248c48cbb27a51c588ad132354a904c849a521843d8753945d8bd11a2c45684cae6126a584eca33542b52318e2ac3c8a947c85929176abab6146a286b0c612c7710a1d42a442992254568b3a8612a515230ce2ba5049a9692427b84d1232425e8459561ee5089a8f747c0ee908f225247d6304ecd32a42ec4491d1ee2344c87f28e2f45894628455829afe1521fc638ab14253ca38f717c4d51f09912ab38aeac60a6a1aa205490d262ab93d0ea264409291dc42ca120c1352ec354c923a1023c88b2025196718e2b4224951a60f24ca2a0ee152214bb3261572a4d309a20c3a8ab1421fc8f9ca93811694894aba5c49a96927a29e9d91f2ae1622b43f88912962551129264baa2a2da2ba6a95223a6989393b25e55c548ef4c4112a2ab211f2ba62d272fa55c454d527624d0112915f5154b02a9522145091d0ce4ec6489931c2ca0da4ca2a5644488a8aa31c9d94b5840ee404a91922650d0d50c7544ac86d2e252c9787f21a3ca26048cad47442926624bb8f717617a248e50ab0b2858550a21843c9492ca12e3e8770ab2842ac7b06318f192408b88b23bc728830f622c3887f28c3bc8d0d31261743a8bb0fe234519121ee2241192a09524c3d8a12a44f44f52728e4eca787f31c29e9795d28644c459592aa1ec2ce5e897b1e594b1913276324568116b88ad10a5e9612aa5756d4a459d5711f5341929da2a23ea485c4bb106454408c915a1d44aa621462a52735509)
(k 9 30 0x1151de434085310b25c44555725e4ec3a89aa963242a298a6622a8d826515404674b085921a1d480aba0852526395d112ac94d0264b4a024a4bf93b2b2b39631153bc9a880a1a1929884f88d3124c4ac8a106f11a5d8892a42646d1332c2b8a8a2021371124a4a92364ccb293b1023124a899099514598ee1d44984d1751a5124389590aa5e82ecbaa422ea24c4c91236812c2a8210ce2545589f07942c11624c9713e4497a1fc3a85d0e25d446c3c8d326515030a2a1e46386d28a52c3a88d1021c40f28a932132998c92b23549494d47c514858128392761e4988714cc24ccca522ec30847d292764dc8691b156548a884c89d926a48810e25d4b09710c22ec909314542765643092622c5d92126247c7509a72a3a0ee5d91513e3dcab93b0e21ec6986d11616c418428c224c2b92a1d44496123604992a1f8a32ac3dc971664a44a42869484614627824a26352a594d26e262a3828a9206d5842e9022924a51b1491134c4948b329e638226a893b15cd497528ea2828d490ea44d9923e10615672aae0231662483f8ae55c8f9ee0e51ac448b32361d4498f61272bab0824d6148c8d91f27628a144851614a43a975454a14a43086d24e4748d88123e23455833226214ab85b12a28427c7b16642c418d3055a16518448b21aa20c4f921226174429260f242cc90a308512a224b38572962f8490948be9b8810ab46c52411a4614693828c6123a52c49c9b89290842c91a623269794b2ce2ee48d731a626247d6324e1b88e89bafe2d8a291511649c8d885a96545132ecbd04a8ab1741fc711122924284485a3dca94245d41160f24ec999650421440c95d3124c49386128cd50e2254b483c9328a8499210aa4d4b195d2d249c4aa360e25484d142204b1))))))))
(br 144
(br 100
(br 145
(k 9 31 0x7f0584651562c49d9974749aaa253c157474a48890fe24d5132e2843a87b0932c423a7ba1253c8713b60c21cc511d46c2c55b26e4344ec17a3e8a910a30456a12948ab8bd4cc2529ba222e23144cd116545dc428fa1129d8a915a5649c96b2f6604849bf4a41ecab31213e5d862a3a137194a7a8a1764dd2f0931168d8428988c122c491431494a4146bba766249992f0ab4742ad550ab4c48d9ee2660fa22445a52474438492364bc3b8a11ca304549625784a88731c1dc47414353c890ee4f8870ea2847288317a5784f95a2ac1e5a30be5ec1122ac948b12bc888752b22842f99909225440b0a65c63a2a14f454b091b0ea2143bd331064345585794622a4cc9397725e53858a2231ccd0931430bd53cab8c72b64ccc08cd1f49a94942c2040ae2bc3292655d3702aaa88aa9b95b1855ec939732ae604539cb36e65ca314222a5e86b5513bc3b88ab4e1820b14dc9314e2b45098110a2f4a2ac228a4181e424c8914e1ec3e9931064249f09f2844ecef15a1266092717a948bd95609f4a50d23625e55c4192929215a5e8a142cd713b061d772b25ad49276605371a346c584518bb4744f83ba8a2a25584f98e0b0abea49452d665cb693326a4e460dbf13b50c224bd26e1d43f8a9302142224bb06614262927044493524999372765dcb59430924e451836942224548c12c52904a85753c508810922f631c9d8cd6745e844a3a2bec493932e2a25692708b15e3343c97760411231c45a52888a48812c515040ac25148d98d32e674b78ad4bceb)
(br 153
(k 8 25 0x1370ab26e2ec588a113e29aa497326cb78bd25247c88832886b5213e2aa448418fa04e4989b53c0ca4354f6040922b52f0a9304ab8449754e4a6a3a05353c53d7b2ce49d37129302778608932e2ac84f8c115a988bb89b2acaf1dea794d2b24743c9010921dc4bd7d2ae5cc318a48ab2be52cab95959c4a92726247c9295b4ec26c57a3613726c948ad13b1e42095b0ae69c8696f1ee46c8108915629c8d85789b434404a90a928c2ace53341822ec9c94f26c3a89f0852b4548bd2221fc668a123e63857859d5f18e2851b18144456d772922ce2bc5e99b30669cb789f31ea788888e2da53c8e9a72ce3b8448c71029d8979563022f5270a78772a29493b3bc2845e9294dceb)
(br 161
(k 9 26 0x2e60c2254668a92aa2c21952914e3144244f9ee0caa895b4bc59d5f2d625e26c5d8f742c13e9489312a5345848124a0be7b93952407d1362252f5cc249151061122b58f12f29242c7b97308a28440ac242825eb987614f4bc4489b2bcad9832aa454859560cd42c628a11ee5bc869291762168e9311d62bcef0af2924583dc9315eab8b083284595629c6696b1522044a84f9362c2428429612626149321a4e5490af65c5695b4dc0eb4746b985524bb8ef1ee53c5698f0b62c46311d1455245097b46c4bc29d8f34a2acc6a3a3045095928a2d2424304bb2b2cea521766284f9ee56c8a85788312a21c409152be214d709f126858cf88610e51847463d6d28a949592e64d4988bb0bb2bcaf8f710e4584a47d18c5843e90d2e653c7b8a793e1066b95749c3144a89f12f53c569733ac3dcaf94946cbd0c89265bca788b2ee63cc195b0f24bcb08ef01b51518c9f0813143bd511ee17a85835c3e8af24c5485bd1d08615a27cac96935c439451ee49c8b04293e29c978a91422bcef08e91653c9386b15229c5089b2ac23a13e57916bb8549d611227ca30850b0912614498ad10e61c4da3a49c9a8dda8a564b48f718c9c86286510222456c931422b4b14a53b)
(br 141
(k 7 24 0x5790925252cc78c9a9e654c088b15f15f202b388b0948a915e314bd53c53937474ad85459917a49457d29272758a29095cc759252224d49c98936667c4594b31e1e47b95b32a6044f60c19f59c3b1ee4349293926a4dc53ceb36607cc187908526c5cc650ae56c7b17318c930d75dcd18c7)
(br 99
(k 4 8 0x1271d47b13e52c26d0b27618cb987f)
(br 81
(k 9 36 0x35c758bd3661ec57a6e52c2bc572126cc8e88753c6b89b19a5349293135e664be94514e2ec2c4628a71766bd4b19355cb78578bda529b8c18cd56c7b8a787626e22458a22978bd92f0525511814053721212aa28888af4545d8f760c2da2a4ac90924ec185797a2b6c08a5afe9485e8c663d7700ed2f5ec4a889116558938f70809aead8cd43453c12477262434ad92719a55c4d81da6e18c57ad63065ac4bc770c68f8204a702a93e2048915212414ca112a13e4bd4508b26cb58948d728a26c9291f19a2249b8ee2ad3b13b23e13e2a4728bd12a978474d094929653d515dcaf8b11091d65d84f88b2ae4245e8a916218c9885f12a276539ee2be4bcc5136b98508890bda920d660d3b2b6444509d615f11d4dc892e649c628a135c26ec299724e5ccb08bb2963158906306549c3705d5374745f066102194450eb2be4442f9730952f4ab8ae394224f719911232e615510d729cba8c511d3dc72a5e2528491f0ab2be194b592f17a578224812c22ac4299a0404654dc95272394459361121e4668a94344a415c8b045b4e67424925204204f723e2a4b168c10a0f85899a4a426d0915627d0b)
(k 9 25 0x4495aa798337e6b43b83324a4e45d95b2f62b64ec4a8e52c431453d291491614ecab8cd0be1f492a6e07a29e5899b5ac810c515a12a58b121832c46b8eb0f62b860d2952c5ad1f03dd3b5145dae61ee5148fa1616b30663d3b2ac17a524d715e674e19b316d4444dd0913663c758475294ec5d97306e2124a42144da6e534b98c9a164943e90206e1829b8764f823ea29550f229e9497f1615d4b58669de535832225245852514f4e49891d20c18355ca49062f49b8cd2222bc4391d2e6868548a121a13e848cd07591d2143aca91821126b86ba1a1521025699a1121dc56865056a5259c3a82ba8a20c9d95e2a48687f14b33429e6699f15e15d6b17b1495149295b2762aab796719a2724ec57ad6424629d61ae1f4194af272152868891e5830a1089204328548f21de7b8610ea28a538859621caad94b18a47d7324c0870fe424668a91824ec35b2617c3384f3061de758668a649956089202102858750ee1248518a126578532e64d8424929571124e48685ea3a3dc8f82bd452124d4a5ae62e647c8721656c2bcb089b4c4930af49cbb4bc3222ac9317353c2d87b90a2f4405452222769497b0b126e57ca298908aa58210661d64f8490ae47c8687b24e5dc63)))))))
(br 96
(br 122
(k 6 16 0x4bc4bc53d1d2868d959272af92f2362a4b78812125654504fa8a2ec9c8cd29e9188ea762aa58827d095842a2224bb4dc12ea292515252c9892f08125e3a8a112a194589372768f8c7)
(br 117
(k 8 24 0xb593312327cb38585431022cc1dc9353ca18a1a0239aad8bea124e4aca525141528088b17a3bc4095623a1de0aaa229e544988ab26e918559252729989c98e9d82c49b90153c7797b10118aa191b24e2764288094218a404af09db063b89da46262475511294cdb91292d6aa8475612ec5dc5db2e26c276a18549563bcbb95f14328440820455a5e4c4af8a72f44bcb38bb2d6535930d714c1dca7853136252318ef19a4c53306b1762acb3a1a31c25e99a362526a46394f13693b1e2a22da1ae224aca9e5549ca5231c4cd1b12f42466a2202250123a2629ca666244cd4157cb495918e5845589996118e9189984999a60d5b1015aca294b0a1a02938939763bc2ac62a7642573)
(br 107
(k 8 20 0x9d89d84a4492f43f93e2764a8ac93b106a285ea1a15e5d83c923286ab8224bd20429e9b844a1a8885388b2724449d90108b2057307b2c42f4448f218c2c4c534659ca284495e9d8408b1444ab8b0ae621625e3c9294340ae4a4869452ae19c45912538538950ec434408ee49823a40a762bc21a409290ee2bc24cb11e4a293921207924c890932124283689203e4193605e9434a45710a2ec4d8951065084a52322210960ca788b20d1b08312a15c3587f21a4bcb98bb10d10249957097912538aaa2246cd3)
(br 94
(k 6 21 0x1612c24494f25e4449b93b0920a197b674892769189b92e65d2912a13e2b841a6612a2357309f04b4a4988bb2c22464192617609512441a463b8948ab1768a81da3e1122465d93b29e7b8e5)
(k 9 31 0x23a394588ef0ee5cc808c74ec5d88680854a51d2b25ad3b2044c5390ee2849309d926a289d88b12429e498a126e298498ab28a46c330852fa2869b8b092628423a42c628f286945156ab82ac85224214214c710222ca28ab1620ca4492949c0f21151e48524c2884996227c2146524e22c3d8c70920ca448638ee31824c55a3a2ec248c523631c31a1227613e498e515f4042363c9ee252429092cc1264f93921a4cd1111d3064e48490b25246ca190624e13e224ac90922c328a14a4a2a766dc4ecef2ce24ebd87b2d613e9782549308c1945597b2ee08caa9452d64bc5db66156d184d84585d89b2ac22c6528a25224ce512a55c22c5750c4ecef10c63c4986644418f24c9385328aa187b11631e5148e88b26249d7b2a2674bb91143463d1b23e0932ec25e24cb69312b2808861d47787b1160ea8d94b04321aa885d96225e8f855a76b987703bb1e47c778750f25648484595625e1d91b26231e8e87b12f27c8889320c29eb694115f0922a51d04fb1e53c2da2a480b1e6749c8ee24c3da5218a4a44988e9412becaade0920caa7a362ae9b8a1ab212a2b886a622be9d81ed3b3bc55a660491d4b090d13325e50c9c8b123a4c47b8712c25143b89498a1269d93e284ab8434544775cc889092b24a44997611653c5489323a4bc998672ac728a79069195e1522c41949d85488d5cc40846862598a70af22cb089b02a12608fab24b8a92d21fc9393b2045384f0da0964581895e0ca7781749c9010550d11f0844d9122ee10b2a48a93115626c5991b5ac4192316b2eec7880a3e39424d3900b4ed9d0931331561b44195231811c8908925c8d8811562cc4d90a2364dcaf9252464bc989432f218c4d93b2e2585090b1444cd)))))
(br 84
(br 105
(k 8 27 0x184f52fa554aca721ac8589f20213e4ec4195e47ca48aa97a47436849a72294224bd0ee948a72a255c7b9492625fc8f90b0378835142bc5d2725d820cf514e8e8b10fa33428a94a021015d4351941432ec948b8a025783f14f16c538972b614f59c194cd24c53c871292f42bca512942447429c554894e4a49671662ec1a9753d425e1d8bb29660c5893319a56c80a3e8d82492f26624c0492bc892f469d390d61768d83b26229c11212a5d9011663dc53a4e2be9991b1742249c99a1762880ba2bcbb624a543446c97a4a0772bc1061dc890e225c598632ae248951ee29c4987911627c11a474af13e53c2bc931163dc538ca42c1953b2b4474569332024341c8611622cc5389f1761742244183ba021061a88e89227c56933292ce84048910629c5f0711f4474569012be5251b0f529481)
(k 9 36 0x5384357342c4a87f1092364dc989332164391b2b64cc4586b2a22e6578cda4e1dc2a2449255c414c515711f447caf93726631d8d262292328a12f40c7544a497a15e999d62e614e224a4895086428a30ba24d1d2ec5cc564bb1567b87b85188592f5cca08a515e2242bc9311f4cc2f5252ec2b647c408ba49438ae2d48174892b24c43c88d14e434408c70892148481262be99923224538c72f51d04a0c75a4bc90914e1c46107d1129283b92aaa810e1244290942c8d9372244aa9e03e8ee5d8b2010a1254f2aa5f54330610a999120d42e8a32f4c099114e5242c91f2462852916611f15e22c52a9e0d45d824c43a3a56cab8a2a3e42c9890965c538c711b4942487d20c1063b899ae6285010868448448ca948918aa284248a73525cc2a244844b2e5d844ab610685817620a5242c929752946397a28648c5393b3dc848812024f88592729e2848089f1d62128f93b6140248a3234639761c41c4468419269497a23a979230fe06a538c187147c18ea88f71024f8851667a84245b47a9020da8e8452b64949a88d11d42c8f849a7629e9387b88b1240a648c492bc4a4298af69c362a295921227d7d046a86308b986e08eabe8d95b1ee2348f93b21612657896236b79330494dc9882469491620c650653ac6397a2cc8095a2023d4aba7208f91d24d1b0fa61c3ac578ab09c912998831462365984e4672b5010fe27257c3290d22c2028d88b2aa4745695b26653855d8727647d0b12f216848175b90af07124c458a72be42c1c88d2aa808891b9495510ad3d4cd1012ae48cad8a31162724993b12f47c859251ea544b1))
(br 80
(k 9 29 0xba97612e13e94ab29ca464bcbb2a28691f2bc528873142f51512f4ec435010fe4c47a8418bd424a286115a2e22f4869392e61549893b29e4045694511225c212948f723e4c48a8951de4187d26624c5705d95e3ac48cbd46c1ee5448d9450fa3acbb12e176848f52044dce50811ca53c448590ea4049c8ef07b8da1e480a1a51813c419763d417c6d10e154b38e52ac42849cbb141514ad88729e47c8a90112742c42d3113e4ec2722989713e52449c9b25253c8d93b4cc0cc4692322a4245596b27610ceb0849467a98e1060f2126948890f6246418ae26c9d82b88324e0ec978e522a254af0bb214b98369372f649c9d89528c1760ce44a123942ec2e9092b21ec53853a464a47906d3144f82463c9262461b8a51765047f05f0ae454850854ec810e52b21e42e9391121264f8954042461b4a793914a3944289513621cb98a303724d2f27610a809150a88b09ca5d8af17a2b8948f65585282f4ab0da2044a47912a1495ece5129174939232ec4f8a59432ae20c7f1293150b02ec918af26ec19932e621c5383b15626d2f46cd708492e31c5690127226cb3)
(br 99
(k 4 5 0x3daae8e90b133214c889f)
(br 134
(k 5 10 0x11244946d88813342d8519761766294316624c468d3)
(br 50
(k 8 36 0x62835ca89272ae5ac988f74545798114a09f0ef2242ae8aa72404859ae25c12d490519023b8b31e41b57d03c98a8d8408c21025d91f2c4204e51ea20235c9c8e51ea444cd11d10e4044f8e509d9114dcb98832161dcd71763d45901e4a30fa2cc7b92714346c5d9624e4be8cd23e2bc7aad20579ca5448f8f522224c3d4893344188b13e2ec8d0892542249f30226c8892310e11527ca592f23a3e95e1dcad8590721443a8a5102222a886723620c474b30fe09194f2bc4d84ec9195e0af48ca58f20eca091d216499a32ce306318ad8ee0da3088709b8f240816c779410c229c528a89029d89b50c30648c9b94650c539ca5891b14f1fc419ae0f24743385d106a488b1ea47c5d88d4a44289483899a56866a8a04a497ac24e4d726649c8d897a921024f88d0e22ec5688912a25c46caf1665884114a47c4a51111b1f49885999a5147a9a615a558bd)
(br 88
(k 9 25 0x7109314c27c8e9124e46991f02bc574dc28c919330f60b41d89f2943a86d09221c698ee2224d97d2622ec568f504991229c3e85b1762b40ee3c86287d1a62b4932fa224811ea0c528c308bb2bc2253909f0ec2bc9535c0ee24cd72727288e845a4e3acad93314e5ac9186984f94325e34c9395e6b861027caf1ae2a9010af3ac22c1ae52a2249c7908b474308923945985453720435cb592721650c9989326d111d62bc918ef13e0ec2bc758894741e57f0fa11d3151510e13e0a347428ca50fa4494114e112698870766b8459360da34c1b41dcd335c8107d1365fc9c88b1841463b88715e1464d8b33953b0d72ec22cad09d8af22248ca889f584c484fa2a34c0da448a50772de404a184495e24c7908934c15c7d35c2b66baaa0fa26c610d73941ae44976a485288b1ca8f8f54a45444e41dc578931ea4cc5e4812242482cb025ac0ee9c9ca9b9691a66688084499a1a63b83ac93164728a50ea19a8883b9ae0ee578ad0cd47c334f50d32ed1b)
(k 9 27 0x2022541568e97a3bc4f8c5052a0227c538a8943314919154dc9293300c5294538975848d83d90a27c418f247c156a68d7164314950cd22449a023d4584bd24a40810a668d711f314891c435c4f93b23e88845a7213b2940932f4418771ae555090bd4ec4189b314c98933124e48888527c4449d88548c35d1b0fe11a214ab0514c6a8626caa8a34243a85e94a20c5850b15f46c9193922c1ae849230da1fc5190256c8f8a29ea524891664cd2908a98a47c42844450c2f58f4a49294511d524518ef0bd254b982acbd126858f70a347d090a5222409150bd23620252840a3e534ad957123444928a2a4e17a48d370c697a948c24cc3691214a2b8f52725d817a4449d91b1ae8488db0a5ac3b85291117627c5390214a4a9124e4599a6023a5799d2f52924a55c34c2ba3e20434c5d9ae0bd4a53705d9ae55c8f9562a2b9897a462522944b86b23e2ec4192342c48c418bb1ea7b82f43c976439011093ac20ccd0af1ae2ac5d8d30ab1b4334a590b1ea9d857a3620c2f4870cd144468eb24c9991226cad)))))))))
(br 119
(br 132
(br 99
(k 6 15 0x13a284b312944c8f8ad0a32ec15c530710ae318598f6132304315135041ec274a78ae5053109b0993151d13920c2cc7491f1828a8ab89d95747d0b)
(br 85
(k 7 29 0x2744f55d2a2514ce84995d53c53cd714f285294bcaa8a1a926045796f0a0926544a291d2925753b09da52a389d96b15eab8176448851329789d18c9c8498ab9ae2bc55cc906e928a39830eb4a537050d7b4bc50d0b3024ec9c9492ae988a18a4a765c49c92515e28573049a8e4ed1112511d50c4753758c14c5cca9142142449460a14dc26e4b8af10a28c9897a8a83188910e2ec20d6314a2e651a3e053a524dc8591550c419820eb304b3)
(k 9 32 0x1121326293d10a22c44ca50a56149d8ad28614ca28448a19761ec27ca32f41d65e8bb18a3189b06d2ba419310a11ae3885e9663944a42245784f9d61d6c19261ec2185e8c61dc568a114a1d68988312928653ca38a72164bc3188335c18a4493b23e44c2d9311324585097614114244c419311d22ecbd514132629665cc570444509ae5549d82b9d647c9b9470490a13ad430835c45c43b14e25c3ac4593212e2646306d26c42a52254599572e658cc10d704990a2b860b1a22657849a8a11324c629d61ae9e88891d28a47c3ba6e1262982bd292b435ca70932544389b2e658cc9036926668a914f1d613220c648bb0bb6144ece91814742cc8514f44417644a4a5e8a09715cc2ec8a8894dc1264484b9421d4468850ee0552f452976b0854841912124a691108925c3c8bb2e65843a87112a1765289f16622c5305492655cb18b324a4549b88b0873acad11d0c620c9b8a71764d84191323e224c114f1114bc4588d1474944550b1322ca948950928492ec3c85329e214bd1292b42651d085324d704988913726454a3a4c442c64a4a47ccd2045753b27a94875856a52a2864aaa29e5847488950c538f70a193d15a9497651cc0815d3d55c4f44a51344435d4d07b14e4ec585571ee5c4a3a6222228a4c43252929e899430e2126578e91522984bd2928c12f325292ae4447ba72050a76948bb5bc30628d294dca48ab9131121dca493d2728a85145093935d7311358c26c4bc7b0d742c9888b17658c5396f2ca3dca393722a60860cc90f63a4b98a729228c8a8c61365985c497a22264758711d23043090b22a1391b4519110b2114a889529250888aae6289899a18a60cce8751922b46b8bb05954724c2ae97a2675849a1611231e50946126b78608d715aa1860ca31ae9b8285112cc55ccd4942ae3dc5399211c56889166334518c147c9d)))
(br 116
(k 8 31 0x508812fa246638b1106474728a90a11332169484e90b28a304b093510264894a2a2ac13b4cd2522615a4694131c514e5064a668e93625231c8a91321c4748aa3e13a2524dcaba2a4eca08c12964ccc522226e4cc4544ecc123a2544c8ad11d3246515f0ec226afac247c314b4ad611f15f4ccc15143048f94512447ca909d899a8a6496b1462648a88d2744e4ab1153940da53d155dc8895e23a106234c094110e4f43c89912e4d49795d15a5445151f18e4dc5992314e7292529628488863a26304b097a28a514bba4666cc48b113627c9784d28658cab94b2c25a4c915a29c628af0c95742d81f4c54e4154ac89b1162045985b25e4c4b694515e608948499765e86045da524bc2eca1957274918ad2ca1e414255d452049c89998e3142ecbd04997a2c4a944c26e31ca918a8e8ab94326651c9196513e4c4544a1454325113ac2825d89d2c24c4728b1222284a5)
(br 100
(k 9 31 0x4f42ac4e93548c53c48d454c42ac30a3a2624089b1aa35c2924bd3315655c458791765a4ad8c526a304a89d617d2748e9992ba4ed2512527a2ec8f98e2ca266a49573065dcb589d26a5749793d2763144cd1f4dc12526d3323e48c7ba1613d266a291f44c28e514a78e5182614b988907d48c97a665750d14525e6ccd194f2864dcb18334508ad17a7b8a72166345887918235cae8c748c4d91324ab085886a93b226664c0951112594ae94523e53c9ba66394458f752c4c4638cd2c23dc55cab3022627291311257486945564093514979431621e4a89d64944c8ad0cc94532e3e8a111228e1d6b89450eb35448caf2b6a88bf8589d65655d0578e2728b895a99813e4495e2049788315622c728a73048989d12675a464eca59475143791f0ea42c5886b17650c9e8c51066145389915ab5850ca3a8a2c4ae83ea5e3149298513220c5f09294512544c204c126e999351ca28a8e875ad622c869361ca2a487143584286a29c336668cc195d32659cb094729e434b490b25e11d2bd3323e52cf71450c148cd74a418289a221572925aca1a6e1624953b2e23045089b9255841b4ab13b31ca284d91d292988a8a6a13b1ca4cca2a3a276ac9814a44c483131179474ad96110e35cac9452d686894a5e26e8881b53b26a5c4ac8ab93b15e604cd850a1a20cac91d1aa998c714f276b58389615949889d8aba5ea8824d732ae26cbb14513a134c09a72b24a463a7a1626283c84c52f26a59c578c72751144c4a42ca949122525692f12a0f2438949620aa6a88e98a152112474b995e3e85789b926254978ab18a6b899850a8a58c3188b2744a46094e2ca8984c44492621c4c8f70ad5142488314e16ccd07d26e262578a7226888c748d39)
(br 136
(k 7 39 0xa14a4538832b2124d72de3144496310e4f5231765044d86ba622545e94626427a2ac9892929e6b8994e422a5891626e638970d74d4b4898aae2629d80ae4e441a2a4c4b78c548c5d9692ae5ec8693b2bc1ae26441942429252264bc35c4eceb17620cae875aa2166b491324a2269796d09231cab9821394a4928c728e60cb98872c628c9b93514e3143e88325ea58a38979233ac1e8224674e44547d0b21824f8979760fa628af2748f8a5)
(br 96
(k 8 30 0x2be4944c84ca2a4bc9d90d09948c7284349b27a614b994f2d213a89857a7651415e9894f2a40f24da16176978898af26e3ac66947225330792b26b8a289d9ae1ae628b1176274638508af15631c9b04c4b148c5989d18e17ca389b28a9b94f1810afa6657a2a0a92bc9299a1d653ca28d715e4ed5715726263cbf98732e59c9e8bb15e48d1313b0a12aea2a5e2ae2850d4e450c5985798f4e4a38368bb21651c9b945604514851451242f889a265144953b26e264919590ae5786314e2742bc338ee14353d551391d4555311021364284ec9b17c59898a8e1252bcbb4cc5949c96121656c5991328651cbd857b028a820caf39427c8997a28a44c4e844ca1a8a5093b1326b84e98e13b5644ed372ca56ca79772625ac4cd5f25e26613a9892f0ea4e5130a75b45942253948c29cce9811762ac5992f1025c44d85093aa29d69489882ca8a4a51f)
(k 9 31 0x27475889594a38791231520da9b96924a42d81125226a585892f63c638a2a7628a4291f4a4b19571ee098863aa20ca9294330a2b4468511422c4a94a4ac86397615c4e91513699826eab87d0ae2529d88918f30244caf12f2ecb10b12b4b29731369c8548590a90b23b91f0474b14e427422ca7a76594eb1ae0628a84cd512f47b83693647d290eb214d5089b1e4ec9a8290ea1645088e892294b291f31426c4e91328648c24cb314e47ccd04995113a6b91d21621cd51231dc9885195e2ecba91f454428e514a5a45e8354a923e15c5789d4cc53ccd13355c4a4758cd1aea590d156262a285d9374e463a920ee24c2f4528ad13a2ecb99491d624cab8d519a548a29732ae4cc66a3e14a4286a8b228a448638d72840a30613ad612f65a4569334a48f8d545481017a2b53328a53c5993d2a4294f7116152439611454e44da5235c15e4c5374544e4c518e565411291311ca29457a660ec9b8572c6584ab8d70948e535d391292924348591f1ee4cc9d18a31c5089522a2ac99))))))
(br 114
(br 132
(k 9 28 0x46d551151f44d9392aa4dc558a314a15a6b89d0fe31d2905ea528d94d139524a28b3894a8658c8595718e28c59894a2a49d4709b15e2ca6b8bd4f56123e10224c4e8af0a21c43f894a8a5344a53927a31c24d1509da2a6685e831a9e8e897885a46a485e93718e2551f11f25269aa21462944d8af10b35c51ccd0d72746384bd1b17a1244e88b0fe10ea28c71668f84590b1a62cc4e8ab15e938698a71662bc4d8bd18e255155041dc9189f28a31c286419761ec31d4912314c9b8439460fa5989314a24e48cbd09c87527a8aa7642c1dc2ecbd10b49d2f04f0ab236418b310e2749d87712628ca705198e2cc9787b14e24c5d89d15e8f9425c41291f4569020944e84e8fe2bc2ecab14254828251af618e8f89396626eaf8932764bc2f5230812a427d290ab33447c94ae234d3102995623e639270774549b8a70ae1492f49787527245498ac21423168f94911a2645993a0aa5e4a512f2825443089d0825684e9150e29e84a8ad34c49c9b15e74853cb990b12620cac95d2864ec9c89ba4e3228e96730a262475611f42742ed2f21c8d85589d0ea24c9c87f23e28c428a90e20fa4ca5210e1764a83a0a62bca69390ba1d4388851322742bc3f8c711f274458bd53c518989420be2bcbb09311618c3884314620c408ee1784c8950af2853d1870fe46c9897110225515143146538584830ee2623e99a1592042ac4e87755c0949315e1263884f9425c44ed3126cc9)
(br 116
(k 8 27 0x49c26c26d2909f31c31d6513b4c42847d1332eca484d1268a92f0b148c2a4bd08347c9b82c25e9810fe3e88d0ee29c998a098e45459931136036a6616c8124e4f4639824e4514454c9254a48a9060a5258a3a29e474d3069a5214ea29230ee49ca384729615ca188b2f41dd2327a4bc2e93320227ca48b10ea254bb14f274246409561329b8a127226ca509889b0e22844a93a15a26d290ae2526082a465474305370495844044e95607627cb08bb2f4af)
(br 128
(k 8 35 0x674569712eaa28c08ca4dcb5a3e15a5d4328ee624428ab2a4b08bb26a5349e8c71ae14a13a6b93224e3c949127133295290d72c447ca112923e6086695726c2145094d28252449a1a0d32663b8a14e4182a29ee05545b2a43c98129a434c485902d952a499a2923e86684a23e2498d1324a44293d17628420ca288b26e4a4a19ae14249c7f2d21321765098e19a47c509431520fe4185097652a361761a64e8ab11f3044cd291462725096b16235caf0cd23e31c1413344088747ca194d5144d8bb2721366093b07b2524e45cc9f15a534ac8b12765253312735c15e8f8f72b2624a69432be5ac6b89b5c49a93d4c44c446ca489cb52664275892f25a4b08ab3344ec5189335cac8810d74d42847d13121c5251f0cd26a9382498e0c149c991332bd15)
(br 82
(k 5 14 0x25248c93857a66588f723627a4283e97a1a64c945156284868c7)
(br 100
(k 8 19 0x255311625849485490628d2914e2c4594932e628aab9490811825583a98e2749b0932f48e96126ea88953022c2a48511651ee9887513a5c47d1270991822551d4345ccb08a4860a3a5846394526c4a5352ae4bc91a162f649c589610ae27ca292f0fa136869232840638c22c5614744d89d12a0a9195392665c4608a146c30a1f453a3a4f429c58a9260c509332e68f8498328fa2ac6084f48321422c770ea264518a126e0a2a463e94f14650c4994d2522649d09d9eeb084e8991812850d09d1424d8b1075162262508c093a20d152bc5841ee918774c43dd1d11d29c5cd1b0a71328a826d315644544ca9208146c4e96242c2048d8b130a29d1f149214cd)
(k 9 40 0x2624753b2460fe939ae42c998ab21a5148d95916647c428951062760ee26c4993b4e44341623295e5489cad21524554104dad2408549410ea1fc859151244dd590b32ac1562a5391391dd1b040a76154b587b91542c988610c61dc932c65ec9b92717b2d218b03eb2a6620c850712bc4ec6508e9314ecb296223aa28474af12460d810a190a8d93621a548b30fe948a28408290924552921a15e938852366b84b939164514c291527a474b488112a24c8d845a528f98208d2364dcba94d2ae58939156434b493328a47c42a9209c9ae47c7b8bb14e52ca288521a49d312741372c5312b41fc2c24546b8ee4f45784ec9b90220c9e927032102999812e655c5850d0815149c8af26c2bc650329814a43a87f0ae46c9191f19a35c41019c27ace4d8428c653c2f849076164328410de4e43a87f11648c419562ccc115a274304a926a52499022a1c4a893115a9489d0a315eb48950be4bd3b33e574a59272f61fcab8cd23e58866a66564a286b93242c8691b34c04e931454d721649c5491b12a47c579624387d0918ca24c4091b12e2ac2491f1664cc0d62b4c88711829483ea620fa5593708746c474a72a435d1511b524304439ee5e85789ca362ac8589ca1a5244e8811522f48f87d10e508c7))))))
(br 134
(br 128
(k 9 37 0xea26a5148e89f086594988ee504a191b5cc9b9470a09a13124c4a1ae64dca3843214949851ee0fa5387f29e548b29321524e8548a12944e44391226e4cc94a9211331c3e9812d22eca8a2224c53c93889927152604499352525b4ac91d57c112af92a1c43c9312bc978448529ab08993aaba4e4742252911346c4186330213aa485b2ca444499ae2ae0f269959252524888a51424082ba40899274c508992f284d514f2ba53457c2c2264ab8fa224af06229c5082eb3a5dc2854307e16c7b8c0a3629eb291d0c620d450ae8ee6b841a92097a9a4e926444c901e53308516c4e8775cc4584924e31c09931d3328aab8a6942099a3ab48670ee2ca208651164dc2a8998ab1264bc991690921ec459371123c84caf220c132685453025a4a912f1526495e3a22bcd09810fe16ca3a723022ba5a4af18e1fcad9474a424c46c2ee5c46a8a132a5a4ababe3365dd4f2ce1644c92f27299a26224ad94744426444c1ad3323a604b28a729e5c4355111ee2ec1e56926c4e4550b227426c4a857aae1365091d1ee648a91474a5310419323243c93911315e9894d21624e9b86328e15e8d9292220fe4984a8b66b818d2716150c2a2ab95f4ccb8831adcaa2604b29611e408ab4a9a26ec4828aaf9262843b9474e41761328e9362745488e8a626e3b94f2e2988c0965286948a69690aa594469552ba2daa8939112889d660811d18222c578ee448970f25c5572622ac4389b09a1f44e95909b0ea1f45148909a51cc909d31c1dd490a218c59828ca4aae4748d879136408324a916c3044e89880aa1c8ba1c4648af4cc72c408c94dc4c4350a74e44e952498c5089089106578510f225c5582e91626cc08c70c62cc2c85b1025283b8a0a662b29385934a1d41c84510e4c4598524792046384921428e409590ea6243e9650e2504a48a5099aea574c9444cd)
(br 136
(k 8 25 0x284c74cc8d87118a1e4c08891a6204b489911b15d2a253451c949952e6758591322242da2bc9f09b3243f8c5112a78758be9994107b26c5397f0ee1329b95b09d53ca08d54cc5ec758be5bc579232ae4bd3130446c870fa2942a253c6293214e31463a366045297101f5333249d2263accd15135cac822c0aa89931274a38cd14e648c7312544698c514a226a08d511a0f229cd704ea62509812b20f244ceb14709d19a2ec758d52825448da6634c898a111a4a4448c530539)
(br 100
(k 8 24 0x14309b0af44c4a54f14e4d44a8890af47424ca90fa55d3311d21c2be8994f514305610af0de975284189791161fc3a9291ee16c3c96915e9881323e8834c4438a72a5271295642665495d5242bcd7020477275311264746087f3064d4a39231ee42c97a66224ae9612b213a9399a25e1420a14bd734cc538c52b24a4266b9b0225eab8938cd56ca18989274944a56b1574dc17618a1823b8a912a1f5334bc9a8a12b2584c0857a5222d130d7252564a194f1364dc93a8e23aa4a722c228412f3dd392bc538c528e59440a3629253c608f72c21346b88918a46cbd)
(k 9 30 0x834cd510fa15e5295916944c938a12ba0b389d0da6054f1425747b95e21ccbaca151224a78d51412eceb125262a38388c74e44c45d89191b15503ac994c48da8e60485085a264c4bb04caca55c2e8f22ae26c668ee132224bd5e40e417a75a828e8a094212f17349489a8250c918792c2314af0a2912674b295d0bb46d7105d84d9321dc2484da5e504928a94c42c8cd29a5c44484bcaba6244c51c7589b2ce494d08bb18a55c9794d17f2253328a49d1d2365556916528e1d63c9ae14d514bc8b99575449284ca622826155b08d35c475a119a266b28538a26042647924e24e2ed611312744cd0b1270498af17698a662744494d24a4bc8d9a121659569055314112499431521326695511a514c096517a2842bd27236144f71452665457166435c4c4eb1ee5c4aa898a3a224ae8c515146d890a124a2e6759a1262264c188ea82af8ab0b617c668d30ca31caba6649c4cc758ee1264955b0afa665389d09335c474bb01aa3c93619a27c8913a4986f09649c3d8830fe55cf7097862a66b994322613ec18bb2ae5ec4cc77116604af08ea4a53c9789d24e23a989572364dd474e42bc5b498aca42cce8d32461426346142a2448850da174468ab2bcd484147450c57a6227426226d5f26e1dcaa9233ad33057afe584c18b32165aca18aa1273acc48988eb2fe56ca0a4a166a788e9ee5844cd0b1a648d8113330a53cd496d51c266b48eb0578bb5fc5851d604aaa262d234c48ceb35c106246bf95e17c2bc9b31a2daaa8bfaca1761c8a79611ee20c979412aa288d710251d5d0eb04755f4cc4582eb0644caf4e52930447549))))
(br 96
(k 9 34 0x1111420550553249d28a5ec4f92726c28e508fe18a8a8998ea11b3ad0104e83ba22999412da55c3a9592964e462ae21d6444445012cc5044949b2ae8e8928a6166062a76205672be5c4b988d12a1fc8da222848a95742418a9d91b24a56c429272ee3248e87520255c8a87f44c49c44c88941354f50a393a8f8198a127616d0b01b4a1099abaab85b1ea4d8850ea5c4a296f2b615c8f87f0d64748307b48c054a8a5795b28e164c093d2da5a42ec126548790ae49c9984912e57893857ad64f49795b0be44c8f9122cd2912911b1b4a7041192129354d70aaac86b832a522251112912629c8aaa206549ce90c4a827a8a2889286324ca9252a25b50b05b0971432362d8ae12e42c509150c62cc2a85b12414227d2915247c6d05717c2244692510a6a84495655c4085d8b1a3e55c4f8810bb1ae2041b51f51c249ea8488993e51c2388507216c2985f0aa94844899a5253820966166328498e21128d82a9022521248d0932ac19c448d728415c6b8661ea236948ab166aa849c9f28a424979230aa17c9b8af156112538812ec2ec48d290414941c8590409128491b2a4252448d73243248492a24a11294840a2625444d45156749d60920d61bcbb0b61c4318a71921e44085928e2842f8b305f19cf718eae91d2f4988cd)
(br 154
(br 84
(k 8 27 0x11624c5dcd32ae808eb24642c1f4811335242bcab10121c0c92bc2ea022ec9e893a6227c91afa494266578eb5a4264b12b250428a48c9d28e544aca722623acbd1132020ec2492310221ca58a89d64f4928b12727482165e8f721c1263dcc92bc2853904195e698809d624e47c758a12924c4bb1312029e8605392c529053894a4675a6e1394a4a502845ea265a43c83149c9993924a3249d9232520fe3e8759011ec1f49f0872528589c8bd294c718524e4e4758c91294f42289ca5e34c5ccb12822b51b085992266a28a723e4dc8d94133431c699470bd5dc568a52d217a3889907b4c413a9cb5a2c49192f2ba334f5)
(br 94
(k 5 13 0x9495a42c538950aa1ec1027594631c4399228446941)
(br 116
(k 6 21 0x638c949c3c8ee0c4235372c255c31c4d157154324b10eb2ec1544d92644c55ca10c94448f851cc721c26e6295e216558a29a68a8a5)
(br 102
(k 5 11 0x14923e2ac8d8f50c94ec5794112609920c58a2235c32539)
(br 138
(k 8 26 0xd723620c9984aa72514254d31162ac4444f9022cc5681dceb31c5256923e14131c4f85b14224c578809a64e43ad112164c844d6126e3c9590569ae26c3c8bb14231c628af4a41362049526c40899286139254932744dc5724620c5f4870930ee2048b1564a43f91b14212a21c5591b2d25649493b49c2729d8a344c8582c44e45893a9d923216284558572b252412a5195b13760c3b8834442b450a520aa2748117746cd717522246c4592714244c858872ec1d69993122620c5090b10e6391f03ac652b4588771360ec1c4551762844c8572bc42c4cc9399d2b628c3f85712a2749d8eb27c7907b184c9)
(k 9 43 0x1ad4a43249f09ca521814442664f8a39ae49caba726a44a59512f0b449d013242c44055d2ec444c50758fa3c835c9f05a29c568c51361ae26c9b91b0623145111a0513248b0922363c889a0249c07c1d83e9ae12c1685f1462ec4589b26e314468872363baa22524e440495514a082c8e224a049a26649494049491b222408a89132161c43c92527649d310d712a514ab89329269843a3e1625283e8d32725984f90122207727c9e95723e21d5126404ca225146b93724e28a5749c8934045193e126988759331462ec189622c27b9571f42547507d4944388d0b11c42523dc9384b13228c3d93e3c8a509f34c8f91b2bc7a93a0ae84454f1dd77246192c490b23e132a088d13e0fa5144689f24618888a724e83f0b63d4c7024c7a93115e4f9ae162a497515646ca29110da29c4a42bc75a224f90b29a5d4c08ab26e5845191f2461d6a28a2a621d42547f09f2044580a2578eb1f43f8a3116938f72360f64389d9311025242889f2ea514c71510c42bcbd8871465153903f92728a4dc9f28e46c859ae0b127c3f8811161dc438c71ae2784a84a9d6ab8445332725d48d85115e494269364e8948e229cc9035d011ee5d4988a71ea1b49f236514d3101234274a510628a544b32b22a8514202494c70996f4ba9692364e4979412223b9310e2314528932747a8af1ae34c588c20ae0fa4e45395d10e6494113135c2c8f52ea2bca48792360f2599591323dc4e4c510127ca1))))))
(br 164
(br 99
(k 8 26 0x13112916d2629995b4544a55f1333a44555128a19a1d61f4c29292c24e49e9922345e8a148c1ec87139294a58808459234551d13311d2625d9412964a4418cd2a41115444d93d2b2998cd2d2504c491d25257c4744da729293a9b99a4f49288724616c3f86492a4e433480a2220c444c51aa2ec4051d11a0b99d6809392a42641f44047719a4e4a9294324bd0a50d62a4418bb20250a3609b3064ccc917a2844689913e5044556f2b621c2b84cd152c25cc3c8871ac548a51474946691d4ec20c8e8a114f4051f03253351d0b147033a2a5093d1065cc0ee9189b9d214a8f89b2ec4553b09f0b21424191d31410e4c4831560a2598a31772741f49f14726c9912323a85a1211b4a4f5)
(br 94
(k 8 26 0x1d61452a425254a3a355510eb1243ac408d51542a46d2c20308fa4cc3b8a32ba254c90af454ac8eb0824283acc90c92bd31064952509410c90af27c5d8611064c51102bc4fa46474a093125234ca1a2a6b8a29333a4514a5092aa248c4f86d1aa7a82ac6d1250814bc91824a3e42c559311d2284548b188321650c918d3262bd855ae6076ab8a89eaa38a30895142256b35a282448b58920c6559b12761e4d09911416051524a3a449455a1624ab88c093d2a45051f08dac262846c8522a154205452e2a8a3a067264548790a22845784b3dc1121f481096444758591611e4c09310a22d67a8c53542a46a8a2b3a4f4a09112621020b8792161413ac3c93d0ee20c989421832045b0ab12c514a19155a448d1f0ab1025189b8773a42845709e861142a2a3628a459760ab142918630850c6498d313722c1b49908142c2ec459aa1329892535c29c28a448c51ee28d2314a4f47491d2162849293127d09)
(k 9 28 0x11113323a9d91d4a4538f22844e5312c43385d11a1624a91f2468a94513122222a7593a1153ac8e9310ce5146d1a620c274a509d98a274990288eb3144d9451562046aa1226623a759391562849892328a424e904e9aa4743293d29e3dc3f8eb2120b25090a13313323a8d840a5e2368f85d4044cc4b11b19c4bcf724a2e69892329653c2748d9310da29c4b83d12612cc291504926c8e9232c24953904693a32846906092a28ab212668f50cca82282141334a8a361a1334bb93b23a5c545404288698851122124190227658824ceb0391a6a293328e6145287f2129c89f11f42c4ccbb11d25e98827cbeae6224ac8eb23a20ca08811569284742ec8124c3b89d27216c428a38b13ac999aa07b99a47d091852ed2309ca461ee6694b2ba544b591b14a2625d8610d534cad96928a474f51512b65049882c51b079474a09aa40446d451410ee9989294a1f5290a3a024a53d1252842c44e84c91b10a2368e92a56c2544f4a18af46d0110128c2469e9421aa1ecb389f1162744086528628c2bc7d3dc2b6a29514a4176759394944c4a78c793736e50c5bc9f2ce75825a7a262bda6608b2bd1f09526255c5192526627c27c651161fc6a87d20c3543b94e13a1325cc930ee404236c2a3e6690b3245cca79d2548d7)))
(br 88
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 89
(k 8 22 0x1d64549996314a1c47b88518a0cd40429e508cd2aa49c7a93a2944684a45296d2b24cc429423a8274a11ea2123ca7208d27253c888fe20483011a8488327a49c8096551c8f8392265c4a14542748089b3a41423d432a8e2125685096519a8088e9022749292726e4750915a0fe6687aa2224e8088089a4cd1f09b2028a8939094ec2b42850113674894a524ec1e91f102084419771aa5c5091292148e87914a3343d8eab38285150ad2022949d26411d2648face19a8098a638d3)
(br 99
(k 9 24 0x23a99a5220cb988a9d2302ab8419320fa7a813a7493621c7a8a52844e4418f512a264b295f29e454ab8a14244ec2748d937454528f52125cc92a22041a124c95b111454265290f255c3a4811426284cca116d2b229494937444aba020cd4256b04f45693b0f65cc4ea8e1fd0920264cb29152d650499a3e14a8582ca80976424b085d89baa24757731e53c3256b10920c9282ec808ab8832a52729656c8e9372664954111f17a318809412667595b55c4d89f10252c4292929a1e43191d26e2f48d94f1ea4948b084a4e4dce911f24a51499a7616b4a48e87f1164cc5d8c54e42129d88d9392751144c26e8497641a7a2144dd1529623ea293b2840a1275091614543c9024ccaa96904d9421ac4f87711a7588723e1f42384093e5146a884ac25d95509b20d290424953ac9384f8872843584fa6628c4182744114220c4f93724e1f42748126c21c3d85747c424cd3242ea9b8439092761ec529892ca2a52929a266285110c94944447914f28a4ec3c93314a2a453d2947c511151d622c529330a12747108313b2220da2783926621294859284b4888892222428849ea2943c8cd1d424684891a8e4cc51cc942c4f4b28284852a28d889a2255c3c8519332228a91f0b195149c8a90e28a15ccd40424e2b65d96b0c94dc3254729e212ac93b28444d010ca1ec44c5d90155c4ec4da221425284f5093d466a720ea1c44186d0f213a4388994a2043e8cd3143ac47c3d4b089b49cb993b05089b06ca31274e50911f44431850a6633427c4d95919a4550109b11d4109390922640444d152d613a9491f2844dc5b0ca14227c950509021252be50aca1ec8f8ee0a13ac84a222ca4e4548a22264e48f8830fa4689393724a1f48f99209b204c5064a2a0aa8891f2125048989f4ec1e4629332521f4bd3a55d)
(k 9 28 0xa08a3a6674874a7a544498a71453acba8f72a4919250ae3548d8792aa27c9d9513025641a85f0fa51c6a83ea1610e7b8499922ec408a72a4605250c79120e49d8352941c49291511646ca28810b219c628204a91aa5d9d63a529089192888459ae3d4b085085b14655ca181f4a12ac2853704910ea2850aea0fa928a50a30ce4683d044c4912e948ab1065c4a197526e494509452ae4481561c9121e4248a126e144a28da0a12ace90e90bd9569295208b2a2758591111e4b4957146254a29aa092176448ab15227c224570a914451c5d88b2c22c64b8a713e35c519aa156748a50518924aa8212e1d25d91f12629c54854a4a112418950f21121e847ce9154155411470572ed150b226e4943c943146254a29153241b43a4410b222cb9874a9e0b63b83319257c8702a88b5846986d35c12e0d86b1a658caf83111611c44923276888549ea12e106549aa40a121561929491f1291e42251b14e6048592324e4cc7b9653524dc28d5105588487612418820b525cd4110e1f4649520931ae5b4979914454f0d29122eca29132d648c9b9272b642c7b951584514650a8a1229ca2a2a152504b08e220485)))))))))))))
(br 85
(br 133
(br 132
(br 94
(br 145
(k 8 19 0x6750cab95325215a9f8871770d754c459a70c663c9789f53c29eab8d51820c4c19a22ae8e8a7a8e1634fd270a7a42525310a1b0614d252857f524d996334262c55cd72de15a8f8c72522923569f9ee2ae35d4f12149c4fc68850aba2e28a8c71822144596f24ea38b89494c450ca3a3a11292b3a15a24a1b8a30812a454d3102119f342448411024a4ce8ad48410ed089224221c9885f152368518939766884a8a931c2243a49510a6146894925212a339b21aa19c4788330465)
(k 9 27 0x24a14964c933066ccb1898aa627a4bd570932a6a78a98e92fe2c2126c597f0a35dc63a525253f0b2ac6138c7a82126d089f877b42524ab93150c2eab192f2824a4728b1a4a1a24fa761614fcb894910627c7296332e31cb78d72ee3dcaba2a27e93823d730f72ae122728a792f35c9306512460820cd724ab0824ce509c5dcd108927c19c4986508d1cc348a19ae56a4210e3444ed294745c46b8948911b4988832a635d5b0ad47c2a4851615744a54f1534544ed571d225ea28b094f5244ec56a4abe89d88210ea187ba8247428c7b84392650c5cc22d4353cae87b91d58c4183f17649c49ce51431de6bb420da2526b89492525c484548a3394254911312ec4ec224a79254bd490e51ae8a856a3e15a39439a4e14e2a4c763c8113b11d0a3495492a65ecdc89292251450c32a7a5c4475410ef2a6286a49614c4194aba7e23e4ecb08b893f282584a1ac61888f88faea4f43389dac25bc6a9435a45a4d729e2922dea196116954c638ad1ca2c654d711124f46c9451635ecae9b727e27aaba2a12528c4194f286978495631064fc6aa4ea38a38531122b4a98d11794c42ecd90d1634a285d89325e4c4689890675d4a08498672b51f0ad1a212644a4224a4c4b098328649c6892125e12256906126102449ca2825a4408488615a122463a76302a38e90893442a5250e549d1d0a128a25c928c714663c688d925e395292940dc4f42b8a908319c518be54c4fd2f18b24c9092913e15317c1198e28639831835a8e6b81ad470ce27c979534ec29436e45a7e51c8f9832e64bc20c8f0c124c4f4a112a5382b9312524ec9f84f13b19d4f0bb27e938908932e62ae9e92f146454f7092aa64ec97929364c9))
(br 101
(k 8 30 0x47d591cc2189e8a64549497126248c1d87d2c25cc518671492a4ae8d724e2244f94f10624ca18f725e1431ee554730c1142294254979924a43655563c63ca910625e4f87b94625ed182782b52f18d7b12714663829d530c928d1f48418e55ca787f0c6a983fa7a48cae97129220c0e643a8619c48c9f0874bc2a44f953324d106b95355c4b89f07321cd186714e5ec29c6314107f4f41cd3b2ae64d2709f132274a994114248c1d92928a19cb794931ce5)
(br 100
(k 9 24 0x3448e9292625145393b05691f29c7b87ba52908bf95d2ea55c47d3d23a29ca292551c1a49fa4e12923a55d2112149c2445723e51c8513b24a24c2c28e94325e26d470a951458c54c5747c4f53f0a727a988498b7ae650cc098d23e908908a74a4ef0aba422ae9292f27a65c9498112551c939ae14e2461cc9e8d2638a78428912743589b0fe29c6b8c71a24f824d4327e27e9393b13b4bc474a72520ae29d2118e72a765444e92730259449c538ada7650d2928e1de8f8b29451224ec29a62242b98950832a420d2522a36e584c70ad0825cca7b421064d854cc72c24bc499434f44fc4fd270934f447d2f14f50c2b5471574541fd310ef684d10f70f736a3389f09f54c248ef1ae1461d4c70ef12331c9d12927a5389881589f53c3446715a2aec284fa7a15a388ae0751769094527e4545389f306cdb1618e2b6938b0a7a454e501842b4fca78e515a1264d9151de47c992842526383283fac218c5287b91624e4f89b1ae31caaa4218e8f826cbaa769289d9271294bc4bd432ea2943889d12251c53129454d9)
(k 9 30 0x2a65bc28c931424843453f1023947b8a714a274c0a4e9f92514a5086308e47c188750a12ec10e664cd0c247c3989b1470e2234a113a23c931aa27e488f714e264748892b423e49c5197f28628e509a24a8284d11521a23f95306e274a2aca2460b7922688a351c408688ce58c398a113a294538f75244849492513f52422ca53643643454927c3546690a0ae778970908524a124a779270ef5944a8a293a1deb4976604ab86d0e2364a789913e354d70488d658c218388a65945498327a0fea992913d4944c86894629c3942047794d28a4c4a48e61a2515231292b49088fade2c2246abaa62c64d8189830e549c2924ea46298b092125249c54ca515a48c4d98909b55c394cd10e9f9421272b4688c61a22b42b4a394223a548390de264a98a507315a3a89f93e2753b09e93129227c3589e8ba2753b0de20454893a8e24eab98312114c2526897d09915a5289d09d27a488489022e6a68319528f8408bb1ae58c205270de51ca108fa6223e51d4924e4a5231a42521228f9213443445cd1f252494530ca35c3189092514a4d8398ce159524ba9731ae5143395b252495231490d6484cf8d731656ca29412e649c9293b0ecd931c4945d945282174ac94f13e4a49788b0e63342c69494731a514979154ec4ed27129344454931295c455d1d08523a0ad2249309163450d2914327c1c8bb4840e43991d31c24c4855748c25e9492528629c4954724607348cc713f12231cab92549c34493054c9f1a2bf8bb484a10d11ee48c4b943123484284c71474945d9b20398ce408d523a2c61a22c69f91d1cc484bb12520d5908351c4a49f94548c55ca38a724c474cd12318e5484a46aab251d2747cc1))))
(br 102
(br 86
(k 8 23 0x1214c4939812864ec929351322747b9452660ce11628c3fa42649150992c4a08909330854ed011992b2304809961327284ccd123e4947b945182404909261323242664c8c914a3f8c4a820925043888528a495650c91847b89d06f2c40e22c982242808388a321ca10cb1334749383aa423244d49094147c30890982192538f709924c264b1202bc848447c939334044b8a7246ac8752ca494588589322747b84fc1528a1951515927e4ecb29352822428a92325e1844e8b139469)
(k 9 27 0x1270834c48a93b067344929212021c4404a08468368b19ca0bea08729461cc279322944386120219c909a2274cb01d9a21f45288d13a5144895d2424049f9351241648b024e3e932294d10d64842986528a26c9f89d122504c712109931c8e92310624d1f0319064c8c6418590da14c3948b3047b846a6a08b2150d08b22a404810c141c438c715325c3288093a1a252824c710ea4549d86d1023948690710a264cc86113a488659ae2423e88394e3486892329a514928c08d129a9083fa620a67b8a71360ae1ca4349f86d3044089998e2948f923264345711ae0531a50128407526483887126484809a23944d8c11424c4b106b09d11a1f49a86f26219c4189110e22d2724a1629193f08e9a21064c50128a48cb9a3e0309a24c52724a508304cb3dc1a41c551116202608a148424e688909963dc4ea0e2024d819cc1162394458a328a4844890112e499520d12aa3891528206709d20d272e254c8a9961024d45289d2a619c9b09398e6b84cc912a4a1849d3527635ca2a9e0d118c5494f0ae64c998a121a20d011ee1a232d1f10d4bc49c41a4a22a458a39622a231c6888327e294196809252a445a426c828486901246584c71814c48e94325e47c35c508ab98e90863a2a3dc2666388316148c8a91f4fc2844e8ac9212622425098e15cba89323e9a83046ba424054f03298e2c89f8c712740420ca19311425cc9a93b23a9091608324414c8a94227e90841aea214484651622646d09313631c208690c2935134a116272828a4d921364978312464743e89323e1269889f9272847b9520830c124d211425388f94306b06b4fc5294229c868a941cc9))
(br 107
(k 9 29 0x10a8086d0e62b4388728254bb5242786d2145242b0e226c568505493bc348b125261d212844f8a492924e4749e9252d24c4b195328e458970989532c4404e52741125890124649c911274341b408322c9794924e48c729252842942c46924408b18529104328ad00ac5d15a204a10e244850c491264ba422d22c9470b14c44297a0a14848689509388120210a838930c61b52112a4a49e8ad1de434b19652eca3890a7625d590839422b24052731c2523288a89f2a2b095315143449d450a497aba893912042942a889516225c36a422ae2c24ed2122c21ab18ce16114290a5e04984593b0e6a1a424a450d632f64bc91891a4e5e8b113b244294a153c2f44a84aa924d44f87321a58ca392924e24491959106284f715326c1cc919432a622c488a51362249d3640431365eca78890ce6c89d11620c42a4e24e728ef23a2b45893214222a5e9aa131244b391d25e494b09872521495ed3521a54c7784795928a61ca98428219de2ae9192764c278218ce53c49c48d2f1b218cc0af617a1581d4851b52106ca4e63848c98a2a24e0856b5430914d5210c7184368a1893aa26c848a5e2864bcbd9070ad3bc869251514d49e8c38bd49ca9aaa4a4730cd85dc27d6f4ecef12927627d4f24e4d42489486326a6ca424f4484ab90643450d2509da424a49e94918e2ea93a2a2922f4508931b24885d54f54c50d4722c31c9293d08354442901147524ab90d28a54c7794358c31c8692f09f32c8393d14a22ca38692ae2149d893286494a98ef050a6a3bca9a625249d0bd131085524ad8831312a6b097f12748caba4241ca38aba7a121554528ab8a517b2f4a49223645549f32e978a48489b26149d8932ae54c8395d24245456a6a24e22d0d13a24249d293dcc9)
(br 142
(br 143
(k 2 1 0x808bd)
(br 101
(k 8 18 0x40411e498939125494a1b4a88b122a0c61d491933162404a182a93e10ca30fe0de2c680844952264394e922a544850e50d3952909452a2454a49471621fc279ee3092a728c70d12b29394512e4ed3b4855116250c485492a449c528a722a31c408ce24ea384c9751b44cc63893a42808a890118e254b086122a3948524a434a920e6248a96129a2649294928e514729ee15312a4287b87b8fe2c4a91211cc2142247f12a0d44c96102a90a10881394c90f718e45454d214c44cc549d23e8c1)
(br 94
(k 8 27 0x29c6880a708521324891021649294726208948493ac23449e94320e2662b925324345470b2489650d131231c8396535266477961454b897903dcab88132521045992544910c94c49e9255240ce25c9892249941081112438368910812628a96209d94332499969126204388872f250521262524a50c91230fa10a4498906129464a42548165324a8a929d9272661649e94115272829e90a762c293810ab0992345510c924c9290714f20ea186493324ea2849c7d45458a521122660d69899241c485231411242c8ad1a260841ca18c11624a491949394e9)
(k 9 27 0x13b395492625844c4b0a422425490126619226c7298265c9490d0909232625c4cc94d1322a4ac875202504999226883f8c159464a42564a39630ce4044b8711d21246a9252522344c9331524547d0e512122c7b9311521fca50d12b45a4ab9452a232451c2a6a093622491951394514a50e54a43dcb10a51461b49888911649440a924044ccd507b98217ca28a32f622c4b8b1292292489521164a818d1504e2344a88f1522c4338a3936688394911293447d14524628c2f94313629c8a9de182568448d11922b480955152294c092910726c182504a695328653c6887e5887d292909262421524990e06709194148469366a19310c951c529652d2246a28499aa10e19d630932427b8c12665d872a4e1494549393320255cc71571612249e99711659c2449889f28a50c9290727a51cc91761162a44f89513641ca38711f426264b021824c8c708a8a89212461e89e8ae2043dd313520424599249549071159164304c70e61245849909b224988bb12a5254112118e5687b8c7266104a387524a4f4388811325049894a161524459572864344d933354304514f718e24c998bb4a412e90a0221a23ca694124a4f4a79472c65cc31890b0227c4857b1322ce94867064a42728d52029384ccc11ee454378932465147789515a22a514c92f62eca49012aeb289d943246282998a32f6264528bb13e2b43e88b12a514779d221c85))))
(br 147
(br 82
(k 8 22 0x106244a904ab164a4bd58c509211363dcd9090952868908ea274728c790d152658548bd51c04e2ed670bb18c4d93d25e255010a92642a48b0bd06340531044a42568484cb1162b4489a20755048096124603b3645d872a020c63f88510eb187d1161ca276b9a424c4405450750cb405751bb2c69f8808d928c28c9d07107f1b226d012a4c704053531c5a4a91334c41b25493a22c2450d1315d44a55d1551355845d53b0c641c4d54f2524c4978a7a7e0e655c9db263722a4a313b29e99a422024a4aa935262574a393d0fe68855485322344549791324f448561394c9)
(k 9 21 0x27e27451a02354224b1031d591ccd10aa8e6274589b20ba2b47297a112365471520892f48308a9a2404a284d0b09065149792529a2c4d91ca214909761b21f4ac8751421966886c98e51c4184e8e52b4338254d920e564429764c409f53c5094727a4c4bd1ca14c55cd12a5230a29ca082564c926225ea78989aa2fe68842aea2eaab8830a12c4a38a39290d92ae908b29213024a4b39574344a842aaa2424a4809553943044a8c708555483863a522ce4e93d2622624050d13b394c90c92ce6a81fca10a9364b10ad1ca147434c11924ecaa9753453327e13a254c929a21a6093f0d129ea09150c92c4d927a28269c9a8d14ec3e8a083998e1f4ba9654042748693d0ce1f4808830d9304b284fc8527a64a5228256429e6c992ab89d9aa1754fd310e51921a2608a78c9364cb89aa62192478a7864ac2455290c11ca56863a7e073344b10c920c80942b1936041d2131ca12d2404338810890c71615049f945564584bf8a110631c9fa02434c10a0ad24e8809aa0d29884489a8631a2ac834afa35441a3e20207b3046a9471464d53b2643444ec9098e548224285212624fc8091f26aac8a312a3446a88f932568284a28518d12ce9d8a293b584aa891a7e9093d041ca12665d48aa429a94717b26a4fd3123e262455633244046a9621a20632247d15148c3589195219233844982164348a327a19283840a822c4344d515a5e8434192acac29a868a9a29aa28ac9451124bca68531369f8a28d124a60915051a7e2c2ae93524aa08b10508950aa24a999510d12655913a6382ed0d18e28c4493f1ee24a5e9231335146895227e4ccad93b29e5144499325e20c5183109f3050136491))
(br 152
(k 9 37 0x1490284a523e53d2114e3a4851a22c4368992c627e608909522744fd510a713e31d150c765c31d0d1592fe22c588bb0fa4d4a889309b3446594917a18e778a91d21fc5196f28a32e2f54323e9482ee9f94e71cd399723e27d2f05692f3049989da422c46a9490fa2ec2b4c93dc196808d11d23dc3695122a2c4870a91369289f89f8ef58c3e88718e0ac27cb88c129a25449a662925488b2f624a7b864a1a514518bb1962f49791f51c2a46393348c1632865cc4da8e6483393217a588852b28a89a90e25c26cc713a2b4cc901182ba8a913b29e908484c75fc28e8a99d30e69cb189754c454609de64c23ec389929220cd599f1465bc778973262dea199713a58d8928a1335dc638a8afe514508a920215331c5e8934845d44db0e2c44b8a70b122a5699729e292a193d4fc4845d5733dc12650cac84915a9d8610bfa76589152e651c4cac25344fc4a9d20692a6909491de3a52514927e2645e89f9ee8680c929d7327a53c568e625c438d10c12f4418a313a5142f49e8972a4a385da3e3a44ca5e12f1215dcc91de17ca781b97a17a6a88718e3447491f48c91)
(k 9 25 0x9e929085564e92d21922751f18e68450c394cb4043a56111f504584449412526c84ea1a3dc29e22cc90a6192d481fd4f1cc489070e2204448a90710a732444907252525550d931c32d0107347c66cc68572aa2a4808cb5cc22c4289720e504284bd18e10640864aae244ad03399225c488a70cb284324e520227e63b160ca2b4808d923e41c549761922e6324639b232c2a8349ca24432c592522a42ec490c92242ec4094d18e838658e22fa421524d8728d91ee2c23252911f514394ad20223e2a49799627e2a4d12146c88f16129c584910a614e4481595a2ea978448c71bc325330a7524324cb0ae1c4408538f70a72f4639421ee5489708b1ca8086c9a2908728a127e3dc9a9331322a4979631b26344e93d2aa51c74aae18209a4a4a49ca4049084cd0709994e2528393515255cc9161404aaa7e1ca4b8c5a8e09514e64a5e12a09a4f95113a1b44087520254c5895728e6c8949ee0a9324aba4a12914f48441d3f20251c27cc925e608728864944b89d12a2649a95a1827782a4c9354182838324ba8a51325fc6ca66a48baa823bca397329a25292892aae5844ccaa95728e5cc6caa2152a28a489f484c71491453249f95120218294ac613f484aa9473449b4ec0a90bb3649d9471963028f8a115a27486a8a2aa0ce5da4217a141514e93943944593f404244ef09113f3645498e494a50bd3446a95122a2c487)))))))
(br 145
(br 119
(br 100
(k 9 29 0x6ba723a45693b1324c44f422d392622726b8ad29c514eb13121429c7598228ec184f4ae8a11824e8a52064757913d56c4e4a91313941949893d11e4d44e94f182444758bd0922bc548e510aa88538fe15e13a44a4e0da514c687f2ea28438881152574608eb1a2524749512b240c8e8e5594908a484a95235c449752c21344e8ad13b3042747f1422928194f07593b4e460a223442769c9d215e2a5310913941fc8ea4e1ca4f55b242161244c68d106107d2448ea422b41f49d0ad304484e51b70d64ed3f11d26250c928e513f2454713f29c126488af35c19451d3b27a58c3a8710fe29c8e8c11372a4988a115a3953916115a34527544b10224af4849c95b13a4fccb86b28a1452bd930e651c2bc399ae0ae93a6b92614521c9b9475ec274a284490a1ae9089fb2e1529c83998212651d37017142b79d610e182939111272147f1271d635d3112729c5dc5793f0fe2ba4e94a0a13ac3e8731ae2f49098e9485fc74a7e28a8e9312768f89e93125e2a4b797f29a5d4e189d09893b24455467c9d92257a72131544e51031514c57b1490a14c47f2ba4fc5846aa4e2c24e49389d31a574d714a18d2bc6ba521752725ccd51064fc57ac24d4911ca0744097112a1c44e48b0399125096f09b93b2449a95527e59440ab22a23f85793a2c66099724e2945853113d1244f52951435cad16b30615a14a35c891526155b25228a2956f0a4ac25ecbb96d15a5cc5892f29a2d6a8a3a1265145bd03142565310ad4fc2bd55484f7)
(k 9 32 0x438aaa4e8a85794d146728909525645253110644428e5893740c21c5792622a8f87328a294d10fe1524e8b094e0852745087d2e64eca783e8ea4e4398e522a7489e8d1152214508b314e47c5291d24e4844988915e4888a9272522944291f1a25684891526249c4489323e5148e8b33547b8142989ee1272fe5c44dd392aa9489484ed594e4938a92425ccf708b26e2c5432bc2cc0894dd292bc730f71bc565470f71fc6385890327a444a713b2224341293a1ee6a88188528a434aa921262306272948b11d25bc9092f584a789ca2225238851d030e65dc97894a9e1c493aa228e568ac858a724c44e5290895449d8ad2ee514215274f42725392715a3f8419272de478429034dc08c39883284579d629e3dc2bd274542bc9f90347cc128a27ca72ba124ac9312c6544508948da2a43e95b0d613e588a326e47c498f72921125783ea2a0a911a20cad94722a20449a522c4ba8b30fa3a4568a13943a4a5125474304d118e1493449108a89298253c51a8e31c7493715e4c5112f40448b14544f9992f24a4a992f18e29cbd444528a7942274d7))
(br 147
(br 144
(k 9 27 0x324324544a115b2662a26492f2f4bb2762a23946b91d122604608bd30a5545d9620c12ec58af22b23242ed3314a1c4d116616265820e5e981162344bb1424ec6584cd511c46087f2a427c544154c9157116549620e45557b2d61769f8588d219cac95e0b12ae998a71165ac9f9432769c8aa8ad98f38a67ccc97b2ee394bf95523aa1a122aa04e4bb3049f25e4d4b593b1a232c598cd1aead94f3d42d6608bf961564bb2665445495b1ea53c1ea44aaa5e8224bd3945742ecc16249c8d716631c14e638a960427c304a72662cc6896b31e4fcae8d718e9d8608fe11a1464f94f32c137224c09352a24e46b87f27c6594f11a2945996b18e3d8838c12664e4688ad15e276284891961d43f94f3241432bcaa9075b43f95d266312c095b16108756d3b0d732c568f516658a5213e4ec5153715b32429d3f0ca2c2a88ad9062b6b98649850da0d6578532fe32c668c10ad9795fc668a534458a8615d5fc5fd613d456c564a8992a79570bd2b62ec2ed5127e4a4d7060aba564ada6630e12a7a9611432bc9f94d25e9c84a8aca6656c5d8c7aa22cc2ed090fe13e5386098e2862f49b9592665149c92f14a1e8bba7eaa9b21a21ae948ad95926655c50db71434dcc91376b46147b29e26e8e89491a192588bb9592ea4fc578852661fcbe88d162aa84686923a0d25895519ab08394751423446487f17629c0bd2768e8cb50c398d11022b2728a72243946515a608a1850ac2324c485897655c609b28a82e6c492f162ad93f1512b6192aa9731625e94d00f97ad88b095915b14c448aca6e4cc589b22e69886485097a83856c9f97a33a469312ec4cc9fb1e2664dcaf1370fa7a8b98f515e474599292ee5ac9793f2a41810fa4f88f14aada76614f7)
(br 134
(k 8 26 0x304578a894d15915e345592f6a2871584515370992c2b98a8b0a4bc32cad8ac98e5fc5e92f1769a85eaf21610e64896625451c51535194d90d90d9514c91352b24bca3a9e41c145324584bd1822a4c79b2448147166238953646b88515e2849b94f20e225512743446649d1b2998544448c71964bcd92662aa608a520e1947f0c91822849998529c8e854831d611763247593708353c5e9b24c41b250c98a9e1acc111e2cc28e6c9a21965388909d1f42a4609ca0892f4d50bb18e3045ea0e29428c5d89d35d29)
(br 114
(k 7 23 0xd104aa622669c94f2ae13c8a84589d93914a604a8aba9484dcc92529a88d1ae116668368bb4fcaf0fe6057b2ba5ac528bb1ae31c838891322b45982a9824fc2a4d10ac9822c48d22a5084cc68a52658c5857a524fc851330da2ec3f9576142247b9312a25d48a95720e2b4508b11ae4744897a2521854dc9d9471222149faa20ea6892f23a4e4a68689764c509)
(br 154
(k 8 18 0x31213a5896115a2ec6ba525647b8a712215e2a29493d2ba4bc3485795b4e456895063a529d8439966489c9ea2525e84c4b133419215e54aa25fc51529344192ad94f1d64f4aca2a163544ad843a5255c54454585554614f50b09815653d1d93625495129e10e4f8a8922b192a31c539b1152648651372ec2ecf527a0f65641a2389221855562409f544a919a3d4b11590e2234948670da2045e9ae0d0ae66044f94525216232b129c84a4a92fe3d4ce9391855841c4538bb252588389a22a2a6b5a1395f44f51b2c2978489611621fc9b8b097629c9c8cd3acd9)
(k 9 28 0x5da726b4c08912ee1652a29c8c10d92445791b11641ca1a7a0fab08d525e1768485653d3dc40831d0945458827cbd324ac9332fe515772ca6c4204891aa4f4c48af14f26e5fcc496b27623c579330c7424c10c90fa624529810fe274b09091c4595390c12665882944118e6c84254726e4e43e9452662c45845327a598c28b11765ec9d8b33124e4aa8c08c115e2c53d11654860a0e9494d09d91520e2b69b93d4a4ac9571294cc488488aa9122845489491a3d4c11293549789b9652762c44ed151b250ca392f0bd35499aa214a147564d9514a68cd34417a9e9391a227c428c126ea893909117a3697f0d726edb831c6892f29a27cd915a2143653d594ba9761b24e89c8689b25882cc58491364578608d6165364669a25fc2cc6515c29a6c891162a38608639510be194a39b23341b29c97f2cc544bd1622b4a71592722b45d8a30509514f456992514f71455b43654f0388c14f4a79652a24dd1509d1851a9236b696117b6bc6b8a2afe28ace97615e3ac5197b18e9b842b2e286565150c129c21cf728e08314e5d89e99227a3885e8a730420cc70a72c4599b217f3654f4a49d8454b2aa21b4409ad312b098128e4ecc795d09958cc581eae6534bf8a8a7228a9784a91a6c8584d92c4a78ad08aaa21b2a397f3455502bd8d4a49d95d04f8b34a4554d13644ec910aaaeea888a8b353c4546c8cd28c1b5391371b27b85395531c5654729a4bd094fc8e931)))))
(br 154
(br 151
(k 7 17 0x28a2a8a90a89ae049aa2b0a8a6c85ad710c62cc6ba9e26e688ad06c9d6748a2ada1b27a87b9031525c53113328a4c47b93f1ae72a3653c578f71ca192989732923449f9c32663d4b6aaa2663ad5d324a29311ee2841c47b9ae1621966c8ad99a2cc492f21b25e87b9552a432c53955174324bb0a52b47a8648f5344124e54844cd39)
(br 196
(k 9 22 0x13915232c284819ea4ec1ae65aae1aea79b241c8f9311ee4544c4e912905397629d3f2b26b93918555cd915214a8386ca3e394988eb22a3a4c707498e5687586312127c4e87d2da244838759522b4455291163a4729311ee29cb10a51223948a9512723a4588f70c74c4b315905098e0ea488a907b2cc53c8d242a895b14e3d4244f70f71ae588a895b4e47288fa2a2b41d6589494c48399a2ae3342c51528a564554339962b48f89f94a244294b30a92525d890a0e17f4dd1b1591454a4f513f22a4f4568e52424a45d98e1ca989a20a75dc5d95b12a65c9e94e459ee544508cb2f22bc9893720e04140c32a3e3449e9151ec65c8f93d1b2c7818e6caa66b854d373ac4e44e5151d2149275311a226e53c83a42122152909b2348b08bba6e1d2a49392623dc538b694f41c3dd1b10735cb11ee6c89d13d31cab89317618e4586c89e922274a50911168a890a6214f31ccd13f47c658a885154f47c589151ee8190d06339453c20d031fc514d106890d2062a8e52bc570d11512bc8a86b95141c9e85da7e1fc75881a9e1d66c8ad27cc9)
(br 187
(k 9 24 0x9b887063a66a78f71314f44a5071763a4758949ea19a53c9b8669ae22a6584ca7e19a8f847c32841892254c92442c4f50d708a9ae488a899a2b2a285d9d65cc8f8f513732c544953644cc7aa0e1223ac3acbb11f4c4e918c2a48a8319b26886c827eac943364cd2661928a93d27623e94899a0e1b27b8ad07b9b27a89b8c73ac52832ea786b364839572b61b27b9ae1ae4a46593a1d67486693d4c4710c919a35c4a9591ea0ea5085e86336416491057afe6887b86caea548588a90713644a86cab62cc638c917629c56aaa0a11526c8c916229c5d8723952106587113a2ccb128a31c6695912a294418912ea0d4f72ba46c9f858a9e29283892a6613a3689999a47c38838a2a162908953245448a838962688688a72ea2ec5d1511253348a8b209fa8a4a561242286a78b127a2b27a8174a117a5545889d1220baa4b0a2b2a88a8a4a2869d8a88b0a9e5d425452a7e1928f8710952bc244458811664f85e9ee3386b88b1061063a83893a6685d85894e14c999d66c8e50cd11f54441d1b2b24f463841d291b299892ab62ba494f7129174514bb1754c43dcbaa42162688e52a42ec539551224c44c4e522a748aa09f32c9e9071325545e8389293d4928ad0490e29085ea7611e758b30d931c728514f53445c4aa8aa9a26684f4c729e55c3590d2762bc7a86c8a72f42c4cb1ee334928ad20e394d70eb3a48d)
(k 9 26 0x1766b95b29e524818758949ae5e8e909536459824d4f32c688ad99a26e3d8a726641c484f513f0d72922bd633dc485a10cd26e3a468a9a26e988b994d2662a44cd074ec53d1f0d919a3944889fa424c41c4a924a2b49c8759d2be84a9390af0cb2a49f1d6242364c71392945989099a1151c4d10d92525b4b089d1a2484a699226e53c468d10d90e494a921769889489f9b24c5250a11925682eceb3a45253723647c9f8f720e5b4539921c46584e8f74c43dc838a722a9484892535c244950d9484728649074e42a266931252568a48a91ca4a49c866a625986b8d92625d8154c9196748388c92924c45694d344b16b43ac56d2137a17a484659491226b9631290dc2a25daae4cc1b2de9631ae2ec7487d15230a2a55b1971764843731c0633ac7297f65c9f129145544b19592f24cc9e8cb19a53caf1a915b5147594e2b67b8909492b627d3913f15e2c67baaa17f1a2aba6213355cf50f72b65749483dd635445b5851d22a46893d13153c3dcf515155c4a4a88cd4fc334a8a2a1762064546f07e29c569a73ad371570f52bc668c70ac9ae648589a22b6a793d1d28385255529e2a2989450c94547490747d53))))
(br 84
(br 196
(k 9 25 0x2f86c8689763d47489656c32468aae1a21849e9772b61f47a8431122bc1249d53c2bc848931d64751b0c91fc3245891f1ea6683451f4a48703d3245da923342ecaf14915e0084b32e1b24f4688979763395b10947c2125d86c9622cc8f92227edf86086c8c92b6354609293423387e27a47c1bc5197606e2ec915dc434658cd16653c68aaa1493d4488a32764f43a4d927c3644e43711f2444489f62c2ec6a8670fa085364cb19a29e1c4c923eba84a8b31a24c85d8851924bc214349822cc6688f8b132c2247a8d127a12a5d8cd23e23caf07e0853d4658c91d6334a78448fe2ccd911c8ea6e17327a13aa7a3e0fe7491b145364c193924214f31e8fade10947c9f8d95442128f8a623e9d89e93156c2ed7706f0fa1c43d91f2ee9b82450919a2726c91d1d64ed570509064e45da5223e424669a2638579292a64f43f95b12921c4e84ea9e2c49d8cd23e838a489ca0e4c45292527a20e3f852946574818f5103304544d51492ec9f84ed731ea4dd21252242848669b2122364b3121224f7)
(br 182
(k 8 28 0x20e4c4b293d25246c758e54cc9f92f15120c5788193b48497a661a28d8bd27e4a46a8a39d63a40e257982394488cd2625889b87aa8ec38a3b4e2522c44f5311ea4259708ea665d4909312b6bb84cd1d1ea4a4a293f19a20e579091ac41c2c48ea6eab84a4648c119a424b2a8e41c6718e137524a29332aa294ac8af2e626e49863a624ec94897a7a28a5d4ab8c74fc4a4f520e8f847d312424a4428c712a3447490e1aa2ea4745cd311948d89e982484305070c13d43d4638c114221d0906908395d3d4d51422342e87d10e688838a13a4bb0991734841c4f528e4fc4fd0932e4a42a24cb0a1ea6a8a8a7a18b0655bc60ae621c529091aa4a44ca6221259897949334f7)
(br 168
(k 9 30 0x1ee4f45312a0a66a92913a3445d81ee2863e91d0be39458aea5e93d25228c928491d24e46a9122cc608cb05331c6c8043364588bb23a4c4bd12a3244997351c639d624221ca789927223e6c8c11a222c6585f2bc12f53cd915e23c3591d1ee2c44399a2521ee1eea995e47d0705d4f717a3a46a8cb17650cacb0a17a25ea789294f3349c8bb4dc4a46c93904e3dc891374c43653d13d474474848cd19253c8714f1b23045d864b0a4a5470b13aa364d10c91a23042bc8524215ec789323e3a5070578fa35e4749c91227c478833ac55c21d0908490e55d4f122334688bb95341c334b11aa0a4a8ea7a622ae1b24cc5d87f19224d470fa334eb64425e15e494949125e8811325948e8cb27a2746a895099344598688fa1a21b2a78c133453c68a12aa84950715e1393249f9ee3646088f8c13443dcbd1d220e47c7b14742441c8e9452c65dd5711b10953c3f8298fa1b26690e2ae7587b9aab987a162106498d130a2cc3f8c713a2ec31c98a7a4bcd54dc9d93f20624ac690d27a514911461c4249332ae1ee909290e521c3f9391d2448c108918e658d90f71371ee9e8ba8e52244c8ab9824a424d4f12a1826884e8ce2ae514d909f0ce6595e05bd472f48d87f2246089302e09c23c5e86e17a388cbaae26427d4f0871824187d12a0a664843aee5cc639d623e28a6c9211923942a8c124a3dc3e82cd732c45249293a6684a4a98b7916578bb12663c318d518e15e274cd23e3a5076941221aa324f74249094732e1228e890ae65142453d17324265c9ba6215e688a3a9e192344a291f17683812223a3e28e5d89c9624845f09119c1ee488fe0851fcc70a328a4c4a399718e53c83a520ce3dcd917311e514cb92f26e1226894f13728c1fcc72421628399a29e2248e8a12e640c5789311e4f4eb1751ee33453d571622129292f0bd4f49c84e98e1fcb592906c9125d89507d3443ace921d87)
(k 9 25 0x9088d8cd0530c717c498eb1946cae62ea9b84088e1929e84f8bd1c429228c4987f1d6648b997a4a4b10af0bd19a3286690e4a46c93d0be3586383a0fa4a4a293d13a24c3f885272364f50f5272242a28cd41c484292d8845aea4349e96511a4744084fd09494729291212c42c4e92f49c9121ea224849aa1092ec3247119a31c439a225223a7b8319762c44e88d26226449827c893d42ec8b18e19c3f86919a608438f50f53041c95703919c4887f1ca4e44dceb1393341ca4495e17a748489aa36423e27c9795719a29857a6e41cc913d17641cc70bb344a12044891d1ca4bc8493926212451cc915e4847b8d512130417c5311f55c514608d50be8389e8d931c3046a9a204751c838c91a22bc519160f5304668d90c14843ac838913542ecd11291b2344908af17c424489312425e851c4718219c839162621767a98520e8f87a13f304ae89127227e6a8f713940c7290d0bd5242f5210913644f4c712927a9885253d262648cd0999760ce498d9345a520c182475632fe4e41b29e9731ea3dd470d94bc3d44b2420de588cb92627a425371aa16248460837344b308e93117a484b12b219c8494510728e46c9793927a26e41c7a92f1d2514908bd17c51ceb15e5d83d5211d6394848bba9e4dc9ca521ca28e5daae2ca494488d51325d4588e52ba554608cd2de3a4b994927255d3f0299922a65d82ec8712432466ae21764692f0492f419c631a2244254b113732c4e54736543))))
(br 168
(br 56
(br 30
(k 8 28 0x4cc4dd030fa24c8f8449228897913f5143084fa2a4ccbd23a4c49488a96232c1226b91d484324670913a45684a8ad4241849913a122364424631ae4e44c99a17928a4c4949652f48ea1a3541392624a4c7973162a388f3acab8850bd13e578a3a3a0ce4093b04e1cc564cd304564339092cc3244a87d27e1924244c99a1b25e85e9ae484f70cb41c1228a9452ae47c6a91d15a4f451c6c91256c308a38d61b22541726615e9482712623a838b10af2f4d1)
(br 195
(k 8 25 0x54d372864c44a4ad27a2bc4492f1153444dd4523a23a4ec6b9391d6ab84a4425115754f0d12c40c742494aba8f83585792a494409926b8ad2724ec21d1f13a3a468849a123042b4cd16618b27a2b98e09f272425372762ccdbade109494aba8e0d131ca39329f9070449b22cc848d5146334f70639ae32c364af2123446689123a17a474f72629088492517310953cc9125334569631ee29e3351f1254bc495a11321965789b9a22e29e88a98b2de54c759251ee8e884a424e44dca792115a3a49f8d12d64e53b0609623dca793d24298a060d94fc2bd4507f51c4dd031a2206b19072624750d)
(br 210
(k 8 28 0xcb21cb15c4af20e3546093b1ee2743f95d24a35c638639d63349e85889127a41d111092cc2bc990d124a63c4992f2862244a95727a2f4a291b15e3dc759b218e9c85e8449b231c31c951321b2588cb0c73046682996623e5686c8af18e1b2669a215e9e86ba0ea98454d123e2a684a3a18e748274c74c4304b88889ae4242c4d9262908a294327e1f4b68910c74cc6693123a8688f9372ae3ac4c9332422c4514d90eb112424669731324fd1127226e424609d22ba4dd250d94342c49089d2123a49c88f21a9886c85ea225749c8d126243490ac21a231d3d09995d3345e8d53dd03)
(br 15
(k 8 27 0x224910ea20c9097710e2b44c9d64743645e9a24e47490909f2062c48e9125dc9e9d614c5687d10a4c48484a487344669920d1212a38b1354206ab84299a6586693a0bd1aa34466a8e32c6706713e36422c4886c8ce334479d628e9d9210e6608b31152b213f244d92a6494565392664a49e93111115a7584e8fa10a6a83a8c91a23098e10e2064cd1f2bc2225e9312724bc2c9530853645887509131c31c9d13210a2748a90224215a5e8c71aa4a8638993342546691d1aa5cc65931112869ae2422c5071210c935c9c8992062cc6091d2623548484799a41cf7)
(k 9 31 0x3dc6690727a3042b491145344324af0b893d40c4792953c23c6388112a758838aba069d8a997a29e31d311811126b86c8bd1d25b4ab8b7a2a24c27cd71ee4e53f1092e290840cc918e4f45e86c95e2bab090715a2f29c86ba221b26685e8c74c4334b309e92251c9d9532ba2b4d114f12f1a2c59751122bd091112e290bae0415c4998d75754f1091f465864af617ac68af0911944a95307513a2c44c9b72769e88494558c2129f912064a122b89f90e4ec639a20c74246895a2ba9c82b96615a18e345613344cc848b31ae8e88e8cd15e7b88ea0e4c44546b888ab24c4848d94842f4648cd04e18c608b305699a3acc70b34fc1f43f88727a7b87b91e1ee424890c7345036bc2b2688409b2084948ad11d2bac493f0f74844a46c88120e6b86c9216842526c9621b24c85e9d218e9cb221822b49084fac617a6b8b118947441d1120635412a6b98e1829c8b31291b22c86c9393343446c9321827486c8ba942142409211a22650916125253d315f451c4cc688af272ab8a3b1e16621c63ae235a345630c70bc40d4f0d112551d3f11f1635dc1788f57421c7587f126214358c111e32c578639a22cc6a91d19c28e8e8639d64f82bcd91d25e847cc919a2f4ae9ee1a28385651d262424b8a422721629093f35d7309f13f35c758890d93043652126218e33448a66252838a39a24750d)))))
(br 70
(br 195
(k 8 26 0xc72843e8891262bc364bd4fc27d1520e1426a8b11ee6b9031ca32c2452115a3444551d16613215a3f840c9f98ea786b1462144982b4c72ec908f704098e2f46505727427c530470d62ccd10572922ecd90a313a1fc8909097a444488a113e364af4243643f9392e61ac2989311e224568b314e7484dce51d23649c9070af27c45863102344358cb15a2cca387f18e6084545e89311e8493f1093425d93d1d227a608b118b4a431c9915943415cd904997a57856a421434251d3ac1b2328638d928aa78f70d623c588489663443451d13914c578849ca41c344c10e5484cd)
(k 9 39 0x27266a223942986b12a2f49088f20e1b2658c115e2b4448818bd166224b113d0d930458aee2922f44484c99a2ec9297913a2cd0906c98e7485d8d93441ae31ca132e6146c90d1d63949086529e0c21fc8911e1424a85093218e4249d20e18e4a45d8d72b4244759622125d4d509f28e60822c72982354838ae11e2c43054f20e6686385692227cac93d2662c4608d52cc2ec6c9a2eb82f439439982334af0af24455c9793f2b29c8bb15a1828e8d50d9112688e909d0fe24c5386397617a4485d9a20bd29d2f0891766c8a785311e345571772bc4e4cd0bd1127ba1218e15c23d7717627c8e92f3ac1cc5e853cbd12a1950923a2644e8889aa2b453ce515e176448a490241c214cb0d92c429ccd089434d76bc21a578cd0bd3043dd2115a4744742c9a21620ce509ae3123dc5d8a732e2546a88e9a25642f4890bb2b25786393a1a2668688752cc292638e526435c638d110e264ad4245244554f3a59115327e4e4228810cd524568950d72f45886693940c869451ca2bc9087289d1ae448284c70912f44c8b11821ae5791f0be32c4849c99a196359b21828e88e85934423ce90bd1492c29f85712a29c4fc4ed4f31c2b52120627e598a3a3e1327b8bbab617a928638cd4e431c244bd3543645d9a284ae61cd2123e184c09630ce244758a310a1fc4585e9762046385f0b22742449929221c5386b15a254394b116632c5244c8c12c26687d086a428e894a8a126224d10b11aa334d709e9820ce578d713a1ac4a89916232c20ccd14e4e4638a29a26c82ec9112a1d45189f1ca40c579210bb14622c408e54a40aa5e89531c598638fe122538494bd3dc4848505e906244d90d92746688893284831d09091364609d2d2955))
(k 9 30 0x29229c948489b25ccac94f0ae10a15cc911612135c9f2ca0912425ea7617635c9e93939452531024cbd424cf8e510a53c8112f13b51d1d13a1ca4c8849d211e2f46c9312762644e96208b25e2c2494328de3a4588d908628c1389527a5e89915a23c4845713a19ceb0424d72625e9aa4342f4a78731266888d8eb26e60834490a3a4e5070d71ca4344299a2360d127c5e90d2de4e4a32a619ccb13108f8fa29c988c713220e30e3288911d47cc29712ba2043948f14e2849115a648818ad1662ece92524446c8244c713213e2087b2a65548e8d50a1524358a70c7122354ad11e292658194c9196728508a995a5d8488990f453d210638fa244b309913a44a1212653c598909425748f90d222364c1008d6307b0ae2f8c611cab8f714e4dccb82f91e12c2c4a792123a5681fa0e0ae0fc7306390718c6f0634bc31c41d5321c2a6208ad21a304908e52720723646505947429c870ad15c44490a0e268cf864a9e4244e4d90654847b8a70e521c2750721a1b84889c9b2aa99a09a1370c62051514e4f4b595511e8186aa5230486829e63b4a624aa9394442845396b2c44349309f1921cc9b8a30c64744788915a2c449b0e0c94dc869b214731cbb1030b7992a388311e29cc387a1924ccb5a5e0d94dc8195514e909d63f8af)))
(br 161
(br 56
(k 8 27 0x1213449d8f52b29b907304304911ae12924c4f942264668454d13242ae909590ce35c4c9791928e884aca49427c8a93b4e44ec6091556c4547f1d205f1064ec3397a0d72f49f1ea3444c84f89baaa2f49488330422ccd04497a6492512119a9c9b22aa29e3ac64a524ec66925272474b10d11551ae909650d95649293920eae9311070eb4fd3d0d113b4a5470659b21d4568b113251c9c86c9921a23244c93928e2b5091d24f4838d52624a84fd294344349d)
(k 9 31 0x1cd2124a17c6b8833644c8d5162474484b88852c224466a920573651b1d24c45bd390b13942ba9b89da9223a728b79d61766b8358525612a6a38b10d948419cd11825e8cd4544c484a9e1b2514a691d2624946694f14735c72a5e22a4e827d3709f22c4dce532e51c7f0d921c2769ca0e2424244f9390ae334608991d21aca496f4fc364585212624e49f97306ca7e524668eb10e214508cb27651c304bd4545dca3a5e17a4ecad2ae41ca700da848b12f45289318c0ca539b232c2f4f5109344728519ae27e5c53916f4ec988cba8a0eb1ae31a9e21c35c68a0e2bd2913f23a8686c8d72e25741ae31a6e292868f515a53c292564bd161454748d71322b44e8f519aa39390c13944a85e8e52c429e0094228a6893110908b2f4758f515e43468a5221c3946887f41c17672aaeb2835c9497a1827289f9d2284988a71a22bc43a7a25e41c9bab610e10e5d874a8e4e49482b5091d6538a515e04d2bcc10c13546689090d14a4747294719a83829c9d884aeeb08d530a434838e51a21d6478f50a72c43451d14a1b26686c89f2bd370be176364d70bd27e2bcab8d110e3342f4a70c141c4ed3d0bd1ae20e608b11b24f468976c88345290a4a36a39151d24f4484d90674fc51d0d0bb29c29c5f0bb35c6a824d091092ec568b11ea244578c105f41c728a3a3a0be53c4493d4542ec448b135cbd70c1165790925251c3ad1d1ea2942f87d12a15e41c6c86723a5e8948d921c28e8a99a2526b8499aa2741b29094e1ae292508d10f527c318509ca08e4587a8ea4348e894a4a1ca9c97629e28a949394f58710728e13f2ec9b856a2a27c9ca124f45385754710e244a686b3644a86c962182728484bd4742f4f513a2943648493913e17c9289135c244d50e52643650d1213343649488f15a2644495727e4f451cc1162474668a5344394e96941fc4dd210a33448694538664c9795732c8d))
(k 9 26 0x4fa42354638d728a1ae5154923a3942425099a0ea1fc358cd1765148e982182488589320bb22a2cc578c12e247d4519a1aaa69792ca25eb98b08cd5247a89f89928e5142f4f54a451460b2225218e6092f23e2f490a9e84894836a12264d10e521229432ca73a42c42c52112f2eca28369a226455cc11113345642ecd13941944454f20e3d48e93d12114e5894515a344910eb107304e90c13dc14e5e8af07f30456cf71612ec2ecf513f4542b4d513227e29c5d98e3a44a4d1425c3060a222f4538f71aa182948b113d2ec528f515a252688d723a15e294a38ad1ae29d45149394176252d482495a23c578f70ad6fcc998235c7285d8f714e53cbd12a524524990be1ee668f509329268a12292424528b13a5a516640c3a8d520e3d44f8af14a3acad8e917a2ec60a222064fca4a7a17a9491d1a24347294514917f4a5211591827b847c2b4f73045385f23a35c6a8cd129264728609021825d8f508a942304911493a453cd142587)))))))
(br 151
(br 102
(br 129
(k 8 25 0x21c3a8ad13218c9f8571662455123612621c2a88d0872a51f0989624e82b98229e325110a99452aa324b7943152a3a660d1152244b1081275370aa8a5324b98c11ea1d4688285511fc468ce236444648a88b22b49091f1ea53853cbba8e4dc51cd113a294b893f13650d090471662a42cc509224855505f5848f9430a91b44c8179472846709986751c6507328eb9846ca3966445710c604751c488e20e21fc328ae2aa47c909ea23415cb1064a6eab810264936438a38868ea6884d8b129c659b216232e4d884aa22348693527e574999451255046c84888323a2c51b03a891364989095b413a8495a0a947420454a3e1949f8d9324f7135262344848ad266504e5)
(br 89
(k 8 20 0x4d4ba8e51750a746d6d13326a9c8989012722c99716d6241a50d0a7a6a428932668d96f0734044dc57135484484551211fc1eca73644dace5bc869870d25dcb285728a29ca3ad226236420c4d90110128e56c6746c3047f0912c4a90d9424524809ee2120c67a8ad1333ac5393b494126bd9490a93dc2b84d0ea4245393b10a8e819c5951d0d1404a926a4ec56a3e28e4dc5955515a39452488a021b25886cad21d653c9da7211a5393113349454cf70fe1a25251d18726e3647a8ad2229084890123a53c5386715a8f83f8f71b284aa22aa14e8084e996234428508cb10690886886996485690d959432d1d0d910a3444d8539ee4744195128e32d1b11b182344f50d942456cb08eb4ed27)
(k 9 22 0x35cb48672123244fd2714a24e0b23250111b2864fcd903b3dd0d05f0d92042044c99647c3f87d18c2c48d0831225e44344c4d712220c4d949132444814d420c25c41a4e3f99613a6089c91b132588870b132e294531854ec21c9306326c12e498f74fc494489b2272262304908b11326491d1361ee498a9996364af02f8871629f89a87613621c65a1a0763e82bd012940fa578cb23a29e418911922981d87d10621c23ace2e625c631c426c4988d0f620c3f8b5a9e28c8f95326e21ca12a40a92c46ca422bc609ea0fe2a44fcaf09715228ca49621b21fc9910126c8481c4b111f26457a3a27e338499061064246c87f136528418a9136608a111f244d10d7106234308752661492422aa4fcd923e6495250c142909961b23dcaf1271524cc34875102504a492119650c888484a90c91b4cb91136432c634344ccd108d14209b1b43889111a1744fc651a21368e9520ca2c854a3e13a0ba5486520426c630a113a24c6b99610288a0215224268890ac254c8d8929214fc49d390910e24e4579430ea9a8aa8d14dc3984e88732c46cf713515c6b962278909271621620fe8089f94126a4948d8d247c8113a3dc9c9092b426c4894e10a0c4a02b692746ca193b2625441028089c9429084e89311a578214a49ee59c9d8a32e6234a19211a24cc65a3a24e142908d12c44cc9c95a424e5)))
(br 100
(br 119
(k 9 33 0x2521427b8242a494530ec99672ae09107cd724c49d47094b065e8908a956c4f4ad8e630a1226b89d0f61fc6a96507d49c608a91360ec2f94724ab983dd212c41264dc98a5235c9f9392e68882a421c9d24c10a498d70932444e9830f66ac939ee3044fa760d75ecc3955049a5214f5ecf760c3dd7306e1ee0982b1551cc274eb09356c244b10b9926548a61774247ba3e155474568a11d626c9f8548f70f711d215091820ad4245093a948a89471490ea2845e98328e4fc8896762cc790613a244d70e52523ac890e513914cb107593b4a52507ba628682b8bd9ee8faa60e61267b9272522744244ea221ee15849af62c4a398317a47c35cbd96b23e2945e8932423945689893a49c830910e66094e2422ee8489121a14e8e82753b49c5453712935c5888e8d224eb9893a8e1091b4248eb28a2a4bd50c5544841244d32e2f5510556642c43104f61c4c4e50bd12a1189d8821c49104396254853ca95943dd5515a14e4d8909a28e84a9971a28493f1512128887288e9ee868488a92944fcb59d60d115a22453a3abc8425213043443f92115a574368528d1424a68c126a4c51f0aaa3a398106a7a3a47caa8a507f13e4493f1d626c8890a2763ac5293a09b4c475909495030938eb50c3599326e62cad84f4484a150c2f49517764c4287f22255cc58ae17a29cde95328e554428a926e05c35b0627c8f8f7143242b98508a190605c2147d0d62542f8a98f72e620c9397a444224a71cc1bc2f87324cbb)
(br 84
(k 9 25 0x1261263fa6e14c3d97307f4cc1eca304f20c8188183e829936a38349a20fe25852a9e2de9d88f8be12a518279471ac1bcaf0cb13a47c819061b24ec868e517a32c6884e8769388e0be28e939031262bd3f14324e10c20d331ec529850fe4746c8991025cc4a83491f2422545e8a105e3e893095344344910830428932bc258434cc8e88112a2784e827926474a187f26c27a939434ec274349010d124c5d91d1022aa48b06b3813d2714c50d3709311f4849a97727227426cd90af4dc9890940c670358910d232c9d89b4cc4e9311d64241789993b101274470a630a9b8a78372c411d5314640c9f0af09b0be17a8d91d21243472926212a187d0911ac2429f9a21762e8a98a6093104b38d10a6364cb8762ce4249082e2363644d88e1434a450d212ae2b6c992715146d4f0d913a4f88e8d10d9494a7a062ce4348d89329e126d787113e20c3da0210120c9d8a78b1106344933461751f0530a1344a321c20c2bc2bccb8ca4f51d0fe25447c8726a0612bc6c8b10fe1f44e8a312a2ae12430880afa4e4a553c0a64f51d1464fc17aa213d1b2b694223a0c232e41a9e27c4f5731b22d6508a527e488485292624749c93d27e84829e86823a4299a4e12a4745095111d5549482993e49c6593f4ecf7)
(br 77
(k 7 24 0x1311b21222764a95508a5148d87f09cb2e8ea0649c49c98a1a1d64749398211b3648509108520419c93a6642460a4226649d3d046ca4af663cb6842aa25949d90230488a021263646b92710650c4ea521228e9452625382327a23aa38d710e224299271424a4198359b220c224850530fe8089f9214249f08326e578a504f122424d1)
(k 9 30 0x1421452249123a5e87d2121647113f2b42f45511153c4758330a1ae4fc8129229e2661fceb0910911c51d30a23a5693b13123e2f44e8a7424122889492725148d91f1024c5550bd2bc26292a7e818438a1057244e514f11220c5081f49139427ceb24a2a6dd98506542456a4228a24453071133474a98af2b64dc91242594c28ad47c9d95d0ea534a4848a622669e8122498e24cca313e4fc22529129394589011766884cc5796b14f40c808a726e5cc9e91b4443ac4d1022ec9f97715315aa28368a89ee204418a72e64cc3f8bb2022b5211a20832eaa8a621514c4688711b28f81b53929e614808d12ee5b50d05445528e988eb2662f43893d4945e4488752024c49e92521a1fc4e8909a25283f93327a514e54d421234452a424f4489251214dca396712a2f45793f1214d45b53312126a81836471212485771210ce28e9983f9d620653849903424bb937474484d72761a22424dc9f15e4ecb293d2662428189517a2064dce50908a71fc5e90354c9a838aee4fc6ba8a0c1484b493f2b62429489d28e57492a1aa184057317328629c5d87f27204c399652ae51c0a750c3f8713121d8734349e890aba15e2ecd15ec1bc15e2394f5ec758730f609e2947f4cc4cc143484a32ba32c6c935272196595332aebdb6e1120aab98b986c8af1d64d45293b4cc3b0b9902b084a9732b404f3650d1c40ec7587d252584568d714a2bc1327a0a71761d9352e65e8d159c0bd10ead88e65c4848315e5ccb385f28e2864a4bb06d1b22645693529d3f029c4715e2ec378658fe51d4304f3524a46893d286544c7a6614ce5051a423445389112a4246a8e50fec18e382b95e09521a6ca9e26624a86aca112688ad133284275670af20c4246c8551221a47f0892f456ccb27610639814d551311c46887327e65d731ee21a32c5e935162202b98d928e2b63d93b35c5d8b983287f1cca727d27))))
(br 101
(k 9 23 0x121049a129490113a2d65787287a9431ca5756b2344843a9010e4928092485291b2a18a292111a4ccab8a73d4808f72044dc438af2023946f0a4a3aa387b8af4348f87aa2207150c849ae23a2bc60a364e43643446c8a724a444c10c24c48082e8174711ee9084b292444af0a110a3e87a97a10a364d72721ea4e82aa3447f3d45390126e5983e8633941fc6b94923e142908a70ad3dc4a89493e2cc2a8371d21ca6886b9b22f50954439417c6308d3648489d08d434424319a22f49c8b32942c5211426c87d2925a43653914a46c53c9c93a4353913e2b45388128e4ccb49491324344ea8a1b28f92512118c365771514c453c7f1d20fe72a6a0810bd0d9204204c150d2116b34450d470d91a23046b93943451cb30d9242528a2a6a2869288e89d12a4f4688b59ca8491b0a0a022024f5430e551c298a30a32cecb85182656c1463183b28e7b89a93e2fa2bc8e8a54cc51c4d49f2cd7349c26a9386920224e474528fa68ca990309e24c1546f0624342748e8b30de60cd19532061ea3448f89f51c4753d11c274c107a9872de56c9bb3e8d8175272bc24e8e8473942a69491f09d49c2f89ba72848949011d24e44d49995e0a64f87f2624248d83ea062cc3488493a13a1bcf506f08e9ea2f92623a4848d91f24a28c4994a13e294d925c2a68e87b1061394850314624c1ec1ecaf53c3d43311d4945083e8fe2a640cb9a622a69d828d3b2f646ca994f0d240c6307f49c1ea9398b2ee294b30a4a3a2a2908a124a2fab892931e295093dca9)
(br 96
(br 136
(k 7 25 0x9b31656cc19032aa67cae884a9ea38732de0fe30a2a6758bb3bc26d0d30e9c91b3124842129e8d114726cb989329eab8a797b59c99815d5714753c869012aa46c90833ace2ae9b9315b42da8492e10327e55c4b90126c6895e0ae90353cad82baae4f450840936484eb12e4dd51077936544a70af1363bd3b0a9936484f5)
(br 163
(k 8 24 0x245512124d8d11d2404a1a3a2ec7295d1de2ba5085d57b4fc4750d08510950cb09012a24e48e8d11ca67cc1850aae938a88e920250450a661421364351d514424284a71ee24ca794523a2a474951266434bd1332aa204a88bd2824fc49d093640b31366ca129482cc818ef424d58bb14e5451f04989b0972a50926654493a360d146c2748f8a74242a51d24e17a929ea2660472524485710646cbd0fe2844d83f85e84d9b22396649c2ec949273bc4fc670b140ceb)
(br 190
(k 9 26 0x19c498a914304a51d214808d124c4b93627c24c750688f71525747292124c7f04da624ed250890a91762249342419c2a44b2bc62c47453ace55c29ca78af0ea394a89451662b47a9213dc830579263d44b85e922424bb95713e126548471c426c849de21a29e6c93b2ae3bd270f61228194e19c2c8470e2154a28499ea25c5e92915e4244187f13e49c728b31de39826e81926224239772ae2a4a18ef24e1fc4f9d60759124246c9034dc4c48495a137484818a12a665cf50318be3bd270ce2066887a82ba4e598808e517a4184993927e5144e93d0eb3a4848d11b2ab8818f50eb4a468901127364470f52022cc68897152474749293164ec77ace1120ce498939060e25089f0e640caf04b8ca266368ad05e0fe5988312604a4fc418d121a2a4748ce4d81d89985e3d456c8313311c938af13f65c475531261de26d373dc6f13309d2a44851d2c22ae5d85d8a92ba514b691b0e249d0910959409a448554a288523a909eaa88499a2264276aa84da3a5c475a522120eaaa8913644a4e91ca4085550d0a89365a5211a226249cb293b2069c89daf21365951b11d3a44352917636420c3949304f9127b8448526443dd3101d2843a8e907b91220cbb0bb3440ae498e224e6c95e24e4c45693d27e55c9489f0ce474819d60b3594808bb0c6364948eb0915cc3649f1a23947f0f71227785d890a3a2769491b24e365090991712b43dd1d3d45d)
(br 181
(k 9 27 0x7a884a860fe488a19362644183485f1ea0be2b49b32e1367b825d4315c2b44d8e91325a4988909b2a888309b1ee3f83faae0e20e24b96711a3dc9124c23a55d3712120250c9f92919ceb0349121d4468831365785685f0f519c588e549c11c4b9de2760da4d8f51b22848187f23e2f47793929c7b9de50c5d901272544988f51521fc3886711f59c5084b93609740d571062765386c93b1de594ab93949c2bce50b399326d0d0a924e5b449c8316619c19c3495a0fe5385986326c394e947415c339d621a25c688a91ca3ac93a3625872850c8909b1cc2397b3062ce418499669088e9394248d85993f15c3d55309b3bc15c2392755c54c2a4931661cc3f8d913646c971533dc4748492111b3dc6c8eb40c284b391d434504989090af3dc9b93b0e61fd1f1bc54c4a44a4bd1b215e5da42212484d11512629c8484689763dca90a9a420ce75a0213d50c4d8831667787a9212122a50313115e544aa8bb1ea4051f1290a71b253d014342bce50630f7057344930449ee818830a91363d4b31d2136538318b349c24cb3a1a2523dce54745d)
(k 8 29 0x199112aa86f0ba2c4bd9893d4569394849e90109b4942a24994331212474a3a2424743f8a970c5545495e0ce1b2909373ac4f47b8a94244e4424b6ae20a94e440a3acb8499761652e240ca093d2662ec9323a55c238908ce424d109d9a2948819de28a424508a715a4ec5982bcd1474424f51de8f85552130a574bd9612364ec9490923a3bd27099a3a364a08f72b62849292909b49d0d08d0ca2cc568a108246c948ef24e514e50cb93d5c4a89551b24cc0933d4a194e0de778a18ae908424f70e505a53a762123dc2b8bd1269485cd212aea7853ccb9ee5789889b24a2250d0f71de2a46888d20253c2fa3e1528d87aace27e50ca685e8af0a11cd2106f3d450d2510d2cc6a89ca364252705485bc8950c46cd13d45549c96d23e2b53b0ad1fc23838a6229c276a1a121ea5984e5091664687b8813bc204868d125266c578a92024d92e157157224573ad8f)))))
(br 94
(br 84
(k 8 27 0x5d54f122484c39772ae27c2393712e49c358489293dc2ed3d2e63641ac612ec4287b2aa51c4b85903589f1744120620c20c7b83ea1225c9d8f513e37827d214742ec390850c427cd91ca176364818939ee3948e820d216240c614cc79472362e8eb1ea50c4191d11f495712443dc2e8e52120bc3185f0854dc4949706210921c4b83111a214d50a53649305d0da294248a8a4246c6c94512e3948122428e3e9351d64f4a78351aa3648e9620439764488313e474589d21694f47a94f4c425c1ee5d9711ca354890ba2141f43390223a4f80dc6720c20d410834c46c8ca1260b587a18d1d1062942f89f22433844ae603eaaa9094747c5c53d1294c47484f9623647113104f90e948938f70ce5d8439d2394a1)
(k 9 30 0x1ae17d090d24c44a8711462445790321a46c40d1f26629c7b85510d0a28eb10a4ec94aa247c6b8e26c811235d292665f4ad8a750c2a84486b8e26c86908921248a420b08711d6554a28a30aa21c9d89129e4a4d91a24348ea864082244885515e11249a4214e6c9622661126c88714e2bc8694a0d942447d453a424248853c4fae26c44095528e27a6b8909d62e67486d2ea58447cb312129c929b223686a6a09e8b10d24d4a3a8612452933146286488e91ee3191b39443450c2449a962909312520862ecd10b1091364a3094a861466c8f732611253a121b223a849210e635c538b115421290831922418ae90d26a27cb392115517651c849333642453113329c1f4b15cc2aa488b12cc252848849763dc9985510e162c49ca9382ed0921a4948f8e514e24ca48891d24d4a10950d7484418a127a09109a8a9b16488653ac9b88109128c9d89710a35cd95444d51f2924a43e8254d9294538999ea2ec989094441511ee2bd0924c2c54312a29cbc86926a1c4204e90d70e26c80368824992e1cc128492d61ec4197b424748870e92bc388d913e448224d949c35c2a8e5141244a109712227c439351b268846c13d1f24a4a4728a7424344890929291a284a42284588e926a09329cd9044a3e3a49090d1ca8183dc9714e598720d929e3a4449d609126e5d84490e1466c86b94e8485d832ada2c4af0e90871124fcb98d1424575291f42c4689ea17635c7a9494d44293b4448d0bb0929512449e94112531e1d64dc9ea8e5d8be9315ac499450891d69486d0f72d624c989752924b80dcbb34417c4393b17625d1f0871752240845688124492a3a0372244748f97124a204a39224a44b8d1294244122b08892e661c0dc35a8e3445189f2ed110373a414a4b94e84835c4882b976514a192923a1222c2a18d223a7489491112e21ceb11f4c43dc81424388749ca4284fd112c4ef))
(k 9 39 0x2bc08d3d4498af544aa95710e524989370ba549014745696927e05e42bd291c51d0713d49a95b13b29e4d49fa025894d0ba3944a4ad262285210931eaa284c47f294595090909264885789923619c3a89f1ca242518952ae4cca38830fe204528ad28a244848a149c4050d0cf95326626405d17c7f2a43693b2cc3a8af2421668085490e2623d53508e2b477a3e26a12228e1d4aa86d3d51b27e1ac3890914726c51d292024ecab846c7f49c1b85992e2344a88928621c4f83a8b314a9088da1a28c579b20aa2a64f4b9849c3583332e4a48d91f02e54ca90930d25b48f823066244328a30ec870a128a338338eb14c4f45713742421ca710d35cd908d61411a28c9a8d72843191d0d22bc989391223a56108491a7288e8a18d924e2bc50a422a48f87f2c44348493a10910a244a927a47c589312c255c809aa1424f44482f26e1f49886ca124749f044a424a4285650909125886b03f29c2c4651094f46144d0a155c2849090a254988a53bc2c259cb28849b220d271534dc4855706f2bc15c418a32668e850d091352bc670b388d23a54c430af20c8702f8ae19c1125496721c474d521a46c579260c642451a3e6885941de50a124a4279ae404748a710e1fc8f88491f344ad2ec0e620c4a9652a227c4886d30e55d0928e5084714e47c9e8759624e4988a510e77848a6a3d4a793b12e2bc388848fe112429032661a24d4d910926c2ecd513227511))))))
(br 157
(br 119
(br 100
(k 8 33 0x14e24e4f4348891622129c89ca3a5244754550c9f84a4a71ae4e4759372b6a984745796f2b65893f58c2a64dd2927e51c9a963162a884e52913125284a220b126eb188711229c93a3e0eb08910c398a510e56c488a750c3491f48427435c5388b4a429d470eb494c99a72ae4f429d0908b23a2751f09d4dc4a47324c4740875f45396f2c4ae93f14a4243a8ad091224608d518e2149b89d51ca293524a4850303296552440cc0873352a89a330a07d40d1d14e64c508d7524438a52e64fc5447312a29e208224af1ae18d8d15a23d2109355c2eac2aaa0e6ac95b03d23a9b8a8872ac2a98a488915ab18c09032c623cc78a4a8e55c9f8ad2b65546ba72153242b0881b1e424a493f2c64f53104e498ac624d1d12135cc78c113a57445873131554474b1893424530182b0aa6368852a25144dd214a41aec1a6a14e47490a4e2d2244988a918222ca292147cf7)
(k 9 36 0x93813aa199b29a2049f9853044f44097f29a51c4387d47c535452a214e9c93118b051450cad1a41f9823695323e1652909d254a482cc4d8de1740f6aea8e2049889529250ca10a99ee57a124d423e58caa8b19ee1ee9c8ac93607b1a4aba8e684ba8378369123dc4d90a6086091f2865094915e4d5250508d2528a195216650c759391251bcb11392ea5dc988732ce4fc549ee1ee568c72de608810ae29cbf9550fa21c758b315e5249a8a51d28181889898213ea394f109224578a39624d43049fa5213ea88949852e69ca2228e2229493d09d2cc40cb110a2229897523e254275491321d6a88a928a1f4438ad3540ad162514d396f09b29d7f2ce55c639371222d6424f72e66091f29229521058afe1ccaa8c7344484182514ad9c5292504568a750c639091d2264548f713a949ca18e584269450ea50c9395111f504988d51d24e4909290a52cc578851ee8e8548e524c122b19372fa5acc69471250392245fc818850f758ca295a1f447d470b4a4a56ca894928a4f9431432fe51c59a523acab85649711e2344387d089204508a5292538af424aa8b19a24d498847d0924c638539292c6554579d21ee5488f8f72c44a493839844824489294f7089204b28a914124ca39810d9aa649d2914e14a74a12212688549624c463a3a1271692a5291d27284251f0c129d112f42c4d7))
(br 147
(br 144
(k 8 21 0x4f90128c2b93e58847a2a202c18d7068946458a71b21b263ab627e3198f0c6901101514ed9c3116b9a3e2b65d48488b4dc4fd673560b14e4728304570470f6104cd26a684ac86c93e32c4da0206d56d151395d418218c9f1ca4e48f94e2028e87286f12222c9c91d202d99662c24e4a094d2ba244ab8d719223e58a4a13e1ad27c23419c43ace05d3049f6ac13cb11ac758a51ae28c1accb192035ace304648d711e0cc2b89f6ac3b0b122c304630630860de5896b14a0ad05727d5114a0c166d5928a948608bd56c1d4670b135c22cbe99a32427cd905f08e1acbb8d90ce27cad8a51d6b3b060a515a4244293911a458949093048084f9b20c922cd708532c32491063334a750c28c608e523a4a4c18519013246b9373dc09aab6bf93e574ab96d14a15927d730ad47c5fd6715b4e44e413ebe8a556cb30ac98214eba98e474294e50d93442feada024a533)
(k 9 25 0xc1454a6850469182204c715b344998a91122c422a68a0e14a8e96128e1829c8f710922a948c790925227c5fd332bc2cd01173094aaa5653311f60ccd894b1a50c25268ac60af454ba9812d247c52a3a252364a71ee35c4cc9494d2b66045157319a58c56cac966728345432ea55caa94d12a27cb98f723e1ca99992063b0668ac211f514344b30ad9a28aa021b21b2ac9334942aa999832b6254b58a7083a66648d915b35a929432029cace1121a29491f2a22ccac8a90c08c14a4b124a1a26c848a123dcbd1460554b34e4b28bd2d22bd2523e0732ce35c4598b14a335253dc36444946534a888f8a8a12a082f48fac6948578b0a52648a396d2ea534aa9a21a2a283dd5b2aa534b69412a25d4578b128ac98ba95b2528a8244c115e2a45e92919a6ac5386302f94664a0e2fe32428db32c680a7e2726ccb186092514e454424aa96641c58d411ae14e5cd391410c94e53309f109324a931c324a29ee0c927c891292c44e431d09266668598d0820563494468a914147c1598e0e6c58eb0c728c31cc18d715c24440929282545330c7454579b250c2b250cbe9b21c48f91528a1ee508b12a222aa0836492912aa832a520c66b8519251925546b945162b0858d093d48397a10931cbc89eac22245055729a2a4589392524cc7b945159192839ca2863350114510160c51cba9664a49b89493733a56d6329a55c3656111550c998a0899a52839a2ae9335157f27a51c6b9732c64f8951661963251f11631c2668390134434491129394ab97529a1a2ac8cd04888fad6404cdac6202b99830994ccc99a70d1564ab94d0f53dc4f9b21621332a5294e44a468ac218e196192639773644093749535))
(br 154
(br 138
(k 9 25 0x14ccb0750a6488989111625e9212062424e4cd14f2cc252838eb2061cc5998e19224ca18b318e5ac7b875a8e4044e8cb4f427e54d4f1ca2bc9485eac62864a4b19ae2a60bd7328a19a252a3a0e3a48091a16212254c4c89893a0d2588e21f4650cb06d3246688f1d22626395a242132808c93442c447992488e527e5cc7b85e8951b22342545e9166b858c5325c4f4a70d741c254990c92b44c49d0ad14e94864a8a15a3ac731731ae6387596617a3e8b39530c92b44450728a364cd0cd1ee658298913446306595e344324bd0d9192b18a9a721a2a38a3921192394cd0cd08714d7328a13e244324e512a3a4a2a0e13a29cac9291d241cc70af4f428e5e8cd1073249c88f3ac2447588d0fa192638a711e2cc324d11944a44e86596224c468811ca252364b197a0cb6153709f69c5253d1215145f4cd0d931cd715431c509210ba93f19cd92862a64983e89310e50cd10cd58c25c838952722cc539371ca4a4b10b11664e89c95e18e4e4819592c62b4a18b127c69c69cbb8e64e425419c7341c47899a7e21c2929ca8e26631c478998f654c43a9e1223649f0931a25799240419a319ae3dc9b)
(k 9 32 0x2bc4fcd90bd1524cdab27e5dca88cb31228c589925d41929eac62ea54c529ee15e9494726e514748ad0a919680a3e18e2bd390364c747cf52861264d8d708f3acab85d4d595b2c62cca928e1b26388893d152ae863a7e2d27a84ccc93ac568c89ae27e66899aae336ac8e907b1922c45488d19154c579791472cc325290d93a428eb099605893e648649521b46688b14e83a7227e162548eb1265e817a6c8b14a4f726e92812921ca9a7e8f9472a24f4bb84398e23e7a90726e26cab9a214f1a22c4949614fcc99c333e55ca18eb13e27e4d9114c455cc496b2a65fcbb98515260c4957915e4fc4fd3317a3d4569391ee53ca295140c7280da6ba525d46382f54f27217556cc708111e4f8a1a5214f61ccb0d7286ab9b2252568910cd27217a6c8cb4cc2c4949ca25239431d5b1224cc365573441b2294d128a544308911661b46b93914e4cd010d117f0cd564ad18e8f83d45286332c728a10ea2b45188b2ee2c49f89f0430e522cd712240c4d9ee0da1b22bc411261a429c610811b2318318ea2441b44a881266394508cd11658853d5332650ca291f2665a4ab9732b6298d115a2b64dca193117a494b98d115a0c652875266ba88f9336d41ac889290cb584478a712a2b42b4b09311cabaaa23064fc4dd2912a4d8c486ca7247ca89520da2bd0132521))
(br 168
(br 56
(k 8 28 0x17f4247aa9e18e28e2b4688c9424578bd1ea58d1f2862fe444ba9932c250c4f90130ea9831c489154fc5ea622864c4d712910947d3715d1ea33448895152504b093712650c9ea0e2622d28a9ee55c084922564748c94fc80a3e64cb59152ae5849b9435142f44c5153ac15eaea721a241ca08bd2ba31c9e89f32651c9c9572529981624a93d19a8a8451152f46a8c1112364548d12ba818a18bd04cd4717d4c48497740da30ce41c94868a3e35c684a393928a5ac949093dc808238672de53cb3474579111625e96b2522047a8590ce4c48189b2122a44a4c10a317a17a6c8c688130453d3f27c2b5330af1d43dc910972cc2de6c89112663cb595726653cd122a22a66824c4487b8933054f312164658cd21235c8a865a522cd1d0c5a6e5849f88123a2b46b8cb2d63dd0106695a30e608cb1ee2f488a3e1091ea334d931d21)
(br 70
(k 9 31 0x7295e2152128a31c538f7266274758819b24f417a90a2a17a4dd470609094a48aa2222251c589ea22a6a8848c73444248aac628e345010af32c6448a99a41c4886c9ae22a9c8338b193314e488f515a212908af0cd4051f081ad62cc638e513e1a2a392936654d1d11121228e8f95320e5fc51d3f1752b46b9010c1394ab888a661529c8a99472028e88ea0611d3dc4f8d92fe534a496119629c474c728647cab8d0a6e2025ad591092b44cd11485a50d90c12b43d51f1d641c5793d292444aa95d19a23ea385254745447c8aac62aa322a396336a54c9b8aa9ee27c910ad0d130459911404444d70b11372ae244c112658ca38a316629c668cb1ae41c639ca212445391392525aca9a3a23a344b595928e81b0e0b34fc8a8bbb26202a98b79154dc28d8311f3dc47d630910914446c901524ab86c9d650c58caa9014cc365391453948182c48912232c42857982174808d91522043444093e4452109f1ee29e4990723e55ca395347497)
(k 9 27 0xd70434dd2109f02993e15c498eb4dd6f0eb5143d46b14e4e45dc6a9532928488aa8e28a4c84dd212723549e8cd28e8188192127a354a295314e35d1d0e541c54c5396b13e31cbb94310930253849a5274c3784715e3444baa6398728d12aa4e5571530ac55c589092724fc6a94131e36427d7f40c126398871a235d7316615e40c948b322a3544f96527208615b0613716624d2144440c4993705e5dc4fa9e27e4a48897328aa38b4863a62b189888898e4a4a3a662121a2a395513e31cd493d09353c94901166352a481eaa65051d09332644453d332864dd0726c4c48e880a4263c6a95d2924246c8d712a7b91f0a991f2c64a4c91d225ca186487d19a214ba94523ebf8909371d25d46a96b10240c4993d23e448b18ce122574a4aaa129425471ca13e2244c8912823a4a18cb08718266a021213dc8092928e999390b117508f324f7302554a18cb27a2fad187b9aa2cc19f3dd4951c24cd11a3394a281e9472722cca0a524048f95347454c5052111d5ac8495b2aa63c6887bb0a5149b94727eab87b92927e4cd071092741048f8e931c32427c9b1ea58caa8cd2022642249127a4a4a3939364a9)))
(br 182
(k 9 28 0x1d21621ca5395b0c65bc80a625049495d2923346c9371d64fc16f5251d2d255c8895918b26e55c6395b068aaea996f14963cb9a6223a5254f2ba1222bc99898aea344c28d50da6a46c95d131524b394f4fc1a24d95d31244418e4da6e94a2a286a28bd0971871ae74cd59612ee5bc63cb58ae136338b793e69d4f0a79364383654f31c324a706b8e52c26b4528a750d5709b31a62c5fca720269cb096f4c45fc28cd70c928630468a2a30e948b30c922c26cad1612a655d1d1ca9b894ab69082661d4c71ca22c3e8871d635d1528a334b98a31265846594117a3449b8a1a3a8391f0a7864a7e202a18a9a6e0c91a4670b7a86c88b39960f6ba891484a084ba66242988b9aaa58c1ac609532b621c8093327e19c9f27a26e2ce99a3a2664750319b23a5149f96555c26c4f98e2923224a51f51c4fc8ea0e394a953c5e9572b2554a395d14227c648d91324f45d51f0c93944850109923a59d2915a534b094522a1572425484da02574475530e64fc5e88e9ea5148a8991923649491f0ea608d71032ae514d50a941c669ee04d9b29996120e27c948ad0c74442666393f3044a8f515e35c6a8998af13e4a4cb080a825489993f3acab88fa6e1527b86c9572f43051d1492c24dca294139462c749451aa2f4b094126e8188e9a20d62cc668a713f29e5bc949612ee294304d116647c40a020924a46c9620ea638bd0a7a526cc7ba3a2ea282a795d2b2548539011ee1d4578f523a4f83a849982184ab8e52b44cd114848d)
(k 9 33 0x1eeb98b388768cc98671165fd2115e54c48459d3949427d3f16540c6a89b094a4255cc11451b26886c9662c62bc9b91d2f2554b28d12124c46099a2129e8ab89339429e3dc329b2684b295526e1c4bc94523a3048489b1a24c49e99209f1926c84fa525ac4c4911ca4f4b109f9b23ac8193719255c7293a1662427b9372ba54cb295527a504b18e940434492a0e1962e6b18d117f3243dd3708925caa93d1ea1924850913f51424c7a93d196338a796641c8ea3e23a4dc6a96926209296254a721392aaa39828e8851422a4669591d2504849532d25749b8aa9373644c49bade3544ea061ca6895b29e2a64e5292022825a4394a9ade5acad95916f4c461563109262ab8acb461429c8b3a8e26214f1b228457afa9c864aa63469b96f40c244668d70aca623646363c61470c4dac664cad9592aa1a2ba8d92e64e4b4953524304808d52b24f44a5492a64695d4542928a8c11426442b9692b25847489d2b629c818e527a3649c95d2a62a684a8a0ae2de59c27d5d1b21ac2b4cb2061675bcae97a454a98bcaea9b83986f33461d8f15321c08f22d392fe39454aae22a18cb996114a2ce9489313713e1b845a0253cc909490113e454aea6e15a8188719c34255c648e55bcb58b7a6e21cb3aee1b255c728405372b45e9291922725494956c1c42f5290b110a254928f50c6284669b22de27c219920c68089b063394d70b11923045852921215c5095b11a334659572e653a422ea0d145472a8a1ca9ca0ea184fd2113f47c4f93111f4a4838c12124f48e8b331c99911))))))
(br 163
(br 147
(br 153
(k 7 28 0x31cc29b2605251022c46a8c1282264348852d2564448ad2863945e96d29e4549488a9a223a808cca621514a46685984e4b1922494ca86927c0e96525207b4a56d19a6c864aae14a658a882a8c127cab86b2f21a4728a519a32cd10c138a69c449430d91d64f8c92f62346a97529aaa8b992928a474668d50fa2946590a13a14a508bb14e4a4658d14c465c6c95d09f4e46591d09f1b2aa8d54050d0c597d494f5)
(br 89
(k 9 27 0x594528209313344895508f2d21ec3f996344366de9623555b23a26c13f46c2aa8d90127e214d9026d989b13513d29e2b44d98e4c486b7a01b8560ec4d86f18ed58431623546894232d6b13527c10c2151b14e5e8bb8364855049c8aca622829483f9622ea4e4b596921a5742991d40460c1b8851ca29c4891d2ca06e364429822f5090c10c7364808bd2ca14d551831224f8d50bd3062147d0bd19a2948f8d93444f492936bd8528bd19a2c42148094d47c3e8911a24581f5091350742f6a0b0a3669493906e214f51251b24543650d18e2f656c8a9c70a62b56513d2b68d8584d95544d4f53ac8a9612b653cd923e1f4bc88f8cd4047a93d0ba8f52f2bda622a25e8584d94d4ac89fa722028e88f9de17b434e50d92f62f67299621a6a89a93f1012b21a44c87d1aabd8eb1012a49c98e23a2c2d58a2a1a47cb59a222a2829285a50170c429592722f4608ef1ca0cd5950d0a13547a8b290d3ac5a4b10cb474430ac982544b09690a106e638b2aaa3547a8c697a3446ca120eb3045289118e1fc2c4bd0a93bc9a90d0a94047a8d127245ae61a22c41ec3049c90924a4f848a6a0ec808951622a4de9b21f48e8a50d9334274528b123a1fc3e85286e658689aa0cb1a2505353d47791f09f1624c41d97523a3545287d08b5a4bd092959304335011521f4508b08d927a658f517b53c3358d23e3bc6a8bd21440494865a1a3949f86593224a4a42f94224a9c86f13d4246889290d23e6c8ef31d63)
(br 161
(k 8 27 0x2825849e97916255c6496519a10946c649ca2f68097311b32c2f4a92b253446d1d36a5f46153924a0c12f4929aa4c49486585d942344e28890cb4e4c18c193a13e4884f2ae0c6404a70c92f42f6759ab27294a1a1761092bab097a2a43057d21a2fa1d6a8a522ca4e9732721aa28c224b297343455d092844a45e87d14a3548e9a2129454b13bc14d272554c12b26f4ca92910e3366885f49f24a4a48099210e5e8cb1d63350d14d46c1594950d5949e8b1282454849b20bd46cf5)
(br 81
(k 8 18 0x15d09d24a5d8cd1624e49a95119226a8087b93e4344345e8c7083424a89b21424d4868c0a520c9454548f72f44c525139404574358911252624f4a798f2f41ac6d2ae335090cd2642446688090e294284d147c31c424c9202334ab9150bd3bc8690a10e29e564370ecd120ca787f27c5881d8836840eca0a6a2645481b94a4046684c8c7089434853642f465a3ab195514f0c91b22aa68a3e56c4053d031d3f365251452fa2b45896955c49579135584544b49611122a2d69571aa4945da1a11f31c4050d1961968a8bd15523e68a6219940498ab226a0f61764fa1a2b49e88b4e432c42a3a0fa2646a85e9528484248e9765544f8b13bd73)
(k 9 29 0x31c2b46d6f5d71b4588ad1a21f4b494f2f61a43f86e23c0dd35063baed08638d71ac26a1f46d11b344949ea26a5a49f846a1aba8548cb2a2534c586f14a4a45688f1123244a48112a2ba688671b28f8639ca19a32c7a8562f68e88b0d13bc2442a4ba90d12a46c928c71ac6c86703a1ec4597a1853022b4b98d15845887d22a2c21b2c5a4a2ee8e81ba620f6658c715d3d43f94f27c1ac334e519247c6086090d4fc47c9111613e26c728a91a21f4c70cb3d4779320c126418286aca394658f523e31c1b42729e13ec587f10d1521fc430cb18e4684497a0fa778729b71ec4a51d2142f429448a3e5843e8cd2023d46c8bda9e3aceb87590a23ecd92512556c5849ca1a3245fc3654d24a584a89015dc404ad9a22022ee66c8688d5747a91f46c10c758f5272404668d924a5dc2791b0d94343bcbd1ec1ac689011b29a88496129e404d69150d94344d8a79ea5043d98f27c2a277884aae6151d080a7e4d4ba8c121a1b2176eb9010bd304648639962443f9312d255c7a8495bd2029a84d4f52ae6f47b90d5dc5dd5b09298e5049897d21ab286e1b224a4fc988548670fe53caba124348a86e5a4a088a1ab1961b95723e3d8a792515935c17a6ca1223c9886c9354f41fd150755dc7b93e13e11c4c45f20255cc587f2d253c2194114f56cd104886e8e8dd864b7a77818e9f89e8f5236bd89f4242c21fd094544e8992720d247c8e9823dc1fc8fa5213f424b09852721d4a88a95a46146891f55c6b86899a252868949962529a8b491d12a1ae23dbb4046b0b09814fc4fda50915f44fd1f18e1fcab94f0bd0674fc26894a1a55d5b08d21a2184a50d29a4556913d0fa31ca790d11a544b09de2123bd4123a13e13e868f642ac641955)))))
(br 119
(k 9 30 0x17a1ee394818b3102504ab8d117a21460c7ba8a352515092a25a494a3a17a6b8c113a212888a70639a226e4489d10a2645088e9762a26b9752222229c8888b12cc5bcc12ae5a4749452b28a93f0689761612ea524424bd1aa18e9ca6e35cac8c145445468a3a22a9e86094e14f1823a4aca2a5a49c89c9922746a8bb08f35c52a8626e7b853d6b4a5311031a29a831d15206294b294d2ea62c2ae42975182535450d12a25149b92929a3a51d11d2623e898843a2a0189f8fa21c7d10e15da35942451d0a34dc2986053d194948a70548bb2f43d8c125228c53857224ad88eb062cca0854aa617f27a535591a2bb85488717629d731532b44dc4fc6b2522b49894166c2e643953176eb8448ab9822ecd98c76f45dc9e87f1465cc649c71662b411c2321408eb18448be3458b1b324d091091091574c481aee6cc6386488e10ea2aaa8f88ea1a142444c185753713d4fd1f1095444d9311ae3dc425390c5a12b98b29d6012c6081d5ecc68b32c62ec074c70fe8493147cb7aa650d25)
(br 154
(k 9 32 0x5e432488aa232c508d727261caa97d342644b8961302234498b11d21b2274598c730e22c4cd3f14234465a525b47b94126e40c14e818cb17a1143487b2ee5544f9432a2495311ca041d115d47b9912e25a56d0cb344ae9412664e4a88a48ba9a20b3a66669614e4a18d917a574c39410b34dc4c89f53c808e91374a45d5310a305da22bd856a62264598d10ad334659290d713e6c8e926614935c6b0d117a3386ba02b186892921c9f8989750371433248893629e4796b0c71943e86490e1925693f27a15a6593909b3a45ea061512fa648b097a22c569311294dc262649392c2818888ad262638325494042b4498b12642c44888d15a7485a57d26e4a46b8a71365844c9b21223a4b309c96220664961122264cd3ad15068a2a4c4748cb206504b99572a62069f90714a2a5450ab8d38b160460529322444ad9712c2505251324c4459872ba50cb48d128a40c839ea0911155dccf95713a2eea287d0b140c658b9aa2988d929e00c344535030d62b4cd14f41c2646c9ea8f81244897a2a23e93914a25c6589d0e22844c84a2c4a294312a394d703719c8193316624c5485489b0a92f42e90d1622cca29392c22b4eb027a6bac66cc6f5530e226c252aa2b4599331772722b4eb0fa2a48198e196136444b116354c1b24da725141224daee2b415ab19451634e4469550725dc438a966ccd129272515070b89b2514588bb1925a45e9293442742c22a9a71622ec525bd1610dc759b228ace8ad0a1444a195d0d929250d3906893233432d392a46040dcc72b65c4ae871152928524c72526b85497a7a8499451962f4e906727219a758bd0d7194b08b68d62b41acd109b2c2345771523a4a29075051b)
(br 168
(br 141
(k 9 27 0x10923a8194320221a5246c83551d40c3acd990d2c653cc70dc388648b31fc19a468c722c3347a952103292488b198e35832466854afaa4ade15253d070d107b0be449391925dd63424424571091ad40d4f0a61225dd4308f8c917a848a72026a86a94f2ce2f4931ad2924d9651620c7524eb14d2ea68cb18b12725988189b0cda12638b344422281977162454758bb9664e42c4a90d150c31d0920e6682b85eaca1ec6a943435370f52a632c888d91621b244431d3913253431c9b58ca291d35c0de2b4638a140c8488917a434434eb20e1326b881a3e20c0f95323aa08334ad2aa2aa688a2a02614b394920e5846cceb1ae4353f2d20b32746b9430f52a49c9150d71eab48c103fa922a4a78d936650c589391822cceb0eb17b31c5993910a32c8f907574555450f51362926c9153441ea6886aa3e2b49c8449152ba4449c96154c4c91d4245853f4a454c5dcbd893342534b8a1241caa96723a76ca09c708eaa6758bbb061962ecc093916631d4905e9b26b847d091669f8364eb4344a41b27a8c71d24247595237650cbd0bd2cc224a1aee434a694123e4dd631b334218e8494310915c3559530241c3d51d1534fc2cc93306c6a4a08d334335530cd34454d6516d4fc8889c93f20ea48a4a9e254364a49110fa514298d519641c68889176868bd05488131c365492ba2b454cc11622724a8bb91d34429294a862fe5e94d3d418e1b8bc8c93344a8891ea2c4488a92aa2f4324549b2152a190714f21a2249f9071522f4c10c14e44fd4d3ad33)
(br 143
(k 7 21 0x588a90a9162818fe534c888d0a94046c99a4445b456911132a089f8a6152838a99ea0e2658890ba97f40d3724a4a42a4819551b217a688baae61c42f4832d226431c4a4d11fc554b3173324668b1881a622ee94842a4a7a8688419ea2a6ba8e9132cf85e8f512a364668d118e324cb97362c40c54c4b2e6206b195a8488a9030cd206568f52ea224469072825fca696728a4951d0a48555035d4d994525262d3111a59cae91120e5054f)
(k 9 37 0x2f2524272abaae584ac9991462cc4f98b2722c6cf8c729e63c53cba9491a2668532ea2eaa48d50fa4e45d4e550cb48c72ae5557b161475150cd115324870a1992254a695913a4e46a89918e304599553ad310eb4a40a19d631cb08b340c65a62748b29762928088d0cb18e6b86a96f2a4a084f9314943acd90baa2a7b86c8eb0d94e50d0c11b20d93343349b10a27c6a455d734c46143399256465c3ad7330a3346c98e2a6568cb0ad0ca5ea4a17a448d106a49b40c728bb17f344b98570a92f44c57511253cb3849a86494157134b28d1264bc9a11125545d8bd434554688a1939435412024a44a4808b118254c684498c9112394d115a65a3a16d434588c924a139434508cb15a3a4c7a62a6a662ca302ba868ae6504dd8d91d25aca69572c235c9892951419631c608a717626e3f88b0c13ac2ccf72825c444899a521c45ea4a2728196b0912a66889291a2063445e9612ba5a4428cd13a36494a86514f506582c9491d232c6c98e4a4448a497a5b45653720225433248a1a13aa796906c8e931d4d206998872824549c8d7444098982324948539b22f446a4a505331332244c4649226eca684d889252888ad0baa4abd9592da344439152c221aa296b27235d3f04a4eb3045188510e1467b8ad1623526495928a2e69f89f9ae286668499ca254395151d223a688a4a6e1a27aa0e15304158c575432069b8a9afe5a47494d2825acab892a722a6ba8d128a4c4728991065242c6192a18baa725acc79732ae5946a8851762f5312825c4aea2a4742cd3f12944509)))
(br 182
(br 70
(k 8 37 0x4248894140c5493d1325e4568d517635c5e8eb23a2cca288188198e8485310324c19a819821822ed5d05da1218ce54dc17a849d222aa98849068d9592ae0a48bd18e9e9731aa84821cc58d55eca797530a5ccaca822067a87d14a1ea668bbaaa282a2a3e10946c365491d2564ab89ba2aa181b29ba12444528cd14650c46d410c7394ae94510e564ab9a226e839010eb19a2848197311d5546c97129e55cae9070e52028a9110e55344554928a3d53304f487206182b98b314d58c5894947c669851d641c808669365846b8d14fc474759114342f45983551b3d44f53f13f584634609a21a2a19370d141c4f8f72922ba88863a1a23631cd722a22a8e8bd82314e3dc498973525bc1ae8d96b0c7a9e5ac7b94227c31cd9574a2850afe67458caea3e23658ca28a9a3eb885696113e3dc4d9634fc3447a9552c261cb193750c47dbf42529)
(k 9 34 0x8193330a3544c961244609591d21c4439672ba4f483965202364659552368a8f508aa6e8494f1d60d14544c9792361a2a482c668a2a9b95917d4cc1ca81a82404388819374251d1311b286868915212305290364528711ea949032fa3a47597546ca48e520e4cc2f9310998c642494a3a5745086ca1a55cbd0649034c4848c13225e4b896114a434405412ba554209591ea53c8394d3342060d226e64a8635cbc9111aa5645989918e286608a19263a48090d4c4ab82a9030d2354608d12220be55c5dd750c140c5d4e50e51d4355432fa98866a9e262748a4a9a2e6a08a5068982324a0901474141334b29491a2395314347aa66033453893454a19532f2505314dd090c9574334d91692c661cae9612d652426e688c718235cb4a2a434435434a443545069212294b59551ea574a29571ae524808d92527b8b088ea069e83a4e5252838ab8345752e66ecbea6269c7496127a5048497f29a5ac528d74fc1d6594b114a514568889ea4f4b48d523a19a4747a9821ea294690d931c5e499b1a14e1328e8a12ca848998d93a4304568bd8d914e638b11ee948b28a09b22c4b39691d62d26a88312a3a4639012a6d38a98d5162174b290327a4253f03198e474868b135d1b26c8f84c4689010b4a023388b2d650c4cce526e5251d1ea0c11fc5d83713e26ca78e51a25fcb795528250d091092824c4f71313346c83650d11647cb58872923ad2920e16b424b98e51622e6668d930a3444d8eb21a4cd3f12934e2c46c90113e32cb38f733a564bf97530a334a78d114a50c839331ea4355d0b9aea4a44255729e404689071363947596b266a288493d1672e25246a93f2ba1ac3e88721210e3f868976948e5149244294a7a822524d8849821827483f87b3ac3d4b11ee1d619699a0227a3047a90d286524aa85d88b4a49b9752128e8ba899a1a304cc880a8a3d48f90910e41ccd46ca9))
(br 161
(br 141
(k 8 31 0xa5196404a098f3946089999a3ac52480a1a1924a8d713d14c434d90a4a3a68859cd13d42a4758712f4324244c10bd424478a50d935c35c43976152668a48661263ac7f1293d45a49c8f51c44a45dc53344394a48759492ba294bd2d217a434d90bd3d41fcd11ae219161ca3042f509195364524cd0a92ec3047f1292ca424668e22ca4d8948d935c2f4f51492122f4338cd3444f0a48bd4242525d9ea212c89651094941b94f0be26c35cc9266192424eb23a274475611225e8710ba24c1b94f12a2745685f132404748852ca1d66c8d71363249ea2a08f2f4488f51b217c539821929c87a83697a6586890922a29c6b98d1d6364cd16524a5dca78bd0bd3ad0d060af63344247f1ae26e4896911d4cce518c554bc9712721f46a98509122a8e87f14a21ca488e848ac66ccb895d38e654528d92aa64843996109504d0aee212a78f529a1091392128e97115260a7a27a5e87a89ba126889c9d25a503)
(k 9 32 0x5bccd2921927588b13e2544ccbd10353cb09092e254c8694d27a13719253d690914e4c78e927a584ac818c810d126cc10b1182cc8409372ae4f4a09592c2664eb40c5cc68a924a46b8b99761a2524cb1333542d226cc910a122608d519a32ca48cbaae3ac5daa60b140c729490d62845397a8a94d2e2435310eb41c524a90cb2947a8be99d1aa18267537137262b288b2a62728384dce51962f42ceb19a24c5491753ac176a4a122ca8681269994d0ae3a4aa9412caa797713e2ec438d730e58c758bd2c24f4459532924257313d2a6ab8f50c90910ad1628aa7225c9994d10a5549e9411391323ac6489314e13959c1b5610815f49b1333d43898222a564d10d15e426264a922ea304689aa162262be8d10be32caa9590ce548609152f41828a8b197a8482a4649532c48a8590d208eac8b78ce554304a714d5248499a81a3a5740eb52494a663342f4d930e163252999652b64f4aa94d2f25646c8e909e609571ae22ca986ca1250525))
(br 77
(k 9 31 0x4dca993d2aa588c91d2364ac86911a5046a89f0cd30431c6c9492e2594a09ea1b284a4a1924a8849ae266335670c73ac58cae8eb4a41d24ea06292b48182a093940c74901252424a4a3a0c1474b598727a58c6c9292ba68829d7320635cae8a13942064a484949474f714941c5a49c8991122346888193947463888a02206bb8989392c6344b595553cae8d710329c6c8eb20e56494a1a55c1a2b995527a2846c8f52ae4c483a8a1035d4a988194f30299881ae62627484dce521464423460a6e8888eace0d6324849a21095d4ac8eb1ae2147493938647549133175192988231d25a4b28d728aaa872860966b595d1b22a6394b39491676752927a41caba2a2060fe0ea8086b14e1aa2a450a0663c284749652aa1344290d2024e98e11529e63a224945146388536431c1ad3914e7a86393928a9984892641c4e4475031b253ca0853a121ee548639d61d680875925434838e52666081d5031ea5889482a48aa7a2a6948712ea43460a3a49453d3912963c528b2a122928889ca8a14a3acd914940c24d3332424a9e901272444359370de25c5687d38e204728b103598ec79ae149494a68f520614140c35a6e44449868a3a424504ad11d324365451334044955303598e394a988306e24c83a721b2444a6999081524a29790662348e8c113742408d392cccd46c2aa2fe2cc4e88ab564345392512619a54a62394a68f72369989894a424334d916359c4c52927a24a75886a8a35c9c864a0e55d3f)
(k 9 30 0x1814944e4ba9ea3a48094f1394c44cc8694f304689691ca5148185d569165094394e9131334608b3a524f44ccb2a72196a4863a4a2727a8a7a062024c47a9693025549e9492526ed770a0a723956b0f53ac3a4a4a0e8e85dcf528253ca2aba162438b992555c4353f0aea6e2bac09652925cc688cd23a55c43a12252a78d11124743f84497a528931224fc9e9ab31e5948188ea6e354245491423042aaa08a7a6e1268090727e6688ea4a2de2249493f14a9c8a491d24a4e4609ea1454f46884e94517c474f51691655149c8419ea63863a9e202998bd1122c4498b18b311d4cc7a8ce23a08cf713341c3448e89b99a2c4449071eabbb3e14a364a493f24a1ac838610fe284638c1202244589d20c9524449651b22845e9370c906f12e63c9c93f0ca8098e2c4106c1a0e24ceb04f4c71ea4e87a9822248e8911aa334688bd424364424508d91ea2c4728854a4669393461ac4250321d1b16b1414f48e9672b26846898526213151464937126818971091093449e8891653d427e34a62292de85daa62445d4a516507f31c3390a19a58868c818a3424d510912e5149b92924a8eac61223446084685099a1a46a8f519c4491d212bb8424669260969e8f509318e8d83a53d40c1f4850c727e2246886b14c8713109114610663a1224c4b88713d0852248e9371ea574948d15158b0448b5a5284881ad267466941059a523a498a8aa785752941d1f))))))))
(br 169
(br 141
(br 131
(k 8 19 0xc927224d290eb2c430464a3e162488cd1ca0fe8e95259414a2926498f4a44e8cd27ea184d94e2861452f4a489b1d694a2a0f52eec494132a394cb91d1494a4f70f50ad63c64a660912a48a8b4a3a18e4d8689ca50c9f8d719a31e5acbe8d7136266304f7196334638d14843d4a29b32fa3a44cccd47d6d0cd24a27a50c4a9411828e8999a25cc5249fa425948f83ad8163c2b4689ea30231d391211426b899a1aa884b8911d62744c9151524e4638729a2272668908750fe4545397319647c68893272524c91453a535)
(k 9 24 0xa70cd1970cd10640ca7266bba8a1c4238a90a70a55149995b31c65c21ccd0cc0a75dc81a8a398a292e09aa8a4cd972bc21d8718c9a89d18e2146687d1ca55486894a4a19230e949552b66a4cd9810fa515211aa2a2a08b0951234173365214043249b272444d71212823a480929135302649512ee19a4c96f0d72bc5dcb31aa304639333ac24c3246b98f50c3889708891a3246396d21c344af0d92caaa8991512869e864a2a3529c8dd89310e4d856c872a50912104386ca52cb8cd2422ce15cc950c10e162488af1d61fc9310a3649085eace11ca9049a72d38c489756c0c94a5975dc34e4fc5e9552a48e91531c13d331435bc17a5f543202524728971aa3344e90d19631cd731e9994127a1fcbe96b22274c1fc99b2e11c2b88883fa02154c711d2f4b9822d8f10e6c96f0cb15215c4d9262de4f5a7036463a52469ae2faa1adaa7820c2a497334a492527a4a409cbb93d2922ec418c92f68489482a53d4249083341c509192355774fc498a892e5d4a490e0498892a509054a7e2b4cd24a4cda708d0c76dc4714f0be1cc138871fc53c8494926631c5715515a6249eace0fa10e352a093d26659c238cd07f25ca915a1766a85690914a4988485495e1bc498472ce18c999922ee31ca891a11a31c575144f420cc71514ccf510914a5dc668c929c31c438731262c4598498c714e364bd0ea4f4648d119633456843ac625d3547c40c5e85787d1b23d48d196714a493308d63c2bc7aa9e252524810b6a52484d710d3342cc81a72206528a4829a9e4ccc793d1064e44a4d52023645983791d32c5cc7a99a5488e8a78c110e7a8fe0f5169474a914f4e46694d1ae5157d01ec5ea9e544b99521fc5394d28a35cc907d2ee4a45e8b317656ca096d23e2c47a87aa421393d4599291292eca08e5192548b69264f4569454d4f7))
(br 143
(br 119
(k 9 23 0x12e15e3546895128a988a28a295e6489b99711229cbb0578d5292534a0a7a7b8244b115131c648f710a4a4a28e92d28e89bb0a24a3dc4fc875cc3a47b95a14919210a749671eea2975222528608ad2224944c8ae609ee1922f8b315a63cb1805d225772f4970fe65d6f1a72aa238398973443661ec270ae62ccb98e1a731c3f00f1595dc4487d2ae67cc58c91262f4a70bb1a231d372b26389713a2f45d98b04a5f4182b18b797631c12c572e23483497717c25c63a3a132224a50ad23a2ecd10c10ec58cc783f8ae6487b8c91060e6ab8972bc0d2638f712e5483a04b0e6345bd2c61929b897091132608de17162c62cab98e2a45989d10667c2b4c119f3444c4c90bd2bc0ae24839b1621834e63a0614e5e8a12aa0e64987f1a22ee17d9f0932bd7b049b165dc3789baea2bcbb06f1eeb1b120895a4328ad0da5543f85e9a231c870950c92bc6a46089621c3dc324875cc2bc3787f2ec24c4395a0de474aa9630fe21c7321509)
(br 154
(k 8 23 0x648bd27e40c2a49d14f344af0fe24263863b32106bf9572d2544ba82bd731263dc5389d1ea5d483a8a1ea18e9993727e3dc4e9492ec48412453c9e94a6489f98e1d42a5554c45547a93105e95e2ed2116624a638da10e324688a2976265150932b453c14c569922a4c29490c941cba856aa250422d1114f2924dcab9252ee1bcb49592a2b1858d59282484889ea2826899a17515e1324c53f163515892063dc9e9331451d252488a9e27ad185dd3341c554f50cd2a23dc5794517a344398f522a90858cd12b427a988af2663d421c63a2a2627b88d2ec9105d4458bb2d653521132524c49332943695d22a55501)
(br 84
(k 9 24 0x69cce8852ba3a4a497f19227ea290725219a7b93716b4c43352514524a3a4a08a290aab8a28cd0c9074aa97524a81883857aea4943f84726224c2aa579ee55c9ba4207d4c44c4d11125d87b9452ae04e9b848a7a26e689293d41bc5acba8911767b86493a53c598931631fc40c5f28a0c6638cd88311258c9e8e910a2ec874242cc4c55728a4946885992525c4c49e9452665544487f2125bd0308731c83a3a2021122ec588b318232c1389319a5dc80a6e2668e88309141c474c916363c365092424044b93d1920746c89609c2147f37e3040a62e86f11d3241bd6b1b25782144b2522cc418bb1821f83d4a0896c787aa621b2668a4a0e7b8078832620fc63cf520e4743d98e0714748089fa4a24a5d884ac613d6c492a0609640c9f9aa3a411e9e90a1128390ea884f48716b2ea484528cd18220c7f12123a4b84cd4f404334b104183a484ab86505e2c42999d2666484bafe2fe31cbb863166b98439212aa3245d54f24c4cc6c9ea0fe21c9e97627a47403a9e88b2428488eaae29ece89f99a2e64fcb1afe27a988949ea7b8aa84f5092141c5212629b8505550af324748a8a3a83ada1b2494458bb0fa488a110659cbd1a232c6084198e4dc5ed0710324a4a4ae9375542ae989ee07b8a617c3f8872ec498b31962744c88328a31d090c5976224a787d10659cba90714ac78a78d120e66853c3fa620cabf82bd094f421d250c7264a496709e9850f466a6e27e4254514f41cc90909a711ca78871312427b93d17555431d4520e7a84393140589)
(k 9 25 0xac9ea27a3d48e96f2ee1cc554b893d1412848eab258c1ccbb4244845e95e1d22ec8708a95ec2831c831ea10e2f4bb3642f47d0f5354808909960f5484408e92024a45995d27e3dca514f10e1f45990715a3545e93d1ea264848c1252a2848460aaa514538a1162264499852225243290726e404cd08714e3546089998e3dc598bd20e40c4ccad0224ad0872ecbd13227a65c9493727e264df98e15a598cb42442443843ac641a1221c9e93f10618cbb96303a5bc839492665f571099115234cd0d91325f45693f1d22b24f43f8cb2fa84a8a20e0025d95e1821fcb797f20e5f49283fa528e84b87f40463cc90b11325249b95723a9882125ac4b0ba4ccc28c12342b4f50cb24c2358f2021011b24699a126318b8a2212a579312fa3245707489e9a24393324a4a417a8e9ee2b42f456a621a23e84392e4dc2bd071772ccc78c72421a2809110d915a58c9b86c9a218e64868932504cd0c71711ee24c4c9224745d48705f3242747d0c92bc1025699a2e642868891484484894242b431c910c12f468860a3a126438909ee2c4669ea3886c8b792219aa29310fe1b24290710919a4c53f11d126334550854cc419490911a24c4668930715fc4a96f20217c578c94845d832c848131ea2ec489a23989e88921218b4f468a3a5cc3e864b0a0c1244f50f720c3547a8c11d24c46688311e568abade15a90a060cd59ccb8f510117cb31bd51))))
(br 155
(br 210
(k 9 33 0x31631d512f62ec688ef27e32d110da13f4a4af2ea5745485d9d63947b94326a40cab84f83f9112ae988e50d95ac31d350d926a5d89a9d6212524ba8b0a723a4b58eb27a2246c8a797a48a2a26a568469512b24c53309f262868b08c7222244568d12941a29a856c914c4cd12918e5d4ae9571ee40c569353d42f4544c72c626ca19752f655cae8e526a3347b90d35c4d4948f541c4449f98d12231cae90d26655c818cb19a41c568d71ca4287a860a063a46e4565034242b2a89391822c4668d73644a4aca863bc334998ac9ea2b4588d726269d570ef17518362c6a8af5448386d21a55c4f50326688858d514d52507aa7217a778599261de7b8a50e91ee549591155d415274a66334564a49a21814e50947456c7b98308d29e4746689b1a22b498894a2a2523946b99f524574f53061b22ec6bab62b2819575b44a45ecf716d3645b577306529250f715b5ed7d05dafe4e4ab8a72c24c4ad8b5ae23343dc910ea2b46b9156242f26b93123a60c4a4d120e55c668ab8d932c568ce86baeaad8949753d481a862da2ecb891d0e22b49287aa624e5331ad0ae83792655cbb1021eab88cd0cd1766b9070f72b57d27e4a45c43d4bb0bb55c2ecd7252ac8849caa881ee2eca12ae2c4d736e1ae5dc68a521b2bf85d9524545649120e394284ad4d43066b8911625ec0ae6b9260fe3d4bb0af4549a93944521)
(br 30
(k 9 26 0x2722723646b96149429c3fa061ae424a51253d48088493950cba837a654b8992bdaae24a998ceada0ab9030574cceb1593d46b93f0f54252506c992bb88490a1ea4249f20ea884fcb2936998e94948694f1ca58c9c8499ea55c4c8bb14a3dc688b120298894a6a2cab583d46689b17660d8b2864d43dcc58ae2eabc90120e1b4ab83655915a404658bb27239464a6602bab21eaba8d726a0fd575444cc4cd750b12a26083115110cc486d1395e45284da1222c2a4f70ae50c5d53540d2105d45d4eb324249c51ca3dc7aa4258c9c9091095ac4853130a534b293d1de4d54906094e1cab685714a0e64485ec9b24c5d8bd93129e7b864d6b2b2ba89c8cb326595430f73bc6687792117a4a5092028e85e8638d91d6405351aa182b2898b7e32c2929a99a1de8e8a48bd1d2364428c12ca2ec8e90216524c272121a21261f93517665c5e859c3f30e56cbd96615cc4855cd10fe354638c13bc58c9a8c60aea18b199726a3bcad8de23a7bad61634d4554a48e927298a0626a242a490915e544c19031764cd770d927c29275890a3a126428a499a574394af0d918eb28b28e226a5e8908850aa26c66aa22424c44f8af1a253c668d540c659090758de5445b5350d14c46a9430aeab9928a8638cd0d71bc58d3909b1d426cc914a4044243faf62123189995e21265c9f1332024255912569c4854f1762aa1923f9012b62ec6ba6a15e35c571212a22ec689353d4101455332124e42b8bb2b69882ec9a87d1aa8a9292a25d424d393bd11)
(br 75
(k 9 25 0x4748d1a23985f306294ad2a226c5485f0f723a488e51b219a809391334343f2c61b26b8c589c87e988b19332a22952911d2c6cb8dda4a17a1ae334948cf99642467d5b14e41c732060fe7589b182a18c59de072a2a9a9251524344d50114f4f44c4f70a94249988a8659668e8759253bda70ad8a74544c4a79831b29086c99a12129c4c9ae14e40c39a120a6578ac9431a21c45293d20258c848ef1526051d0af1963bc848eb166454b58732063069a8aebb81f8589ae554cb9070ea13519a6cb4e5ec454ef1a74e45ed014442868482cd09484dd8999012b29884a5094940aea1a3a15e9a877ace23a1f4be8271624c4408ad2067b8589ae4f8948eb1350e26b89a9511825949f8f72b24249c99a112425111113bc594a18bd29255c889510e24a531058a924d8819514cc4cc7b952131202424bba42dd8c1a0e19a4044e8c11114c50d163272304639210cb1d6a1877aae4045b5330c126d1d04d94327aac9111de2c4be93518356c335334946f)
(br 55
(k 0 0 0x0)
(br 195
(k 9 37 0x2b669c1f885142234c0a426145694e32cb28f515e55c15c4327a58c69c5393140c33e908fe2d69488a9d6306454931761529c89094f2063353f057b062ec8a82e41c54427881a861fcab9492fa5ac498a942429cc294320e2743f93517609e92a1a090aee15d7b4744d4989153dccb8c195b1262f46b8af0b15dcef15b0574548093f2728896702b8e6214688eb03345f29c8d08b2b611a2b9ae58c3d86683f26c15c470a893f35c7105723c26c9098e0ae7b822acfaa25ac649252726f4aa86323a294499091516cc5d88b1d658c2f8fe08e31ca909b65c2521f83faa24e45d93f11e7786bb4e41dbf0bd0e607b224af2021d414c8e8ef2c43dcd92861ea8398305315c14c7b89c8f61ee1f8ef35c9f81ccf73040893dc6c9072bd971aa3441ee6b8c60e61ecc711e26c08c238f51361091ccc71fc0fe1929a88920e3d41ccbd23a17a35c98a861188d29c3dc2b9760c650c9a8f515e64ccb1091212624d8173064348884b2c653c578f740c2f498885091212608cb2cc9f)
(k 9 27 0x12127a152808d713626a9890707f3dc4051d2660e52c6155352664c46088513126c32d1d2128a81fc851ee7783f81fcb111c498d914f3dc1b87295e16215a608f74742223f8ad86e3dc2596624215ad39961823350109e0da196468d926618c6a9351bf304a70c4b4e2b43188e9265e8669ae1f8888d91224045453932e2a4c705988f2ae4a4eb0461075445f13c4489517a17b2124695e1214d54f07f11c02e7589118c5458b1391c43d46887f29e9884c4bd1094a4ef0ef1212bda30a7a424287aa0e159235330f51662ec9a88b0fe424bda4aeb8a88949de4849aa1a21237e988d914a48466839a6a1b2ac9330bb3d43f8649351764c56d202888212b691516653dd725265c759392024cd1d0bd1964d45d87329c75c5d8cb50c5ec9c8eba4224a13c9883329e9f8bda6a135484f7121474d706cada2728a9250a715e2ecc18f51ae3dd350ef22a8e8759831fc99b4e2b85ec3993d23a334a7031a42c188e8731d65d8398b32ba65c9eb3e1de8488aaa2252252c193d17b4d45453123aa486b99621222a4841f8e6ad8484a72b62ecf52c61495f426cc93aa3d45655130299865c998a73245688b2121926c864a1a394b1a06bb87b9493022929490d2c61ae9a89d16224421a7b95e4c435c40d5927e928b2a0215915c7b8472ec2066c90930265c9c979152594a78af2024c47b8bb1de1754853521a58d7d1512025643d5254cc2ec809431de8e84095126a36484a2a1212bc1c5091b20e6a788499615e9982147f26c2425790940c26c818af26a8a89891d15e22c365252442144e92515a31c4d8911292bcd73245447786c9364d4454d50fa274454b120232c29c809311de5ecb18b135c4a49c9ea2629982b95e0531ccbb4449f))))))
(br 123
(k 7 30 0x5dcd99592a4295292fa2656d2a24f4a28ad90d5049f8a7a6204ca62ac97d14a59c588bd2924355708d5344a498a7218227c5e8ad1ca4e50711d40413e90939365331aa21c06c89d0c6475774cccb88b2d64f54f27223aa888728a649890908c932e2ccc29512b627c5687f4cca289d1225849e94920258c98a6a2426b85499a3bc848988545313243698d0fa404bd8b31aa2345e9292428a8bb)
(br 107
(k 5 17 0x32521121324509451ea59543222434ae9391322346a8cb18e94925)
(br 153
(k 9 28 0x2ee3acbd86489f2b22b49c815e648d11962f56d0a1334192b6a220deac8a511213624cf5485071071eacb93d28a2ee988908a955c15733426c3352141cb18470af3ac5dada504a28d3a624e5150649363d49c94527a27498875a5269c8894e097304564aa97d5d4cc963272334648e547402aa2aba8f5252404484e55b45d8a932e58c4e8b6a7e4f4a288894f0de394bb92916d454b78bb4c455c53a3a6387a97f1592a5250d905d9b2639452826cc689012b627c136539491d26a46899f2b69884d9262ee3447aa4231e86890afa4e4334a49b33524f4b399f30256cb689f4444c52915e2ce3ac182ac90d474225212024a44f92e2221924f888ab22144984f95219227caf30232c4a4909ea2546890d0eb2229c8e528a83aa227a5dc5d8d10fa4a47a97f202434c29812da2eead9490714c4a28304711928e8ab92e29c5b4ac86c9972ae15a929d62a2948b795915a554f52ee27a25caf28a103484a50bbab26951d2345dc62c8e95114a4689314e2bc989a709ebd8ae27227c8aa0e65c9e95e2b45989b02a89489f106578bd53c3f9921bc324570af1ca4a4bf8d9202bb853d212944a4c70e50909ca6399a66453951176242394aa8af13a2ec749012a275cbb89727a4a53f159494484cd8cda4aab89c8c724a334a8969282564d195501d55d6309d1a236457890a7258c485573d43ad0d11551535)
(k 9 36 0x1972c2564bb89f15a26d3104d98b4c4428a11663545e8ef29c4d5392c61dea288d2f631cb79212b68a821ceb4a456c8913155426a5bc6a8c918e8aa7a17a4a5293044f87f14e244508e52ae838b499211d19225472a0ea885251d1821ea9489496b3a62956d2b260cbf89b3452133e354b2840c75a2a242d994914a3547aa721a21928aa7a0538934a44a58713e65c3f9752a2244ab8e541c748c90c12529ca8a33e6585153933414a4d8479d6988126aba62778485291eaad84e52128a4c44e5294d40c94c44f85736e554b59b31122bcbb8aba7a8aa120430c126a5dc6a8bd29cb795b2aa19a9097b4545c5294fd4301361c4d387f2ee988af2924f44b96740c778b31aa32c639712aa58c948eb4549d04c5152728190918e5bcad9211214a4b1a2201a281ba6106bb8c117b60c60d73196a196f2928a9652221624d460911024d31454b289f2eee996f306334598cb25c4855b1430bd5bd292ce31d4f0a4a3a1d69f8cb434222818bd0988bd2224d5512c62627786d2423d4b12521fcc196716632c6395b494043a7ea89352f2928bd9825b49e9492821fcc1853ade32cb89392c6514689671ea53c63921364808bb)))))))
(br 141
(k 9 28 0x48410a484c72b6c789cbae2cebb8c74f4b294d2925147291d2723245897311e1fcad89b21c5bc43b2618e94a9e35c838c9a6a2e60a924c5144990ed982b08640c5bc8194553c11ed99d628a238b389a92653cd193612640c6308face19a41cb2b263547597720c11a324874244d57b18e0eb59c59d7712e26cd99092cc6ba7e106c1831c8f93d63c4a48758c15e6091d11d2ccb18a7a724045289b1ae3646a88699a1fc3653514f3245d9ee18e6fc478af1632da35c5dd7b26a2bc335a71ac0b84d9ee15cb389a85f1d65dc17c172ce26ad187bac60cd3dc9b0936fc1fcb396323e15c608c712e68ca28de5981523d4d19671bcdf8c6c1a6e027166535672ba5ec9b90903d5049c821450966728538394d12124349c93d19259ca68e69f83248f9a22ce2ccd94d404c2b8b38f62ce3798e32e56c8313f2b629c8f9774a469431d652c2644ad8c4a6a4e4a0b0605eac20c610d3d1ae21abf9750e553d8f26e55418c2cc7f08c4d4949ea2ca364bc96929e534a8a3e2fe53c5d90e0c7a6a504df86718c8693926e1f8af58d27)
(br 143
(br 129
(k 7 25 0x6fc5dd3d29e354be87f1a2ab8c5a925fc7498f2e21eab28d933229ea0aa227a16d27a65c50b165f55733223a6a8a7ade548bb93d2fa7795d1552fa2b4b69514842a29e95d0c632498a9a2ea0bd55d7d4d4474848d9192334cc94904398e53d3131e5dcb7ac618e2a223aa79491de294be8d92e25753d59c0c691a849315445044493d2a45b4a50ad29266898afe2dab18a096f192354538ad3bc4c5351353653f)
(k 9 27 0x2bc5484fca921c5dcef32e484ad8731ee1fc4fc6691a27e5dccf97120265caa94923a948bd95715e9a84c53f12e2b43f8c707e1cd3707318c11a4d4731ea2a4778432f631c8e9662cd011de4d4c596d2e2324325310990995645198b11a3bcad0a342431d1d18b21c5785985995a2bc4390665c3542cc93ab64748497b10e7a9071122ce4546588715e4c4b88c92129e855484a4e24e8084c99a2247a8c9127474c58af4dc4c4bb6cc454849270ad25c7b91d53c26e55c3f8bb0bb17c4fc731ea67cad8a720e59da329e498a09570c62129491505f3bc424a0901252574908a0a9e2029a97f49c53c5192756c19c9095b2ae5c4a495501e08c1797f12612d371572bd830a7a42624cb97715e57455cb395b2ba19cbf8c949c2ce93893aea2bc64a6a2ce778be8c62ae4994d30e3dc26a26a90893aca44453d715f4469412029f91d0f724e4fd3d09fa12064aa29f93d2aa5652719b1273d56713d24e8e8939de6a85d82a24052710153d411ee61c8895929a55c568a0a3a0be1196d1cc2ae2f91d28c4fcef62d730871490d52ca5653f12e4740982704ba12318f52a43647306aa1253c8894d15a3d49892a65c244519a20c63f84fccd4d42629a95d4544746493f13a2bc888831aa3049a85da627787b92914a1de8487f1151ee9b8f52cc3446691d0fe3d4a789a95226a418ce14921cae9291de2cc338669eea883449ea7e5345689f91a65c1a21529f9bd10a5bdc72ae5354f1de21266866a6a4dc7a91d31c0d5685292126645f58129e5d4bc8dfad2404668688bea529891529a55ca885f4bfa7e574a69572a21522658f0ad27a344989692a2262404ba96963cc71515544a4328f69a91d09ea6226e8e8ccaa24d4ef49d63))
(br 147
(br 89
(k 8 16 0x9fa1221232cc703f93680909594529451227b832cc118e908848b2a02668b294e1965884f4a12c60ba608b29553125a446865334488b1454182509aa2022128a9a219a26c31d652822c432a1a244c797329e58cc122a4f44049c99627e48509151212244529772422c42c55b27e689b21291a29093527a7a8638478572a24a4528fe60cb386f1222c49c85294e2ce7aa3a11e364bd8d51d610c4187306c9222845682710220c218852524546714e1bcbd)
(br 161
(br 119
(k 7 20 0x10942489244ce9451d63245482310e5e83313a1423ac7f14e1515948aa3a0d12eca311d182244b109130a4e50d242047a4253c4e9552c6c788485f23a2343a89d0864197706628c4395e17a17a424508a510c1985d9462bc6b88712129d73)
(br 49
(k 8 21 0x16504332d67396304b189d2126dcb981b88499635c324a710d2ec344b106d10623c759751a4364571aac78244c92542c404e65b1e549070868e62ec688eb11e28d77129121364f50909764f466a7e12212a0ae4349103a1244f4a52ec5ec6711a176218a92fa11a5182f89127e4c44a8d12c6364848488ae28c568d60ae4797a1a21a2448ad08a35cbb1461063e88114a23cbd12a1524a4b19691323249893927e5888ea1a3344e9010fe378484cb23a6acc183f0ae24458848aa20ae60c691761bc2453f2e67282b9772ba16559c6f11e21241c9089d0fe5958f17d394594751ea10d65ccb0838ad0d628cc78910ae5d8d51ae0cc3a8c12e623d3f17733485)
(k 9 31 0x28217d2ec2ec5781d85e9824e4648cb4a42bc9501388661c399b229cba94d0f52eaad85491d404182468a1202254488809412a42ecd9081334418c954409c398bd0cd674844e9632121bf484a301525d97ab38832c6274106b29292e61cca698233420eb399231e1cc5e8a71066589b14686836567152454872ec6587f1422944d8cd05d88656865a0210e2f46c90103e0c4230730cc334c1212054976b395e23c1322948a8bd12a2844dace08cb495b0fe3785daee2446495510720c2b963146688244a294f2d22bc648d72f4668234a2a520a94a45448a97a11a869392ea5746a8a89d6c793d2ecb98609510d14542f53116916212494a021765493d0bb4249caca1820b1594c90849672c2242c697a5d8d72a24049c93d56c0b2a12c7915272484bb1ae264448751155cc4e8b2962334579462124854d15b15b0da264578d11a41accd18263cbb83442093d142595292eca689b1772ca538c38752724044d8911ae5dc4c8331823348d14f2c41943583719a35c579466ca7e11521241d3f029cbd4fcbc9832b6335211455cc2f6949412720d6908a717b4fcad99d1395141bc39ae6b38b99220765cc5d9091fc11e6089b102294548492122426483703b1fc6b89099a2448500fe3eb7e2bcad8a51ae65ca28a72f620d6732ce5)))
(br 81
(k 8 20 0xc7424809350bb192544ab8c72f45891d0a12a2908c2a1a15b424a785ea7a264ef0c9224131424ef19a0be9f85707e2826390134462cc190924222431c633662c407a41a7e23cd90d12bc65c7b99608610a1ac9eb066fc504f715e4fc4e49f8ef42426aa79390d62b89f9552c20752350d21215cbb0c74858f03ea422c64f5090764c4f505445731c1d87a8f63545887f15e5947b8ef16542453c90901262585410509922a2849012422c46c85da8262c4c8af4fc594359012ee1bc588f70f61fc5794111e35c77b2e2428eae6404873dc448d911e9f9732ae3d4658d70be2bccb8ef04732e19256d1509d3bc908f531c15a5e8c915211e8689915e554325351ea1ac3793d63c3bd1d0ad19235c8091d2ca2247a88f1622f4578f760c3346495b30e544b18b11fd93)
(k 9 29 0x1a50d2ab8bd10a364bf9292025848e8a287b0ca41c9e8bd59c4f57d09a96555cac9012c25fc571572cac7859d3d3bc2ce639072fe4e46690150410c3863f93909d3658f0f626a7a8bd08e0264297d0bd1424242f8af34e7791d31256d4f13d26a3d4909392822bca690723a5ecb0ad20eb10721a534a79352524e48084511a1a44e87f17c0797b59c539ab0f62ca2b8f518c1bb1ae9f9062ae27a4353f2ec4349e94d1aebd894a2a176aa8bfba61ab31d3702e0de1181bc5490d2ec4313d18e4358b06b0bb20d8f0260de15e2f84e53c3641cd0d2023f83b0ae98e4e4a79013160fc4687b65c1bd830834742f44f4bb2a231c9a939142434ef0c70c70dc478c79ab4346048699d06d364468b1109594ba9760848ef5dcc797634861dbb30609c33b1653c1b24341d87d2ca334348a513623d7765c2125e8ef21a1b2638861b24247f0bd21a8e8df863d091acdd87b23a5dc5286732c594948673d4630b28cb1762246327a2847a8ba97a06f2f50923a0bd424ef15e7bac61760bb0e28698e418851292b4448b12021b247afe4f4cb89b17f32c2f4472ea2bcc59152ae0d61d863a3a27a3645f06b1fca78649ee3bc870449391b2264608af18e08d6727e31e6b86f0d913a4fc5f04d4bb4fc448cb1b22b82bcbb4041bc9f81f95e5fc2b8873dc1584393f0ae35cd398f15e55c2f8e202ec6b21ccd89914a3244e8c10263dc37ace4c4bf8fe0af3dd4f0f70fe2bc6493f26c2723655774c136648d92021fca70d914a4248e8ad2424d4728d13a66ac8394f13f2143f8b39ea020ace2745f10d3dc6f18e26c4749093131e41ca718c69c848544c709d4d46a97504641c8719f1fc1f86727a29c378d756d73))))
(br 168
(k 7 31 0x868a08525295dcb39412e261cb9a3a51441cf51594fc538cd17a32d434844851114622a485351ae14e638b31de26a5948ea6227e848d920208e9825a4548e921232c808bb19235c7a8d931e5dd434f4324639354e441cf70c5a065ec4d8eb1aeab963)
(br 155
(k 9 29 0x24c4fca9192176638d10ae27ea19831ca12650459943306324aa9112727785dcef1ec2da9f8b32aa4e44c8f535509292949a72ae4d4a286b827a31a92b197529e50cc989b13217a578811ca3442b4cd1493bc748608bd196624b29432f668c154394ef2126889a8712b43bc688cd32e1fc58c6326c1cca199361d310af0ef2826bb061de50c6697759c4d4c70d10b186632d3137e4249c8634379361ccb38d1444b288d2cc28c3f8eb2c62865e8b3136364638848d90ae68877a9e94a2a29e8381665497b1814c5291ee334c19432ae5149aa1a15e0c597764d59039b26ad91129255c1cd4f15e9f837ace1fc6fc9b3a60971eec991515e304ef14131c1363bc519ad15e49b061350de504779465b4b394f1363184e4d9135404305290574242f4f70c73bcb30564634a4bc97f094a7e5ed891b715ecd8cd1494048a856d774d46589f832c8d6fd6704da7e379ad0c127e3345257726232c9c9622f6a08ef50d211632ce51459ca498727232c7a8af21258cdb9d705251527259c808c63d4658af12e334848dea18c1ada55c17d4a4b28cd28aa19010e226c7a8af304648b11764046687121a292908af2121fc18ca929a378b1a7255c0de54a7a2ce468378932ae4345e88d19a4047a8af28c0e635c7a949272425432c628c578a775c334f705290118ceb89315c0ec80b4ebd884b261361a2548cd212212608d51212f4b30809524a4469150fe0deb68a731c1094547b9652ce5e8378690fe15c3162b9266885ea5221274884a424e42524e4931623267b992212212a48af192a182f4a331c24cb33bd1d)
(k 7 37 0x3454328a5d44e8e519a8387f1365544691d18e8a90d1523045185d92919a0eb2ec33a9f97b70c5899b2e21d4508732aa5794f0e22ee59cc115a37ec782a4bb3d5291355cc5d54113533481a8631c51a424f44d4e91662c25a4a294d2aa5fc6396f2ca2a4869214c44fd0917732e4d4b39212de354648c721a7784550314631ca08d52125bcb29291ae88865ca298b1aa3ac598c72aa8aa72222b1829d31242ab89e9b24045ccf7))))))))))))
(br 100
(br 133
(br 93
(br 132
(k 9 22 0xa282b863126b98f724e988a5890ace3dc9395128e9782a6919ee284b191d24a4bca396750c28692b0a354304a8a52089aa2c2a7e23a1429095d1b24944fc4509f44c49451d3131c3146c8ca28a6584bd2518d0a51463b89312351cba8414c444c6ca8a474bd145242728528e52ea52cac9552a25745dd450a714a364314a14841049f09f2ca7785328e2528e963226a1ac20c127c4e8a314512a528c19421fc23ca90a514272850895196a88b598e1826251f1532e647c6389d2453d022c4911e5e9470fe27a50cce92216154c1748f5cc27c27c910844c4c702ea624f41a56b60423c350731220e65e84f92a51c3482391e428a193d32c5844892928c2f57523e2c2498489aa1aa21447c9124e5d4638a12a4d112f57cc59151294fc5a5275945195324a4840e64f9b2146a384289d122294928b3a422389f927226638499271b2418548c75d449cc50c1474242499271b2b9809eb39424c4479270722443285d1aa54c1b84723a13e498de29c9b)
(br 137
(k 8 27 0xb0ac297ad22f42a5011334d4394b086e13e2394b13350cac91f16155c478728aea29531aa057515230d925e86872a3a1b29293d0e545422a205513442a25ecc096117a5546cace434d39230ae5bcb18a516752ca993523e4f4c3844a8a9488a91f266988b697f2c2554c59572a62668091d2962a25848e9de48cb392525247cc70551ca0e6a88a122a304478478772a4628508e92d24cc9b09d1454fc729512c64cc688a8a624a49293d1891d21f4baa6a21a364a512947c6f07912a3146c8454a10d94349b20213e638c1162136518d50fc1b2514ba88b1824555917a52c9e83788a91f1dd311d24888693525e1a22a2b09591b25a4395650ca4f44e8a54fc998cb1355ccab8ae0bd23e2253f21a262b2874a461ca8a8a89b2262689290c5136979250d114b434d7a6627e4053d0c08da4cc4d8d923e3153512d27)
(br 142
(k 8 19 0x5849093651c91a92494b783b92106f52492aae29222a488be2ce4949494307752c918a333e49892855c770ce498a19252de2c5492ca394730912ae394b09292867789194741c48463907152494a29492f452cf70791a227a4d9471d24a459d6524a938cb13109317a1a465a424cc929750b139426c851452522e69393d266494730299366383f945524a52ea3a52720250cc39631de2ae50c65a6641c48cf724a51c545310d10f210a93aca0ee2627b9262ae3dc4c55128a62cb492528e58d490e9266544b0854a4649ce51f43951f)
(k 9 28 0xb989b27e2aacba42684c090d30e58c184e52f25a42152926a274998299224f48f8491013a427e1b2338a717a284da8891ca32c4298d4842489d2c63a4a593d584a38355151772c665c9b2665541229fabe3a45956116152cb98548639732c64dafe4942454313d292918909433bc494214d528a1f4a596121a48d470a8a42242bb87516265d6f13f1635242f57513a2beb98a729451cb9a5e32c344b992312165d1f09b14250ca591f0ae434978a519649491b0e9886084fc89514689652ba51c9e9632921421dcb092f5445251529628a949ee22a4d423ea8a7e58414263879294868c11313dc7284d91f1352ae50ca531627e9988121a9083649094a94ab20aa13f58cc19731822c4948948c64cc4a9153649e847cd52c268851c9b1044cc9e9615141aa948a8a6a47c928fa1555148f92514e4549e89d0854a48306cac2918b182853560458d7312f48c584d116b47c2850d13f594998cb4c422ab18d52461a24d8e51a455c47c913a4554b089fa7a096ab92926234501131131266a293524a2c42a50d13a4a4838808d924ab08285295742f4e90c7394a516d1a92b2aa95f0ea5f49a90120e246988aab6662c8f8a286394a32cb491f26a575a314559c928b093525e5148faa2146a58ba9592464d5331614a41dc5ccbaa8a4c44bd4b0d21254cc989752149f88326c434ac99b2d2214ba95f2ae1068093518e5fcb9923161544585251254cd834852702947712a4f5452a24ccc391f10a3a4608d52464544a414928a23c3e86a90a62292428d522a48ca59ee14510a4f44e94a4a48f8e907e23c608d522a2585289b21a47d4720e49493))))
(br 101
(k 9 31 0x809510aa44c839572422141c89511d23c218611063dca90f224c0d22ae478479ee5484913249c3a85708f13e2844a8e524e4eca72c2848549624545182ee8994320e1bca321a59ca987f1cc2ba3e98a3641629a9432ae3944493d08e584508572a6454628a32124e849c49c8f1a2184838f724211ec182daae2644a8219061491dcac94520209986a32a4221410c8f28e41c932a4485090ae1cc7291e4a4a393324a1e4248653226049a90d292634208e92f24242693d121344308a12625e8434a913a6285e88f0f7344868752024c424241c418ca55c9e947092242a292713e4c4a904d3944484988f2c44e94629ca503ba420ee1fc10ab39072ae908319132624cc8392f5449308127c538a926a274ad024c4a8a92f4298a995a4a44c85e93e275093041428493b24a1f4409572ce1d43087911228a28529109454124ad2a25643b8a510921462901162364a481264948118255c428609124bc37a8620c478a509790664c2986327c27c7712f25457ca19c32b6102c394f094a9e2d87725e55d231451ab48c51593252938a189f0ee9d90d4844553504f9154d454cad274d7)
(br 99
(br 81
(k 8 25 0xe528a3b8cd116044139332e251c26c9392136656cc99330f248ca388b1ec2046c93d1a21b4478851494949395130e5d42f8911dc4292314e3d83b8f21362d83093d27e265092a4152488358f68f8918e60a90a63197a2841dc6681d52127a4c4a48230f61ccb79224046c85e8d61b21b85310a1c4688ae0c62a44da260d944c4ed092424349390719a1e4219652023785e8910e20c28089b29409123c2b8a52f49f10914e0750b42847313f27422d093344d422d212944ec9298326a44c8e9332e22949b13e2f4ad)
(k 9 27 0x10123c244bd0fa10927cd910a27411e6c88513110a1848493a1e4a506b13e54c2b89d2543982f49987323cc10a535c3a8528264528e69d88ea660824ecd7081055d3d424990992944a84c8ee5e852a0e47ca707726216ccd05d0860ba4f8a2849c8aaca319092421fc298b2aae16c12c5d09283f4cc3b9425cc1fc9f09510a55c204a11ccad2920ee07327e52c4ec5d13a276b2aa60d25fd3315f60c868c606920e2053b2024a43e9510fe4949f2ae266a381cc4fa761385d4630fca70a729214e9090d252494218532c62663b8f607913e3589d1571d427c6314a8984f9b215109536432aca266808a52424244346927a1b22ae36565122295131570a721a318b610912c318ba4c44cc4045d14a4c4a992713a3649090a2024c4849210b61fc2e8b2aa62989982ea42a48898ab85d4cca105090914c424898c6214938a727ca926c2c64556507510a898528e627c1363594206f2849d06d1fc1cc3bc528a12ae475130fe3b8428a148c4ec1cc9e8d528448c770734941ccad0691ec5245b1532923183f093a4655d8329c262848a729239490a3e1230e62589f06929c9085b12a4943a88523a19431850850a2628e2d9232b44ed750a747cc109f364938c29d8a9a7e47ca394b26a524495512620ad184a886509448c6d23a11d1cce5073304424d727a454a71222ea8984fc259231cc488d70e244d570a610c194918850ee44c4095122a4d44c8d712a1c4359b206b4fd632f48b))
(br 81
(k 9 36 0xad06287949c8a9470ea224838b129e4c44e89514e29ea48e513347411e4f54524a358ee41c24a16ca929c484471211cc2044d121584d394f0ea254628549aa2742a4a11120de58a761fc9b054909086154118311bc2d84d07e2649d8471123143a8b144c2a4688992140ee20c18c9526c4284d11e2848988913a2c45f0174538950ca53cb08d50ea3b89d18a29e8687326c4587f14216c7b0154a92920aa4a95910a1d4628890e61e44e88b08e4249b3648f85391316241c931651574846c91d2924d47290d09e2b82524f4a7424a7842aee14ec283f1061931ee848ae1264796f0c9a4248c928e92924d49996f55c585270a74748687b2f415a584f72de434a493e0830cb9ee3643893d1a255c9892713b41c8f142314bd1572de2e89b1450fc4c87b1121d44986512124e4c50d2b21bc6a84c8651311aa7b9471361b29383090227c49868a1a23a524c509329c24e90a0e5481d40ee3291f4ec8f1aa364b10b1274910651b21250f71bca92120de56848561122688a292a478c50772f417c11ea28ee14c930808ca68c7b0d928a2f4568c52924f90713f17a2a4d585eb3a0bd49ca2b020ea4289d9261fc485070b13644843c9250d120e484650d12f4770d111e4949788912652ca288b47c27e4cc770d94ec929315252912911e1211dc418712f44a89f1311e43154908f244144808479226c8ae1ee2c497875276162949ca127262524bd14941ca382a54555c484a4ad2094ae8e54341624f9092624e94a0fe4344c49081bd0d2da53c9883909a4553f26a3b84fd452aa494ac935262244a50ea584238891621cc4350711324c1dc3189315c50d0913b0e6538909ca274cd)
(br 83
(br 73
(k 8 32 0xef22c34a122843c8c520e3941f8951322c418c568391026088915a5143d8771064ccba955292494b088918a41d211321849a8e51de1d49b02965887e488991942b410241c9988b1cc1c8e53052911e0915149e9550f21ec1b90709f26c1684ca5225426cad18224247952039304570488b11421d48a8c112a2b4b0a621524d9aa080aca4da1a182286a994b2762644480d45509f0da4a44598223c30a4217b514349812da5648e93b2964c44588f0ca2b4f709f12a3c85cd213bc48549064c3f484a29221224a5350c543442477a8e6b858848c9113e2542b8791ca1f92921a23ca290904a4551ecbd1f42b45e89f21a564b490126257419ca2a122547289b1d24cc4c88f0f25281cc3043bca50faa291f4842b4a90733941ecb1132424cd)
(k 9 32 0x9981749128a2b4528cd1523543a8891291825841ca41cc128a5cca49352be19c568c51cc6a94718c0c65489f2053b13a266869432ae1451aa318778a19026082d95a348276ba94318c3f0c124e167305210cd2c462835c2c29092913e59c238550be455431213dc9f844a46434938a518c119570891611122b5212620822a82246155c18c6d13e11e3c91512130424a4c4a9a4227c49d7335c732f418c50cef27e2541a85d0aa5240ce3185d26c6292203e8ad04f2242b46d27a398a9a8e5e8cd246244570fe096162368cd09fa92489b32964ec4d87f1dc13f23c6092515a5cc7796728e07baeea9a7635c2b8c617c9385eaae08c18cb10ea0963b83bd490ee2a4d509d8d718c9f16c24655d1d2122b44d8cd24e23a5e87e45818a3386a0e66085d0571dc244d50bd13e1f8489d2494a101f48b1ae3548aa760dca283723a5549890d07d4a48a93527a1e4bd16216c978e60fa549070c126c1cc5293d26a4949894725e55c8a9931ae26d4907e0e62686093a0b6274770bd03726c608a493a295330778e62764e90d0ae668748fe0a2a7a398c113a1826685e9120cd14a399de24e6b8a90ee50893823c408c6354338790ae3051d0fe4bc484a51213344ed091ae28583045a423a49495d0f22843f83dcef3048a8a28671424cc3f959294484cd0bd28a84a463d80c645a1255c66891a8a3545253f3161ac93a3e2a624e4748698b1524889389d3343049e91d23e918488c61312446686e19a5687d14a21221a4a52731402e96512c8388947c86883a964bc224370ce0fd773161123d94767c1124f43e942295331570cd48c9a93320e1f4938810a12448e8a515a398c1880a1a4d84493d21a3941f907152a181b4c127c2a4989331ca4544489d1421cc52a92121112509ae0c12242a8309022b44c8e505529429422c5b1e41cc1cc9f20e2243c9271b423c2e8fa1ae1b8329210fa4a48689920e549332f483))
(br 79
(br 94
(k 8 27 0x1212123949f87724e2143e89488e829a52434a78e90ce4496326a494b3863252398631d2494c184721a52cb185726a20c6b28e28e9f884a460e69885854528e4ec9a91527a64cc49312123a4928732c69391610920c9293b26a244979273649986b87721289805323c8948450844922194848731d21c4988a929422633e1c4448991524946ca524fcc28908ce21a7b91651c838771d26286087313448418cd90a509118c3dc6b07d13c12ce50371b422d851512a43c91e0c12246c8460a6098359061ae1f46506b87d1ad0910d24e8982448f15244c4288b14a3a43292912452436433a526286c89109a21a3e88f1cc7b1511812843b8d11294349986727e152528e924a1231cd310f723a9d84ec8e9ee53c8f1230a93dc53c5507319c628774240553dcad99350ca58a998a07435c8f21a62c928772664fc338ae15235c86a0e11e35c3ea8e10a1443887d1312a4728ca28a3bc7293f1a2434998e944c93)
(k 9 32 0x13d3dc730ca3bc728d128e23c4089d4243b83043050d11e5084ecc113a194688774249112741c2451d0359428981cc3f94223c3c94912a194408370ee4d8458fa1261268490721a0328ce2046282f0761f4a988359c3b88f4749188494551c9880fe4d93f24a5144788b2852710d0a14a4f704d880ace3146511e14c4190710a1249394a252294d9093a624e84d8650fa3449e85305e23c4183585b14224c7706731452a26226226498491423dc3656f18a1b2869225480d24ecc11de2423991527a1dea2913284305812ca1944089d2924d4869ae136454479352964bca984d35c33907484949010733dc35daf07115ccc92702e8410d6b69421e428eb09452868488915227422c4849f9090634549313a4949189d89a5ec4ed330ae1fc938ca0f2528b993b13a48d8313f262404938d15947484d88a92623ca98a50ee2242b8d744c0398fec089b0e24d4408a92843598f0f21b44489d2264195a0a88e91824992229e3f83e9524fc4751509114a1cc9f91e1151ca4fc97a764e8454d748c494275610fe24a4fc529261cc8a8e95240f23049e96326a1fcd728e394548a4a0e4fc4ed3326c1269d89d9362664e8498fe9482c87d24a4cc9a89d28e24aa493f15222a489b20351a4388ad1363648b03f9b2394a11612424043952913f364304929529389992744cb1))
(k 6 17 0x14353ca112658c50c318e6568aba2a274ae84ea6a49cb28d929225e1dca994b24e58c479491de588830b113a6290d)))))))
(br 145
(br 79
(br 168
(br 117
(k 8 26 0x12f1de1122f5470894fc195c70608bd2254508919c02ea3ae622a56818c9d4f42edaf0e62222848f0cba7e26a5d8ee0b1122424a290e11e8a8bd15e26a5d9331b22861782ed3f13f3647709d27a2b4a95dc15aa392915ea783889509a284a19292a60dc9f962a38a98fe61ca29152124f44e8a315a2ec549aa14315a65983266196a28b09b2274c59650bb4fc9d9471aa106778a297a9385244794324e4d41e4cb0cb1f4509621224a89894914232d3d103274849450949626c91509d09aa523295e1463b88a961126274ad0489b25e9ae17651c4c50322a1125e93d15a1cc90ade13a2ecc7)
(br 107
(k 8 27 0x2047f0e24f44e9271de13a28c1c4292519810f21ec9110a2b418a909de9b85b0715141c4908ef4a42e67ba4e5783587136413a3e85910e23c4c87f1022546ca6a0a1a424fc9e8ef2b4c11aabd9032222545688f25267c5ec9487b4e43894313b49c524c526e23c569351124a43898113a51a7e2f640cd8892122c6814c3d88f17b4e44a9226349492715e1c4ef23a0ca2924489d23a4544a59f0fa2b47914d0f62243991d262254a988f07b14654d110794a456a4207124c3f98209354cb09290fa6c89082b5215b45789d11e3029a931182474cb2c4484569351b22443e8c507b3bc3dcaf2842bc7794918a1ac4c88126a6940f89d1464186c9452865ec23c9122a2523640781d0a62249e838a863bc32926252248448910b6628cb2f41e42544f479112608c52121124e83292213a5694e07f08e3d86310e4a43e88f0e22843990705e2b4c7)
(br 87
(k 8 24 0x1743e86715c588930f620c15c6b0b15bca98358cb1161ec418b1126364710ef2f4454ad03e8b113228c5722a365350938ee0ee948bd14222c15c6b2663dc439531061ecc509a8fa53c999270ae1dc4387b1824545d85d90a24c1f4c51620e24c84189324253c4c95a398a79392a41b22c4628e68382446b13927a4943bd6125e4fc890c141c5682b8e20d6224a793d15a32c5191508e19c2bade0e2268949521cc1f4448912c428a4c4488a92124bcf724c224c528a4493d22653c8489102e071224370e641c3384cca29120ae3e81d21241c930b149c1c4ad0d1162548bb06b20e6285d86b1dc5bc628a910a22ccb0778cb18a1c48b15a2645883726619c47091071224428bd1320cc398370f61dc988ad24e51a6e3283d8cb1524cc244bb26224c4c4ad0e620c2263d8a32623b8a78ef2c28883b8912c42ec8718741c9d)
(k 9 32 0xee62b0a4cc6c88305e6a42f5612e617ad78a1a9e2e62f5350bd474478a712731c2647f27a0ac24c710a61ee13a3f8a726a4cc9395a276588ef20e0632ec638a90a9242569731433449e87709d53c6c8891091c4394b1054a122f4c50a14d4779071351622f43647926223c9c8d11454544fd0913527e5489a93a17a7785e9ca2c25b55d0bd31d2709d11224e538848d64c46c8c74ec52441ca90ce49ca189390716228ccb29e0f22156127631c5ea3a4388481e88549c4a84926a264778a913a126408c5028a126c85e8e21764847f0a7444116939391ca4ec1289390a53c838891023549a8ef1525085d90706529cc71391a29984793713a3646a96213a2245e893162898fa1de31cc10530ca1cc358a9092988871311dc24cd527e4f42d88f14612a449621ee5e91507bb5a6287ba8a1d2345130a941c23c0bd371aa254cc98125e5144e8570fe9382a87f17a21438893304888549b21274549886a952364a109d31c1523287f14241c398c518231c6c88922221ca70b08713146c8570fe2543286294e204728c70f63444ea120a70bc3641fc732de2a4628811aa2747717352415249c774744c41dca919423c5e9122e61cd1315d23a838688c51aa274a38890aa2a4930a9b1e514499431521fc32a1213f4249c94714e5c44789d2ba58c6394927a225112ec91))))
(br 80
(br 195
(k 8 22 0x2148482eca50731dc7f0e22126588f07f1ac1c48497b1aa62c930d92422c4478891262f4eb03fa12628758d918a548ef13f1260fe0ee3886720e0ac731a20aa1fcc71521764c50d1de3ac6a88f244116118ef09a2249d9091d623c3b8a70731ac870448464d4868a92de2644388b0868463887b9de3acaf11507f1b223c5e83dcad0fc4fcc124c1588709e32c428af18e6b84c89222c3e8af20e5149e8894a47288535a1d6082608850c54f4588af02f294108671cc116589022523ac849522526a9970b13441cc8f1ec2446c86146a9ee56ca388110a35c848c54a4528628ae31c304548fe1ae498488c115e2141684919650cbd82b1024342a8d518e268448b10f66888f14c0ee1ec910732bc6090d1aa204428eb15231d03)
(br 45
(k 9 27 0x7294a44cba90927e4ec6086c95221c578579091aa204898f640c1fc528af22c1cc488af0af434898811aa628a292907f49cc58c51aa31cd71470932a4eb07728e50ca99332de0f6a78d111e2b44486b22624c2c4eb3bcbb0ae21c6587b2724543f88514a21a458589aa17a3982a86229c838409ae1de2a4c110d3942245d95e0ee29c83aa614eb783bc733dc2a4538b123c29c4598eb988a8a28f727294856c7327ebf82bb2e2524394d0bb1b23147789326a5250d07721a978629351de24c3f8a954c15c9488912731449a9e0bb4348a8931de5bc7b8ce24e224b99532de4f47b9350fe4ec628ef29c3ac8689128aa38bb8a91ee29c8f1311d66a849caf11e4ec6a8a941c2f477891162314428af1966b8848bb0692a45845518a3a48105d8ad49cb78eb0812a4c76e426a3888a9121b4214578870f6304304710f71fc499071cc4a5131271764885891e252548268489b24c48993543421c589022926a8a389fa4e7587b8b10aa4d4578c52526b85789110a304728b13bc1546090708f2ec29ca931d91)
(k 9 26 0x1350a60bb49c9a8fe1ae818bd24226a498489520feb686c9091372444c8cb1523548698a18a18a1dd091091623549f88f49c6b8a90ac2c4548a515e434478f610949c6b8a50572bc5e83f962272424c51c4484549a227e484a690d4441fd4907324e40ceb1d2126314458a90d62bc758b11d244cef1271632bc1d86b0d1424434bb27e25214d53276162408a2a2640c49cd507131c478208ef27e23c4247107b53c49c7715a3441c50722631c7314532e44ca79261de1ee3f8779824fc578c735c49c779d60585482b90d1221185398e21c6a88111e14e398530b11ee3889aa062063f88993524c49c1c53517a23c7494a0fe49cd71090531aa4349091349c7b03d8532449f9290fe2a46a90d3143143147b1521ac314af2267784985da4e2a4eb1444246292107489ca125d894a1a4849fa4e23c18a3d9092a42a421cc52bc4d44ecc51ac2a42a8c544c1fc38935129314898812062a4479962263646090915241c9313d26a2f4568b125227e6a88110a2bc639ae1b21cc549d61821cc578c515a22c529131d62c4ef0a42a4588d52122040fa948d91122c48b08b2126283585718a1168695e122304f71223043388722c14ca7a6e1fc5288f20e31c104a715a3443b8e618a1dd130a510d31427e3984887349c770914d41dcaf32e24e4484487726a8981195224e198549331222240e82b3441dd0711e5d88682453518a1dc731aa31c2bd3f40c3262b88120e51c3f8578538b121d270d224e8989aa661028190d0850e25288f32c2441cc4794a077314538bb1ee34447a1239431484a8e0d25490724c15c948d514e2526588f0f60fe608628550fa58c478770e25ec6c89127e9386297a196428af18e6b8948bb15e2f46a83b95222a5684991e176639d610e14e6b89114a21424c890813944a5131d615e589de00883)))
(br 157
(k 9 31 0x2b48aa6a4cc0d6318388484af2f49f83b12a2941b4ad4d4f7073364222242568c6538498711220ac8f0d915a2389a90235414a4598e03e95e4ccad97927a2b494a6a26a9893a0c650c4a52129a4444d5391832b69088f2f211c3897f29e64d3513a58c56d032ca41c9e9471a2b084a52123a3956f27e0669998b1aa5886452112268cc79851d24e4485491ca1546c8af102354890bd081364584948eb15e1c4c589527a364b12665146a85389e9166386052928a424538812742c4e504294515eb09333225549e8e91b22044e8d515a448448b151c242449153445153f49c2f42f47103a2422c28487b18c569311434742b4499d628e9f9131272bc32c4a9ca40cc11212ba5243dd091214e43454527a36483841dc530a4f44c89c93a5142bcad0b14943acc114e9484088e94e63849891354a9052a6e1d24449c9090e2b099f2261222948a99f226255910d94a46a8a90a720423a9c96114a4a4b10d54cc584194a529e3648a8ce88115e2da888a94a49993929a5cd2131410e1f4949ee5d4728852ba514898d714a07b8a6328492bc116488950ee21cb28d710a514632c60ee3982644e9ee4e4c19131ae5fcb195b1ac2527b8772a439454a8e24e5253d1d209d22c21ca91ae538a2a6628a5e8c106aa661d2b792926e35c4a474a4e2522c46b88714e534baa422ea0a50892bd611529094d2722c2aa857a620912bc5e8a92666893d3dc7b1450c115e6b96f11e2ee3b87327a19c938873ac2425286153955489929314ef)
(br 146
(k 6 17 0xb0a7e4d44d5291d21ae314b0a72214a18c1103564b78759de28e988304eb4cc40c18e98a72364589521d64dc488bd2c23a44088518e43481a3a2728986c96126251c222b097a534639852862b509)
(br 69
(k 9 28 0x13d1434a4549652bc43a8a0fa5889d13d514af182484748bd0588fa488270fe58c4f48729e1ee94a6207d14aa28831126c84c4bb1b214a7b8ce09127a4a53129c5149c9631453bd03072843a729887151c484c50c52868a83f94f121314bc9632c24f4514e51a2176548629de4c415e7794522a2a43f9ee43410e9ca8e26281a3a0409b24544e853a520c67b8e95149c9474fc2742f432929047444aa88314e51c584530b2629311022ee608a3b520e6688688c2ac65483992922a4c4a28832bc2bc710871ee2745495a2c22b47f052a424545e8d11aa2048e89d11e1c46086728a2b4a693112951c548aea86a7a122124e48694f11508e2a484a7e3bc6085b0ce514ada261621824fd471062f453c9e9731aa5dc4995219c28a4395a23ceb08315a26a538bd31c3140fa908d129e0f25693d1ca244c98a9132122ba89b891314608712f4c485da9a0fa2bc8505518a2b8608694bd18a90834a6e2e6868d5102394a69121763bd391370e25886093a1fc5744e5290bb129315211294343489ca8e252b28af0bd3ac9e91532c4544a4e53a527)
(k 9 27 0x689769493d1322046089115e40c08e939b2182389110484bb254488d71063dc7f1352b436411e9a9272da474988eb2de908d11ca354b112f1ee0fe909521214d46c90910a2445e9114543dc84889a7e2bc1b50d1022a46a98a0b14849797b27a4a4548ad0834cc939451d62145e9de1b21966089110a0fe8196117a5e4388af081962988839760fe5488693159449c9d1274f440c8991d15e6289e8b13441fc3589396132c4fd2109d45442857ade1b25e86387f2ec998554a1a4e7b84cd2741c36457982948578710389ee938ad4244a4c08c720e49ce90629ae2bc9f89ba121c489931444604b29031625cc9091117a314ef29e31d35252594bd83f8d5614c494d14e35c4a49094d2629385d9a230a74911090a6a4fcb2903292515610bd1822bc6b95d292444bb8a94f45ec539295bc36490911212978548549a20f6939730714f43f88492729c6b9ee07342415d270732bc0ae9b86e0744fc8705714c8988a8939221fc4e90935c5846b89d2925381044c8e62a4299651625cc818811aa274a49ee62840c2d8852261cc178f619c23c931313dc5cd271d21265e8eb1ae12a6089394e24e629de27e4846b8eb1961c4849152b41069396341c514988d118a3644a5711d224e6597329a27eb09750d912632c948b9a8a3ac5156f1534749a94d2629084884994e5b45689f9212f4689313563a45157319639432c90a2a18275ab222a5149fa921ae564a790757429c608650e22a43dcd10f72b472a12a1866c9939))))))
(br 61
(br 99
(k 8 22 0x1544291d12a13a528529221cc2a4eb09a35c3e91513513257c199de3648f81994a5dc585352621b2848ca0ca4dc8693149c564528c11de9e83546528c1fc4f52741c0ca66909252364519520fa4248895118220c458a89de3b83bca52a21de2a4cd094a429a8949852aa47d090fe2c29e84855f1475447789d8ef26e4352735d8329c49c4a86113224e9a91d0d73bc99822cd92222a4a510947c8a8851d61c4488489465e81b232a6a074299070fa0fa3b8819de4448f94f1d62144884f0e21fc5702751f2a449c2089d091294d907123e9e9610bd28c6b88f0ca1342b91521c194888af94a0c6272778954ec29c9e8cd5442752713b41ca78530a72123b91f10a244438711b23a8d1)
(br 101
(k 9 29 0x13b054a6e272af97710251c3389aa4e4584a9ae1491ca3b9cf22a03c8f9272bc3ac7f1a516f2bc831514844382529c916152939331215bca70af12149c26290916224454e50a91c421c7f1213142bc4093a07f5154920e2a241c439a22e625e4a45893d1dc839334d5a3031521162214608af11e458711a227561133149266a2a1a24e68c848939d617a438af88b484688549ca1ca8683c9ae12a22c4c89d26e53c7290d30457c771063182544ea6a26e24ce785f2de61cad858aee51c16d9711d41c6c88b2a441c449ca08f2a44708b1392a4849071ae20c448c612a21ca2947212394838fe28a868908a921244cbb89913a51c5783a9ca6080665795222c529090fe35ca707d14a22c238d710e2143197a11629c4745f22635c4389d1212bc8698aa98294572749996b0ce35c729210ea1e48a8a523e578c117a15e22c6b94e15229c4703b95e4c8538c614e508a38a7254274850a926a40815c8b22426e538fe344314328e20af4d418cb10fe4381e57720d03)
(br 87
(br 119
(k 8 23 0x16f40c9096b3062dea78a898b34653d4514564c5751f16f4cca9a6e6fc75d7f16b49cb98ae29c9d99f30e0b59ee9b8eb25267c8197f049a52a786891f27a53d3316b4ecb98a71211393dc47d2913d4c4484d12d661ca7aded388f90e26e594aa8cd23a494b58912620650ee9b8f7089314949250335ac688875445854527a5cc10331a1b466b065945728a4ec988830660dc3988727aa788187ba8aa98908b0a8a494b994e2a25151f13d26293aee2a22661032663452124a30498aa29b94534e2c25dd291062523393d16f4e45bc270dda6653822ca761c4a44889328a2f4a88a8a066b88683694e4382ca5645730a35c5ea6e0869d8529311cc4848927a28a0ae90a922924dca28c106e19a4484913d2944c8ca2665149d3dd5f)
(k 9 23 0x22c3e8eb0770a314a2aa524bc3ac271260eeb783ac7714235ca492117a1ac498a74dc0784f4772c2614a79491a24847589357c22cc50f714e53c732361b28689d04f49d1453648692716221a538ee1391dc4386b4a4839624f45088b2525fc839210362144385f09c4251f29e3444846c9ee46c499520a927422c5711235c83821a4e0ae62835a1a21c7b91b1261cc4f0458a7106548688ae24e728d70220463983b8571ae388364a91242845489309c2844889310635c4f01988b2c43a8d710e1acb08a7044aee21cf710624c8f0570ee41c998913141d6a4854a6a244849112c24e86ca1a46da31292420775dc53c9aa6e1b2979870d955c8d85390e0ac7b88ea0e162689521352924f4838d12a4388721a21a27b8a49b25bc8a898a42c487b89d1cc344388ae122126688b11b235c2494924229c3290713a14e25e9990913d3dc908979a24a48d88e93541ca90a29a22baa215228a4a4a48894cd0d10d0f72f4368a7952116848870773ac8984850d15c3dcd7149274c50998a2b1a5489baae4d41cc2105d6145e9592e619a8385287b8922a8278310da22cc28ae72aa61732749b83c89994f1624e8b994f12647c532a43dd1b0bd1cc2a25889d5848a88909d0773ac848758a95542748913b1cc1d6a8a4a26ea991f3524744251b11f5cc1dc5289d15220ca684904e1cc8d91f126a78a489ba424ec9c9ae628589a20a7a6ea88d123a494988eb0da2f4458528ca2a44189b9ae21c1b51b0f726e5cca78d72664c49c95d1515c5451734d47112143503))
(k 9 34 0x899312123b85888328a1d4a387f2c22240ee2522f8ca628548c52522486293a2268694a08e9522049a87112a2747754426e6dcab9472a4588a385717ceb0b13342c4244f71cc2950702be9d98a0632c5371024d48486a93a17c4189540c8393d3164a4a290d35c1ae588832264a40e90913a3ac9e82f19a41c6884e8be1cc4f07712a4346a8631621fd2711d54c8888b23e4d452889132328572361fc8a8d92521dc08b4ec998831325298a28c5dd0313a3542066290713a3988127a14a4a88e8815643354506511e4dc408d52522749ea6218a55ca29610651b24a49788311e204a69452625cd210fe2c293a1223a3350d044865222668771024749e90d12a19a819821021de1821fd211941fc6c9121124ec6ca4e5242753502089d276b08750c623c4c8951b44d53d0329b2869ae5384a95321a204249250d623c5487d09390d29208e8fa62931484c291b27a5391f22a062ac254ca494e65c9e8d13dc4a81523eb4614529d091b20fc4313245889153151304d70a50fa23c930294a7236494b88933643e9511ca4553510a44c7589109e19c38822ca99492ba3949094a146434608ee1c4548811a21ac116848fa1168991508b3ac42862922224418978a72a6498418932a61f55108b126278629aedb8a884090d3149a82125398ab085329e1c4758d712213c6895f40c12251942145304ef2f40d921a224434c5206db8f72b23ac770be18ca387f0f71a24587328a47c5249a82f48b1629089092a40c7788d99a2623f85e94655ca290d090a361dca90a920e4794e15255c4a86d2c2444c29712263aca48911ca434a990319a2c45293a0c529c9e8ef11e2f42994f20e13c3887735c87))))
(br 49
(br 101
(k 8 21 0x9089d2b45714e17c4249b98a2262b45dabe51c9d87f05d8ae23cb289ba42759070afa6a2246c87f08743490a4e114114538a32f4254569272ba5245dca517a4844288311e6b89089d21a40c458bb304126228a72a414e54854902314b08c10a543468847d4522a54cbd0a924e908759212b4691491a24c48f9852c64e4728758a52623448f95222a818a18e21466292705da4e41c8d8a515a4dd2121a8e82953516f2a290890a3a10e688afa063044a51505693549c0aa2b8a34dc1993b0ea14681881aee0fe4dd4713d17ceb0a720624c4a88911e6b84793944cb1)
(br 107
(k 8 29 0x9128caf9973524e49d9252e653c3f91d40c8d92910e1dca98819612624f49495a122638691aa06c94e1a5612923143e85b49086d3143a83b92526e29c912622b40f2518fe1c46c87d10e534a30e21b4b596327e51c449251aa5246c87d18a40a061d6948cd08154c5291b2c416224d3b212214a99652222645287323c2b4538d52a62c4950a73041825397a09124cef0489468685388f19a454368930c52442c23298218240ca487f236448530ee41ca781f10a25483)
(br 99
(k 7 20 0x47c478a323a2443985491d13b2642449e88f1523548ea4e22c1163284120e1f4548772223484595a08128c888691cc40d0929c16c5388b1fc244818a9222364c114714615c3f90e11d1f4364692f4a724e40c848d922248494953266214438770fe0fe568d10e22a4a509d3ac0a749c888d922c29c7f1523ac418850a521c19c9d0a51514750714923e2f4a30a9344bb)
(br 93
(k 8 24 0x13515c5f0fe21c8f9472bea2898892444a50e51524e8c50a9544244364b994a938688c5222518a89aa272b28450a511247c8896220e1512a4448a527a6a4538b15242a5651211520d46097a4c46882f5215842ee549aa1aa12a4848517aa983b8921528f899a1a8e8528931d426aa88c117a9281dd2109c98a53898a4e24e3f8bc8612524fc6a86ab02594a90a339408228cbd126b08429110ea544938bd3443949d42417a519650d2354a98831510be2f4439522c42a4a50fa2423a89085f22410e5493928e304989111129281a4bd584eb)
(k 9 34 0x1522120f74853b15a3648891f27a4582a4654fc4e82c4a9334354230ee24223e2f45b1b22643b8b121c424950a92528682a48117a0d4370ad40c23e41c8d99a9a83483f10e23a5e8be06923a5e9032222247309514308b364bd294484488812664344e8991aa6281a46083f1aa20c9a90d242458230cd2b49988d89604c8386086e1dc2f8d609e95223e56a3a19a588c113b2442b481aca18b236549030fc40d0909113b0fcc509911e4cc3988b21a3049f8608d241d5308698a2b46094526a334570479522289f822c914ecd524c21c7f09c8a1a4247d1d0da5749f89d28a33460840d614c465d3317a7782f4779392621552f52113f594869161fc9984d0ee3652700bc6883f31e40c99aca3990923e65c938f713a4345487b8b126a26e5485ea4e2748692210a4249889d266454ae93f24e09cce9451122548990d0a93acd508e8ee4249395a16223d070479222c5470b11aa314548fe0a91aa564449090a94748694513a2549129c41c4c87294724e5899a354a91b2454a195d27e484a285329e5849a9270818ca1d48e8d50925892921a2744588909144c728851a22542283b97a1622f4eb0b11fc668aa08f2a4728448711b21dcb10e50ee0cc9a92712a3986695a1a2b087ba8a162a390d13a2527486297a0fca50206b0902224b193911e444b293d22a51c388d10fe62c8f8d924e588e517a24ea28819524346289d21c2b41092944c91f4dcc51ca15a669130c52542c4d11371a28e9451511d6424a288f12a3156509110913a6294e49c6a90d15ca3)))))
(br 73
(br 101
(k 7 19 0x21c7f4a48722c1b83911e19d2108b29c22cbd1ca3440eb2c48b11544c869454d4a388e8e20a722ca920e1622044e90d2ca4dc8e8af952424294485093142f8909351f463c3a9d61d63f88ea0e3b864c7107744c7587592129e9a9330eb4dc4782c4c39d655c7f0568fe17a62a121511dc1a5092a42a4a720ea98a29090c512a2152121a454d7)
(br 93
(k 7 22 0x7593d3544088f2122144888328e1aa7b83b91b21ca910d0bc3e89c89d1521d652897a262c5351570771aa2844e9464244390d28e44cc51471eea185283f09092a3944e8611ee204a310a1d6314898f72a45887d0f723c650328628ee5487f0572846087d13a2c44108e88714a5eac21371ee2444586507e434a918a5783b84515e254d10d52241dd07)
(k 9 33 0x40c868204992364f4329523643e8690912944746726a23a1953b090891314d709e835112194369452068e8692a6458604a92126a89e91e1aa58821d312b410616247952668244991cc514335210a9524749110bd4c4118730a92c254c589222662a49f9aa4a4514a50912426b9de15a16b2c44e9452129b8d92de3344e88b28aaf9431552543c92906e2065288f2ba17c7f1454fc2b4a89a25241c4e521a145194b28a115a10e978949d60dc4884519a434a90ad0912a4d50818fe3941f84f21a1ae4385f13a254528aa0ee2426b8873324e43c8991222724e92914a44c2f8e51523444a89f91e2f2a290d4d421247c99a5e1528e9072f42124c43c9292a46b8cd29c40c5891d12a4d48983b81f9d609ca383721244c2995207f2c44e4772b24749e96525e4d46c90935c838870839529488ea1a1154dc849652525e89293a6294619a608458b108185322c48489a1a20622c7313a628ad11e26a50c4348b27a41c7106505286a2452f2222646088515a0e6388a88c51144351d0208e2474988872924241992f5944fc8f2f44fc57d870be10e56853aae47c195370a740c29d7b1160ca8681b95753c13c2c55726e4e823c650be1a49e9591625cc459ee2768395230e1527b87d21a19c54d070835ec23c9f8bd12219c86887224e502f8731524447126a584588371110ae0cd2903dd4310e3891e46c8681947126a50c3984f18723d37097aa2338a7a0e6884cc2294f0b62446715a3443e88337e66cc78272a60e623ca736e48434e43a3e31429d290a70cc1d64796202796215a4e5331a222c8f890a523153710e3945709e9372aa8e83eaca28aa98ad14529c4ed2907328abf82996223a418b78c98ae478489292a25ad1f07d2622b49d3dc4c4909294345144e90321a53cae84ea524441b4911d631453c56a42544d73bcaf)))
(br 119
(k 6 28 0x15e349211534744a8349424fc528573dca7841a3e14e44890b561accb95b0fe2a654856a8e0e6978a998a24e474810af4341161ee528ae9485397a0ad23e4e98e23a7582488f2c429cd7)
(br 101
(k 7 15 0x2ec528b146c4e91f15e2ba8682b95b12a908aa176154e52c4508a532e56c4a90d28e3886c9450e28181a22a96208c388891062bd43022c952c4818e521a2647f08e8aa5e84d53524e278ca50c1944e91600c1fc8909d08c2f53d20e20ea985e8ee5389e8819354e48f92911542440c390b1344428af17a5682529094a25e4743b94e20c518539021328685393a236254329622bcc5)
(k 9 26 0x2a4a93dca391f27a4543a8890e22362482443b86b14e578ca1226285389912a244730a14a42a49d03a8cd2ca5383b1b24a44e84f49c1a4eb08694e2b81ee508aa31440c9094e204428409222544c88e95a18a3889e91d0fa1846285329e1dc6895212929d0d13a458514a92e653cb092712a3445e9470a7224264c511f1c414e579350a6224938710be53d1b0a74346ca5e0d92a43491d1d6454528ad0e61d4c702bcf72a48f8652524544085721a3944a8d10a61063a83993a09c3b8c71124781ccaf09223cb105894e53c838890a61cc9785723a3f8a28d91125343a8ad0be51c484c50c51fc9e866cbd1523149e94e3942a51f0710f707622c2bd6526a13cd120631453866a1a1fc570ad23c34449d6d302394758d918a14e54931081244364cd0eb40cb109795a3942a90d2744847b9252124c49c9652763443f87594540c7298527a5245491f18a8e82b98e51841c9791d21a4a447965162224a303b92213caf2860aa3a848b2607520ca511611e3e8434891fc1fc5895110223ca186920e344868bd222214951650c721a4a48393928619c348aa5248f93d1124444293a1594345e911262424908978fe59449d1d252274a985791e5381dcc70c74f45186b14e2c41244293918e1a44191e0ee45819a522048687f0912a28d834a0e54827e4c47721228c4891b2a46393d0ca1fc8688949424e8691d11d2128d87d20e4f44245eac222258469252274c52ec4a48182846689113a4e44849c9291dc3e8c5584b128a46ca98830692f44a88f0a331cd7)))))))
(br 151
(br 73
(br 119
(k 9 28 0x3450929c5885b1124e4a784fd31272344d52224243a945244948999671fc2520b61026a9452425395207c889371331fc4393618a5088e86d26e15c188f723e53c27d092b42f84da261527580a94a4b0973226444538ca4f879088a6e4895715a4fc218611ca5288f99a27e252988c543431416c9f14a474868f72264a4a290915a6b85390914a1842a87928a1229e8f71ca4a47309b1ae2544489927e63ca39032e65242b8489ee294ab91110e47c850531ae4fc27cad18a424548f71424344c91f274244244731d617c6b853a4a13e998872264348f95727e204bd03283094a2848691d13e3384f912344488c5aae1625cc998ee2869887d0759523943ad0916227c530a513e428424484eb13e1dc670a61f44890d2224c5b306703a224c484894a1ca3b852aaa0ee5884a90a2a44fa2604485093e254ceace5cc6887719c21ab393124a4cc8983f05c2e6284688eb19c59da717361c9891309ca985317351c4898f121444ab8a29024d81f88e92219c8689d05f47c2245087d1624c4a53dcbb)
(br 98
(k 8 26 0x2664a45b53f2061253649ca6e1b21fc222a886cade405370356a44e427c730a314e26c758772766b85e95e4cc9127e1ae2f52948401a2a95d0694943690209b444d514f11140c9493a2068f85b4948ca15e8f840a4a2646a9521220a35b4488d90d24d4d72064949ca1a10d0e615ccf95126a54caf1372f45283b27e1644089530e51c538439968d813e9c9354dc9e9531010e626c5190e4944089c9aa4a44d426e48a724a45194d434434435371aa4cd570af13e2045493a1461b47596d1024049b9290f255c4e50d35d1304f922236354d484e45537a54c38962292409372a4c690d1d24041f412a3c86a4e5214741ec54460c929424ec57971545214dc1ed690732548991f28e474949650654f44c871090a521b53f0244af2f42f58713651c3693746c9c8908bd2521c55d0912422bc1a87123e594ae839a4a1fc29d391254741cca540c236329712a429c104a93542944fd1127509)
(br 84
(k 9 33 0x2fa9e122688713dd4f36640c669730be44c12c09c9f95e4ccad0ec68a3661c345570ad51c3f8538ce21a9b85692a2842e6869760762ec8193312a4a4899731a253c528ee14a0a24a93612224a4e4a527c66c6886b0f2142298a512a1eea79461221466695127a4a44d9092763ac568850bc252869ca04ab32b385789f03bace9b8949ee8686707c29cb10f71ca46ccb0848eb0cd28cb78bd2a64748d85389f4a4ad122364588e50aa0aa1b4710ad26427c8509b2ec1a4cb2042b49c84d9511022c4ad96f0d254c8089127c4848d9454dcb59570b110300a8e9312020b61881b0131dc408545391545945f13b2444a4408132b64043687b15a4f88d93f1a4a713f27246c9b8538f26689b8af2947589481393e8988d853a524dc5291f51c13e4d951122394818bd05e4041d91f04f0ee418b109f4dca99472d655d4f0d92542b44fc9494e5182a2ab8a52120994dc3f8f229c771ca46ca39962724048e94926a5444a5310af2c47293f1022444fccd3dc19c5385399a514b98951322024c49b19f5ac405130af2941787f1463943dccb1022450d0848a53dc9b87f10932c1dca32a24748987b92246cb3853c83292254988771ee122528ce0bea39a2316424544578ce32c0d4eb26207eab84da8e0d27b8658a61ee3aca309b2144a4d12ec650a49d6434a3857a3e1fc20c87182254509090368f714cbb236106668579360ad2bc3687f1b23dc3b8ce1d62945793e4e8688a713650cae92527e23e55c9283694e8491b05da7e4a5131292ca86858a060ca29c7593e27644d331311d6424509330e23dc5a51d23e53c27d0321a34420c6d244d5)
(br 56
(k 8 24 0x1ae4f9370eb3647b91f1022664a4514eb1ee5197a3344e4668519020ca6c89518258826e4cc9f111364bd20217c7b91f10e1ca4fcb10bd194848cd54c364990a31625146694a12a2949b09f3548d85ea1a1d613e8188fa3647d4513e3349c93123a7b90d27e06750d670911a25e47493d20219c6c9394d42443dcd120c43428aa89a2ab83c8488d92f4138b121c0ca5e90d2126b8214bd13740c9f96d0ce28cab86526a20c9c8d10bd364848cd1141825e8871cc2c42253f2063446d09c9ee3442448709127e4190921a55c9a9ca26a4349b2bc2c426d031a22946a945122424868fe21225225235cc12f410a2043b9612e24cd450d26889f94610a3f86893618223e84a061a28093926a334ad)
(k 9 35 0x9b93e1b2444ab976226868e924a226b691f2064c42c4e524207b544ae96d27246c8f90d1b2394a28a510617c7b8870ce28c910e53345349284a8cb4e4508819b2236a283b9ca1963d8758ce12a4284f93a1d651881aae1427b81ca5892a438990b10eb284911371d621d0906720c146848a525247c8d9351d60849021b49a9252621a44f8d1484cb11f274ad05693e4c48f957162434758759964f47298215a668fe09f5447288121a514184a32f25e81425193948488913106404a28cb21a6b8495312664e43391f21a46ca28cd29c0ee255372124fc308cd0a62142cab38ce29c4285b09a144348611224ec2a8cd0ea1f452933484929132062642eca11374d40fcb11cc4384288996294859ca393e304ad091101252609ae2120ee6088719a2640c25395a35c1226b80ee329224a42d93e304304cd12a104b110312163c224bb26e334a29091322b51d04052129258a6a26e899021110553053f2024a4848ad10a2eca291323a6a84288112268844d35242304818912123ac668a129e2b4594539028d83c86a982176808d92ba182ba8d729e33427ca120646c68a1a21244c9d26c0484b11224d9091063281d62446759c6b90a4f83b23615cab8f710e294364a70721d44c89d09f1b435c2024f8f717a3353514a0ca448851323e83495a1362427b96f2ca47c448ad2ce8183e9a2394af)))))
(br 55
(br 93
(k 9 33 0xfe08715e3940eca50852745084384e8989f007f5146a95549d732a246cadace64c4189b1cc44cef2665bc1943e89e9061022082590e142688ce1981b8261de7b8c78cb50c3bc7b89b09e47c5308755ca385726e13312255cad8a63b8418672de2ae5846a90d15257c033166bc0cd670831dc485090548eead8b38fe46c4256723a2257710a5bc9a89f24e3acab83905646c2b86b04e578198b61deb982bd330ee4d84185789f49c1b04d9672eebd8be00fac2939770be1de17c5350c0bc3b8962b610613ca90773bca183ba6a02b8a6244030361ac4493e15120c20caf1b232c44ace13e628424a895f1de4449e9551a250c2723655c9b0444ef20c6705093e59c4b44c09114c2589b1128993524256c8d8c50fe9b81dd2717315ea19eec1849c330428ee47c9b9b706e64c3383b2bc7b9472e646cad93f08921c3988607586a95749cbb8ee274729471ee0cc3f86893e0ee52b0617c49d3f28644c8f9461271dc1a205e6289b1ca5184d8663ad3f15e1fc8f814a274729450ec54a8664c1982f1963443589b0eeb38ef086a4e244c78eb0d217a8e9390c548414ab3a921dea38475672bc8d8cb22247cab87720c23a59c7289d2524d4b690909d24228a86a4e3bc889731dca1886a8e4dc198c589b19c3f84b0432bc28cf7236c1ad61a23bc14c9d1ca47c8d93323a4842f47794a1065487f1121b24d89f08313f11d2024192155c44c5313e23e778b398a4cc7714718a1fc2ba121522845789f24214ceb1351521fc4d95706e18a898433269b88f93114a4dccb95f0b603c1b8430ea54419814c98952274ae9091124dcaf09f1cc2942951d3bc1dc8707d5140a64f5314d42bd433dd53)
(br 87
(k 9 31 0x2023b93a12c6b83b0ce10c4c88510e4fc2093d15a2243dc44449d0d1545693d0d64182a8f716268893a8610e27c731d61b26588682245893e55c759214cca18d70ce62c27d530e63448d93726cb789f8508519a232c5515c1b22a97a1a28f816221c4291d3dc553943644a4f715a2949f89f0911064fc2da4e1eea18949d613e4d8424f7344266448f747c32c3d89b12447c8490d2863649f89b28c394b10cd10a345010899a24d441a363887b85149ba3e38838962434399851d60bbb0a2b5354cc47d672862664d88f8ce81846c42444d3f2625242951f2744884ea1a418808fa2023dc9f9371ac3dcd10770d6b980a49d2c42d80fa3b87913e54c94a6614c545271622449b93612249c4d8f750c2445888510e4cc4188d93a5150307d13326c338589224dc439b21032125dc9d1972a69489115313e4d81b10e0fa5891b3ac129264a19371ac4750305a14c3c8a51b246c898b132ca903489f1111f44d5012741f4d92da4742a529026ca94a5210ea069274730a92c41cc790ae1b21424e9120d9224bd07321c5449d8b3a664747b8b089b27c124bd1062a49109394959cab85705f3dc3dc871014dc5d45483ca025749f8ee12226cd7434c5)
(k 9 34 0x3dc3453b0c50bc4f4a115a6bc658530d608e0d9332865ccd39773564043c89d10256c568952669f86627e138908b78be1d44e8b11022b4659332ee15c35b4627ecb89b0fe17a41849ccb89b2ee9fb1e27e17d573061ec8f8d9a6e18a0950c53dc899312122141c86b2a44d8ca53424e7b89221a2b88095a0ad26c8104d93f4048484d0ae1d4cd1ca09b2a4b113a1623144a88513a514848ad3544044dcc51aa4fc4d9130ea15c4e8953ac24e869290ca204418629d644cbd1dc2d62f85cc588bd4fd2723a3ac9b823b0650c8fa8e2264cc8f96f13a3541dcc51ee17c6589910a3944a88303298a474908a511d4346693128a1ee6c87f162136409521622b82b8a6122688328c50c514cbd07313656a065182943ad1d4a49f899a262c2988315294241dc849131774054504da023650d06290225819477182146588c51122b49d04d8bd44c658831462665293109b3ac84899a0606c5bd472861b89994754c2a65485198a2241469993a32c2a4eb1033bd3b10d0372744cc9b19613a2981b2a628c26d4709c51c8897710144c259aa1622f4508c515a0dc528c1a262b8898688c528c50c819961624049485332e50cc993612c0269d86e54c515470791fc44c574dc5bc7304e93d2a44a96118244c6a9431d618a5e8d111215217a629060c528cb28ae0e6568298731465882a5331624ec9f91326d270a510d24e4889d1272ee1fc5685328c14c51a52206348948950fa50cb992715a39856890965424833dc9f02384ea266285b1823445e85ea0614c568eb19c1522422a4419ee2748f854a8e314364bd0d51525689b28c3545489b16c40d730fe0ec2983f8e6196a188fa2646c3586709654c8709b13a2f46084f9061222f42b8eb212628898d610a658870862b4d7)))
(br 79
(br 137
(k 8 24 0x1422246089d18a4444ccef5449ea5209d39419cef5a45e9350c54fc13a9493f3ac2ec17640a7eb085493527e5845da721524e4779aa272272304772863142bc470ae21cb28e50c132c5e8a3434a982c47740c4d4c18851822a47498b212594658bb1ca4a4b39531a22a29c9010da9b8594999291de1ccb0854ae613a9d8b99394d45949b1122523893759c2b90327aa28136578e60b9936c18ce21c4e93f00cc670edb308920c2ec2ec1b1dc07d60d6556c0cc2f17315c514a88a8a525e826d653ac2f4b99461293524042b90a5549c87315a2245884f12c01b1dcbb0ae28c6285b32c2f44e458925262b999d27a4d47b49c0d6578609624f4778bd1534a42456f048a72628568a3424d7)
(br 129
(k 8 29 0x4d89a2bcd48e929a4d4a484096221caa89b8833dc9c815a84a42554a789b54c448a8a7614652843af2276b28a893a109274a4955102224a78398b114a53c9b364304589d614e3dd330ef5146a857a1a51c0e621ca71824e4bb860a1a4ec3c840862965434519ee2242a4d50292425e4a69c32ca5249d9391ee32c928a318a0f26a96218a1cca50f7272998a49335151d040a12266758672621b2438d521a9f89b89995e1fc26cd915329653cb69692ba4e49d9650f229443a122ee75884a8e1472c4d521a4c511)
(br 81
(k 8 21 0x49cc51aa2042bc9d0fe254688ad17617a4dc4dd4f12732c3b98b1395cc989490d935c35d1114f2bc28a57a663ac7118a2b449d250d935c50caf1775bc49d4f1295ec4c5111761222bc88a660aa1c43fa8a3ac4a47b8bb1b244509062a9e4949b8bb0fe614888d10e2364b78ad64c3366c21a62a3a06b1c44e88698a0c55ccaf0f74044a48689d4cc35c470fe0830e22494a3ac2446895209d23a4244898a2546886621a1944188e912928f624e10d49cd91d6344728758a918aa486c9ee18a6b96511d083294cb0a88c54a43593508498a9b89a93a0aa8688eade3ac1d62b90d1c4a195ec1818a2aa525bc5486b0e624418a90a6e4cca28889aa1526889f9091c42c48893a3953b)
(br 65
(k 8 17 0x5949e9422582859d66c242ceafa252a88e91214cc31529066998d70af112a786593a21a988d563c2f4b2853a4e2ca998d510d2744287f64c5947b0a18af33690a922863a45e9310bd29c44a4a10912c5e93315e6aca4b461ee3144a5211de2023dca293918232d0d0a76742a4811aa5251d05ea3a4246b8891252146289293a2927b86b8a791257aa602b2f41ca429121fc524f70890ca5787b8920ca2bc7b9750ae628608c52046a82bd0921a4044093ac1852c9f8711aa34443a1226c758bd1332bd11)
(k 9 27 0x11d26c4c8851b22942444d8cb0c52bc6ca1a34e1f449c91204404545275142b84a4d927a2f4779273ac28a578a51252449d06521a4a4408a128e3444882585e32c1b8a712726cbb08123a7b88e9aa2668e890a9e3b8470ce27492899a764e4988e521261c3f89b0bb14f4cc35a8e64c12c5248093b28e4da860f64e57301ed534746c8a10b64d4848ef1aa5149d89d0851123bcbb85b4a4b99430ce1fcf71370fe4cc8690932c0ee2bcf70fe26c4a57b24a5dcad8573561acc990e04d0af2748e8571a21fc4a4b10ce29e16c3f9651025449d9363553308096924a63c6c93b1369986509d1369496128a15ca51de2b42e61943f9654cc4d8ef2ec4385da1293813a7baa632c5285724e16c359ae29826c9da664dc538d51621ac758c118b2ec2f531346176b98d74441dc0d8202908a52624249b109614a293d17a2b47294e12129c4ea7e15c578304a71b23142b4a50fe09a578608eb2043ac5393a1d66a84da1a15ca2a6609129c80a3a2ce2f45290d0f63149e8ef26a2742bb5613614e2945ea1a2b49d93d49c4fcd683314a4a43f97734661cb392714ebd849d5b1350a53649b1ca4fc2b8434d94cc6a888a7a14e4e84d9de15e274274a51aa4749f98ab983d9730ce4dc9fade0fe3bc4f4c52ee5bcad935065434939ee04d93d2e6524ef17a4849f890a8a3dd5313727214cc5026d091ee5155318a19c9bb262bc3dc90939149314849254742f45797318a99888a6a167136a99d60b98ca554a693d2a21dc758531aad9a4e0d949c7799317a524a99372b62a69892930a182888a99d615e84b365d81fc77a4e04b2ca5d8bd29e2b49985e9d64ecad96f59c2ed3719b15c51490aa61d62445e9ae1ca7489e9ee2762426c8a117a2b4a750c73)))))
(br 67
(br 119
(k 5 17 0x23e26ca989d12223e6284e8f61522d86b0e62849d9110812f43f839ae6538b1)
(br 81
(k 9 29 0xc2a861a25344d93d1765153f5ec4a42b4a756c56d1f06c94715a1d43b0fe524629b320256d4f05f0ad29ca7a9628aab85e8a91363b8cd83c8d91ee26c669012b610d0d1274fc1c44d94f0fe3148e971152848b112927e1dce51ee9486ca9e4349f9312920eead8c53661fc252568c52022c4218832b6a189b14e2865ecbb4843451114f18a8fad624e1ee9083686c9010572ec3a8891dc1229f98a18ad18e523a1ee4c45daf633457a1a21a2785e8af0fe5145898b222a78b594e47d7310d12923e4357b44c4fc5385cc629ee3b8bb09e07c270770939ee314434a928e4a4a48a72a261cabb361521ee49ca595b63c8fb2623a44c13d9319ac28a59734041244c456c5ea4e494c99492125449484766c2bce516b2c4c29474fc1dceb13f14e32c29c5cca48cb0ed9b36651d431471255cc2706c4a41494a4aa9ee086ad91124ad184d89e5cca791328647d3b01dd134e48e9471025149490109a1522d82c4a92ba1e4d10fe47c8885490a1a2a88b8a126a8474f7109514579252262c43551f2768184888127227244c6d21219a0551dc5457b2040cc4f0be53c2122ed6b07f66cf70939025ea42149204d114319714e2ec18a1da124c41c4775ac1383895d0ee3ac9289b66c424d92260ee2f50d19b13c9ca520808eb2123b8cd2965d49c98568cae94918a44ca1a7613f26a1d85121a728568bd14e494898d904a26c24240a865942c4eb3a661441840a8e2bd0317b16b1b22a93d2965cc4d86c89b2ec728728e21763f9470f70e281893a7617689a8a212244d55841b40bb1dd0d16b1ee588aa4248f8ad1ca1fc6293b2741845e8a71122525783b8ca274a38d19030773dca393d4d43f89b0b8a52588d198a0fe398f60aa434d7)
(k 9 30 0xa91534742a5092424347291120c3593b0461ec2b43d93a364b984a8cd1cc434939222a60926c9090a194a3649c87732654c50d091d662850d6b08c72862a2626a588851a212a344908830831dc9b0f712a26c5393d0da394688660831dc6a8eb21208c629650e65242694323e3944293a2ae5448fa262486707e3642e84d90a244358a713f64ca48a9a862f44e42ae219251229f8bd2922c53d021aae6887b8d56cc5244d8660851b24d4a192126ca486d07647c4e89118a29c4b2a4bb04eb3612c2b4204bd20c488cd11c2b48f91b2c22242b8652763644949d2122944887317a2c5030198728e64f4bb1d6484274951320bb1cc9e9b240c13c8309d2c4574851a2284569961962144c87b142344568a92060cc0b126c488a519aa984b1031ec6a90d1ca10326ca90662eca71fc3888d87b14321a14e2749291b27aa994f2e60ee89881962364a90928f613a9e94f4d41528188d88920d1f07b8922748688e2862946504916c4d4948ae14a29c3b97615d4a48d86524240ceb02023d8ee19c44c418da4e87919a3949088517a294588819a236420c711013ac3445494210d2024194e2244343889495253d4315422243458a6a4e46c92110a2b48d8a1252224a889914e65820c2183e9521ed1308321a09c2b84727653d43046226658711ee9383b82717a2ec1dca715a0e21546d07140c7304490612c368a708615c4343293a09cb98a1819a2612ca997632c3b85e8e66295e1221369a8bd35c096274948891b216c938730d6314808a99523aca18614f709d2a4448c528649c898d1202418359031ee5e95e19cad87f1ae51c53)))
(br 119
(k 7 25 0x15266a664449d0b61643a86d090a663484e8e619a4c8668ae0772a4349211424089992a28a4a490a3a30a4484086735c35cc504e89b4cc8f9111424242b84a4a91942a4831ae16c448731f45285284da06588424c11325e94e14c89937)
(br 87
(k 9 33 0x485451321064944891127413a23a26aa2a6604f2be9992746c5259313339419c41a265489aa6e14912220c9d0a1484428da23e394a482321258490ae635c1b213a2793632ccb85f0d60a92744c8910ecab88904c93909d26c9291d2421c44480ed39314a4a660922d99b30e3b8c2a6e2261acd71130832a56f07d30a0ee4d8892c2538549ca8681dc314448761c53311126e898899ae1540f84910a5eace2262b80cab38ee15cd10a61912a4a493b0e2489092627b843182514435291321d4588a726e2244282a50d1064e8949ca0a9274650bd15c2f486a26152264428910ae46c64d370f735d510a10e52749291b10d44c4cc994d406e292434a9092152908794cc0f82e89e61c6b82309995265c3880f04a1f43a81f27a224c98d720c2f8532364dc9b0a90891c4589a2a984489b0e22a2728e61675ac49c24eabb863448489a9d63144da2613744c3308364c364869392d635835a76101434908d12922f4b7a366ac2368993b2426ac9ba3e2a246cf70bd1cdb71291360ca4dd351a349c758c51ae434a30b6a1a584a78530be07c278a110a24447c5485dd354cc44c9b2742945886e23e1b51b09115c3984e9ca2f4688890515372243e8a11061cc710a52121b49c92123e44c538249212a48e8b295146c444929352665945497a1cc0ee52453a665742b84eaee8698a11d2a49888ea3e4245e850a425844dc39aa20a153c1250d0ca2743998a2142f48e912236434d13dd03)
(k 9 31 0x9b0d11ee4089524e4a4a290d0409331624a48f891175364868ee3943146c8fe0ee4a4a393d21213886a4e14a2068693d2527b952111294a290925249c3690d1ca4e894829503314a28811a22b8731ae519670ce54c6583285490d13b2625144a8d22426c881a364a48889d93a151202174651024c46c8ee08c4852726c18a4da122845284d8b113127480911242294508230b215ccd09291d30a818f704e254629732122844e857076518d7019cc523a424950da334938e60ee1422748158415299a7a224474408732124d4b093d14a728548690fa1852a4810da15c4c49491f2748886694221a938d727a584448a520ca705892913a4344485498a51c3f8272121cc2b8d728c4f0849212a27b88e90d1dc9993b152194a30861e4369273149491b0d214e3983b89e19c899672a6122294a491b212584949531522122a4488eb226629b21d64088e8fa0ee4289490623a658d71125e810224e4e85d1622243c9362542c84e5332525485b0da15c40c3b1212528e8e50fe1363984a9ae4249e94e24e5e84f0e244cc1)))))))
(br 157
(br 61
(br 84
(br 99
(k 6 21 0x4c484a3a4f45ad292e61023b86528e1f49e8792752514a21429c3485b10a1c45293e0d29084e93323c5450712253c19ca884d94f2b623c938cd484d906347c40c87043151254188792122944888723e518d1)
(k 9 31 0x194a714a3444a86693a214758408c50998a32063b82520e1034cc51a4a49c514692023640ee40a425383b901124a793626e2be4d8ce2660634dca324e53c6891f09b14e94a8e1ca2789126e5292501e59c2591f22651ca98691360ee948eb12203f10a328be16c838370ce3bc278629024981ee528990da2141b88119449c9b0a51d62486c99a41c1384f1223783ac3b86f23e3649c91312a514650124c514e51a5219a4e8531a22448b12511d4e4a28a723e4cc899092ba41c689672a63bc3389d24e1a4d508492123e4755334e3bc9e893066a66a381f46522c2744b0be478474a2a9240c6889d2422522486c9012424d88f2261ac2990e2420994e4508934a42728e9292ba344d50c521c4a5450c542444c9986b0ee478329393dc8087b9b21361dc1b447b0a16c438d526a364a70bf91e354a29751b23dd891852663ac9d13749c9e8a493913a4d43452941c182588931b23144e9091d64087584cd911829c8d92124c423d2126e49c5186ca069293e0838949ee299772ce1dcab99d1364dc4cc4cc8f10e47cb118a29d5324e14ea284e453053494938a11324049d11d2661a4908949ee47c9285306e2944287118a344a78188ce2743dd370de0de5450716713c458328d127c9308f8ee23cc393710921d130a98f714c33927392674a293758c0a74949091f2269990124e4dc298f70bd24c72885304085485372ca5ac9c91d24a24a4ea0657817c9304e94a7b94720e1267587b86e24a338909075cc484a708b14e3e89495e08b54d1f14521224a4e88f1ee47cab8af58c24c3dc8b14e2bd931a31a259c8389314e1dc4313749c294578eb12527493827c534a4474812b623aa2a661332ae3b93744ccb))
(br 98
(k 8 24 0x5289524e60cb193322624c338991221dc4d8d70494a47785784a4d71de29483aa64f8528d70ce55ca3a0612a264588a127a27c778b09161dca700e653aa61acc191f162116498450ee1b4998814848189b02bd151548493e1b24c8ca8890922a5449391f252144898818da24c65887089a4a49c8a92913329c9f09f14e459010872265083b93620449c9527444c14a284808a72524e9154d4b291f1624742952128c424578538f714f0de11cd92524747591324e398448ce1614a46d0af14e1c4790a72522bd150a71b21e4810a528c09f58473244bd11d1091612943c95b10335c212328809161245094626d210a349c44d510bd0e627ce48991d25e4a49592a21a535045a1244c578771ae14a328991369489087316258ca3890a0615e32ca986b124939d61364a8295090da778818ef2742745e90213d27c8194f09241c408a896226c6b9229b829c889de5d48991f212454d5)
(br 119
(k 9 27 0x2442a2818a3a661cc9f1853dc7288514a5143a8cd0b10d74949d0d72844cd270a893e4a4428750765cc4394511e1cd2109d42463831d751ee2044e9092224f4508891165cc9098e92a8e2843b95513222c4086d12a394b095b2125444253d0b14847b9450732229498227a4a47b877266224439731ae5e851d3349c4994e09d29c608911268f835cb12665148f95717a899510864e4ab96714e3451d2963ac1a4a2a662a66087ba1249c88894a4226627aa2ae614e3589997747c14e94921266153514f713e2445891f0a649814c7589112647b061268981d6a991e24cd7094aa623d3709b9ee5848992540c4a490894a6623c439532121165387719a1b41267297a1ae2f4688772143dc5398207a3949391f1824c87b894aa647d3715744c29c524f740c252449331a21f43b8cd0da49c4391f14a29c47962328299452ae4c49c8f70d724c35c43056294d58eb14e1cc495332ea40c4d4a891f4444cd27274af)
(br 147
(k 7 22 0xc26b902266608d50fa14a3189a873264c70c13944394e214334891220e6808f72c603191e6c88112a5148f84fa6631c4d46096129c4cd210eb28cbd0529251462447598e58c9d0bd2845844846b8fa28c5cd011ca4f475851a6e354b11352665149b8e51aa47c658a627a1464cd2919b27480851a6e23c22c4f933484af)
(br 154
(k 9 23 0x438fa4f8f722a13a222488cd1463b8a713228429c9b0732664a4e507714e2848b09f226248274948aa4c4ab8cd14e9291f04994a26d211150ca14a2a9a223c0e22744d8e508e544519360c64a86d1163940949119ac083491e5ac2bcd145409f26d3713323cb48d927256c80a422d228c398a71264ccad88a8e23647489ba423952906d1d24a48114f2064e47b890a5256d6109d2624844d899a06928498a747c4dc2395b29e18c40d3323e89841c254eb454ab9392c23346c8579514cc13aaf94726e55d2523e10227d210328752266587d1369488089b1024cca38f70be1c49b90707a47c459463942944a4af34427c254f71cc28c669010fa27c4591f12a1ae5794e2a9620e635c27c4a89912241c8a9ee23c35cd90f718c238888329294844794e1b21f4508921263dc811151ca6597a0a713326c459832b651c438d7454b092503b8c626d2106347cb184d93124a3ac5287d24257c4387740c3649c95b26e5dc6691f0e621c4f8a528c488d129e1c4c7)
(k 9 27 0x154d113a0ee8a93126e28a8f9111454a55113a0cea495e1649286890215e6b86d1152f440c9b925252c289b8d10e6624928811b251d6709b2540ee688874845284a46c95d13641cc2aa2344368851424245445e91330a524818a2a6e579252ce0d72bc4886b10221c47a421a25189d14a4f88499616227ca70711031365190924247c4e8cb1070d14545884cd5122655c9b9671223889993a42490832a3e578a5073162539ca1364841369b8a728a23c0e9471aa2749f1ee0ec2064d94525224c6a88f1dc188499590ee244428d50e2274ad89911e408255212d6534ad93d272424aa881a4a3dc9494723eae8590da22c2a24488512a0ecd296d10224426cb13124848f899942728819132f4394cb30413e2544e8af93310a2440f8491aa274c110e1034dc6b12160ca789ba8e2942c4e520e4d84497a22c54c4591e2ba1aa4d9a247c27ccb18c04cda9252af8a328e24a6c8aba0626249481a2203a528999ca0d9255210672061a43083394a28c254810d91f4304d51cab694e4d94f23e2f4c7))))))
(br 79
(br 73
(k 9 36 0x8f04790a39907073244424650399070824cc328b38ce5687d1121543c95d29205b3549f8730b635c912025749c92520e27e9987e54c9e85308a4a44789515a588398484a7304d91a22a641ce514210a529361ae0fc3391620e5183044293611e528e51d60e83189b8e62845388107d0da29c4a8a10e62f45513714e41c7b8519ae0ad922328730ec7589494a2844a9330fc6c86728a0ca5688f4d42624a49997a1224cc928d91ae9a8650d2204758408518e6304459624242549b09f9826a8a294a27e26e40c8390a35c528eb0d15b4368d524a2f422d352b47103b93718c7b9091ae19c24a9a95a3949d04120e4d42d82707b9a24a4368bd1ca3887d0d615a2f4588a50761f46893505e1a22b5071cc1b84a49b35c1366b93500e129194670762941b8f71540ec07c9b1d628c9a8530da2946883a274af101143202b38b107623c128a31b20ce4053710208f19c6912128e1b84797a1364750708f266354949ee1b41a4a712527241c90909121272c09451a22946c92213541ceb0a506e4e8344838ca59c1786b1160dcaf0772025448193d44ca910726e40c908530b64548e83987128c458b11121b48989b1072bc40c4a94e51c2a24248ea6e2248393d17a14c2d86d2263283883994606e5789b4a44849f9132044dc2bd2927a41c929520911212bca693d14a6346512928c4551323a102a89251b2274d703587d226204389221b49489d354c50a2a6667c2944a44f51d714f70a91225383dd1d21240c9997572c585930814c42954729a0948633dd1d0e6a985491e0731227bb121ee6a8548ee27451c90a4a2de314a392969c27294ab614e888b38a71ca266a295122240cc9afe28a8988193353c59ceb09c95e494ba93d1ee1c45294517a2b44288f151274d703c8a91223dc3dcb10652bd21103514575254dcef)
(br 101
(k 7 20 0x3045e8a31ac8389486c8a914a1b4a326654c21c4a8a6242294a9a6e5882a8a50da404a3272588c12ce4cc579451ca2f474a4e266898528711ca162294a48aa2b44546097a0e2408a1a264484a44c946286549532264ccc509b86d0ce0aca38a5aee49c630761dc3590725264c118810965395b4d48a82aaa2404409431821625cd11316584a288aa4e54cb783194e394848c1a263a49d)
(br 117
(k 7 16 0xa30bc6a8ae93f1c4638d92b6494365351b2244609032ce474908632c45e8e61474d49d039962304a396717a31d270bd13a998275472a424e4e8b12067784e903162404a2877a3a4841c5150a34a4092588711033543b8a30652a44d4ad18c286318548ee3bc4386723c6383550715a2f4b78c71cc6b)
(br 77
(k 8 23 0x7311d544a745491202365ab27e52c40d6103994e8484c50344429c5b073494b984c48e9224449293d2024a46c8a954c1cd451031011030b1454910c15141dd2929c1629bac623c4548189221429cd918c2b427229a86424545032e6206a98d11373bca7b060b126a3993f49c0912a4c50911114a46a96216323cc115a29c02da73161154c49498d24a9b831ae65154708084055324a22ca18e61a41ccd910e3bca705a21424853b0626e29857d1540c50c8f48412129c5881523b962478ef142608851353646a88918a11141c778a39aa2988387d1de3142980710a2244fcd514a4a86aa062529388093f292a2a660b12663b93730654ca289b9122ce43a260691b29986086512a2645687d1aa0fc29c5b1cc098851420b612a6c8850cc49503081a3a4544087d10e2144593d24a49c19a8e07d364458ad0b6215292c644cc7)
(k 9 32 0x17a818c52f45693d1b223c1aa81945296a388109e274d70c50663644788128a52c2789d14c295af0c51d240c2a49d0de4fd930a28a51214a4d727a51d831031aead82bc2f40440c88857a6e5885bcd759c59ca191d1aa08e949452b6b1817ae6052ab65dd4349c0a540cc515a304224af1032a4479672e649cb184e0a52745683b19c35c8718e0c514a6b90115a4549a8a916259c63aa61cc5142448189b8488a50351a4589510fa21c9283f5dd4327e13a628c613a2a8d513d31c2f52710222a3bc5cd272024a45e8d91421f418c5e8c7252364228a1584274550d9122354c51cc1f4a929c1035bc891034dd1304893d4c4b392903194e8489a98e10e5785e9ae109584488a914e4f4b98b115e44cc50a1a622b44a50926a2a4928c728aa38579511aa1cc989290d744c9e9451a27785389498a162818478ad18c314d70b144c314271a20ef194568c111e1a46b9121a2808c74746b10126a1623bc2b46518a1b49f8851529088f13524e318909694c44843585498a51509039962224a502d8af27e5cc448a12725145848f053544589154849e89387334428457a62488a98b115a0e6779371611022a48a93931418c8947418c18c8f3641151b5431434842c4ef1212a442884a4e15e448b0a720a6c1814d2135c4e8d923a949ee15e26a31831855206444a48d11ca2443291219b1aa1cc31a4e5bc244b78455272de4d4790891546a8b624e5783b93a26aa48408a50c6688a3a220d535d03081394b10a52541ae9a8af1ac1ac3dcaf14a11214a9c880902474b111e388319b209092723a4946a84f08a0f46c91e4a4459030da20438962548c70d923a4c48988724e294bd02249d2bc9391323a03996222c449229084e87328e4cc299391b21653505921c1944ea524042b69091323a1242c88909d4a42d9010ba3644594a1623884886d2f40ca4895217a4c895314a3)))))
(br 73
(br 101
(k 7 18 0x4d4286909624794525247c898812a43383aca94241022a484a428e854aca0eb286548d15242a429c4514628e2a51d2f42a48493a1021c4549ca17a35cab9930e252c9989d1ca3acc10eb0b1262424688e247441ca95443ac2a4790e60dc1cc6d1211525842f8673645185493a17ab298a18a18a2551d1124d4508791b21144286907913528cba9332721c4949621626083486714a1bca2883a5229ca90a927455)
(br 87
(k 9 24 0x2262b52926627a928f723e304378d120e4546c881913202116688d922a3943dc8f8a51b23944590322ac48929331cc378d20451292264dc8191506e1e8399ca405651b23449b12163c394778a91ee9a8a8877a22222368d912223e9891309b4943bd8f1821ee6890322a48447c7b8890e644c4d92108a41ce511610726e3dc1446890e478839362742f88b2a42a46f54c35cae8bd0453445491f06e0791b24cc3788a338a88229a23950707321c711253bc8f9371ee4549089e11e688298de2943bc1e91f20e3e8548eb61c518478e21ee21d030ef1b4728c115311e13c5392524240c7307d1126b87b9165882f45101c80795ab08669124846123e0e6988b112231e40c1ee2f4839120bc730ce35c568e20ef30e439a211261c34452a8a0e87b9520b1252a99152024cc8f8671ee35c3dc8f9333bc8f03c91e2424248f89c9533dca890326624435d450d759c2f9de31e3885486e14e338d15bc4848a8d14dc1c4448de30e41c999571454dc19d032420dc6b8d126d1d05894e4744d82244d9070ea1f4e514a398544890e624294840c6d1ee588a503f29c19c9b0d2114ef0ef1ee4e89a8a29cac484d4388fa5e8838a72a45506ba42424b291d0a32ca5e85e9b2244404a91371a435d03111274c5)
(k 9 30 0x438913224846693926e5b4c484dd1d1222a43e8cd0ad2942b4548caa185488a23a1981f8a91ca54c608cd2c44245487d1b20cc2293327e9482041f8510b6594589471210d25698233409a6094521219ce52521025493619a244548bd0ce9a84d8650d91cc348b10da628989292864f499907187474d509090213926c5e8ad063304a714f4d429cc51aa6b86f056921212548a50e62f42f4548750de6087726a3444291e2421371aa7b907212494494a2a7e44c1ee4e51d4a44255d206548e505f14e229350d51cc152538d510241c9f9912724f43b8a90d74a46a94e22c298c644c758cd0de29410cad0a93441bca110322434427e529521e48f2c410e549032425747589127e4d4bd029c40d372a47710e1cc29c54a422548388e97a1529a98a5185143444526a2c21529b8b090e41c758f723a35c4596227e5e94659c349531aa388a8819a459652b4252328812a4264c508f494194508c5094888b092228a484948e60914c42451d354a710a2f4ef06b9250663dc9994318a1bc2789910a17c33a063043492923e54c778a91ca5949d)))
(k 9 33 0x11614a399572966582a89a996578810e23bc254092458371de204a10b618c3289110a3484595a1963949d0a72a4226659ae14e48411619aa64d83491e0d2758a30910e214c2486511e0af4849386b28e4948f86d1026589d22624a6b8579d61813dc29d51342b099d29a62c812f2594808e927223ca487127a26ca391120e49440d150a5344628a923e518939431d661cb18e51b22a457847ca3152146578a61eea98ad86c91653853936143204a99632224e48a9ae44c74a525882a46908b1ac5e98e0c554c4a8851222bc22c242a1907122538e66ac8f9472c644c688458e240c14e819211ee17a6291f28c32ce5129056961485451a258ca3a4e0ad28ca90a915e4a4ef090a863448f95312a3bc4a4a923c32290939212334448ef0a740c358e512a2022254510a23c68936146758c747427234447ca891120251c9486511218c7ba7e0a64d88513a4542a5270c527a2143d15a152a294627ea98a492a1acb38a3a0635c50c4d9de27e7583451531cd5))))
(br 163
(br 73
(k 9 31 0x26a14e112319221b23489aa8a1ee1021ec688bd10a20c9114a20e29ca326a4a4a90f720e23c711091152069b90713a4d454d3f314294ef0cf8a63548e88514e3dc588fa26a41ccb0a195115a454688e51de62cb991f4742f52526a4fc50d090a940c424194bb206224869076cc2445388fa6a57c779434c442417c83a3a4946292926a5190e2060ad28cb10ad2a46099a4cc4f859c3ea3a02c888c114309f15cc196b2a64d488a0656c2a6488ae8c5424a28b2a3a9b883048a062f82b99a09d454870a926a454a89960a928cb494547c4349b8911de304669ee1ee83899a36a78868c11b211d434688c511e214488d92a25745691519c9a88694a0988ce99a4a0bb2a4ae8a130e244ef0bb2621d45094939426633a060ce495110818ce848454889250d299a7e2124751b0bb41c6683347292223a434808a2a365480b50d3044951104d491195151314a43943050320e46c44929204528888e526e848194cd364a703515a0f2668bb0fe438a29312749b1330ef4946597313a22c4e4aba2a4244d5110b117a8d85e90e09d27c4895d18a2ec929372362a24e495182475070a9a362f4b994b28a4dc4590926626c7789f2a43bcd5094a6626a929092369f84948ea0e4a49f9462664543389b26e819d613a50d312ca56cb598b2ce404c19491126148e8d90ad424544c52969b8589aa2626097310354c5ac98a2217a9e89baba2869489a89d18252d071374944948e9034344c4949534fc424759692ae23c8694527e3dc4e9293bcd7)
(br 79
(br 147
(k 8 25 0xad21c21ccb28c1e4a512214e294830ce3ac32cb68911d245428cb128a3ac6389f98229c214bb0cc31c9b06c9462d8638d2076344544831965e83459b22a35cb08a712226da304d96d08f5dc758199062bac08298d200d9b14632c5ea6626a538bb152274638a1922544528aea2a424589b204e2ed8f17a17a4582c49115a22c4487f1064046b9462e66897b11526ac080cd3339428c6391d24a4289494323a7585e9dec18a78508a63044496517a1522f46090621a29cc70bd26aa88989ca22c4289a90d28c26a419de3d8bb8ef2ba2ee869350bd1ec9f88490a2c48a88a93f0cb435451433ac928b089a9964349d13317663886886ab22f49494527a60458d092f627e2d2be961302ae93509226aa88b11d64044d51536463)
(k 9 31 0xc650c6919629ca895b4e442898a522845e854d1d1123144ea064d4438eb1b22a24745d40aa889431b228648a6a54c48b2a57c3d95b1465bc40d4f2c698a6e1364c95913517a204eb13521c9e86388e8c740c4395918a3ac9aa72136474d14544c56914357440d4b11d26aa284a4639034dc7b9452ba2747593529431d2509ba3a23a9896928a49443a1a262474830911032a22e69892920207f32cd14744c5152222b422a142608c70ce1e4a892514a2b4444b106929c72a622224182ed1523a2b4448c514eac88aa8a2a222a474b121a315031b24d84d549222284608d90af98e98860a5213aa88bd1012a426a50c6a9362b52512515a778929121622226089a95a54c5d8ae75a6608a8492a244475a62262194a48d9146929354cc43834515514274d718a9f81243f8eb266344a4a5250c286bb8ae060b2a9483eb02328a30d92944d54f0d22444549f9531512a46293a14620c4e9021d6b08948a61d66a89fada1d64fd590c14349b88a8a19ca3447b8d71823ac3948517a8ea0e13a0a718a3dc23176454a28689460462f4d909497a444c19676ac5085ea8622a26d0314f4753709d3ac4c4832ca4fd09))
(k 9 27 0xd10d12a4344638f65243450d1ca2e6318454b89491ca42573594a31961a42ec494c706947c632c243477a4e4442a4bd1423ac24e5494621a628ad0938c52ce25463a3e524778eb3540bb18c51a4e658d758c32c0f69a9492523949c94511f2949886b0ea2b4759110fe454c71ae2983144352708697a4a4849873865759b0fe224176b99a218a6a8e528c778ae04aac639468a4e3346b8a72221526a9612c431c938531d655c6691510a14672931272614a48ef4741945388a83495b29cc290622c688548a627ab288929e1066685d9ca13d424638f628a65aa60a920215c5d98e2f45384d8d23146a8b103194e28a5d8434740cc34b661455445302757c335350bd53c2f41a55d26a2c4bda4e14e4d429c9e8bd0e2244459852a4508b11ec162284a2ac61625299615a32c22cbd3ac22c868bd18e6ba361512f46b8eb12a4e46694f0a60ccae8534988a1434bb93d0a62b419a4e146548d51362c461454a921ae5dd3511534420cef50c4547251d11d2549f85e9ae4348f829ca923a454888ad33432c5e91f3946889c88ea2a52c8d8d50f654c6b8a6838b68569531b26b96b1061ec8f8912125144c4408b107b474ac89129c1969a97a11d50ca30ef354474a90b28d51d246ca6a3e2749c98e26a8684d51b44503)))
(br 169
(br 79
(br 137
(k 7 24 0x4d44553727a444848369434a42d9691d626e9f8a88e240c4c86d33a32c88a6e5e44553d2ca4a48085d8b65a4759454c41512ec94aee928a2ab617b29e2b93f0772ec5489b272438176af9675dcef10927a4fc8a9751265149cade1de2c45284e9d61de56977182224b188b21a2f481831a7e09d4a5671093141d694a3a1264a5372026b84e89b26e40cc7)
(br 153
(k 8 29 0x57d151113043d4fd3f202888a50fe58c729362745489ca1a136a68594c4111604d887d13a39423a62136248a50fe4e4ada5208e628ef1394942b69296d5444955907f1253bc5702c4a911e2b46590113a9884d8578a9252494ad9510bc4e8892023b894812a623881dd31294544a4ac60a15d5590ae4d57703d13a1a56708195126c0cc88a7e2849e8ef29c3945393f152494a48bd0ae2eca89630a5274c71213dc31c53a8a12617a3b857915122484c1112404629511de29c595451672542bc470a715c1dc7f15f40c2bca88c51222aa8187797a7b829ca929e394608850ae1c42a5370fe6585e8bb31d1d0baa9e31c3047f3264e4bf96f11157c54863a524948e88196711c779d61364fc9a8b8aea2742b658aa2162608909425943652518e2b45e8a797114f5b42495911265c4e9252a2304af0a15ed07)
(br 155
(k 9 30 0x930c10398af3dca4962162c689d1211fc568a493653cb18b68bfb1222cb18b1a722daa18a7ab62be248daa221326a8a1b1a1b51516122258d2505ed152b63f8f75e40e526d152b64fc7baca2b68686052140531121292ac93d05789b4c4909254a415cd918a43457ab2242398370926043146d2961b2819850fe2b49e93913a15d4849294b27224c4ea5207f18a90a9e206b185889498222c5686d09356c1fc369962bc388a798a242ae83fa06214a596329a5e4b293d5b4304ef13f0b09162b49fa422bcda97907d544a596321a4f535026c4048b53c56a4215b485772725e4b289d27a58d7b058a42988585210ca224988b6959272444c0890a622bc6b58517a22447aa24f49103d98a5b4b298116220656856a622bcc293d2c67b9ae1610ad32a634609712b26145e8299520da77a52624a8b02554a1890a4a0bd4a4a59892865d4689515e4488908911363642c8711522bc6095515b5e4d494f30a27456a061610a515e45a4258c5d8ad1a27b881a9a2a21b5390ef206988368a90fe4953d0d91224f4ba8bd1a231515053a4207762c1984f33e2746a96311e5d8c10e2252778cb0712bc244908a65e409325262951584c292527a5e8d10c52a226ca79a914a554c28c129a4e46a97940c52d310d14551142408b26c304a918a909631394f4bc88aa02161484a58e51de304f70a91b45241d0331dc176534bc93d202314b19156049c84d8e62488aaca10a1494e4930ee3f92512142458c6b9092864f4b286d32d1d0ad12515140c40c3317a12c508d929c4e95b09b22c1fc818a62ecc7)
(k 8 27 0x929262b6a78ad93d544418572869faa264c488e52ce5e4b294927ab690d18a09092620cb293d0834a53f13a4344fd9709364cd70eb60c61cc98fe152bb8909ee24aa58a7057d252ba53d432221269889d29627e3ac989213025b47baa23549c90d18e8184a43f8f718a2bc4fd5118e52d211d229ca49252625bc8093d564b183147310231ca793113a3dd0913513513520c538d511e24c6593d0eb4a44da862063b89aace31d1511507f14e988c715252c86a8a1074e4595512ee29c9e88b262494809092de57ca2a3a24a778bb))))
(br 101
(k 8 30 0xaf83044a4ad1129093d09d454c59130632f42f4714dc2a29b9a2129484a288717a4554f06c9151329b8bd13a29d0921a29e7288e8a70c394e5448992521a2f42f99718c758d106e4f4b787146c50cad2a2294b29591321b4ab8a72921f4688609574245e8bb4dc2f94b10e5148a856951474365353167b81c4870fe53c84a3e26e4f42553524a5645098b1351c48f8d721a394538bd14a83844c1dc6f4dca884f29608c2f87f01e2128f94f0478de2743728663c44c7babe296475071070de8d8a72a410a53ca50ba88f11246cb7a4215c9a89ba9e2ce3883797a55caf9d69986b8d91762644e4a907f46c2848713353ca18a7a222368a85493a10e89889a1a2425391f1492428e844521424c5)
(br 93
(k 8 23 0x4484d8de1524e9de3788490261c8e889abe4345311363c2a5670e626c26cc11dc1d61b8fe2bc2040f055cef30e50c55d3314c578d11062842a98b13d314398ae0eb354af8a10de29457a7e1363ac8988e9de4fc9a8688a88759363b91d0af95289a6e1de4758f09b9d6474570368ae5789ba3e4241de2a4af8eec391e0549362bc4ea6e26e7790a08f09caa21069295222c47cd144c908c508559c3986ca1a18c9a87f21c2142a48f46c4244c46094929a8f88f95e47447c369de0c62bc2aa8a46cf7)
(br 137
(k 7 20 0x8f88f17a7789d04e4e55713117a6b91b0c543421c8481385f0ae77a5218a61c4f04885b3bc8a88b26a1cca19ca16f1ae3886e23e4550310d08b50c398d70bd4a537043aa23bc6455721a46cd109d11f23c458d126e5486b8e521a1544188a94f50cc113657877)
(br 87
(k 9 25 0xa6122419070832f4728d707d11f1513dcbd14341c46c6d11d4dc1b4a28534d45148da1a29e1ca44a061ca20e5e90626e50c4a53535c46caa93f26e21c8b1c42a25e90919a4d43695a25217aa88b122a90841c270ae538194758734dc4185f04e17a35c711370d44385321a46c9985e8928e28389d31423a3ad072be0dc9f9031161071f4f70e617c728a7182264428ad0ae23c4f1292364748a91f1822b49491f1c48d94f20e4cca18d90715f436894ace13c1988e98a424bd04297a2c49a88723620c9e8ad14e41c198690351553f0369451c4a888aa0606e8f838a363dc2785514e4d44511b0d73152111f1121571c543394390450c10ea1c44289d4cc9b29e484568cd24a4246289b1d64d51b13114946ca71254fc1b90d0539314348d91f07b0b62143890d29214c4d91f29e47a6629e29e8d8a79511944e51d11d3dc1a50d41c3349886f1ee4d4bd8c51b221c7594921250c8faae27ec38266af94e47c1b843aae434c3a8a29e29e7ba0614e544928eb12253c4f48493129e40c2086e15a908c50be47c4d88ea0e9b89b90712546c8691f1313dc4c8ad18a4e95221a1ee46c8691d1620aea78a1aae4447110920cc3838ace0ae1cc9a90e11b2a49ba0e2be4d9a214e5846888e8a88a8aaea28bf91d27e55d3115765c759390e649427503133434572ce23a40c29d291a25247590957c47d1112953cc384246695715c98866a3e1228e9a72221b454a6e06d4a44296937e4d4989a7122494a29ae1513dc929031314fcae91121257c9c87330e3aca790e26215d8f12950cef)
(k 9 27 0x3648720e24a47ca595718a24415a8f94926a3349c94327a5489f8b11ee8d9070910e64d422c6a90e21aa18d90b12666690763c33499982ab8d51332b44c9bf30e424a191122a4a4a291b20e4d83988735c9b87b047472a664d94310e09b304474438ca4d4628d50a1a3a56a364fc4a4888459291ee5152122a21d6d11d0f71ec349db4243345681ed214249c890a3a6b826cc115a5cc7793d1332a46a89113326443a622868384348b1aa2646c854982132668ef28a52d8b57ca708395219a21c9491b26a50c9b9070ee2548a8d113a568bd0e2214424669450b646c9987123e6091e08f9520a927a8f90e4d42a54323610e4d8d9a0e35ca70a61ec428711de4dc5f08753c13611e2581e426ca919a3dc7b073304136549aa2b44784d9de138849810734c4245350731369f88f1de20ca294b57c0da1e49488b19a2051f21a484478d721c4246a89f9368d94e41ca7b4e1032c4529071fc1ae9b881a862be62c2aa7e4d4438cd26646c838ae16241ceb07f1222749490d1373046f))))))
(br 147
(br 49
(k 7 22 0xe6176b98572c65d93321a4949c9095942f4c70bd2a45682953329c60c5e8a722c2ec7f1d60c11ae538850fe3dc832022124e8b11352665143f839a2a61c7b92912558c4e9091334349c8515731334f44487f2c23dc7b0c741c2948496320c20d3f1333acd9099aa22548487f1d6294639250a62a4478ad1ae2c44594626a162518d11ca43447967242404cb0bd0bd4cd13)
(k 9 26 0xba89995e146454d914e3a49c86ca0e494b38518a90a92948487b84e88321a519371774043e8672bc1f4404af08335c92aca15e8989a83f9ca484b392502b364bb60c36460c1b3ac2143654f04f2bc7304285787312221c3782324a5d8588a53641b14e4d854844d6509b3643649d18314c3650d14e58c4d4908be95e59d331aa0dae611229c898911523140acbb0ce5e86a46b9251d22bca32a244cb39ab14e3accb05515e458898434c520c0fcd90a913c7582b2e626a4d8e92844a4418a713a4e4808e599b0c14cc53b1e3dc3f83f93358c266c78a6056a66508d111660c5e8a71ee2ea266639762b64a480945272484868f713a29c8e87f18ab0850a0ec08478812c231c869771621fc9b0c720229c5e8c50729333446b8eb18a899630f71834050d062a1a298759335743142847f1cc2ec548834fd65013a664341a2419153dc64c99b02484488419362665e85738e72c458cb33a4fcaf0831331120bcaa93748492909183434b19070a726c6581327e2c65d9b22598a2f49488331652c9b8770d960c4a4a31aa27413ac095271c404b09376744dc5eac61b228c304a114a13654850a028688503ba662c4a293713a2c29a841b0635cce95e30221a57857a6a3dc4595b1731423b9c70a1674428a626e1fc4cd0d17a29cce95b32c4dca2931272b28424d91462665e98e2ca10a398cb13a13a418bd14e728142b994e294b29372522a43b88515e2a24dcaa9a90761b2a788311224a9ea662e65e8419ee32c6055b59c5a4ad9312c24a47499d10a2f4848e544c7b))
(br 137
(k 8 27 0x40c32c4b0a516228c7717a0eb21d5b09993a3383b8c11de424868a50ce1965490317a3d84a4872241acc50c08ee4fcbb13324ac18145595334a4aa93517a674c784d4a8a02ba959094acaa18911d2624b094d24a27e888999d6b298d36e67ca78bd34e3ac489592f65d4c597d1aa444b095529a544628a190e4fd0959c0e550c5953331e4352929a5849293d26215c4cc495671dc759034740a92869f94d2c2304bc8589ca4d44d472b3a2ca4e90d4c41d2594549614fc6087906d5ec688a523a8093d09e9364c5110d132c1cab88c14a4252c0a1218a43484a069b8a29431431aa4044489d29a5849e8c54fc52cef2ce4449282852918a244519150c54946591126e8491d21a40cd7)
(br 155
(br 60
(k 8 25 0x14314342450d312a241c3bd1113553c86849a3a06d4258b0318d626c594888d92ec8e8af1963dd630bb262344a490d3063948e93926a274c70364d7292a193114364cb889524a53cc584da22286d991d3020c624a4212518c5e86b18e3d84246b8ef15249ab629e0c654531131494605672b236465a66544a494d2224fc9c9592c650cb28a536267c4e8f71b22f4869ae4d4548c726624284a062622b440d210f6394688bd26631c5d88a95e4341543fa220d71c4588bb21a488a885514a9a83fa3a2a4a3)
(br 30
(k 8 20 0x13513f1ab424b19591292bca284d5154c42f5655445285da8643424d1d33a3266b8c9b1642465965135242434a48bb60c930a309335c7b2ee1264d4af12127e444631360bb4c46b91d0f62bd6306b8bd0e2524478ad64c6389b0c63988e8912725c4608cb27e2f4ae88aa124342f46ba42a19162422c24255129a4e45289fa224350311d4cc39432d390e51ae8a9072ba25284898a1a136424d906ca86908a78a540c491312ee5d4b289fa8658c425513061b29c884a420a914a5350940c2c281ab22229e8b2a6647525)
(br 15
(k 9 24 0x25440c1187d1021b448a424949e9ae12c8892926662835ca322a3548087d0ce23ce582322222c711833bc60cbb2621cc3bc2bd450711de9890914f25209c4598b12a56cc514e3d8248a32ce32ca49254742bca785dac65482ed331332bc8888933a1dca4858a06152628d914e4d8368949032022581b1034cc538c51b23dc659671461cd4312109a97a2c4929ae1ae5194506b26c58d3114a1ae494ce8c12629488a9ee1452ec519212064a47320e2c68681b8178cb22ab79030d91462b8238d659c7b90750c68cb78b79311312ed6324259c60a2218328d4f16309897635d3f28a484595032cec58588a54cc2f4a4845a864cc4cd6735232c92a3a318544aea9e434b78f73464fc9886b9a34d49286bab22bc4d545035c9e87129e628af64c5e8a34241315ed2128a77862851a6a484630f7474494a786aaf62bca91651b21dc3990923a4441b93628a1b4455650aa244a483895e2a45d89483a0e64a4d919326c5752550c53c2bc8a8a528a4e49086d1969891d13a242778c54cc544928a918a0f65781d038aa28a8a10d92942bd3340c93)
(k 9 24 0x2c62129084e5290924d49095b4443644fd114cc838b1824a6686884ace1ae306848a7a224344d84d8c63dc8b109149484ce8e92661b258c998e921a2496550c6044d8492ee62484951514488395332521829c88b0d1424488c70acb029084e5215251d039a520fe9094921a0749a8628ad35c5489128c28c948732a24e4909334943643f90918a53c4d8b12661b231499a4a818b1903062ab6908c59093648086ca2a2063d8a711d09b2bc628a71b259c528988c6998424d922a2bc2b9511110af26d332b65d86288e9220ee578d70af0946a8a928614a1ec7f11e2a23186b9165188e17a474659091671b2528a31112bc4e49886ba2a514ae84da122664c52110956c4848aa860bb50d6712418ca49653020d950d3f29e574a29112f61523049f95d28a274489091b2444930a1a521ed6322c584a784940c2521f44d8af64c4a5832c622a9a8908ad1212bd0309095e9985251524483aa221221258cd92525949893323a928a227e50c24288926534a490d1224d49985d8b115a2a42449b15e434908c7454429791de3945d8cb14e2f4b695b12250cac94d2a299a620e63644888515e528a19352c64cd831493024ccb288a95ea28cb8a535a2bc868910424fc9aa060c540cb29114942c40fa4989114a1644111153cc18cb13617453c52a0649440d63112206122bd9632224945335ca1))))
(k 8 25 0x1352723454334e1a4ca8912de31c27e4089b2024e4a78125432ee62c659812f6948c71165bd2108b474125294847b94f03a22c729692ba58c8096f13a528af11523aa281cd0713a29c5090129e4d50d14321aa593d094a7e9287b26215e175454c70ee23cb79631aa12959ca6a1a17a24c6596521a988454ba98e23850c9c95b2aa40c98a2a22a63a8a1d62b8869ee12950c9c9a931e3dcba94d06295e5545d54f1295dca194d0e6868812de23c59cd508e0af3dc5716531c1ee9094340d1d0aaa3a53c8197310264c6c8912ea4049e88f29a1ee6a89e98e56c31ceb13aa88bb863a62928928d522a4a4b283997724a8e8d919653a6620e53c4349fa62484ad89893f29eb988b0b10eeb38628c120c3aca310e266818a709b49440c4d9ae1333ac4592526240c9344431509))))))))))
(br 106
(br 96
(br 133
(k 8 28 0x29c778a90988d71de4da5214e5086ba764743bc912ae47c15329c4c90d24a5ec489ae55c248590f24749993f1521a4bd10d44c35c94898a3a2441cca12ae47cc709992f11e4287511a23a498630c722c8989d23e4ec588499768085093112653c8e93b0ea1ec8f8bd152264d110134c47464d232b25386f11d2049d88b11a28e4b8530a75cc3694f1263489b0922543f84d9a21366389dac61d4698494651361d44488d12a14ca694f35c48829cc727509)
(br 79
(br 107
(k 8 27 0x31450ca71ee9186d0794ec31c538891329488113b18ec2894ae226eb394244cb389d29e3dc298850c650c9d86b11626c5753729677844ca10a148c368810c6938f50ae98a81894a0e0a7164249690da2044ea4a4742f6244a789ba2627675a725442468e93245457589139112889690e24042653124e24622a49a52262b28918fe3d4b11252222464c53924e252898f523a97842897a2249c4fcf54241420da3acb691a2c48e8974a448c928f73bc2c8979231ee9389f9154442449911124e53877a621ee2549393114e8481287308942419541092245431690da27e4a54318e25c29d530d625277844a061cc8311d12950c849272be2849b86b1224948893111a29c8b2f429c949111693dd0d)
(br 117
(k 8 24 0x31c538853bcae93f1ea53c2c4bd0921e429c8948c5d8a3a1a27651d4113b41c4752f09da8e2f43a89b16609c408731714c45d8490f24bd252062662a29288693f4c4a792f0b114ea0892a0e40c930812b24c44bd3344c20415444a4a48c8393a24a2ec5389d2ba554a794111227e9790327657cc4889a7221a225232621232c49895924a1dc164a713644cef08d1363bc509311472c44944414e2769fa8e44c8e892ace40d090a11122464cd112762f65a48e94513a8387331224617a978ee26648c4e9130c61c48e97757ca184294e1fc13d4fd2316650c89a4e0a111a154bd16d574634aeaca4e441c9395f14ec0a1a112246a38932264c420d4f0931dc9e92f16526c29c5505541ca90a70b14ec3f8a12b244c9786f22215920c919270c60c62a91210a4e9de09d5848391131d29)
(br 122
(k 8 24 0x57d2726e624bc9590d14cc9891d09148c26cb32ec4084893a2643885053f2c43dc3f94213a2c50312328e27e93a122222a29290923a48c3f94e2d2424269652a248cb08790894449897914212aac89914e2625897a1254249c9590d61fca28b123a44c4e5032a4444a095123a4bc9292712224629d3914224a7b893b12222bc8548a71a649c3fa121ec164849661392b21cca72662cc989452264743f9260929525f4495232264f4a89452669f9892224e81b5252c2266a88852262044890940c444b10a92125e8aa14e424c7)
(k 9 28 0x12f44c771ee4942f6848ef48c5447790d4c412c595232769382f56129c3451d06d0f712529d3f29e1a2b39630f22125ed392024f48a9032a267c8e884892246a2aa6226344938fe0995f449d594cc344970bd0a9ada8998e41c11d2868188122223ca887f17a3bcb11396246881748911623c4a84924a3dd592021a243423d3f2ec474990455431a65ea121de444a703b841d592ec3d947276a08792fa48c4750910231c8690127229d270428f63dc5388905524c4684925e508849710fe444699331425649e8752022c47795121a1244ca62488a921a4549896708e29d331224fc4548531a5a49b8cd8934bc4e54513125e9484952f42449c772260a3af6849132ee4cd110599131265091521221583086a5e50c89a3a12f544bb93d21a4fc4cd1522222c508869ee44d0320e22a3148887923a6384a5370a39765950933a604425151372028997713328e5dc629672842a4c7125112444a712f514b99031032668e90754c06f2842ea4e2a694893ab24bc8383da4a1dc8983691325241c8a8911124984556714e3dca9a3a24e44c81058a8e3dc8aa0612959493a121031e4ae9510ee2ce9f91527229c3450918e41d1157c41c4cd672625a48091d0b10bc16d4fc6d1dcc18999664dc9389289fa665a43d93723a49d470f726e2846b10313916651c949271b59f109166a28a28b33443dc16d4726e544979272da174a29113bc4e4938513124c44c9150ba564848812442224fd25212089494938772a24f4409012624889928a4548e94e0e63144589111a1e489881222284c74ec9b))))
(br 73
(br 89
(k 8 28 0x818853121bc20c7713b2349489d2722544c8dea3a1dc672b2454a298713359cae91b21244c19c9ba7623a1334ec4cd1d59cc3833a124dc8da0605505b2144e8950ee3382db0e46ca284e2224ec80aa64d89492513124a9d8bb0ee47ca99132364041762724954728a46c9b2761e454d134dc53c5910609b4ec8f8d10fe2f4a9a3a1b83f8ae1394bcac945212474435310c561c2852910d0dc8d9131254ec2ed5303aaa644c8191d4dc17c475372f4eb04ed1d4cca290922646c29ea3a3e1d451c7f14761ca989f9762c42b9ea10a13f3d46913d10a444af8a11ea20ceb0f518cb08bd21a53827e51ccf94f2a4b69ea4dc468c5226434a8a4616d1a497)
(k 9 33 0x3ac1ee7a83711a1d6849330fe1548a825aae2ae86aa619c2b9070d12ae23e7a8b112a1fc4695f286a387a9a6147425031221cc0774e4a88eb10a4f4af94501ba6e8a83ba360fe9987aa8e12f2da869292367b88d937098a5e7ba7e0a3a1a224849150d29b93f1ee478a088911d4e4ac9091014c44dd112664a86989fae61fc758dd92f4ccaf82151d252b3888a266047a8ce5d8a1a062065887591141c9b07b952212368730ea244809312224a48f91528a4cc2ba761d60eb0774bcbb17c398d10e24ec0ee434bb27634438a3a2544897a1032a4990b691d2064d85912a424a28710fe454838bd28622c898992766b8998b10fe1ac4587321a18a6b92e1d6495332f25449b98928671ccf9812da3148884cd573ac8d875a0e18c28e98aca868972b25144a50911b5cc8f851d253d426e4d8b0a7e22cd71254ec10d47420c7a8965495f1ae0be9793b0e627e3397a10d4c4848731224048e907116564a291f2766994e0a73ac5e89b8bd2aa849310ea1128e894a1a67c8994f0e62441a48d12a35c4ed432221c43f8d120691834c8d9091d64448a89724653c898732761d4488d72029f93a0a92b29c931266514a189c9ea26c398990f2134488bd13a1d44a88d2061c43f9131a2404a1))
(br 157
(k 7 31 0x11d31c1cca717a40c2a827259859a3a2e659c8e8ce15d5f12e23c4695123e1c4989274cc2c6848ea2f4c703498e918d309ca3a1ee92892a825b4a8892a22818d10a70d147553044a72444989de14e0d26288917a18a698b11a23bc508b20ae4e4779572ee898f608b2a61cc298630e22344e9111422245889995515548c989113bcb18f64fc818b33ac206588bd14e4890104e52524e48c25c48ca294e7783191627218cc71eca191327e6b92f)
(br 169
(k 8 28 0x9197607b2124349f8770de3dc234bd48c5d8b120e14c819ae1aea7835d1126c4581bd230f65a49996718e1548091d17a284539662a45889912a40cb08d104653d23222504b688b1230bd2ecbd96d1a4389472a250c4d9ea1ea31d1301a4a713a35c508bd1621bc44a462ec599d611f2cc5f09c9150ee56c7b90917653c37a462746888307e2465993323e40c29ca122641c7a89b1cc284538b10bb26c9106b8bb17a2346891d2ae47c81875952106508778c51524cc488eb1ec29cb12261ee29cf548c4d8a38495230c62f4458850be51c7aa1229ca88ef1363acb312c4b825c5f0f526cd3)
(br 175
(k 7 32 0x2f40da3ac9997a5e93f2b64ccaa93d29e44ca89521d4489392ae27e8889913f274588a105d88b2a48e8d70fe2846f26291835cc715c2a4d108361448c48cf52cc2cd7107f59c6985d9360f635c59a1a0bd222919432c653c4584e47b3ac8a8d32262ccef1330b348c448f70ae22d03)
(br 181
(k 8 27 0x2548e97324655c8f8c709909f966629272ae50d090c723c4b8d30b33d40fe378eb11e184358891ee2125d89b18e54886922059c832eca918e5e8d70630de25c4d88f2c426c639420ef2864c49391d48c4896714217ca389b1d65380e6918bb28e25c8996634c4d8599233d448cd711f2843d43d94e1ae8084e25e2ec4fc818f710655cb39434242cceb08351c4a85993624426cd30e615231cbd0f52842ecb114735c49c3d94e199762742cd55272474629671a6404358892ae26c7b84da8e1fc4890712e0f52cc8f9570fe224488d32c41eca10b32f42cc8f12329c40c779ae14e1663798e2582cc53a4614e3d9430b32ec4bcf50b340c69859a8e3445e8a111f25c57)
(br 187
(k 8 29 0x5d8a7069494a92e259ca69554243a8ef206398c71d6314928ef29a40c5090d27a599512822448e8919a21de98863a2617c4245d9332d25349e91d2e259c389511a2504639ea14329c4e87118a22c4690d206504509470a71ecd71a623a4b8c191b1423445d92926c122538eb1765a45990912e34c7a89993688831a02046976758711de4c4938751161d6538c710d474899551112444a8731424045885d93606317626ca735c6983188925c3f1231ea31c9882ed2314e31463a1234c2649b22617634c910988eb1ea9183d94e5fc2f88f1ee50c839711a625c4d9061a28e90108f1364345d87b11625c819ae258758f512235c4295711131c5d9430a74346884252340c5e8a11a625c57)
(k 9 31 0x588424bd15d29c9c9571322441bcc72224c42450d1a20de7786294218e2a4b1aba9493929e0ec278630ee22c9885ea12474898f50e6244688f640d230a12664d8d3018ca90e610a93a4634427e34523162444699ea2e29887aa3a0f68985f13f2067590106726cb30b31030c72a42a53f48c4a81fc2749c976919ea0f6899010be24e4d8869ae1622ec4d9d60c66981aea39572e622c9894325e63cbd93f1662ec8e8f548ca709c2cc28e18c638d21bcaa91d2061ea5994f12a16639a4644c2f89106326c2ba3d9ae136698599621f83f8bd9a64b8206548274f5136454808c52cc404b11223bc424bd1bc3d8a111f2621fc508632662f4c722608b48ceb03d8ef1764743b93127a41c4898f27e5ec9392f2b69194329c48c1eca735c4b06b89490a22c8491311a14e3491d1222ed230de2648f8919ea1de588d10b340c5e8435232846989715c1112ae58c5094325e2c48f90729e25418e254458f65e8bb5743ac6b93918d230eb2cc2ec5f08361425d7115d59c48cd10d326c50c4d9252e655ca69112824049ca1a11f1bc4587b40c4344d8d12022244588f17629c8f95918e8e863a2612e21a918ef1a240c910a2a465ec8e9671364449c8ab8eb246818c73d583)))))))))
(br 104
(br 99
(k 7 25 0x1bca915a4cc3188b22a26c4b8a10d64ec3d82b498893aae22c3696510a26c9488f893aae5497624e35894a761223d846a6615a8a854942858a494726436849454ba94113b5a48884d9025643c91f1ea1f4468951320f42a95d0f6214488ea24e4549490721a474919112764f85da022462b4b3)
(br 93
(k 9 25 0x8684885191248c48c4951485931131524308224911b48d89388da8a4d8898d20d2568b32522c41ee28e4d88724c97897a4e24e4f90728226227a4a52f44c27e89a1627a91847c8990e46c3488d1453d44c52313e48846c468b148ca888da8e4bc859752d221c8fa925491103b952126ab8999273d4b08aca021b4a48bd1491a4989294742c642c9789f1271ea8e9795448d96921a23a809132223c88e8cc8875245253726647c55c5e91f09f5052704497a5a49191310a949110498d21dcb29512ae27c4453723e44c9383487522294a6213e5241f4932ccbc84983fa520e48e95123e48c2c8792b51504faa2574be96726e52cac85685e93e94955037946124be8911267a94d137514b597309b5244dd1d22209351c4a47f0e6474c48549ee2d69b8470aa5dc93a3e08b28a17d3728649c238571ee21c6306746c25464c8715a5b4c19692be5dc4d88314610e5e88ea860ee0c4b315117a4f913147252b288f91d5cc2f48ea4e13688a5e5dcac88f2e647c8a9221cc234b197a1244083b854ab65183ba262524fd270be2922b8690ea1164fc4692a152244c694723a20c8d85f54c2343a8692cc28a468a924e56844d370ae3dc9348c28c5949492324e08b2f4aa9812b5312ba1fc34298a3e59cc685e91a2242149517326c8e8a891f25e262554b1a461fcb7953116474b3a92085122989432461269498d23a548b98bd1475256942d09)
(k 8 24 0x11624c27cef28c3f8fa4bc1f50b03c94626cbcaa220e0b25188325e439692ba284ac88d027cb395d455512625ac28d01043a2a47d292b24bc91a4e0712c4970d22541311ac8e94111d24ca30b228424d452ba1a44486124413224e24c27c8512e4da2a48c5e92f11a5985884296617a475292b24442c5010b15a42f4610f28988083c9625149790b1261841b459a521a4ac95a23e3dc589ea0931224bcb886d18c1c85991a1ec8f90b00d6a493f10e4897109124d0b09123427d2710b20c449460791233dc3194649c2084b13e1a4ad0e21d4aa87f1368485889b09d846c8fa8e474919ea23a4245693611a9e8b12cc13656a2655c839260aa3586109b2242465894624e7b887216244a9)))
(br 132
(br 99
(k 9 32 0x5198a2b42e9732ae8596f2b651c4c9220a32449f11e10c26848cbb1ea574a487d12e3f8830bb25455c7a9361d69d857cbb23620c3b90323e2b46b11f20626c889712ba25c6286292a28c7505da163482b4a31320ad2443495d0fa5cc4197a40c570a3116093a3e5cc47d3b11f264a49228587a93e17342c989412724dc4c5272361fc4695322226c7a92a1465e89f91f20c1645529c09f314ab86912e1fc3a92217a568f52523785d82f44a86d10655c912b48886b2061a49d87513643862812262aa221ca998d2f4478971061fc4d93b0d61343a89f2225e4b29290c23c891856a162165d84c98a1223c9111361222462b4bb252349471ea27c8184d27449cb310b16621c4f92918a574b88e21364543089194e274939111021ac3f848c4596324e2444d93228c2987942c3897110e5744f8f628e5444ed290a747c27cbb13a1fc314b323611f13e2ed530ee2cc5315318a378a991f20c4ec5da262a614e2ec5195b28e1a4379222fa594ba9852764fcae91d60429c51cbb3ac2b49f48c524314630d61464fc3f927342314949130de1a4408ba0fe1ac30929146188898bd1711a565048a6291a160c0a463d88740ca9)
(br 94
(br 136
(k 7 25 0x12508e5d8d30f622cb3834d97494899226285d93f22a4dc7a865106a3941069a5e5c48995d2060da9285d1ea5188f2361635251f0d34a40f6948f22141f41f49f0bb2248d83ea3e504418489ae4a42249711e468498d31843149514e204988b3)
(br 72
(k 9 26 0x25e0a3912378a89232b45158d2ba1122f85708926221cad8ee0ba2b4250fa0ee628ee2b4299370830bc399b50fa1242b5671ee17c2ba5e0572b46287d10a3097612f47c8e93125c42d1515d4ec47ca38770858ee5d8978d326e50c458731bc0892a4429692ec870c6a3e7b89793b1126289ba2a1f42ec8f0631512b48a9611ea91aa611f18c10e97b2e50c3c8571161f48988f40c3140c64995a4c89f9230de4a89d8f60a61261a622c8a92765c8905711c12644a7e1cc08e8a8f20f7224938c525e3ac398931ac4551326212326e49c8991215c438919371d65042b931137454938c61491744991323a1541e88d1e4399761a61749191524e4c48f07b28a4a89289dac64548986292724a4c449a462928e8ee159454a29890f25c44797f0ae50c2e91310e59c9792728e25498a9e226254a48525253dca285511a634919ea4f88e826e62a4618a859870ae24c42d711dca38544774bc3dc111492543dd0306b18a27c454a3a161ee1e45454707d454930ba1131bd7311d0c558c6754726253d2314c42c93824d41314475516342c24953f1513dc9186b2b449cf513f25e126a089fa4649c5ad1d1760da9285da623094609f494a28f725e0ac2385528244c9892722a0633147b09322c8d84990e18a4c83191e0e424c6110618a4a83d92e42cd7)
(k 9 30 0x1512ec1f43987b1161bc5b18a0a38b69494113216492a7e40c11c4c90a34c0e629d4527c2ec234a73ac29c7588f2920944f87a11a3148582d93e49d810144890d65649192527c93981216314224611241dc53835ac2224928c2174c088725c3d8850fa5244185111a49c4784493e3146d0a702349729c6d10a6042d8bb09240c8103e93e2064194612659812e21cbe95926e4ec1e9270f622ca711e3146988558428949206254248b31a42a83ac9f17621c8990b18a46c8f89312e2b426461166564939252523c842ca38c20612b49295711614e75aa640c126309a65244f82b40113e3685d8d314462ae20369ae8592716634cb189f4c422451c7582093e22ca718a1ac2f86723a0842b48e8670aa3089b89f2b258c3785f11e3dc4c4a389731a5fc899432c65ac9186f2ae5647ba7e7a8b2a921ea2882087711e3d4289a615a3489f93111627cac89787585b21cc2a82524224458a2151236a99ea5d849821c3d88b3d48e94e2ec2ecad0a187b29ceb08e85b0caa99271164fc5d91240850d3f1ea25e42c1b8851165d87b08faa25248593b26e4955311d55c2ec214a393b18a53c8d926758514bb34c3ac9712727c3ac510d2b389885d9021448e8ad28c13e4391f40ca903688518a34d4114f0720da44945021d47043906978331043293b5042ec8f065314204310f52762a24f90b144a9085584204790fa1cc348429ae2cd5d)))
(k 9 34 0x25e46c8e92711b5448709ba827588d9ea0c48584e49292f21649824c870931bc4aa9249c9114708747c929274c449c6749d2525e46913748c52424c1dc871eaa88692344bc4dd3124e28c108512cca90d7952184792c21d4bb2220123244f52a53f0f525448d810ae684ba91d2ec11d126489312a4144f52c22ccac94122aa4857cbb4449f2761c44c8888bb0a61bc518490bb144c495922a26426c892824a48996524e6049d88312e53c2a61269d92f09327d410a3922175251a502d2760e51f0394944951b03948c47c9faa210e1089908584ca463b8438a747c8e8a2a4853c29e4fc7724c126a0a760d44a92217c3f845132174312a4504b884991123648c3b90b4fc248951324582881dc930fe5244591f24620ca92cc0bb0ca14c9101a922539261ec108510fa0a43a97911a104c08991125846902893b146a89812165844b86912622c7909f952388378bb184c5030a8f9652461a44e8eb02251f5445451d3422e69898126e504b2844a36112918a093aa489b8a49361a4b32eca91ea55c889150f64ec4a84d8d327629c488f729e3d49393e22c81013ea89712a4cb94312e4bcb989b0a1aa21a42451f09a554d099147424d1b2260acb2e5449127c8985f0f66a4758690894ec59952574d09734942a4790fa14954495123184c087511a122524309326296113a4444088722a8183d457c57cac89b2827a87aa8e49c54c91a3e4553f0b34bc2b90b2ecad)))
(br 128
(k 8 27 0x27c912ec9494f24e57ca389914212f09f4c4bb24e35c4b89392f0be1d4b594311a26c4088b12a519511322842726289793e47c9d94e9f844449d3b2924f9a65143d83b86728a1fcb888d12a4dcae92923aa39871312ec8991b09d5dc4b93647c2749311d03b9360d28e96214c274811f44ed2721a284b308f966568998a10c61bcab90d22228cb587923644c8f8710912ec628b331c2a22b4b493128e2ae9f88f9764348e98e5949793313f5249d8931122c50b)
(br 136
(k 8 30 0x6b8c52aea497a664439412364cc2348a82f52324a46cac9ae1d4244830c2a888a91e17a458448fe5e41fca70d218a948948778831164943f9292b2a89335a41129193730221c469591162f41033154914e624aa90d1494fc4592222aae8792d24949791f2964cca30a30a796312a589221a42186711a2848d8831166049490d2b29c813e9d881a2a1bc339225b4348a10fe28c4595924a4a49b05187b0f291829d153ac4391f1366384a4bd4c42f4f50a89621b4d318527e22c8d93712a26d130c727427246c9113a2724f94b12f4cc27458a621a631c5891f23648cf517a0a735d1513f2a24949496d2464545e8c711a759760bd1765a4388791128a89b1a62748507906993a4ec5e94f18a588eb0bd276a88274399623d8852463d4b3)
(br 72
(k 6 21 0xab96b28e49c7a93b23a48cba9150f712a4fc9187d2ea17a8a94f5247791f23a48c7593923ea496924e4548f13e4ec978731264e48a8549369f94f0fe34c3a87d1dea881ccd32645685e9ae0b24e8a7)
(k 9 28 0x1512ec8684d8b197a50cac8b2a1a1a4388a12763bc21cc72661ec4fa4e10e31d131660a49764d92648c31c6989f24e1a629c6389293e58d3f1530f724c6389f2ec598a99254c427d2312f262225493d451c504bb05da4e4d8830d25c4c517114529249c86aa23dc46cc70f54cc3d5310d28e8438a8829d532a24fc34c9f17628c870d2644bc853a62083a8e1c48724a4bc1c89f08449d0d2ba5e81118a44c21c5d89f31c188b3136b4818483a7e50414e48c449415441984906d4942ed9311d22c184a31534bcbd1515240c49714726c2ed5d08714414ea898e17a9d83d90d0a897a514d093b2f25244ea822a2988872b222cb493e0f60ee1e44487b1511749f13628c4287f13a50831ca392312e1dc8392f0bd1543f93e23c4d8e207724cb30bb2ca2849193b314eb05098e5643493f24e18e8d850a8a1847a84393b5448e88d95a43426c4996648c978599a6126504bb4e40f7102549131254fc3987d0ea22c4a88990b21c7a9272ec9d85d8a927c8f8979321152ea3ac9fad24dc9791324a47ca59270aa5e85d88e8aa1763dc3987d0ea2b46baa64e55125e42c9f87f2a22644b87b13e1649395235c3891f09a1d4568a10bb2547a8921522cc6b8492727785da4623a34c0bd4745dad211b2f45d9d644cae843a722cc46d650ef27e4d91f0bb0bb4fc2ed513d4a90ae9529183d4ca9121943f9232ba1644c8690da4c54909f0758de21c6b93b14e5acbd1434fc51cd31360de1fc6996612727e26c9f2ec11d1e44dcef2f4898759664e41fcbb1361766b85193b4fc3bcd324c2625e95d17623aa4844cbd0bb35c4b27e49c4da1626e08f28c9d9ae4cc2f4459d626e59a468aa5212915a1f43986d2ce1fc3c8949468e8d727e23c3a8bb12a2629c8c213725e42c7585992313e7a843a262548f9272ec6b93a40cb1)))))))
(br 94
(br 133
(br 132
(br 99
(k 8 27 0xa103b8e629255c9fa4627e608ad09f2a4a727a246a38430a613e28456ac61023049e9411528983188e8e621c391135ac32e6142a93d0be1cc6b0ba15c4392306b2843949928c06554c9f92529c508570ee10c9e91310e14c3c9631132a42a4ad1222589e8ad27e1543389711651c4f94a0488ee5294709128cb885315248412ca114129251cd705d13f14c8993e0ce35c6531448c1dc9114661448c9f1ae6c856a7e48ca296b30a5049498915a494b796724e58c8f9420e64f8458c660cb98b090e082494d907d1944c43291f24e2b4a31854f45d42ce4395a4f44f52524e0c65383293e10eb99520824fca992518a4f43bc5744cbb)
(br 148
(k 9 31 0xbb286264bd86590e44c3587b0bb3944186d2d23641a4449764392f306304508971321ec6589093e2d6778bea2615a2eccba8613eb3856aa62d627c304a95c4176908b59de265a107d16b2865db1e2fa264e5174344096b595a28cae9312a6264d313f11eb0898833a44a8a264b4ad64841c8d935c4585194e494584909451a23046988508b0c09762d850cbb4846b95a5a436822c8728c3dc9908925c358a284194560c3987ba8654ca70ce96d2fa908a195234c929132c62642244b8da5ec2a468946c78439b24083451d1872ec2f84b9ca20c2ec549251825a4368d91ee25d670971160fa8e81e95219c4198b142304a70a934c4949f0ad1ca364608bb23c142548aa1ca14e54c4595a2ce5d8d11ee176518c69432846c85685927c1b2c397d2f65ac7ba9e14627d1313b0994bcd31cc5744bd4b18d342a18609215a4c4836ad62ba898791321de484265a1514928d935c930ad0d9584265510ad53cb78c38ee2a2364d72f658c898a1ab627ebf93116b47c3644f97b2620daa99211966889faba10e5fce513f146484ada4e495231611432ec2e8bf86121497931121504a293d079152204b089f6343643504090a8e832c53aa64c8aea4a10a2644b8a71126f447d451465689d842a4214e4c8a9394a5)
(br 71
(k 9 23 0x4859714353c4c5151b25cca094b23a2429d94722628e27ebba3e27e58cb994922a474a189fa464ed5711f23a9e8cb88928644cab93b2e6474ef4c4b49932421ae9286ba4613ea78448ad11cb18771ee4ec2d25da7e2c62eccb0bb47c0a65484493b24a484a109151ca78991061ec698632d2295770529a62a55705725c18c33e4493b22c5685690632c614bb1450ba32c5d98f30a9e8a19571cc2847294a1523049329c494d954c93803ea4e4f91225c284a71b228c8994a1ac57cbb22a2ca988928aba7a1a29892751c1ee908891432eca091d08ea8654cb19314ec4ed250a332c2ed130a7146938358ad34c2447b20424e50c50a82495850a494155c779152b65c45d89f34e4fc4ed4f32e28435d3113b49452c4392551c899261213665389f3161dcb187b12656c8994f28e2c69891d1ae2629389399608550c51aae495235842426b8a1a4a282a78470ce47c1ac971413dc4955712551c44d3f14731a514a99212ae44c3dd6326247cbb8ad12e9d89d93f1263dd1504493e1acab8731769189293b3656f)
(br 64
(k 9 26 0xa8a4a24aae9490b62443dcbb2d6454699470e929251d410ad0a1a8e47c9308b29c7787712e53c5a56532615a7483b9734953108f8892b49d95714225ca78991d29f85e59d1de51cb2967090a6248c5291353c5b4bcaae1432ae919122a628d1d091a86a4847491872d484556b50455d3b059c7b87a5d8c11321ec4b89194e70c518a12fa35c29e5689914e50ca497315c5ad410ad1ca529474bc674bc9491472921b4c187b13215c5192314932c4b8a70bb2952f0bb116b9a3ea2ac65c4729850ca4947484995a15a2425d90e1a232c850489464c83e8f60ee418c111a146458690498ee5085086b13234c4587b2ca11c27898a2a21cd709312122c5f0cb22a10e5d965292264670899ca3dc6b92e0610ee5d94924a25c3a5792944744bce92624ec8a92724a2846352129c25c21c418931322b4610bb1243d872916304368499a61a635912b08908928528b98ce10468877584428910a5254bb11a2644b87b12635cd9)
(k 9 23 0x7d224264a728211d21c6b8bb184224e908210e5684494a2a253c9e88915a474a08312a414e989230893a4690512c25e42a84109a5ac4398d0c228c5284915a1a52117d0d748c89898ac64ec48cbb28e47c2f9820ba28c28d612266c8a19ca294a49612b614a8f95d1b29d8c79ae1ee5d96502953b29e8ea7a0a0a3e65ad615d47d7d09094e4f4c3a7e24235c484a74c45f4a19572d68a8ab82e976898a495d2ca304a193d26224cb8a4a1b31761766b93150c4f9630ee5bca792523e4fd2305da5e3dc6b8d32c250c47d132aea89468f9492421a444d571a656c25849aa6176b283493f11255d3b05d0d25c474a621261cafa1b2b1872921090926674ad27a2646b9635ac2ecb5a3a31a1765094128627cb59a1091474524d0ac215a988488a091255c50d1d4846344c9ee1492ecd929427e498ad2e6504ae9672ae54c9d91345409918c438a131653853a620bb29cd70a144cad8a49465bc5249f23e2c2ab8aba9e91a8a49c73)))))
(br 107
(k 9 27 0x15104a569585152f655c0398c22c220c8b097092c4a52394a121a1e45841e45d8921423496912a092699021a650c49a4a5d42a69a8932b417456a462466383294e0948923c94910220c4792515a394a51290932c4714844a4590588494844b891aea1743090d0e25046991221427649c89091a8abc912544ad9a929649c9d9252da1435a4b1081112494d08a1a463c89db1213e2841a57950427c4904090d276104b49121e45d48428a50497af25aca38412466048e9131de31c9e9252b428a504891de4f4a38c745429e27c508b695a41c41c890829093d2c6126a281da4e05a07218c9314227c24afa209070d620c3956512729ca89150a7a8a7785523a6acc78b15ac1ee5883994e58c979272fa24eb6ad213e33a508811654543c818ca714227c4b8730f2569ab31e1545d09f27a50ca89ab31e1552309094e4f4468a113e174b58d204996712eb595d14e27a41ca1515810a731d2902b4a7a424749197521a624b296b1e4a38ef27a514949154c4434639252622c982024854d29514a3982204459ee1829390d18e2143e8a52624d4a49320bb1266244a9625042049892f0ae6244f9130bab794527a164938419822424484995a1824c849a1a31c529222a21551f4368730ba514be92303e926429354842c82a23c94526a38ae20ee28a4ba8218a308c108a93e48822ca52242944792a10a615270a1a42514811272421165288d12a24a4988914743432881122418a892725e24c8693225e48413ea59532464984989545424c6b0931f49396214a244a395122a2424584fa9644c35895132638ba89a91661c609632264a4869470e65444788d14524c1dd152ecd9)
(br 137
(k 8 22 0x54c574454b0a2ac0962214264d1106949552ea5b460410651a4e12a504b387d4cc638999521523489912e6c82ec2ed413653f11504f90e6895711e4346397510a52d1d0928a8ae624ab09b24f4448d313e488474c0a522249994b27e23c6397510a2a4ad07711513e6885f10e25ca593327e23c868c70bb2a4a10a922a50c639333945ac2c653d512ce4cc948a0b2e224d90a96a449d7327a2d6568a151427ca089499652c2f93f17649c23923127344638811292c4548d93045140c749d41364c889314f1a29f8791295845691d142394a512727e5bc4b89121a162548498913042b57518e2944a5454c45445141124089aaa228455d41161394bb2de9f8479264948e8a2a661332ec43a520e528c470d91ca4b859d3f27c55c5092523a204588a50da5043c8a9262584cb0973044a40fa5d85d94166cb5935146a28a29b21b23c8144d9282494458ad13ec28ae8a52a432cc149ce9)
(br 82
(k 9 28 0x868484bb1066149ea5258c13e1124a4bb302242309520bb3a4389024f4b1a8a28a4896d027e34c97912a09210862424995231c3984d0ae29c308814ec8fa7e3dcbc9a92e627cc087494127e939352865245252324a1061552143298d5152114910215c4288f3523dcb49630f25fc4891213f5058508920e1944092909131d3b36427c112135211634a4308f72fa34ca4a8a4ed4f03c89390606712e419026c8a28c2144538930694ec28a2ea908570f64944787912653c9d9b2448909ee24e4887158420421c4197f29e25c489630e223c7493d2a53114114523e4f4a49312ce684a09d21b2999251ee43547048a4649c365292624c85d9312b421a51521322604b696910231c3c9472c64f49884845328a9985d4a91a424c4b8bb14e51c778c72da4f5871253dc54c86932244a496112a8e8409690814a43e8a09321e4a793d12615238820527584448910c248ca48c72427285758d02ed89484a49a127a47c3a54112153c4c8c70e27289088324a524a7afe112b1823c89244a393128413e6c92f1021b2224698911969391d11d24ca393d2924c4d1)
(k 9 34 0x17526653c1f428e479620f26893d0ce1624bad22844c9451693044342c56934c2ecc70ad12331c44813e2ec8718e909691295047293d514328aa92918a6845cd51132594929332c68680ce35a42315350ce8aaa522442f87d24a5d90217f4846928e10d27c4494515118a519230911f4048a8a51aa2b08a089f4a42ecb983e94690892a6625251448cbb19c25224aa894659c4c89504127c495210ce419b214527c6388f106264c106392921a5ac40933484519471822eca11962462ec515812d24ec9e9512825cc928992c2454a38e50e65384d49184f8fa9493d15210e6c93328251c2892f07d2044a8c12c421a9f8bb0d92a24853528e4f4a08aaa5e2426989508f21a2545693d28248851344102a283b29e1942b87313e5842ed151962544c89194e51c2ec53a1a1762a43092213f484c71632fe1b43e94f22a5846892526651c4c942121584b118298a4e106264549262a22c49794522a28492a92161484baa463bd792ce6849291f1ee52c9393b28e504ce8951532244896f0fa161344908f7524c482448108924c9293d34249ca3ad20934544f827d8f2c43c83d0d225c50c28d2114e2c23cad61625692503d2652910a132102b498211f14eb592328e7285a4349250ee488851ee624bc96518a28c4a88125229c3ea1a12327d4518e2525d42c6b484092231c24e31cb190e5d4a1ad6494b2b3a4f450c9eb0e09329212d212865949d91f1324f5450813941129496208725264c8f93d5ac690c76cc998b894910227c458f71224ec998b124a3e8a2933352918af97327a53c8fa6251c609528e82d648d732c29393b2fa614929291290a95156312e176214cb12328c18493262152a99430aea4e394498732864d44747793f10a58c4f9512e21445093b514a48a2a6228aa98fa304e9)))))
(br 145
(br 79
(br 99
(k 7 19 0x51d274748487d2a2284469310d71826c875a22294a711d4cc1224684a9b25d8888c120e7486ca6a11a92815a9294e54860828448ac28485db0a18299907161176748329074443a5351b214c2354f5d42446b8e21222ec2ec730d22543887b26629e35c20cd914f2442f0a71aeb982083a2224553d083147284998a60a2328849d212221ca908b41cc5)
(br 134
(k 8 23 0x1431d653cb29810d707729caaa7e47492856cbb4c4b18a8aea2c256c98a8a2649789493f51c4a4a326a0f2489031650c14a44955126a245330eb29e514b896323a35c2696528e2a2ba961132a48468948bb305110a925244c6b890a4e284c50be8af0cc6b9031214fc1cd111294d42bd452922440fa578a2a8e5846888513735c1e49913529e4cdb10acaea9f8515273025d4c10d74455103595e2fe5844c9d614c3988d10a242544bb07128c35c5109a90e68846a2211a628ada06292514a8a662cc4906b1c751c6289332e5dc8190714e4585453f494d9)
(br 71
(k 9 23 0x28c49d09344a884b12a21c349111ca304748a12ec0aa22a849762de318ef0e24c4889221760aa489311d24449a89a2a2818938a9132304ba93f24a3dc8391d13f3a4688d722240cb108a9512926c49127a214658e91a24a45d9121131f4748891423045486720e1464448388926a1f4f50962946b926182284a70e51823447b88d26a41c8892927649c4a4f54cc244548890e50896645d5512ee35c3893b15124e3d828d435fc35d3512a7b8509514cc3dc6083c93b26ebc8a129210e44999092674568238552924fc3e96f584b10bfa120aa1a4ce9ea1742eca115a1462b44288d0fa398424853441a4b68bb30450c399ae10a424728ad295290949823448e88e9628a8688c116241c6b89114a88a4214230450c65a120b64182a50951c425311294f44a5330a19821ae9093326a20d151660a94a4484c141c518338a89070f750c4c9492b64cc468ef0d632c890e628cd11091072a46092614a424e90849291a2428c12263d4182468d111244c988915849a8449291741f4e92ed45)
(br 50
(k 9 25 0x2ec2a2908f716118251c344634248994f0bb4c44fc344b09ee3bc9a8a5262a48728c12624ca8a1515153305d947424689251ae1e4931334f421c928a71ca58853a222861a2242449512925d9350a52a44c8ef0e20bb484b11471b42c4a313159450d6133a2bd09082394568449821c41ac990c12a46044a9621528e8ef0a54d4929653dc2a2909931323448e9254cc3bd1127a9b85d8a288b24a41c6327a40c9a88714354c5296f0bb2a4888931de1c4469d21210aa28c34a122ea5496526a2a27493d3144844284d18a2ec538b891258ca496533a264292729620a729ea28f71764dcc091327a41cc108914a1528394930a4f55d0c130aa886b8a71269885d8b11463dc438af0eb44c448a89321f47a93114ab084cc891763dc2a87720e134a38f510e2942bc6b1626888983e9d62247a8a314a2c5250a3444674319652ba11a18263451a4eb09511434c42bea188315e51c518ad14a6885d853ac22a85492614315a60a4a126888c542529)
(br 57
(k 9 29 0x13527a5daeeaf897a661b28a83ba7e11a2ea6083e9b27b85d8d950c56cd708d53c4d43648d29e498344d9342594a893d26618c3647729e2b45093149c4246094e06b08d134419b21ae1785915a3d4b28d116f24e3dd1527a1b2998491424c47104693536438932176364e91493bc1115dc770eb2c484846a7e3a4b79431776bc3a46094e26a15884858a863acd91791b238858509314212628a713d50c7a8710a76bc419131d6978539de14e3d4848eb2262bc1791118a4984f4758a10f74255f0921a4929112621b2ad86ca6a1eebf9591094fc538991351ec5648498a18a234a193f27abb8831de6b8998629aea7aa60a60b2688459420c66089915a3a4928608248c128426853106264344d91d24681f44c9b2388304a73bca78539092f63a4a78630a750c779261421ea1794f0a15fc4985094e588588389b218c1ad2714e2fe7b8491424949a8ef35c2be5247794f1264689f9ae29c9e93144449c888d71622845d8e927a62a521821d23646b8c123a49c998491663181547922c1f46d2220b249ca10a1162494748e51b21dc608ad0f234849c2c89518c5390a26a4cc179320d7454a2858a424c49289486b304248588d21a2ac83c942162888b086b3644845097523a394bc8a52225145186d266164348d913424ce91c41c40ee5d9332424c47a93d2b6938388852a2474c9933344a489903d2c43dc38a864441c4d714214c4a86b2443643647d0c12842848b13d3d43d45315a15a5183b9a204a284b30d92647491a11609a344599b235c3d856126444ef1252b6848951263dc912262942c93d15e1c4459272ba1a4bc8a70aa4cc4ec5850929e4cc939b21ae9486c83a16131a1ed091324cca1162176284244d72525c48e8b1484264e931537)
(k 8 27 0xf45288b2121b43194711a154348870449470aa608333ac2861b48911a6b8449d24542c86c88d1523e83d8cb3442242a97f24a234f70a92b4152394891a22141ec4491610a748e20870fa448791165081c44c88526a294549b25183648d444364898a524235cc50c52cc0fa688b0942137304688ee2ca08711c2326652452863224284c51521d69e8609d21d621c5291349451416cc1142838758a510e2baad93d20e5b489a225d8939431522bc6b8439d6224b1))))))
(br 55
(br 93
(k 9 25 0x930932c45186c9311d20831a4a515a3d45087a889931154d14d41a29b966162578418a31141a220c428d91541a4a52ea3a422a5888f18e564a29464249884f4328aa7290d0831629084895911635cad15e93828d270632443294523643463851966114418af0332944288e15a24e24ea292f1ea518690e523c578a15942b4608454a8a8628c9288f18e3dcb291f1ca8486916612257851a92122589310633a51d0af08919448935262121114f5342144938c721a204948328456143dc229311d29e8478451225687705696523ca12f2524279ea1049e8870ee44c30843012a12458eb15e294488d91a412c7a81990e0d2488a51b244c1a4bfa4e2a674ab624e54c5788712746c2447721a97875872a623641252112546cb104095a242329311d24f4588c12362124c4e515127a63842850d212244906928a4f549151494304a2a1a8e95204087e348308a10cc4f43495221a5781dca11241945488a2cc4343b9461222a51d0a30772948e9d26289490906321c398849824441b4d11221ae49844a1a0491dcaf07724e5982098e24e31c9b8b30ee24c8689107735c759420da16625236875a425090d0a14cc8e9750495244283b95e15e32ca91434942445098a1a214290a6a1522c29491122a2cc429351a23941d70c26ea29212ae204638671ee51ca18cb0d61cc8b1c30ee6c8408911a21a2428491820e6578459664442f2568af152344b10af3642c4598a324c7917918244c6b85905151d2b46085698e594268488923148aa1215a124890d1664215490d136412411c732bc344498a94a42b256840952434999351ea525250d14442bc425272cc23c51891152524568f51a2364b16948d)
(k 9 29 0x3e8ad0c520c344b0888961212124811f49e8611422224a871244102849132623a47a8872b411a58a5224e41c4588708a07cb286520c2441e98a5183e8d954c2951b0758979226c8a51424c460a1a10e0a31dc86a3a234838399ee15ab28489620e69495323620c930b11663dce511204a4e5106449212a43c87312a28c254991290849167b95a15262860a2a0ca0ca9487918249824d1d4349884983895a4343e9a2444474909621161dcd29b20939b2998c527a3dc568e523a159435211624c48491523e4895e1b249c3b03a51d0e54249484995a454474d11665188122222cbb8991220ad3d43e8712ba3a4898a91ca2448d911132589530d212c3d8831123048f0499122442a9350c23642d87b08e2cc3652705e22c2488107623ca38ef086284838f719c2a412249c8d0774245293123a10674846aca11a948430a90e61b48a9311162143c8e91145948e87a5184188b28408d364509462944d0ce394478ad31c1ee1128193110a3044c82189e132948328ee46c488388c51ac314468925784c883294569972b651c5088735c3a46286d2c21e431521137424294e51374c4888d11824545084296628656875825a42454ae9132c41e4294e518e9a84491523e338508c735ccb))
(br 61
(k 9 32 0x218c528c339064542491b10a1843988b12a28c9e91f22a14547222204428732764c47588b12a294c71822844786b11209911ab09852a64bc4f454ae61d620cab88f0f24bca991218c43498a4e10640cf510d21c2347595324a21cd920e212628439312424ecb09151024441067598236445aaa10951ca50e653852831c7726640c398eb364848892a64546088b0d623d631ee1d61523bc8383294a0ec2788f1eea39130fa1cc519260ee314978870d640c7791512611e5395e2c40772947582f23654c3dcb30b30551dc8d909182939b23bc54895142212254598898a50b328cd91094545092131452449cd91ea3ac908a912a58866c588a11dc818d60629463b90724c22c848870d6234778a919c1b25149a927132869211061c4124a92b23bc989092bc15e49c549624781e8688e2364424c51de449220a722c988d129254cab9330e22cc8f93511e21c908a3926454b19132122c4629962aa3048391329e47ca39652664ec3dc8493b58453c84aa26142a4a794723e8186098e2a6928c29324f431cd291f22a23ea288b14a51c2c284a6e14a9289b9215b49ea9208f047982a98a318e524a94c42a4a48c53a43050d0e93bc304498a8a42294989093451d049d2923e4bc439572925780c2549128484493251c5289114628423c489491427b84496227a24ca4885212988499d20e659890a0e46c639ca0a49b227a26490a4e23c498848d92340f293912132224429252923dcef1274d424e6088d26a524b11ea538771220ef2244849a95907e4bcab90d27a5144292628a468992221de1dd150893144347b8b124448488a6211a304429151ca4849889114540d0906513229c2f925276244249b25784290e0c74d44892911232c3649311e4c4388851de394a50c1284d7)
(br 49
(br 99
(k 7 24 0xd949c849763a44083d28c389532621a48a8670872943a43650929c2a4eb1ca35c29c458871ca4545290932c2146c87114e4185491e28a3949e9330d247c24453a423a4229152b420ca9a2210929cc10cb11d28c4188f1160209065393d2e61b44888510e4ec6294f0ee41cd71ca2b499)
(br 101
(k 8 24 0x868870e919c2f88916228a8a91f0991522242eca318a35c4990d1069483043b03b2a45194e0923685d97649c468b31dc4986b08e41c8d9030be25221c888a314a9083d4772c4214d706914a2a25d8d72ca538568bb5bc4a4609213942c45388751c28d1f1090a7304729211b43a4c52042a42f8424bb344368990a24f43885498a47c4484094e1522a694a4215a474b12221766b844869166608448a9182728ca24e28a2a54722a28c728d71062c48f)
(br 93
(k 9 32 0x519224252f1522242448308a1a4424c51b22a4588fa46ca986d10a2441e9070d620c04742490929544838e92b428a4891212f49c2251d0ca494358eb20e3d41e8921a220c569110922287598a15a3490e1062c4608f50d21ac448c50742b44bc239463143302c448849491424871a24dc178811065691118228c8d06b1624584182144595a2b2488550c25246c91121cb78f70734dc1b84bd2728c8692a18a2544a4ad20e68c258890d2234a99250a920c3f046c32921424748b125e204ad0491623648888121a4a89318a1f45189e04689121c9a95a6b8a193527a4c43b921077242548979b201e6b93721a4a48883f0d2528548871ae5842a44bcd923a1849893d22252844a52152469370d71cc1ae3992623a868ce24e109344ad25210a6c9111823a47a8f716220c474a528e2544984f2cc0fa1435447315149d090812a4585310938ba0812a4ad06a4386c88149488884845912528519ea0692428498223a8682b48908930422846a221a44183314a1b4439ae0812924244185535c424870873a44bc7d2624cc7a8a524a21a5486d043a5e5183488122c0e6d28810b619afa53848895091162254a3252066112978ba0da2543515225e868518b13440662e8b120428d110a31312a448881106212599111a2428348f51ae1022a4a52624d49395112214639840a2234429cb30fc5f)
(k 9 32 0x2a450c7484248b3045483ea4a4cc4ca3a27a5994e1dc07a458be116304b108b2b4484a50b258c428979b218a29c1e8a916215a7a8f707d4546c9460772b5130a8927544a495917c92943276234d91133144993123a3041cc474988599b23b8952c424d4720e11324e58c9d9533644dc93921092254b120e46c474c521a51c4708692633840840a3a3581b86c9ee14c8d90728e1843589313c1665891e0c517c12f264732e22949d861262254af94523623c938ee19c3589342424cad07711e548478b122c449222522a474909182728a28548410e234422d212b42b48527a58c8a8f721a23e48828ca709214c3887d1842a46b18a2242a45690d1222c4a991b2221ac590d13642b44b1293943390e1022123a51d21a514948ad3ac4841149d9b24c4849450be6b8494a908b30456867226434528eb122254428264813642b51510d2241943c9ae0d912a184358a9112bb90729e3ac45ade24e0f8938b30ec1c45392615243816c3d53329c909550c11344a8ad14a3948a9630d644c6b88512221c8f07717c83))))
(br 67
(k 9 31 0xad14220c7b874a1234428cc511225251c8d8771163dc62a1211a9488eaca0b4748748c228e12ca892127a9885194253894a1a5484904c4a311a2928ea4258858ac610925258c44952ae8498834542ca499ca0653444588d24a58c4284695a15a4c87d09246c4a4a91ca1524547289924a344b11294348895e152424474a30d6314ae9151122a6508d10922c44a5111ca2c824d1f2523ac670b29461cc5786b0b213f20641ac624c529530924bc5888b3642b66c9152224f4c088f0d92c42b44a8891a2284f715b2349891f0d223ea98e524444458499102244a988f01dc7920ca112a4ec988a511628e8e8419d61b2485150ce3945698e10618a539ae0590d22b42352108d524449a24c4208810578610da4697511549c988e51b2588b6a2222c3446c8b12445242bcd925415a4686891d1169393109231c40911564a888f0ce3943292915e3448d222184252c983b0ca3c82b48d6a49897d18e3644fc978470761dc1856523a5185f1162044aa1224c0951544684690a444d9262538249272941544bc8123a126589d2109545250f711e2148386918e28a9481c9290fa64490890a0e0924490210a494d912f3a44a4474394c405c8691b0d222c1a4d91bb4a4234c711d41c410893d49e84251b0e92049493d1ea308848890924887491b2c4a904890d2e210886a4a31c1a4410691f4224730a90d4948b08891262445289506a47481030a4a0a80fc813a41f51127a629761762424744191f28e40ca49462644a4a295a2945388aa22424628891423a454c509152127286292131ccb)
(k 9 26 0x728c110651c5087d2262627a8d11b231423cd70c53a451509053c57866085194ad0333aca90e61d63dcef122176628909ca14e1112249a8992bc478910ee32c568851826b87b8d91ea16c2f8a910641c6885915a294508e90ee1ae41c1b996244710a90e23bd4754c244848f513535c538eb1de444898c509f9ae2a44cd0d2bc18a4c47a91367ccb8629d650c658d715329c304af0a9077314568e51d2344650a73bc4dc6ba1a198868710af1cc728c115a3a450853a362365488a978548e507d112364518e92362a42526b9531322a4838770b232c598e90fa478e21767a82a9222525686b9de1ca245470c129c4a43b98a5884844848f212494a92c24f4a29151091cc54c3ac399611ae98854a8aa889087150c51d1b11b2423dc9d93d0e64544249128a2c4b09315242941211c4a95e4848731221822c42c90208f2a55908aa42a1949154304e90d71d27289085492f4cd0d1151514ccef0ef28668a3a2253f1c49283398222c8e8ef2bc2ed091ca2143b8ad06532c35c911a23a42bc6b8772c41b24246089515a1acd710a344488e906e3bc424771cc2a24d4a1957252399421ee41ca306551c1ee329661ae15e1f47a88908535c8e84d106328791423a4a705d9ae1c4514f51662bc3b82710a4948984fcd716d55c99945083484ac8f51212a4b28b89251ea8eabe1629a8d11d20792ec728fa17c29cc79071ee51c6ba861ae2bcef23c214338a931617c458458d708b4744794e53c9d8549ea176898b30fa3322ec910771cc23ca32048d))))))
(br 79
(br 157
(br 99
(k 7 22 0x3141f451c9994e549111160fa4888a8e211640cc127a51c329332629294515a2543c92711a1c4729350c5484949151ac31465875a66508398c52527484d49fa4e4843481988222c5bc819ae10723ca510725449c5709091640c9994e6c8a791d22a4f513)
(br 148
(br 36
(k 8 24 0x530de34c588aca6641c9282bcd31de5b44291344425c578aa162938b31461122344c8e9142444b18d7314305470d70d30fa2646888526644a2a06f2c47299f266514ac85d0b12bc690e51a23985891122a1ac870a291211a889153ac35ca488d0fa2a4438eb10a2a64848938a182d09272963bc51ce51d251468a3a1d64846b87d2b2544484a11a2514728e94d40ad34c3d95e32ca38c51d63044446b0d31e41f4d114544c598a30aa2fe39869089285090ad94727e448631214cc08244916116268848ae25c348791d62b4398b3146284748e529423c2c8630f612e598b11521ac444c50871c41f44388d27a2a4eb07b1531f4589ae6c8484890e2242688554929a6609351420f6999430ac91250c9a95e0532bc6b0d11cc3444c9461ae242478c136418535d3504b51ca18a32c4344344af594f7)
(k 9 28 0x28648418c59afe4d4998a30f52c47489aa0e14292860943454425310ce91254451cf714e61c60a3a2128881212a4f520e45442909182444508aa498608b129e6c8ae93744c112699351de234a28a722a21c2a86b0fa0f26c8609322c4899ae1a2444938518e23a4778d31ee1346c8a7142528988d91423d4538a51634243648a85a4fc7593318d126888999091ec58d650a11b2978e90849b29288489b9b223ca285898224c358ad0c129c7aafe24a42488915214364588a714f21c7587717f3d4628d3212908898a72123a4e50a71823a4528c5474730a188d2260c4a08a1424988710a2913052224934848a9ae1dc658908633ac234b30561a4734b293d2265549891d0aa2344289734c50d270e6286538939de608608af0eb225330e52664c4388a10d61f4659130e62cca49350c13ac9914524e44ce904295e294438730aa688729461151469a81e4931c41b42247934c15a90afa09334c8986f1d629c83875a4e608a495d51c21c1e4d715e5f4e51133bcb108b06d242578a19a62944c8a318d3445094709ead2a586895523a52450a8a4ccb2849909146928a3a0e7b836909314454484d708e444c58a524e28c6282096620e438529a20e21ae5547d24e234af08d0451c46b8a62229e8a1a4a2c2849b22b8614264c51474f47a88495a27a44898a26082929522d28382115d5843d47598d0e6154439512ba2fe584c792f0fa47456a4244cb10990a644c2a8a32664bc498b14441b40af63c79484658eb27a4c4839252c644c459ae0a94849e90751411224c8515a51c8e84d0d62c4d10a731e3ac6b9070d72c43ad110a71042c4550892bc29c731093dc22513304304475453a465))
(k 9 31 0x4f4292588a71de4fc4c959286a88e528aa98c52ca424358889094f43948e8992ca314b195527a7b8588770af3dc50857a221ac628a709226a7581bd531ee84a2a099474988a9aa216231a7b93129e5bd212cab084cd214944f4e914514e4f45fd152c6344d91cc838d71152423647490749ca38222315532fe4946c94f0c542429d2125e2b472872967584d38a99ee49c7320e35ca3afa0e612649c1c5030a65b4a188d1274d48394f364a89491ca22270d151155145748a8ef63441c8a9a218d455310aaa4a5452f0af8a55fca49432b61ac5089124e29c7b8770a522456824cd922a3dcd117f3d42866c91112684857c7914a2844894915e52c1584711649c9a9ae29e35c15c910ee424c5484454ba8891d252c528490933dcb294747454826a2a55110a1a4529092921628e88e98a908e528a4f44c8c12ca51c0f2a8a62162688519d2146928ca9b8979311156344dc8910347492839ace2a2b093344c34c34c2fe32cac8a735d434844c88d1de51c484a91a2143455271154d499893a0e24a74852a2214e988b19271b214e98a121ee1253dcbfa4249c839ea44c1a2244548a54244c4c1145484778929ee49c838e94742a49294314e222498e9226364304319ae3bcb10c1051a4a2c4a0aba5143653507aafe2ea5295d2b63dc928e58c99431c49393535c84a4224a7486ca0e1221515fc8aa42a48989214444c5130e92128e8929de9b87a829ca197329e4fcb79592b64557f48424d1d14a22a848849b234c2c424cd935c34c8717511634c4c8d915258c8493323a7b8a88f72227788aa0e22289aa615a0913046ca4a514365211272843dcd103d9b2838608894742449096213f49477903162514b491d51c4f4e917920e9a88ea621224249e89907ba128e87b9a22143128e97d3046c848a6a3a55106ca4241c698f5262889135848f)))
(br 175
(br 134
(k 8 29 0x49849849912608a113251d2f2b635cb193f22649ca393326215c539252c208948424d33302608295692ca44cb08924d44844c4c493f2c2c797d26a565510989d64c8a30c134463a52266a289786b92725e50d21132182998a328a13349cd126a0932a4a51427b8126c787b929224d094514e2a2a3931094926899824d4529491345a448450545121474484d73dc2b27ba8e5248993124434c4cca892629448a2212925e6744895244cba8a7a222d26b8691326286b9250128854945654513748420cd7051242c584d4ac95e34643a5293890aea29ea181457d4bc27e6ba222424bc6b8915c41169ba061274fd07121028a8e4d483a4e242b894912950c489033acd9)
(br 99
(k 7 20 0xa74a54729c4885da1253c9e8872a44a45d0911345282ed7d129564748b9ac253c4cd3d13f51c29d250a92952704cca9484485294d428484a2a26628c5289121253c9f8ae1d64244d4a744458c31853a7a455070e229e21231973146212548830a623a998e931441c58c20c5853d60d2716329435d5314753c0f69e94624e999b21464cd03)
(br 148
(br 36
(k 9 24 0x4453315b266096898c14dca594323a11d26e1dc8489636567067514c38259ee2c652ca29ae09aa6e12d9b4fc7585890e28aa38bf83acb0a26258bf94651cd5875a6658d270ad91349c15eb08ee494a391511317f24a9991524e8e889a1222647844cad9761c49a9470aa1a4478d635c35ca79473ac1d28996328e50ca58f724a2269b9160e24547590924251b0614a1ae3dc3988d18a72c8e86f0cd2f08924a454b393524e3647584d08f1cc1786c94631449cb1a8e14a684a395926a58c62892a66698518331ac5983b89a962898b186b26621ca3a223d849c759630cc3d84b1ae3050703b8792ec58ccb0f6264268c10d22126c88498a1cc5886b08925e28cf709b9212247b87b14a2c49798b1b26b8455433ac49cb312f1ee51cd311d2225f533089182152588a8a6a2147294544c630d72bc8493f4dc8a96f29658c898a90d93ac3494328a4745286c8889764389f89b8bb4d45291d15a5bd8118726ea488ea663dcb286b91163c22cad8f741d53)
(br 50
(k 7 18 0x89875a1224ea2874a5e5a432654927113514be92f4cc5944258f2a2514c109395283860820caf2a2574848a720e51c3e8a52a52510934412668849952126388c50792c4424e528c314ae859162126428a32a241c38879444604839264bc10b12174568549ea6a4b0819a2225ea28369792c20c4a8885222be9091331165047a94508554489085524224d116116d212be94530521)
(k 9 26 0x15158c60d27176474495471633d4a58499271de1b2a9a1234c41c4994f14621c988e521252c928cb50c2ee8e92728a45412d43222305330f510e35c499151822948890915b28ca2a262224cc688a512f3d475899a9e21c698689ee0d924cd711521235c4bd2114ea188b11122a50888ac650c29a4254cae8992c6286368770ef4f450cd126a0af24d4f1212945985787728c3bc57af618292851a621264c5330b11a27a8ac8c1475370b118262c4855b3463648488eac625ec48d303dab6b0a4e22a4cc24ce51463d4264d1222424758939ae1ae6285d90e515131cc34cd186d0b144c7588327e4944549091d28e9990709bb464bc3d5331252228998b20e2b6066998bfa4e41c0fd2525ec986b92529e504a495163c56d471252263d48398728ea18314d90aa344728892959b07a8732ec1cc8328450c2bcad96928a36483896444519162b21c435d350bb2846885d9b2226749250eb1331bcc106cab21e42c8608822b2c7860a3a51c9a86914a0a564ca3a8217650890916226928060fa23a999452f64941b5091063ac4553513736450d211333d4a48962f6494a1a0e2421b219a5ec1851845a86494a8888a5e22a598c11a64cc424a2a2631829531062a7e8494530e3dc53c871113d41f51d0831a66b8529775bc4bceb20e326594cea86116c78e293522a4dd1354c4444fc62a1251c4255b2963948a9810a553c2224948aa6e29d7b10928c365590c14c45651d28a23a4c49294528e1dc538a14cc1463c9ea25e544eb14728a5649298323a53c1b26b8cca8aa19371ea8385148a8b135c758a32f62ba99a2625e424d324c57)))
(br 71
(k 8 19 0x4cc8e8a544ca48a527a4854511d2124fcba91345424293b160ee4744896203711544c7490928a47452aeeb794311335c35c93121364c38425431ea2de9091d08e19c9991328a8188aa8e1355149393d41c2b21b2ad94714a2e69a8d31152252712150c455531252828188e9d228a485091074442446350922222258a26b0883889a1247424d4714a24e9a8c194628a748a294e444425250931462a4ac98b2f22ccc19432de1ac528a748448503089099544929312ca51ca793d22a444222898a91a2475794cc122908e50e64549991128e266bc8ef1113124c890a9234424d1d1ae3a4b108d16350c5494722241c8a848a6a1469389a8712cc49d3336537)
(br 155
(k 9 31 0x5ec2a98d0555645292f23a494889472b6224538f724236415943266025ab24cc888850ce51c4a8792862bcbb11232c748a71b246822628639583564588e912a51cbb1134d4a98a52221bc2311131401f43322d6108b28442a4211292892a7a2548992f0a63d499a060c5244299472221bc2448d0c544c8e83b94a598488d9112214358e20770ad266ac8510a622c40c6b0e218ab794328ec1837226518578b31254cca79033bc4cc28c3653349ca994f20632ca188aa2626a45854d1135c35d4718c224ac859a420a44ccd92921a2c996d0d11b2a28488b22265288a94214215aa89134245ecbc9494c42bc6c8890744841e53522c2bd2511513d22ac9a3a2b20e26089113d424a491d3d40ba488c112a2b42448902991a45892837a421128a9b20f40ba4493d1de428848b206b40c3d57b1253649e81d06e1b2468f26b8a29d24988882682ccc1544a28b20c11345082692222230551121524b28e51e4344888af182474bea2a24244cc505daa627a2587b2ca3146908d1ee09233aa29766342842ec7d15a53c8182b0aa2552117b2b6485270d28178d21649129e62a1228a23a488a11821c4988d12644d4628608c653888979292292908c523a58835c2ccd106bab6a7a426149e89a87d122424b7a2a58c2bd3312149c24e3b88b1ae4f5253647315215128c15a1f4a914e42418c3d4a89455f4389ee2342bd3529e212938589ae14e52a4224e8984d5213142641cc931b449483aca28a8e8899ab1ea52460a7a2a2a384d52144414abc9652063d4a093d28a182899114cc65)
(k 7 25 0x3dd2109aae640d2f1355446ca422129e96305297d4bd3f0b129240d1d1323995903dd031cd411a23a425e628bb1623647596d26a604bb9412c68885d93d4c48a82ee24a6baa647435d591cc548e90425111cd2f1128983a66ac931cc89a9e2fe0413652123a53c9e88ab3a60c7a965226224548899d2938988f752c2a49a91d27a8394701e4aaa4249429d110ce44c9397d145364988b3ab25bc7315251d33))))))
(br 151
(br 134
(k 6 19 0x23a4c4c1131514a494f2662ecc11225149884294a5245384a4b4aaa524d4973282514989526cc2fa6089a49450a4224288935094952444c5090a4e24e6b935292514d9)
(br 154
(k 6 18 0x1cd4f364b489927e524998a89ea344328e90bb2a43642ba8a2a23649e8ad2e22a4eb13751c51513089a6272927)
(br 148
(k 9 27 0x3049286f2623d42145d88728628c7a8b13ac7bb1e0994246ca8e0da5093319b49c3dc848bb14e51c138a318a3bca48a524e8e852a2628ea29971a620c5198710a174758332ee25c438a708e49c508a563ca2a4224a29e908991a25dc438f526249c899450664246306c9130bd95ebb985182a88b69a618a928a89ea2965093114a0973acef4442a2c7947112424589ca06d224212a390a3644447d292212a28609ca0895447a90924e9084988920c21418ca317634c875f43ac2bd4f15a1ec8993128a0ad1bca78a70a124d0907729e938b38a14f4284f51091b2528628c1266364589270741b284a4a0933047b93727a4c4a487b24a424749454742a2b88e91422c4608159ae34c3659914e2d2779312aa888e62a42bc34cd724e3ac198bb27e3dc35c6307b0de1f4568711520c1484628b11b2aa8549093944258d1091133949924abe83190e14f5ecb48eb162314998a928a1a91bcb3a3a24e394cb29218a6ca8e0823a4224d10e628c484bb1662844b85098a364a50d707151c9f8731462cc358b117710e5d93310944d111240e263ca09490fa28a8e8eb226394a9097152a38388f2132b082a4a7292988210ad03c8f70fac786d24c4c94710e588a29d210a10aa39a22125c4b09491623a4aea4a2da0e610abea1206342459a8e16298933226514c112103c9127788d18a4cc2a88514e15e2c4c144465)
(k 9 29 0x91314494bb29e3d456899424545310d6131304b126631e7b94111d1314946288d3a44c4e508494328aa994f364731a20f22ec42434d4924a554ad98f3dc8887ba6624a544d914931454a420e6048a125942e889262a99ae898a882a66c92621c59cbb2ee40c339ab0c529c4fd650424931d21a44caa68e86b2de06caa6909ee2ce898271cd611452264cc908d92822428887110934c68889152528a8854a42938628d32da3d4aa93128a222a894f54c8e8bb14a57454c871de18a29ca797d69c7290312e4ccbb8f71cc04954c9294f14e398629b2234889832661264246c8bb222554cb8d129ea888948451513063226938ae51c0e610315cc516229cb385dab6555113066cca194733e19431a8894928e35d4b1312a46888198215114a819491aeb7892853cd71511b2848bb1a2195112861765297d17d2a45253148411148454aa27a8849ca2f224a849492ca5046893d28e52cf70f50c50b114a5f4d71522ec46a42344748bea924f4a09475744f439a3a2fa17d15ca79b31526c8ef5141112ed0944d37))))
(br 163
(k 9 32 0xa893723c304688d71454dcd49674741229ba6a194868c71152664352909a943454d91432947489991d49424a24a47a665749b9ea0d94dc8195d14a888894a45397d1325cca49312ce2841d8491764d421a949523a4588889b21825cc989034747a86098e2b49e96128a22c8a9d622a4383ad292223649e9611ea394439451ae2a28aa7e28a2528684893d4544a5351354442da75a663d4365250b4a5262a0e22a1221348a8bd9123dc6293d2826ac3d4d7163146244bda3a0c7585490c53644554f03bd5154c8a94f1a2524b6a2218a0f6bf8a32622940fa628a544435cef16d674544a90d950c344f54a43bd034dc2a54510e3ac9fa1218f50c2864fc4b10634c6155b2965cc5186890960c3642494a1ae5743b0ef3ac6147b584998a1af6091584e50ae97b4a58b056561424c708f3a431cac9411de9285f49893d1d68a8e51529a8998848c71092242b8989a2b09351d231458aea0a34a428d6118a212748711a24d45893319431c5ec544ef4a51d0d123a2fe6c97b142194548e92eaa284745854504b122608951ae14551116674ac894afa0f2ba8a90c1252988529420855652543527)
(br 137
(k 6 12 0x10aa28a789345529044a2a4a53718e314a19454a49b89494a6cc4c511129544bea1217b26a56c4396f1d6515292ec15b2c4759451ae31d311311d25da7e13f0733150921a30435d2920659d25)
(br 153
(k 7 21 0x4dc2ec7b9521cd2959c931291742495928a4f56d047926224b393d2942a4688d91222bc75a6a0f5484589421371127aafa2da988b39a618e34d1511d326284c51372522ce5d51d3bc5fc8e9491d64c44c90d28a3bc6c860a524d5510a91622a2b49792ce41cbe91d14a1ea9a8d32923bc9e8b7859c8e952c793514a5752918a365250baaa22a2bf96f2ce5b458d3710a1354a54f0bb304628a7a2a1b2528d31774c511)
(k 9 39 0x4846b886ada3943158d2aa5950727a316928b31a6675071b25ccc78911ea2c4ca8a721a5b4d98eb1ca67cae97f2ca4f492a86544365092c60cca522cc588d32fa90935222394ae9632a24948493d5dc8a8498a71d64f51d17715ec184a5432b65d46999716258cae90926a0d925215ea18eb0c65ec8e88941c1d8948ae2525897709260c28a83af21aecba4220e8a97d53c31490ade0791d6928a71323648e8e627e24c539254c422ab79873bc1269491559c0499aea19b315e194bd90d1525b4818c54848a87a8e64f48e9630f62cc849ee18a638bb035c614b8a123045d831b3e4c47a9671de2151108897b5456d2ca2feaea5240c549552ea2a23d49f8574f515b40c5d44486d2fa29cc29591823651127a848bbaaa25298a4a1b22ba544ba93533a5952558c3d5071ca0a8a528897d15b4d5151112c62229f955162674ad89120e454b28e5206314ba95d14a5f58d0d7262868849ee1228e8628a8826839976628488c66e4c09493521942ecd115a8482ed2533a2bcb69552924358317b18a3945386315a35c34af2089314a51513d43d4b11515f42c424cd90d2244528e233a604529b31b2524bc95520e2b4629520d9424578f553c3d46ba6a0b1292a8a624741cc5b42bd4f26a35c931961525d82a4b1182318b30c11ae50c44a12475290848e665ca197b1092bc1cc84b661261ea5455935c36638ac21b2424a51092ea628aca6a2b28e83151d41cf714f455214dc27a988548818d9a4aa89631214a458c449292aa634608d14444c53527a24ab2894a3a9b89fa0e176778f71d65154b)))))))
(br 151
(br 55
(br 93
(k 9 29 0xa285cc408c6938b31d644c8d89395e0c633852891222234892ae15e6b85726e0d21f42f8d71d20ad21a2246989e578579522c4234b305728c17cf760c35c23628c831d62944890d60c3c8339123dc9b9421221222de14457162122248249521ae4087d1d618c154b30a9195830848d91623dc9128c4943a4630ae4445094a3b8244518ae3060ca3495721a1662347d1122442844490d122b98ee24e5789f8869de18cb388950c2bcb48d91224341dc6346c0ad3bc9f8aea3855c774dc28d9305994a234758ce11a1522f9a61292a4608b114219415c8111a46c448d33dc62c9382f95120cb79370f764c2b83b1d61b860ca135d6b050a4e0cc6c8a50a52140663056720c7b83192224e2b859d3f22428d5726e44c34c2a95e35c7311d2a525204588e91b24448912220c59c92b2e4d46888d121222868652b6152198568e62126b91f3161068d88da261ae19458889286295930ee0732249291f1ae0cc989111b22c446c9118a4d41ccad11a34429465226152868775cc1623e9852a2234628eb0e64a4419132865190e12244ca92ce46c6590d1b21dc8986caae3a43986526a1526283ea223442a48d14750c87166284226ab90915c48537056a127b8424832ae30420d211ee6b8488a92c451c9b8a132e35ceb09110d2665488308946c4dceb27e344294298ca2cc4cc64d8f27e55c9a8e91a24c46b8a50d715cad0891cc0ec528528ae6995ea98474849af01e1f41b86328e56c9f8b30aa28446a3617c146214568ae9b82ba266cc338a4921252474474c143410ea3a620af0fa9b9d60a1244988830ee4a49a8d32ce224728469823645886335c2143084116210a728a09520b2224588a93ac988b89a23282084895a18c1ae2c45285e19c8908917c3bc3b059112698d90d73142243a4b11942247d1cc93)
(br 87
(k 9 27 0x3b1f4448a94dc915c46988724e03642e2a2b6e4893b24e3888d6d4f70122364716d446ae2e78b3054b6e17c598551b24b86cace252998a889320c4c50d05715a4349d8b319c126848a31d64fcb39330a620c5498a24e0899221d8d311f2ce5a4299131061544693f24c598eb46c46d33093434434948ce113544759b20819263aca994324211f0eca92453718aaa88d84c4576dcb109486726e2c4469123ac7b8a898a15a5190d1b22cc49033a3e3dc731b70ae31415d370e6484568b30ce27adba365248194312a1f42a88d0a62cc9991f2ae19c6285f06288d4dc3990315c9303989329228c4687d4a48f8c520c286525294342442c484b6e49c5490d3dc344749091ee2a2628732422b4338928e86884995a15a548c51713a42543149310e1dc83162444608d919424c849211222c4069b6e49a5211a3988724e44c2352115714c266948ce2ae239121dc1dd37146126418b339408d1ec6294301d8f65886c91121249aa659c359270b134c3dc270d313c56883111434988568710f2514b389709309c9386b14a0ec24cd91069484983952934c988951d64c80aaa98410d60ec868ad24c3d8833041b24889714a6ac938c51063dc2d86b1dcd7)
(k 9 27 0xc1162212a28849ee40c9f8c524217c3c87d1cc264a50909ae8886b90e344d31061d6a385888495a9b8528d346c424428891a22946507a8eb194439521528683941f4892a4194631de1265882645882b0720c67b9ae1548f87d14a398589210da848931325248928a2141ae1ccad10a264c110215a549111a2434528950fa698474a92221f4748c14cc5848e88ea12628608699124cc4087d18a15a5493528e444748d119c2a623e84884a36254548810fa6990d14a1a6629111a2488588c51963a42a5090ce7592e2121961cc7b98a40c9f93328a4d425ce515a46c9388d0e23045488321a508499b20e6164614b786b28e2a49b8a52b44280ee3eaa20992129ba3e2a4910a1084a3e4884915249d3d03992672856a660f510e5689094a1542f9412922643e8408a1183634aa93d1692c44c947244164568912a4729ee0e22a4689b2121244a88eb28644c819471214a4c50d918a86854906518394971823d4475090d32b43388314a21262885109364b3)))
(br 73
(br 64
(k 9 30 0x488689110ba364949131d2304971ee1453bc468850e2518cb0a321c0ee30513122424a2848966214199762aa23a5193207d2cc7588509e27e518bb51c28ce50a30eb2eca10eb2123047288711a0dc830a1091364428711823d4728ce10928c308eb162304468388ee11a658468ef224749351322ccad0d9033855544188431764a4588e90da18a6c966162225210bb284438cb0c21cc424e508d3043884890a2f82a8928ad1960cc298651424dc2f8439d23044297653c154f501e90e518658bb3dc214e50e925c4244192210633952152244a38c512a1f42c8bb1ca214329111a21ee568a334c2b46d424a095d2923a4a395111d4c46080e9464348d9110264840e615cb5885292444aa91b4a4a38370bc394550a917c339330ad3d44693518a2222c844906364a704242d8e60ae6984114e21cad2ba1a67285512e0f5304b129211a3c81790a162929130b13bc34d1126a2a2524910f714e4c8469352841e4c50a718244c92889a6a4444c8c50e253cd9089434d7)
(br 50
(k 8 31 0xb88125544c284f26e1e867474988834a42e89494e2ec2ece92a4544819752ba4fc1a85d21a24a90941132578468e92b43e87310e1063a45394122625c4c9470e621c3e90a5842ec2154534488825c518673bc688518f734c184698a51665d8469d23142a8a88339761b4a38cb1461dc544eb22623a529312a43bc368830ee344438a51d656a120c54243144691d1760d49294110a104868f72620ec9a8550e2578ad35c21c578e228c1785f1ea344598a72621dc4a88d0fa25c54d2511d224a48a91769091b06a0be4c88ea8e3a42c8ad2c4079314bb1624444c8971092522525287728a2543c86316227e4347b94b28a2ec8991a494d710a176164b307728c19c398790aa1dc438a31c4549b20893a43a4579321e43dc712da15e2a83090e4c406a949312c44d51b0fa2522c4d70ad484e5)
(br 43
(k 9 27 0xe21624fc728bb142294488ad23e4ccd38578cb55c314488eea99030713dc364578c7a1229e889031d24683dcbb16231818d530af314a710910915a19c99976394ef0631de15a578d925c4246c9461761213048903ba4244cd905d9b22a9311a247c5148f9325244851d05d92235d110d924235c8e98a2967487b9de091314474b319628454c5997629c2cc6716d2b4818ef14b35c5c46c9790c2134608d131a4c49e8ad28a44c908bb5f4365430d917632c538d715a5f49e8c60c5444444bb2262247a888a7a29c7b8d128647c56aa2206524a094526250c5691d23ea3a129b82bc8d2349b8951624d44d5131d61cc4389705e0f4234bb0b151c418990bb2b5510ad1764257d07491a6589a8b32844242253703a32c4183b9762a2a3987142628438af29c2cc588910872ec528a718d1b11b05f0d635d090b1444cb857aae51c35c871513445188334c53c2bcd717d44c528a124a1769891d4341c46b89f91d182424a382f0ce394538f20f4428389462ec2f8529060cc508970ad14724a9f84b8af2244758515327e9e85394746c68865a9e11f304688a713f2854506c9aeaf8a38a13d451c4f05f15e29c428f512e28d11234484a29090be21c7583307a20c9989914a284538a31dc1e42a8e52cc0f26c8a1a8e2ec2a91d1d22c4c50a511f2bc6b85da222425881ccad30461d7b34c21c508ad1761cc698a294a44c6b8eb3bd29)
(k 9 34 0x2bd1d31e6ccbe9470ba0bc9b9730af2b4198e51762443d8f714a1dc6595208c2bd350d91ee4742c8331ca0bca38cb0ee388628569731226143d95215e3895b0662cc2a5af44c26e388578ad1963044c95251c88909166614f50a99762263b9371226bc598b994e318a108315a1643e89107121c25c5505e51c7286c86e18c50877166a785683d9223941f4a516231e8e831b661b4d30a795e4445d4628a944c948a70c14742ce8e8912825141e9712fa3143dc9987711a314bb2224945093f2b63652128e2b698a1a17128a494539652bc9891d19c4a48893103e2643152114a6b8eb27614a1ca6993510914e3d4ab8a527e46c198510ce214998eb21a44c9a9323142a8710b11e4aa8144ad0ce29cc10a5053a124b9d216251829ce511a28ca105693d2361dc28879424424891321c4424c526230486933142488aa8c54441dcd90a11122c42848d15a214a182b47719c6981d69ba12778284c5a127b83b8b128cbb02343949717c8910e55c9b8551ea076568bb1b24d43e85d98a29caf1092ae364568b123a4c4758e507a8e23dc4dcad98a18ac983cae6908628ee4d44748891a176a28608b134c284889de15331456a2605daa6484ad99d1ee8494126a13258858ad252492a7e1b254c4fc15e388c52c4698ad1425f5210d95ac468ef11d08d424a78ad1212846d0a11de758a98770c63bd450a2a1289a5215e3650d35c73))))
(br 67
(k 9 24 0x1422a4748d106521a474a30a347c28c28d092b40c64c48e975072574be91f28e244a3236444b10f719c15a589ca15a3585490d22434c2348315523a628699ca28c6dc519ee1ee5687ba6a2c4af0394a30f64c820c1b40cca32b4810f61649e9520832a45788518450c4192115c4a4909621ca5085488510274894a1a0a33945092115a398748e532c8894e0ce3ac519b20910972c521121444658990a391125cc796b10224465a12142a290d06292e6c88535c124485671d62cec98d30fa146728d70c50654d4588ad040912549470a728c51c549a60ca52b3621a2c221a1214a486952b395119d314484a8ad20834857d0a71949aa8621a1981391a0d15144fd290a94348e9a62ce10669a360a28be47c468ca544a311b13f4a5935ac424524411092b4728424529129085692212a5889a91a444254489a21226990d143102548a18e91221125491b23e418408791524a48694631828c549852ceb99111351f4a88030463148d88d06c95b27a16ca89110ec848e620c948eb1dc18cc51d644c39912204368e5109244658350921549888992523a424e907330a8886c91a344312444951ee4a46891d2621f4728cb2c44284d4b11d2344ad05686324a2142e90243422449162212a18a8a262341993d2a42a42122fb3e35cd354cbb)
(k 9 29 0x3e84c9112ba434c52624a4a9871090881314a90a3242688629963a424a698a320c6083e8d1364364d703bc5292e09cc52665149387111a779132e21f45294511a17c8693324e1c4611523048f8b09961ac819420d327a2a4c514732c2951d0d63447aace1222780d23a4952523449714232cb10688b1212518424a33142991b0b154c898e918208128cd915214a6585d091146418ee19628ce50508b4a12628eb1b23388904691d1092a458a061529991126a14a418238a949c4848491d3d46c8588d90b619c4488535c1a4a993b1ca4742f92115209c999113042a4588a10be23a7a935222434a30a98ba242889552d64d47a8a326640c52851a3a3994e2fa112344849ee4a44c89a9b22c440ca708920c26a389ae26a698548911126291d0418914849b8730ae4f4b08991ae1069485488d922848849ca3a49886c9a229ca511a13215c20c898d326a6444b8a746c518245534dc224418ce1944850d0c54cc2e2488c140c39a225784449126a59c938811d23642ce6c9272ba28c9b88d28a484988c11a23a5550911b24a92908114a18a848951824a415c993dc5088514e14e7286c8e517449c33648a121c4699252c24f4c296f1111f4948d11d21b4468a112728c2451d10a1b260893a621ee7a81f4a7395470f524e4a48d8a70a23948987d1b2588508c11ca47c2b89120cb3))))
(br 157
(br 99
(k 7 23 0x12208e51cc511e266539650a31cc9084c4a92a25241eca310a54c48854a422ca6098f1160e416953d092424cc939450c51cca54742123e9ca0e554cb994722258c0f64c8e5294898a332c1ec07b28d0926a4cc8893f314338e928a4c494913182484728de28424a18c8999105e544839653646087111a264758cb23a49c509ae1094746b8e51428a83d5470ca47ca922a35c11cd910e1dc838f65ccb186f122322364a31ca22c898a10e6358ad)
(br 61
(k 9 33 0x22a2942cd090861d6998999de21c4244a4a934c8189989290215e8a8c126224c778629a61ee23c7313328a18a84937147454b307a9669391305712622a3ac999272bc305611ee1666c82b92e1ee698524d9514514a5103145364a30b12a422aba9591024c4598d911a4d4bf9572c241cd15549124218529e9497520ed991f2aa282749772ca4f4a49030a74c4439521ccb08b084094a494748778a9224504c50a224e9094923e848848892443dd5122a1210f44a8e92c4514515912424cc3893115c24c779511226884088d1a660834ca5116304488688930ae5795122a2cc4b85294e1ac5891e13713753d2125241c215490b3a1277925149584585851093a41ea9086f3043bcb0945152315030d32523449090ed085493728a23c3986314e2ccab9692ea1627496d2621c460818adb8ee26e599734843dcaf88712a344c395728a69927069a122127b8a724e2ce599133bc23c5392126253caa853ac231468c812ce81ad62125444256128a344818c12626144c4e9196a3a3a18a2443896312e164778af0d22249386322634cb48484af11e2345089510e1023bc938632c644c438a14a458434843a224b84794922248962214206498971031033bc8f0792049383699622c4a8779421de539822520c10af34cb12fa49c9a86948489885194474889320712844494a23a48545103135454a29511ee10214c4786529253d211292344487115f44c939b26b84c8c12d64d48a95728e504224a914235c4b8a316628a4f4b59032ae27a28d3710351c8a92129c49d070812a64dc90ac20a94dc7486b90221c899472c4514579134cc4849e889152524f716127a988a2969266484126468d71de608a29d228c2c228cb11c431a939694f45847ba6a1ae484d314526628ca94a4e5)
(br 67
(k 9 30 0x5894129244c9289392526229c8f0c69ee9094644474853ab22129e9650961843587d1d635c4b889091364484c50ce147424102589592ce365212264c410284aca498146588c523a909961ee51ce508508f9262b47295214e5886292e1262649293512e112529960ad32ca101cc8b11e659a213132d630a9554474e922214212e589ae11e2644287111a6c89154c1ee0e6848e50732b553146444488d91d634c3395e15a10929c3448d474898448e21d27287b8e549c3a5350d14841dc409221211d28f94722a424779420d251ca908e8569268493522a49c898af0cb3a43391e21269823ca33644f4d75142bc54d1d18d18a658a9aaa56c22c8515244c4488f2fe0e22b46584c90a08f29ca92b64984248b26a2145091315e174b588f2225fc210d11522c857ac61522246592e286a3823a5495a1266885930a51c9a9130c258c18d26a9087a1f42c8a92c42a549121314aa95d28c1b4908ce30e2c459d4734c51ca99352ba1dc77842a4e41c9f95b3ac2241a6908f2264d70a30932bc3e854a121626992109335c9385891632c749ca14e23c518af36529)
(br 43
(k 9 31 0x12914e2ccc889ba9e28c3accb0e61d256a523642797f0ce40c9a8a116628cab869a7e4cc8f87315a122a28d11d24242c494a42468d180432c4d71423d52915a3a4ab93312a47c6894521211aa4b3640c988a551c15e514819ae28c5291e0af1c43b8d313244c928ad1223a46c8494a49ae24456921235ad1093bc35c6998235c538a530a494ae9292242c9310d71224c4b1222264599091a23a46c9550d75244dcaa95d50c1a66b8a72262349992540c1a66b8aa1ae628a29093bd4102423c9a12d651c9e962504d72aa24234d111de24a9a8d11323a415e908c116650c518a510a554929414a439890a62162569070ad24284858a265156108a88d28a41cb68609a66b8ad0d944c8f8c51de425650ad057a4244c929491324c4428224af20e494ad1ea424398910d728452abe0f435c6307116410a4694e18d2aa9b9660d94d44b9332b25244290911a2cc8a91f1d273c5518d1295449295527a4cc8a91f18d3dcab9a614f196294488a11324dcd70b244c4b9072ae3a4e791f21218c8a98a0a70d72c4508d1212909130b23649a931122454aa8aaa4a242ab90750c514255092ae494ef54c2346b96d0f244c2a9570fa3bc234a714a2cc518848ef264484a126a2527488f9211461c49894119426444d292c4838a78949ee51cab9071ae8a847d4722a699ca2de234484d115e0e45984248d40c2b56d13228a5283b9a62124845502ccc1252908e21226288498523e5049493326226ea49de242304c28e51a25e469860a523bcb114928a7485850954c394489070b095e164a394912225c2447294633a598a72343dca98e20ad304d31871a62bc3d0a9a12628a98ad254252848b33bc54c30469a425244c8ef35c29c398c52662c450d210b14c4304d114f6250363d1d)
(k 9 25 0x15e294538f718215330412e3dd534249088d0a0a122bc891d208d4555714e568a986f244182234748972b4228af14e9b83c837a1212e698659ee19c42489067132578a992921234cc10c79de3146094e18a74a3a1320d142460a3a1a23042a8792924c4579a64d40fa849610da164658a314e5247a8e92341f4688a551c0de9491535c50860a220d7304538a50d1424598698a52b49a91114290835c264710aa578a716615ed386f1461ee35cd31093bd410a99ae4d4d903888395e29c484f52928e8ad1d2364898c6a1223a153474a72264dc7b8d914415a5791a284a923c0aa15e609494749f8f51d62d25249f9351b4ae85688f15e1f4a4a420aa2bca928e0f232c779ae36472851922588a08899521c47593524a29628214550499424998629293a450494a921a62a5034744254711d1e4ae83996b474569291521549aa8a1e4998711d21f4474eb0ad44d51054d092b48e9032ae4cd31023a5795a14a5146724a174514891ea54a422de4a4b085312a54ca49251d207a4c8ad0b2588474a726655c29c84a523dc252579624c4a387d20e484e5145069a1241c9a9332822c43194711a214ad34488825c4ca520f25788d11623c4294535c0334845888910a51cd70d7494d91941ca468399a62a4628b30b38f720e55c778c5474898eb0f50fa2543885354c0f48f0d1152aa8549a62a65088496608f00cb106096223c2987110a3bc508992261dcd707714e3acad63c29c7483398211a6c8b115223c3b8549ea12119c999491a24443c84f1322a4d30f528c2b4730d744c23a568ef15236475a121ae3e8398838fa2c4e557c1a63b91124a47c8391518a0ee599371ae13c6c85f0b325c9104b8e511234c658a323e1f4b1075a5240c8487d26e344748714744744f13f212365651ea1525686c846a123384753711d234911351de19cb088e94ea286b91523a1f48f51c81)))))
(br 163
(br 67
(k 9 31 0x4745f22a2523a4a0ab65c56b17f5444596729e52434693a621629a85890934c4d5571095d458d2512654c4a455c8e9521468487b176bf9632aea2851942314389150bb344588469b22124894f26a12215284a620bb514478ef2941292a4aaaa62c44b8913d46583497f28222cab9732ea49465a4e2ae27e1de98a8a4d4488f540c33614c5d15a176b2862a9e1465080da622ca358419ea4546598e8f89891d0a349c92a86129424aa93f27a55c3d8f51d62c46b891127474499712ce54c9a8ac840d09252a18bb4c4a48e918e49449c5d86712625c6b8a714a6c831d273945aca59631423a484a8ab085186298e344448cb0c52ec589611ae34c31d351093d475a2215149c688cb18e2544b91d1522846b8a526224ca99492824450d0d923a252a1820c3646335c448ad1ea53c75aa614e57429cd95242a43586d282214990319b24787108524414a6c98e1162984492e2843645d88923e25cae94f1ea2848aa2205b2a44b8a52ba53c729450e22846c91124c364a291f40c4448e92724a244d30bb18e18c23eb1a922b4538e51264fc1ec50cbb08166c5085085b29e3144895225c2a4c706e18e758628a629e49aa61694f50314349c244549a684847456a2a214cb092a124fc2a54526a0a75ed270933ac4b94f19639429884a0674a360d714a948672962b45153f10a224ae86c9d22845490d14b2824452516128a43492a3a244514d111d47c2a4f50a539507)
(k 9 28 0xa9514a52c22043c95724a544568f71422c4688c10da2cc889090528c121215c5f26a234bb22a29e6c84343d88d2cc2f82cd1d23e4942ccc114a4446285994f0ba4fca191f424424d91ea2245703e0a78b10ba779661e4838f507925c5695f26a22224a849311322c44195f09ecf9430d6364548c5204379222521942041944092ea785724a13c4786f22a3045891134c23c6c91122a47c5d8ad2120d61c43c8ae1de3785d8ca0f7474988972fa5943d88d162574509252a24446c90922a13d9f1025187a88910a04b2958b15a434a708e8ef18a364a190717c6588f10925c514d310d176244a3068946b284484b29c06a849251062848a8d92222eca291a0be23aa79ea08f1768a8e92ba364b11f4444224285091b4729691092645748a98222a8389b9222621a64798b2925f55711d5146c8a993f13f574aba4a14e869ae18a46c848428651462cc928a791b424488ad20646828c8d3a41469491b2ca5050d0e9474988c10b30ce244628d91c41c43283291a424451333bc1948e8ad112264748d91221bcb11091374a43644289146c56883962236888b09531ea53cc78911762cc56aa22369f8488a79b2998a31335cc365031154c446c2b48d14640ce912505f2ccc1067146294568851ae388889333bc57060825a365acaa93527a5382fa0e2942353f08b1bc424a2a6e0be474bb1075cc474ad12228c4c5032a4eb))
(br 43
(k 9 29 0xab91e25459915262474318468be23a658d91329b87111d314252364ad93f1ee4ccb68f52621c537294514d311d0d32951f060a3a514c38d31eaaa8529ca0e517d03137182254628711370b618f305330da21290837a8626672a3a08955c4ba8a0f74750313761c474f50475372621b4ef11a4d42a8d30e24cc154f51b2514910389ee4d45da36578848a289fa124a4609312c2484e523650c9a86318a3d4a70369352428f9432362364885917634c871372662450715523a266538b32be3d48303b9de0af3bc7306e2343bc3992215e9884dcaf1c4234699ea4d43bd4308d14e8d88708d18c34d072b44742f8630913149a857b1e266d394313312ecb84595a0af4748f1451dc3bc871150913dd7d0f71827289bb0e26a314cb0910ef2b4a10a120c3d50753c314568e92525544184ba3a3945d8871964c43953509b92e3183193551426e4888e966494418e215e434ef13711a3b84887495a2ec729030e5425571292a265cab9252366ca260cb28aab8bb0ee61c599550710a64cc779312a2296c395b077166848991094744a8488b21767485d99611a60a6e14555c304bb5bc44c99a9e1b23146086c909162488992229f8608af2b432c8704291a1546083d26a5146294e2be26e48a0623a25d1b02f962839d613d1d60ec4945da7e18c284589de3948194544c1b29294e2d28e9211290c5252212c9a4218a9284d5212526c8528ad1624d4909d6222604d39354f46fd872ca24a75cc189940c4950d2264744c54b4dc2429b8b11b24248e9ee26257c778e52de5a4a191d28aa78589a611123a394ae94b21a494d341cd7)
(br 175
(k 9 30 0x4dc539450f50a523a439092268d93310636448945162398ad03e1f42985d11b21c778c50872ca4cca90b101c2363b9ee0e652976176424909450bb4fc1889902e32c7b97f10e5a472b160e63dd4f0a73ac29e399a626a3dd1d26a2b45d82f0a70c24188eb5e3ad1b14f14cc39570714dc474c527e3bc61d131a6234af0d310e424988a110662c7594f29626a5785303b44c9b93f14e2a43708ea6e48403b4a49a87b2fe0bc1b8550e2b388d2828d9311d655c998d30ee14c9f8de13d26e5149a87ba423a4628d926655c3b40c21d071661291828e9ee3649293f2864d4778c522623a4395e0bc4a8830d91dc3dcd320e16421ccb14223a53853d334c421c539d612239a1a0424378a2174730730de3088306e1822987b93f2062a8a29de578a5109284438399351ca3dc9288529626e8499626a698398c12122141b88d29c4247720e6b88491d0a929c69811290945474474a72fe0f2178b11a25782a47715e5d82b4af20c2a4e504b41c4a44c9d644c7486885d9623a44a4eb1ee29c3a50721c4dc9f8e525241c899ae0a7425110551ae2340fd371321c47b97f10a2cc5490320e4ccd919415a23a4dca929c3b87d06e26e6b8449b214e4189a9ca40c29d330419ea6089111b1334746b8332ec42420c8726635cd308712235ca285d0e21ec4289915208d2ecad1d6898494c58ee599020a73668e8578ad1352227a8a51b34746ca6e23aa5856a8623a2fa9ba2634c13d1b1511b2c3834d8723a4383b94215e242a897d3940f22a43895e62ca191529e364658d32262ec830c9a423d4a293124a47472857a12132778d335c35d030a91b22849b91b41c8f)
(br 55
(k 9 30 0x4186897659c8f95720c2241b97618c628ef0ec10e8e8e605329477083254234591070874744a8c12123dcd30af264176399620a54342f08e9124b828a838764cc9f8398be1dc3d53722a25c0ec9b9692ae3144a9152a240c9991f475b70f50a506d1cc41a3a658628bb1292662ecaaa1a206438548ee20c83834c8e9511761d8772124fc46a3644d8d04cc9485a36465a1a294418469762c57f10d28434c4850d26e4c48487b9522c42ec730772842a4369960731a234c1d95e15e928cb1622868d8609d22a51d5c467c999132361d27788d10e2a4388531061dc8382a4f71a221cac8991d2424a093124a4d48997f23e4fcab93711a14caf2b41124248993127e1f4998e672814d371371cc8191b20e25ceb08993126a818398b124a40c88931073484298f512118c5283195a1c5371a6212779690735bc44d4520e6b82ed0d2cc3dc1c51d1de4541789915a34c428e50ad424cb839aae4c43945694a20c3b88d90e3168385d9ae2ae35d130b13645991e212162514514e90f74241b4d113f4ccaf0ad2948883ea62152264a28593d4162399961623b85788e8bb1b5130550da1de5690e11d4dc899030e25149f91b20e444588ef3ac234d91092422246982aa863bc429071ca6b84b8e52cc65)
(br 67
(k 7 22 0x204389b214c6586d2123444c8660812ec294d7314428970c63bc5080f4332b406d0f2578611768d8aaa1a2045095215a1c46b8732442ec6b9a60af1c4328ef04a424508810da454908911a6728889251ea3ac8a8af22629c568899ca14e8f8cb098a3e5d8548c51a62b472a365888d9071222d28a8819a212277848a8a2943955913d3a462874a4a24a2869e8c5424698b38cb8f728a2546b97510a244ac9491a240c9897922aa79574851d)
(k 9 29 0x1311ea15a1995523603d47347cad3dc3d54f08341c6c8aa92214e7585447ba660a71a63bd33102ab8578548c50e28392519634cc3a3609746d4f1d613325c29d0317c41d1f47446cbb12514340c2bcd935c11e57a2620e3649f91f2261a63149a819a361661b8ef1424888d8f52260cd2906990d244770e608b1dc4b8b32b44244090d32c294650f732e4fcab8ef21a294578aba264cc199762264a434d1b1de47c999073942b69b931137494d709295e35c6295521a46ca71091323948e93347cf732e61cb795704652c8188f9962cc25c8e95e1353dd4311d41c4745ac9a8763dccf8cb0b24248f8e530e13c5da361312bc318ef1668988393f2ae7585691d4dc434a705892e40c578f726a434a28399763643b90714e6b854851541133484929c526226489a3a1326b81c4791521f42c91315a4c4b126a14e2c4549ca23a44c42857976689110909ae12e9b933364650911b21ee5d87498a0974dcd705f1c43dcef0ef26425d070bb2a4698398612b416126220c970866b94e14e2441547313c816fc36432832c538eb20455d031554cc57a420d741c988656a420e40a3e23e848578eb45449435d2943443459c779591d2ab909292584b5884a4a29e9888fa5261c4354312135c83a3a18a1dc6ca2623a35c8492923e0e656c759131de4a5671753dca19760484af65c83845b661ccc38c399634c5d92547453d9f1b24248f8eb27e44d1b07315e29c948d722646ce563c3f)))))))))))
(br 82
(br 133
(br 98
(k 9 30 0x1892de4ec4f98523a53434895504978790c74a44ca024949e935112584508a0aba25222633a13a9a8ae8ca5cc5089b2269392313f4a45752510151c26c69135113504948bb4cc4a53b30e638575290832044e8890b22a49795320248c9f044d2729e4d5412fa5bc979230924a8899ae6c89483649f27a2449d24a24aa991d3a44a4999012a6a482529995257493a1a25213eae97519a5889f8913bc4d4f7022cd90a586150c918a712627cccac26b8c727e28c398102aa97f58426c4598e1c46ba4e17620ca78d70f435c89040a7608308150cab8f72466b8930ba5fc658bb3643993f54c07650ca092714e1dc4986735ccd06b98e4885b54325e4fc518930ba624488a12664d41745358726a525531611c494a020f28e84f88119619624cd719a588a9849252494d307923a35c94a1a11d434a48c4a5249c928d913f31ca9054a4e13e9daea9082843488928e4f49791324e4949f23a5f44c8245532c24744a9de125069274ef2425d44c9a11644843283d13a6c43b93d23a55458d8509793e4499d3322c2928994a4274a90650b5a7a489290dca7a524c08d9554285252c21769083293d1362548993e27a19aa09612428e85088eac226d4707731a65cc487128e4a52331d09)
(br 93
(br 108
(k 8 23 0x1549f82e93f30a4d4838c288fa7e9489aa4a19d2713f61ca4851d632ce124a19522f64094925226c5084a88e1264f9230999369aa7e5cd4500c53f31c9a92312650c89883292b0859c5ad071122ceb0a8a504499332ae9088992112725424e40a5e2265349fa6651ca19491e44849f8c710748c48863a3e2c44856124aba841cb99672922ae1d29f8811225cd432964d452d0130e2ceb18b1a3e51c47d135149291616723e2869094925e1fc5d49313e27e94883b0ea29255bc106484af9432464cd97044a424d88fb0a1e4b99252c2a9814c21c9513e2a64d89f9251dc20527484c39471222462829392123e44cba92531c1cca38a292a49c894242ae5ecc08652ba4d4a092712a5d52129626aa2947226154b184d98e61cd7)
(k 9 31 0xab91f28247414247c9a8495647789f2f24cc918615148689d161202b48a2aba2242d2254418691125655713e48c9295223e395290a0a52a48f70332395274cc5186731c919b327e47ca192f0a90b0a7e808f71ca18497883a52124a1a8a22521014e90a8a4f448a3e0e627aa987728a28a8992327e638a493d27ec0844a521ca4289d42415caf8411de4749990d27e212c08a393f524245692ea34c4049d2521362543b88324e3dc2e9523a531045a3e5887485f152434589261ca50c4594904194348444a02292949751215a4328a292657455cf707b8e5204438932c44049d35c29c48d2712f24e50c9ea02332549470e55242a51d0830a115247490a0252432854a522154509081c9424a42a93d28ecc9454c41467291f23ac38939a629244c8f9432a6225452a4b19692da51caa94d26a0c4288e52b215cb09310e6ba8948109122a49d09d0a7394f702a48115a7285398e1243a92526a48420ca112a24e699491292242a4f7262a0801a408f22545496213d4a42494912a494508b122635d5d0a728615221d2f2c628cc39771433dc899233022429393113d28429cc74240939ca8984728e50d450f226a94880aa648c8f872a7a252428cc8a25d41ca93aba2c6c092523a4241067289d226494b792913ea08a11624c432884a92152224953a4cb))
(k 9 33 0x808699271cc4a533394488a126a52cab85389f23e55ca59272c44cd3f0b119498949020265946588690fe5248481ca6693f282b08d30ce1a4a491254c3e89b10929c4c89112e2848102c4848e624d210b61fc4c8a12de1944d8a322c2c4951613bc266658a313e26c0f712438a5210e8f869126284ab87b8d354c28c6108933428ccb2c432c4a4a315c2b4650ce162524509591122647f0949ca51c658652425255d09e9964a43f8a313e26d091292661fc5188113e26c85122688658658d320e4fc8f8e51165243b90110e26d290cb24c4b9752a4204109484a30ca6584b9a61fc248851364c44f93509f10226ca111624477a8a0cb2c4d710724e55ca928e1d45696229272832ca923a3956912a2764d8394458872ba44c9f89b2c55309391d3444aa0219c28c732c228424c7f13225c4289128a424538d71a6478848309420ea2b223e84aa62029489913e4ec8b0cd202658998a49364949d91f10a16cc393f21221ca901a47f0ee998f60fe4c4a39330e64fc9e9490f611668a461232f64587313e4cc3b87d1364ec658c61220ad09915c0d86504e4fc264331272450912740449c32d0118c1749f1cc20e22caeaa61dc3cb660734047b29607318c8093623ed189ab061022849f8992524ec839254cc0ee285091324f46ba465387284f8fe48c9293126a2126894b27e4cc4284c99a13e4d88095208732d291094ed130a90ea3346595929227cae8e527626484946638b486142a431996809732ba4949193b27e09f2a50914141c4396131c4587319a24c5189b12220c2c4d71a62249d1d209524a44c2d84307b26a9394f12e2244d9521cc49814c9f0952c4cb30e18e9087911608f4cc4d8ce01994627cb396f2924ec4494f2a4b092928a1e44e8670b122d3f04fac253cf70d127e3a8639010e624c979230b21d4b08a1242668d721220cd9049ca9404898a30f24949195d0a94a428d210ea1cc4888b1ca2850d)))
(br 145
(br 98
(br 144
(k 8 21 0x81ab64747587b8e60d73dd3b4dc56d1b09da3a3aca7ade5241d45d93b1ae20c77a522763dc308ca25225258448848aae9b87ba7e4ec4ed1d2921228da121091765098e1222cc5191d17649c9493b18e99894a1a10e22c3f88323a35c8499a1422cc5d89f112334810112ada6e284438c72924bd092662045886ba763349ca220f66587b25e4fd0924e13e398a307220441ca72ae0ae4fc9391b20e534ab97626e14e5d9d624e24eaca722aa2ae5d98e0b220c8d99a2e2574a993535253ca48ca18e9d83d88daa64a446d750554fc4fd2f1ee1464f89b95e6b9b21260ca1164ed290fe9c8388c715e4888309f2ec9789ca364744749d89f2aa7b88ea1a204a9)
(k 9 35 0x166ba95924a1c4184a10926648384e93b14226e31d3d26656d1113a264308cd15e55cd89252863ac9391d27628e27c8e93b266a489da0627656d91152488898f29c84fd111d6224938f731a285610794a44e4112206ad96f0e29c859ac247c8ea6e2a49393b28653c4dc9c8a92be50cbc96152419547032985024a184e49b922184758a72ae2c8928e2166b088715249c7b93a166584578eb36221c928a946c27c88847d4914e2549393f0e205e889250ee2c2b788fa064898e27e94846c5329e2bc658a71761dc94942848d89110b33343c98d12a2a44fd292c44a454d754d47788121a06954724eb09a92e61127b8318ee2c2a7892a3e18e94a1241c2a53d09c9529a820ca923e524b0b6213a4090d29aae89c828c3986f24a488992ae49c2bab08eb4d48389a8824cd370c2166284439570f62542cc1cca114c1bc6113f2924e47720e276998b0a4e26a2087d31c1664f44c92f1d23dc5355324427eb88c727c938a227a27a4e49787b2ee3a4b18cd212b889d8a316631c7314d5bd031610f62489b89c96131c84903194524c4a361096243123b8b32c221c4187911a194459b118e5182c8d22124e4164898a62c666ae22e214c2112f2641547b1614d49d0a12c23dc8d98d26a694b890230631c4c87b161205290b314e0c730689a7227c58d0329a22607a9cab21376153b09513935c9daae2a69986ba361a55c54f1294251117120e53c658a31264dc9e8af13a4d49489f2a4d9))
(br 101
(k 9 32 0x26e9084ed2128a214bb89d4a4a389c89d8ad10a08b3644f8811424dcbb166166689874844e91a4341a2469ca1a235c418e513e19c4291f2b22b50313228674868a121034e4509430851625690911247c7106ca4239484899026274869331a213750c6c93e2cc8f88f0f61dcaf04f89da7258c5d8d710e53c7591d15a1c55f05da42334688b32847289d23e6389b85d83b93a3a4cb95716207c1f8b327a2522ec6f04ea6e26e5d88e05d5f06f0ca55c8194313a1ec689b20672ec630afa6e2864fab6176c38a986e1a22be58a8e0a32263ac5dabe4f4c385f28e4991f00929b85f19a4bc4095927699a424a4748995b44e4908af41c51c5d9312721c48e92123e344c7015e9097623d371063447291d0ce11d194c72621762cc3929e26e5dc7b0bb47c4ec8fa0e1294856d0890ca4f84e537083a72589261627489c89c92118e6caaec49525544086526610e81963236494d91214a4515392ae2b43a8aa93922641ca788f1754dc4a4412ae588514419772265c4aa95736440959704126948e22424eca28549021d55b32218e2726c97530e29c9790726e55c9d1811332725d4549372c4a2907322a48898b12720ee549572b6644e90a324209f4e460caa8d72ae2cc514552ea4e494a426c84e47930e664b19752922888d9d21c5610d92644cc60c8d18e0aa588a70b141c748711762b4a12621b227c24d333443649b8871ae4c45399a1b28f84ccd90d946d3d121176176748a139535027c639994a4b69572ea51466a6a25254895161564e0858b221b24c8890c213e509091ca04593e588d930e4249784f95235c4191d15a39426e9995e514364c70439b20ce509769084ccb14c43645d8873a427c569a21a28689a8e92424249d8cd1164c42a490853aba514749314a4729470d93442a50d18d27)
(br 102
(k 7 28 0x12514e4e42b26c8b10d949c729471ee1b2152484938ca1e45088d0d914c38a72598b69ca999732ee47c4e4f711658c939570ce29c4190d28a1d4b0959242988990a74243dc8f8b12b4272588d924243824d210d1262588f713a1468484589d10e10654927364af13908d09d51cb344440c778f735c29c5bca39b228e93853ab63948e853a3e1bc29d212624246b88f1a23bc08128e54c379b2599521c447cad14221cc7)
(br 107
(k 6 28 0xbaa6a444758832864a4d90954842147b13a3dc988b10de09505390224457cc715c5889aa5e234d90814444e87b21c2548911e26e498519ca4348187a95a18e29c4987b2841ec9f0b12bc2be3f935264388ef)
(k 9 32 0x51c2b9662448489f0c21623a93528622410e1dc254eb362584589291429a8408a191633e21c7f2ae56c4f93317760d2109f2c24f4458a108251cb30630ca1165389090e2448f9472662869f8bb96655cf51452bc21c4845386550c3ba1244c3a41dc3fa6e224a39571bc18c488154b33dccc90728e21cab841946214d10bb2be4f89f9d25748d8b12521f43296655c27c9a94e1029784fa7213e3f85d9572bc2cc9c92a176848514bb161204579390aa27d2149c54c9785522626a344b316227c44c588e62bc539260e0a8619cd496110a524ad8870ee284948b19272ccbb0244b3153254339762844c84ccbb24cbaa6a24e5787240c26449890957067194409070911dc194932ec224224810841763295e1765885d9461064f95210221c238624b33dca39072ae3d9b20b1112909091c442458848429cf513d4d444865067284444830571263ac15e2b93e3b84f90244cbb0839769385f27640cd92da08d9762044389f484ba8b12123a42f93b24a5484291e4348d04593e7789d00f6468a29222544290928e49cd9139264a713d1d4b18eb0de14e3f8d109528c5085493b03a8f64e41ec9a94f2261475dd27212489b22be8885488b2de4fc9b94724e688a9854a72378a10c49b24251f0849772e26c8a128e3bc8894e07b11127491234b30365211554d4a70eb1fc4e91329e14c478750ca4c411619a221c44a9091a228c9f0a747428494945018d3f49c49c8d8fe24e9a83195255c2446f17714e329b20c6759132622722be46a224742345491f24e0bc4a8a1424bb08f9b20913644f9520f6bc93d07b4a4689111de274388a111e4398e276224818611452665796d14524cab8810f2244508534b12661e5212b224e4847b8a94c4276598ba166429750a9264849391d21fc4e8bb39447c424f72ae1e4309391d2224538b11092ecad)))))
(br 151
(br 98
(br 55
(k 8 25 0x4f8d327c898eb2023649c8d71761027b87954c484ef2ea1ee84827c73112818470909ee1a6399132ea4e4849360cd194908891364fc4392628c0e2444e910e264308488592de49c3c9460c25d82387b3644d86c90224aa09351132a46b8549354049d07728e2022c2a090923e4449d2cc11f176404598ee2e28880756719c439571134d47b8d716149c9d242578424730ae0e67b92a1ee161484a4a1227ca3890a3a13a808499d22c22a44e9b221275890a7244c484848eb2cc3dd3510940c2c455c5993b26a5bc6ba229e8ab90228e5545c5211d640c9d8319ae25489889a72aea6e0493644fcb330a057a422c4a39011941953f2a454c909a6212398578d923e1dc448a10f63c8ae90227e444445092745ec998d7242444ef04e8f21ae69a929485353f1025c4659032662845e4a924e494a396d29224e909291bd35cae8548d734c484f71214750d)
(br 73
(k 9 26 0xd94ec698731d665cab8a728e474b089534a15c2420ba54a523a44c85d947365090550bb4858d1035d40f46c8371d621c4a93520628cab95e35c4049c9210e6364818a10d915c6b8951e41422ec8e863166848a926abe85d89093327e4f922206668328329030f6222a5aea122d98488d96341ec250518f6d28849471b24e55d0909111943f9031662183d94b15247c7792507b5741cc9c8d723a908a11542a48494d226494b089b2220ca6c8b114226444832a06212779353341ec318770735d4898a124a3c80e8772541e452ca90653646b9394a403119cb31622244f85995257848481985132524209223643e8730329664849c9251e440c339122123d835c8925440c84a7a0f2166489031b23b890a6a20219c8499a1ae2ecef15d371492420a90cb23a2a8ca9c8908ae0764a88fb1a4443985989114f2bcd914215217690a1210152419cb317655429c570e6ba8a5921176284a9aba2723ac90a7e15251c65897076244d58d304a29c4855d0e66684ba262aa51c6c8a12428186695d2ea4853546c2a444c88a7e4a427cd91d21490e23b8eb27e51c339350a9a6e8982b8a65987486cc59424ef02c9221393a46cae2264365351526144da064e8578a91a653453c391464842c9251014742a4790cd26444c57a52152448909111a66b85daba2850d)
(k 9 24 0x2421e49c8e92123bc6c91f0811361cca7088a425d8365532bc5197d0791b29493d0eb1021ee8695209b204399010762d29e9751de28c32a6a21a0610e65da422a4299a31362ae444588d915e4249a91f276518ef1dc28c658af1de4e8868a98cb17628c2850d0794a5212ea21a4e84c9a63a41dd0915e4e56109ba422024e91d21a4a46584b8998ee4f4ad8f710e51c5d869ae64dc488a3101133484899963a43f95221a3dd030ada6e272b79790915a427449049434a39610a335cb69291023a51114213a0c65189715e0b22264ec3ba6e5bca98670a607e5d8d32444a4475490d34844913b2542447307f2425082888315e274489528488493b0890e69089d94113b5dd251215b44a4d71520464444912949c24e92902284424495532922a49a96d1025d8424bb26cd927c49429e44cb34e4938a115e284599114e489880a925349291d434334928a922649d75101088a02b4902146444950d316629ca38d729649c9291d1023dc9f044ccd0cd53d1123e1e49b8eb4d45042a51d26a4ec4098d24a47c889273a4266888a71ee5d4a391d19a8181550d292948669de10229294874a3e504b08a490346c868d719a2855d0a91134d444d031535b429c81a22292c58a4ade1669d8b7a8e1eeb08409d62769288088149c6b8a494f27c44c93911254949b209126e1deaba9246c938818baa225853904896655c75857d4923a819274f49482c8991c42724896103a49c94aba1712526a49e8e2548444ef50451ca14242bc488eb0af1d69b8949b215eca8832ee1621d66caaa3340f2598d920621c4a8a114e8d86c9110ca1c4b093b14227d6d07b92a4a44f9ae0f710634cd720429e94a4e1522bcb69771025bc948d74344dc998f7196364a988123612e28cd70af3345992723e2c29d857a52808308252c2baa5487919a8e8929110f7475094847b)))
(br 93
(k 9 35 0x49c1027291a10249c3dc3dc3c8a2aa646c8493724a125614215414a446c610532747728e0ee93952102b081e4770c21c8ad0ee4a4428510c22042494726e5494327a152204e92ea494ae8950a9424b08a724e2a84684089f1213dca922635c938a70933a4890428e512a51c9e8c62344f90d21c0492a4a49434749287926235c8995d10e49c4e9626587b8549ca21d1f05895244c8f94928a4f42a93113a43446ce503b9451466acb987d12a20c9f86591a899750794845695723e4f4c9949405351211ae4c44288920242486a222424d8188950ee7787f086a262248d94924a57443521222488274b11de24e474889312269489095342412474a8a1494a44e90a2423084fca492113624d290890cb49c7b8ca5bc20d532a41de498e929255c53911152488328549214a44e90e26213e4892a13a15e2a458a5255c8f8399262ae2b9ca0be32cb08a0b2e19c32cb308729290890a3e29c6b91146c0f2214988f71ae194308a732c4d94909f2743a50915a2124891f0872a428e84a22408578909225150d34c50c8d85251b1354fcd080ca5487346c9fa0215cc89612861124085551b15226e379992c22c2408a30932ccab84995e90890a4ea28a491f4a48892503383b96625492ace12c15e9a90e50c4fc8896112a2148111b1cc21c2553549c21c572ae26a9b88da528984992127e5dc408a990e28ac389f9522869493d28e55c2a690a4a0f24fd27077444eb08727e44c1949335c2be49ca18a692a5052115f52448947424366b08a08814844855312a26a205110584eb2fa444b9a4261d6d2de5d4578909434dc124b9a8a4f9b20d92a64f83c89f2222a890a1226e424748910be29d430810b313ea29430c22b5350364552cc3fa260c28689392a0de72839106113364849430be2269a9262a61b24694922255c579d64c424cd709515a7782525152712651c9b8398ce46c6b9b2444ab8f72623bc3090d26ca1)
(br 101
(k 9 32 0x4f828c8127222424c8d19a0934dc6c9312021242f95225424cd324e1020cf8f26b9a6474be8a109f126494a90e613e538d94a41b2276635290d93dc2b4732ea9086123a44c66ac25886992927a848588a926e214849a228e35c3b9351424dc4c9271021a6539ca1712a6689012062642493519a2844fa8a19a0d924c2f8d724e1bcb11063451b09891327a3dc6b9272023653511a4a48d8899252a48f85f274057394699a2284468a725c869523ac9891d1d24949d94b222284258d12e61d2818d32124845194307722412cb11ae1526c87312a49c4046c8518b113a3948691a34428c28c9f50c21d2709734c3986dce51a23d87289740c5703b8379b225c4949d2a43a844c7739425cd104b11c0ee258ae09d1dd0315a2542ce548d1125364508b121a4fa661320f60c2869372a4508d910d34415281a861461cc9507721a3444aa3613b5cc54a4e7b84a4869031b23b8f527a1d4568d708e50c6994e0a94744e9012f612c34c891421d4418a30e540c398ad06caa64a8a704b21d1f2bc334b48b104f9620e42a88d10224e4dce9274848242938f613e3b9092366c846cba91a2366c8de05607c3185b0720bc519371b25485888d952218a3a3e0d9212484588a10fa2047b12a2341e42b19b2bca71210eb274728cd23e23a9983c8de10110cd909d0f24047291a27c8694714e2149300f8be57c434b4879162484549092062aa9285491d05f2351f1ec49c3991f11a494b991b0925ec159090b612124c249523183d8808e6538a33dc3dc4f8a708d12a5886f34cb3)
(br 102
(k 9 35 0x1010e514e14e9087309d34cb11322428491108d9266882749b9032c4849464341dc21a4489d2624447b09221c3c90913211a20c345353dca184e9461cc698225011a64995e206344d9052438a82868a1b120e2329750d23441a93f404224610ba264928491272c46995e4c44382f0771a27b8388c656c1c5472121134e4d91d61fc4083294626ca90b11390a951c778ca4041fd0d0794cc4ccaf16707c51c3b10a2ce19c8093a1624c4688989260ce13a5dc428a31dd010b149c398a710128e444909252760cab68572ee2844285b54726c398a712549cd90792362be9ca6e3d89981dca90b2808a3aee1014ed270ce0fe508239a21745541f8a924a5dc9383aa721742c9b215a26c998e62022a50d1bc0ea2449c9b24048687f2d249c9891d3dc394bd8d31522b5092cc1a68d8b328e3bc3f8378b3194194a30d11669b86308d9a64b85694e2122c4418892422bc2cce51320ca568589a65a43947322215280926146236599021624246c91126a34c4b8a72751f)
(k 9 27 0x14e222398998ce1fc818f50be44ca791b14f2748f85a4a29392448189d3dc2529da4e1ee2c4a913214611a4a4429690f74d4939661464c84f9121842243dc938b146ca903392615cb493f0ea2242a90113e244650a91ee848a38428ce27c8988927649cab9a621227c27cb122226430902688589270b68d9570aa166249a22241949f0951272cc448ae242408498c20fe34d4511f4243c8732722444e8de0a31c43a86108134c46d690ae1248894912a284970a90f713a1ec499a654c20669837146444509250bea395726e23a4b9450ee19c4190114e2148493607f049a6a4893f1372a49489b13e1243282156d23e5245189f222a393b21228227d272cc4b9b209f126474308751293941c45487d092394428549b259844a8610a9384707b10a424a309320c252588892ae699a22343989d14e5785488f8af1524c48995d27e49cab90312a284e529a444ba8651b2438b488f8932522bc9a8d32cc508499323a49c86109f1e4448a710e5688089091d145404f70d14a4508792224e4a48a713a868d7)))))
(br 157
(br 79
(k 9 31 0x1ece51b29093333a5d4a693d226444b13442c53712a40c849390f529c344ad92527a40c7586ca6644c448a920ea98484e51163650115d2723ac458a3102484b69431ca2a44b9371b240488ade26229c949132742144e92751436454903272244a28850aa1e43390924a29c4e93724c0571265d4a69629093114221c7793d26641c8892710a4244889489334c9c90328a274af0698792c4839251d24e4448a72b409d09ca2228451a525b4698e92ea4c4899629a8d9129484484a712a252568938a739428d370519ca25290a12202484c189328e29d450d91a609bade948b12bc5689b9072224745492668860c9d13724e548a72262548f0a30908f2938205352924449d212394688a11271b24285749d10a388af08f13a808ae8d924c2748d2cccb09998d0ca60c9894f2e656d2120e0e6928e52c64f443839a1249c1cca123a1b2818751a244c518ad31c4a449cd915e5bca394514e206244c720e44c8e8851ca2b4d705525234cae8d93dc27261d212de2cc779032a65d4a69552924f434848a4a5f48e8b48e92042047311d4dc4ccc712944cb08998931ae5085084f52516428d290c72a42a51d11d25418ed09753022a4a08730ca695490a118e898489251ee225214244946b8a723a3dc449270894dc3494727a41c4dc2729095d33a4944390727a9495244cb1059272224ca87d0525e4348e92124f4a3884a5244d1109d26e24294a02166524ae8a712a6145093713742425c505374843989b09b31c0e693a7a0c61ccf70a4a7a4850309b15d584a38912220a64e890b0a3dc4453d2029a84d92906931d330888512123e89518e26c9e88728e40421c3d9832845488913f30e4089d1223a54f13f04b49507364c5)
(br 73
(k 9 26 0x1334740d31ccb11367294720e55c4289110128e26c568854dc849453442bc15d3324a1dc4d939142444808a90af07329cb11452cc40c599094dc1669ba8e15a4dc57ac215a474b09391364d49290911d34cf73341dc394668a9122689450e528a9a8569a61f44a946166202488eb1464a49d0a907319c7b93713a4d44891120e4242452528e254949b20954dc728908a10ad0be0dc838711464cc6c96215a9b8748ee5747311d202a485686990a394a495d19a1a61a6ac87b0ea0e44691d11252447d0922215a948851cc6c9a21090ee2649c9352b43c8ca0ca11a9496614647823cf72122143c88b10919c6994512e394a9077033a6a0dca298926247c848e52cc9d32c19a5889d1012bcd703d0574048391324a47cc697f21251c9995506c8b14e4809661124884a56728e3bc80859a264e894882404a49472ae4fc9e9351424944889922c3b89d11a252589072266b846855d3956cce91323e4cc8489d0d25fcaa8e620235c4853925415e9093926628e4ea062521ae9098712a40d1d0a789cb0a3bc9e93f1324252923e55c4e858a8e4941b90710e23eaa8912a4c5)
(br 67
(k 8 25 0x12a4583dcaf3949f8908ca30a8195e49cb094320618c4689123a6884e4cb11ead94708b2040f714e579964fc2d9131b294818ccb0b11122548d08b29c3890311e568364809964b840cd13bc32c32cb12523bceb1ae1ae4d8658d10b119a728af0751622449f8589027b8489b21626b90328c3646593a19a54851cd11222542c4a91323a49e90911e514d30698813bc1290c6659166ac4d84094e162699091121ae7783b8a715e26c1692a2a68fa4219abe8a313a2a65498a1b20ca58436511102252a089ca42136c9854a3a6288faa618a47d13091284365031a22b4c7)
(k 9 33 0x1ccf70445351b3484a48571ca99832c8d1ccaf0cd0ac11a4588e0468ae578548ce25423a261b219a23a589a21964688112a4b82c47712a518728952429384e48f1123ac999270cb1d4468530f22447289718c345030892421a43387328a1272c494a3a7782a4970890e52bca388112a6589111e334519a60389ca49c61d671a625c3a94724a18ccb102444778911164e85486326c48449ccd18540c848ef1b25384e89b93327226a4954724e58854a525141cca727a1628f85394736447c889090e549c908538b227261c6c91323e2749396223eb684ccb147449c751094dccb1093bc474478e50ea17ca78af28a13a8f95334c504484d9102264888a1122242335010cb081485611363bc6993723a3396624249c6589b14e206458ef1a6254d709d24a27216449d4106311a489b228e988a794747c4d4365111de334989091d429c99a422a66b83b9ca2426889ca3a6385648e95715e26c9e93313aa99632aa4044852528e28c59856c6b9754856156cc196f12a524338d730a29c4d933316584518b323a1dca39014e40ba92afa102484a91de13a204888a33a4838908a39013651f0ef13a4e4548a314224a8192128e84840d531ae4cd1308108b1ae27a8e8e954cbe86ba0258c8394710124251d1f1944744e8ef49c5240c66ba423ac928a126a444424e91de44c2045552540d3714926a1522b629c4ba7240488a42116264808ee2ba4088e9de23a4850909c8ce3bc9d0791b26ba52023922849331351d48393930e1b29291113313a50440a5212207a5489547481819d3911122c539330aa47cb08711026ac84a420ca26c539472522043b86927a3ac3889924e474d731cc5))))
(br 79
(br 175
(br 98
(k 8 24 0xc093721a6249293d1362528393f12944c614a7907136ce87f2a431ea091208910290ae6173266548571361cc9f9250a944c9313f3a44a42a53727e44c4987f0ae584399731d258890a92099ab29094215e2928ea061492061a49135c27e494a4a42888b08908328a3154285290512a493a6e0e24e84e9372c2484939221250ca11294a6e88851d3723a748818ef44d090a3193125274248a12022053f2e60f6638908831cc29e9b94b18e4a4274834d449c9aa8e26e49493137081484b31211522444e8812fa4f43d88316652cb998f54c4e494a922f256c4e9632724f4948e92da1ec418b32e6244a3881296888495371022844187315ea18c18c724a5a4a594727e818909274ccd9)
(br 107
(k 6 29 0x29e2bc3d8830ee52c939b251c31d291de26c389311272842c5112024fc3f89095a41c8691d226214234891ee39469891)
(k 9 38 0xa9029a4aa986ca664441cca120226620e399292224c4a286ca120c6c186caa6222a49760d9254548711162747b87b11e2c4a30952bc52c931061354dc4a94b082524a289b252598849ca3bc3ac234730fe20447a667a96128a24e3b89996261c728651162e68390908718e518998a620c4fc9996618e8894912653c57829cd91292b664c364a314e1b2998651225d86c9454045d4b31629b8891ee90851a1a15240483a3a266524214524b11124043d44394b27e234808c4a4e6c94d0850d92c48f20e2a424c6548423c809220d25cd0d121444639093441e4498b32b424e424539212ec8894934c2ec1ea0118fa6ca523bc2984712229c2b88712963ca98652e65d8d58d34cc2ed010d92bc344f74844e842537494868ad50c49cb98e90ce5bcad97726e424808f522289903051833a4236489a6e0ca1b233854a6e1ec2043b8d9274194890ea2b426a3b9621522748892121a3ac19c59c772bd410891674d4434274b12a4508e299892892a6e514909092a652cad8eb5bc2344e8b3116434388b115a4981dd3340c3644d47289d08d14644c688892bc568e916240d370af52c848eb15cc38a48a921a40c9aa8e11226e15c3895b30e5dcb38a12c49e9010ce1ea28cbb13324c41a860e24844690e09d1b29a9091162b4a707590d242474728d14cca799b2e654c3d88b2c61522988721240cc714518e36488935296404439031d64846308990d24a1d44e91116224c2ba66424b79872b651c819a61ca28ea28a9a428383a8b093920e948d92120f62661625990266c4a4d32e64052101ed5b1334dd2128a20c3a947166328588d9a666889091333634c64ca311620cb08b315c34c5386711647844d291624e46c95d0d94948493a14e8681ec5486658c2998e1b251c484b30a93946890d18e44c6349ccb)))
(k 9 36 0x1ea5b462c4d89d494d92e6194ada7e5d9671524044f494a126396f12621c578eb28a2f68e86ca9e2b44189b9664344dc56909152688a783d4d923a9b8b32964c4438a70f23ac9289113a4e4b10c71768980e64598e2bc4189b15a8384fc8e8651d229c3c89113a4c49e96f2d2574929623aca2939212a182542a5332b63949e89d1214e5372d21264b899ac661c274c714e21c31ceb0d95dc5b56f0909522344a4af41c2729b93552c26e54a6243433a365371d6475250d918c4dd131135144a50911350ccb12513353c6c89b21a4744993f28681804d8c66387f29c58a6e2bc8994335c6046c99d20e4f44196f2d258c9c94b28a40c868d723a28a999ee1a27782e66389744c6c8d724252c53c18d291222729e8bb1623a4398928d914f2841648883107a1ed290ca0ca4a4891973a45e4952928486b92110252c779491623a49ea6a129424a91090cba4a8888127486854a269b86b9252868389291312e59c31d2929250477ade25227a848e92e65bc8198d4743648ea020d94dcf70549291b23dcaf10231c4e94d2224f44d90124a9998a28a23ab68e92c22747a9390a94d4ae8a109aa7288899a863dc9f89495d4944943d535106524d288d29e344b694336414e63a123bc6b8146849294dc6b8b19de254ae9431622045490d2d23dc9a93f3142f62c5251d24dc569431ca4d47a8a2a3a345071692ba4242748488f13f5049494329e404d91de394a286c94335c4cc849ea3a4588d108518a3a51d49c4c50351c32ca3859a3a133474c50e534484884a4e272425111d244cd3))
(br 163
(k 9 30 0x53c572724fccd2524948d8590ce3bc4a8a913519a6693923e5b49a866a22152948e9212a793f0a90a93358b24a11619a3389611a538ef2cc4d415cb127420666866a3650c9f9573dc12c9706690924a2669491b2cc4949d12a4d8a08b112a27453925222424549a611b274eb20e1a211b24a59952162758a7a3e41c4b8a706890a56858aae1525199602a54f2a659865a6a1627a89fb1626c334a72862351b20e28c0ae758f5494849b227e6b84489a9b20be19c3f9524fc4a8839360fe698ef0ef35cbb09998d0ea2749f8bb2cc8897326249419668a5255c3450320e25c518a71ae8683884e91d0a4a828d957424588a126623a8082cc5f29e88819cb326c9490711f4fc53c8e9de4d423666ada206ac89ca1a11b4e45489d092952869091de40ceb05719a4944dd0912e5644689520641cd912935cc502254547c8e858a0634c2c680a3623e49cd91d24248892511b2a44a8a293929228a35ce52b23ac7a92523a12728a4f4a195309b4d5411263d43e86c9624747289d2a4989092225d8514b099a7790d0d908f91d1a2a98a312907d3646890a3d4a90ca1c4888951962840c628d012b426a8fa06638ae88491119a26cc71424d4448102a993524a2848897312a0c654c65a3e6388312650cd910d41c748b110d236424389712021ec5889d11d2122443898e548d308894624cef31487)
(br 98
(k 8 22 0x2bc8e99ad392e4fc46ca726a23a8f903194475071071bc484572b2053a3659c99a4220e2449f95252c4d8bb1667582b8a92542bd13084a3615e2545719a2028e90e35cab8b691d2122129491f2022ec9a8659ae1ae8188893541c2a513079121244bf8af14f2066b8909760e24a8908eb40415e59909474445130af47c574dc2cc5d850a527781998b4848d9812121fc3891113633469a722064881a97612aa78af22626e47c89a022024251d11f26e2bc9f8bb0aa4cc3c9de3984183b92225c8088717635c8393a27e2364cd0122244ca78a793a27e948929ae1292a4af13334c244898d75750d)
(k 9 32 0x7b84d122404b38728ea2c4b31a626eab88712e4948493914e26234cd10f246c728549ee18ca487716629c485031212844c5254cca191321215723c8e9370ea15e5689110618c3b8a114e2cc3c84ca6224284857857a3654a3e272888598478a712e50ca787322646a0213325c4d5572063bc4394322656c53a1a668474cd1064247291310e4349b04888d2ba598a91ca214ab88713234c2c8971d24249d0729664dc539394f44847a8832021cc3091d2d234c8489b22621c4b89d2723aca287714e948a2875a36274849251251fc1dd132521cc3349b11a50cab88712e0a94e44487d11e4dc4588d2aa1d4538570e64a4af12a40cd90e541c22c8e81dca910e44d9b0a90afa72266549012ccbf84392a2c88e83e1d6098588e213a11e5488512c23690a8626a3988387b8b1404d113915241c899330bc23c830ea08d2141c4cd2b444c4692e2ae1164c52128623ca288310a4d49c879152274d30f743434434c25c8d0c65690710e44cab9ca658778af35c1113656d06b8599b29ba6a26e54909137274a296f10e46c15c9a8f528661c485451350ae438eb0a29b284843a9655c485331111168989d05711d1dcb357c7282f9431ae4245085526a3944e85b1227b84888926e8682526c86f27a44c59a6e1cc4e94510e4c49991b1523953f0398870de424889252524dc429b22a41b90d13a4d8ef1a60589a64248e9ee4d44687f15e44c9b87747cbb))))))))
(br 133
(br 148
(k 8 31 0x1522aa6897622c53851a3e13e628ad23a9395328622aa48b18f727e1460c64d8a127c454454c5096458ad0c225c484a70f23653b11d1ee5443c8d924c9189083c83c8d126a2a90e4cccb04987725e4f44d93b15a474d109f1e4a584d4a94cca989718a3bd1311514913227656969345310992b654ca191f14224c8095d29622c4d9332924fc7793a13b27e27c871262a4a491f13a6989d88e88f15a3a4bf92f21c8f9230d144c4b8a7302728143394a72421ec9e94f12f75cd988b12e41c54c6f24e36477a7634cb592319647cc10c106093e4985f08e5fc4786f0d6c78871361ec3b97d19618450c7311d1fc9a83fa4628410262a923bc29252ca190232c329760a78da41cc13642ec7d4849386c8c12742ec5a48107b3dcb593524649c69877394d7)
(k 9 35 0x22c4f91f26641c518971b251c898a093108e94b20e53445ae655c5a48e88b4ec5187727e48c3e841d6934c5acc514210234c4fa4e13ec482053b52418a41c2766987d524c38ae982474cc9230695e49287110149c2f23ca620fa44902624d706b94312e5acaa8a34bc9f826c9f4ec9198132a22cd94856113f0cb304950c1090ac244c8123e48c304c51313a49f86294e28c999de11327c6c94913635c9d0988d710712149ccb584a489892a404748989de315350cb1825481aecb93b14641cb58c5aaa2452120249c4e9631ee1469f9131214749192511651d612049a9410b24c44ec7914e6244c8a93340a12ec60ac25045489d0474cd2da6e4c09026a4979472ba5549f93322649c8a93d26a5044c9891529d89a89327a4548e9412de698305613a4a491f3942762266c8224870d25045d881262939010a33345689929224249d1d1272265a4a49cab08a93441326889b14d07321c6b85a4d71ca2a4688c512e36435d3b116a1849a822620ad63c548d110e1dc9326c35c5bd3b59c5046c8d31965344397d3025dd07107262d98b789b16735d4f143262b5a420e626d3d12318a9a81269094914948c9a90127a3a4988609a6398d92442245a4d12023646b96b1ee089484e52464c4cd06b926a5809b1323992641d3b1d2314b59230cd55c5d8d94fc23a688d751c3348e83481a56d2aa6048e8d329a2b49309d912668ab9232ec1766b8234d3334770c0a762d28e87920e48ccb08928426a19aaf92335cd913108b3347d131276a48668cb372364a48a717624453c9b2a5210cd1615a51513b3a4810d32764e82b4484891821e44c8d128e4c4b194b196668e927a23c5d9491b248c8ea3e17f4ec4eca49751a66b9673664d435d570bb47d2513d0c10ef20e4d93f1314853b1a24d45d84099a51c91862a92176508d907b8a73346c93d20e524cb4cc1a28a83651521ca09671de52c8e89f1ca25c928d744d53))
(br 145
(br 101
(br 129
(k 8 25 0x4e4538fa03e93e29c60a6e1bc4dc7137a6b82b8909ae9883ad311511f49996f23e29c3054723c2348713708f35c690d91ae668484989d6334688ad292234749020d7444a388d182344988cd0d257d6d03faa28d86b97729e27cb691f14e664a495e14e4e4a90ad27a7a8335312be5b48d899a4223e328a8a2a8e84e49e9d61a46c89ea2227290925088a7a6b8cc8d93347ab2e04c47f35c4696130a5bc438af2ba34490aa205135cd919a2725489093d3d435d1b2da47d8908713a204d927a3acae9631320c42188f35c5487d0a488b364f515e334568750a89d63353127246c7491f4d42047591b19a3a4c5)
(k 9 33 0x4e4949251292bc2664e96116149c27d370ea22c1b141c9f15a1d66a4c0a7294835c9546c584a49ea9a8aeada17327a204a94c48e8b99352da4743b93b2264c4b789d1021a4439612527489892915d24e4745688d30e634ba93114e7a96624e2924d42a53123635c448874e4cd00a35fc57a5254d35332624ba8c50da4f93b2864f44a96f11247cab86ba925542c29a84fb026c94719a4749ca2a27244d1102b99a6084bca708958455c9d92723cad85446c8f211223cc118a4d49c91535c83853d5128663427d3b11a2b43ad390ee4cc3ac9d83ea865ad273022a2548b31163027aa5224e1511d653c9c8d72766049f18a3c88d15a13e2b4ab953276458a9a621167a91d045a4e55c56a2a2b60792055123a4e48ab0e2623684092a4387589f5bc2be5384f9ea35c4e5275d4364368a715241c8a8b324e4ccb79892722b4cd06ba522a44a96f1072ecaf0a784f89f1fcc28aa4d49395715e50d6d0811f42546935c8384f9120af27cf50af2ec3787a8ee0d256862c5b1763d49396f18c3d4a78ad22c2a2364378af28cbf8c108622d3b16d2929885d45d9ea548a19314e4224458999ea53c569d615253c5d5152f22049da3a1ae22c54d1d3341168e9669b84bc9b9ae2a235ceb0d72bca78cd1522668e8539668da4215e26e3c8bb0f525258c329b213e8993108f18444c8d1352864c4a88ea24ea391d1271b41121f49f23a548c49493340bb3d4d92428d8939022b4d1))
(br 98
(k 9 27 0xf207b9333124d4ad8e64e45393f1792252154c204b3226139112a98af33454850c4991323e126579b1112095530a22a4c124e127204e917927251c5493b2263a56f13d3ac519124e4538518ca664b89071821a49a8b323e49c928cd04f9390499121f4388f72b64e4d7485892260a3226124cc8669131822247312129232922888a49392c2454669320b5a2a40ca6933444aa9971474f4388410f23049a87520eb684f90227249cb293b22658ca395526a4949e95212135d790b6a925f4c693b132494aa94d28e4f48f9654742445389f0ef474474b311144c839d29b88e89094e1b4608cd2ea5749f9151212449293d26a594a38eb05794e23a9090726a9c859ac6284554539394449384c8eb35d1b01b4a32ca49c9d8811820925787313246cd72c60b20a30b22a9335b4164870591124949987b18215e248da2da2093e13e1168a8871a44446a51515d3053911544c1a4b6a6a0932bc519651161648f8f20fa4e4a91372cd29)
(br 104
(k 8 20 0x1ee11d28c4f893a26484c48a90a31527a9794dc2cc4749f0992a4c49571215e45691e19a408548f54a428c548752266c845823c7928c2c95323e51c568459ca1844a46d15224cab8cd21c44c8114223444894a42518951265343d5530f54c43d48f23a10e729110872b4549761ca544124bb2223643a8ad46c1f418449cd91d43684b0ef1944dd1d08ea6e668a48399320d2948951267281ec7291d194a907b2424741dc710931ee5486b13740c3993f072a4247c8184b22c40c870a6a66b18a324e4782a51d24e8d81944f89549c8d8478952362a99d2661f4a686d22a24cbb115444af)
(br 102
(k 8 22 0x1de0ca5489c8630fe608730631525249989993f4e5211491263d51b0d73642b49b8894842c8b0a926b8a8ade1b423d5523a51c4dd392ea58c155311320651f44786310e548a48ef274a3093089484e50ef07d4c423a9c877a665bc9a9272a22721f5894844e91b0e507a08f394c12a4484549610d64fc7790e13922c4e86f2623a8394891321de4e9462664fc9a96326e1326ba06364af0538d75443691b2a641c40c53a921a43c89915e4e5110931134e42344989c8fe29ec48ae4d4194a90e50aebb860ae61614c4f707b0be6c89c93b2224841ee489b23189b81ed49152a7817cd926eb08289853dc4709b9614e48e88b142394b98de1352744cd2128e4548e91b262938498730fe49c5181644691b0e6328f65546c94e292444524d90de7a89d9212b4b3)
(k 9 33 0xfe252728479294e4449491220ad4c49524e2742388d16d4446c9ae1b27a8af06322c22cb30b327c54811d2ae3d91e112728d90da26424c952bc3f94715a0ec3184ec57a721fcd88991b255c8386f112488234989222bcbb1b10d92452705d8691224a49387f2767281c4af1b2458ef50c1fc499270ef1ec8194e0892521e4489611024dc4e92524c9f93b0e24445389908d40c938818f615e778d935c29e35c7f15e2744c8952064fc585273d40ca55c8e8a72bc5d87f08f1bc4089d0c63a4a90813bc3a97708e14c2babe40c4e8711221bc4692f0ef1524753709353ca1857a7e1fc29c8b0e655c26e909761dea3853a4e222318ad3ac2ec8a933131544b68d4a5209524d9d23a28649d3f1323a422c4706d2866c83dc22527484f50930d71c49d9651321ae9487712711ce522207335d030a71313d4448af23a3a4458932a440c6c92722a50c488f52224e8484d7122224b78399d626474849a5244c4e8a91fc24c7a92713b394cd9032cc35c4448182746b35cbb92f3ac5842f09514ca78a38d72245686b8ee2ba3ad270e92cc898225292bcef27cc107715a44c8e8f50aa17c4e88f11227c728b328c0c61bc4086ba4223ca31075bc4484b12615c4e91b116254a99351f44843d43648887715e2342266c8f54d4728924a8e92525843e8394888f51224e46c8470aa234d728c4e89a91e0764589f24e2a487)))))
(br 151
(br 73
(br 141
(k 8 23 0xd11b50118a2921824e5010b34444844b1413444c99a29e818a795a2542c8bb26c66853a022be659510fa2ec484af0c1254948909a60cd485031493a419a4b9372e66881fccb1212549b8d31cc242a48cd1524f49b8e9097121154a69a54e4c685792a2428198a8e8568a3a029f8b8a6a23a2e6909011d24a4474c113a1cc5d9ca07d141334772ba2546c84e97616c2cc4b9220ee1b86ca6e1b23984d4b31962b88e89112a578364bb21c4dc3153915a12c43a060732ece544c48472872a9e3645d9420c52a257c54466a922b88927e59c5b49715215a9a82f90e26c579d606a254a3890a524f49a89b14e6344c95d13a334888d91822b4f5)
(br 78
(k 6 15 0x9f1dc65a2627ccb1327a8910f726c8f84e51120250c54899334518af0c12ec2bc669a63bc2ece50cd0a632c469431464a45489f3642262344d949202304a58eb12a4d4bb19a3dcd7)
(br 148
(k 8 28 0x88a7e60949060a763ac1b44096d3047935c5183895218a1d84090e1a6468611769091f0c52bc11a27c8fa4228c4c8611763986b86b91a21c548d3166728304811522cccb22611a2cc7789b1529c8778c5104474ad0136608af0ee50c44a42368a10e21fc8f9490533bc929130bb0fe728c50c12cc658a91a4056a4a36a7e988549ea1471ee6595d1ae4fc518af10218a368fa0ee2424d8f50b22345786b97644c549b212116634c2a4af2924fcbe9472226298d23e3dc5685697649405735d211526585491115e44c778c2111544f50d71762bc899b24c4728ca23e4744c9472624fc808bb03895e368ad11a1f46c913136444d1)
(k 9 35 0x1b879365212920a41c925136234488d314b314b296b2821a4d71713dc3655514f51c484ef09b1d6154b394706e5544f8b31ee494699761735a488a622428183295a0d2334aa94126a27e9da023442fa4946d19a2b4a094730440418a909822ec689122060a79513dca696718a404eaad2335212923451d10319a35c7791d2f28988091d0f21fc9a9413947488e9572a253c2c9552664fc9a94d1ae19a92949112574224304d723a6743dc7a9524d455525122664348928a92ec34c388c111a56c668b498ab0892a3e1222c85d898a7e808628452da1a44495d19a4949aa9a24a5b4aa94d0950f46687b112a4a420d32244f89126a4c4508a73943341dcbb1226c81fc4d86523e2345a4d3484728a12a2568998e5206748448e534418a908eb2964cc5553b1ea4c4778d10d7334449032023a5110628f51d65d4a48a105e26cae92527e81869a224d45d83dc539827288e91110235caa99a19a6c8332409121ca4a92514e1361dd390a740c4f86989f1363d46b95a27e1ea31955164182aa863364314790d727236434c50a62494759769080e24e43dcad5ac4cc6caaa908408ee1348088e9762428f9251d21ea3c89932c731391821fc778a92060e6a891f1b22066289b07359c2055716634465a26a983d4ab93b18a1a43e82055b2ea3dcd08eb0ee65a42334488ad1663bc9e83652140c98862952264a48e90e947ca3840a021d635cbb0811213051d03655517647d2115e4eca58b319a51c8093144456c8ea72222122314759352864ed211b249427cf50eb32c5543c8d9132234b593919a6b890a3a1112ccef0771533ac4f8af27a5d8ae23a2bc568991362a4a582b9ee6881fc569823acb78a32aa5946c91f2ae2a46289c99a474808d7176345130a495126a9891f13b2721026b91d1ee2ec928cd15a908629d212535cd91214440f2b2a2618a5c4a3a0611d484d119537))))
(br 55
(br 141
(k 7 28 0x4a8a92924dc56939334db8a4a3a2644e8999ea1ea6089516f34cb30fe0dc6dc4895e1a234d270cd23a0dc8987d12234425cd315a4d8688733dc26c2cd1d1ea3dc1ba8e0fa15e608d1122284568e52022582cccd1a26c83d49726e1fc3d89506e224489213ac544608d335c1eea991312a3ac408ad1ae34ca387f0c66585790e27249c898b309b3444e8c115a2842a4911ca03649b4848135cbb)
(k 9 26 0x122a88598d718a1dc93947226444790818f2669410fa0d71e488a0229268835d2118a404690658bb0cb34d212244844d8bb23a1dc48469282608758b88fa4446b8d122640cd90d93a444c749ca8e93115a2843b8d91962cc286909ae1f42ccf50d355c728d113b4fc2ccbb0fe1ee4384fa061764cc9d80d9ae2668e90326c21c234d716b3149f9350e53342bc4fa060fa4d8f5103242658b69663983048113e4ccab8a91663bca39031474fcba8af3ac26a6b8b3196344cb93f44d530af2264440fe9c903182524a38871472028892533451cbb0c1125334f71412269385989724e75844ccd0cd4e42cd7115227cd915515a5c4a489f1527a85d8e535c9d09c8c1474818f524a50c4ed5d0cd44428c404cd1964e4524e514927227c4d8b319a3943dd7d47450c334b323a0f281982136364244af2ed2111d03c9369091135c2cc56c26cd92763d4808af12a908ef28e55c8189d3ac19a9c89c98a5ac9a8bb1a235d134dca326654c408731d62cc5d84d98234c92825d2115e6b8304758d22ec51832069484cb04e53b15e9089da4e344728cb17627432c4849b13a6b8aa182208998a8a42674b09672be1a456a423bc9da862a6928e526e4f40dabe95133a3acde99334a6644c9255249ca3a24e3946b8999823443e89d2ba4e49faca2420f2658d128449c27ceb1ae4f4689b223a988a48d951c27c1d4d11b24946b93f13a7a8778d10d139499a2614644c7aa3e1363aca389d2021f46a5390bb4fc3acaf1a244c7a93144529))
(br 61
(k 9 24 0xcb07d07f276698d91ea948eb2361cc8988d88db828185993a0b34a44a4d32062748992710346d8d03a8e50e6304af22447c539133bc44cd72449296113a3045092907726c1f4a71291824b8eb0cd28c4c434d212923ac3e88998a4f860a822d227ce907ba428084849f3641522fa4fa3a206898eb32c1825bc668c5146909132d66b84b8b499a27ce52044a4334812362bc2050113e364d11411494744a8d32ba2826889f0d92024088e9ea28c54d250f52742a27aa5223a7289c8cd196344728a31425c454d294c4758d7081a3a7788ea3e1de93a8e14b4c435c19a6b90234d210f5274728c5272266898b09d21963151f121196808908e53444841cc8189714e484898e5334315912728d86689d0b32028988db8e194ab87a8e6315274d40b34e5131362427a9310f551c0ea2e651c91136599613344d427c304810da628cb99a6b85193928e52c4e9313bc4dca983e95e2048d9612ee654b68cd07d4c50311319640c28ccd12e75825262a425547589d2a21fc899311a651d6f09b13e6889a91b12e21ca78af1ae55c758d140511)
(k 9 33 0x9c8e92924047589b27e3bc7292724a444a896b26a5c4a0911202474485492aa2247490244c3a94701943a946409553646884b13625c1512925944e9352046c9465044d9031ee51c4051d262102888d113229ccd0972445793911d3956115224232c7593f24e4d49291315e444748d927251c468951a22a48f9761961a4748cd3143640c21b23997610c95142264388c512e1ae6985308140c254af19a27429ce51523bc6889f869a423d49d94f1321c4818cd18a1769285494e4e4205132ea08c29936a98444d31462b435c568a92ec3d54705da42494d9272274474e50d10d71b2474568bb28e4e44e946658a18c51cc345134a435c2bc6b8a712226c62897484938eb1a64e432c628d31361443ea26274124a90a933432d031ca8d82ec4cc57996475251d635c494c118a344818e527244c32c151035bc364730628e51aea396f1a2575370970e635cb48a90cb194629391a69093b06c899996314aea4a3a42a47aa521ea20634d3154c80840ca91533051d1ca1d634c3acc10eb3649b9a10cb23a2b4f50f50fa5985687d1523dc6c9a14ec8083c8c11361ccd70731a625c5998a1964049b8d918a35d351ca908899a24086b8399820d335cad8f52de9089d996344344d913f52c52ceb1312ec1764a53f51c32c6993a2922ec688af2264ecb78cd8ee9986284e87610e1f52917627a9886b9d69c84fc9b153314b7961292274689354042bc9d90113a4c44c4b334644d370af0a993a759131a65bd034449f))))
(br 157
(br 73
(br 148
(k 8 30 0x18210234c6d28654475982234308a311625c57887079194234f509c9965482b5372cc8fa4210218c7d28e1d645469a6a12e1520a6998f710e28436a6a4e865915242a484445793e2cc8a86512e1844e8731163d42bca90fa284439351463ad3f0448c125c17d454d72ba26c4847d0d2494cf84ba3a44c9993e2cc0f48b09f51caa890a022421ae26c5987753c928af112594790590d2574305011cc1d2369552a29a89088e88b1d64ccbe95153ca39071354fc604c11351a44855d4e40ee474650762648393d1825498a11d3143e8584154793143483d31a474458a726e9086baa226e5493d1361847b88f15a274ef0c12860892bc8d3024c48f9130d72b49e86513a21c519ca0778ca4cce524222c2b4872ba1b46987b8af26c7a8368fa234474838e52aa32c5989f1464c4a38370ee0d48989b10e234a922256cd107d28613a9a91315e1b49f8d104f8b33049b11a2a4d9)
(br 155
(k 7 22 0x445491ae3a44a9554d435d57202344c69791125bc778a90c1474a58aba4a2ea544898f7364ae88aa3e0712be50c4d8ef2926b81e4a48a48ae6b87326a628b313533425cd108f2b4194a92d60c62b4c096b2922a4488d13dc3dc60a3a47c2a4ab9a12966043c8b318a4d4688b59355e49894940521)
(k 9 32 0x15219a08f304ad94f27a59cab8772261644b8e91ca244a95bc09d3048e8a940c808e50d7524409671d2a19110d719a4d86091a2427793512104e982929b224a1ae609a622a09535c999472ae59c458d30e6b78cd2022b48991d32c15c569a231413e9084f9821b26688d2d6909011012b481116102598992aa51c9e9411214e455c292a8901282409472722651d1d22422d24849ea3a2649ca622064e84fa260f715a3348120244c9e9413125244c939166728728628f735c9e89f132504749de08f484a49314d44950713f2628885e51d11d484d10a48cd404d08ef2de56cb28aeaa2554a3890a62394a08d127a4d4889891323a49c92534c50c1461b43087311633521296404568a1a3a554a093128e29aa49111d24093913a41c6891332d6105251d5bc808e547c242474319431b253c8991f1ee21ca91de3444d87b93e15b1961ec379670be4584a94e23c6c8474cd0de31443a0618a88866a6a47c40d7f0eb19a16c1b88f2664fc4891114e809132aa16734c8893307a4c43e8591ee3d4898d9344344628710be3ac8987725c0ee3441e8370de699361ea26c699350f23a43dcd12264f84c8c123a1bc2b8f711a2542f89f226344e507b95713e6087d07110e6888f22226c6295e3988f92509f3142b8cb1ea475070f50ca598888cb11324a4f8ef1ca47c04fa663b8eb1deb396621c5793a06113a1e4c1222524328ef26a33423c65a26394698c535c47c5742a266ad255c475430f22025a4c516690860a2620e8a862a4a3bc0d726c2c9152fa60a622a23dcae9572964cc1a53120e47caa925226274cb0a68f29a89286b91d2aa22c9a89d20261d4d5243048393f10e55c8f88a98a2b66b90119a3bd1107ba662b426ce52ae68883826d212aa41c4691335c1c4899963448a9b223a304729d20a711a608970714047b90710147c34c87226394a920553)))
(br 79
(br 136
(k 8 21 0x2b63bc8194b4dc1368a8af2426289891534c26c39a6611628c488ef23c45547077aa6d884c4731a659c439471462bc6b88f19620501043a2a688c54845188b29658c8094727a4fc688d32721a2989331b23d56f1510f22a26594b1a25745bcd92aa4f4a39012264c56101f535296544a485508a9ae34cbf9334848098a1a6659311213bc305130cb364304b30d9136688f54a451c7a88996134c438af1b24e883887262584b789aa8e29c6093f2061cceb)
(k 9 29 0x9098a2a432c9d1ee41c27a62a6e0af226549a226616c4b8458d312e2bc2bc653444cdb31d629c13a22a75a6a484698af32c14c3689111e274358a71cc152658eb22624439ab606d454484a9122629031211a251c7291313a9b8960ea3d4818a71663ac4886315226c948950a91f44d49d36411e2744887b2a644c7b85b20618c4b89b252196698a74d4d702b8d94948a91d1ca2cc7a9031d62444e9825bc2cc629272861f49b1ea929151223ac54d1d08f40c51894a922066b8999ca28e65832d290f224498961065495352260c163c348cb09b35c4a9030e63dcd98b34841e460b4228e19640c7a94635c728c131a9b849c47529304488154359471ae32c8e9153044885b12a2b44587d23c2423bcc11d6244b78974cc56ca32260ef1529491d2065247489131440c999531162a42b9ca18a1b465966be88a8d712226c255270e66c83dc90832a662249b12a5bc8184495e15e658a32262443e9a60af4843e8651462521a4518b622a4781ea328e2548939b215e4a9a212235c4a9350fa2bc759152264e8de2860ec629370c15e4474e90c14a4ae9270c540426e4d8a715334ca909b3944e84da2a24275860a0e28c1cc9ba260792442a521166454838ee1033144fce91d628c808fa252242b08970ee4389094224249c8e9473d40532263d93f22a6086287926229c4d9a605b0f640c6289b3058d1432248087d069a42a483493a1ac758a335c26c485273644d45fcc393323a1d6609011ae0f221cd34844e9072266581cab496144c3e8f523a52449cd934481))
(br 67
(k 8 29 0x49c4489111a3bc54943484b292511134c9c8f756c8e9150c61ec538c50c526c578668d603194633435c7715a59d210a33644748b15e44c9c9150d66581b2909961b26692727e44cb18659461a64b83a95e40c478628d614e728e60e548455456a2a44c4d8a49461ac5491d344244778e524e404549071d228c899110e5262ad93a0af344aa8ad1ea474938911de196538c50cb20489a3e1034c411e8e9a24f4ae93f26a3648f9151d2444928a918aa38394af2aa32c808a305351c5395b15a0d23c84087a35c2048a98a15e3146d12144431477a721ae32ceb09c9962bcb19471166c89d0c52a529)
(k 9 26 0xe540c598a493a4a4304669a613a5182a48f32c454c50e51674048a89d20e3444a5371221574cd130d147dcb08199a11e908d91d2254474c113332c544c511d344344e511d1ae1a4ad8a34a5ad09b95240c9c8e50e613a579070e53dc284971222066b8ef08a93a23c8393623a62aa61a48089d15e35cada5209b1dd131965ccb191f09128c5388f0e606f3044a8938d20fccf98729e57cbb839ace4e420237ab6152539663ac1cc484b30ec484518d31aeb784ea0618d6b0c10961bc23a5999a26c7a8d912e35c518948d71ca698cb0a941c34c668d718218a9ba2a149474d112747c4c469899a3a81a8e07911e9c8335532444e8d91462a41cc62a0216644c668f532c2cc4789d0e4454928a951c314668cb1bc2ee3b87a9ee25c838b22a6262669ca262454808cb35c11e398a9a026887289d1130af14e8099628c6b8c5194226669012422c628cd1090af2728cb1ae9b890889a7222c1b4ef14661c9883496624268859a8e1a21ee349ca1967a890ab635d294d429c242808b49822349391322a12e9486693a6b8a91612444a82a9123644ccd11d21f429c4a9030d0a426b8ef0cd3946893620e3348b08187d2249991f22a4c49a8b0a924944e85911629c3c8669b23a4949461de29c8f1610c54845492515b3a4455470d34a45248091e3643bc4a521304284d114e5988982fa54a428e8304a95aca38d11b24d4cb20433451c699223bc25c7784eace29ca39074e4aa89087d22a28c4c49089098a34c928892728184b92a6b8989213ac20e4a4592263d46b866a920b2b78af102658598cb27225c579571d635d011471354048192134511))))
(br 79
(br 175
(k 9 29 0x399821e4304ef1523643e87a9150f23a43e93926a62c6b8698d744c9388715e2de6c9492742062fa899272748e92132c3050718a2420c54847aa7e28c599130c113a938939a618a88860a6206924e629132623653512726a24e4091322224ea391d286394a48ef2ec2b6364a889315e9a9712624743794724a3a48894b29213a81996b089889a91e22a4847287f49cd1088853a6226626263c772025cd2107f3dc72982262688499960d14cd4b1de34c5788718a1263dcd71251769a84fcf51ee81888a9e0914c5151211411d2404a791527a609391a22ec98a860c124c7a854996524818871ae4044ccd31672ec6894b1d28e83d44c4d74fc475032ce89aa61664e4c126a56d3333a26ab093d26268cb1863ca754cc48e9135494a1899a8e3bc2b4e50cb1213645794731250c458999ca688d701b5274d4b298a2669f9490d727e2a46889f9d64742c6c7a4e24265a0e1474cc2cd310e23d4a48d11de3146ba2224e4c4499490e653c6b9a6065a4e9a859d352bcad8a11ae30445493133445134a418c1ea929312665487f1465b4989331762543689a95e22d2120e152939960de5251d0af4fc484730732442451512726c1ae62c568950da9093126a4cc8e89d1163dc9f89b0e640c8a89115e49865966266898ef1ca17d4943d43c94f32a1ec3d48111624462489272908991d224298840cd09ea4f4839521968e929226136474b30d915235c898fe0810d91b445936888908f549c40c579de206a389091d394c111114622a3f87a87f1764c48a901484485271212228381f5212a42e23ca3a152898ad121121524e53444746085791345453d031136843dd4720e2724a49fa222a69288889320e4fc40a4216d2a29494708258c9e9130d24e4122909122429a9251321de8e9ae0a14d52731537)
(br 163
(k 7 22 0x9f9332623d44fc988f51b2534b8a66a89430bb4d4a58872729289c89f8c158527065aa66b865a6e1ae7790312913a698e51a2292166939431a62224d8889a223c49cd914910e9f865a0612a6086092226a2924e9ae17b4a499a0e266b78989292ce574518890fa4d4509491a23a46c89a9969ba2a18227e8a9272064cc5498a2520aa6889b8d1152a48d71821a6729731513d411ea1a0649d1d)
(k 9 33 0x83860a662ec1824982bc3653724cc497916659c5d9292920c1071344659269996f3d419649a9e1b335cc52960304931966b9495b441c569692ba4944394933e53c948bb3d5431075dc69a4258c24c6b8871de05724caf1ca244b98f52a2524a18a896941c4dcf74742a22a432a422cc77820e9fada594ad96f1d24049c9892f653c5087f2922cc7794b286c7899996758d98499371374cc65949474524912ee3dc9f8a12c621c75a2a1ea2ca9b8e538a52c508af292126688cb0cb5dcb786ba9e624778d328698824c24d31494438499ee126a7860a2a58c758608f747465a0617612e2069b8d70ae49863d314fd1312516f2667aaa226ea193f41c9b989296b69732ca604b194d29e4f49891d2022647491307a9365989991d1ea9288e9ca6094912126222a6c9a20a188b4dd2132c07aa6e41c653040af4853732ca78e50933444e95229235cef039a3a204c514f34c18218224d312c61fc544d74dc778eb29e13315260a3a2669f88e98a0c51969c89944c454e940d7d02a2bd9032c64e49fa26524628af454538f71ea26232cbaa421968385da4a13a6b8928d72441767a8d73641ca3d4d113a244538f717649533129262698839d69a827e3441d88b196a795e21caa95b14e1fc5d82fe629392aa634c497b4549292114e56c318b30fe15e688989829b89a95d1224fc609ea242a88579de0af32cc29552825344c9492ca4f46c9352d240c7795d0c5494b19390934c4d72de2da35d0113527e7589b90752c2523045d9414e4ae89d1d64fc2ed251a28985a53334d11)))
(br 163
(k 9 26 0x81262608359a6224518bb0811124549f86f2723dc8887b9a64d88f0fa057474d114932c6c83051d09ba3a3bc5f1b250c9f93926a47c889250688be9883895a11d1ee0f2b691e3649b16d08f4c488a060a908f1e4b32da22423a259962b4b48d91ca28c8118232cb297312e5251d0ef2b4ae9430ef28c2b44dd313444ccd90d140408f2cd333949a84cc9734c4d51f1034454f3340d5a62494cd0cd24a889661ca5184b9a62ec2451b1b241c9d1491a226c509111b247d2909299a32c8e854976504544b4a6247c8886c9a27a8262a1901252394658d91128a89b8c14743153f296494839ae09c93511615c5694e8d8c10a48974cc2b8454cb15a196808bb07136446ca789b902608c68bb44402f65c571614dc6f54c2049a9334fc475832cc584ef2e628c3350313322a15a8d851a6e4e854d3735c4d48ea0e758988d927234434447d0332c8388188126a4fc9c89d1ea4046cac20d158465a4e1a340c7789727a254454cb3166b84753124e6989a91f4442ed2506ca4e24ca98d329629c6b91124a39424e68a3e9489498a0cb3649f96511247c9294f19a0f54d48fa0626a9389718a24e7491d0cd34c4f5010bb3943152946c87)
(br 175
(br 136
(k 6 20 0x2625549c92113f3d415caf2a29b8d329655cc391b13f44c7586892121c4049c94e1a2778b692927a1dcde8911a65d4c396f2d2574ab9252623ac9f9ae1d681907)
(k 9 33 0x2828e83ba66284ae9510cb4e46983dd1d2bcad89993910e66899a2a23c474a727a1ee53c8aa621550912cd332c256cb793d65c65c8e91b49429c4791b32ea5867d1d1d353d8704da624f44947355cc5856c54a6659ceb0cd2624953f09b1d653d0714f1ea5bc7793f14e4c457a8623a3350316d23a3dc9497b1d62843f8a799a2745d9012923bc9894b35c24aab93f2ce26c658b344c658af4844c8e91222a41cd391b22ecba99d2ca4544e88f1151a21554e4bfa422446c99d13623a57a6e0f54848ea4a22a474ef12552c474e530e0cd4844a9ae21c605070f51caa19730e526e8984d9511522bc989332ea494484911de344aa8e52022628a8bb13144c44c991254e53f13727253c3f8eb1ee454438d114348499a0623a116538cd2ca0ad29d3f16d394598f72061a2578bb0cd3d43dd33141544475252268db66236484508d13165b4ad8c096d4ccc38f711b53c5b49ca8655419d194658912ca9ba621ca4383a51b0663dcab9a60654753d0af0d34750308ea42345070818ca32c6990713a1dca793d18a394779ae1334c52511d0cb1765248e9551822b5213d43d429d3106546d4b0bb1d6304989551324f440d3922a3953f13d0e94c5130999212aa3dc6b9432c23bca486b9963448a951149404244e947422c0047f2062a4a79151de7593f0a8952524f511b44c12a6b85499a344265151d2988c50a7a366988d9131a63146c8f72ce5254b1152364e8584c118a928a209095126c629132b69b8e527a4fc315331ee4540731fd371363bc549332ec24235c0f8c54dc549962742629b9132ae928d31131ee8d8908d127e3ad071bd7d0cb0a944c5986c95e15a8a8f714e55c998e519a22698890913244364659d64044046598a2429c8909391ca6b8578e940c196204eb1d28386b93134c15e999371ae524b990753d35))
(br 55
(k 8 23 0x17f15a6582f18217c4da6e26e3b8bf92e2ae6988f90e26e5789891b08905ecb93311e26ce5016456a6e598e51372bc4391b20626dd318b15e838d91ee15e74c41ce50ee0ee8d85915a274478261214744753127250c9993f15a15e9b89b9662363b84e88f2360f4b39362522748d88f39455c870d32ae5a447a0e0e62cb6e1072725bc98a424d45ed5719a2744391313625c0f49a96640c7793f0267586586095204caa91f1362426893527e5743c82f1663344e8d93d441c4d8891ea3ac899371b23149108f06507326d373660fa344f715e1354dc5788f15c55c4c5374cc2a48713127426a394f746c364659210be2444d8891420fc318a906e5bc3989d3acbb09b8a49ee36480a422ec9e8ef1314944051d2de1dc898479ca11e8389293a4a4d7)
(br 67
(k 7 23 0x6596724a4f4758bf91d15e8394b26255c9f88ea3e18a488908cd2b43149711f2ec2ecd90629528988391315e2a4d10579a27286c93611d53c5796d20e6984fd072924f4489391ca23c6691d13a3dc989251766b89c8d13bc11f4c51d09b3448d8912223a46c8ad2264e503)
(br 43
(k 9 24 0xeb13744c4e5352de1ca475570cb1dc4d4bb31613a7789a8f53dc46cd318726e62ca708ead683877890a6e62cbd9973265fc8e96f35d511d24f4a49332724c41d69ba2a131484a593322abf91d1253bc35d970c99ae4fcf70d75bc578578a747c47c92aae1d68d8628cb1a255c818729ae27e77a2612e35d075f44e41fc9ba262aebd8909ae4c435cd31313bd1113727e4e44dcf72fa19a778d913920246cbe84ba061cc6692131444cbe8ee1eec386290132c344659032663ac3f95155c83823a9b98a47ca716b0d21e47498724a46cbb089a3aa18be931133474d312127e494899290a71a6779ae18a18a9c8bb2ae35c49429d5140c32c711253bc32c690c5404988d31213451175c65c2bc72a262b42264898211b2cc8f94f1de55c6c99a1cc6588a97626a1c4f50af3dc3d4a70af196989071371fc4dc628cb12e2bcb791b17626ea789ca0e55c4e5030cd3bceb09c99a69894898a426bb4e0cd182a78c504754f3dccb09f95e2cc6587723ecb8eb0c518b32d0709d3bc3168e9a661c27a9994924aab8ab9312ec2bd431251de2ec948cb35c55c779291a232ca791f44d8f)
(k 9 30 0x809d646ca78b68730fe55c539ca1ca8189b1212b44052905913d55d311ea27e5b47a88f20e8f82ca4a14f1335ecf72de2da8394b17b47c5389b11b23e628409de2de29d4310734c2bc668cb33e3bca897b0b61fc4b883a36c386891e20e23c39aae8e811e4da663d48d9761b24fd1306ca424944088ea064047b890a9e1a6948eb1962eca584792544c44cef13a6b834d4f2f6274b58aa93911f4c4cd24a14b4c49b1b232c3e88a9d61de898c509fa3e4c499898a6e2364d8f7226808629011962c880a2215726e899212365d85d9b32227a89892535c3349c875a0218a898899ca26e5d8af20e2727b85d9333d44847b9ae9ab4e0929662269c8ca122578579821ee658ad0cb2023986ccf72ae5d8539de0c54849292935c404898d919a2b43dccb1ca2ec394909ae4082ae8f9113344d93920e53c5d91524a4a48d8d734d0723e65cc59251ea4f47793115a13c3b9332864fc1351cccb4dc17c912ae19a3ac971ca0cd194728eb10232c7794e0ca1183b85399a16c998d91ca14e6087f1a24d87b862d9b47c5394b10717c9991b34c2368e95e1823149c8af44c1cc4c53322646cbb1250da2bcba9571ee5a440d4126a1dc4953f1a64f48093909922298881a3a12e898bb121394779aedf89a91b2ae29c5d857a622367a89b20e35c0eea786c99a29c5d8579491222ecf50a94c52113323675856a4a13359c6cd1b1513dc47cd311f5bc4d88d8af41c47d4b11f2ec41ca712161c41d430818e6ab87b9de2026ba3a29e34c2c8910fa4944d95720e12cb68bb05f04b53c1dc7320626c838b7b0e55ca1a3a23a5384d8a929e3bca1a6212e2447295e1767589f8791d63dc808ef29252c9c9ae168ab8819ae89899859a3615a7a8eb1764c47791f1ae1ae89a5223a3346888ea0626c7795b12a12e728f72623ac3f8d91ea32c3b91311316434c6695a11f1dc4b9660ee34d011131ee5d88993f20e6b8408cb29c6563c3f))))))))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x12200c000000000000000000000000000, 0xc0d00b0000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x42000c000000000000000000000000000, 0xd20b0000000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, true), (135, false), (134, false), (128, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H2.result
