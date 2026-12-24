import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 1, false)
on 1 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x60004000000000000000000000000000, 0x24920ba480000000000000000000000000) :=
(br 100
(br 139
(br 107
(br 108
(br 97
(k 8 31 0x1ea8791520493865202538a12224e43197518e0ba27e2444c865272c49951825049493549cc586d2ee102c090f0674ec5356d0b0a364d4bc8292767a94e0ba50823481132194a09392224d4b688513a284c74f427e24e43c929294f49a82b2ea58c9c83ca9616c1fc7329c2524d4a094e6387d0e2ac809e1cc3a83d0b2339811ea1f48a94b0fe2844194f0a624c3890220887a1a2768180fe478670a641c3e90261cba9672a64e49592f18a1d42a85393a21e3988307924c23c9789d2e60bc209070a624c33a1a27c3890310a35855a260790791011fd3d31c208912ce40c31d1325e5288d840cac88d2224eca70ce9f92f10a11e8787112627a4c8539ea1644f85318e0c7204a120e53c8704786d2c69386b2564d48995320627c8688110e2ac77)
(k 9 29 0xc729c0ce9e89304d48327a2353f24a11e8d89d14a19c628850fe4395243c93881ace0a73145d09313e3c84e95a27e6683684983899a5488d27e15c1b50d23649c6385d0ee13c4f84546692b1324982b24e1cc8d84f18e1dc7907159cb195e04f9710e654c5d4f486911252284ba89d11e1d492893304296959294f49c93b2c6a184109e1bc20c6b14b2a4bf85387f21c18c53a1e28658ca98ad46c0c68dace28654c3788f33421c4f44395331c430ad14e46d03056a9e08abf8ef23620c478c115343c818a62a613e21d432061e4c5046ccd0665044f8ae67caf95b27661c9f9631060aea186f2bc27e5792618e33450c39ac61ac43c9320621c6722c5649388d14a4d4bf83f11e4eca38c115a4dc459430ae06b2bd3f0960ad22c632ee40ca588744c0fa2a41d46d2bc19c812963bc3ba5e0378b7a5e39a362b64e95927e13f0bc8b04d48b4fcc987344c24eb99432262b89f95351c22ca194e24c44c51d1b14e3bd630d61de19c870a122619cac821202114219730e258c2b8a9913504a189e8da6ac54c489435dc1131dc8f14d2248d8734bc1dc5499a07523c9311319a58c8b2bc14c2244195e15e5cc6710e2269f91b14750cc706b1220cc5393f05623c9b93515a21c54c4f2c649c5cc9d2ce1541cca193f4bc9f2ac06b27c27ca708b10422c3729e2841f84595a13e2794306b20c218ba8e6a5852d0312620c868812521cc8708b24a2e8a993f46c4792706913e20ca988d1266084f95e2ac15215e505251020e62b86311651c4a53f54c5381752950c8a9872f62862a43ba4e2de9d93926e4d411657b060a920c8da962861750f0274a90c215c8091122c568a111e0d6399410862ac609260ad22c874f427e28e9a93926e2341991654cc185b2fe5bc558c515a21c2783f16f15654caf1371bc4fd0344ccb))
(br 128
(br 102
(k 7 16 0x31c509524d84595e13650d3727a15e9d85088d3044dd7709b54c54cb70b718e89829c6f1cc54c2bc9b4845042861b53713d43caf2a62a64d9450c62043b85496e498368a94bc0fa49c6113650c3984d98e2bc1a4751434bc50ca70af24cab)
(k 9 30 0x2ac508cb09a1943b88d19c4484590a57ca70e62243c8872965dca988d10a2942ad1b0de2f94f13624e4f8990ab24c29c5b0fe23c49cb70b743c43c18a338d24342d8a113226c21e4bc4390210e8d9133025b88d95624c529861864850304d865a862e84f15554c6287f11b0fe358398ee292a58a593f28626ca787720c29c4f8b72ee4dc4d8f2156b184a52126a508a091526a2948711527a50485143282116b195326e9d8a191b1355cc6294f0d654d2f01ad3f32c0cc9f0fe4bc9305153526e26c9328658c13694aa60e6b392f43c2c24849da6a49c418a110e54c4ecab0de4dcb18b72de4bd13089a8a4dc484429a728a4d8672821611ac9094f32c4851b04f93a9387940ca92b213e39e604a089f2a443c2157326a49cac967085484730a932c0d224c5bae660ca088d22c1ac4313f236104939410e6234459061295cccf90f2362ac2ad77282a183c94f58c4bc41839a4258c4699311e15c3c8b713e2783584f14a1d44684b0a610c3f8570e222c6586f16e64c479450731e49d8ee3125043591b0674dd0312f27e57c9b93b28658c478b99553025ac9b9112c64349d94508514a1d5215bc4354107310c468b18de13e2ac8b13d282604b09872f658c8196b24e1a44694328a1555b143196c1822c6b156418938cb2dc27c3f13f13e49a265780cb4a4a691b1e44a4af2764dcc0a8a32a908a10279422065388d1323a91115529626c4c89f152514c098506a2853d023c655371735f469484aa9590f224ea290d13746d153044546191b29e1474f5272865545297d2e2504a29350a51714542a48728e5048d852a6e21413ca4a6a5145049aa26508539732a630c4c94526a4f45294156413e899431435dca095e1420ba90a5215629c8d9452824a4619352b22bc898d60a9294429131e410e26a909422640f21fcc32945248508944d4b13510e64c29e9ba4226ea596b2368189a937444c7))
(br 138
(br 144
(k 9 24 0x4fc5793d2b613c378bda9e52cb79a71d61368388f09d14ec98a19562d258cb694b2e227a558b6a0627eb789ea4a2e24fd552b21261dc4089d1422ad4908b0c115a9f94b07349c2ac830759736a4b19520835bd8313f31c1bc57a06c4892866a6a5544e9720c0aaa4ed770d4a76ac9712d26b4508c2a6a4e57d1a4304638a915e2748384996e3f84d89319a68cbb9592fa60cad94b0934fc15222c933ac22d3b0b7a4e5dc478eb3464ecab08b58c2742dcaf10e2c65584e8c0a5215c43b06418399291d624e3acab18c30294893296a186588b13650c56c7f14e2bcc1a6e1820deba8af2de4fc758ab13a21c5646654315e4198e28669c50d371221dcc98cb11618e318870c714e4095f40d411162a4a487724c3f8a1182126579631631cc4a54315621c1ac5324e2866381f88f06b20c4f0cb126628398a195e1121fc831742de9f92710a4ec58cb926e2ac628c718c1fc23c8b2e61b44e89e8e62dc658ad12653850caf16d32c538329820caac8ad1352e50327c1823a83a91e1fc49829c6913e14227c4993b2b46593a2145b8ab04293a5c84098a18e0ce9d8cb16e358be8ba1723c88197d1b427c911291dcc3)
(k 9 29 0x244819711d630c5d48693a46c6393708d873182a49952d624cb88578a90e62b4558ad94124c638c149452cc0a5615e9b84995f1862053506a46b1862b4b9885302a0ad20ba9c9434f4292a08eb18e9488785793918e50d3d0c715e6653524e15ec08a09824a5591721720aea08e20a2a52b89ad16e498af29e292b99431065b40b4eb13f644408f517715a50c57a4a21448892a724ec3490d17205d20c34a4eac8ac92930ccd856545147304b991b2d250c9b9954f452c6096313d46c618a596e28a758b1a6e26eb38ad21a2e44ac9d2ea564b4b123c8525710924e4a105b8ab18627c9fa9213f5049d8a2ae22ac5ca4a11b18ea48934f49b8cda562ce21e1c46394152c8196d1729c8b39414a431c8793f25226a9dab215227ea09ea2066585c96760467cc987f09f20c639033ac8701ac5094f31c31cc312618e438791934dd3d44457cad963286136818772da11a9589d97725617466cbbae22ac3d4408a91361dc8393d3225c4b9b12256d080c6498a72342845d286929270a10ee1d44889b15e11aa18ab14524d3552418e1dca28a90e246a721722e24e4695a424c3b85b9364e429cb91022ac3888a27e126558b715e1d4449270b9204568510e2ac83184498e0ae0c653a06116378870189165684593724c3044509b1dc2bc49a1a09b2b4810932dc24c819d60f50a6458ad1021dc498af2ac40c24caf16e1167589fae631c93845a362aca9504cd))
(br 148
(k 9 28 0xa095615cbb92710626c4f8f511a1cc65822c3fa7e604508a0a4204ca9263c83a7e484509162042185b0de2acb79966289f91a49c08b50d3f10649cb794e0795242849094eb183d53f1d654c9396724258c7313f0a758c67039aa68789f8c54bc1161d6409262843084324e58c3fb5607927c5b8ab08213c2e88721e2343396324e13e50b0e282484a58b726a1964692f0fe2951b2a42ac4f4b74442244e48696d2ba2dea092528a2a41ea979421c55313d14a3d49f9272ce4d5730a129c1394f4410a21c45492627ea18ae87315249c929452e23144f4931e40f4548ad24e1d446981112ac8b0ac60f22ba15c3796d0ea32a3e82e8da1242853d0f224e528b68652a44998a286c287309f4d5212bc1cc27c5d2823d427c8311a1ea3c8758832da2946b06b1eaa9850a8a17243827ca752c928578a7222b189088114eac98e11a2b45085d32a32cb182a9632a6094ce88d2822dc568a10b752c891454f458c650791263a9812e6444909821ea2c63595d28a0d6a597d24a2dc3a90f24e18e509672b228a978870ee32c499861061cc4d4c08a527249852b2a2b4604b68618c094f13ca488715254d2111e2b4a10939422dc5dd1b21e2645289f0d62b56714119418a24c47a8227c5689911a578484529275cc751412422b58f03598a20450862ada21cb49a50ea978418c30ea24c79182023d812849e8a511a27c870f21aca08af51410f5c4a29612c660c5856713ea48791824e46553d4942ac22c870af3ac46c7924e1d64f90f11a15e20c4e49308643c398a0a8a29c20d671ac19cbe9852ee1949e96d0ea494a28872be234528930d64342f88f12743cc332c9d)
(br 98
(k 9 26 0xaf21e30cc69792864354909e9429c8508816843886b427ca510a9e92210f2969e88553430d952fa27aac9830812922acbc97d21a0b727ca78a114e51c7782a4331562643393b4fc9d0cb2868795913f2bc8b13f50428a11655a7a5649c8a91725f486a4e25e43d110a958c2ba2a69085d0f219cac94512728a5653926e2043186598652c2a440a1e9e890a2613727d112c62e632cc893b2225053f5bc28a9e9772c210c538cb26e49c49d4324a15e5dd2116e2923184392130c22d112c68d852c0bac0a8249c97852d53524a289fab22429c8910a995e5281562e947126a98929272725148d8af32ca91069e9a31450934842bd410ae49c8d8b91474e49797360c4e563121137504bb86924a4bd133ac4e475a0606921e4992f23649c4848d849a922acaf0eb66ca1875aee27ab982dc5394524e419372eeb18928a5926868b18559d643ca197718c8981a4854448184585793a50c8d90f12f4444885789e52c32c4994e1434850324e2b815615c83a424bcaf28a46c7786310e15e498428fe2823889909d0af22cb709343d5312729e1ac498a48fe40c4186530d5b)
(k 9 25 0x31e65835a766ac578790933022ac5b85588130c30ca510f0914e4d09812364dd531396b4244a11250f2614850c3102a682a54b16e53c398ab15e2149393750460d355244aca0a8610f1ac448c715e2ac658c328653c9f93b27249c50ae628254ca28479222926193b21e13e9c9434bc244c114b2be3bc978a095e61c49cc12de4fca29713722e2d593b44c1525294d24e0cc278a13121cc15e1cc93aea0e6928c116e3a84493e4e4294450a5614aa8850a94d41144944f08b1d448892a762aaa69852920ea49caa93515a2246589f152ba8cd98921426ad49432e66f4938a910a329391732762bc9c971196b68358c328619c6594a348898554852ac4d4a92a65d46189a96e5b4214338cb28630c9394ac08a08a5093286126548ce0ce6186191b1125b85b8cb1942ac9112554c554c113b2b44148418213f18e6689f0d64448b18c4188706346c6189d1960feb38459812e633465a961212925ac830ef4ec9b92f12f46c398d789f25eb78509562368884f9962429f90f11b1211cc3593b22257b063d4ae90f2d64fc88897a361ac5592b26e3069098509d94910e2ac83494528cb64c5bc21d1b28a236638a5141242a185496e10e4bc7a8b72222aca68a564c46c631411cc658863121ea979272765dc9081a4558e652431cf52f627c9da6a0e6c2831d1155449ca192f30a2046507324e27ccb11a5641cc31cb091b49cc98aaade18e7a84fa96a08bb91b21e4bca589d2b24eca55cc5cca48cb2224bd3907306714a6385ba1e1946088793b494aa82750f32c2754512526aac8504c73d414263a7218e4d51110f18e44490a3613f3d44095928a4e44889d0751ea294a289d26aa48b713e50c7f30d3d055aee0d25790f13d1524348d0c127c52c9f93b2b24853905495ea0887a5e30c931592824446096f40ca7))))))
(br 97
(br 99
(br 108
(k 9 26 0xac8412565144945d264b98550ea1a4b082095e2341e4f501921429ca507927c29c9d1762ac5087a8652ea294209010552842987113a10c558af0ce1e46b12941c07929ca091a2bc808531060ce508e508228a2949906521c1e49386b1424e8728791c41023589d2ac1390e61fca513a2043893b1ac3c90a0d65d84188711e214b08ab142598ac8a54941b4a68538ce29e8d84695e1c42647910a2844ecf507f11e214a509914e728294a14945d0395592647a87114223c174690824944e88d3053d14b14e0d65097524a2744a5412de204a38528f224a609011f41c44e4a108f40424aa09821068f85994b08f1d481ab211e3c83390221430449c652343d5470832ac11e578d644453cbb08f295130a086d2362bc3a9661112344d43994a0c4268750f223e5992724a2ec8f05094112b4d48d03a294928888ca41c2847329c284ab079104288a08fa087284478b3204214409251663881c499282ac88f887404cd)
(br 128
(k 9 27 0x1d4ae9272366b4be94d13e484af28e52c95857ae6ba90d30213d0a79d24844c97d49c669591d4055ada565751d5c534a27c21d0d5244084ad812faa2815a939490ba1ac398c11325657521e27c155452fe19c3c94b40c4f4451456148f85089d1324f52901903aae65645643a95e3e84c89f47c1034849d0e60c438b2a2b23685389b11e1146907d0840fa4e8696042e64e93d29e1044186a29e2044388f0ab94f2b61c47513227c8fab252c508352b4565450af1212b45d881a262e65b890a3e13a3f9490ad29c29e44ca12925fc879362963c83394914e4081fcad1c426d590b31362bc3f9d22a812449d13136184ad23e13e4c94b0993a447c8113d2b2a48ca9a81554f2268884e85688353c3283f9325040ad52c5506715e749811324382854f17413a5785d13227c2f8ab32abb890902296a284e8d615e29ccd0a094207657911296204ab91f26a4785788715aaca2a13230a478cd1361544e84c9490af132ab8ce0fe56c4e85d0d644c90a062962566691f2524d43351313a132c989f21e8886685d284a5)
(br 93
(k 8 21 0x1a22961c49490e4f410e4d8c214926c8107f17d23c52c9f08743d1153c139272c641c15453d112744f8189020d6ac87f1065b821c9b2061cc3f88227a538ab075049444a512724a2c640939055444728ab17408f58c4f4671ea5d46b29e46c2094214a1420ce9e93e0624e84186b21414aa7b1e5fcaf88886923c23452872a7a53c2a9ea27aac90350427ca188316e13a13aad9752b2479270fe10a728ac8b71ca55c175a72220ba50a9e26a4a51b48442aae01c1185b31e03c0f95905e5d4889031562944f49f1253d41f81949a93a1b51f11f61d1300ce9e95b242184c691a4785521e1cc40c870671fc1424792129e26c4387f45429d1f1351f426c8107f1365282496e2accd)
(br 83
(k 9 27 0xc6a22a492126a27439852490a3ea592728a2aa52c958cd4e41949c94b20ebc88f8f52ae4ac9c8e524a434939451422e2839750ceb7890902242609611a71791424acc699a27c81a8221a4e41d52156449426c609255e4e90e9099334b08668f218283883a42ad8ac84d8822424792b08fa6a568ac89e3949284fc3991f2362b4bda967a85791f24a748509322ac2b4ac9820f2a2872a4e94af620494939292444ca85d0ad27c3a4a591a13b2b4949115dc1b4411215b4c08b91420da938469362da3292b1753d42849928a11123c9593920e164505490ad2647495908f4844849b3343a4a2a362421949491b20e4ac4c87f24e4ea2a1814d4236174752844ed152b22b4204652aa494728ac88a8d26545689d24a394c10a14a4284b892b0ce46c9492351428539081142102338e513a46d410c08af6a423cb989b10227ca198d4ec9c92523e394aaa4223e43cb7a222762843591f09da42479452b2528478af121282b688791a49c23c88a7e2ac4449b28a46cac99a0c22843c83ca221746082ea36104ac872a820ce284cd3d53d)
(br 78
(k 9 30 0x24e9085a5214d4a69253425e4b790d2565845845789094227e13d6f24a434528908f210c53ca5a3e948908d612b6a4bc955286524c795720643563155304524d114b19526aa79532da48c868a5ac6584aa8a544443422a14a4210c55894ada49c878a50f29c8ca8a7949484219614ec26a9496d29a5845c583276554928ab14b524a19232f643435ab6272584439155144fc55caaa7254c5291126a56d130afa2a58c9d93f11e286348e52725144f82530230432e1ad950835545698d26a534729250fa9096d226295410ad0caa9e6a4d389f2da90aea2be20c8993b2ae24a55c870f26bc8191b2fe2228f88f94a222ba9431563049194f292a385085b88206615e4e4899422142386b1a4444791020826885793219423c8316d0d25589f01a44f10e17cb70d661c1a48f021604c692527e1fc9b2428a8d23a86d21e2ac4f8991061e44087f0695848f9a50ca6149a995222352aa8852724949495a11e3025089b05a584a485ba721e4689291060c840835a92a284552124a608358612953d)
(k 9 31 0x1e414a219631472b4aa8b90aa3d4a5a2208e6883348f6542e4e909495a4087498208f2bc238751062e452823b2a908668e92422145247d1062dc408d11723045d13f08d2b4871590ad15e0a45317269c4e4a58c110a5b88327e51c9f0991a220cab13908895e13b504579112b4cd25211a358419560ad1fc9b0ad27c1328890a11a1022347f21c2b24c89b0d63358106b26a13e23c873441a49c96d2ea5083f8b3142504c10ad08d2da5083391e0f45bab62042f84f0b62da4288318214220d950af47c3f88f89226c7513e143284ab16d0d227c4788d1741d4689591360fe4088607315e3a8ae02ea7e17c3f8ea0691d48d1841d4419432ae41c4093f0be2ac2388f19a27cac83a91a3598148452c8d8a5a7e3449283309e5c8468c10c123e4a49c9490b62ac8188d08f8694fcbe969236508ea142564468871064a44293260426cb71212e41429a8650c21acbc85924a554ae86d2925b4ac981132ba81a4c127c579d28a913))))))
(br 87
(br 148
(k 9 28 0x4543e875282304508c50c10332c44385518a20c0ea2ed2f09795690862a7a10a15ca50822c41b4e90fa5082b50719619ca70ad1425b85888a2b87511e0a42081d09a1142c87108f1b43c8a51d2194608ad2021621423a88718a1343c8ad0ca418a20b1294568fe12f0f2a294f24e3acb195916e14a14435a026041ac871013a4429152644e41e4a526a23e7a897a8a4043f92701153523d211591628a8929153a45bca29630f21ea8391529c51436471202444528ca2025bc588508b124210495976294658ad0dc2ec852347704124e264b691527425e364a1050a5e3e821cc51761143288511a32c568931c44e8b389a8fa888888f206b23e97a0206551424c790ad21c628855641e4439ea4541f419c8714220e358468ee202568978f2908978b18e618aac8cb07f49c1e8bb10a5045094a1961269798215924c808c1142314e904e90614a5685290a0ca8889926a494758529421061ac190d93d42140cab228a608ab4f49f0435011964448d28212c2b8369821c40181d0a71d250846d2121c454370a21734bc9f09c8f21d49784d22a27c218872642368a8c124c1fc3891128a2848507f12610e42a3e2de5745091508749cd908506521cc52cc21c6c90f2c62140852114e104104c093a24212446a4e2ce3a49594f1b26049e9415844843e8a2196ac83e85525e5c43a8a72b26287485291e2dc558478a705a504959ab23e3a89d18a154b10a53024c8c08b3a82a282c47492107250c8d13e514558cb27a29c2089930425e5894133227eb489f9d6104c0853ac62ecf5394564504908419412dcb08d3a225dc478444c2a4223d5b24a57d6f14f43c4854926a5145651f0a51322143889d182284908a991e0a54f5a7282494a484848f47c126a789d176339453ac6443ace94ac524395a728a50419cc52ce93858453858b065343955b10a1e4ce887176525272224aca28ad50cef)
(br 128
(k 9 40 0xa78cd07d19451513256104604a494f2c64ac8f8978aaa2827a6a4ecaa91a1344d48a8ea1045146b1d20d63c84c8e91fc264a28a228a23c5708a95728a468669761043c87d0fe1142a8571d21ac691961134348308313248cb18e90f215c5147329c0ea478cb21c770990994341dc832ac0bb23c23d450fe4ac3c8731dd6112f46c44c931a70bb0d2234552e624c3f88f0e64549d047d151dc38847a6a20ca192b14209e5589313a46c2a96207f23c438450da1c43a88309d8e6538992b410e3b89d3140aea28cd06b0fe0f48f1562eca50a501a48f585350f215a8a85518a20c5bca114e9082b41cc994d4ba9551621d462923145294234a112626a554398cb2741dd1114146c5149da2a0532746591b4850309e94515c21cbb11324c9d85d8e629e8f89d881a1e3589d92723e3141fcbb5bc40c8f92b053c7d2ec8f8c54bc21ccb13c1f44393b23e1acab0870792b55d13d28a8a8e90279432fa4e8830e63043c8ad2b2234528774849f0a29210fe20c668e621c264ad18244cb083a91a11a1d43103a94e5085289ea3647c8992b22a9188d92627c56466913434629660751350ea042419960fa3f93a2cc3b88f1155141c8b70e213a4985552f27a282a2847a6a454438212645044f5452b45146931a132306ab8ab2da5f4a694927a484a088310e1623a86515a27d59095afa5242ec3587315a9a91524213eb784389093e4ac1cac22423f833a1a2c258858a365645b8690e21dc19479154d1)
(br 108
(k 9 36 0x9c94920e5843f88d06226a898cd2561f4b78a116f25e869610fe27e4bd5b0876349281ad0d2c259d9115b5bc9589a892a72898a2a3e26a3c84388d4f49108d13223c47d3527a5085089214e2845701997d2721d55913f335151dc142514ac86509a32cb08830fa21c770d615c3f8a70f224c524990ea3988a8258a10e61fc770d226466882125244a29490fe1e4628489322883f8a114e20c248210aa1cc628410a28e646a8205087a3346b0ea504108552260c43e88313223411e508ba1043c94a1454f44bd2522a094208791266089a826a1347523c538ee054c28251ea4f42a8a5159494434732d20eaa096225e0ee86a221620fa444991144e4292a295d1962446148f139434ca89cafa30aa684890d13223d5919f5843151113d1341423986d50421a9c9112821353f1dd530468b114a4d44d51121a3b8711262c8939492741f41dc6b09e3d46091126a2c62841794f1ea49c5d90e1228a85090f2224fc4989118a32c3ba7a21a2b89ca3e2223c93e0ea27c3286907721c47c910a14bc3f8a091e0daac83898233413c3889114258866891524284a50710fe0944e8650ea0ce9784788644c158732642295620e8d811e9a9452444f89321a5d43984345d284132495392a62851313524a1747109a9221224bc5d2c62c64949c91f1ea1242895321c39ab210d21c9c98a26a888c114924e0948887d0b21ccb084526a5284f4529352a65c54923e27c4983d2223c8163194b090e314889672445284121aae83c846d4921c108590e62844f8c1222435150a1334b30a70b11dc22621ca79415644186d15627c12f0ea0e88728658ca0ab21fc2c91e1323e88d14a0fe20c538a1a1a5889d49c4f4ad8592c22b258aba2b2b88b7ad221a1e8a089d11a39892976047a4e27d610e62ec89899087514978592fa9a8478414e408248859144234710b147ce5)
(br 138
(k 9 28 0x6089108f5149f9270435bccd8ab07527a53c5b88d19a0f4bb23e5bcad9692825249d93f54ca288728423c990f22b4234234cd083444cd8910825143c8fe242628479961592445094e10729e2b42b49caa6908790ca33421d4540c15654c538ee7482dc5697d0ee3688511a3d4274911820d6328558ba26432c7909156432d4513d107314a11d24f82349114e28a439350ea4845687308d1643351103b1e454ccb0822846296619a1491d4759633025144689e94e24c628ad1353a4508a99632568883fad2599830e913d1b05643c8750aa1b477234a19350a121c6288312229c4e91b12658806b1d4a989fa3643c9122266458a7a24649c8f8872565249ab020d2d4891ada1234f53906912211e3a88515a2a62082e9422dc9aa420478ea48885082be8274588e6242559750ae47c5d87f0ee60c32c284851221a42e8589561dc9387f21c598b715a27c3c91b1542562c51113d504f5149514329a20821624e4910832844c8c10912cc4e850aea2924f89c9a25a50d)
(br 134
(k 5 13 0x12f5752324a4fc9a897a4e51449d5914144c668889de2cc68985)
(br 143
(k 8 28 0x1732b644cab95d14a64c5b967276334ac87105b2c664d530853a42757d09e93f4843895b2aa0ba3b8b30ac87f23d5329227d25062a92329230d58854f42149d13e2946584298a888428e50ea4942693b2b21e8899532ec5bcc895d2e62ae3d46295533e1942eaa62de4fa5e4ac53c9d8be9790b1494498d113a694344e50911423a8beaaa25e2c43a9d64799f17608c38a721392743893f1823342b2624910e23946899527e9ea8a1452424e9691d25650309da421043c93f2266446884d2221c4ae8cd1d24f4589594d423c5084f54912f484688ba2b6838e91212c4175030bb48c14a335790831d4368871221427782c47720e2ec6891e5143ac5da7a40d3903bca155c9182b20e4fc7485f0ca1f43f9033144fc515032c65e49f09132c32c9c885274ab)
(br 162
(k 5 20 0x6057156c5d927256a491b13a6242c85d9823943147108a34432d3f4f4ca97d29a0aa9a903)
(br 88
(k 7 31 0x1561563953d18f28616493855a82604a987aa721342c8732a60f4388cb2763443c8a71ea16e3d4908735047514233446872b7208ac28e90a11ca1d4a521e9e82ba7a8911569ea224789e8da1354f51b14103c81a5211225047519a1824687130a43c8f1253a449ca51a21b4889354f49594f3bc4944e4509410e6344b0879106234489110da9e8ab23632c9d14140c40cc5)
(k 9 28 0x12f2744854114f4d415448cab961142295212863a8a4a4e1571dcac96324e65c4e8f530a50d2503119648c3490714a504a18e52261943887d0fe25e504a193b2924e927143444ac98a0a4a422744d1a25349d9873264449faa6176538b315518a3d4668a730a8d89a92324e4fcac873276818929d21560c12342e91e272524a1085142128584d10cc394a50ab1041422794e03b27e2e9134440c149ca78eb0e2234888ba8d846ca71ca2844f96915a264558428e6438478a72363444f8ad1fc284428750821442287f14a4d42345910e29c5691b1666686591b2761cc790331423bcb489d94e1fc728b713e27224aab956176528790ef2645693f1ac2ed612ce53ca983a8ee488b70fe1e42c84119a1cc0691223b9764682094a46c6889f15329e2aca193b2ae5cc9f8b3236344a115a908334484ef23c931270a12ac4985590a6283020fe3486295710a1886d157294395414856f2f21ca09e28ac205927ca09792922643c90f27e4e553072820a424e56d344394b79490fe69c5598b29e54c879390c527c5d922087244a109f14a50c328eb2ae4bc9f90f1a24ac9aa2229e8d93a18a122478c10a21c45087713e214559d29e85d52f09d19a9a83a84d31a314772a626a485851211a27293f2760911dc629d31969285d94e2cc4951b0bb40c74afa13a0c15bd571a23d413a728312b24d46894f1424ad2731621449c9f0ef0f449d391212aea984ea1e2ae7591b19a1c44d42ae4e95929229c3f94f1822345286b0e262c23ca14f43957d089a7a4445293520e3d4a192b14234431072a4256d531631ea8d8274e54e44f97617911a0e44986b0fe2146695d4f42c8b78825243891127227c688e919410a09eb792725658c879392362849d2fa444ac98a26a8189c8432cd83)))))))))
(br 119
(k 9 23 0x13a13a1251a49aa925d42925388525e2d8e528a2cd3d2fa2e48684f897939274c507f3344bc2046298d2f226455aae4342988f10a3b8a394226a3143ba520cd51cb11350812723949a872a7a61c9787329e4ac29c9d1633140849aa420fe6344847728a1555b55c4d458ca6935282939392a62c6434a99391ac9292b0aa21a58ca789d26aa38ada5ea482754924e504588712b22152914524a334ce98f2262c42ac5383293627c508ee12b2f653ca28eea3866a1a282c08a2a526089a89f1362dc4788518a4aca793922663453d2f2de0b72753d0554a460a221132c69c8b49454f4a99352b64bc4f56d05d0d632858c9aa8a32258a560ca24c5885514a66823a522524e55947cbb088a6a1fc499812ba1d49292728a334ac8bb27628421d272748694f0a751cc3991088a7a4ad752b21744989e9762562ec4999aa48889752c42ecd109d1762c4509812224a49da721222922ed3d2ea4442e8b131452466ac63950f14a2b45893a284a285289124cae9632721562751f139252bf8484912720fcc50851322424e88724e5149c8ab3940e69792911e4eccf85c8ce4e4938a127c4f44eaae05d1221d4508ab23c568b312b27a588588e513c47cc508f17c4449caae11e2cca287309115c2f87e15a4fade17227c438b115a52d471291dc23ca58470ce3024392310a2ccae93913e1dcb71110ae9562cca695528a184888a147cc102b93a13c468a125653c1825097509a3946286716e51c4895927a3b8478fe2522929e8e523e3049f05c8a127cab8830cc4982047711a2443f89d1042ac2189f1ca24cab89d29423c3f8e518255c509625d8204bb1624d44e545334eb)
(br 91
(k 9 28 0x8d94e2644d88d9620f528a2841fd1520229caf92746c1fd0d0ce0c20fe5eca71623b9822e63d4e51721021fc46d2f22a52c142494809024545f02789353ccb2264e49d91106590e4bc899732224ed0d14f1ca4ec9b0d64e8a286689d49c8f1272422b4509452924e4368b31061dc4f4a294924c8882049d4a4358cd11e454850c10a71fc46c3f93a29e6686b58c10219d49276314659012f60ac1b91309e13a2d93e04992f3042e9024543e93525221c2d94e19a868cb0b32845ca921ac588c508109f24e1843f89398a1028a90d52460840a5e0fa589752742b222a9390246ca69351354349483fb025ccba82753b2e64f89399626a27ca118a8084bd2927a5143d4c122a3346d13d196728b08e522a4bc8512f1664d4a39294446885892f2224f45987f10a56468a728784081ac204870c62f89491e1fca493a3349c91509328a5849795a444252359271261fc9f08a91e3b87a8a48fa60842915284334568812921f4b189914227cb08b90c146c429292cceb23e22a10216c3691a1267282d23e4443a81f03b91a4443b1ea0771a2394930ba1d4318408da5882049b22218c8785110e1d458a1a1ca1026088f27c2342344f89b1dc3946d0ea4348d8589ea24828a4dac63948518a0762524687510a46c419570550674bca790213eb188da4a3d43051f06d2c62c43089f23ca109f13613e2d88f0da1d43e8a7a5221c8988518a5a4248428a21028f840893184234f509f10221c3197518a80830a72202688ca05089e45432a9e184a29130979420ec2d8ce18c3a88507d1ac2228690e142444a709f47c5150f06923e478a29ca05553cd3837222214439232721942391f11eab897809e2a87510a69c8153c9b274bb)
(br 83
(br 93
(k 7 20 0x4f84fa423384f31e24443872afe14283890a3e2c62190f484919352524acbb92720e1d4528a12065bd1b04f91f41c6c9111ca478365592424ac2850124e2e48d9392524448f89b4bc282729ea0ce2844bc5090f25213c908a52223d491a369e8508469631744799a20627a478e52741cc3684883953d22a408ba0ba9082e8ea122174508fa20e4788d943136b18250488ee6684888221a0e64f93a3d4c1)
(br 108
(k 9 27 0x16f0588fe27c56d2f07352c478b0a7e4bc8127251453446b222ded5861162604302a08b3a5256ce5145282608a0989404274609429ea4e252c28ae95b0ee1435849f8a2ac22c29290d244469ca1ca50492915304be830448a5e6ecc983f0fe3b84f47f2c42c23990121d270b09822fe9fa4627a57c9cb0a21a494a28e513e5bc3ba96047a7a524be92328693aaeac84bc4301794526a32cab8794f4328e652c4bc5b2fa4349fa7612f202584504a49471963b94b2720ee5884fd7b0862342ad9312523ca58af96227e5093b06d0e51749c8b114239a7a1622d83c93a9386b5cc55c5057f4ac838a286511f234b082e9623044f9ea2b22c23f89f2562c43b852c5888d1322ac4e93921a21c728fe27c3ba7e41d6307f2de3d4478174a587aabe2469f8fe5dc811674342aea294124e978a29411ea5e421d6139424a9396725e3d467047a52504489622ce2c24ad4b0ce3d56320e8d8b1827a2e8991fc979024ec7a9391961ca1629393f2764d45252f252081524612722848890113550c8f14924a0ceb0afa09e2cd1b161256ce89a8d212b494be94d27a1748891530421c3f8671824ac97a1a0ca1029e92f2724446093a2ba16c9f93b2c64543989d09386d0e61fc46a7a4442e9635bca593925621ca197d21a4fa1e0fe01fc8f18c4fc5d0ae21e8d8932cc3b9224042c88d94204a4387d08f2c42488d07726446cf520e66806551491564b997527207f5154b0e60bc27ec299a161204f51621ea5052f07f0c627c508811625843b8871ca32cab1821ca18c9d1590ce4e45291f1624bc4bc58877196558559323342acf51820fc4988241c52c978f52ce2fe9290746d03)
(k 9 32 0x1b455a7a658c525e5152713f10132c5689b156604ab94909a15a09e2088f2722e43a88d136348ce264438508339450d29e9670694bc1585b13255c23cad25639a4e1ac9d1264440a59964f8a4a5e56c9d40c4f43f16313e2f81949d15a48480a3e2424bc8f865050a7a4449489f06716cc289d897a065690714547c4d89494727a1ac438728e6454d897123e9f8399324e92b5b440c2d93512651439ab213d16727c1022095a102188e511e26458d1f274ac8fe1612764e9071364acac85d1628682021a53d09a1245689b0fe4548188711e2962923153b22a12f64c81a4e2064092b27c28e5148a93e9c840a52276868e52742e8b12b2878b3145206434771ea1961ad29a878a12c62749d97512549caa9150658239ea164418550da5d4349291e4aa8ea0ce49d472faa481dc794041e4250791ca2082923392f0e69e92b24646c46cb08ab2b67a8a10fa2e8a4a1a014239a7a93a5ea08948730ee3d44f4912c44bc4bd1b2461ca948b12821dc5b03b9611e40baab88f13e1495bcc59014bca191b2462b53d0f52c486886a522747f10f27e274979290ee4ed110b091e24e948a495646c1b4a10b624ce915913d0ee20458a4e1e43687d2c215a8083b8ea2b29485b2361274f4499ca908ab87a91e8f89292109f47c809610f224c8da066089f91b27619c3f84fc50a922b4a3a8a164af9432564bc2cd0116d4f49c8808b32724552714924e4d4a18990ae51c4d8f515a46d0f1470ca8689c90304e47f19cab12f24e8085707e25e8691f20e3b88d93d1ea47c3492714213c5690723ccd)))
(br 79
(k 9 28 0x4fc528e50be1c44d8772764447a86b0b0a024e49288d0e21dc4d87322a2450309d47c4988f08f18a49c3f885079244ac89b0e2878a11660f527a9f88311e59c40c9908310331419cb32569396305352c2d8478f21cc498ba9632224fca98932525284891a274156818d60ae40ca10910f214a0e92921a21c14c8107f1c4294a11ea13d0f36410622a5990124a3f90f07f1e4174a113a21ec1855a8e3a48f90322616643c9330440420243d450fe58caa92124a5cc9f91128e2149c86542d26a8a89e890a2ab68b6843a8a9493a0fe8f9591113d45295a28e122264454878ae1cc5288f21a4e87124e3d45097208a94127a5694525e4a42066588f2949d09e17413a358a52a6584a38f505e4fc9e83395a20c948771fc19652aea121274850732824e4a29293940ce4e92f2ac5088a966126284a385d0f249cc13ac1c4838531111b2252a592f24a1444096f22a404214c519c4a41b42491a314234853942341d95f0ae41c4792503e2047a8c52841dc728650e60ceb191f2941c45592211a2853d21e13d1b24448d2da4ac328ab18a10e489152022957501cc8f4f4838070c659c368810b624c818530851024f4928932063393a17d14259d632ea4f49394f25e5bc8089320647c72a4208111a3394727a0e28f8f544c1c4c11b240c3291518a2044e96319c728339823d48f82f1220ca25e338e618c2d8978fe11a2042d92b2c63445c8c50aa1fc4e8478e23d43186e0e219c7a91f01c484570b909d23c8710f1821c44717f25e44cba88f1ca4d84686711e41c349492223ac7a85b23e0aab189d1ac4f1472de19c21d810d940c234408a50ca808a592b45419d1109144c2853d080942454c113d0a13052108727a7a8b1a3e28211e6c8c121a484e5174bb)
(k 8 28 0x2744294527e4444c89309d46c3684ea5e4a4489252b222a14219c8d8632ec2a83f18a40c0ce4da9e1228f8791324fc2f85d96711e4bcb793f12127e8d8589d61764093d04f11e5092917b2ac23d3b27421c1954548727aa08b92724a4ad41c23e1025d87114217c4c8479624e50728a404cd05d89d1a2478991565cc6585b2228688525e5ccad93b23e07c30833942478a4a1a1256307a204268450ca1f44192910a3995315616c628791322b4818551223b85d85889d10a2364785b0be1e43393f292838c528a264559b20752c44950f1421b49d9450773d4328250752426684da4e1023c9131323a4434ab0a13ac41cad202274c10499622b47f14a0fa1323c8b11ea16249c9793b196434c110a126404338a48b11ea404d911b4444299a14926c1fcb120254c4051b0da2642c4932521784990e5980a54f4d90a61b4b68651962146889b564e5)))))))
(br 117
(br 99
(br 123
(k 9 24 0x6253520d3b27a45411e39ae627a91a4246cab84e921554a583a5215346928e4aca28348c4a424f44ca922922b45782c9066881fa72018d1f44d3929248c608aa94910a62cb59933062b4b993d2469092b05ba464588f9560d64ac898e612b48c8f88f4541ac8327c48c908c113215c3d51f33620c2092b29e2bc29a520de132438ad0b63043f8a515e0af20c8b16e1cc2ec3993e13e0de458af16eb98bf8d611e554ad8130660fc21cbb29e252378b758c2763997f5dc28a688a11525545b8811824d423e9fa421065796b0e63d513032a424a41bcbb0a913c7489d98246c58cf514a3191a0d113d484c088111f564948c125646c8d04387e484a79425cc1fc7a96e28aab9610853a43d44508d2bca48ab2cc252a498333a2925cc388a4a8e5a45694b1a28a8651ca294aa85f4a1252294aaa7214f3124e4568d132a5f48995b285452ae0b31fc568a50864f45d99f2ae1cc4389f2de95821c5305323c9182f9663045595e1429f8bf8c8a9e524a697d2aa29eac9752d2252a58c12c25749f8d12ae7a84f93f09f15a11c4588733e53c731569daa60fe2a4558d593e0ac17c3f27ec097313e44c9e9a91a24fcb092b0439664fc6089f3d47287aa6a48c81149102238e993555c2dd3b14a2bc58c5b85ba8e27cd791326a28e5cd5f24663c57d571574fc2dd3b15724644c5995e1661165b8bb0e64ecaba9ecf88a8a11123d44c89f23c1822cca597353c3d53534e1452851b27255c9193b19c2dc5e4af13a15e9d8ab27e52cab890a461ca9c8b309f4d44c9293a541)
(br 93
(k 8 22 0x4784793a2428f82bb0e2528893904e8d640c599230e2174aca2a4a48188111e1ac91883156b189b2f209f22435a2a2cc4e95730e338c1a8e0fe1a45583d44dad664c3993e23c548319232745b90e15751c23e338a52de6853924226aad843b0e898a789d08755c10a2425741fa464e4ab8a519cc98432de54d1109d13ea48f50a52468f8b34f413e898899531129e889b1e23e2e93515760c7a95b14b4a447d6313d5d44f418d1f25221521081564e517507f11a2244d92119c26c310862be438b191e10e8f8b70a12accd)
(k 9 29 0x1a4a595316d4ec508559ca246939251111ca428b6a9211e528b69065142bca48294395814f46098f1391e420c72a422e630890981524319270a9a7a7a8319531325ac5c8a552c8904f58132a234a696d172184a5aa620c3187531e4d4a49d2172398448a587f5245788d2e62e67488707948c1845b8a914220441a7a242ac85285711ac78a09ea1cc8505711a2e4a58b70e6304558b193e664b6a22949031232263449c87a9422e420c8988b23c284a90ae1122c60a11fc832725cc409591a24ec6089091220655a0e4442246884d32621c4087e2429e83592110e5aca791126a4fc9d83b2524f46709d1069184e91e0c64584490310a264578c106b22c5496b1568993e10640c3e8990b610610c3c9031fc7287493a1d46082b91655c2b4871072bc8d47c18c2b4872cc66448cab0aa5545c84f16e5a4598af29e0874f448caf24a63cb78ba8aa514bf94f5044f422c7f4e42ac15c4f95d2e6578b35244f42a65788b0c244854a726ac3a8598aa2e9290a4842a4a4d41fc9a94922d4127215eb8857a521122894b5645642dc6912309d53c9c87315223daf0af5b45c8578208521bc8f90310a23c3991216e2da43aa609c8a618daf2063589f06b06b11e5787311653c5b8b365416e4e8ad10622c1ad5b0e60ae598a90b71fd750af1521fc5fc5516e2785b88b0552bc598a910c2dc23e8192321cab0690fe26c550ce4483f0d6194c08578a1214208310921844784496e2042dc8b0e65b41848d1522cc5d4846bc35844a9e1fca2a3615e5f40d2c09954842b8992da32a3a86105758926a5c46915a5a49c9292da5585089d2465b850935144ac827d530ea1fc399032041fc54c552cc2247107f242624b93a44445593b2de1ac8f86911e16e4680fcab88f15645949236508a933515)))
(br 91
(br 137
(k 7 21 0x9a8f52e655ccbada62a424449a98b2d23d4ab85da4e53caca7a15b5052f12724a4bd7d15f26a58cbe9110ef495471474e42bc978c5272a28284af8578c12ed8125e3d5370c52e47484e4d589ca46aa857a6a684cb9791414f4484c52b651c50854aea5a42c265a4e24ea28225453d44d54b19f55cf7)
(br 145
(k 9 30 0x8111e084c68f52722b41da7a1363289e95611e4e495858902194891725141027a8a91321945c8ab28a214cd05da826e4ce9211723527a93b2c2264a797926aac8a0a4a17627a45a221734f43c8af1322c49d98a1627482da208728d257cca8892561943a8939d211242846ac29e89098a4442a87d17258c929452742bc5489d13221ca288d196284e1890b5249c07f3154f1814f4ce96128aa08438af13d514f507d19649ca08658aa1d45bc939633d43696d142314b113916f32ce915d4452904852922249c9c9251d21029e87a0f51547f13b30457c6911e2522c41029e86b1ea5555f15e1fcba92615e51cb912710a51c9d0bb5149f2ae0ca22c5588f0892bcb78ad14254d210c657c1746d1a4bc8af90e10e54890a725b4a28b90a795e5b529035a4213c9f15527a32d5913b196274948750fe284b11411374ec5c9021750b12bc40a827a89d9391722c4ac8f20b15055712115d27a4584e93e2e42e53b1564a41624f99510a1d43287709e9589093d1e42fe4590e8887a8a793b22c889352be26e9099a08b32c9d9d28a89c89ea8213d2825ad73176454459c73766bcc398b172579631414ec274318ab176b3840975584a392728a28a57d350ab3d41265ca562be1fca392719a3049a9d211b3d4b19730b9214ac96b2da57c4796115694827c5588f2769e87a9263a49c84c8ba1d42acbb28422aaa88b55cf7)
(br 89
(k 8 29 0xa09522b4509150fe5889903f8820be669261262a86704988aa92444569791fc3783fa7aca9610fa1dc439370de07cc38672ae32c2e84315623d5b33e0674555f1362648b0b108d162458671562847512926e52cb193b2ea19ca28a13bc2524990a1ea4a52f0a2a526084bcf51621e44a49a92b1160812c48d25e498184589165c8670852b422a4d4939169082049310a0aca48b60612a4a293212b24c949820a91fca102188b2a4af9967b824cef19626c3b87f31424c9f)
(br 73
(br 193
(k 8 19 0x1354849e8ac89a242929b90b126c3dd3922213e1f497935079514ac96d4a42bce91320da3943bcbb0bb27c23c569522aa394d5ada2923054508d1762a49496d15a1f56127413a5081e93e8a8c508a8d64581444e8fa1047a8cd0909124586109d2b41f4992b215a5487b87b9524f48a92913247832cb0a424f822d29444082a08c527a27ca4a8a32890865472a429495515b4d4928779552964bc4ea221de6685ec9f454a28a12e53548515172304ab8b7a362eca28629154944c8455355242ec335155f41ea9ea5e26a2c44298d2fe5cc729153dc2ecb79494ac28252c3dd7d19a2e53524a1e4b491b2b21fc9da8e24a4546088a99a748ca94b0bb1ee604729155049e8549161527a8a79325245252f08d5649aa522a6274728cb1d481)
(k 9 34 0x8d14f2964f43d5414a4aa88d93d4ac4f5490811214d47a8b11722749f12b29e3489583ba9e2acaf9591eac484ea7626a53cacaae2524d5470729629c8cd0aaa42194b095729651c9e82e4e54a44f52b1391044c8a0a9232a52c409472563a85f5215d44a4f53dc4f5250e50b10d24593d0812144e94b314c098ab795d1522ed211416749d8f512167c668b90cca42b09b9121564c389ea9227a928292a795f24a90a364acb491128e18a748a392b1d2ab8af95524a4dd4b0e9176bc89ea8a1622ed390c39162744ec90a4a55c53d2b28a52420453c8b3d4234888f211a9c91b4544e427d4913d3147a9214bc2dab98bab026148a98b0e54ec669590ca242218b9121524ab94b2722e6558f528a51c6552b13d584082c09952568d9ee272314c291b10251ca58610a698a5b5411960fe4f8ae8af2c422c27ccb454454a107910e2e52519511aa28a5a2212b4f4a087b9595143dd4b3d40f52f0a69255bc60945282a485089d1d52954c24229ea0a7a352cb82513e1d42ece51411545c8548bb172564668ca1cad08aba7627ab797f31a21427cf513708a084588b90d227a9d9573142824ea565145d51106119a4844e9d21572922ac8b13a23c23c3f94f1e4509450a7916274d588f5045786a5412e24d51b14126a3a4a28af27a2c55908b2921dc8d89d4451513513552c8a97f2ae54d790811ca274588e918a51490a5e0af664888a116223d39090a7a13a9d84ea6a5244ec3a5215842e69d8909124d48f03491e3bc8d87f2be55cab0ab242ac8b783d4e54f52f13d282634bf86113553c95895a2a32872972115485393dc2743f84f1121dc508c117623cac8af08915e4585088f1ea54820545161222504ca87a2846087f0ee4f8458a993a2bcb9042a223152f0af8c217c548ca95e3048389a93a2be7286d0459726296225e0be25ea08610cc3697326a1d4ab4a593))
(k 9 28 0x2a42a49f0652ec3a84ac9f2744d4509ee2c262827515116314608ab4ec27cf513b26e48426c9ba8e4a47a8889763dc508c52c452427450a2a3dc2249592957c7789f28a07f3dcf509b1ee478ad1292c451d110588fe21c3d46b1322b48891b11e3bd5b08a91b5248887b9de558108872be5643f8b108a1a4c50cd13a3dd3b04f18a1fc588852563d43392922d410bb1ca90892a763bc6695915a9e85daba276ce8a59152ba2bcc513d0464d8a5ae61594f55715b1827a8c8a8a1574f52f07522a3d51112113d394628f52ae3a4888b92c415e9099615e2ed3914104f15e1fc888cb4844e9792ae4589e8a085c95d484234a1454c289e9ca2ba7a8cb97f0fe9285d91532c625612f2176a485dab25349ca6e18227a5049d023a8265c811729587a96f06529e9e8cb10e5fc9c91151c1ea4584789d181454929451822347a95e0611dc454a92842a4ab035952658a78ac9165fc77a8e0a15241acaf14b3d4e39b90a7a42ce87aab21ea588379965d857a5e24288a520814845d94919a2a42a51528e134a59450bb4e42bd292ae1526589488f16216ca68cd0c25fca288128e55c23d392764584f52112f554bf9631965e4a39492964e4a29572c2348589412925ccaa95b2c24ecf51de15e4bc8a84ea9e5bc53cbb4acf704113d09f4ec668e928a2c84ea5233a8a89b12913a5d819ac2090a829d82d9761dc568550ea495910558778662a44f90a0ba3b84f8cd0b427d3b2fa1a43a8a393d115490bb0f74ec3a4e519aae84589b18a2ecb1072a5222c58853c8b4546285488b08f274f709d10e5d996176242949470d22c47b981304454ad9470754a44a51b1823351108a9ee2ec3b959092a2a668e518257c9e83b88f52cb08b7aba29e26c58a361628884446527cf518d53)))))
(br 87
(br 123
(k 9 33 0x1490b7a562ad3d2aac097754c4f48f2da5a4b394f19657cad8a7a5e22ac589eab25ac8f88aa76246b1823d4106f2a4a793b2b22b4918bb4d42368aafa11b4d44e959246614b593b5845044bc9195323e4acc59893a66e4c296b4f4b097d1622364ad3529aae9130931494bc589412fa58cb092b0a7a2a5051b11b2c250535115274899d230a5ac42953256284dc87122648c9e8c15144acb9113055a26c8858c5bd915cc5293530a2ec4386b0ee51444d6114d1a4b393d48c2c2589062cc568abaa61622829187e2c22ac6503f27c126b59411424f435847aa620c55a5e2fa564a79530a14f4a29552825249a8a0ac21955d08522a3945089128a4d43291a08f47ccb0830e22cca689314d24467cd12c25c45293528295a720330ae234588ae9735042a44c8ab57c574c2ac2282439350a15245323e29ec181bc831ea16c5d86b4bc4f823cb10b122c22c5c88f1d23894505f60c225a70715ac2e4b58a92925144183a0e95043313e19317d2f0711d4be84f8a92c25248d9732566092606b15623c8f8a6106a7ac622a2ec5087507524ca08c12cc64c2a6c9a7a58c5dd2b13e27a1f961236455234a423c4989e89eae65b4a7856b3ea988705c91aaf84596258cb3847ab60aece847b1e2c64e4dd9671825554915327c24ca99cf5042ad35034ae666ca79832820ccad87711658c65c8312321c5c9530de27d3b05ca9e59c9d87e31e4eca08a0af64d4a695917656c2cd5315d1ac55a5e19f2faa984393a59c9d8b107e08c2188323e1bccb0328b8a7ac08a98ad90aa799d31e3666bcc7a9262cd19832c614a949671062ce91854a6a14d5252f46d21)
(br 143
(k 9 29 0x2acbd96b40c4fc8f29e4ecab99306759cc1855ac62cc4192312144c56464d49183484419131669e8ab834a7adf92b08184794f156bba42284919572d2344419132744f43c8a151402c22d214e41229f903484629150da2ec2448b0e2264b385d0de58d771662849188328a44c9c9722ce2ba5bc2c91317230459d771a459a2225609e609214a41ac44c40d212722229184790634929166cd81d5130ad0a519c13c2e91e22c65a420f244c9d09d15d1048705759c5553706593a24c459d22224f47128a0b91bc5149d284302aa93d0e2284b8979322444911252aa51481982312224485ad27a4544388b2ae51430471139245592345641ad390e91a21a288b124842ac2ac3baba2de4e9370711a2a2a060da1a2da9260ae9260e25cae22244e89e9a225260891155484e5075121574b30b6a52554122ae92662c9d8ab0ab0a4ac8b326e44c0ad571132759f1032f62062e5391664dc948bb28a156244499590d6494711033042e29caae4442ac89939142688498c11222e440ca10a629e599115745507f11240cad4bc07124c22c8f15b14d8b1134dc22c8705358c818bb1960ae24c62cab9564ac5da4612f2e489a2216c1727488f2424445487f0ba3585c8ab13b24c6f08f2743d44490706e16c4e86f0d64182b8e91ea4fc3782ba4211e4dce513a1a28891509d2a481ade1062ba2994f2e64ac8392f0de25e2743c96b20e4fc4e47118249849ad20d620d6318308b24d214a4b105883f9069488b22a2ec4e8bd86724cb98419560389062b4a79492422ed6b58c4bc658b1a8a445130b113a0cc1e91517662c55a0e0aaa42494a291507f57c338bb2ac568cb1161ac4989093a818448931060bab584185d41c1ace9083124148991032b405c3b1563bcb984e8b10d60dd6317613929e5548895f13a28492a5e89858a4622cb90b90c14a41747f0948fe514570f22b4659152cc9f)
(br 138
(k 9 27 0x4e410e29a820871322b9662a5371371e4b88a10918cb4f49593529e5a43c93a56428254c4dd491235bc9a94f4f415c7923c0a6348b311a3d45694513a5a44f48746c28a1ad6758c5c810ea99392929e95606e624504d108a1e4830ab13a5bca79371728185754d6f29e5042288d2ba55c43a7a5a4a489ea7256c9d96326a27a419031728881759b1962ec218870d660c5148302ed534f4ab13a58c818b91bc02f34455865302274458ad1529e8a0a7253c469261562e61963593a41c958b927c22c44453d4113a234b195d1720da274b894f06d5055526a9186593e2de9d96909f4ac4d50316f2ba2a6ba9032ce4d5370b982913a5588d1ea4ac9a9522463625cab25884e4b12824949b94928a9481480cc5316624d53047b121f99113e554282c4a4611ee580bc9a8b30eec495515426e2e88326a5543395f66c10ac088f5745cc2d6b98aea782085d0b123da70c38ceb3854c588870ba2cc8f13e155b50b914f4a4292b595654c9bb3e08773c499a71ac4dcb782b8ee7244f95a035b026a44ed6d2d24e84e92222c118430651bc419590574a422c48966166479961372a63288f25226e438a78961265c80bab793954cab1062ce4f89bb1e83a4207726e4e55313740c5c9292b222c24246845aee4d423d8913527cac85cb2246c910c50571742e46d13940cb10912e246c5c9592524d549045a0627d6310313a4f4a48b128460c8188393e418208c503fa4227c912362b4508992cce9)
(br 129
(k 5 15 0xc52a6b09712b25349a9492765ac54c9d8b1172aea4226a8893f141514b98ad)
(br 148
(k 9 26 0x5ac4f490961604ce9110c552431477a3627ac28438655642e69094926e6156d1ea2b2928508c10da3945740dacb91658850a421de1dc4c88d13ca489d3a44f4c0a8a16229aa98a791e3a4b12a630454c8f28249443aba19c839491074842ba534a48c1242a98675ac1ad4506289e27a4293528a2a61c44c8c128a5c48b08f2a51b045b5219c64d391829b9261421162824445c88724c85136162279070ee0ca548bb05358154ca795d2be60cb9a72326a2a56256326bd91b050a8a2428898b2b2304588e554d2f0b109d41c9788b1824f81e458ae622cac8a94fc16b494ac86f0da1ac838b12421ca3a9bf54cd395f0ce0d63952f1394dc3953f06b1dc458cb10c4849c9452924456308f2b6484b586289f24a514da9111ea15463cae9ca1dd2f0c130627c4e84328a23c358e92b221d630e52ac0624bca916353d1b12b139256c1b662d677833a7e418b1813cb114f485370b0ab29f858a7246cc89450a5332514394c11425b424c8d18a2a44e83d47f09e36e729352c4284564490cb1d47a9769e85cd9312153c3151b2723d4a2a8214f15f444b09412363bd3d0b5a7a504b19592c290b062e663ca28cb16f284a09834941ea9ea569189c88511626c21c4913e23c1de5d91a2425c8991423044e5690a15143bc628ba10a3c82ec870aa158a9a7e1d256563042a4261c9e9250e256cb19931423046592b5cc484574c52a42c24992146cb3)
(k 9 29 0x24c0a69b9a92b2494d198f2de61cb99ab26a9085bcbb2cc21d6309355c3c855a261ca3bcc19730ab44c4988b27658889a7e1210cea092f46c09e908712e2564a68b11227481ab48c571caae8d11062a41f8418de11e49823c9a9610bd590e53a41d4395370931ca284368d10dea9a720ae1d89f04788313c4f9ab10e1bc219690da22c20c7f090aa6ad93515224cab0cb22255c528f544c429221fc5887293611e6888914a2a45749c92100612414ca90da5246508d09c44cef2ce284226195892920a624491aa619c3f8852ac0a63b87f2ae1bc4b07e2464389f046a461184d8891423bc558661564189791316227c1f8d107523c932ec104438438de55c9792b14227c15c5d0ef0fcb30910a2302559bd0b08ca2c450b120ec9f8488488a91628d8ab48410e8d93f65424858842922122908ae0cb244484ab2aeb68162b6b129c8c482e90a224e90a91561249f8e9272528b989314a22d710b12821814e49f8b128256d37564c54f4654ad94d0aea7a564629131a24d4bb5144d4a48428bb4849b8909d2514b90850cb2262ac548ef1130c4bb29e24c282358112e24fc1c92b2ae58443855942176b688314a19614a42a2234432c9128a9e86589e8ae26c3f96f1262b44104190a5c46294524a2449a8f22e61bc4f93f2b65881a53d3a49d))))))
(br 101
(k 9 33 0x15c0d1194e52ec4881b4b11764085d97544cb10fa22ca792920e28e2c89e8ca49c4281591224c9d0448bfae24ea2a1761764e87a9624787292928403d1ac439290fa3d4b10ca11e4482303d2eca294a1622742946909621c2a88511241850434911274ad0bb2cc27a908830f23a4458a293a2c4c10bb0204b122aa3a6a4e4a2a064f822c488a51422aa454b111215c438ad0632ec5bc3688b16f2751312911e624be8479265146885715a524370bb2cc5150327d1f26e46c3982c4248810478d24e84ea8a234274850b130413c652064f8a10c20ae3048189113a41c439122cc8d8730ea2f85149a9392421769e91514a0afa465da524fc9d9730f222c5848f95a23c488948c11225993e46c9b8ce31409d1a44887d27217444c3189322a2de4e8872ec5f5290ce176598194bb3044a459a7e4f82753d28a4e4598c12b42a42d81f0ce3041d8490e61842185717cc787511613c628ee126ad83042242ec934a45093b0932c40c65891e162418589135cc2c45d9021028193e22a5987326e46c628de1665844fd531492ec628ad0b12748d8134276269531a44d48111a276689131273d4a91165146544688b1026149f91b24e3044f4e5272604b096d28a4a44294211a5988709d15c528c495d2e63a4268871293d4408892c48f0548650ea21c7a83d23c3c945116084198572be11623c3a8c12c44485490a1622cc9118a11e5086717c24c9488f2b60bc428498c613c3a99b14a1bc4494510e152458c518204f24c529760e64d4a292762427e0bc419272a45d93a09354cad1dcf7)
(br 93
(br 119
(k 8 23 0x93ac654c598a113d4e44994f1a22c49592f09ca7a7b89d55c9b93512b4a43949f0f74843f890ab610a11e2727baa618c1f84f2c6104294cd0fe2c63387ba420f754cad9212525d45d0531474945098330458cb592f24252c2b89320c284928c115b3344d84fa7a104b35244acb1827cab16220c2ac43093395391820ab23c3787728a51cada2627a13e9c8ce162ab84986f14b27d4914522659caa95b13a484a48c12964dccd84b2b22ad2f05d22655c9c85ca4256cb18b12cd1f15327a5bc8f8850ce58c2ad391725842752b12b51c2cd2912129656c398930670d6be93d2522cc279934d511)
(k 9 37 0x2722c2206728b941c4556b0de22650872a520d618855aea63c4a48f25e06520644c4a45c9ca0caac84991e4f81f26e2ad1f04f89294247a421155d51103f90ea4823d3955c2251351c224b909a1843a8c522a4f4ad87f2d61dc08d230ae10e4d8838c6172528830e609f58d2910724c27d2f10728aba881a6e09e558b196610440ccd19c24c53048458d7f19cb78589210ac838e527c2988f25e3141ea604a493e2053d2b62da4544892b0653942e4a2b122c49b84fade2069799f47c58c598732264f4ba96f26e56c9784fa0608758c4785320644c4899f47c4a5276ac58d570919272b64dd2119a5d4a593d0aa4bc5d4b310e1cca98531063f8ba12905d3d4b195d11a2468f93e104588cd11f16f27c93937252908a3a0655c8898212f2ccb096f32640c9192b2ae54cb194706093eac8a2ace104ad84a49a95511e4bcac96727cb112b5d447ce526e08125241cba8d127c4991116254c478e52ae9e91319ac384bc5892640c8f88623e2fe41c1cd6b25e24c9f29e0d644c8f08910423d571131bc41cb10a63045093a1522522ac97a3e246a089488f3d42a4559535241d45744091e2c40392612f19c558661352accd08f0b11262445ca3e5243196659c0ec1b46f18152422493284a380ca2046d24262c4e83b1568f8af91f3d419ca382e28aba85701954b25659a922460ed9319306511224d7f4bc5f42b11f1ea47857c978d10d68f88f22662c2d9530e65d42b9612822493e14f12b55c6f0a12922de63ca91662743591e1532ac43ad613d3d49f0ab89f5ac49cf529ecf8918ce2920a629e9e9212baa98934bc5ac24d2f11e27434895a461265584f88d44d1f1dcf7))
(br 85
(br 102
(k 6 17 0xbc8a99894e4a0a3e64c8992724654c285390a55149a847a369e89794114949c8989ea4647d8d3dc26a7b96206d102524f70ae1dc3f8bea8223e2ae919032c62c44d8550be1fc39ade11ea9a2a49490911)
(br 119
(k 8 22 0x22c22414c8b13246cad98a244398c112527456d210fe1822244184589d24cb1a9218a5084e53d2368883b8a9a9249c9b9471420aeb58b122229297a520c64bc9f06289d242b59a72fe1fc279412e646c4a4a1122444484931112c4ab9135bc3a4236889622527296323c2c414c5513d1391dc11c8f1571622b91628a23da70a298221c2b2d605615c4d55727448c430690b123c7f0c113a44ca288b27c5752f47c524b59930fe22c3995f2ce51c9e95716613b64d2f15754c6cd2714928454d292ba9d88b3322e4c599d28a2769c98f25257ca39530fe5fcb391b48c6051316313e5fc599290ae55c4a4b125e8f8a086148f4ecaf9471495aca989ea362929489caae0fe22c9f5ccf7)
(k 9 31 0xa39030573a4568770da0cc2e85510e3044189d25e2cc2742752f142534a288b40c54a3e25e0b82a92f27a49cb09532824ec508f52c427e81a0e20e2b28fa8e15a1f46727c4f427c4bcb327a20c3193724613ca28839528f8e511610e4e91b1fc13a13a3390727c2988f08922c2756f09d2a48d98f45440c4e8818ae5bc6097318440c7293d0a618cb78c12e63a8588919523d4608e511613e478530608e50aa484458573264bc9f20c8d8399075cc274608751623d47291b5bc59a5220647c4e8c10c65cc3988610ead82a848a36224188771d219c7289d182498499573142363f8531530f52cc8f91313e2143783b0a6458ab8561162841a53b2520d28f8349620ae4f8b9a9213424ea09ea2a63f894ac61ea598909264792f04d04717d102478d25b423c1926a0d23292925e1f45044794a0ba14c410692c4194991493d44f95215213e4197307f2cc7312710a2ee3948f13d11e7a87a88f1128a87a85891e54846ca48b310224d771ea4588d8f524e3f84bcf52c22a82a8f527c2269e85dd212849d89323e55c1fce95cc04c4fa7208e20c4bc530ce27c9c83fae63988aa8e4884bc810fe47c318299160825481593e4e824c479ea5f43e8a108a2ea3a8aa8a09272424ed3d3949491f129514c103495269c2a87f14122c4289d0b18d2cd87316115d3223d4574c1624398ce06955c3311504d2aea08ae27e94847b9e11e44c6f08f242a981b48f10a126184a90532743988b0fec986088aa3e2a4c78735ac0c6b58730fe59cc994114244c0b88987319c5988327c3a4a48609ea3944e8a4a4247d2f1dcf7)))
(k 9 27 0x4587513b4d49f9370e62a4608f51420f22e44ac9f0b94fc3087510e2729b88b28a3046885c85d52488a3e07f06f162549390ea1cca583724e19c4f8c13bc7aa5210e1262148b17215cb795723e2724898a1823b858a2a8f8a92c25dca095332620c8d88f1293d4778670965243a8319825cc979570f52b42143d4528b123c54ccd0830ee9780be3f9524bd1b0436bc20d13081154294669de102a283687f16c23c3f8ae29a3c847929102608429350855049c94514a285610571024a4671392e4930c102b8a50ea284468854a4772640532feb98f508e2642b86727e3bc930811d24e4ad91e282a4847aae2148b07f12615c8f8772720e6b78551022e41722aaaa23e6289f9ea0fe0fe9583f2ae4e48f8b10962e51502ba36084258ce4d41fc2b83f87e304508f51de12658ac2488ab8978a952425ea4aa6226524a08b14e461521054a922847a92b5845247ab1e29225654a5203f8aea492b2aec08328a49262b4ef12f47c8713d22a23c6089c8f522a4ad5328a24e948b127cf7)))))))
(br 119
(br 93
(br 137
(k 8 23 0x16109692a8e928d25149c94f2e2a0aae3dc494a115747c30a92b3a2825c4be89d15e47ca796e125161504d49b70da5d4a694f15eab8b74344f847d394d44e4a389cb1664ca195f29612c4e55709f58424ca1a1a60ca9b020895044e53d30a628aba5e56c2822eeb0850472aae5d460a7a9295b092956b794f1454345049ead25c428a9ea5e16f434548bc8de314368ac9ca5c497a721392ac40a3e16349c514ab4d41dc2146f10215e478b78af394932966c851c7b91f2a69c8b730a2bc3a89cab2584ca8c08af4d455d752b66889c86529e11e26c5c9ca2ae4297514a3143dd271273024e54313552c9288f8a6aae18ac09354f450d4148452c55ca595b29e304b1a4262ca197d17251c60ca59394d427d0d121504a98869394bd11)
(br 136
(k 5 14 0x24cb126a16e20d212aa2cc629632bc27c4e8de27a4d8589b252c97947)
(br 102
(k 8 22 0x484af3021661264d8a724c47890af643c7b91b2bc5254724e1bd8314964c2dc630ee1362cca10f71265ecac92b31e256c08e628a11659a72093256c19390e646ca59270de18ca3b46052a4a214aa981282a492b26e27a55ca4a7228455d0d09b51cb695b54c4349287ba9256c2bd3d242a182ccaf0a108f2c44894110a498a292526a8d92707f50c22c8d8a718cd90a114a36453c234a0921172448c62b6ab9530a629e598b116f4ac5b8139362bd6305c8b758c24caf1020dd1f)
(k 9 34 0x9582e8279262e5212ba4e43b87310669c8d9430e264c609530932421ee528ae14a2e89f53caf0a7a6a4e4d098d2f25b4a992527a4ad5729629e55d2f09095e3582864dd3d1024349a94b0c61cc418a913a15e7b89f53c5387711e4882e8af054c73286579ee1d46289311220c5b877284a385789ba9eb180b31745ba7a4ac5093514a55cb194b28ea792f26c3451f1b20ee344b189128e47c15d30659c388bba9e2cc4aca78ab524a3b026c42bd712b229e608a9a3e6a5292c66242a6224a14e44e5611772a66888f9222ee869ee25647cad94724a21aa9aae15e304b08d132a1a2359394f42948fa5e0b74a49793609e91f30a1dca5ae24acada925a4ca98929a5643e8890c22e25c852b22434524285534a44089eac2137524c10af26c5d13512b2ae4bca51024dc4d95b28ea0859d7110220c52450a96584df9890fa504598599414bcc594f0ab13c1756306624cd951429e27c2748d8b924c4785b9065796d0f758c4886316626c14c7514a1dca38d91352848f9252c41af244ac8b3174b5833302181083524a393d60c4108f1666c85093e0a53649c9620a48ba434be906162949352ee12cac88f13e4d87709e95b2ccaf1560a11227b8b12ae1fc4789f18a2bc18cd904f9ee5995b58c0912b6a4ac62bca58d92524f4979571cc2824ac4a49f3dc3dcd127a2824840ae57a52c7957155252504b125e13d2945792b36411a578f70f7256508b125e0a26c88253d4303b88f2c45045884da520825984b0ba4946c9421ee428af68d27))))
(br 87
(br 108
(k 8 25 0x28a41829a1a47c50c93a521dcb586713a0d21c40cac996b2362749109127c198510a29065091114529e54c5052759c870358e648c570b0ad646c3288f11b13549c3dd3915c24aac98229e888a7a820734444891b11e0cc608939324e53d1525980a68693e0ea4789d0d615cb10832464eca99250ce6ac565832d647cad8a088b2765aca9a8a55c15ca99665bd130a11661a421d4108f2c423d533350d1cd5326e2a6b58910730fc728358ce1f4a689d13223c198570f72342758907d5a455ca2a82282a48a2a361325044e88d0f29486055d073295110a524a2724e8e52c4930890935dc9494110e44c10e279431261b454d130832a423cf713e488a094a27414a449321455648d91f26e4aca087124a4a4c1087226888244368ba4d4498550ee0ee1fc488ea274b11432821353dd5725614a8d89f284ab)
(br 123
(k 9 28 0x2e49392911a264548cd3861724a4730b910c4ed1350c50c49d2948c4a4b7143292a2814cb11ad49d432925bcaf91f25621a9d93e16250cb395f29e09c46b76182d38c98d2252a08b70b7282286a4a8a16e2758920c21c5dc6b182274138372e61fc5b8949230d62bb360734a414cc9a724355314521a4a4a986696e2d8938cd1724ecbb85b0b948c5dd450862dc4e5530870ae3986b07358c4b0b721a1ad570871211352c4608665dca289cb0a4a44e55315334420d49087112749410b113448ccd84e48720c6b0e64782b8a1a4e16c95852a5229ee599334606cb198321a4d49186b083514515531212e448ccd46c2ae116cd91b16748c5708f10e3a8174570a626a21c8f075264428a90cc21c15c7512c418a70573144f96618a5149a99302b4a43a8a997746c218b18960fe2d8a75ac3944e44297231e4e8a52ea2ae9e8aba6a1728790d25224255c4e9931211cca992b21a43c4889ca6aa782453914a55c9095214f4a495af61222726885ba8213cbda8a0b313d50ca994553c7492907a4349a9931722c454a362e2484589352364344d5291435eca4895a82252505455742a64348d945504a688d9625ec8f9493342e48688f1062c4a98b78b72d69c95744c930b913d21a5cd5726a4a44ec2296e2762dc9ca4227648c2448f252a0848d3b2a64349492b2c44f8244a493d14a0ac4795921a9d9352b64a59304887f10a5c93527610c4997b5ac246c0a3628213eb59b90fe4d4555632fa2844583b06643495949272091182c990646ca2967252938a0834aae21a588ada4e1212c56b163304a987313e24649d9344cab)
(k 9 29 0x9ba822de9191b12149c12b15c9d93627c5ad6f2c4749492e6504ab84e89ab2689841af62dcab0ab07f20cbb9812861ca2756d11a1cc8f0750b7923274489934ec93139276a9849a6e43c0ca126728855bc419432824d4a9a9e0ea2aa5252730a4d442a361260f43987124e27c3b87f2362ac5694f29423c49cab12746c8b1662ae5248888b12213c24c91a3612290855ada61c4dd7b27243c13c5493a2722d6a1a4e1115bd133143a427249d6f2c248c3f935135504b126e53ca490f16619439ab21622944381cd1b2465bc9c89d1069387f29c10f24e4d5592765b48f14f46ca18a5058a3645913292236598478e6214cd18932a29c60a8a9e81cce529212110e448222a994a498c12820f214a7485ba4259c508772862464584f906564c5046cae98a5ac1e849a721dc15ade43c2d94311b22c4d96214a3a824c418570fa58539139484459ca4d54f1431b919b3a4c50ea1dc4788da6a2467282b8b61120cc730321343396b13a12315c9b08720c56ca183f8772c4a089b2ad2724a1421424489d0ba24cb78c10c14f5454a45644189ca2608358ca9a8a09eaae55b56272c9844cb924a4f57b26e2262e2a28359725dca9a461262e4cd060a8a2e4b30e917b24c66cb194544c3f844cab1ac9b9230931531dd6b09d16c59823cb59234e4565370d4a265253d2560b124ccd15c2569d8a11823441599b2c644c4e54564c24c5593e09f122498c491a48c6715530a56c528219930b69da2213e13d24ca48e919a1e99b2c6156a996e0e213a9d94520d6f0b94a51f)))
(k 9 31 0x6690d23616246c4289da8e344889212c24dcb789da8a2b4ad91f1422a49318a1164e9290850870978b3a824389791e9383196214a4288b0b10ce55c3795325e899b216c504b791324c88889a3e0c514a1fc399452726c85496b44c5b91152c12723654d4f1412945888f26e5d4929853648891f1f416f14a46c5711b54c0ae479620ae1951311322cd911324c88885093a5e2c48891f1261085391a48893893ac69d85891316e4449486f30428a9e8c111a58cb793b14215a9a8514d949c408b10b74dc26a6c9632e62851b13d2364d4589261b246c9788d22654c9d8a296f2ea30450a4e24d2508d0b114a7b93547c24c5889c9355cc608a530a2845393b43429c4e5532767488da426696619a1b29e9612b622c9c84694a3a46291125219c334f70a292658cb70e91a44e9430ae8785048d99a1dc629292925846891125e2c4b1889a96102878a11ca358252cc94118210e5684398a4ec364528d590e554f70ca938690f71f48986b1ca274458a927c6097927a1d4628792521823f84c8672948f8ad116598488c24449c87709e282428690a51cc5048705290e2148f86c8de5485492625e3dd3b04794a4f8e513a4182a42c62c442891a8213e15c978b1244514c149c15c8b0f744cd92cc3dc9328e47c3b9110911169d8690a51f4278e513a55821e24d474ec8991b14a1cc3f8ab24e2a4949361ee24244411121419c5f53c22d3b2ba5649308b33448462a2658c1452747290d29e4ac948f718d4b0e51623349b1665b8538fe10a5587324e244b9)))
(br 101
(br 122
(k 9 33 0x5c451c4986248d922205531122365494f3021023ca7a50c2ee54a7e15260849d3d4eca684390f27e9b8478bb15e27d3508113d4d41a4c12fa294ad9152a65c54b13d574a59a52da5a4c89492fa234a997f31a6c97129a514cc85795748cba85ad374fc22d3b1434544f5810a939416229c8789e126398a928e40c494a4a2a2ec899820d94f45d9833021ccb495d20652ca29794d5590812dc2245d935344204c49810ae0a95dc1a2245352349fa9224e8a8b133654cf70a50ae9b22ac8187ba4e41c5d49f244a988915f1ee53c729762b449c1348f33e4fc56d452bc56c5594748c9d844d452ce5d45895d4dc2bd6f05991e1550e657956204a5855c912ba1d4408690e2184b48b729624c5d9ca1564ec469532ae7b8399162469ba7a0b33dca293727e26e5d90a053a4e14e7b8bb2d2224a785595e246b787ba76156ab86f12654c1d5254f49b982162494478a718210c4f4672fe51cbe94f2f64fc18247a4e22ca2893a961827b8a29252ec28a45a7616215eb393f2d260ca397f1261625d97b10319c60a6e8aa820450fa57c528ab28a2e2469ee41c17ca708d156578584a515a24c558511022bc87112127294598ad2964f4558a49123642bc85102a087b8af1e414e308711ca11e294af11241c408ae2ce5c45c53f1272ac5c51527c14e27a279152de8d9410ee0e63dd4b0539525b48a8872829f87b9661764f89f88d8a92bc4549f1713dc29d4b07a6c86c8529529381cc8b14f3dc8109f15255962948578b781dc892e22444688714a15e45a7a50c49857a7e53430a460449372d657c4f9872861ccaf4f4a097b2ec2365da6a0d146d6709f51c09e4dd3d43c43d3b08d9765245388aa7e2ac4fa5216e29d4b13f44d11)
(br 137
(br 123
(k 8 21 0x50423d8f1892bd012de4496f29e5cc5697d1169f8c498d2f25646c97d2deaf8a09a2244b585494521a5ac689891ca6b53910d534505770579b21ac4094727e286548ad091624624ab15903f1791cc52945504a1ac2312286a0b0613a2b4549611561bd774d43942bd353a43a4a08550bc98133ab08a19552f2072808d966424d7b1415a4c194b1d29a89cade314ab9622c23191e2dcb594310e2bca783291a4e4498ab0de2024e4ba8c51669f9452ae4ed3d0b78e51a2116be845a8a9c9771d24051f0ab26a15e15e24d6f2b22b4c491a2cc4585590e664b08c509a93a3142a4a52c465cc6a822c25ba420a513914a4e88f01395e728bb1022dc2948528210e6283b9569090d29651553)
(k 9 37 0x11f11223456916176176478b12742185507d61c1f86f0f211e13c1168f90e0fd4b0be1272b44788d10a1644094d0d23a49099f2f660c9193b1265bc588b74041f4939470d209e8196f2ec15d1f19f2de2c4a50ad23e9f93a2020a5a6e4d492a8e60caf90110149c9184e86b0e22c4872ec2be4e88f2e6528589272b42b53f22c40c7909a8a54044352726e4946896f27248453d1f15a54829416e4e84ea4e2945da6a8093b26e5bc748a996f4842ed551224957527c4045b89c921282404509760ca488b11662ac29a4854f49cc387914f4fc27c6f11f141404a907d12254c5b8ab5ccc501f5210ee49cbb142102438d12065849f9591d2244558a93942425d98205b2c24dca285f2b208d2ee4e8e52449f08616e3c9871453049f8930528a597614a57ca90a9394394c117349c9f139514c391655c55a7a3643982229f8d629a4fca994f11e2722b89c9a267c54cab13f4451f0c55cc1f86296b0a9a7a4fc6b20659ccf8a9a7218aa789c8aa27aaa8c4ac21566257313d56415c3f5bc48c2249eb124eca19535140c105f0d655ade9e8afa7e5849185511f5149d90d286ab8aba822ae2c45bd7328a93813e3493a4e416e4ea22568488438398ae4689a9622745bd0d156156515530244558574e48faa63061dcb149426a9c9231564fc9d855a4ea089a96f444d91391374d4da99f3a42de9e9430855345ed8928214f485ab32e40cbe8c1a6a26a504428c52ae564aa93f16e2ad270ab8d66249386f0aa1cc6c97617d4d51f1234444d4a0a1a0d61544793b2ae5bc8688f9b267d45404af))
(br 91
(k 8 32 0x252282bd945045a3e28a28a298e54a4928949255055330e24a28241aae08f2a51b1451769a93706891e2845689f13a4dc55a761525144492910c54c9096b1565ec8db4608b53d7324e5786304f1610a696b2756f1dc2982315a28444a9e54c2f86710a1ca23c8316f4e48693704eade60c5088f4ec20cab09e93520d1b04a54f2725052727646c8716f22a3595e5fc5380b149c21a7a55caf2a6af91f0588895bc358bb07a2149f08f02f46c9397f28e29c4e89f23e45821caf5152316652c87893)
(br 131
(k 5 21 0x40c1f20641a9e5640a6ada6e1764f8818e61acc390d15629eab88fade10c2ad7310348caf23629c4994b)
(br 87
(br 147
(k 9 34 0x508e6274478d90b2224a78ad2d63441d85388d16c3b8ab0a605edf8918a766c1a24382f11e4e44348b62429da315b12c48d9308a504b788307310c13556cb791b28a8094140c11221ae614e14c339032cc5ec8193e1892460f43995b29213ea18a2a8222c3484ea06282688aea420da8d90e0ee27cb12ec1121124e88f1cc4888b29e20c46839ad63a4d18ae9771b2504bd9870762b4b584b50cf704389640c1d85324222cad93b15b1cc2f82591e1768d99304b29c2196f1ee5cc3f077077274868398ea19c2784e9a229c438b99160eec488f0c4929234c984694556ca0847a3611a4596615523414d21166624234751a213c430e507b93a3b8670be21c3e88f07322c6908911621c928c50e25bc528a72522d63b88f2c42424695b0660d8448850be174a186d1ca5589f048477274449453262b4508850be46c12c588d10332ec538b323c558e990d1d34a48b03327c2b62d86915a284c988b23612cc395f28a2ac8715b0b329c2315b23629a4614146ca296f29a494688a095626a9093940c57)
(br 162
(k 8 19 0x2343447323e15cf717110636480a7a40c9180ae7b91a9c88189e057202bb88f1063585dd232ac59c8d84ec8d27a808a4a0613540559077364918e51350f71553905dab240c59b122064049e9393448700deb78ab47d4920648c1b2928a14e448d3f2ea2723889d9a23dc8d94d54c11a5995b27e50c5bd230c15643583dc2e9424fc2843eae21145482b8e23944e85094a565530a913f2cd010450ae55a520d91c43583890e1123c8912c21e455ade22c5d9350d621ca1a922746881123cade9c89ca0627e808a9923206ba841ace1668793e26e2aebd83448a8d921c3dd55272405592365bd41)
(br 79
(k 7 24 0x21a5d4948f24dc9f9292729e841b06c9829b5622c23e41af62f6b383bae60fa4e457054d3b26eb79d221c53c041a1a2ad230363a4a480bb06c99ab02b8a69491f5bc4ed731535ed590462f64e4bb2862522ecb3074a6e8181762de2b86710e2984e90622a6a50316f2cc1a53f12322c2cd67276a78ab4845bc4e8ab2d65ccb38a90868a63b9213b660c339431ac2cd0f)
(k 9 27 0x394a14845d8b31711ca14a298770c12cd2927e04f4f704e39aa6ad82a4588d10a922cbd9ee1dc628b35cc3dd351534dc405030508a6c18298f71ca22c9f83d1828f820c598712348f87d09e3143a80cca922c448e915a3284dc652442429b881a824d49e93911e1669f9290bb206bd8688e61161385309b92126a8184e9620ca20636a362069f84191e2063a43651b2cc6ccc094935663cbd8a99762524059339666cb59351cc1168180ad0348ca999b23e34ab62b2634bc95529a62cbe8732924fc8a93923e2cc0ac9d1835ecb593d55c54c46d411414a4b097d2d255c4854912947c1425f43a85b176244628d9292a9a7213a9a82b48b50cf721c6544d49bab20ea1ee5cc8b21e2de5995707308b0f51b0731a4a508b23e81856a862ba7284f0da3442145bc7b8d9206a989ba3626e3a90115722a9191f07d0e910a13c3dd1522c918710ce1d42c82aade43d29091aba5cc9c9432ae5ed3506f10e628909ca50812c1cc908a63b8429a22ea4848710343c4d5571b21a28d8398772ec345830d150c59d2304b17c1b46703b8662d86c9ca4e81d42ed1510a3949a859aae3dc8797b0cc1d939286478ae26a398830e965c3e89111e086918d926eb78cbb9e21c4681b0558e614c2590139e4849b9231ac27a1595b55c64d1f07e29c0d610d9326e73c6f00ee559970a93452115370cd188f1cce79872ae4348f8a9b267b8106908ee19c8688f2464dc4691f14e0fc484a536e1643687529e2342e6ad9ca0fc418d110e2e68a9931cc0ee90aba23c8691f3ddb30419370ac4792360c65c4fd5b30661c54cf723e23c8b0432ae598ab85dd353441e8868ad18a4f46f24a0de538430d92ac9198726ea18598f743d3b))))
(k 9 30 0x6351c3389323e564ae9210ba2c40651ac4187922ca90b628a1e8850ae5bc9f15a1dc598432ae276398a290e2ac22c8f94109d054c58ae2909352fa4e48f2ee504a918a15c5689a956276869291667b859a3609d15a458b313e43c4dcb129c2cc5685d21e59c54a0610f5147b9ca06322a609972024a4628ad0ee3642b410ea393e8185302d93eb784b06910314f2b43e96f27c298ce28e0c6539520ca2185bc6356c29e19c5693e2b89186309140cab06094e87827c9100b11d4910ba2ac878d94f4a711a15c6323c07488127ca710e56c911621d45bc7d18a404948571165988302e64891e22c2c46c8c150c6315a2ac2b84f3dc0c6104448650a60fc2593528a284194a91a221446922162878538861dcc988315a1222c4b313f2ac2b9031cc2a43dd4326a434a289d18a0a750cab14364c19d230ae4e49490339451ca583d2ba5844292328a4a451c819162cc6c91b0e609f2a4671030fc0d27b85723c23d5b0d90772c44492129c274e510f2b43dc3995652a4e043a8614a48c6550c408e551450d2921c48c9d0692c4524c149c9b9930b15bc5dd7b0a613a5150312325290824487206a993e1045149491b43c07ca59612fe50c3395723610cb785321e358a78de13e2cc8f10624c23e438831022a4508b132623ca19ee24e2a67b8e613cbb))))))
(br 99
(br 160
(br 102
(k 9 32 0x9d87a93b26cb785691e8a94908f29c8189e8d21ea1a4810fa13927645858c6909e1bca710e40c890a987324a4fcd59213024ac8999727a1fc248a10fa4d88f0d20d61a4a70809165b88a8de5785790a0852640cc539427b83a8711425142bc539161f440c891024689b8ad26a0631a43794e5282043886d13507f284a985d0cd1510a114214a50fa0845382e81a94e4689a92b1ea46ca485b10a1d4478a70e92bcf70ad2dcb308b08b4043f85086908b3d44c94e1bc4384596e214818f751c15a21c4c8892840c2458421164782f9021945248502b93522ca50b31f41ac450d22340da1f4508ad22c4685729cd906110e1f45386f0420ba4684395e1ac348b72a40fe4d89b94324a2f29a831242204ad1016a45b859a360d22f8b18a60fe7a84453f2e65242f89b16e50c298f54547b8bfa562ea9e8808652ea5549a9a925651c7a850a2a24e9e8a905f2643e85089929c7babe1324544386927a142458a50ea364af2ac12358c9c97f1fcbd94b0ca55c438ce27259a9e1aca9833ade4ac19c9b09e0de2947108b64c53d430458fe1544286914c218379ee1ea55827a360b322c558752ae3d4328890b321c2147d07e1122388d57c2342cc3887d1123787f09609e5d48707f0909752947a95553d631ee142558ba2dc50c899a110262c1cd490960acaf8452462cc214b723c2249186f24e23c2944b0ae40c9589b29cbb)
(br 122
(k 8 23 0xe52fe26cb195622a49c8995e15e365590a11165288993d15b4944696f2cc3069e96e11351cb1a9627e454aca6e13d1663649b8ba58c8188915a53889889a7a53cc195b26e0ce5651522228e56ca58ab1362cc538a527a9a853d3d08f13e898410fe54ca586b24a459760ba1aca59452c65fc4f4b74ac2beb18af102514cc93f1ca9481431752722a5753d27e56c3e8ad2b24449b88f24a60ad25bcb695f2c24f42b88a93e2aca4814d5316650d2b0a12342048f14319c5c56314e27a514ae9b12de624a68572ea454d3949286a58a50894fcab8da81d1450dcae92b0d6554e48ab27e2564f9490673649e8508bb0c259850a862bc1a4a54d4574c109f4ecf7)
(br 137
(k 8 23 0x1a4b88052baa7a29ea39760facf85f090a222249f09b5cc9d9030a513e2a8ad88624e5785d8af1ac51c53d575fc6093f13f2865fcab8339762042a4568b3182564c68a51024784f54f15a214b993b2a650cab911272c1823c871762ac60a8e1f44d458c6724a0ce9fab66c8af60c9a88f13512cd98631273643597115654cad86c95758c55d4b1270ce9f855a7a1b251d3708315e69d030a1a062dca293e29655c9fa2224e2bc9a955152214ad8a3a7e2ed234042ac27e9a94f364b98c09752bc295571572ec15555091aaa428a793f296a284848b4ecf7)
(k 9 31 0x2b8ad156554cb9250ab27c9fa4e23cb195916e09da9e5244f88f20610c48c7f4549b9552c639483ade2949b2da0851432aa525152061664fcb188f15a40d2132e4ed271012948713b1425395b07f15610a08716e554aca9e214b78a712110a55472a7634936182888558e55b42de2e94f13a54ca50b357d3d0598ccab2484928c1276938a71f440cac8a7a2aa289484fd150e614cbc9630fe51ca19292024d8d605590314a5fd270834fc294b313d10c870ce28a4e8438e6236278e513d4ec2a447aea1663e8a714522c609b21662b44f93b0a115a2e29d8b30b74d49c9811ca214819364a4ad8ab3a45142cc672e650c9594f1527b86c9590390b70a796e7b84554f0fa3783490e2ac83912cf96d1953dc455a967cc59772da364ac89914a56c558ea02e9062b59f27e5bc2d8732e656c439611b23f85714312b2ee5bcab9ee494df95b20e4fc6c8d61233dc8d86b2424948395b156b188f03786714a0842295b27606c25a9e17c2188f08715cb30f71b253cb792b2b623d4502ad3d36490a6e2861213dc1288f2b64183496d4f46c93a1520d61fc0acade2ba9e2ae558a94851513e1f4b69792364fcbd96328a4d844841a4226d0315509d3949a9593a40b79eec087d2b615c3a8a51d2a788b2e626cb09492da58c294e514f3649e86b156495290a1aae62cbb95b13241c4784b2be5ec9f92b26e46c9497324640c4589b07e58ca713d04d4f753d9f14e26c749374042ac1a4609450e22cc398a909b29c1a28a8fe23c4551b1454a45d0b7274808871551214d4929293a42dc218870ae2ac8189e365272bc26c2742152127a2ac21c7f1422924d96f13e2ea46c2d92114214a46d3d0662462149b08758c5d49c55c90a06296358f709e444bb))))
(br 169
(br 122
(k 8 38 0x9e856454a2a47c81172294b08ad0adac2929792d228451458c1751b2de4fd4b145664515a12da2962362bd450c23945c53f4f4364b6ac228a05d45453d712862dc4387d11e2145d88903a1b45d332a28a3b822a4ca94208a1848108d644c68c88a94fc4557316d564a58515711525a4c996b47c604a1850b4246c2794b4f42a54929a1a55b5613dd2909b2f22567b9820ad364a48891e42ac284d933415d3328f97511543c9f8c12764dc8da7a5a44f54b1151821e4a68cd524b085694913f21d5511b4a5110f72364449f91f2965e43c8524a6a96b49452c2564d113f13d44513)
(br 102
(k 8 28 0x8aa928095930a6e4408a928a15e228e92ae604509494f45d422a6e222529551112924fcad9454ec3654d06b066444c288512b284a788aa6e294aaa7222a256a795b0de4fd1b0a12020b28895d159214a688aaaa2951f1490ad23e156455110de5645647108b2041562993226d3d1155fc44415a7e41c44495a3612b514a79134e4571151b29281648f8ea574a690132a2043e96310121415d55236495210550479424587512129469046c9b0c651d150fa2e48188524a514528f71020f70c2458b3284284a90d63648d09b0c64042b46f0e22042bcb710e1365c88d2241ac3f84f0f723c1fc879360c68f8509562dcbb)
(br 137
(k 7 19 0x92aae9e8929b253c3653713d5853915747c6088116123e5d4be8b7a4a2dd592b60d9194f713929a6895513722280850d3760c554ac94527eb68e961c9f9592fa22cd289faae52c14d3717656c5b9252862ea5551113740c55c8fa762e2275390459ca23cb58ad1762a4598ab2e65fc9f80decfaae52852a3e2dc4e5553dd21)
(k 9 34 0x30290890ada5343c9790ae1fcad9471b22ec8f9290275712d65348d9372e65848895720e484a508b2022ec6091e2aeaf93f23e9e8bf850a865ac329572e656c8f847d9f1c4a69612427b8a28fa252b184949fa7647d59038859942529012224845d8c11063a45ba9e15a9088b284225452f215c8393f24a1163a87f26e5543dcb897d2e641caa92526e1d452a925343dc8d93a20e484ab055a92156909235dc2de90ada1434849fac211620cd90ab1d23888a94924aac86cac61063a4bd9552c6276ac93720653490a3e04acf715a454478d922c5b865cf72aca69421e52904ed15224549692c24943e8a115a4a43a88aa420754543e8ab0e62a4f71153a4479822761212b69d90646cb190326e47cd10b713e22ca29290f243cb193608724aa29590be1bc4d8379a25849b88f1d24843a96625209e0735bcc0a2a9089f90e142bd9610f2054b2a534a292b20c24245a521169c85b8525ec614573dc22c9d93d1c415c4d87b8e6748418e90832dc2b93b0834851f11b11b484d1037ab615c9d0871591ee1ca5090615c3c9b222a48d031930a510e29895a362363788a9d22d68f83a91e4ecb353c21c4fc5d2ae46c9c88aa42276224550d91e44f49d13f4a4b1a2257827c5d94a1363185724228a548514a535e5989c9211f4295591822de5b96b23640c8388352c2ec449630c2072a7865129394aa82ed59256928d10819769c8a58ca8bb0869084f31246c68a2a0af4553b13b13651c4586b28a4e8909292c27484aca105c42296b2de52c9c95d28e58d2b604448a514547c7297315a53426a52554142949953128a8b89d21022853b1155642bcd114958453ca48beac2102a6846ab213aaa8ad0ad2948d96311f2ed213dc4e4a7929444b9))))
(br 79
(br 196
(k 8 21 0x21418722d1f1362acaf09f95e8a82acaf23e1f53b0af0af40c9d08195e276ac93d1ac22a4dae62423a56312329c9da4614e418a1089404a79732c62ac3e86b0fe47c4e8c615e0bfa4e4457320623c9b2c63985653d2022964548090e444d908b10d2d61cd3b3dc4f46c97622211f52d4913922a7b8e92e426aa48c10814f4688bb2d2444509ea16f03d47c3395e2a44c85ac53326558b90e60b947c608af1065ac5708340c5549f93610315cbb1ea11a47c7a95544513)
(br 205
(k 8 24 0x14e2e44295529a5d48f8c185b8949169e9372bca48908b0a4632a4fca39069d82bc8328e748b78d910251c50ca393b22cb990f53c29e948458e947d6302b95f4f49b9473165245c9632ec558539211491d22769097b454a3850d45404514bb12958c9b0b7252bea865acaf97b2de58c398ab1061212254911e089284b1a8e2924e845a76136538919632ec2ecd908925629c6c975292a6a4e23e3644d8bb28a28e808a540c4ec4051f2061567b9471722941068fac620647cbb13b176398358bb26d130af0831b29d8b904f2262a8c99731ac44c3594a40c40c90ac6226136528551132e4794445ac50d110b9a4e29e4fc93a864543c9112c29491316d58c44d751a240cf5)
(br 214
(k 8 34 0x8a85d12721c3c91f2c622aa19392ba4d49293720e62cb5963202206286a79d2578b78f22b443841a3e18c8914951c5640ca4d9031164487324e3a4b907902a869484890e440c24a8f9152e48894e15e2e4348e927440c8a8d610129c929390e22848891f0d6528455210e249cbb08715e22cd9034a3e284888a51154046c8c114740d4b1230d915d0fe4d8e513a29449c8b176a79cb17121e4ac9b9692be52ca49472c2684ca8bb26ac186b30e18d3d0af0d921cab1153dc4f42424058518239450cf70e5284890ad29e50c6084595e2b834a221125c852cf71cc2149b08b1ee47c7297623e8182bd351721f42f88b1ca3a46093a1734d4819b5342634a389d21a5b4404e92225bd750bb11122ca511f27a92a260c15249383ca5216318c5594224e438a1a2227ac197520644cf5)
(k 9 28 0x4a4398a781e87358c8b24e09d23cb78c124e2a43dc7344c1cc11b260fe3642b15e0962264d96e1011ee2751314c08f18226c239161fcb79272241c84d0ae2745386708b18c26cb713d226888d93761cd2308096f2b44384491f2567b89d1020892dd470ae2023585ba9629c47c8f0854fc4544ea7608714c3d4f7364256578a296e4442b13602f2bc1fcb749c83069c89454899271374048f92313a3650313b0e92e47a93f2428387a93723e096e5829a0619c949472561369192707d1365b86320e5d8b18f52f63a4d192b12b64cb993f05640cd393b20e48cab13b13a26c448a483489b1cc52d1114264ca70b919f26c93b0627a26caf0b91725c4568c122cbfb060e49e8a50965ac8084d1b22749391114c1cd4f08915e28a7b92b26e1ee9d89d0a73648091129e9188094b29e48c9394340c22ac08c11a25848899727e2a4939033d448d6f05c94e1ea4d90358c2e4b7a2627a2867a97327e48c90844a7644c44c9d19749c19cf714e1ea839562523d467c17f6052926e494548d127aa2975156584aca8653c9087296349c4f4439b227a3dc4ea021b248523222242818ba91124a3d5132ed77))))
(br 70
(br 205
(k 9 27 0x4d85745470c6f09b1cc3c95e23c3e8570e62b4484b9152214870735cc07328449cb926c6314f1fc26c6052729c1cc6b0af0e91270cd432ee1e4359471711069d8a390e24e14e57a461cc3e9160af53cab8b72225d5630b91634843c86b1525cc538908c68f85484da924a54504795e6c8908750fe15c538711152e46c8304af4a4284630a75dc242252a19061a49d8d12723647497353c4ec9c861112344398fa7b83596115e4eca48a92422467b829c8b10cb187129415ea19633225245b8792ea4446889b2e67a818ca70f5284528871024844d84d95e2dc548733341bc66a061122b44e82a95e28a4d857ac2065514d909b2b61cc6c86f6bd130b88ae94f284f7322554ad903145304455491a222a88847b2a22aba8568579ee9089b0cd1ee40c3e825a3e3a83d4af29c4a453aee2725248695b24a1344d9751a248494ac611129c38887272204608d132a4853b02ba9e2645693b13640ce90a958447c4e46544cb3014e339072844787113666858ccd3d453c4da522a44e8514a789e9ea5091f3dc3346c90219a4387b9a224646d6110f2c6585750a119a58c4e8a794a2a481a422dc58cb78b08ca40d131130ba1754f48aa420ba9490f49cbb)
(br 196
(k 8 24 0xa783a9368a95e2b45485784d9122743f94f20c106a7a3e1f426ca70a71bc1163044295b2e69d8a923e318749721ac26c3a488a3e5d490ac611b246909491825cc3086b0c6344409ee17349c9d9631cc2724189b27a1ee918792b234460961514222418ad0f2292b19ea14920c438ad2721848897311148c4e52736426c2086b1d21244c88f10e2dc408b9152668438f52b23045487f24e21e4d85c8af07e15ca71b281853c9e94523e4d4f70ca23cb089c9b20d92b51111f2427489b44c1390ea5098d2b22b42e4d13dc608c6a42242748bc8c21573ddb51361bc49ca289b1ea1d41d4c11728a82b47f444b087a83795e264174810fa2e47b94e598b189c88328491850a0613a90881a222dc09e4e54f11e89837966087484a9093952332509ea19a6c89e858d11334909591ee2044d85729cbb)
(br 187
(k 8 23 0x7327a908e92765991b2221ee22d292c619c6c859a262744485389d1428a90711123c44c22c3994261c4e8a52d608c9184789e29c2b90f2ec4ec568bb15e29c6896b11ea185d8b7a263582bc948ad15c7a94914a0d25c4898e62265d8a72c64ec098b326c28a5093b2223d450cad29e5bc2790f11523cad887ac644c29cb30e630e448569b22a450ca786924626c6c90f2ec6306329e4ecb18752b6364479130a12cc378a930461c8d8c10ba3a4aa94326e4ec4556f2be1ac398af2c204e90e524bb56d03)
(k 9 28 0x908e91ea1ea7b8a72e628eb189397643c2d87914a3343589b83595b4d51360c39889ab25341fc7a8a71ee334878790b61ac0cc730830e65d8d16cc4ac898c1ab61768d8831a25985385c859b028a8899b251c3587a976334878791eeb5841915166608334bb27251d0308f0338d255c2b435b062e44e89920c1f8139360af1a48b15d0ea0aa5d9660f712c4e8d91122ec06c6726ead81a423d5b6cc731cb46c066598fe29e2ae8a8d927243c60d1f40c1a460c568bb14a0d8af10a26c3f94d1161cc81a8615748451d390aba42ac8e907149c47c6112134444d111b22428d8b89213352311f08a93d2bc54a422cc358cd1722141f8f708194a5d90f0b917c236598431fc20c5b0d90fe2ec73136b590e0e65792926c378870fa56ca391f1ee3645287b9161ac3f8a702b2cc0672848b14a13a4d88194e13a898791132ccb90b31164a4539831b21f8215210c215e609031b2345271271668d88889b1662b4b0903226564388d13d42e47a98b02e564939230fe10a4588716629c3589b07343cbb09b41c0d25653522629e9c845a3e494538f525649ccd15c15e448bb0de1fc1d84285495e52c5d8c191327a7a88fad61ea8a85488949c4c857936242224b920c24e4387d2262e4608cd1365983d42b52120c4a4612b249c6691322226c5d89611e23e899592e63344d8d6222484b091611252444c5c94925261c609364e96e13608f3344e87909d3a4308991ca5d459a9e2b45489294e24ab883a8e2206b08454a726e4a4b994f1d25e4599912c256ca38851322b454ab211b284448a7a427b82145399a1128f8f72c25644e94a2226c93d12103121459871236938939a20833647b82e48313c74a260a11722945688f23e2cc4db0666432820c8386711ea589b24e2cc3c94e0e27b9752063344a515226252ac9ea30463))))
(br 187
(k 9 43 0xb918ca48d927a3044d8918960d6438a90a644cc794f15a40cad87304c86f36417d012b610e5084594e4543588504388520e2f95b0d644c818af8e65c82422f972448a79360be2144d93a1ea608898b32b4c78ae1662ae2cc959a3206b59832c664cad86b0ce29c9b93b20eb780c149d432f6514668e64d87d0f23642f9ab07608c4e91b0a65bcad84c850d4f28a5243887d20246c9b2b657c4e8e90761e45385b2dec184c96606960ca50a19b216c4e90121c2641d891966274f7015a9e46c4d89632e1422cd4f14a5bc4e92314ec98438730870aca188519722453ad612326c438d908550c6703985d0be2742f14e0f750c668d2294ad95f2de358ae58c50d03276081932598de4dc8395e0398a910e2044e99f1acb198f07608c1993b136a18f724e11c9f8a72fe18c3a4358be2be65d0313728a4949493d1eeb780b8a52a28a626caf27629d2306f2cc0d256c938de0aeab97f2868995617f60c318c10ce49c7a8a92061ccb18cb8a494e4447a96f2c615a898808872cc4041b5292922a44c8a72427b8b68693645bd87023166688b7a769f95b04588715c29c29c8d95d6bcb795b60c17cf708b1ac819630570be39850c9b5ac07326ccf9931b229c2f13f2ccb79032be58cad8f765c839372765789f8961bc3f055a461e44087d1722a4309831b241c26c398ae44cbf96308e57c5386f06f1ac2f89e16f40c9591b1d24946c9293464f43dc3193d15246d7315e64cc18b30de8782e44e8c64f427a4448d94f24e564632947a9631b21c4608af13644c808a490e4788995713652c939450b921c57c0de33a0644c404d94d41bd152563062ad4314f48c318116598de27440c8515c23c548a724618c5989b0fc0de0de478d21144aca52c61eab78d94442cd2910343cbb)
(k 9 30 0x11319a18cb723c258b907e1042193f0ce1846c90f10217c58ca70a75247a89088a82195e1d24e8a728a918f50af44c18c6b11512c9b06089d1ea26c8b15e3f853a0602e95e4d90329656ca38810c61025691f1b23dc3c8878b929ca28f519a1ac57013caf2c644c3c8359724d8a91ee12c478e608b404818cd1ea3dc6c88a97247c5787321c47c7493d18229c3985d1ea2a45b8ad2061d426ca58f71d21ac898568e66142e8cd404a105384b0ea668b92561949e8810a61ac9385d0e644c428a91361ea4783f90e0fe2b89d21e5d8898891522728188522a5cc6093b15a274578de13649c3987d29216e809452c63645d91f0364af48c5313b1ac21d031233dc66849c9b29c31858c7f2067a84f49b3a422c1747318226c19d3f18b214568a91ea8995602a4875748f08f1cc72855156152292404af2842e84790a10a1644791322c1cc4488b2ec5747d0a12e423c3187d29c22a448a71421d4c1040a7a4544f5131b27a88a85bc5f0a11fc4d54f27240ca3a4e5145c8872262ec7a87926c83))))))
(br 93
(br 122
(br 136
(k 8 23 0xde1292bc5b85ba4658c6b05d1cc5c84d90e24c2bc2dc9b0d1174308c14f4752dc2688d0ba1cca191e2868788713524411a579261a2a59620a7a365089b18c2de4d4a1845aae46c2698117b1753d0c658cab12910a528479661160e6a582e966538b88d129a11a0baa4a7a56c9195d0468a38fa58887296294598b2ba829c33846c9111e4a4ae95e0853d0c624c062579563043e8b90ab0c624c4391208b21cb70871546d09a95e2142ac57a822f61622149b89146c3f94b4f454d0f13d4ac454b91435e429d472de27a5749aa3e11648c4696e668624af26e4d51316f11e4dcb093523e5f45f4ab1724a49f)
(br 148
(k 8 18 0xe254c3942a4448b89450d6508932bc49cb72d20e243a7a1ca0a11757110e4f85789e90e5c4a48a1504505152c616e21c0f5532ee114a0a9614a2e4a994515211a2e4528a923e13ea3b3e61c5054b08928a2a83589f22ab884f55329a524448b714e2cca2a3611a2a40cd530af5ac59851d5f11e5849e93e0675c435a828a9353225c45387728214e14154caf4aca396124e1412bc338b9126a7b3e11e8f9423022a63084f9526c4449150a1514513dc5147b94b27aac867c53d2b09e5ec9b89ba2a5784591b3dcb78505273943954b0ab18c5c43e93e2cc08ab49911b252cb89612da29472b0a13e26c2348f2a44f4b789f41cb1)
(k 9 28 0x912ccc48d1152224398691564dc9a8934f410a4890311e19c5b9431123448713d11aa3846849c8d4f4f71350b34f49f08f11b59cb694f0521f4a698110a4dc6886116e56cb08f72c650d531772a64d4cd05c45988f31232a7a3343a9430da5142297d0fa27a449821120ba08d5c44f9532969288f24e4894326e0ea514329a21a2cc8b945423455c878478ea154349072da5889f1661623e88514a22443c9b982246a682c5434541f4469355145389ba9226a688b95644d4b18a182dd134d4574f734624c8399307f042564bf84f2fa3dd572ac57d8313640ca5857a8a16137a41c9ea6aa78b189eaba9b8579372c61895154f2b215e819af2be52c59ab626eb785b55d5bc4dd6726a344cc9592e231eb094d2b650d3d37e1372aca38b32de56ca68d11ca564b8b5e58cbf8ada8a28a51d4f20655d230832262c65b95b29a5d4ae9371631cc3957f14f64c1ee41aae11e5989313550c8196f1bc525530f7024c531ee52cafaba1ccb498316650d3d24e958558af2b626c538cca8a126394d907718c23cc49661cacf85bafe28a2bc8b0ab41c2ae558539ca5c4a288b1cc58ca393e15681858a6e928928538b109f50c838b70d1292479250cd675370baa6eae8162b188f4dcaa95b2462dcbd86711663c4295610ebe81b4cd5141629297d29eab89183690e53ca4ab218229ca48d11661bc3f8af4f4a5891a4e0ab27cd7857a864f4a498f2be53cf745541)))
(br 102
(br 123
(k 8 20 0x11e429271dc2c4af4d47114f57c1dda125e0ee8f89588a15e5993d1812441629a8cea1a4f4a9846afa3684d51b135514b79530714d49592f67c28448877162268ab8ce15ca3a1a2141f424cb31145149a96324649c9c8cfa56aea8224e08a869821642822cd4f1454f42bd2f2362721422ccaf4ac5043a8b15a415e38ab2256ce8b95c447c5990f18c23c3b885204142a98672c62e4284b314e554a18409123429584492f0894f48516e13d2844295e2561029398218229e50a1aa489e8a6a5e27aab8ba94550452527157292aa8938931622aca086f11e8a857a4647d01)
(k 9 30 0x8f14510e819392da53c8691123e0ba348608ee204299530e22c44281a5452da49c589392b208f1dc889033050f30e44c40c2a87f236304a08530e21cca788521a1dc29c6910254c58ac6055236539872a614c4294a23e4bc1dc8d11e2942983727a53c8987310a21c4089b1663385fc630e663c4d87723e458458730c640c388530a71dc428479022c4a99132ac1662843493926a1ccb69775249307d1565248888d0d616c338850898ee0c24988520e4d8558891b4444a72dc53c575212722a6a484958555c95848d1b2224949a8b92d22c42a9b50d64849ca2a14a2c48aada13648c63d3d5642ae8a838a7a23c4da8607e2422e46b126154a2a2608f55c958c2a2ac382848f1121c4d90a991131e5b8ab33e26c43ac609b27a91a4e1421422251508d51443844a1a2ac5884694a808449150ca3042e88d94226c5583f2468182845d11e5383e88514a2023046511a2845c8a72068f813cab07510a11e15cb114c234155134bc1b22994a1392844b02b8a637846a562245389b0ca15615442aae36455aa600c2144b21e1a45284d916142298a711223c7308d08c05711ea9a7a4348095b22a0ae8791f2560aeac9270962244302b68c23c8701b22a22455a0619c8380d9234528e6195530ce49c284ab10e22453ad615610a21c8f2d6206258551b21bc83847886b1811a43c3eaa61944296b33e1495d28a1ac4d96e3b80ca2988f24246c9786f08a144348c12064985717226a3e85c95611e4048511527a3648d0d628a0de8a93508d2241790711e1aca105148d54cb584b0de15458889842aa6509031dc0861cc6f02121ca71b42224e42287525e3889e8ca1b428a9e9390b2444c49492424687d14f0ca26c850a543424c46c2d8ae4789e84d0fa1d48091121a4acc10479268f88884d2e41352351b09b6243690d0a15044e4b90ce23c4387545415cd92ccaf))
(br 137
(br 123
(k 8 20 0x485412de514a794b047d4b08d55caab6a2dea988f1355841cd4f1629c85cb1e15e86855c6b1c547d01090a3e242aba7a1352bc3394d0ee9380aa9a8671569c89f14f50cb195f17d55c8089e865c6b5f48f93531e53d210b749d9f0891223a88518a554b09591a29e85517252ca28728b92aa5145056313e3145b8cb9560eeb385ba9611e554a7aa69c89ea02272868c790d0522842a8a08ce24ca5a6ac485853518a214a088f8fa50c2a8aba4656468901101514a590d24e2e48106f11e27c6890d14a56547)
(br 87
(k 9 27 0x1931412c6358b731e47c1f8c521a4444795714556ca98141554a994555cba95f2c661db533e4d5231551411525c4609552fa22450557122a294330e2be9a8ab5043a8a531a60cd28e52b6444c295528661c5c9355a4a9a5e25e928a0ab2222b78588c8a5e234ac95529e23d390ab9711aca688d32a49454d4128a63c9a9594f454c4f96126e4e42744796939263ca798b2b64dd3d1262ac2ae23d3d5bcb18c12060d64dd0111a9085f4ca8c7a6a808c11222142e8b11722aca69252de4e5271410bd95754c558b30c1194b09691222f69b9594f427a9094124e8084f521122584b19375341ad0d03baae54c558d12de47c888aa4944353513725e818b91815142de55d3d07323c3292731e24c58cab172434a0a72090a7a494be96321a47847a22344a0832a0227c2254518a40c5c87ec48628b0a822c29a90d26e54c4bc23ccba825bc9e92313d5641f58913d54cc2a8a2ae4986a5451414f4b0a4a1ca11a58892ac25c423486a8a0ab5149107129e628b894a29e9a82aca119c5149299f0cea08ac971614234c8a3e9c8868b7a7a4d447961444d9)
(k 8 22 0x58822c4d4b11dc6286511a3e8850850851f4a911124c11e5588888d1624e9451828f8559a22222ae9788f26c24aa08a2a024846889c9572be4843587515629e3783ba5e3451115227847cab0c1274428a909b494628590da23ca10689361f82b92119c39589156242819451a28f9832c2304a097514b1450671ad0324612122d1f1828084e93910a40c72ade1754d49192f2aa5044e93d67c33e2963396f4e4918d12be5d46090d24a4d4a1a8e06d14a2745ba7a2ac07e9e8b91563385525e5a49c8bd84893a8f8d796f51c818c144418a8f844afe6dcba95f1a260ca199f28228e88ac60aa0572845885d0a14058112f21d2727c26c214a10593564e88b16d47c136ab98220629e4f45087716e67ca194124e60c4d857484b08bd85148b2f6315034049f13d20254c9192728e4bca290d24ab78c39a2408d9)))
(br 147
(br 123
(k 8 24 0x28e56c628de50cbf8a50c527caf8ab29e2462b8478ee2cc5b85596b11b13e5056314113e158459af48c29eb1819ab6478c7b4e2aa3448692b27a14ca294f2b627ae989f2d65b8da9412fa28250a86578c1a5e06f18c6085b10a69c8d9af10e4f4c7837abe53c5b850ca78d10ea2dc5388960c2597713e47846c2994d1bc2d854aba22ce585709627cbb95e2560c66888b2c24f4a78e608f60c5b8a713e4f439a5e1dc2aa2b866284af2be59cd18a914e1cca08670b6204a58850ee4ac15c4b13e58c5fc632cd49)
(k 9 26 0x2ea454ae857a520de4089133e2942dc3f17215e818166b19752461665aca18ce24a8183393a43c5fc8b0712462489191e4f8832360ce1548787f21a22c4289d25e5b897923206ab80b247a4611e144a096b2cc4f8d916b4bc1448304891ea188b0820852c6c484d29a5044f9431895acd108316623cb5897a8a09ac18b5a462e4405291c42cc47a3605e1040a4b30ca202868891413942cc9f01face27c3a8b311e688ce1062364696e2d64bc9c8575015148da06578448b30ca27c308e516e1044d87725640ca721c252ae91529e274a199f1722049794214a1fce592f13a3045b88315b1611b90b726c7289f0da5ad5d1292822a93914a9186f25e13d26c94a8611e1f8918b710e1bd1b0ab2d61cc530a0a2a4f4a78a1ab624a11a548e50e50fc1bcd10da2945c89d60c3b8ae82da2a114c48c11ca2952320c1dc4187291e6c95e1423186c96610d50cc789d0ee2dd0f14720281962045a7a252b19472462e41cc8705990e6c8a48aa16697880a064f8c19ca55c8d8438a940c9084d5d49488f2360cc9593d0a51164f4c19062923986c96622a1b29e8753042d8819ca10e22c7708f27a4e52312111e27cb79472be2524d92b296b18b197223623c40d2f1725094e14a40c6092f12263c6c957236588348872465b88d9232c228a46d2914312960c5596b29a1dc4f9231ca9e895ac611b4a4a68e52c450428625ec1a821cc5996d4f4d1091a7aac858832b129c8438b18ee4342b94313e0a115cb311b09f50d2f3644f44943f22a909032bc5d))
(br 92
(k 9 27 0x644850d12564dc92a92292948b88712724f89a94b6744ac2449317126a66cc49772b66a4a49372d2274c288f2bc2248513611e2bc5249f345811491a41a28f9770e61a4409253726acce90d26a1eeab98328626d2f0c09472aea58a70de16937e6247290d6048a92f0c25244e9ee56c8f9421eeb0829c4f8ce4bc2049794309265cb395b2aa434528a73dc22425244a424bc498b32a68f890a7216347c7117910a2ccc69a2272728488b09ee0f7574b785d08f1acad82e91a2452125e1ee8683dd5d2cc302359ca0e23dd7119725e2a8978a21ee1ee47c978d668834489624af56456c56c928532f255c4d94322a5149a890a7243c245912e2242b08b092f1c441c55027d211ac489163955914551c2bcd140c0a64f8b32ae23c8189b07a0c4408d12422444945d1292b622ca39ca1ca52841c7111a244932c4888ad8e513a2ce819110b314a234588fe15421d1b12128458c479160aa4548f962514628949ca51c4998308b40c4893e55c188b38ce46c7118d2145dc388820b358c9194326e40c889572b62445092b23615c5d06d24237846cb143c22a8191f16648cad85d2de55c83ab213e9785ec8f90e174ab859a2226a554ca89b07a124ab88f129174b121e25e818d1087524c484d5112b2ad8888b146c27c6891109d2c5151295bc11eae89f18f67c1948b1ca9095e0615932cc5f5830a554ca28a4a1a978aca2a51c4545148a95e21c9791f1ca2c452a5205c53925e344a484f2bc930af1cc2a6c9949302514b89570ae294599069584792912921c528b358c057942948c52ba554a6959604908a525ea18633dd4f)
(br 77
(k 8 29 0x292246548452bc28415c5245090f27c68a7a58c218851ac05d08a578a11a29e88225248c9b88d0cc55c4189e2a605995e2e943202a499d1062a6279414bc5246312323c52497963282404b712636a554a191b0ba818396588bb859a4241d5d10d55c4e8c522a2a48695d2424dcb12c2534bc88aa02194a48851663151b1631065f4868852924ac8d941624a2894a5e2a68785891528a314bc8b320e24d030a091b4845988528a5d56f2bca5830291891a362844582b82b236104570cc2999f272224ac88f54c418c0a8617715c4b0a9a365b86bd5d5ec3444184f13a23cb695933e4dc9c9832d22dd8f0b724caf2ae52c46c5b8932ae50d0f0a29572bd2f17b41c28a1455bd8935624caf28643c1a51120e4bc4794b27d3d53c27c871022964f547)
(br 87
(br 167
(br 123
(k 8 26 0x1572ea5a4c9886ac65bc688771572cc588498e658434a725ba1a1cc4387709666c609710d21069797b2d655c4a543166cf894a1e2c621a2953954c9084ad0d12247cb093d21e4d490885624624624ab9662b8ad8b312650c4a5771534bcb09891a2504625495142dc20c688aa4e81669785220c4998523e4789588f30a604a18b1a52214628a52aa242348c12b62b66cc3498f4f450cad93d356674348d11821b46294d21a58448963312505450c9aa69795746c11e9a8c1a8a4e49e8528932c432649a5e1dc304499662aea186052954d5d)
(k 9 31 0x46d530149711949b9552d22aaa0a360fd3d21a5844bd1109627abd8372a9af69c8505532dc0d14bcad95511659cb78b746cbd92b5d45d1115749a88d9450ce4991505b8e524c3f88b0ee12cb592b2361cc2b83791b2cd57055c94b26bd96f3064dcae91556411e6c91b43c36497a862de918a290140cb182144f4598ae4bc20d291125546284b2028d8508a910a3389311b3044d420d1b2dc18a8d95916f4a5370530ba24c8f09485ba7a8d95712615c46d5d09e1265648f25e2028187e04dd751264bc7511a6949132a6149c901152236428b79ca4d48fb121262dc9d1890e64a4ab9030b71228d89d02d96e16e2244f23c2912f0c4b5ea98932462cca193e9081d81bca91ca4189e9a211e1c4732c615290854a3627c4583888f10a27c2b84b04655c458ee08346ca98911534843398311b15455d6313e598498d12860de59a1e26e16e4494328a3642a99312146c41a4610119cbc877112524a999323e1c4a197d11643c9c91528a24242a060210fe16ca50da1d4198548b319c2cc570b3154348388ee0fa4285993e14a2a44198a0ee448d10d11032468083ba424e88d90d2464841990323e2749116eb3890891a1a25ebd8a4aa647c43d2910740d5921c06f0ae508a605754c8b09243c4891b0662dc438284490e6049174a5122418d10b713d20c2b89123650d232061064982b8710398a65090f1a29b83a98216e27c14c932064484342b94a47c15472aba0cc498c116e5d48d88da42554504889292b28a90f14326e24c86a6a2368187622a48c9d05647514c0ec6c94310e348710e624c4e8ba9351f43451b23cb1))
(k 9 23 0x509b22de47c92ae255c5b8448851b207327d392c213e106b8ade55c228d11ac13e6c91a35e2e2a4a3609c8ba489692c210492959182574728d108a24ccab122ee80830494ade1128d8a998355c54c7103b93d0ca2724488f54c209b21b25244690d23653427cb324427a9c98317b4a4830e52524989e9a21b2a08548449a21dc4f87316680880a8697823c6046b15311e8d8c2a862dc9ba7a24d0f2c62ce504aa9492d654ca191b24a20227a062ce1374554111e1446c8ada92282949750a91162cc154d110a27c5b8a711e8088f8a192f26a46d67092274ad97511e5049112b494404209490ba4a44797522a56c5b9632463b8a1929202292928d14f4504ab9032b627a9c9495841635e4338e50824dc6bd61364244b0a7a6245b94118145459d4911f344ad9290a0ac6808a992f2d650d0f1391414542250140d5921c4e44e52b029a521c45545991a5a4448c11393942283ba02c0880ab22ae1985b95347c5dc675531a450c07e508b31820cc5b8932c69493e14247d8908913a23c48c570d2688a991f4bc2149cac21662e88330627c4e87312650c024ae91a114adb024bc868b8ad225647d3915359cb083e9a22ce9aa922464bc59cb7504f7))
(k 7 25 0x5092f08b5d4c39422a44191b1ca2e96314153c4e84f90e0baab84905d1042a50f0691442849789d2c64289303988693e4a4419632842594f13521c4992f3dc21e80a0613e3dc2e94f10e8f829d2f0a71bc4285323e3082e8a92ba4d42250d0ee48819c8fa5253c3288925e2ae174b184fa3e2a47710f21c8d93709140c710873161cca994f10d2444a45109f4f44982a90a2ea388a111b43c7f))))))))
(br 89
(k 6 17 0x8f92f252234f50851f43c88b1010ea9e9024343e9352462c406d55c58926256b989aa92a08409d22b447c852726684689911612f3d4a92263145885b15a9384a4f521e4bc2d90d16221ca11492e424c9f)
(br 73
(k 8 24 0x9091326a47c514429354ec13c8f2925849e92b0b12b49d2ba5641e8a95047d214348a79161544043454119447c9f11a2ac2ac990504d121e1444f8fa368469ca2424e87291b0aa5888d86b2ba1d43687d1ca2c42ad3b20c1ca429352a4654ad121139214a29721351ac2b48b44caf0811210874a4b90d21fc448a91840434345c901242578569a22a4a29490a722c2bca78d1604194631028a83944f0c652c54854a2a2744086130445460458a1a1128d8752922144c84084523c22cab01148f2053d0ca0da538298318ca5488095a29a5c99a29e4a49d91f0fa5349a92f15e27c508b108f162284328d1504252428af21e574b48a11a24d4e514129a1543a98244cf5)
(k 9 27 0x1725784318a1d4a594510e264408851af2fe47c93a463d421c611410d62049d95221a2bea09390a23a4cd0af24e8081b4348790ea5786119a0fc4386f08e10c4686308f2a45696223e4eca7053c938d218ca29724e84e4af0d213a9e84ea822a6669451414d453d611352a452d0d0c50769389a9452c2484a08810fc7aa2611b4f4729450c1454538751123485f172172949ea16c5884bcc10ea22c990f22c22e48512147c1627a8fa2b449c409420f52a51307289f1ea5145687a91b284348921e43591518a1d4448938a0a8a1143499b25e55cad94f23654c1748d0ea3284fa7613e8984492109f242938650f2234a788531e56c8d84f95a5c88a93527a4049c8a90fa1345887515a688508b9152152568390864bcc682e9592343a855d3522a3d42e9624795e0ad1241846714e174628750b61132a4394f51b4328631121542a4d128a22a1d8b921c21c40427c552820be979532ba4a42c29c92926a454939454ac4bc6b13b24e4ac8b1015ec45493a36578158c08324ecab94b15289a1a4185849587518a51423c8b1122b448c9d292204204c10da18c304cd0cd2e4274a71a458cf525227a5248f8a90c658c40872ab2149204cd13927a3346094544c4e50d11f4045152911b2d23349d95d22a7aaa61232a62a64851337e242af95e19c4384714e23c2bd8f12349cbf84eade10e4086314513b54c478bfa4e728579820832bc7f0872522248a8af3d42644d4a910a6692f504ab))))))))))
(br 136
(br 119
(br 137
(k 9 28 0x1561d6a88a50ab1534e49eaae272339770671362949a9725d8a78772ec4eaae59c4c8871ae398344ab166264b38c308e13a3388740d2f2c64fc3c84bd5127e1e4b18b912216c629622721269f95e2e227e5c91610ab084d539434b785953931c48d3b2962762ae2dcaf14f2ec1569da722a2a18a7a8215e9f8a8a4631c1d431ca513e2ae558558bb5d4214870852965b847b0a194186a7a6a3146ba7a9082ec4f4b7274a390d30a27c5888924660859c2de6395624d23063a7e2469c90e27ebb8aa96551c819571ae1565d8ab91e4d48694b3641228187311607d0c52aa4f5571575a4c3a5e5342396329650cbb182162758a893d2bc2bc5b9ae2ce63853c4d4c0ab6544b714a59c24d6b27e35ca1a425bd1b06f53928e4f4849910821f4b68b1614a68b90a9a7a1725d89e89eae22ac9187d17211a9c85d8da4e85da5e0fa588892a232208a44b0a2e24f49c86d555651551554e45509eaaa57c9fa420896153b027aae244508b116627c5d88d89d21ca38a69725cc46c54d3d2765b8559b262831c5793d1622ec3492f594be93b24246c2a9a217155cbb96711619c4f855a8e1169d92325e5289c861cc72bec089f1a92cebe9950c727e5c9530671768d8a54d51f)
(br 117
(k 9 25 0x46c750aa8d22bc4aca51862ac850611942dd4b1212969d846caf93f1222ac614d439824c4ea565b4c08b748c9d891a369e9430a560c2244f0890a531c4985c53d2dc558c11aeb784988953c29e908ba121053274851e416ea792b4d430c9d8a7a6aa5a5214f29621d292ce2cc6b8fe26a27610a5ba522cc484c327255ca590356c13552ca795b28646c9196d30a24d2954409b2dc52c60a5211656a5648c6b8a11722ac8184f0ba59d471930c31821fc5599b2fa4e4ae9b528e948b91ae2ccc2a5e156ba95d2ce2bc9099330e1829795646c4796f0608aeab85793626a4f89d11b6044d5032960e2122275352b64f4419650ba10e568a111e304c314711440c458632944a455d2f2cc4ac52c9eb0e1a44f51b09d6cc46c9a93956c274a5a8e25661c578ca8ea9489aa5e09e27c3089b304b72c4c32fa20c1d4b125e0ee479612824e410a978834a45989306b2942c411223cb7126296948831224e8a54d44a44f0a98ee3984a52f2e42da358ce06f0ce1dd2f1744bc2749796e90897897a8e8184487713a294588852ac4ac529632ae2845c9770e62bc4794b242a18478ab31cbb04d4cf9564f44e9512c43c8850a3a7297861a4225e1b8b2a9625252c7718b3042462c45ac934a4419392ae2745c95e0ee4bc30d212ec2ec67097a522e4b301ec871514bcab1663045793d0ce55d6703f8bb1563b9832ce4856f0978af21c31855abe5bc33a360ba2344e94b0aa13a0e25589959c1d4a10d62e4106558aa93a5cc50a421421869094b0ea224a514b2cc4f4bb31d1f)
(br 132
(k 9 28 0x27ab289f2362dcb393909155450c8711b0c312b23e326574872bc10a629b222c2bd3b0b727e9b84398e304294bb09f5553d2e216510e95860abaa58b2063a7a4a449849a3652d5d13a3c84f4528a12a21e4b88b94ad7514f061a1e0ea4e44ad652bc9d8b2a3e272e095d0875545944398e9e86caea0af2ac2ac5baa631c5389e93a57d1b0653040ea278f206193a304bab5aa58da0411b447c4f41697d1323690e3529582bca51e4294c718214a5d9712eac280c2628a12ea1e4538da154a587514a5c45d8ba14a03faba528752bc568b918e1865d8c5182274364638c10ea1e46d04f9693222b4a79612749c9651b23045991b5c40652953d0fa46c608b9174450358c28a52ca29c629990851321d49d87915a2346d15346caf094af22e8ae9762ba60a7a30a6381d4bb236305710c404e98a2cc5594334a5a48d8a70a8ada2c976244cd97d2ceb89410bb664429570b28fe9f860849976ae8a582c9712ed7505d8ce1fca511b2d25449c87f27650c3695727ec2a5e2b62ec5685d91f15530c5b90a23eb39850aa176978638ca5d4d1030d3f26e4a4a6af656ca782b28616c4dc732ae2be6b87f27e5741cca704f0ba27d1f5bc55cb32bcb1830e5296b10e2dc9b83d4f430d1f2a253c2789daea638b58a70c55049f8b32861cd1b06195e4885ba9628229e9e93712b2d627cab1662d6a18a096b30cbb04f1551d4c10c5049891106bdaa223c4294314e30a5751b18261cab93f4bd21)
(br 107
(k 7 30 0x4a424d8318e1fc9f8c303d9294ec5942ac8b2aa958558ea1fc4989f16e14aa98b74a45586d15a2644685d2a24dc9f96328620c539210d21263995e4e41748509d88514a5798a9e8628d92a61cc6194724429c949821b24fc8713b2ce81831cad8a726e55a3613653d2f)
(br 151
(k 6 25 0x1471742787d4a4ba88d13613aaa9351220a2af8c12ec4c85da361e49e8af9621d49d88709494753ca514e2ac9f8d9)
(br 157
(k 9 23 0x2949d52cb388b2aa5d49192b15655c9080ce4e853cc323e568994d44492307a3641a47516613d5d56d0ab21447c6130c29d4316651c9583c90a1666c81852148c09c870ab1b21a4a593f10e3988f87a2ba2ac29d3f4a4252a5b3a52829694a6a554a397510a5c86ca066384a440c870ee29d352aa3145288b2c447c9088b2444d44f4c714b09f58cabae218e948878fa5bcc2853aea13a448878a624c588a598a2ac1e8852b65b84f4aa8638ab29a5245394a2155d0a98eaa884298a18eb384acb14e425658a062ee65cc184f26e544819a72b69a8559712925a4b393915d6149a9514a448c589532de1dc639412ea5444988f2569f8a18b72a2234b18b10f229c9c97155c4dc2869b8c32ee0c5214b70ea2864986294eb786288314a8f852aba14e9f81cd6f6940acb109e2729a8b898332a0f65585598613c9f95d34a23434935162ab80e69eade27c598c30aa29458cc50c52baab93f2d2ba89e8852a25bc8f975112504c703b84e8ab3155114e59c5288718e4d503484af12127a47c22865252614c1)
(k 9 24 0x2ec4e8ab9992de4e44f5911391e4be8b947c5bd7513959c29c4fca548c4f4c514d11e5884ad3d0e22b4ab0c1a5616e91939286176a083bad618ab885d8c718c3393515740d2108f8af13a5295510a4d4629032644344e8ab2ce2c4909821230852dd212c65742c49f2d654c4c93906750d6f0a8a468195709c96219c6395734e5acb19432ea59c81a1e2069f95e51c2529088796251c48c2949a8c54f451cb113560cad93a2444ac6317140c4c8c130c13a43cc326e2cc6c8c152c1d461843d352de50d290c52e64f4a5a422444a4a52063046386710a5d89493d04889b98a5786296226419d292861263f8c748c6089e9b215e5994b0de2ec4f5532ae8da9e0c30c32ec9491f484a98a88bb25247c8d88f14e588a7a8e18651cc10c359c2c4528af2ac53c8f9661292bc428f217629c8f8c11161769b92923626d3d09592318f47c2e5512be51c37ac61d4449290f6638d91742361ecaf18e5d424c7330658c4189f28e1a50c54f48514e06758cb58a70f6504a1ace4d4246b392b14e19c499294e4c304289aa72949832ea46c8f8a743c48cb290f2ea59ca387330658c3f89f18e458919b216331c6102a95e4fc5c8b30ea46cb10af0619624f4428b928ea78a71b2ae86194740c11f31cc314e4dc8191b166364af94752c0ea6286c93a0ea5894723e29c5592206198e40c8d87d0932dc3b88b13ea78890ea2cc6c8a726c48c0a29e87a4ac908910af2144e8b10c240ca594729487)))))))
(br 107
(br 99
(k 9 26 0xa9a6e2b45795327e284a50ea9d84f04f6545c8730ab3d4b2857061a521462764e4c32be20d3d26e13c30c9484f2a29083786d2ac27e5590f1123994e40c51c879030c666885051851a7627261a562569a84f0c353c47895a1e15e6689e8c627630c418de18681851a6e6c8a38fe27a1b23d49a8c328e29d3904a53d57453a7620c4a49085513cba83189c8529354a44594620c9089e92b29d670651cc4290327c252619470851562243c9033651b0448ae8892b4418569ea1cc3f8754a45c9031864384a51b13e80859c9e8850ea5185c49f4ac0f62340f653caf29222c5527e3d4a31292921d4b688f0d220cc10a32143794114212b4f4c34ec2521164f95721e4f4348c9a7e30cad1065d4a490e05d10a4d49488715a4f9830ae94e28c4789f2924fcb994f2da086568a110e30d3b4841a4276568a71eccd01b4872b4608af14e4a4c1a3608794f27e23cbb9494ec3691215c2dea397b10e4f8a111a1fc378c3147334b912925651c4ec9584ed2127a3349595ea18a1ae64fc284c323655a2a1b251d13)
(br 129
(k 8 29 0xbe22c36a561dc609390c12ea9b86f13644c4dc8985c94928c9a9390fe454511336441250d0932444dca8828c528ad4dc3f4842bc5d19f12c454c109989ba424d48693f272304a30fe318909d64055f1752646c8a727cb3853c99946c186686689c94e5c8692661dc51d0d2261462265c8912025fca18eb10a2b4608d914e4f8898921bc53c8a8af151172584a48c115a9b862a1a9088a9335053b04ed3f2be1b42949f2e4899411154e4b38770deb5813f28c5088d0ce5c9413165f43b89f19626d151b2124398eb2024348990e01321885514a27c9098a21cb91261e46ca565042e53521e404554c12ae44cc30315332b69095710e30c6587b54c013cc514e1bcc34ad772264dc6695315e4851b)
(br 117
(k 7 24 0x7a8a50e251c558992122e4568850b9276256a3a2a518732a62026082924d4a19392ca584894a48088528e4ac478630e69984492213b454908a392107b07905728cb728e30439a9e9491627e8988aaf6b0a525cca32d6172a395327e2729e8850c2334439131334bc608899151cc132948ee146478ab202498948a510a3348094315a4fca38ea28e8d957)
(br 134
(k 8 24 0x27c2ca2443144f14e5746c8a993f4a4525550ab2944cd352bd2f0c21fcb189f93332255453caaa5e202ae8978735d4235650c52942664fd2f1334e42b09c89327c3ba261394a49796927e9a83988d14a1e4590890aa4eca492f2ea534b687926a1d4ae86c8c52443d09f8ee4042b8932ba1d44493314e27e244ae9562343c981184a31134ec6c87d2fe32c4189b11e29c3c8934fc3f828e9493328d631136444cd8315d2deba8c65c8912aa294469892ba5d4808a70565ec13cd911318427229ca34fcab8578e65dca99160fa5548998222629c5252f46c276c1861828d2958c489832a6b39132ae2268d90e1b20a30fe26c9315e3a8a70ca23652855a023045c99a27606157d332ba6246189fa5e1e48d8a702256f13624c368459226295d14e578cd18255521)
(br 79
(k 9 35 0xf250c2883f2c630e58d2909a22a569092a22152115f4accf8b785baeeb38a88e64f5330b71725245d49eac61265694d15f59c9a93b4dc276b799f2acc78c313b5ac898b79294bc4cc978ab3648094654c04e0babba9e554a094d31e62c0a54cd4f10a9d9630fe26e33e629722ac26e94b0e2663589baf60fe48457d3313b64c4c94d04ed294843f9930a358cb381b132a78491a31163985195695812620c3d97b2ba1cca353c4dc7f4d44ad6b05114d4a4a89352aa50c55aa626a6c8bb8a696e64c2243f8b7266b195d106126a98a4a7650d3d0f510a5542244289114a62862a664d52f13344c8095e0509292761cc53a42264a6a6e4249789baca25e7a87aaa6266479133044dc59c5b8ab08a94625ebaa6a174b78a68f29998727a42460953226a3852832c832242487113218a266a79492424488f3325c96115d62c2b9431322349b87f13b2820fe9594333663c6196b26651d631474f49797708f3d41fc73212518568a781b1214eca32a615e9792615a2425593b0b61fc9795311e2645290a0a398a45434912129225331331fcbf89b1961243e9530f208328d211862144793d0af1cc9b89e13913b4544c92f0ee214b088d28ca388a9371874844697f25e1f4248cb5d41987927a54c2e8a511e1465587f244244454f5212264aa9821463050107f29c252518c10fe53c3c855a7a4dc4288f091454d9095ace2ee2149986ca121469b828d3723d5f0a35d4bf89b9962522acc596105664cbf88511e5d46c89b18229d3b0d954c8b04483f9473145588f2c20fe6c93728c8087d0d629c870be8999212e4529552823269b89daa66288f1414049a8c144d3f)
(k 8 36 0xbb9130be0a6810a5c8ae17d8307b4f4224a7142294469672862b50f28c43c9133e1fc37a56124479570e61465581e88509e0ab50c518be96330695a2a1728796114e2722b8498e622a4785dc9b94315a4eccd89b33e4852b4a455d132f640415cbb9372421fcb196718a4a49c93d2dc4d95108a64c37957286959cb0b767c3982157757419949226242a088d1414ed332bc4dc4549d9332c22e5210ae1148097711a4a53f13f11a5042b87f0de5dca790f26e6c89d95707f0a32dc37a66a381832bcb721e518d90fa4843390129214ca18830e644c15e9599a8d89987309313936416e32d371ac2f94f2929e895a6a1fc5c95b11e087a7213c4cd2129250caf0e694857a361269f88d92251c26615e5c93d0862443d87724c509212b61bc4d88f28e4fc8d99a21c8990154c2ae3d90f236034a4228c892dc7a91327e1ccc1))))))
(br 99
(br 135
(k 9 31 0x18923e31650cb097726e14aa494d2a253c9c8b915d1e44384da8e18c579490ea18c37946654b996f2da2e44d8a722a2cc398c14a429250c9b94f2de8a8792c64fcc499a07b4f4a18b33644a4608b328ea581383d0b78b91eca318233434a3e0c640c608289661cc4d96f54d3b10146c11f2ea51c9c929146528574a529d3b424424668ae23e46d6514b2565249f937252534a186313654c2953d14b0a55d43491513615a818851820d657a763262e439ace0e628c608532ea8493e15e2ec2729d91f28e8a9431660bb4f55309f59c2eccd051a3e5385d8de46cf508909b0a110a21c4f8aa2245c861c9c9122e49e9711761e45087a0893d453089304a313d0a2a984ea1222a6683396626a8096e06b0ec5bc5249d2ca60cb38c7aba2ba6c95308f51c9f93507b1b25341f86694a285850e214642a3e14e334358ce2c608d1b2c2a3e2144ea362362e28f97630a51c5d90e09d276a59671363d4c297519a364510f558429e2ec6c8f54d54309f08747c3c88f4043643d9771722dc598a10de0f24e87101694e27c3d8d62864d84c90a0d61f8a19761328088f9010f2364378a216719a5d45c87153c5d89b30a10c5986b0ba93ab190908d3d49d90e9589a84d44cb06524b901647b404c188f2761666c8bb14e5289a90e2962a85381e9b2b3852d4f29214d1508f42453cc14a4c3)
(br 143
(br 97
(k 9 28 0x2d211e264528b193a9c84e90a2525d89a8f51766687a8cd29e8a8c08bb14a4543ba4223cd907a15c29820c8d0945d89f16e2ac3b86698313e2644fc8d0aa15ca10cd1fc3d83f8692524ec5089f07f23ca504f8da5684687728c2c64c8a10572947a96d2761545790a083214aa93b0ee1ec2346b16e2844f853946b381953d0ae2dc608850cd2644f86094611a358b18fe3447908f22a28c578528fe304294ad16355413e3f90a9081948f09920c608d113e2b513614a587f264af4f41fd492ce11e899212aa1328a97f18f1ec3346b0af3645d8a685094a14a538c78f620c2a9551a72142651508d3d56b099106ca82aed584a2a6b19671465589c93d0a329c3b1632da524a79672965fc3d8574ac0945187907b484b3a5214654cae8ae8a332a9f851a5614a23ccd0855542651548c69c67d5329e0ec539671460baa594907f1069587b2c62a6c7b0610a5547a9152dc15e1e4518f5182468710ee2ac364830078f6294159132740ec4e90a2dd3b5bc1fc6c90e15529e15c165952ca106428792748489da263341fca50a54a45d83f9ea14ac28cda8e2aa454d909d19a1a28993b0d62ecc8842aaa51c948791422b444cf54e4510418c111e4e83d0e20d65c83f93e2ec4844f16615a55843942176046468ba26427427cf526a4ec428f2132668598a113e23ca53ac13227ca522a55459caea6a44d01)
(br 79
(k 8 22 0xb3912578b91325945b94728c0d6578a72a613a5cae23041385c84f1a43f89e8a603d294aaa122ce4d4b995627a2e4bb048455055156b195e29c809472962724544c92928e4ec9a97241823cbf9932ce0cca38448792765556b0bb275633ac112a3855aa6404112a3a6a26a9d890aaa2ed13068a721541b413b0f475aba5291213caa90104f3641589e87f2262745586d1a23648506927a8a8bb14e91822428d674e49e93f2ba1e444c57d630ae51c3f0891444eca98792ce4fc6308315e54d150b38ab2249e93f0d2174848c10f2268298fe30a1768990e27a44c418af0fe454a98511d621c6b0a529cf5)
(br 91
(k 8 20 0x139226c0aa65245194b6c4cd95f1b10a35bcf50349ea1d834a8e0871a50116f2922461d9013345bc6691a1062bc518cd16644d3b0b790622429e4edb108a3d4ae96f0f24d4668a114453cb31465c828caf06907ab78578ab66c52cf52023d8234890d24f49c9471321ea1468990e10e3f87913d5b4908b1a762265d85bc9910a2cc5193b15666b0a1423d45693924651c4c8a31372724e9852768483021e94648c228cd0831a42e49d88515612c438f522c1164683d0b91ec5550960c594918ae0f65989d90117652c9aa260ad334898bb1122844e94b2764245ca8e1064ec20c898ab58c5d8b3a461e45987b66c67)
(k 9 27 0x574cd22653c2653f26e55c2a2758b9212334898f5524691a4b395e15a1e8349723d8b319a44d3b06360c574a792b26e5545362411e6693f13f0f6848af22655c9dbae252d6828d8907a595bf034b12d3827e669672524dc3d8c63f8b188985999a274579571769184e13b15eaf8f534e44c66866b3a1fc5daa614e27e9d86b17654c898f508b3ad471870831a41f83d2d60d23d86c966112518578194896145d8b397230a848348a203d1edb116528c26e2893d54c4e4b8a2630a44c849a2918348af0cd6c45d8fe2462bc298831763349a94924244ca598316675807f3aca58cd58c419532265689d1465245da8e43854c87176294af89d2aa2bca492926a246348919d629c51a022422cc3343353b2e2116758b92aa2ec68a462ce57859a26cd823423c3d9d6554ab83b0d10eb2348722691891b6213f48d9b0871993ac9d9a737e1ac2763db3611a8994b5c41ec5308d10a59c5087f12318d530530832461fc7b14414e3d87f08d2ec3585319c066aba54ca7a7a2bcaa89d0ba919131a45350112c226c28eb0a503d9d69e8cd1990a513a3344f58b28eb295511a438274ad44c27e3f9292e421c6948c16d48c84913614d896f54c3acf50eb0f6cd8a715c3363d53b3041ac5f42aa34a4615e9a8b18c62c6b686b2e6425890872cc8989193719a13f55c5750915c1a54729203f44c84ac62d6578919092c65c4a494a11334ea39235cc112b1841a267a848c8d8f52a24196357c20c1ac632123d8a495f13f3ac8993d2cd6502249a9ea3449f947212404898bb292b29460b194660c918713a23126c8a737e264418f6334d397f16644d3b03f15e26a2a29d909624668a116628c89a421ea51c2ed1315d182644528f526ac2858cf51829b929115484a48509091352953d0568a23046900f2be5fc2bade27e46d0113d2de3d93b54cab))))
(br 155
(k 9 30 0x424958608a30c68a8852961a4458a114e51c9e85393630e1a4a50af4ac8903d912424528cd1bc45421ca38a513644a062cc0754544c94e4a4a986b1cc4a50d10305e624b49932ae484a588b0e62cca9a9e9d865440d2b4ec2e440c9b4844f4a5051d8728c4d8a74a4298730579492c22b45289d4854314b1fc5d89daa6129294a38d10da8493e1290b34553b09f424669b217211e5da3608945428d870a61769e8a18d2112608438fe2c65391b3d44ec4f51b44c27d0109595f2364549d99a09b334368d60a9a765448d8a50fe58c4da42578334a10f6604428d9202274948bb1364383d91514e7a89092942428222aa99010f48d9874f422a2527a89928e3d9011b22ec668af95a2565096d141424199460d9424b2a7e2a62ce9483186b1b219c3988b14e9d96d15a2744c90927c485132ac3d4a7858c4f8852964841791b11553c438510c1836a768a95e4494713b27425629972518691291fc4f49094b54c1565191b29623cbb09d4241fccd20219b51cc99512f658cab88527252cb38a31564ec3597f2a653c4fa26172404b32dc27c1155d4c1a764e45291b18558ca09ad3325187f2a64344784492917250551312b78872ce50cc696b2be604a99632c22949c9550fe2ec8da424fc16e0c651cbc90d27e624b094d2aa518a51b2b78528fe2425d901212a784acaf0ad2769096129a54ca89472364e45da7a1724f56504c8e0aa25049c8b91428a85086d15a584a688521c9f81d4ad404504a50af2be4848493b11e4fca708d1566c90d33415eb3832a7e54c5d92144d23)
(br 163
(k 9 29 0xa882e51514a61cd2ade14eb190d2be51866d294f481a7655c2529e9d659469d7508f334a09550fe0a521c5391530d5d1a2404a996521a2e428d4d13b22aa189eaaa5042e461851ace1fca99875444f57b09d94609f4ed1540c2bea19a716e2e49487914a2ecb19033065bc3b94f3ac041294a88b922a618b29673ad392ae2ba0f25054f1671152825c56f54467c8b0aea7a2946c8a729ac38aea765ec5d4c29712f654d6308f55c61c29d634e45bcbd9572c6404df9152a25855f0a8ac22ac5c87914e55d03163434cd48c14a29d6714328c949551a24f50905293d0ae54c18d7718227c0b3ae25846895d10e614948c14f56330d2313d3ac5c955141424bf96b2ae4d48a9494fc7a84f52952c2742945c8afa2a2ec5d4c32026bc4d840c4556f30e2140822822a93ac19692ba2ecc3175149454b90ea2ce52894a12a794614a758818fe1d6bf8b38a70a34548097f1d69f95715f21218657d5710a13b29c1fcaf9713644390113a604a51092ec276b789f4544253f4f41862dc5da7a214458b5a7e5a4a897f29e2ce949ea1d620cb394d2ee2fe8184c89f30c9f8a352c29428c4588090e56843abe1362f88d1012845bcbf9030624d48697b14657c9d95615626416c7b21a5dc5193b2be5382a8a72e42642796e2a214a438ab2be2dcbb3352b0c4ace186534a09090ad3355d1435441f97b2ae05d9013345556709d2e48499b53c22aa895529266cbbb3e29e758ab07e1fc9ea5629c27a614a895d29aa7ac619a57cf5095a12246809154fc604b18a70872e47a95f4a417129aa7929574b495528267caf90d1a24fca48f523c2ca4348f17657c8a9031123ad3508f15f25666b061413349a88f21a5245a5292aa40d7f2968d82ec9e94d2a228255ccc8751829f8d10a359d230328c148cba9832821648195317650cb684f21a554d92fe08548d4f0d94ec7a86f13f08f224558651d659c8194b4d513)
(k 9 25 0xc3059a125d4a59d33562e4a78c29863ad2b1fc53d5326a186bb827a594cd2ca294cd2ce80834aaa14aba866b4a2ca1e45295534adf866a72224295292422747f1720fe5749ca1228d231ab13e1d49a9012be202558d63d402ac8519a1f89f15c37891a7210c7ab2e52c9a861a36898b397522652cc68cd28255d3b0304f5167484a593d286958b319a6fccc9353165aca991b29e32a9190116b24619748d212ce1ac3195f1563fa2a2564245c9492aa54c4f92112b13e54c84a7a2248a8b58832ea265150cda2a5786514a424669410c3365232a619a3a86f53c13d1e49d11e334eb0cd21254c8a8eb2ac7a94b08901549f28c2e8f5454b185198654c668a529a1e4b090d15138a434d90d952c31a8aa829d826c5c8c31b23353b21a50caa93d1290fe7a8eb13d424a98d60eb15e534aaa4626458cab0de4a4a5a0220218610a558b91ea264651735343789f0d9224365392aa1ac9da26b782923352b2aa534869614eca193d13d15a48c1dd2911657c4f4632765289e9291d425666929424505011412464849e8b195522a4ecc31120acab26a2565751b0a32364d452d293d4a7)))))
(br 134
(k 7 31 0x1534bc5553915b2ae654ba9872065c4619431554e4af12f3144bd2329a22c2dc9f1835bcbb2c257c9084e4b707d09b0fa4a4339432bc9c903236978ea1426288991615eca89993e52c55c99a6a0b7274518711822844783f1624a4c3113604488b90c65da9e236328438c3156264a503a847a5e2e45089128e5d86333409494a3144783a92230c3c8a117257c4c95e3052f2cc538644c39492bcbe8d929e304ba95d2aa52d3b0c54fc65963)
(br 135
(k 9 25 0xa186896e4bca194b3065cc998629461d52b1161a20d64f8a32dc27c9311e5350905193e4bcb90a352408d2ee0b29b90e848631625989794e55c0b72c4931a211e2dc9f1771742dd4b11b28c27d6b3d427c344f50854242dd1b29a4a4528a751c29c2144f5391ea4385d09227223c9a949276979750c2454a584f1532364884bca71cc29cc10872c45c85184e96706528cb6a523044f4531ea0af4d51508f2cca18a48bbace244848f52da1394fd3d0af584a18b32de3385caea27e4ed2f0bb23e24c809152de3646094f2762724ec4293a584a582ceb590e2b894a7a25ea9a564f84aca7a9613a9e89a94625e5d8851822cc8d8b110e5b84249d0a992f0aa2a68a90121caf11523e59cb911528e518a3ade25e3385d8a32dc10a9eac20b13d51b344c309f17d2ae4bc1764f8a89492965343194e344b39574acc32662cc9ba0609f02795d27c8a9811b22c45b9860bb9464f8b12bcb6a5224428c4fca1986be82bd2916e4588a9a25bc26a3453b23e9b8af8d14244d51b0a33d48199607726e4d4488632561cd532d61152025994d02ea368f9430874acb384714e236b08572de264c31534eca38144b32e4cd)
(br 143
(br 79
(k 9 25 0x7f18a1121b2628908ca278279662aa52c2b0c552444cd11674d4226424ab2de51c5289da5223c5b93314e18a3f9371b29c85b89a81959c58d292ee54ca388f53c27413a9d90e8a884824824a12295290c544c488db843a12478ab123226a38a3868a6a5c8428c506d4d5370b9454484a594e5d84293913266c468931064bcb78bb14a18527e2bc8704e9465b8c10492ec4853514a948910bb13a5385d8a514e52c52d2f23c4393f5ac279152aa66cdb98f34e5f49197f2e65bc8992f1872ecab0d90d10e22b4a32963042449d33607e3e8b194e4041565192115e244bf94b13ab789c96e4bd670871772ec8991515652c4e93f54c1463f8a70c514a4d4bb2e46644fd2922a4d4a496d2762ce2da51ac64bd4730c26a4cc4249eaa6574bb1820eeb7855a5615c329670a34fc2acb395e2dc979ea18618648cbb01dd291225d9152024cc448438c32524e823c7715c589135dc4a4cb08759c2ec589660fe07a946b392322630c5990113b6048704f2c4555152de08913ab39011823b9291292ecab0af22a18c5983d14a22c8994b2e405892f27a61d351a74fd8b202558931821ea5d8a510a27e9496d0c34ac2ec9d2965546591551ceb)
(k 9 31 0x3d4ab89d17257c559232764e49b98721c13d1b21d4b30d22c48990e09c4e8b908e2acdbac61260d155c4bd1b21c6189d1565d9332de05d5dceb12f1a21c43483704e14c2d85f0de1544e8eb0d61563ac93196bd8bb821cae9a265890aae26e186bb9574f42ac2711b3340f4eb4fc2529d95329a5449e94f1865756326657ccb2f646c979570d13ac30c851725bc66ace1760de24c518ae85d94946cb30f6166b3a5e32c4dd3b0694fc468ce2364dc898b12ae2ac3ad2110a23c5c8cd01bc472acbb03290e499162760c32365ad8522a5f4b695f26e22c998b125e2be9d94b11b334334608a53d4518979765cc5c9662245694e17229c2ae29ca9a5e0ccb993f34e114589670f648c5349a92f13214e2146ca522e4a59a72e6619660ec6886193a10e344472de0a321c4997b2365bc9995695829c4e8b930c458cb1092b65eca792b26a3ac3f98f29257cb99832263451b059986a992f2965bc9980fe5982993a23c454c9951292334b6aa615ebb8eb1726183453948caf94b2662464ad2f12322d57024d2f1666048a9292425bc5395e1a2558cd2964fc458ce1669b8ae27e2ec5188b1263181ec5bc2844bc8913a55899a761bc284bb08730c1d6b78bb0e2154378a3246bb86193515a5544c93f2924ec3287b2ce4cd531666884ea6e29c29c6c82b2f62b45da521864bc5da56034aa6559371321949496714e5dc438450662345987b2764595e24c7705d51c5c40760da2348f18621cd126e44cbb13211308221c9088b344ab14e1949d844c46889aa6578c30c652ccb2521552ec9d0b9976b6868a120490b124c3b8ab13a5da560ea44c9194714e4a4a48f53042accd06188715e194d128c1b44285526a5c83d44c8c526a214c32ccb7))
(br 163
(k 6 20 0x75424a095118a554a48c30bb274948f53069589f2462749c8790ce4bc51897a265bc999492ce9b8b90bb1467589b98229e6693b)
(br 89
(k 8 32 0x2b628c958d10bb4f44d93326a59caf10344c29e5d8fe8d8ad0b74043365d96d18abe83ab062421264051b23c7a8b11320870874dc4995e236b88b115a52c2ec8d94f2ce99901075a362b4808a226453c7327ea985ba761942a25794927253c7a8b127e24c9b8c515a4eca5a525cc6c87b0abaa61b24988da025dc5b90316261814a8489929640cc32763d4a703995e4dc6c93f0f2304489671324ec328399863d45888f14e4f86288714a23c2ec9f0af4cc9d84d1324a49f9671625cc538c32e4404428992ad2f)
(k 9 35 0x4d415c15c9308b52c9994911e27c5584f8d611a849762146089d0d11e44aca30f559c4d53b09e9a28985599a2e446c113544771d480a0650c9186b13629484a6e2365b95d2ecaf0b72641f881a762a64185b8ca2e4398579464a45dc5dd290651722c42e535146212629331ea44c4a499106344b711340c1f93e02bd335dca59532749e9832be1fc5c91b162126948f60948d105e4f8492a65745d95b23640428c771624d4b730c2de81a7e16516e2e4aa9511224249c93d14a4d49d18a36494831419c9d2bc809352ba54c5c8eb2be4f93759c13316e54caf07e2022382bcbb19c9e89ea122269b8770fe2646193b1ea68aae2262dc9d90118a50c9e9511b2304398a327e574428912060b13ac488d959c5285b8fe09d2ecaa9010c540d6d19a3d440c688770e6294a4a6e1768492913b212959560d1156176ab84fcd12524e4eb1774d4252a997d26aae868a6e2e42ec3f8b11cc2ec559011013ac328b91a22950310146c5b95e15a668d921c049a664044295e26a4e89f344608912963342bc8d8c32ae2e4488cd22609e849762121ad372a22946c92923d2f13730654cd293930e55cb38a782128d96d13e1ac429162846595709e916284c51093445553913552c4d8c11095bc315331469b93b1d62e4b70eb12f10a274b98eb0c65c4a68a33022ac6297658c9d89122642452ab60851764dcaf26a9489d865aa62acaf9772f655ca58c11462e5150b133414f2ecc193b266a896740c2145b8c527610a948a530c4a499a7e9081fcb7095a124f8b927618a3d49a9864fca7)))))))))
(br 148
(br 132
(br 144
(br 114
(k 8 23 0x18631d0d2a25c49d34a294be83125e1d90af0b6b08b94353b17d6d45f44bca764415ebe90a2b609d56caf26e49cac94b28653d9d05b85bcc32bc6393ac285ccef2c250c9d83094e52c3bd3f24c6ac458732a60fa288311021847f12f08d086a5e3bcac985164b08510fa294af12f10e27cb90af6749b8c72ec6444e98d0825c4329b526e6a4a98a529e16e4ecb88c32d2c2a3e29a1264ed8110261427d1f11f30e24d690a72cc56cbb0310f43bc518b713e4284e87793f13624caf2ac49c8f89316e3fa7a05594e938a30a747c2754f09e93a9f84eb3616e4f8651261f4cb11f13d6b4539c50ea5c4a994108a654a895933a1f4c5)
(br 98
(k 9 25 0x4bc0853bc3c9272bc8f90714eaf953054ceb1aeb691b0ce28c53850a5e5484dd5f1ae4f9231614ec3bcb30579075b4598a733a24c22d952a635c5187908a4eccb08523e6b4a992f20e2e43c8d70da26c3bc6b9231d618ca08b315625e5188514221ca913e1f453aba10a07b2ac8692f14e778ea0f630a658eb2942144ccef13646c758b30eb22cb70779264bc168ab0f24345189f08a294c30165954dc27c1cd3324e20c599232bc4d93718624c1448719628c8390a0b56d0af11401093e20c5385705a24c43ada578cb08a32853d2f47c146428a12e4284a50930ea869760ca1955849795328208a2c8bb0ca1e56d2a208a1f4cb09a6e4508850ef05a5046182a4ec049214e28410b21e56d08aea8a527423e2dc174ef0ef30c3bca08c31d41656920e428d713a6e42084289395d18654c2145928252cb191f654d49a509f1958104f8b2504b094a0ba24e458bb13e1acae8c314a1d4a109f13b2bc538b71ae16e3c8c332d3d)
(k 9 26 0x5483d1562be1ee4cd3b1730ae55841a3e7784f8fe4042ee1f47b0a1aeea688f1361562bc9d93e1742295b1730811ecb93ac0b72857715e26c5695b28c0fe4f96609315e4f89b9ee5d841cbb27629a5b93f48c1d6a687b91f2ec47cef0b717d3ad3b0409762e9591529782b4518eb15e4f8559ee56ccb07f14d2864fcad87f29623c21cef0cb2dc9793a1722bc478832ec1fca68ee2ccc31530a114ea69a90790c88f2b4a7a2e45184bc658f2808808f7256284850a12ee54c5c879584405592e228d3b24626c5c94d2a652c8395b2fe4acb99612b2684b88cb574548578a68af61c14c1d0534ec3f89d95615e2accb2e2062ae8b910d29a4fc9d8cb1de164619070aa0ea6387b87f61ca165431d5d1762ac3f9533229e9672fe2baa793727e56c1654d25e2a4b895917225e80a3e2662baa0865ace56c4ed3710d57c9791f1524057d0c71ee4cc4788724619430ca70bb24c31d3b09b4bc65832d072a44ac63946308808c30a10ca309532e22024f59506527c7055915d1444f5b50a12e4a0886b224bdc51770a73bc2ec54a5e1e4838c718627426e8f9230ef1ee9d8619421865d83f91f29c054598a14bc610ab09d4bc618a315231c511811422ec8f83c9661de9d8c32e24f87b89f32c174508b924624c8382e93e2cc22c2ec9f16648c29d3b3dc2bc7919b32c29cc306131c31614a5)))
(br 123
(br 122
(k 8 26 0xaf99127c3e97713d284d727629c4698114615c2a52f2821422cc2b9812a2504a59430a94bc8f9372761bceb17259c3d9231561525b8d915e2ec0a6a98b48558c65347596f15e21d371062a69d96b1632a26bcbf9a51762a454d390ab5acb79451063988fae223e5185055328a22c9da7e16e2b54f0ab116b985b9672cc276af94f2fe5bc5b53716928a5bcbd9712bcd79992822ed430ab27ebb82da36a6e5c4a288327ea398e29e2e21c4d48a5594e09a128e2c652c5f4a51562bca9a820e2b48d496d10a2e246aa20368e250cce97d23413e22d712643e87929620442a8a165296a08a514e5153d17117229451040aa25bcc0899296364578851762958504087d594a906d0c70812ac598eb1cc31cb70fe28c28c850638da3094b1854e42a69c94113d605d51692de214a593906d59415581165644595850815f5ad0c8aca548a29851522acbb2852b)
(br 82
(k 9 32 0x235711c46c88aae97d372534578e231c658b30af5ac838b90af4acdcaca6a42ca3f877ae20e85485597631c579d516161c2bc7f3728690710632d6115e6348f9592865349e979372365c10bcaca2c8b28658ab30605e2ca4f47b0834ac712fab0b22176594338cb31a23e32ca7b0627632daf0c453417632907594568856c4d082ca3bca92ac1847f2460fe4f8308522e4b88550322ca18899092164aeb020afa8652ca992b5945685516553dc50ef28e4fc1ed0d1654aca68ad0428ab584c187f11a594ac8b0b3aaeb2a2f219421a05d194659521ad6510a57432a9e85d3425f486a56b0886b8a2886c8cb0bb48c534c18652ad850ab1961e85da5e2563ac644c715ea2833b3229c2ec418434ae8852462cc639612ec568ab4ac50c164c70ee23c8b19625e5387b0c71966c857c590fe5743ac3e8bb366664b79330b22d6a285d17304e10a3f83d0bac2aa621a5394f05d4bc434ab2bca10710bb15632c59477ac251d0d2ba0710ef654b38615753d19d0f428414275aca2ca548fe106a281de978b3146434b393f1162756515248ca395319631c5902c2cfaca5f49305398e32c2d89f4ecca8d90ba2bcb5ae2a088685d8d60d6659672460cb2ad3f0af9764f89191f31c22d4f12b18e2a88f9660771965592f0b32bc3f92312331d7328e2b501)
(br 178
(br 174
(k 8 30 0x1293d0bb1833bc544b336a509692b21e4549d10a254c3529596729e4ec77b0235286850a8a1146a4412e21ae32ca790d12f2cc2a465ae23649186756b2be47ca79532e25d83e8ef5447102509d84ad498f2ee53d3d1de5442b9072bec097f2464bca693f2725a4869590f2104ec8456142e28f92f20e59c86af213d27e29d2b316256b988b13f2cc8797924e08a8f94d29617943c1f51f54c1465bace29aa795f0a94350118e18e20227a63843a1a62ca119627649c9792b2bc6c88090a18e8f88b13d3bca79512e23a832c758ca35c3a8b70a9a7a7787d25e09d8e241c5491a285410a131c1c48121a608a88ef11a1c42099d029142a790718e434b9)
(br 58
(k 7 16 0x2da48ca10c7246639021567783690a1de5bac210e3888d0a62acc3b266e4a589d24e6c59105b88713a4f46d1643bc60a5e10a578a31b40e65098e2ecd88711023044f5271411149cb322a6584778d6a464ec8b05d926364578b323e176b68cb36a1e41c48d5c44ac1ec4acab31ca599f2c249d010cb18e1c46b8d90cb2ac57846a4e13a5d85b8cb16628c6385b9761fc938638bb2ac8094218e2ec4bc7318458c7790e2561265d8d952d0d)
(k 9 29 0x2662dc057b0a3290d14268c5b91f27a214ef14e28c584cb16127a5cc408630de2845c90d59d3b16616e15e2ecb4945194b597f2de59c9c8870579b51d64f46528a9d877942544435010ef50c558b893b47c83aa60ef1425d8a71525046b8a315e4045050d11f3ac2768685d9dea787796e282838b4a7a9786085d94d092544378d94bc5c8a312f2746b8cb14229c142779332a25acd496120e49cab13d2dc3bd3b0b759c350409ae50c9391f2762dca289c840a3e43c938b31614cca88328b323e6089d88513a2049394517630a9787d14ea18a13bc6c90727c47d230b71dea889d27a4cc609410ab584b194b1332dc4cdad153664b8ae610a2a5a70a928c2bc4bca935c1323ea1a10a4cc830d729c2bc35c7d14e6c9450429de5141f87795629c5d90d20228c9f0d707795e3284f9760de5088314e22c9193b0a11de20cb70450af194549632ee5cc9193b16e22c3b14528c504428d728a284a89ad17722cb89d61162dc114a90f635c3bd2f0edaa6514ab0541de5783295216e3bcab1460ca3bc9f06535c2505caa21a8a5a1a358578eb2cc1aea08284b70eb2cc5594f0b90fa50c4193320e1943b0ab35c86aa630e2aca2aee0b32143f89916e35c27ca313a304b890d152978a18b748c2dd3b2052b1712de6381567595109a15c5c90a20e5186b1ae0199ae43c458ef166548a10fa4985593a1d68f8468a1364194c109d15253880a7613b1332ac109525446c83f982514378a71162845996b10e658b0a4631d3f)))
(k 9 28 0x2dc2283f87727614354c5717d4bc5f49f16115e22a5653447d3f1b21666584f87589d13e1f4b729a3d861c6b52b29e1fc15c5d2865098108a08a308b09021662654d17d2a29793d3bc2dca888d02ab0a2b4b30758af1b45d9de304a084ac85266b38778368aa4f82a6b788d5cdb912b2a2ce8459410bb4046516f16f3bca5a7609f1b53f11f1de13e2b4559a11de4bce88651829593f0d71733bc5587d13ea094d29eae85055d31c19428c49849982264315c41ae31c5927a6ca5624cb996d2962ec3e89d342574bc8ad10a614ce89d92f4041855115d2a2a08a890125e52cce8d73322ec5cc9350c5cd4f01c4ad082694518ab13a6659110a304ec9b22769e88a1d61d62e4b39432de54460ae614f5ccbb1ae13e638234b89511729595927e59c215410c71725c4a596b4eca18b8a9e304550a10ca214609b21772765358523e54c6c88d182504ef1012d69e9022a665a8a2e602a214bb0812dc6b96727e674114c71b22869d8cb0d486875))))
(br 151
(br 119
(k 8 23 0xb28b309346c5b8a88759264282dc4f4cc4f4c311b29c2a52709313a3f89d8ba1561416342dc958de50857c775dcd889334e29c939712b25d8176548de2ac6b87b176514a12361c4d08810fe114328853823144f362394b883145110a1fc9f8b3156394398b914e4ec935cc3ac8d92713b1d4bc9c13043ac5d8a71271d66843d95116e4949d89d14e1fca11ae2cc61c93182c7851c7f27a1dcb995314e2dc2d8619472f62e45289f0c35cc9b8930ce2ccbb0ba8f85495114a49c7907728e14c6289915a2742acd714e0fe2145d28626635853d4b0bb4ccae8ab24e274568b327c4dc930a71e40fe508ad156564538930b6274a197121cd9)
(br 117
(k 7 20 0x1dca894109d13914f574a891b2bc60cbb4ac2bcf50b31fc4d84391e2ac2eca8aa615e15e4394f19d3b2562cc172729025e4b69251363042cc4293e4044aca11010e54aca90a93d45448089f2bcb7050aba5049589d07e1acd19431023d48f9014dc146304bd95330c548ab176a3847c28c9327c4e8c541c21c4f93926633e13e9da0e2045dcb328e9f82044acf52a42a87518a404d7)
(br 107
(k 7 29 0x1561b2a98751860f26289310e20429d1b21e18a172152628a6926b294715a0a928cf509313e4087508115e53828ca921c3d4c309f30452cae9b29f83884ea8229c264c505798224d251274045c8808a098a548550628ee1c4750791462e4938a918240a1a296152519332ca1f4282ad95e26c2e8573145c8ad1869f84f29e29ca193d0c559ca2824ca90a927ea094723629cc2a56146514810aa2ca2bc7514f36424c869822e2a98a10ab3d573)
(k 9 28 0x23e29c16f24e47cb311a6c94130a2ce284c515929c29ca082a24caf20208d1661dc538a595a2844f24e104c113912652c8f946166a685b83f8d92bca68b28872a62dc5296618a208790c15c44fcb394624e304b88b75cc5bd1f57408c6090127436453941202674b99451ea11e518b723e46c9390214e05947713eb789e314af0c22765b8a194621c24c628d921e51cac9715745cd3905b946a585b9411fc1910a71dcb7aca2cc2a89f284a687f49c0da62b0a2ca2044953b1b26085194a8688f8b2a1e1cc57895b22256388d908d3d409e388bd9464fd710b71043093d0b794e2de4e8d928e5745288710a24c4786110252c4fa8223e5051b09d1e45cd273941c424941164418ab1362748090e304a38a70ce0fa5b843902182208a98ba02bc8759c928ab1269584f8fa29ca38b733650ca90af8c343c419b712647c9b94715650ce794611a204bb89318650c428a328e29c439b226e4793324e0c3544a194723e5bca0a0e14e54c5b88f5cc2e6928753225e4b89852865649393329e5b49c94d10e4042bd8f2822e229ca190729e0d4229b12b2574a68b90a12942bad497f102634b596925650c4389f29653c32a822a4284d90d495e6085b83ba96928a796d49c29501594594282548a12bc6c8b70b715e3a98a86828c5905210e5041455116e5793728e07111e4955130a5cd1f07d2e6308958619025385b8c31564acc293d0c20fc598b919129c4108f36421d27394bb))))
(br 81
(br 114
(k 7 24 0x4f85c94543ca38f552c32c85136408732664e4548b311f11a24c7109f53c29ce292b2ec55843c712bc1028f90f4dc29c659452e23149199126e2ac598af0e27153f09b3462ac3b8c51ec1768f865a1e2ac4117108760ceb2821b21cc364bb21e11a8f8538f21b4288a51561834e4558d9274c7)
(br 134
(k 8 19 0x19615e176438d7172176558b35943d84fad651c102538d71d43f89d8c62be4784795e182284771c927c0ca24c8d56452aca6184f8aa1ae2ac878a728e28e5d87b1b22bc508368d914214a3b98613941d5931428430cc50aa2a4284bb2dc50c1944e8c530c5585295e2cc4fc6294d0f64e4d729e1545bb0a18a32d3709f95d2d214e93883a8256454aca6142a94731c306a38879471b2a593913f32cb88af1475649185393f3069d9430d9142304c71694dd25)
(k 9 26 0x3d4839731b247c17cc124a1d430c6baa21ae878a11992bc27ca39164ec30cd8b8a28e4048d14e50408d494a0aba2ba2c2b29413223a89ea0230a2a48f94a0b24e89d9ea6392726648c579072b61d56d13a09d27cc133229443861202164a88a1276504cb1430a094a3d49298e3064588fb222366b8409963ac99814a498c524aac9012825498111f2ed711252dc1ae5149f036a7223eae86c826ca72caaea4a0e64f85092527430c399ea382304aea4e6041eca916e21e21c918b713e5d8a28991762a43d94713e614c091f404c70c319431c31c9b106528850af10f2149191f1165cc5093b14e62815a389011024cc9f20e4ecad8a732d6711f26e5dc5394752c56c24663a3e0f69e8a0a6e28aa78638de4cc6294b0fe3ac1fc9f21e2ec5b9661a30c6af8a709f13d35cc314166c3d56b0c72ac52d1f03893ec78618b598e43c8f89b093186a588520447ca589e952a3887a6618652c5b8c704fa968797627a296a386292557c58ca89ea15ec78c0ad647ca7b3e1b24045391f0a924ca391615d302638a94ec31e314b727630ceb16648c3145090129e51c9b8d71824ec6c8af10f29c5946c880a8a3d4c998128e2a427cbb31c43c27d5f2463f8918a396e45818a618fe204608ad1062845387b17131c58c4fa8a1524685daee22d1f09da3e59ace18e13e6b8f515240457ca70a12dc2a42f9261ea364c30c71ae87843cc316e20c5c94f26e26ca397314222c6c90a18e53d3b09f152758b30c31b131ca3861a96314404a710a2a459a3e0b743c4e4c704f13e758639664ccaf60d2b)))
(br 158
(br 53
(k 8 24 0x3022ca2ca9fa0e1527a9730d736430d4309f4ec35d4729627e8d85dcc32e64dca393b1ae8784f90f22c4dc57a021824ad1f09f8a130c3d9372ee35ca09432362bcc193b29c2d64f8b2a0e50c9b97628222c57845a1e1024f8c30993144196e15627253850976574228539522b45949c9810da4e87a8538da56c6108135c2ba508af0a111e2bca99ead084acf5504c28229412941b2b09912822a4528751c41428f8bb14e26c398ad08a2ac2e89d14a14a618b29075047f06d0c324a4e98214a3d4b58d728e59cae88106a115450b710627e5783526e8098e08115c3688308347c388af18a21e5289939413eb08c711b2aca287f1765046c8618a928a6b8209360e22ecc50934dc2b8650ea30c528770f235cc51760c45b8a71b22644e95e0c52a44e9391ae714b69d1181184da8bb1362646c9b930a66451161302d084fa3e24a2344c8711654ec3a94530461caf91f30a4fc4fc3892b594214d9644ef)
(k 9 27 0x2561327282bc7798a15e728529ea32c428729b2a08a08459ca044428a513ed084cb0a2e84f8a20e5104b486d30a164388c25749f8b312630cbc85987f18118e51c538792a415e778cb296498418f52dc0fe728a515a6183cb5a5b8c320e1cc638bb1662bc7a87a91a0f4568c5104654528cb5741e4594a398641c5db6612651d3b0b709330c779470c3364838c71ea4ec6103f8a6a080c3184a518a72907082234274ae9022b4126a98ef2a430d470c75045dab6176314409560b715627ca09525746c8c535c29c5495313a24c328e52ba2ac628ad1b56109395e3ac6b98f26e4ecc088517627e65a0227e0e626c45a5613f2045b8572ac8d820c9f51c2dc4fc9f1d63689fae61b231c5490f23e32c308559761525b9412022943aaa612b2ad3b08b1eca102d0ba1c4ca8291ea0c716e49ce50bb2a475854a0e16e658d705718627c7a8ad205610a913a2b5990e561418e126578d9584394c30af5e41487b082684b286111aae84086b95231c184750a924c2a4c50599026c9420e21045942944f9ca1ecb689b1ae2dc0e8410af2a4468c70479ca31c9d15f0fe4084094e15a204d906c8c318e51c9d88d1c55d5843951f0a5ac2295a13bc16e508ad14e15e618611b249c598548a531c778bb0853945913b0933bc067394c729646cd914232c2ccf507127c2869394e27646c9b92713e18a5095e1d6838658f535d410a79421265288528e4ec65a024384189b132284c1))
(br 165
(k 8 33 0x4e8a90ce50cb5926574808a514e2cc9f9675948d93724e3d49d91f06b90f26e5486baa62dccb04088b2dcef0a514e35cd90d920224e5998602996eb088b1322942049392b26e5dc5c8f529c3bceb047ac22885cb221b24f8b316124c8f8498e2314e50d90a747c5685149d2dca79430a391f43d3f26e3d45093b10d13f29ccb28221a2dc5093f186404a190f49c394eb0332821ec8693f1ea548314a918632c4ad0d1b220cd715b28e0ae75861a3e29c6c8618fe35c4192709d46c4ec8b2867790e3042a65b851d330e68785399624c4349ba762be9f85b92b1324e8a515a194c090111e4fc628730fe59c8f8394cb29c438bb43c7a8850a7364614b9a761dcad94330c43410d2746089f152879332dc7b0b73aca0824cc315254c8d8eb1b227c54d3728e6b820cbb0b714c4589f14a1fc5387302752b2848f8a727e51c594eb0ce5643ad3b30c3824e8bb26c30d4305d8eb594c0a662666c8d73bc6b)
(k 9 27 0x1ae1961ec528b316e2a687ac23143d4c70ea47ca8885024ca916632c5684f18e3895e09c8a929e2bcb68a73866ac5b88b47c2896131c9984f8d728e31d3f17116659446aba196869271fc2b46945298e80824c8d132194428cb18a29c5290d0826c841ca3a7e1266b8b718e60c3d9d60b7152b09ca1161ae51c5b84d0b7584619261d493824caf1ae30c7f18e29c729b91912a26c96d3bc2144341169f90f2bcb188f8da49c7115235c5b8389d607f1ea1d44690d2765847131c2bc2bd3f18e10a5da022ba18e808c51ea214658eb1ec24c7585498a1543a8a524e234639de15a1760d4a92042b4468bb14a26420881364152409ca1022a4a7041a3e4ec27d0110a3d430239927364628af91f0834ac8696530e49c8797621a2eca71451273bc8797b27e46caf08fa7620ccb0c3aa6c9828277a7e58c8d8939961fc5d90f2cc2a6394b58ef47c9590721a4dc5794127623ebd859a4e24ec384d8bb0f46b96e1360fe2b49388f9661666c8730d92ec3649b0ee20c9d98e2a61385d95e2c620256ab61ea538a083fa7e58c598832a66585d8cb2c254c4094f2864eca39411ea2bc6c87321a29d710c0a4e8d86597b41d232645099313e3bcc28b71722b42a85790a14149c9d11f21e9295325646c5749287331c31d47092aba4fc4e88f90a3bcb8a8a3d40ca8692b2a6544a396323643d8104e8c71b4508c521a9c87a86290a434bb1610bb2e46c85c8611024e8339361965392712b504ac9ca61ace438c1)))))))
(br 131
(br 99
(br 97
(k 9 26 0x15a30411aac88126a14e528b91ea3c87a9424e48d860a4e0f242887b0210a3889a8c15441e5670672eca09151823a89d902144a698126a2143883a9421845c9852ce18346c8792b13e5d84e5832824d49d96711b2ecf51594942ec29c2b89f10aaca3e1764949aa460822349c8af0e20da509410c21eac08ad0f55b442a7a2b24ac4295124647cb395b0f52845387711b4f43d4410d74944c8479825b4c09b20f62645789f11e47c5c871294a30c11f407b4d449c214a125614e408d923e0ec1285c8a222a16840882435831614f4435411821423a9460b958d2505b0a3504a50fa4e849c4556f27e13a3a91b25610223cd70753aca10eb1ac13c9392b27e27c578750ee504868fa58c2156d2b226a564a70a70ad104a505c90a2945388a8aa54c564c11851d6714218c115635c93875275490a51e453cad8a525629c7586b2e213ab19b534a272ac846d352eca9a3e9084851505c927454a13021328f91b2c61e44d4469810fa308b687d5942e449d352ec2843e84f2761ec3c86f27e1ac468ab0aa28c8f89f132428a78a110a47cad0468ad454c108d2bce9)
(br 145
(k 8 28 0x2c22844e95932628c9cb0e2941e8c114f2144e9411520ea398d90fe29caf07b30e3e8aca4a0a74ec9b15123e27c9b9390853dc5945bab21fca994d58cbd8aeade1124e4959672e229c3f9250850e63dd592e44ecb09411021fc6097b2de9e84293b3a42e452a4227a8d8b38af0b92843f85d05cd352da26cbb98f08657a422425393b0a50fa6c8e91829389e84293e0ae908f724a2dcbb07b0fa5644f85f0ae2ec5389b2421fcd795f2de2ca8f9252a63a4ab)
(k 9 25 0xa188f5c409c830a71cc408a1aa210a3e87b8a56741cc4e9d649c0865788130e5455b08a952294939673d429cb908335c1325795f23e23c5284caa22e426ca75642babb86b2b626c549250de49c538f50ad14eaf8511722048784e86058f2bca78d75845c5871415445451f28c14c1ccf506b2843ca7650c868eb22a1544e9532bcc18551d658cb090d3dc4d5211d2418224af13235c4e9460af1eaa99ab26c3ac1c47b146528c39711021fc4d87b87ba2a7a89d1ae484ad24e0f224247c7f0a65ac1e89b09d28c7497724e5c8495632e649c5294e06b2bc6b87f2f62769293d24247c938eb3045d89d8c386315120c28ca7a2a7a8418fa4841063fa4e1ee2244e8ad35c454c10a11613d44849a95d2a25cc9597649c609d623e3ac174f52c22147b57c9f0a992727a7a87b9421f42be5c9d635c5386b9821b24d8ae0893dc418eb24e47cbf8454f5142304ad97f30e2ee494265152bc2bc9d14a14a3784ea4e5189ea861ae4ec35c5091f1372564948d9273d4a3083242758604a11eaa18ac9433a55f0e909f28290890ab213549caf25647c358b2a761d67b84acf735c49cf55ac2361acaf0fe57cb79672424fc574358ad0fa4f49bab20e6528b293535c3ad6d09b87f454b793914a1044d9593d44ed2523ea99561510af2ca9385ca364ac830af4ec358ab08326c1bc4eca08aa1120f68a89d2e43b86b18326c8d84db462a4a30a3135085274b9282b983182bcf720c7d0a3172484549412b213693ac614128d2504195615f5bc409462e4568c293e23c5488d8fa146504448f61ee2bc4787f0fa5aca98a626c54c8da7a11f545593d449cc287d1d256490881152274bb0a10c65648d818c9d1ec4788d13227c2bca79362acc188aa7649c5d9733acb7)))
(br 134
(k 9 25 0x10e4395e4f90f286121087294af4bd4f1821ac408632d612f53cf715d1ec518a71564fc65897850aca16ea48550b74d42dd150b732c2855f0579212ecc38c10f29186585d94228c9c95f16e2c43c93f3152728e0b913e1dc4096b28e28cbb1352c26bc978432d628caf94714a2843b88118229c558cb3dc930af8b11ee939b215d2bc9998d30218c4f8a90f70549ee0e24695e2844f82acaf07a3dd3f07321c409962ce27dab0812e42bc3e88161c366579b20fa2667b9822ba9789b4ec4fc6087f0246ad86093e9d87f32ca186d2bc47891a9e2e432ca0a4214aaf85853b3dc2a55358c25e1b5270932dc4f96d0a14ec658a509d25e878939b256419c7708d1592424bca730e184c08369622644fc4cada23c4f8478c52e41544f8a711527e48d211564bc0c8b111e4e853c812765b84092b06510f1d43684093a234870ce14265840b0e2e44109d294a306d14e0aa508588fa1424c84393e2da56438a5e16227cc511514228c4c93a2a627c9188f27e4bc6587d0ee2c521093294af09f90f4948a921304c30658e613c2196311e1fc3dc9308aa821961cc9f0f721cbb813e5292124c6292513659d3311a2429795224e5b82c23dca92050f1862e42b223cab12627624c9a88108d3dc8a9520ab6044d0c516c2ad7109313a13ab39862e630ca087b29e4ac99a4213950454849a4243c93a5e32a604b712f1265c9461534849d87b95258c4bca312627c3dc978a51725647108aa425b83dc9f5c41261fc3d89d314a49352ca4ec6d2bc21c518f72ca264979150af5c4d9028caeb025b43ca2a13a908990da2a4c29530fa4946a52f304d7)
(br 79
(br 149
(k 8 25 0x18a154bb0c52bc6a49d27eb185728e674314ab18227a6c92f126618284289762a2588a925e7a8a709eac63068a828d3f4844394735c4bc5acbb64c186578c287d1525d8831265b89098310221c3d8bb16c24c609633066bcbb96b33e6b85195e8a84397627655851a5e22aa99431610af3d4830bb1f4398a50b91ea3644e97b18221c52a4625e909ee09eabe50c54ac64fca98af93f35c495472d647c978ab1fc2daa38b7176998484bb24a2a454c9095e4cc9f8a392f35c14a908992664fc9d13b1ae54cf712128e5889294725e5b8a99712be204a38a910a26c4847b96e2844385796217206c358770e621c9089d15e26c5b97615e4c84e9860da74a2a304eb13d2c64bcb38f709ea76524194f71d2c085d94a2c45484bcc31422bcb92661fd0f)
(br 96
(k 6 22 0x2e61553f30e58c6c9271423dc2421cc4ea2aa493d25e54cd714e2ac1568a86d2bc5d811a8a819524c31151ae3dc4e8a71272ec6191f19430c6baca24e75981)
(br 144
(k 8 30 0x2ec3aca124647cbb13625e6198727e24c3c88f29414a47946204448b115a1d65b8a70b718730c5d85a4eb4bc9c8812740eb2145d8a7246c291f1123287595623e284b90af1866b8ca8a10aa5246b89d1d62c456a4e0fe2aca99962ba4fc3998114e2dc4f45845399693893a6623e0fa4e97610e7b8ae8ac9692662c43dd6127a938eb0e611a274bb0893a42ecb91532866b95e07930c6b8f70e61442bceb1765283f8f717635c1e9429a81d62ba5787b5853514e47cbe875ada4f41f549382504c886b86b9965245d89b0fa528a12a40a690a1fc8f95e29d6d05590a6186b1365741fca51232f64fc29a4387330c4db0a15e30c194a50e61eca304e95e6b86b8aea4e674890bb20449cb10b123e5c84e4af30e47c428c324c5345d9420cb2bc2bcbb2a4246528c34f4c509397635c284c31492dc168938b72bc49861a7e32ca9854d634dc2daa98d74cd15)
(k 9 29 0x24a2843d52715e57452848c9daa22d215e2ac538ad545590154a3564c308115e3e8a893613b544d708705d9612f62ac399391943691f093274b38af28c544e92e447c919ea2945c46196124643c4e43a55122a4dc879432c21f4548871232bc9e8f72ec0f29d9432ce5947aa660892bc618f514a2eccb15135c710f70bb3d49e8e928415eb08bb14e6642842848115a7b8529613a44ea4e9a8498d91021265483f8931022ac5c91f15e24a619432c2224a31991525089d23e53c4187315a5acc985192650c99889172ac87f11f3d44e8af95935c508a75444ec5095121e9788f9253ac1b2b887f0a93ac9794335e1865787a92735c30ca713a2ad3d0a710a748544549ae2745093727a50c9795314a2146c90f14e47cb09ee9f86b8be9ead087a821c1f45106d114144f7071084890af1ae568490eb1ae4c83f8d729407d144c19a9292a8ae229c24e0bb19cb90e62ac3b8f528c358991961f40aa448bb0f43dc5c9d62b4249021ee61c9d8b71613ac6b9522665ec938f72741544e8a90bb1d66bc3987b22a35c4d8f5152408a714a18849cbb16e30ca10c195e102518a99ee13ca197b2d21aed78f50f529c4ea7a9a85d1d2c084ecb19471261468a8a72669f8eb2a63dc7493d246a0847caf13b4948791513a1b47487314e05c97654c5b95e15e5093b24e1ec4e89b1523d415e2e5831d623c9d9271f41d64e83e95e65832c7b294274579150e65c4790af3a415675a7e14a568a74d44e4274b711f3aca994717229cb98ad3dc0fe249b24bcb1))))
(k 9 31 0x3146048d94626a4389b2c65b46298f0ea5cc3b8a72742f93f0c35ac3c88f292938508932e41364e9772d619c49d152143f9330a096e7b8142275152dc4556b27e2be4388f23e1f421c61a6a16e62847c9d32ceb0519863dd230b1abe24c3996f13653c628a788f2b247c525512dc47c870fe19c8d8a09ee24e53d2308532cbb0930619464fc4993329223ca11961e4758f70fe6b84ac279670ee1f48fb0a5bcd293f0851ee1f4479d649c6b8754bc292618b128263cc10bb05883e91a7b9ea114b68a50e61ea26a5b87111b24c4e8a132cae8c105d96e4ec65858a362b421ca1292196cd89aaba22a6095e2660b3b3665a4650c3187312628c5395f0a521c8a84e95690829527292455410bb2be524a0a561ea4d849c4992b2ed2f0b71262928a89d18a2944bd2b2da60438822a4991b2c649c9e97d0ba27495a92604b69822ac2dca4a820bea5e52a426b85289388da8251c9291526a14a32c8d1422663e8979ea6b85b4a09272866b92127a284b094f2c63d4468872bc378a70a72c53f16308d2dc578cb0ee114234958b724c5655d11b24a9f84e9560b12ac2c4b72864ac7b13f5045cc658a12724fca0a422821f4998bb1ee4d4939151ea564bd93f52409d29521121314928359333164f4aea7e2847a87aa4e51d2f3aca91150ab31411b1427a85ba927b9252ba16c9792116d26a1629592525e2921f52107f1cc2aca518a7589b07b9732dc2748a9d62568d83ea9218aa08c10eb0d64d450a4212132cad1b25783d4cb0cb4953f08543c294c087d14213ca09832ce46c7b892a5e18a908658af5b43dc928c62ce2367ba6a1494bc9a8f74ec24cf513f1d63dc4690e0934d4b735ca908a8d727e4e9862e553))))
(br 135
(br 97
(br 88
(k 7 16 0x5382087d2bc15e358958af29c6c87118272ab22943c93b27e29c729250b72744ecc123e7782b2728d921c4ea7a126234b30929de56816cb70fe29c598d924e24c9b07d1722ec4e8ef14a2bc1823a88d29c305150ef2b48f)
(br 81
(k 8 26 0x11f0ad0570be2ca438994d447cb724ec18a291e3044eca38b92ca8681550d5b452c1422bd8353c4105522a9f86b2e21fc6093f21a4f8851322e43a8bb05e1044d8a114e35d6704facea48a2a7a1012b4958cb2941351aca494714a2e49f89911e4f8631763043a8a7136215590a10c1a764f44f8508c22653517709a9285102854526a4e8ae13a2844d44d1ac5b47508d5641f86095e26a15457a0209b404a502a8510e61c43a91b284bb05330e4f46142ed51292a28752b24289d84e84115e4fd4f0c214f60d9118229c2854b10d10c52d253025251531c1c41fd2b24e14a868850f2284c50a88b727c6b9271454fc5093b4bc2344c95d1361c4264c52c218a42828e4f9264344d8c513a59ca4972102264c105b1962745788229416127c650a610427c510c631cb387f15e2145289b56432c538c71cce5)
(k 9 27 0x6a4b72cc4f86708551c80860a1a1c4b3860942072982ac9b235c16e1ca608fa2945c872b0223c2b872a8a27eac8478a713b26c3d95922a0fc8098e14910d5853b256778638a71cc13aa290a19632a4e8851fc514509350ca32a6087518a39431d8114a126398b18fe28a428528712bc30453ab20ea515014f42944ecaf96b11e294a72ce21a31d590a511c4ec670c12bc4ad6d14b15cd90478cb29c388992a626c31ca51722b4499ae1ca284568a527e1cc6c84ec9f1ca24c6b94e21a5797b0d959ca387f04d98254480ab22152f1aca783943a98210a50a4e093982a299526a1d4ae8a295a1543047d18a11a35c639952c25742a9b21012bc2645398e26c4053b19624c154d908f98e3648127e23e7784984f4a7364e55640af31d0129436431d450aa1f49a8609ca30863a722e44bc850939668a831c429394f44f832d3d5143e8b922a3949d0c13044f97b29e6442347d0e62e4529ca05316cc706245438863a020a747c499661821f8568339661ccae8a516e14c9a99631407d29cc10a7294d90a7166274a98c528e24c2b94f09f2dc938b91fc2b4d70b093a304ef16118e42a963c813ab28730854f4ac96725e2946b236104a792715e434bb0b324e3bc9a8811274344f4d91456545b4c701c46526a57b022a27291513d2142bc132628752a62343f90160c2bc2da3e26c1fcad06b0f64e862a3651c0f68094e28a978569aeb387790d18e5745987322a604388810fe24c59ce52e42cc13a298fa3641548509d29c3943d15a13b14cb91514bc29c638711b26b831ca13424949c87907e24d450c76043985b8fe14e2cd0152c28a4e92f21a5d85787118e27c86856a02584728b90c71d453849d01234234bb56487)))
(br 107
(k 9 27 0x1b4c727a568992e2116609490af29c2bc9d20220411226c5393566d0d0af29466cb9115284a30b28e226c308a70a319c6083f2a21521b4508b90e626c8d045b1e1c4bb89b05f4ac2bc6d07e5443311e15229c958b20a925629d3b4fc4ec77046a7629c5c873336b584593f11a4acac8430a88a6a9abe10d2a6404508c113a4586b3265ac4d8731ec14615f29d650ee3153b1362e42e47b07e6b4bb90249831c2d89d27a4046286b1029d89b14e52431ca11b21cc8710d15c314a99330958af11a3894915252925165514d49491e4ac8551ee3644e8194b28a495366ca915e60caca0228a5387d086498b915a2e23d8514a9304514929425452f03d84090d182154a32ee0a53dc9e84f0de11a43a563144d8b1851ae62a4c709354d3b0ae59c630af06d2c222c929452e22745287718a2e41c4a915320463ca724c3188714252c6096718e7781452a4932b21d452983316574448a127ab28548548c64fc528a10de4e48d15a314a896315e658204a889d24c1e42744e4a90fe2246b10e28a5791a26c508499961ec218630ae0821260449264590246ca88c115e284b596f4aca31490810932a43a89b4acb593b2a232c578a1202c884d48d5644ad2f0770c124cac8870c60c11045489d05a5b42a9462da5652f08b2bc1e4cb172868509332a62bc5dd4b3bcb7)
(br 147
(k 7 19 0x16326647c5386357c17458d012a453859ab2578a596d4cc30499b3615e394e94ec1d231d5f15c1e47d014e80a762847b1462043f8571cc28cb18af0ae1cc9b15b09f2bc6f07b2e40a12245950128c5c87d2665b89d96213e2cc5190d0a351cbb0304af1742bce9146978408c1a022b6b181d48d13e508e50b72cc5892f21c15e5dc56cb32ca182588874ec31c2b1330fc1612cd3b182298c18ce1663197f1765acef)
(br 92
(k 9 34 0x14710e29e21453ca315a4544e8bb1452bc528710931145388d142564f727e15e2850d05155323e2dc3f9ee4ac4d827ca288726a544bb09a1fc6294b2cea78791465989594f2de68c538bb13660c2dc508735dca384f90e2a28f88d04597610c4291b16e47d5316663823c7b976494628a71ca16e5796216e27c2751f1ec2ec8682ecf736a24cbd89b18a4fc8693716259859a4a39456a5e13928c4e83dc5797f33ac0aee10acd95b04e98eb090d2e210c4687b8e614c28ca125e3141cca72660ba588b34ec256a993e5649a8a518a15c4786f0f64dc4398f0b61fc711362ba5b8410e52c41cd4909e52c429470c20af10a5854f0e64e8810b71ee22c5994215e538a28a289f28e7b8a5151314279330ba1ac589350a54dc23ca129659c5397607a13e5d96b15a51c24ce51422751f0b731c2dc9c8850499ee388a50c2284628870af2c422ca70611624e8a9a961a716e459660e663a767784482990a2bc8f88d14e22a7b84f8e61ee5083f9662c563)
(br 151
(k 6 23 0xf70b30943f8a90d64f89d06e1664388f11224c2b95e1525382ccaf15213c5184311e15c8d88713a5449b1512dca3976a290d1622049f8e5)
(br 87
(k 9 28 0x3dc4997b3dc5088f0ee07d2ca4988d3bc4289b0b127c2e6af8f2a798f08faa2304314b1145176998850ef2c2ac8e50ee12654aee2029e96e4fc2ec112234bb3042dc314932c424c2ec53485272574b894f27a10472a8a26abd846cb70ee2b442ac27b87b817623c42a9e7b87918a1ac930ee38827c7491b0fe2744788b21a5d942a987785c45baa62843b9ee66cb593f10cb381dc7795b2a2a790108e1ec24ca790d1521dc2086f0a65c45096b26e2c4359ee398a708b2360b11c4a88730ef3942c4a90935843baa62343d90114227c870a91cab185b8358b70e6274539010863d98e1121812da151202304b75149b93f5dc26c19b5a4e427c2d07121c2dd65101104cd8a514f14f27c4795b2c64fd5914e638930e6434a30ef06614f27c870a99264542ed4f2c221cb39371421ccf70ee29c808a32c631cb309993e4545d8f72b62a453cb323e29c9b91b27e63cb590d0e665809c8f67789f28a999ee19c539370de4f4438748710ce8a114c2957119d51423d873dc3bc6ca7a272198549825fd5320214f14e999621620e20fa14cf727a2565893f2666cca2854ae23141cc873bc27d010ce11e539151153049313358c1ec21c712fe19c5398e0c1139544890c1454378a713a5c45b88f18a4cc33663942404498b128c0d6518a105e10c468932664045886f26c1ec498770c7544538c120228c3a5152cc2b65146288508647c9c9661ac999771ee18f4ccb127e116518b732d3b)
(k 8 22 0xfa3046c8f663849860946748530c727cac84e9521cc264ad3162ca9986f1622de5984994721c33627c2598e24c5894e3141468086386589b2a4998ac99618c518532a44d8659163a48f0c72853b21a1267287f0c729c2a4b118a2ec0eeb89531161ac3998b29215c4e8d918a27e0932a5451d2154ac8730c72b50105098e3944e94e2ec4ecf703d2c43f93e071126284c395918a28c58901047996bba761fc8d96605995b184d910a1dc27ca10b124cb589d28e093284bb3bca5)))))))
(br 134
(br 107
(br 96
(k 7 19 0x16e0ee518a9594168af2da22428cf728e1bcca89308d13a4fca094714e204548794544f823457a82a4ade4ac9393f28e574618792965b4a34543687d0ca54c5502bd332924fca58c31262044e84494e155a913e2a4de8a34bc22521)
(br 108
(k 6 18 0x9d14e40821d592a42a47d0621362744108d184194f718e1e4194511272563dc9d2a623c9595d10e4e42eb025b48a8c50e25592f132102154628715c4454af)
(k 9 33 0x4582348708f27ca31123bc378a093a1463d9470b75dc2dd2f13312122c3369d84ea5e1aca092b27e20249cb289d2565582046b58c314a910e1595cc95a8e16e0aa5592f0c52a42ba6604ec9d27cb2a4ec094627e19c6286b09210c438518f216c4688318c7709d54c49c53d2f1cc53c1ec2ac3e95904a1156513e2241681dc3d89d28c7789f106124a5153154468ae8ea9d8730a90aa8a87907722c539ee0b74cc7f07788728e146b997709a60c4f87b4ec5398e1ee2249097205ca764bc5b0c50ee2944688f28c27ca70fe1cc959860670a91ad330ab2a65294122a104369526a4ca9352ee534a4875102234398890fa152c08b93dc3dd4f0735bc14a7b87b0ce6a43a9250aa1f45c8b71e416e548fe1ee438548b9116a5829521067584929155644fcca83c94a1ec4699f16e5ac9b9472ca6640b45cca52ba5245b8752ca27ed592511253c295994bc05e9d92f28e4acdaa9629e52c9db0227e0374fd3b5644bcb289f00c2529811121ec3f1dc4f8550cc2948f2924d44685f13a1d4539ee242204b928c9309089d1025187b2a61bc2ac4388127c28c8d0fa24e398790fe22c538b72b23061460a34fc1c8932de2749f4ec4ccab0de2dc3f853065146315272a423c504a92ce5243a84ea2a1cc28d270f214c458a70fe234439ee1029b99625e3dc5853b1525345589f84bc9d88253cf72726d42a89f14608236a2a98a27e9281644489f28d155045846291527e3c82957118a2a4a093727ea983dd7124eac89796e02e8aa5bc9395903227c8905a2762742c89f17f56515092126454a909d5b40acd292713e2a4a50274772b26d431042978498fa1531b47788b0fa27cb94840a65284bca532a58d2124e534ac8529460f4276938935943144f0a5114294628ea0358ca978c51cc6545513b18aae8ac96f2dc49d35404af)))
(br 147
(br 101
(k 7 20 0x4e4c0a7648cbb96b56c1fc2ac6189d9625794708d3942bca50b110218a6c95d33e51c2bd211593955b16552d610af186394b716290ab62cc5088b2bc5d8618fe0fe4f855946204cf83f9352924e5592d652ca3ae615e2942ac4ecaf5948a89db2e234f70519622848a8c31ca29c4789f0ee1e89089d1ca6084e8f70e62ec608a914665c5ccac88b10e65c9a8aca72166162c788b13e4cd3b0a69eebb95e4dc53)
(k 9 26 0x539462945480a7524c0982618a50ba1de4f8871663b87908910116b4842b89b186234771211fc3884e98227cc709d18e5c84584d9465886384ea420aa618812743d88930e2cca306f2ec9783b8bb132224c511522c3f84e88b23c2ecef19930e5282787f2cab185c8bb27c548ae84e9866088a9621460b45589f0ba2c45c87f1162cc548c7176539421460ee4bcb297627472854a76304f705bd3b1ecd689dabe0a5484608b327c18a90852946404b0aba24228661cb19352ba63c5993f276b988729a4cd770c7182484455332dc5245b94d075574585350893945d89a8f22a89a94d27250c559621ca5945c959121314808a70aa2c52f0a111e29c4e89d8a739418a3b87d0ca6f4608e514a9785096d18a2943f88f28c284c70e52cc1241421256125e9d9432d2438478a514e304294199622845184e98a142268b9a2a908438bb1462949f30c5945d872a664549b8730ee29e599632864d4529ee02f24610c2b9a717629c69d5b11e5fc3fa422ee0f6c783f16d15c5387d14a58850c3d94d11a11652a46116728629662e48707d12127450853a6a162528651326180c35bd833ae4d4ad8871562b65753b2c4b4aca2927b82252310e1332de4ec9aa46588ab13315c4ed771761567b8c327c0449ee9d923394589827795e0825b431c9b13a2641d47d0c7284234550ca1468a83898a29c2c214c3f89911e27ca32b214623cb10fa19428cc51ca6183f8c70c728d4b032ac21f481087152454628552c6264578a318e5986188707d2c46397618e394c10c71623c82843b95e6842a8c509f14e5d94f4bc50c729733dcd9))
(br 101
(k 5 18 0xc78d92a4518a111a13a728b190e10e4585096e11eb995e1469f9ee51ca58c313e9d923)
(br 177
(k 7 22 0x48c48cb915b0f6504f72bcbf8a124626e4394729623c4f87293614a2bcaca6a1eeb282827295659446a7e0ab1f4c098209f224b94ec4fca39652d6304af99113b52d2516704113f59d3b2ca53cc090117660cac98663933)
(br 93
(k 8 28 0x448f710e524778b913a1727b8551de51c5b87d13e204a5a9e2422e4c3182292a09ca13e284a4ada0710fe5bc439860ee2da5b86b10e5bc6195e629250a596735e2cca99695c4a08a320221c52d591eeb2a5e099a9e494b28c14bcc79872de52ca393950c8a87b85c9692da5644089f2ca5bc9096b146a78ab2962a6509474dc12630caf22a4cc9094b14625e5c96b28e9582a62c54f4dc518574a4a9e6a4b093907e16cb387713e5b4b994b2d62849a9ee2ad8109993753cd914e31c4dd23)
(br 153
(k 7 25 0x1ed4f4ec3056729a5fca19ee5b4b787f2b661c918b91813dc5caba29e15e629252c495b021fc9587914224ca90ee2cab689dade0af972304509de9085485787a918a7a8e1522ba72aee454b713b2942746287f0d650c478470ae48c41877126398294908b93bca707295e494a496d14a1fca39361ee4ac4da961de5981942989b2de15caf1262a4ad9870de48ca587714e6c82e4ef2429b82ba578a92dc51873156364628a54bc2bd3f)
(k 9 27 0x29e1415953f16e4d46c8a985ba9e9b9de09b8d91675749a9392f650d4f2e629c358c1a565784849f93548cef1155ac22a5653f30c53d4915663853cd931e22c9b8b7162525470c752c0b389910e27d9728651c928812e25243298513652cc307f1025b90129e1e55913a2a450a5e0979731161cc3d8b32bcb5995296204a194753c9b96d14a15e8a9350ee3645593f1de7b81584313c1e96d1463144fd590a9a565b4f71396041eeb78c54842b25756710e67ca19931cc5cca9083454574a49410ea4bc2c973183484459122cab081ac77294af02a959302578da18c548810ee1f42744c8771467296e4d46295b13e2949fa9e52c2560da4bc468af53c2e8432b64949a96e314558a71124fcb928e26c9b890943282091adeb39460455b4ae8958caa42b0965121186a08b94fc29429d67156c88a787b364484a0b061721f4c088714a1ecc197152c61c574c127e1121054b19b1e4284b91675dd4713f26e30c369652e2ac853c439422822dc5047b09c9125849a8e527cb29770870895744e4b753caf04e8f62b2b28b92ee15e4f935134394d90c988314e23c9f9463b9ee63856c4c8a51d44fca717227c80880a5e3144998316252cb303d89f126294278b71521724943e96d2ca63413d8126a294459622acaf09f9212bc399831663c8cea6e0b72e21f45c8c10c2294548a71564dc59962484484731b2ae947296282294a48608d613aad8adab20f4558d907b1e4c70ab2b654c619812e214c8700ea16d5d0b10f4399372bce528219c4796b2861ca0714d4478a16045c8750fa5cca08872da9c8a198e15eb2850caf11e5294b27e7b92f3bd3b)))))))
(br 141
(br 119
(k 9 27 0x578429411625dc6293d136394a596e1ee394a587f0e69785794a0dea184392f2cc304978e514a50d6713d0af5dc999411412dc608e51d2918c08f70979265d8b28959ee5589795d2ca52d490bb19c3dd8704393d1022e4568c125e2a4ab176b384393625e53808550cb295d3dca795e91815e508b310239460b025cc54d4913624c5487924a4f49796ea282429195e246508b90862cca585492b2dc48c9b0ab16e4187b8b315228a3d8ab12329c294bb12b26d7303f90ac78a9883524c71230579492824aca79ee4fc5489b0f759c5da8a2c4a592f36453ca28791ee3a4a585acd92b629d2f16b5842cc394a54f413643a9229ea185b0b32e415d6045c8a7a8227a9f89ea6a515231d2524af026ca116260c41a5e5da4e0ab0d91ecc188714a9788312f18e2ee64ca19671527b96f1454f4a594f54c52cb70b716c459ae1771ee03895e7b92615e5b83d96615654c5c86759c2dd5b15249d450b72a6a687b9672ca62c59a924fc106558934f4a588d2426b4cd85098b1822ac5ba5e2c4b5a3e13d08b3dcb71492a650c9f9564bc2acb11410b70ab57c8b574184184185612a25b92125e4e824cf71cc2dc790ab1fc24a1325287118a26cca9261f49595213a16e5c8ab22c3385313a224388e924c2dc990b72c43d8731522942dc8f17726c37ae63042e4a4874ac24845998e1414f5270c2a4211e7b8a79232665b84d92b4bc498a49661823a8c50b3494589421233dc215431560a924cb70aa2e42dd3324a4d41f4af96f5743dd490f72ee20c91949286c78a192b24a4cca4afe0b757d4515b62c2424993d0ba48c588530fe294a18b31063a54f12119c9f8ad822c55aee7b8830fe3a45986b31caf0a13065bc93977302584b98a9a7a1e4a192135c2ac5145cd773dc9e86718e654c596f27e49c9599347ceb)
(br 99
(k 9 26 0x9b11f1b23d8cda4e0f6418a3149145605410891725d8eb01c4a91ec5d8eb1162041089b1427a8528214b92841aca90f71842a2309761b2a085285490a5191a29e2ec3593f1d61f44194315c14a51b06af85847b2bc9595128651c57d7714315e9f850d27114146578d626c2d6519ae2d6302b291f2869e8514a350457c419d228e47cf72420cf80fa428c11b22995e8f8a92ce256bb8af8de50c5053f1ae23ea389b51553044aba14a4297307f26c5488fa7a26a9089faee45447caf11f49ceb07bace10e5d93d22a50caf97724e17645493885286518204f727a3d9ea5581568f92127a284830b96b4218c78660f63188fad629ea387baee1f41fcb313d15e15246a4e14f2245714f26c20c204a9083296508a9ace15255847d6528c284af1730f62acc18ad2962b89b0b59ee23c3dca796754c9e89b2cc1b4598a334257cc192525656d770a30fa939ea24e1f5410f70459ee598890f24d49288727a23c4d86b25656c57817d4f13660d473acb70e92822a422a74a8e3029e8b70f629e59c1fca2a7e142c19352b657c5cce949c3364052729e10e3f8a72a63acaf0af48414357ceb28259c1eca28bb2a251cb38855dcf748c3045954b2c25dcbf89b0b5a96a78a5a7e32252451c72a8a1d4b08a2aca23e6c8bba4e504514a39774fc5251516723ec1895af603628aa7a7a0f628a9ea4643851492885282454872bc7588f8b2a964f44fd151760c4239ea28e21c8a92735c1ec4fc538ae524218b5ab614e2e51f093a3ec1833aba3068a88f97612760d5f13f48c28ab38b397658c9393f27a47c8a94b51c26c3aa025187588f9492baa794116360c8084714e5dc9a9231ae9082e47f15a15e4289b0af454a9977085284644a72f648c29cca97714253ca596110a2ed6509a8fa3a81fc993ac515013a4c3)
(br 114
(k 9 21 0xb11fd6f1822cc978bb0cb166a28932f619c459731522240a33d52f2ca958b7a9e52447d21162126a38419454f428cf511f2ccc314f214659612dc39853c8f8991b243885089154398790813d47592f0e21d6588c149c11f10a518b112b274b70b7484559272e6224458bb2c21c4b907f1ea4d8a394104130ca5152408459321725885c93a1322754509348448549282304f513a5149e94328258c3d4ab0f549c2dc209525d82152f28ca59ea2eca49211564ccae85ba8a304a194129c6c854961282304448a313a1523e8ab32c2ac5c87b1462cc978e628a2c49594124e4843d8a712f2aca50b91533d4b592f0b95742c45994111a3044e8ab0f55149e9262a64bcb48b12ba104999412a4a18558e62947f0b3087162304a2860a5e22ca38891464989d0a78fa2825992113229e4bcb91822c45196e11e2e4518de0fa3d81f49994552454d2f1ea55860a3e50ceb0eb10e919ee06749c5896f0e6504af8ab0d62e47a9211524bd3f)
(br 89
(k 9 27 0x29224e9e97b08e1cc8a9411d2578939b23ac3382d96e6188b1462a4c78bb10a9592134656cb794b17225629cbb18228c2385730e23c4d84797349c1d4b70af06296ea291f3ac284f54bc0f2618af4d41672bc5b9411d2af9331ea658a791f32a5dc74897ace364514bb54c0ce22ca71d65585492f2dc3e85515e6a4cd854ad60b754c630b757c2dc573d46c8ab2ba3043982dc609410b72a5530b28fa51454a5e1cc53c57a2a16e1f854c7f18c2a69790e25e5042154922a21c7aabe2ee9a84ad4f47c52460956758578759564bca5047aa6114b79672c61cc3394b0c629cb588712b4bc5797231e53c958f605154928c808b916528a978b12dc608d919629457a4e14a14a5592f1725aca48a316e0fe234852c61ec60a4215e07110e578570e620c50aa609c608438475142a42b2ce2422bcb0abe19c538632c649cbb3dc1866c89e92f28225e3f87304387911e294c329c2e8e9202454af1a318c53c9324226c5c88b1462a4a98ab1d69f83a44053d28a504a78b749d23)
(k 9 35 0x5c82ecaf05d8a29723ad2b1b21452fe4542f94923e53ca1b2a5949e8b122a2948f9852420e27a8a78f6264a48ad16e5ec9354caf11f57cf70eb19c2148f14e1d628a5da8e26c5dc28d4f30617ca597f11e6b85b9964580f52ed2b0bb2dc5289b17232c4794b2be458959ae9a890a7e2869187b8d74bc9384d5270f52961492ed272dc4d824e4382e96e51cbb4bc21c759461232bccb0a4a4e4bca70af0ab4d411e5d84092f1422644596e2bc4d4712fa142c089794e32c2bc5f48f25e29c5b8ca12f2dcad1627a89790a5042ec3585846b3d4a39431bd4bc918fa0e24ac2bc55976528b38af14629c3985b9562945d8cb24665458943282938579491428a9ee0ab14232cbe8bb2927b9410a54bc4d8a716e9088fa7e0661b254d2f0f23dc1447a8f70fe53c479464d4658af0809491bd285450af294b799511658cc084fd2f49c28d471ee15e1153515332c08a4bcd93d4ab0a108f2bc7b852a666042d8790fa25e7a88b28652c3f94f0ab26c538cb12c1f42ac45aa649cb589b2ce1e4504a314e1fca78c60af4bc8d0458cb2ac5093529e908538212022749796e6b95211f314ae94f17624c978eb182214c3)))))
(br 119
(k 0 0 0x0)
(br 114
(k 0 0 0x0)
(br 138
(br 123
(br 149
(k 9 29 0xb754ca189daa2284a597b26e29c5593e51c27650ca49472e614d6f2ee35c4598e13e5886b90216f276578e631e43850d4530a5ec5397329261c9b9a710e5dcb69471aecf82dc4595ebf84f8d71fc2dc4e87358c50d3f057a8a5c427c568ab37e17cd714e15e3787f05b4fc514850b92dc35c5b94215e4385c8af58c2e48b04f99b5449f87f2cac789193f5fc5894605098e1fc15a5b8a6579450af24c318ca90618e3989a962204a38a98579ae16228a51890aa6204b72e4b1a9e11a54c5094f2465fc9f8ad13a51c20c3d9472f64f8ab24220431893304147336519932c614627d3b0c61ccd710654c918a790e29c588ee0c72bc5895214324621c418a713a304af29e63c9b9470ee14f2bc41877152594932ec4fca79660c71464f8519711262844595e2fe2e42bcc714c2385b8fe15e9b8448af31e58c2984726e54cbb0c717622c830b714914216e5c87f22c3988327258ca18c753c27cb78c71dc284a902a24dcaf4ec5494667c4387f0af53c639ae0a653cb33ac50c9193928a24c148b7284bb0f64ec2ad4713220c2bd6f0a935c284578825242ec578b728c3082a4a893e4087f29615e204b89370af22c6b9d615e15e4f8a72962a43a8ad2c42dcb31470931462a45d8ad15e5b8519aea793f0a490628c598a4aca52c22c9b87b10e0a4598a90861dca594929e20453c4f84f96ea38b7956a985c4c08a629c4687b2ce146a794b1815257727e0a327cb288316e5dc3d841a9e5253b31cf5)
(k 9 31 0x15f18513a57953162204758aa16e35cb90af24c31d593221ae304242578c109f2e46b8a7902638b10a11ae5942996310216275a6aa18908608935756d12133e575a904313553cb88a79ae6bc498b116e5686b8c109f5b4a902bd43484a985d2823280f4c71ae2c4770af29e11663ae61591169099649d3b0b3a76a5850cb39bf0ee5c4c751c5584f82849f35c104a9282106639a712629c64cc19412f65b454b3a177614b708918e438c693b2e61dd4f19354c5d8af9530ab5ccb18a8a6a2a46748324e1164995e16ebf85653b52c31cb6a8e0af02e93eb996724e6bc438a74ed430b98ab4ecb912132d4905b4b385193e58c9c98b1069d94715a6b8b12a650d3f0b38b5902b889f9422a2a187f1495044c84194e0a32e6684c589928229c54a76276a491627e498b99493ac204ab30232c578bb1627a850830a639d6578c10eb2a4bd875a6a26aa285694e1124d4bb12649c9f8f548c0b92b25b4589452dd5f26a6a4cb88f27e1dcb992315a24c5795313e5982e4c70f649ca082a9491725a4224eb09db3650cd70a8b52a083da9e5781d64494f28e4e4b196d15a2a8ee2ba588759020ab2825acbd95329e9092613e282a49764fc54c558b124e59835c8712618e5586393e166224eb1761665c94229e12656aca0a116528253c3198e52cb19530e69d82a9d64fc498639722c4484bb0932cc2e547104055aa6a88a4a8229c524a327e6396324624c589ea0ba30410521162504a908b0eb4eca38f532d37))
(br 107
(k 9 29 0x9f10e2bcb996b1725dd3b4fcc08a12a21eca086715630c4e8730fe4d4186ac98e26a7581e53b0934fc618732b6a5843a8615118251d4b2e658c3996b2762ac618af14b31c52d3f4ac116438eb18e9b8a08a393523432267caf8770fe9a96f18a5046081824e9350ca2e4a888f4ec53d5926e50d3f27c50c7b13f1525044fd591ea1845095626e2a4a39412dc314a49860a193e524549354ec0bc92ab256c3b8430ea27e0f559d372ac4384fa9615c5384f85b17250ccf9931ea2ce578f6638a19471471514fcab14930457d9105c8af27c9310e28e544b704fa6e06360cb488b53cc895f4ec19359d710f2304a914f24a5aca1ac614722caf8a93ac57c7a8cea8ea584f89f9b261a56518578c10ea29c9f8a487b1361fca7ace27eac8a491603e3c84fa6a2dc684a095293816e174c7a9e50c5495e02d17226e4f96e50d490a14fc2864cd5f1526a44d8ad126558a78b92b6544a4ae616d1752713724ea08b998105194293986133126a78c31772dd5919615e116a782242244e9722859515a1725584498a1749f14f1422b4458eb1dc50c28c9993e29d2709d1726184f9820a115413a2a8ad2bc3b98e06d66c61ab20c10c528c3c93e0c12725a48914e2e96d15a1d41909d1025242e88f18613e274b909f31c3a81463045793ea79490ea56cac9272dc564ad0b43045b42d2a449ca493f09d53d414ec18e6188726629c9b9431260b930d3f0c31fc3785b9d632c24caf18226e24eca8758de2be3f8cb03a88b4ec4995e3047b0c324eac8a910521)
(br 99
(k 9 25 0x9593b05c8c34ac1d53b2b62764e9d222c6089d85d946174538895240891169d8bb106a79392d229e9188f0e9514274eb0851fc9b28213b51567061a5614f0e223ce90e926d3b28263c770b7875525590c352c14261987364256439ea07f5649c92b3726acce8775446085d28e29d2315624664448cc32b6524b3a8a5042deb9a42172c784d887166146304c317254c2de564751492e427c890c329c57d7732a15b28c832a65052105694730c4d87724a5244e92b09f2bc51428caf22427d533a53b053d672bc959531866c821ca386b14e9d9ea25620ca49432b6a5a7e0c12bc15ebb8469d613b3ad5327227c2bc2cd6f1522ed4f4842e461d210665bca1057a7653c9b16f5eca093f0eb2de504d494729e574bd93f52410442aca0b918256c3a9210e629c1dcaea4616d4849b1852ad6f10e4fca30ad9532bca495f136b382bd6736453c9da960b3881286a89462769587f28e1ec759530e661c4ed4b27e7aa6e13b2bcad96b26e50c4e98f176292438c08a293a5fc5b8a90ba1ccb78c13525cc2840ec872923022689b1822dc288a92bd67143165087524b995d2de2a46c87328d7b060a9261851859d9b2853509f10e56c3f83f1829f8eb09d2ce4fcb90a9286a585e4c115eac82ac5d32a2343a8a70fe52c6099913a4fc286a489f276b68aeafa15e9a8bf8a7b3ab4850d491862a45d88d0fe2da60ab29084fca5ae62bc5753b26a514336a4b220a3574468aead65fcb3b02166758bea86182ac9d20a12bc9d94b1525249f9473d527)
(k 8 35 0x16b32c7496526a18c2f89b10221cbd8a32962cc27c9f8ae85b986285211b22b41865793f26e574ae96d2f2304a193f13a59454a9e2ac9b94128a3a5232960aead857aee5243999614f16e5d9971864fc870a911647830d4926a40830cbb0fe4cc919731b250c5593f26c2465797227e15953d211835245b93716228c5c89b1522465d8ab2cd270ae976a984f82bd2113f0b1484a594129215e5149f32ca1a4e2b6af8339362e4a7a7616e7a8749214ac2ec93a8e0b30508b94acb5a6e67c2a62243b94113611a57a6e23c0ceada1fc8130e2b645a6e116658a495e32acf8c32e2a78a888b0bfaba57935186524b913527d210b913e58d4b14f176ac822d214e44dca489ba9e548a0a8e494b73ac03ba42618518af5242cd670c32ec458a49214d42bd3716e1164486193628a54a4e186504c09672b6515471272e4524f524a4aca7))))
(br 144
(br 98
(k 7 17 0xae967116284c397710a1d4c288a3e8ba1ec3a9590a92944e8b089da9e5659515d14ac29ae12f2bcc095d25648c58a9a13b32c958772e68f93716612f49c8f8812c654cbb0b10d74bc49ccb2565384e92711629a4f95d0af47c9b8b108b2ccb70169655271362ed6d14a2bc9d1462ccc3)
(k 9 26 0x13e274469d623c569671760f70a13acbb11e4fc2a4b39561692c24f5712b62ac919961d6598614cb2966d45515a5281554d1962a45d9ad27a174b70758a513ec297d4dc5387585285294915629e9f95e52d850eb47cd695331c2de758ea2da27c538b12ee93831c5b873156674da97315252cc08193ac5d82d2a629c3a93b08249c9b12713b4f45094d29247c1e8638c22ecc30ca95231c5b52735c15624c539712b254cc08bb5cc65893a3e35c9b8c31f418e2ee558579962ec5389e89f12331c1ecab0fc1ee91a9a2ee2761f9ae27e1ee9d8d624e31cc314d27618655a3e10a2cc2cca94bc30c978b08613dd7d294148812bad283ac31d771046593b176196548458659ee47c6526e224410ea23c2dcb314e2ec8d13b1811049b0578bb1522748d16e5dd9507b882a98a98a693a4fc939ae1d62ec638d727c58847c7530c15615e4f8c30af2b45994b04f31ca982246d2ed5906411a2745688247c166758a30b45d86b98631c351421272bc204cb14e09f12713c41a9e5b95315326c1fcc32b650c2bd4d0c71969f8638a7a4e5ec564eb2b64fca9a3e1863085b8c70ca6b863a960c71849395b274550930ab3dc114cb13f5cc49cc31766645089dae22e28f8ae8a9a3e6386b8c726c0ee8f8892ce56c4d94b2864fc91a9a196ac80d629eaeb025cc4ed2711431cc314f5c431c4e8a91349f8b7045152dc85482a2ec5094d2bc2ba5795b2e250c408b314e24ca993b0af30c2dcd71272741cd9304f24e75861caf14e4dc8f93b2b6de853d5d2761cc1e993102ac858a962a81848926e2ec4e9732961aed293f18147c5852737a176ac8152e2204651f432c8f827d6130e47c5689d3aa664ad97d0624f5270a752c49cd713b1961848f9520af3ac65830a3e35ca58bb0f7664538c316149d8129535))
(k 9 22 0x29e2246394a063a8e4ed272b4588b32c648cb18a349cb99232ee54c748b111e4eca695618e5384496e27626a27c873dc54d2b25e3040a94bcac96b09f54c638b32945b8b12465d8518a926e5dc3dc5ac5293731d2727e18eb98638a358c31c2a431c854fcad96f2c65ec9ba46276598930a7a6a2ccbb13f16e5ccb197f33a2cc5596b2769585da5e578564af13a524b4821caf2ec2ed4b07d0074871544789f514b78a7a965942096d1320af0f2748bb11449c7506129459cae94f30e5bca483ca962ed59047a8a2844c9826384c887292614558a113e514538930c218e528b125e5985798a6184d54712316531c3aaba15eb984f90224c6584997626a176579860c727c6b13f0af31c790af11628e6393f4ac60c6396613e21cb588f0772cc9f93b26ea58498a32a41964f84faba594619371422cc478752c40bb15e5bcbd94f0cec38598c31dc9f4bc2a4599732ba4d44585149795e53d3b044abaaf8cb09f31c18e9f8612be304529631764dc54a467b89b8b3314eb))))))))))
(br 119
(br 129
(k 8 29 0x588f6093ab25844dcb119a376bb89da4a2b2c38a6ace0ba3349294e6c8539d248426e26e408732de2c68d8a7334608e51564e551139314272589725987706144490e5cc959561dc6089d1a2294338cd14e3651f15b0774cc755441b9792de9b899a4e24ea68f64ac4d48714e4fca99552ca64c8f82c4b914e21c8f8ada761672be21d5916719c9f96b322484959d69c89999a156bf875a4a24e29c92a8a09baa25bcb134e584ad87328a19c53a8218a8d95e0498cd13524421d250ca6c8a75640ea3d95e3044e80f69395e2445c95d2be554cd92f1524dc66a6615e59d410d92ad0d09ba5ea3857458c5392714f505351564ac9b9b22825ac64d5115ea28ada36282b3854a1a282a386c84391249c53a7234447c2ac873a43a49d2426385896716712626ca28774e447ca713a4ecb78b3ac253c4ec55a42272bf85784e94e6284ea4e28a31d471475041ca589a227e4850d10d19cc3)
(br 97
(k 6 18 0x5bc5593549d3d2822b68695e10e3586732e5444991f16e51c5389c93b2ba2143b8a123e58c398cd1d2564a098e15e3f8eb)
(br 134
(k 7 25 0x9393712222cb18ce8589222765589b31a08d2c56549c5495d2e24942fe57ade15e5389909f204459b213249ab229a2c43f88b1ca2446095b2aa2a4ae8cd2be7443b9ad25e4dd3316f3025649b92f1525b80e54cca296eb786718222c439631662ce5dc979591162dca294e2ad411611025043349113a29c3b88f142304999212e69f84dc6688753ca094546c26c4c8a931c50547)
(br 141
(k 8 24 0x544544d92e216629c22c4288324a59caf98e0b1364af29e15c6547b1266685b89bae659d3333a244c78e50fe2944dc6710ea78b318a31c7b8a74845586c8a8a6a21ca68b71ee5e4558a0b024f44e8c534a57454a8a2e263c549632a62aca09a219a28a5387f182274628b115674890826a49ae64dc4f5652c4534558fe2becb899b0e152b394516f344338c390a2842825299d0855543a9510aa514282a996328657d730af5945cca13dc266b985495e5949d14110a14f505733142a427aa095129a63ca29353dcb298e04fd652ad3d26a74862a4a758578909424bc53cc51a215e7b945312594b90b09551ca32ab293514228ac189e94e314a794d504758d118e56d27)
(k 9 31 0x344a093f2de59c93885048a3e315391273dc5893f23e4bc1f88f2a64385b182334748852a22e4b783dcd928a47c3e8b919a9c966126a383ac6895653c408b913a314a10b116647c9f08b0ae69cc996b1421cc9394706eb9875a424ec24c4e4589411425442c8812ea5dc9a95f3dc6289ca3e1eec997b0eb58c284409ad214514a91a23044e4214aaac29096e14713a5bcab16e9285b8b126c274274f70f22946092113627c218730b619c4589128249c9f93b1623647709f8adace9c93d13e1ec2b89c9d62b693859d392dc49d4115b2a2908bd8a1a4e04d2c55b13e57c758b729e2e44e5512ceb08b1aa609f0d959cc2a722e4a78a68ab172244c1987132a193f2a6514af9712764944995123eb7859c50d6f364c78b713a47c55449c564a89711120aca6ade5588d0ab1425447304e15c3aebfab60575bd531632a6a29bb0b893e1d4c388b50c27415cab28a58c9397f07ed38b99612a254c7588b24c47c69d6121c1425596e9c859d632b650d410c794316f2acbf82baa6514a0a721569389c90e2722b53516e4782e626aca314468912aa49cb90c9aa2af84e58913e4ec399351890e649cb1b4e0ab4e4568932bebf89c96e162a195113b2722c29a91e28611eb7b3613b1ec8d15124e214b9282909ee578136b58a51524fcb88aca861421c9b230647ca984613cb68b59d216347c9f95b2865b5390bdb06a08b7a8e13915528aa094f1391475053f2ee28693893b066c96d0673a5a711e24a4e4b709d9a21a2585651b23a49d2420a128615cb0aca54cbd97513f13547d51135286294478872c6a08b5b1e14359d8701fa7260cbd9872d6294a89412a6a284e56528aa385acab5bc334545411d22a57713b02b684419411412bcaaa4234e4fc7484196e2ccba93d18227e18c57a4211eb782b53923ea28439413648d3dcc7)))))
(br 99
(br 143
(br 132
(k 8 24 0xfc4695d2de2a4c2899342544c096d2565643f8a713b2a64fd3915d65156264b788109d1844dcbb3dc5747f14e0309a27b84593a1fd831933644ec51913304365591792845bca98b7a56a883689fae2684c887f2b2364234712a2264508a921d4503f87e5446048d0d229d671551a22b4574a11d41a244ca383f4e4508b71391e41e8711025745984ac51a722e4bb113364e517927256cb39951ca54c9b9853022564e4a129415aae8564a89535c49d96f2bab389ca260ee2ae899422a25c5070af22660a4a26e0e22a4c0a72404a794d256294cd)
(br 128
(k 7 22 0x4dca78ae8771511d254499176535590fa274c31522c68984f8d24dc45457a7e13e332b58a78f61a4548aea7e2b2a682a5372be3a5570e930c2a4793ac55ca5055c54a9e44c51b12d38899c554d350ab2144d48995d29e2c6574a88850bac49592de4fca695318629d551135b44fc75a8e0ab4fc9b9532aa30ccd)
(br 96
(k 4 10 0x22a61a4a394455451153a43e86129a2a4818eb)
(br 156
(k 9 24 0x26a6181dcc3664c29a10616b46c96f19a0fa0cd4d4711123941f42d09aabe276b29132da5c83eb0a17230833535534454448f70ea3d87e2e503156294568a911e514458a327a4ec2b430a26152294bb1131763a8619b20412b4548d915e71461a2a2757115109da0eb2856986514758a51653dc10841152ae85648993b2e4959372aa084c29910ea226644ae93b1f41f4c31635e44e93d1653358903a8b910a146448cd0d2514528610b893e5d8528f62e26c85d986388a29811d22dc599852567287f13a2a48d10722a538a28bc98528a5b49eaca0a64f89aa5600a91a8a95e2e422a368bb2c66188a90a0fa3a8459352941d2b1a0626a5e45152530a2e49e93b3025b58901fa564f45294e2e240d4d1852ca1869d95741c33461866946ae8458a30ae1b2439ca5085b8b2844a2667ca39590f65c8479d62ac548598b911a23cb193b0f6554ad056a264e8e697607944c368ab0ee57c3887b1d658cac9862764d5070c357427cae8ad18622aa295e116234618b320e2ec959550f63e8176ac97261ca687715d2bc598ad1522844e8c340c13a2847d1d4d1)
(k 9 33 0x1862a6668a72064087d1d61e45c8af0ea4fc928898750f62ecab8a31ee688791ca554b18ab9d6185350a29a23dc4787f2d63acaea7e1ee958b3abe2269e87d16b4942accd13d564538ac8a2a4a454578eb40c49507095a8a1ecad9070fa334ac8a74ecb68185150b5aca20c519ab11e64c5b86696344ca987b11a2e457ca707f2ce618449769a8ca92b0ea4dc9f93b1644545588924a1425d94727e4ecb68e23129e865428a2a11abd9732de604b688526e4fc28a9aa76684a38da25629e5c9b5276604b79532c65b442a0e226729d2a881032a6b989d1724dcb393b3022bc6caa24f4565074d4ae93f2de5b4b28852aaa684942f61767588336e1d6818a7172394c0b2a2a6dc95d2aa9a8574c8a2a578d492515e574b38e531a554469531eeaf864cd14fc32616a7a5b418681a9a28a4d49e9b22b230d0728ea89650d2bc8cd9671164eca68d12ba2ec4087904e82c9a254c30a2a08f27c3f135234ae8a71b2a883a52b40cb281d43f9592aa2bc6c89d3228a8e50e25344553d0f210e308eb2c6574b389aa06618155511a2057a2a2a942083053aa261a2a2ed9b0a162434495aa65941913d1044fc89ada0ad364691532a43447d0791429286c93d41c07f176748612ce51c9f93b14e3dca996f2baa8972b88a5)))))
(br 123
(br 87
(br 183
(k 8 20 0x264146898be112a087520251a829d94d2ca55cc79a720206c3a906016d3b454830f21f4b702991257c4289928a3b8aa89d4241dc898a294607344c7d11a16c848ae13a2245ca0e15655ca19073643348f14e2cc19a23c3487525627c42a2a2742b4479d61f45284ea8a2764e4aa84ea8a1a2a69412568483044110a484a3047834a763342ea2a544a287d1ca534890af9122344549d156294a68aa0e65049092b27a58c428551461dc5388941c4ac565073647b)
(k 9 27 0x12120e2868491334e286b983d9b256c59cab28a28a50cb69591721cc758a8a124848a82d08b0be4f8178892ad7709ca8a2a2a08851ca4d42da5ba2a2129085ba2641d5704f4a185e2a4cda2a1dcc596119a312514a0a12312898a08cd2262a8849b2242b190e28a13e3ad810ea58c3d9590b331227cb385f44ca683a9454242756514e2266c9072369b8ac8a8a72594b693b28a22aae97b1ca6a4b89612c65344549ca6a1434849aa02272194c489f32a614529371555d4a68a8a8a84859d154f458cd957c1121f8a89411391d66889ca565c4225734544e4a0a8a11315d69c218a52f62a54127258ca2a7a17521c89a6e2a2af89f106614bd9752da58cb89732f2665672ee55c9b951172838ac96d14120e635810aa22cb19ab18222a9e9731fc0893451519a8d81d66887d30a4ac569631ec558a320e4e84ed812264dc4f55f2e616d2e289aae27607d5d1132a4564b91411fcb18a09632a24d51b20e9086051513a1d45292111b5dc4856d2c6282b9834a261064fa020754e40fe328772768a8ac9a216e898b993a2b2a28a0a7a46d6513903d1d44e9210a56142b5510d15540f54509a8485453b0ee4dcab95f1822845994526a21c4590115619a849133659f01394ed212a2c489ba6a5946a5410ad654b984dceb2ac504cd1374045b5774542b96129a272594a69952e226e9d9752ee2eaa0a120e629c2996d0ee28c4d4470ab20d070d919a9e883ac62e41b318511cab2e22985b0ae20cd78c2ace2cc5199b0ab5944788d2f6898a093508e59c598a31065cca98b92ee41cad93d46c4044dd1327d8f))
(k 9 37 0x2260764f9590ab1412ac2b9432aa584a988d13a2a434975106898598be304a28a755c4f93d1612e4aea7e4d41dd2123641c13f0fc870f65150908513e27823c27e5593d44ca690a504b892120e2e484ade2ca21ccd09f95d1824055731e27cb09712c653458d0919a4849e935236af84f8ab88f13e898af9722dc838cd23648484ae628e5dcab8318ad2e659cc596b15230453a7e1724549b8c115250cb58a52124f823d8f27e7584188489d27cb59575bc11327cb91824245399f152518318891162b4538ee2b61064f96e0a717c4e49f24227e428a357c44cb28a72560d284857c3b27c03f112899092aa9f85e2dc4184f2ac15a848b71562244243a85f1462d95f0ad256538448aa1041a4a515d0824ac7d0c791e3b84244f9d6268a099a2147b0e914129423d0914627c558b941d3b0b91393ac669091fc15a1d46885f1ca4384e9520e66084257729c5d83b92b05554444d390fa1126689cade10e57c95b122e4295071454248d0cd2720d223d1320e4053508913529c4e8422be2be848eb2dc424898909132122f91b11363c21c7f20e27a5b84f26a2b88491312122628a848d21d6a9834ade16e2791b20e5582249b82f0be58468884a560ab44c2fb8626e31a7e46c8384f11e11e468bb1061cd2ac3f88f36e46c4c883182758b7831a7e2d8b750427e5291319a2e4758518bb1062f8478fe27e2b815cb315216c3181e8be14c3f8831464245b8b92364384f0cc1762f95f10616e2b88a8fe0ae4393b0bb2942988a97223c5389da1241c9f2842aa1ccba83fa8a84820d095bc2de4f9395442c231abe116212598be1614e53509f13c27c7b0a08eea68a0a0e1462269c9512ba2dea29411164ac5387b29a4ecafa7a46cd9))
(br 108
(br 159
(k 8 27 0x30ca0a8e2ce848a516b49c28ca396b1524ac9f115644578b39151fc22aac94d5bc2c2849711e461c3c8a51562b21e8a92ea539392a220228ca8a361711428a8c3272544b0a7a32ea09a930a4ac9b83fa9e3229ea2a2826186514a21420c8d83f2ee58c9b93b2ea57cc395359449ca129a5744f4ce9855149a880ac2276928ca971202614b78a0aca535090b2a1229d511554e42c250a1a15629c3c84b11615c598ad1120651fc9b10e5799a28e132b785995608118621c3f14773c4e8e528c10c4393955c30c30cab1b41f5bb05bcab0f21f4c7aca5dc1a98b0da274468c10d22a40d84303c88728cc5986c98b78ac88126a404459772642fa860ce2345190615a19c3c8c10d22743e8a910e15a4585196654c1461f8a93562cca998b10ee79bb0da07ea188303e318468832bd13)
(k 9 26 0x11527628260c5d8ab0a327cb7a120f221c9b0a28fe21caf8692722341999a0ad06c2242f8a52ec2347f13e2821fcaf08709c0fe4386610e2cc790b34ec5656f0bb12d4f09290e4049c861cbb152284818a71825ecab96f43430d1510946c2a42ea4d8e53062b4c39632ba4244254d28a2a54f0c62ac4249f07e0be5294622a49458c4554f504a883f8a78a533a2854126e8484255f22a1f93b29a4e4cd51c29ea380dd4728a8d97b17158c9d95f4f44d54f322214468a92de5ec9d88114251ca191b45433463cb7ace28c4549f10a294a7935066a6a4ecb3a0646d411093945054d059d0113e2353528651c40466946284c88aca2a30472a1a22a21aa68ba2c233eaa94f2de51ca19a13223047913507956481a8a15eac96f59caf9912ba5e4468a11022b26085d14a214a296313a1e453d6529a394b0a7a4e5270af0b095b594428e514a28453853ade9c8790a8ab629d2517617631869caf26e53442869102234528a71062845d8fe17759472a4e15e18651a820fe29c9584f13650457061a82848ac8528af4f49d93e085504ab95b2065d49b93b1ca5745d87529aa78a69591821fcb79371425e50d41c51421c21c8694526aa782b9569395127654c9b8438862ae5d81a4bb0ae5dcdf84511a1ca61886ade10c5f05d90e56c4b09b0fc53ca893707e4e425b3e18d13))
(br 128
(br 147
(k 9 22 0x316898a194f26a304ad95f30246ca12c214aac859d1555c214d10c09424f44fd411821e55d03b95955d0d0b394284857d5701fca153cad8794d4d69a12b25b4559771814f44283f93e554a193f4845b42b2574a7b123353d33a2bac782b2ba95b4dd57159424bd857d572b65ccc089f0ca304618a92da8685593d294bc850ca55845cc115895540caae85bd5d4554113d282282ae9095940fe558874fc0fe2c2ad96553cc789095d2b65953d13d29c53cb2abe09d60cd593721a4f8ad89ea42aa855a7e10ea08a78a7ab669c9b93f28289a6a5790e57b262b63c9370861fc53d5d14e2acbd85554f504b182f8752b2604429993a40fea785714e56c6197710a2ac5281d54f564b6a422ba264608a955c53c5295b0e92d6595555bc5642f887061a9e90abe1351d22646091b0baa79412da294a10aeaca1fcba9b92be32a4dca52d646d6705588750431852a3656c3c95f3341469a8c9aaa2b2ab8ac892284564cd2ce868d38a351d03)
(k 9 24 0x155942ca898854f4549425e4ae9610a19672b660c5296344d5915130c50d57212434574a389f875aca8a90923669c44d570850852ae2ecadaca4788aade32a5cc2e68a90934ea38b296e2ed4f17560d4103baae13d2153f186aa88a85d15d2a2b2b0216317534ea79832f65744f821d4f13e2f957504afa062e65bc4fd3d14657ca78a71863a45d8cd2b26049590353465cab86694e114209612b227a65cb789f15c4195548444d3502e8872ba46c3c8e95942085511b2945195914f1d64d4598a70feab8af8a79426682ed4f0fe0cc348a31d68187493d24228c4e84303f9d65bc5294d2b228c608b32b6818a711e3d862ccd4fc2dc55c21c751dd0910327d3711b1374842ca9f95542458cafaee2da9e91516e15130a554558b729a9b981212454b993d5649a85584516e56d1313d15f5bcd385b10622cb384b2ee6fcc18b73acad91b1463d8990665c42ba454a895f4dc753065bca09bf34e2debb8270ad8f6c7856c7b40c2597353c1361a4b887d1563ac8485590622c3985e21c9f0224a35bc3391b11637e3f8b315c0451ed4f2da10e848624af94d4dca513745456d350cd1e4df822a9b99a424acaca3ac16e9ba265dc2baae30caf))
(br 138
(br 147
(k 8 34 0x2da0cd865484c190d36e57b124d53b17250ca79592e62b2ccaba33645993053b522ac6199f36e60cbba76ae941116684759132862e466857ab2ab91b1594fcbd89d050d5d5044f5672f62b6868991414d4b6b021811571a4a18b7a9ea093f172334ad96d284af89d8b68dab02434af3325ec9f91b2aec68349593726744358113a2bab68d495927e9a8af8af4f44845cccdab2188cd8a213f1dc504af29e3529e981304564ab8e215e33a9d9913022744c8510e22d8cc921372336d495b1725b4af942ba8a7a8a07553cc08b3a6a69d7919d3025ecba95728a3069a95d11b50c6458d276b284eccd30244c4fd5929e21cdc95f2b62ecbc890aaeaa8c1a8e242604e9)
(k 9 31 0xb79861d20c6242b5ade039ade1784e93610cae95f24a5548f16724a4acae94f13a17c5398f08d30caf89f28d3b0a791e2e25099a11e59d5716d2b23f84e87f2424f4448179562a45185531657c8509b19a4381dc598a1146618b28c614217c4490e10e5946191b1460bccd04499a538ae272484448a31212b2538d128a0a1484692e41a259d6517669cca9452ba554af895b0653c53cc31395c45387f081aa2ac8c12ea06944c30d595042a29c8929032de1fd412ae7582ca569425c45d95f2aa624ac87525653c675033344e4bd96d30e46c689452aa4acae93f2be214c49594f426460c3693b0afaca2c9453aa27c18953382564ca8b2b325c440c448751455102e8da1d4cc80933650c0e8469d65088108d0e244c309431422244e98274a8e0558fe50c112559461d4bb95f11646d6708330c20dab02b956218a094e21caf0b68aa44c8189b11e50c5d87f2a62e44eceb2723a49f8baa9e334929552ca5142a6172625653446685c96d19a9089091a07b4844694728a1749e84c99a214310b795e4f87482a8e92da2645696f28a56ca388f654b28b9144335395442765c8cd26a3889f9130fe28c6689f206172b28e920427a53c899a2bc8a898202aa9e9a89aa264e4668ab1a25b4235452a63aca102ba6085132ac49032244f95e57c4f4eb2864e52118153c1d8710ad3445c93f2263a46696d342554bc8c0aca51469043850d3b02f19c4583390e29c552365788f27e51c5d82aa261fc0ed3d1522267585bca79432bc5551315651c5482bd9b28e7580af5756f4ecbc857a9e5948997b17622c8d8a96a413a5791317629c2116f0ec9f9391a46649908705695e9d8a107b1a45593f14f1fc5d85794e668b793f0cd2bc9d8eb2ba29d4550537))
(k 8 26 0x618cd4249583342dce52da4945288528a50850abe4fc49c429864ca823d88214e508b79560825b89f41c759450b7986898909821c449cd12be2369f95e282ac88994508963d510b29427489f95b2ce5bca39452a229c3f95f2b23a5734f4425570a14345444dc618ab44c13d53cc32a210953c728479d23345283f24aa3856c7531e334528570c63a5270a51d29b8424758630fa728a8a6a2958104116e3a49e8fe08b4f4a88551134249290d27c2a253c8d986ab88489f27a5594210929e50ca994515b19a9b87493e0cd425471394f4ab94256443abe20e27c2ce8392b2b621ca7aca2b6ab94513944c4e48da8e4942b6909572a23acc494524a21c7495928eaf90a5d80c14244089f1d22564f4a129cac9812a22146894f11244d4715d41d3b16f15313e29c668a39360fcb59570ae5bc136a789a93e434b79252565050715628e56c928a8a425641d48d10e5bc1f87f30c528a79d628e939762bd03))))))
(br 117
(br 123
(br 93
(k 7 19 0x2be0be2a4af0851123143a94290857882152c7832a12212454a988110e19ca38ee514b28a09ea31e5bc27d712020a2408a31064dc3a94d0ee958a29214bc2ad5710147c4d4a915e28ca882713a4396714222a4f45114553445475113282ac84555f1063182bd2b4241424f97111e9c8b2824d6f47d2f0478b929a4bc69484d103baae2aea996710219cbb8d9a8e49ca18558934844395f26a11e9b84f93747ce5)
(k 9 26 0x2760b92143295723e594a687f07a455372e22562768a93e2a42944ed892ca13b485410ea264a69332ae4e8c2a8a15f4544c84913e15a274a91064bca291f2729a88a81441594d10e4bc7b0ee909730b620c498a323e478a0854a6a5c4b394d2ca55cb789907a5148a95146c15c498b8aa650454c9d25e2423b83ba260ee438a1a8a5645c85ca7228a404b09412729588d91313c2d65c8a19395142a57125e4f8454ae9722751f12109110a5c86909e2a43aa1210a2444c8349721168d84595a2c41124c8b912246c4acad2ce13c570498a65483d8531dc5089d0571162e49083f31e2c4275b30774bcb39469b80ea454132b269c54851132a9822aa9a6e5dd8f1095ec158851510f622c2589e0fc418871460264bc7723cd105cade2aaa996710a57c908a69b54dc15d4326a2a44e9ca294849160d42a9472a21b44087528a5944049e90a24c594285133025485489b89f484a293d4ec23d1b25e13f11e4bccc98b2a61fd012369a81dd3f55c584f50550d21fc328491222e4508750da31454c48b4a5bc850564d49784f5410ca4ecae834ae24d4979592a464539484a295e21226a2253927a2144e8849524bd1f0b7a7a44ca98cd13a11e4587f13b57caa80ee4f8a92769091b2bc2a5651ea55ca291f28e8a858844c8f15e22cb3ae649cd493710265cae9470fe4cc9794526a11e7a94108dade27ca39351ea5743f95f25e5945bd412ce5653d2767295627a3144544594724e4cc8493b2ca55c9d0c5574c58b927227a5042648110e2423f95713b22ca69354ac27aa987aabe898aba5e084a564e45c93ea2859d2125e5fcb790907f404ab0af1352a51b0a116f4ecb28f515e242bd88b25e55c8f12f394b7))
(br 144
(k 7 27 0x13d2aa4e4a7a6e10e65853d15282314db967047916578acb2e2fe559093064cd3b0408aea6e18ac4a02544ce8a12e2b084548b2e41568aaa61168d8849ca29e214509151724f86044087718a65ca78754dd1329a5b84d4a789ba065356f5444dc852ba4e4528b72bc404a11552a4a989b9723944088f0a9424cb88094f2be5c45894321223c408a96342de8193e10ec18575032ee9991b24e9788096f5cc5453f)
(k 9 35 0x9baae28c568c1424c08f52e64ec9e8a89d222a25e2ee9a8d11ca4ac9294327a3054511553c11f514bb424455670ab5bc3a58b1092729f85daa64f961095a6e27d41022c87126284428a527c9d9432ae51c8494127a32a22a95a6e5850108f26a4d81122e4bb87710a5196b25e8f9452123148096f29e27e5489b1ca1452ce8f96f2ec24d530bb23cb095726e50513013c5da124545649787311e4f53905da3eb790127ca9957282584c312529e54cb393546c3945e412f62cab16d564afa062baa6a6e27cb790909ba9a7284dc589a2aa88991e1a2a2a722744dd8729e2b2bb868a764ad1f2021011594dc4dd0347cc18bb2562445c89d28653ca99454d4b085bd015044e48f96f1594e4958ea194ca8a0a9a1469f985103314574e53024ecc79754dc40d532c22724f94f18b10123e9b9614d40e54dc4e93f4bd0913726a50c478b916220659d1f5dc4245da8a2c22b259c58a6e44d87544424a78315392de60c3b8aca5e59c24c751121a25892b47c4e852976504b090115d4d5571030aca064bc4794513e54c9a9574e4a09614cc4bc4bc6298918250ca9a26226b29332b24d4a08a2a062729b9614940c5394b2a12584608b1152404b70a8a3e5bcb095d2565dcb38b71ca5053d15129e2dca2897a7a31445a3618b1373224ed3517269c999570d140406728d6740c959453062ce55c59d372025551347c1dca2ab22024786892b26a574b89452b250ca90a89a2514aca9e46ca9941454af04fa062b2849131352124949e93f4dc5489e840caf344cb98f15251cb593f3064ecb89354e415d6f16e46ca09012c26585ed410cb44d27)))
(br 101
(br 131
(k 8 21 0x9391b27a10e15b394505334252112140c9284e5033d424e4e4a89764cd351510be51cd10938871fd0d02f93d21c338a730c4251f1274ec2428190d2942826c93b1034e4a793d26a3442ec4ea422ce28cab10d51c13a195372764f49aaa247c5045dd092a24f4528928a567ca395923e102a786c9ea4dd3311f0b140d5327c1469d93d0d1584618f510e53cb18818ab4844cc559391eacc8bb05889098a558bb27a3652716755c484558bb1620871950326a0f653853d0306b4d49d93a1625b8d94dc2dc8488746c65455903306544b887b1214241983d87e30c8dade13e40d4f2de4949993d1b24e43952721226e4f93b2748d840cb10d23d45688512246c274bb21228c8f9a25644d4a90875c44f053d031524e49a91b26e909712b221c7aaa609e21c908549622b2938a087a40c5d935434af)
(br 143
(k 8 21 0x26e9c8af95654c68a260d14dd6f30e15c6c8a727c15ca509f1fcab9330a294e1844e8ca59cb795326e644508b1614688e911253d031354044fc2b29f95a394a69831a25bc315130d12ce5bc898572ae9c813e518ca2acb787f35a67cc895723ca7a1203ea6a5d8b31ca30cb711327e13f26a89a6e39481868822aa89a229cab977224ae93f514344491372b43448f0a887119468a12212a789f9672ee57c9d94f16e2ec59d6326629c72a7a1763449a91527aa984fcb30f61d45484f95a13e44cab11253c10ea29ca534d902b8bb44c44c9d868a12b38899622669e8a51522126c93a135152c5903404af)
(k 9 29 0x2a46244cc5052715a17c54a12909452363d48a82044f93a61822ab39411625849c8bb2be4cd212b22422029a9432ca4e45bd0909f10e344728a90aca024fcc4a42112ad9562422e87905590327e534b29394d4a09620aa5d8624b7a425cc9c8c323c4fcd909da425044f86511a1e44587516621cca94f14150c9aa2a2664849d97926a57cb095911556ca685da72314848d94dd2712154c24e4555951449c50501212494a29512428d8a7a427144589f2da5e4a089118a4dc68868890b125e49993517621cad843a9e3129fa2a594a6a4e54c21cf5135364b895928a5449c8e54f4af09a9611894fcae8d4aca0a54d53318a36416e2ac47857ac29d89aa7e15cabab22ec4854312113b4d4998913449b8c489a96f2ba22c4086511e39452ab25d4b2a9a133534c493f2020ee6ca12122a2a4e504cb9854342ed470a8a1213b2aa5845d852a7a909331ea0aaac29e959077434555792ba55c2ad3322a244ada6a080ac2554ad8b14d4b79472864f4d9048a2a9b82c29d89d316284ada6a4cca39432de5749b93d594304b0a8a1165847509d8c310e2bc7a9551954fd15152514b0881504189364999475854d1010d9266a6851961504568f54249c8aa91526e5149f9d21d24842ac9a89f1b24cc488b1242a086518a2949b8808af24251d0d10d5147a843a72818a08b11d257c5050321a53484a369394e16e0b70f65793b27227cb88ab1465bc61a2a57c10e5d88113a55ca08630ea8085d8b196e514519852e254d3d0bb5449f84390116e5c4a989391660ca893f1561782a44f95e358869b265c204930bb51d13)))
(br 97
(br 131
(k 8 33 0x15515d0a0b1e5798a2dcaa9752ca2c4498cd2f650d5b4344f8b1aa22c65452b1ea4945453b02850d2ec42a8e24a256b19b2242c38a0857a428d95709f1654bd270b11734844faa6153545390abaa246cbc96521a9a8ad82ad392825789d95913553ca095314f46c46ca70a71763b8ac96d29a58c6292b276408aaade2b29289ca5e10266aa228243429d393644e4ab96f2ea3347492f51d03050a429e84e46ca062e4b78bb47c5949a92724224256453c7515b4349589caca49c10ab292112f1d50909d24e9a97626a4f8f512f2062bc4e96329e4ec4f95347cd1)
(br 143
(k 8 21 0x2ec5189d5143d95734e2e4c58439d24bd450a2aa25196716214e5c85599a2a2728c10a75bc5444d47494e4e5251392750305354c16740cc3a722ccbb95e13e47828a81a724d42a257a7a6889c8e528a2de6895315e4d4cf98709c9a2ab84e9b22cd1305991324a1fd511134e45c8cd1822747296e272514688872ce4ac9d89ca7e126ac8439462ac408b928e16e2725783f96b2ce5193e13e4ecab96f58c66810ea29532bcb309f29d090819534d501)
(k 9 33 0xc503f98a2cca68ee8488694e16e428cd0934e44e58526a31e90819d7344c3655b0a6a1a808a884ca028188f0868ee4acb1113157404d11412b4af13f4f4a384e8b721a2563445350d08127c55a124844d4a8a0215d434d910963c28a33a062ca40c89840caf434c790e15e15e4395f15627ca70b395e485572ec5c8ada360ab3643990323651cf508191521a27ab08ac8ab4045b8a08ea60474939212484a7086a7e21a4fd2f13f4844858115b40c689420ab0cd1822850d10d4243c8ad27a45440d2129c5c91b0e63946887e141272b794522646d5703356f29a1950314a56c628b91091622c680a1a21a3a54527209f3651515b484a193d1ca3f88d8e521420209136432a1a5397f07f57c3649f2422b49e8868b713e508e51a22148704296e344728731464fc5983993e4784349eade4e48496106094119a53a023144f4d910d27ea38d11ca1094fc909431a25195b4ec2b24353b584c096713aad8852ae3149c94125e4fc5352128621a314a0b42202dd856d61202d4881a8a166c68818aaa1a424ae94d27e50d6508690128a5d89934458480a3620220286909242264a194e26a46c90a7a15b24229c5da1a4f4a091b454364808b08332ec8a93d1a24ec9f12117672826a594b394313eb0a022748a94527240cad1151675548694d1414f4404d91ca1a28482ac4ea7616e4f55b2ae44c9f95525e27aa094329a9082650d29a284569031a2a284851329a4ed395bcaf49c25e908b31ca58c408932b617640d2713e2b45887924209f49c9d146204509572ba24ca6a029a8b3a7a5c4c592b17254ca28938655030c24aca997129a809155042bd510598ab96e394a29274bcb28c7a8250d1b0a125e28ce91152ca9f831459899182284b897728a1628aa1a5447292b2a66c886a8e4ed4f)))
(br 159
(k 0 0 0x0)
(br 93
(br 123
(br 114
(k 7 25 0x9f09f1947a95634450877058956b28a9849adeb8855b4e0ee23c750ab08f13a2945cade8386315313e5b49390e0beafa72226564ae951306654a68c11029b92b05bd7144c2de8995d2be21caf26e2da689512b229495a7a1214dd350f52c613c2f86314a10e4f89d126205410c19424d4438d15142bd2f04985890e5dcaf9352a689a3e26a47c1dc43852a3e57c5ca7250c9592f2824f4939d21ea5b91b)
(k 9 27 0xab93521c5491f2e61443a94d1565845baa650c4493d20249c27a4795f153282163505271375148f88faa253423c449d22c29ca6a5cd13127153272504a189a95e16e8a9732ae1d51319a424cc8b92deb384e4a893e22a4048492f23e599675c4a3826e8495116f504ab8cd1ea224a18b754c9e91517215e93aba12f03b504a99372aab297315347c09f4243ea8a4dc5bac628ab088f9c111258caf14133413ea09ea2825bc528812c22748f95255c2bc55c8707a945454ab0ab5bc318b794547c2e2b18da9c8b8a7a28a9a8e910926e5850111f1d4a6a5613e26e57d272ae5b4595092c64bc5c91f1375445056f109204ac8e919a8388088516e5ccab92f1262e44f5451ea8d89a80fc5b8c08528995e24e0fd150292cc5282bd37574615591151665c85792620415e8993d13d284809072863125748aa4e2a6a092b5cc2ea2be438670a923c5994d2aa50cbb893161204584b71375051325641c9aaae3020775cc83a820935cd430a0ae695a1209f2e6849432aa4d52f2369087a84f844abe47c959450fc2152128229a9a8a2a364f44250114513e8a8498408afa361f96e58c274af83617256c27d4509f49c9086910209d27c5c8b70fa204348a14248d893a022884986911a1f4b5842454d5f5149e81da864d4a092120e10a3493e10927c9094126a4547a8ce0ce278b720246c630514730f52e4408af9422149f03f1dc5949d2ae1ea258a28b92128f93703613d57ca69391062bc9a926898848af19f2dc8988112246c24c9d1d457c8a8a28e62be2bd371411624089d15123c3d4afa4e26e8389c857a265c88a93527a23c57a0224e978595512e264c9591f16e1020943d48d13aa28a2aaa848a08848d211e2e5152ae4bd2121cd1))
(br 131
(k 9 28 0x26a56c9989d07e47cb292f2e250ce553d0311f21ca38ad9214bc51da72862ba51ca7a6e25ec39ca2745088511e50ca394d1874e4e90e513914740c9093e69caeaf61034848104fa660875950311e47cd10b113a59d572e424a57ade13527cb794724a1dc549362e2125564908cca9a5bcb958c9583a824d3721d410b18872e4a391f2de2ac5394129463d3d02bd71312204ac9411822ae554e52c64ac559434849293528e868869b220614d4ccb1102654ba8c52ba14a27a2e8b71035542bce505d314aba4228caf85890e162504b08812ba34565051ac21469ea6a1725bce904d5a91a25fcbd87511e438578ee10e319432de0c65085796e3029e92f56c306819b22b227c9996526a50d0d49c126a789e89e1fc5085716e1ac4d88f14e294af8ab1460ec318e91212e49289ea6a8d82345294d0692045894311e3648724a47c494a715e51c4850d16e4f49c99a13e5d4ac94729e47c4d4b10e54f44dd2b023c504b71629e9ca2e4b08d114eb789b96129e5bc4f8b126651d030aea7a21cd919a46cf510d060a9e4ac3649f10d23c8f9462ce21c6c91f2041b286ab227221c8f88f15e544349a226629aa08958b70579262da55a8229c5ec8f5bc5349f14621c9384394d2e447c99a4a2ba9b849d0d3652f0af1732a253c978a10af14258d8f0fe59c31a6629c438ae9731462a4408a726e604508478872f64bc9989e50c5cc632cead843b3a15e4fa4233509)
(br 91
(k 8 27 0x16221c9082828a860aa23149ea424d4a789f060a424d49caf62caa2860aa610e1d59d0d161c50461d014351314115729a27c509411374f53518a202b293327251429e4f53701dc8b28a6889f2bc74959454b78e509a95e4cc5586313e15ea69454352701f48144cc987f12b53c9996f24c44c86a8e0d12828a9352e2564b78e53d424e80893a828d8998a0ae6236b28a31262367a95124a515090af94d1ea26d372ca514318a328e242424c09730b6514b88a328e868ab14e66849c2e6a7844a4ea6a1a57c4255326e1474254514521a89824254caf4344cd091d449c4351328a43853d7327a5051b4cd5d59c4296b24a18a959872be266a99372aa4d4ad828a9e4f4a88b6a723a4ac89995155c5450124e1365c4a695124a4f4acade46d6506090266a5e345452be314418851421a45895324a4f44096d11e171345151825749990913a5bc4e52b0af4045b4e51d23351f)
(br 167
(k 8 23 0x5d0714344bc84a8a54c20697a361165c893077274870492be1b81dc9121d2f0b61cc458818979665288d90d28a3357113a2842f89b2e62b821c45ab659449d3d2de4cc80a9a0cd20c5c951126338aba3e3042d64390324213c998b132e61c749772a264cb39432e226e50480893a1a172998a0a8a4f44cd091d22ea899534bc4ccb79c328c9f04290e2c49094310646c2e88b2de54c398a11362743391f1823a84349e915242404872be6047a88915747c16693b1e5cc3d4b793e22c8f13526631947)
(br 87
(k 9 28 0x454588388158ee07e8982684e2d6819560559620fc4355728a2e89b13a2b85588b4f48d8a704e9563384e48b3341742b62e91513a2e52121444c33080aba154a093928a3148a820cd150c3443f071224454819ea0ce9e8b293d0aa122c48ea1a21549e9431741745150d3644f51b0a5334484a721c44cac84ad571034dc664b10b59564f96f4e44acd913540453a3e0ab45421d0121217c508cd0ba19a34480a3e2a689821ae61ac8d83f23c49c3584f8b115221a72893a0613c35953256558a7304424819012e63d46693d22627c95926305455ec81a6e23c418818a89094dc5993e2348d8448a693e27881b060cc494399262be908b105111f535130848b320646d371d4514206559212b29b91369c23d7106ca1a086aa6504ab31e5ec59a26ab84487709c067544509252b646c95a6e272a29092e209cb913923e57cba92b2ee2728492527a4d49095d21a2bec384b0b94ccab87520646d6705f09327a59c673342ac8191b28a1f83b88f2024844ad0923626c5989b9452ce5644dd0310a4f847ae6212514429a2156d389a8aca7236456521202af8b38b2aee206ac973202b684783624a1668693926a40c80b0e126ab8ab87e1666687527a30a126688b2a124049a8d90d15cc4050d27a898ae2065141dd0d1a22742744117220c8d93d16626c59c3319a23d2705655117b47c6295519a5153926a504928a290329ad48aaa422ca868909514ac5441f95d33e5dcd48cd24a4aca092118a56d5716549c4dc81a022f69e88090d36449d1b21c4348190129d2f)
(k 8 24 0x28c4f8cd4d44d4c194d28a4e4a395b40c57d1507742455c6c8aaa0250ca38a6a125150d1033d44dc7a840c9f2ac4e9571024ac1ca4f97133e534898e92565c89b94a2b266872857c5599f2b2bd963515090a29552ce5ad091092e49a8b3a2a0fc9593d0aca727a83228aabe4bc2b113212d09a21595dda70a727228a848818c655d6f0b7a5e5dc9593327a455531154051f20644c6094619cf5212304ab0fa272424a71421a427c49139212c981f4898ab27c419034bc588195092044dce92ae156668538e927421d532021dc4f097913424294e920254c9c94d24c2be424488b91ea564588ab27a5748a8849522cc2be8493d344ab90110654c66a3e4348f0872364f49790d22a4247a91f11e4ac75))))))
(k 9 36 0x5fd412c25cc9993d0a122a15a4f855a763d444d452ae9a87a945424454b909f5bc97859a3e109272a9884a02ae82ac8fa122745c8b2ac25545789c8af54427d4727a4d41629c8a2a763d4a3a2a28a5bce909f151205411412a213ea295527a4d52f29a958a08f525658c6096f19a5444ecb921220474a0e26a8d8cf981045aa64d49ea261169389a8c50ea664519424bc4256f1272cc5bc349022724f4c499d2a253444d532564384f909226204438579569d8a996f1024ac9793313b4548397246d2108aace55caa9612de49ca38ad2ba146a890713e2ceacaca4bcb91272ba9a87511a25e4389c8fa1a4535210af5042e4491421164793d14515122d1b09a8899725945988d4e43e91b0ea11a309611621245088f27a7a8979022368082042e55d514908a111a23c3aa1221246c424f510e44ca91450b90af23ca3a2a564b092125e242838899215343187514546c8085ca12205533442de4e49398b1a22745c8a0ab224e999552368388389caa64ac589731663054d1274845053516754423d1f2ae2569d8e9116514e5)))))))))))
(br 136
(br 97
(br 119
(br 98
(br 92
(k 8 25 0x8192f19c2b8a89765dc2e95b29a454908a68990f62ac2eaae1aea18b116e58c8b89683f84c8ce52c5b86f10e35d2f0d74a4a691502f45c45d6307f2062645baae4fd4f0a334c176a594308a174a493f16228d611032422e629a7609d44c2049108a4e42c9492da04c90e698b314f2744f8b894b0994e49f9b934e4b4558d709d4a43894697896ac225a8b9151940539329f9224ec8b8b709c94328c9f0969181734a4b89462045a94927652d4f0ba5d4295432aa8785191347c16e878d312f2ec30e178438a728653c9f89107a2ad632464e4978a528e5182865f4a31714a54b2722529f8389768485590322a67c53d51272cc8535831764fcab9631a6c284c89133e1b44f8850ba58c8a92904caa245487b063064bc6984325a439ae1031a62ed4b20447c156b794e35cbb840a522a28a8b748455c9094d25a694cf9812c647c9496f21e9d83f8539462dc50851a1e14e818ab2c52b)
(k 9 37 0x212be8a52464b4538812a610e9d869042a125a9172b234c294a88a8a928688aa7212f12f10aa392328ca494d0a35444bd3907f29e1644385193e1ac5388327428c29d0324621c770918fe29d3d09d09f40d531954542753b09eae287917043aa64bd1f0a496e2944887b0fe5192d27254c3987114e20c9d28e2d42753d09340cab8bea7e35c9d84ea5e2552b04f90f27a4b4c290d0ce07ac09462043589512f35c28d6d0d24ec274a509229c59a5208796a399490a313f0e29593d12f54c164b6a5244c6a52d2742d4951536150903f94621c10a53a52146ac8d711f1dc4ec9f17d2d42b243843a5e1ec21c9d06527c8f9290b25cc3baa644cd32641091449d1391a4af10d1022724e9762565245284910948491841146b0810f55c9caa64bc6b8e60c40648122a45c598a70ce48c5d0a313f2126b90314e45c259560e622a9c85da3e2de2ed2913b1291dcd31321a61dc4a87b5cc5250312948c14f2dc4899722e5cc538ab2ae0712acd72ec438992764fc69a5e14b126a7a1e07313e4e42145d0e25344bd9d08152c20d4f14d24cbb132242698a59222429f8349092524fc4889d1324a84e8a721c0da5b9031532550f09482d4844394d14a174af4ac176949091562648782129595640c878498aa6b8175095844249128c51d132840e25783b8832543e84195640c5294b0c22645a85a9022441dca78710aa2943e9592c20ecaa91f0724f495946588122579812a2554a68b2104b28b71565645a8611210b721c3f89f0d635c29cd312258cac8b520427c4907d0ee594a692310a4a4b08b73122d4bc86128c898ac859174485391490f62dcac93915e29c5188a1224e4b294d08a2523f8310911845093f0961742490f1062d45b8812c42bc564910ce524ab9692962ec8b848ac629e9585ba2a27a878d30454b453c4385094f27458a523489489493e244bc94913a106908a3294f1))
(br 93
(br 139
(k 9 30 0x56cb90744098d2f65bcb68852825a4a4afa4b42b49a8b19a25044d92b25aa58c10334bc4ad2904f866a784bd7d35cba826a4e49d5f4b48c125a8982d57d121455590911290b21992a51c9e83f8ab126588a509a8aba56a589ca4247c8997516d0ada6a50c898a3a820ce9592d1a56907d242a489693913a434538b94bc19ca18a7a5e23c6ba525081024aab226cb292b0a11a44a5151294d45684094a2d44a486a721354a56105394226c4782b1822bcba8a527458458c6b16a294ac93d52458c908b1ad2584ac8ad2265044a52d25e2922c8a3a72304f109d11e2524090a069564a494f2726896e09492aac94d0b23c450975162454a49431ae29e2c52b0b12729a8b943c2c60b5584691364342c9494d4296b195715e104eb2a653cb684d5150d62bc3387129a162758ab1ae5052b1355d40aa60a5e1414545895315e4bcc8a7226a51d13055961485592de1572bc609752922aea584793a13a9785316e2725356f0ab564a9a3e1822b25f44097729250c9c96f242c29650e2294b6961047a2a4e85295e21416275a6a35c2c4d34a449)
(br 148
(k 8 29 0x3046154727a4e4a3af62dc4f8f10de1fc468a88c111a7584793a5252f0711822382c49515c51d1f17214a988d3131172338274968978ce5084a8d64f46991f2624288f93d262304a712128e29c51c452728a853d9530a2960f5151e24b49e98e14f214588b929a47c60aca1514ac9092d2724545689094b2ca2bc6092f53c5893d50c242608af2de52c382a8b2a5242b87125a60cb28d30ce50c5c8a722a31c78ab212f11a56c4293913e508b90a115c57897aca8484558325e6b8a78a7a965743393915e4b46992127a16e51c5688f2c46b9434d45644a82789e982a582384089e1a41f4b10a5234428609061cc3785f0f12bc3f8711720feb582e45331d4f15947c306a78c71a61fc579534ac32a608854245649892b29c1c49e95935d0f)
(k 9 28 0x4292f2dcbe97920611c292a38b22c6538b197228e5842b851ade4844189535c35ca389d0de5e475a8643c35c9e8a716e14e879410b74b4645310ae254585212b6848ad90343443cc71035640f4288c112a05125491051094304450512d2688254c1564274b912f05d1550baa895b18cb183192a29e87863a3e272ac8275355d4c682c8318d2565150aa8d29e89a84514258cba89d2d24e44d4954b4551750b95551312109518c18d2d2b64c49793942411a9a8571064c41a5690822728a8af13928c9e9132ea4242d0631724bca892d1354e48491327ab281a48313627c3f8951462442445d08a0989464bcb916e1dc56c692424542851f12a4f45109112623c9092d2ca4c4ad91f05a0fc2449b15a255092d40a3274b90711a41845d2ba1469a85ca264849e8952d2564a55c452c8190f2de4844a96522a5643f85b96256c49306a5aea162b48b72a2304b181b51c4a9532de5e417298a1e64489909063175182544418af0362545ba5614b51d3947c5d5492b25044240b55108a304309590d296818d1f2de908a194f28e2144a9592922728f8d156c2d4588c112a2149a8a54f42eeb490f2862b6588788694f4a48a994125a848869821625c8429792c24f4a190f095564b4909182a887e1094b443d8314b23e989492b254447ca8a7a28ea1896a4250443d0305ca8e594c89612a660ca593d4ac5153451c51c898af2a69c97514760c17cb9159544a49430ae21251d3d2822ae5452d13d35c55c9ea6a2ea306b18691a94f41f549172958788ac92b55c6b98f13e9088a8c127a212ba8b92b2538615152424f41592d2b223cbf94740c1a2ab8ac8a1a12388a38848e2d28898a187d162388062a21b8a8a0615a1dd2103b90a2942f15929c6089d4bcab)))
(br 88
(br 135
(k 8 26 0x4ac51c1e252d354a54f13214f274948d2095a86584b953c9f9572c294953312244bba2e4e8a72ba13aaa85d11e07f4a4a327a8a89a83f2ae294b791734c252ce8949a69d89f93d26a4a51f0f10594a453d1523e294af018553cb9454b4a6a23d031693042a29495515e1744ecc109958c528912545e49a96a2a65742e9572de554488b527626aa39152ca4f48fa722525bc9d9530b912aa795708f252608529a616e8b96113d2445a8f1286ac8aa9911151152dc28d4753c0549104729451cd31152bc58c172ae96929a58ca596f60c9f93b0fe55452836172ab88f13529e5853d0b7132534579035ec5f5390993044f44a54f1154e4689571224a82392928e29411cd126a8f852d292c223ca71151722e826a3c91e2642057d2d531)
(k 9 29 0xab09516e3b85794e2622e4c893d05793228c909b30b940c28d9118f2342e93d45411a204a308d2bc9e8aa0b945415e2291e0a3454a895d5543684ec8995e26a94851a960c68183e8b910423ceb1035ec4f4771541325cc5093d274579a613a2e41286d12422e2dc758a70e226a3f88a2b82bd155940aaaa9e20b94d4368ba435390b91990eb2e44ea2aba82b24796d0d24c4208d314e2e42ba7243423d2908f0fea389c9e214e2bc6d0d42749488f06f4ac3d89c96e11eb98a708f51c4092a2c85b8590aa608698af12a4f42594a15e2acb505a47d163174a787725629e4f4f11352345646d2bc2b85651534c34c8121a1a624c2b86f0fe06a1c49788d16a8b93a25608a57a5207f0b53ac9d03512634440957156234470ee13a2f84e82c9e217c450d3174378a711e2dd471150b22344c9821592bc1d6949210de58caa88116e55c4e88f3043ad4b07f2d41743b9470ae1843f9290b2275390d24a83c87716e2bca520c4e426ca790327656cb90930d60fe4d8af18228c45c8f0519725e4478f129c3b88715421a2755117323c950aaa729e8c28ba99513d2bc3d8c1254698a30f22345c8f156405d45d672fa1dc2ad5110e4ecb507f10e1dcab917332564209320439465c8a78d22b2318a1aae1dc5453913945c1b49c9328a851d592949104ec555446991723e48c47ca3aca50447c34ca8b165a4959912266045513a52ca79434d4a38544b922653cb6825614b290314669d3907f264ac8a89e22729e851c3c94627446855a721a4274991951d6318b722e284172539170de28cd345417d4e4498b7132759032d24a85555922a6089d89d12a53c28ea79465b52904890228c9f8698a33ac818f10ee23c508b7294ad))
(br 83
(br 138
(k 8 20 0x4683ad17524ac93132a254be848c8113532250d1713f564989752e411a28cb91141d68ba7231c2724687d12a1e4229692b2b88a49173042545c9560ad11aac9230813ac9895b4a41acb90c64fd210b921c3d8429a623c4e49118e16e43cad12330455860a7a2426b8a5a6217216e9491710e2bc48ab210a2b46392a3485253516319552d2b18e50c5d44fa6250458d1712a22e9c85b931564558959392da51c52ceb4a41e44a8a0894ab251a4613f4c48f9170ad48c9a81698228e63a7a4c828424956136214468951d66388722e23c5d)
(br 148
(k 8 25 0x5730443c95046284869322ca4e8609e20d41ccb292d0b223c63079274918b3264164af0a59e22cc4e88f0b26390d2ba4245083c47930a908399720fe2b45792a528528612722545091a06b12a084178832561e4989822b40ac074730793c44f8ad2ca1dc1794a1b4594b310e1423c49d2042425685b10e2749e93b0ca424338b71723045515b1721cc9c9470462743c85514265435c91947256164ca932518b391f22e27e6b90f15b28c1732654b1464f48f9d625678a6a2ca2644eca50a5284518b3a1e24698845d2b20c4acf128e0b24a84e87724226c9f1092b485)
(k 9 28 0x4081dc790ba21431c9d1065289f1563c4992722349784095a1324bc958ad11e274879825542b455035c9921e1bc3c84511a262408ab059294c72722144e92a052a12524aca764fc9789d9172ee5ac5193f21e14a9192f0bab39511822b24a9220ad6653503587929443d7927e174c89230ad564b2ac20569329189f10e45c9790d16f14931cb090d06b3c45258527229a5c87d10e2343e8b92b25249790921e6093911e24c5688711a51869078aca2e42487d2ea1724690f1fc3c8ca0fa2343482d06a1145c90925e1e44093b32a5549d0aa92b5bc9e97525e5847890d2924e45c89911a488c585ca5a274b49750b94ac3094909f4245552f09d3c43293915413a4aa6218e50895884a5e136435832c614640cb1ace43c4b53b12f2ac55531043ace3ac4ca460eb52ca4a2e1232753d2143ac4f52b14b4ecb185554b27a2e93925e2069888b84093a1950d4d452c524bc9353164883b98e27ab2969131424594a109943440cb909d4bc26aa59e22caac895295471392a22de4e883292304988b781848f2942755525e262da840b320c743c9504193245c852721d6559354f42944a92f62c5cd7d1391722428b8a52ca22e6554b0c666c4e4529651215456f04161451893306095545591594bc664264a52ca4d4438a34f4484ac8b92124f497956304ad14211728eab97f2762bcd396b10e4d42849509d4f44889da5e25e10a3f89518e5184a98209d14a4ecb90a52446382c982084258ca2dc52c5b96b43c274979061d64f82e4eb24231cb18a51825686087b2ad2b0254ad18207e5098e34c408a316e27c4892f1dd1f)))
(br 78
(br 138
(k 9 25 0x47c52c56cb93061bd3110f53c27e4f4aaa62524b296911f24650d632a2a38a78f12bc61c10ec1972ba89e9312724a45794f256304ad9232dc4f452cca92930656cba9032d669c55943246a39d629615e2ac598b91d62dc56932ab8145310d4a7a132988b921c17243ada638c78288b911aa39430ce29e6389585953c239492d22d451d8f1222e42335250c5b86760cad85c8a493126a5a5835d451cab0959720eb2e5472b616e8f93912b4a45d43c8414c41ecc707d5cc992460b22b53d28c06b2dca19572e634ca393d52c4a53914b5dcc086b54b2fa594c7ada23cad91f0a5b2617c5b8a125251caa91f3ac918af45c1834ac94a9e0b90f24a4c3b06a595b05750c53d3f052d0f10f2e42f0f210e2e4a48b22342dc9f28656c8faee296ab9236441645c9170789352b62e54f2869490313f48c18ea78be8ab45c3ea7219345c5b8a10fa3c81ac56b4e6543e88f26a47cab9171d61e44f8812e22bc55826d2b3c44889c9691395b47594928469484023262bea721f4b48691825d49e8790814d495)
(k 9 26 0x5c8a594f2b650c39a6a0a790f06931d2b60d6525a4e44d435a2e0a353cad8ad3c413251887aca4fca1ace48c29e2b5654bc0eb1464c4b952cb493f1022cc26d2f1061e2879396942349886928428c5bcc09a512f4b54f2d24c49cada08717234c4995b1d62947886b2c22bd351562149792b2da9d88798214a1e420c8735a8489589f8eb14a585350b72152100b2959421e5952b6184c0939136424950790ca41a069a8418621b44bd491752442b4b2af22e2ca8a31353c49909b166468594994a41686511e135650c2054da82d11a704d692132a1e5090650d2234e292936a5d45682d32a4c4489821391a4551091321ec5684d0d21649487116626c81079132205550c0a6a234425652aa4e4350d2a725e43c535312524b0894ada0732b61a46393925a5a92f2528489b0aa2289a9a20ad1024bcd11e223420c344af1562b43084c96eb28688e2154425210f21e23490a0579a22cc39903654558b534a21c5b868aa631cba9351024a820c4fa9640c6388f071206358b714626ca54f42bc26a5a8b325e1cc4391714a2bc5193204f43c528a316e31c3991e2543ac4a90927e51c948b721e184518c75cc5cc599b506a114d287916a1669a8954e45944f97216e272b990a0b927e34d871d655c3986f1815dcb783fa2e2bc2e4c70532724bcb70a32552b0a38b516f43cc706111e2b86f13e1cc184b709545cc105aad22449a94216f1f40ca1cd6532a4c44e5352425c843a121652657513908427c5508526a27c8d1020b25085792a2de559a232616a8996d21258c4f4eb0d31848783984a31c3ad4b14616a4f49096d2524ec3c8a209f8ca89921146b786886a1391132e4b48a125e6549493d1a4550a1132114810bc9220d28492a27a284852b51f))
(br 73
(k 9 32 0x6990f26a45c8713611c2b88b8ce154164d70d7294b913e2cc4a835c4aa525082126993121d7b10f2d443c5192204aca335d295bc28c25497a523b85196e09543c6992f55c21c4d44a8a54a44bd573ac28c34c5750f4a4bd8528a115a45c3b8950da20c439532ea15ceb15d584ab85c92221e5a90d2de2ba4a4aa8815654709912a132569a210a22e529e2146898948ca9a52ea2d43388313e574aaab24844a565226584868f11225785b8438579350c2948b71362043c8b310a2ae23ca50732d49907324447ca30d716e7888f9d65853d20614653c2d435d211f4988b72ae146759170810f111a3eab22bc21c519312922bc3c85aae2284910b95d41f4d105aab20d321c21cb53765e41886b1662b44297223c990af254132e79394f44a434d3f3061bc3f95b20619c878b913f29e40cd728647ca98af13d55c43d47166cd85a83ad4728c0f8310d6214ab99115934c988ac86b0d29e88fa4215a2a84c95e172688264b927a2cc578f15d42049560515)
(k 9 26 0xa596a1a410223c4a95126a5cc5596a3c4993221234f4c108310e51c2bd1713d2446b9492ae12a2b446a7252c5bd0f5642482489a95a194579611e23c84fc8792b2b52905aab6584119291ae3ac638439e20f4a08d602fa565848ba7a2c29a9a204795e68923166ba82142d4699324386088727c3c898aea1329184fb221365946b95760c21eac95a23c598ab2e422e608b51e25ac408b918e53ca58a5a561d64384d9a6256818568c12ae9f8d748413551cac8a3a065c88f0b95f4ad9972e25049e85cade1cc1144d50f3c42e4ab27e28e9c8a59594a42b4770b948c909462b244c3589e8e6204568872d47593525e294990c71d64849592f10e5585f48791e288564d345c54c9f0911f49488486384c87320c244872d45289f25245c951532cc11e164558834f4264254591294e44792b22e234429350aa194349212b423c7913e578a30d2418af2e60bc2587b11a164408909562cc4f8a315a156958959471248b92f1154c445d9313128e8788b9474a4c109510f15a52c4a93215e958c125e0992b4ab0ab27c1dca33440b510cac90e23c468910d1304528852ae2562b97333615a6385693f5bc28cd309f14623ceb1152c634d172e51f)))))))
(br 139
(br 108
(br 107
(k 7 24 0x1024b49c95d28656c5b2c63049595d2b62ac4692a15d4f53f0c14bc2044c90e434a720612f4f46588f0e21ac4385518a1f48196327c2645309f5843b8608ab10e5f44988d0ee5d8ac86525e5c82553d1721723292d0a61dc7913f53c8984187889f34c4794f0ba5d49c92d27e2564b45c98e1568984fac608f4f51b02295d1fc978ab2364a831d0f2ec4fc7711340ca5)
(br 99
(k 9 31 0x26a3494711f2acd1024a565e4a513540c4e89a8ca57417d4048da6a2eca995d1044ec479472faa084ca1a21e13e20c4696f2bc5989c90a62443c9d05521c09d4b56f1235748a94329a0ce34d574ec21e69d3b12b55c5d91b30e50d7704ec952725782f23e5c45d86b0af2726888f9662ac53b269e82a82a88f28e534b28a72ba9e92d0f2608b914f11e46ca185cb265f49e8b1a7223ea384e8a523680829cb920c5945993f33e17958d3522a5d4b693927a8788789f4ec4d44acb90b94544d13d12a6085c8d12ec55c8da06a59a9322404d699d2da434990e252c4f46084925413e5cd1f5f4255c51396943c89ea9a504ca8a0aea5842541753d2942952d17609f254579a214a878294868c14b4c0aca10a0824a8bb0aa1c4b088d10f2952908f05da3e434a1929254468d614a27c194792e5590aea0219c1a25784693a9c89716d12a598558aa166428c108f29451c968a52c25c853d3923e214ba92d27a9d8bb44c10a10a20812d2b264286b19912b24684686521a1797929c29c970af14c2bd4f10221c4ac9c90d22625c309660fe2cc4a91f2ac2bc598991c415e4a9a21854e49d90d226564a18970c21e440852a6a264a084693b19c2bcd123c4e49192b0af1c42885d2ca25c33a021562c64d4a72eccd)
(br 83
(k 8 24 0xab95b27e5a4ae941272ad9032822ec9c94729621eb982bcd2ade9185d972ac85945bd0f4f52f1932ae4e49184f9a640ca5ace1a655d8104b5714f48192327ebb88197f2e634c9f8670b252cb38b927227d350b0a6a4bd0113d2c227c2bd3550c2745993d47c6140ce9d90f1766643c8af2ee156b6a7a6689692913e4e44a456d3f15e2eca5a7a4d42ad1f17334c772362524b48d93527686809d5850f15e9d90d1e24a4a081793d2825756f23652d2b14b14b1434fc8d833a0643c6509492a3b8ad99a0bc4f82150f1723349492d2765bc179410952ec1f9390ee34c59c948c12bc4fa5610356c9f8a58cd50c4f90e0990ee4396f11e27c9588d99f25466a1a077454208870772641fd0d206304478952c44e4ac96d20256ca3991276534a585b0f61cc5bcaf13e2ae5d87747d63)
(br 87
(k 9 28 0x9a83c459334244164cd2943889d1822ba588ad8bb21e47c979390ca4ecbea9e2366692a0ee4bcab0ab304405350591b953d290512725988a9e226a4f81a5351964e8660ee5349c8328994f5650a50a51629aac20690ba1998a27e26a58d4f033584335652ea0d262a1a0b32da1f49912207727a9c9631714042490f2942cd1527650c1e5610f11324f89aa1a1391b45298a21e6085991b13d27c399631e24e8ce0d258c6685989d12a27a8d8349761e4b086627c4e55909922a3e84b48d94d27a33ada16220cac94127a1443889f0f2274551151325b4ac89a8cedc89a8dc92aca81989926a135264670d2ba84a982688b188fa721769492d14f1222ed3d27618a3383b99644c58d4304aa3647c9ca0225246d0f13f0734e4b2891a2a574b193e0bb53c9ca1a22a2864fac22764bc8989d2c6564b091f25a4e42869caca434d114307753c8f8b0a7e55c9e92f226574948f14d41743c48f94a26446c932cd9f0ab92a2de8684889511a63c5291526a2a88329a29e0c84bc5527c20dc11532365b4a094d2ca274339a22cc2345289f6345bcf1066b3e1fc4888d0fa12a5294d2ca12a628b31061621f4628b30644fac6958658830a520259859cf111e574559222ec9585296226abe82f8b34545650f2862a69d80fa5d8cb0f6124288410ca1e48d8ee2728090f25648ca193b126264cd0991964f84891308a60832a1a0da21c4f98a07d4549a8cd1825348d8553444ac5589911f2b6404659716445e5752862729f8a9b0643c4e55d22a2ce2ac8785d91e9e89693d27e8d808491a72264cd15d0bb3357d1572864f48da6a1826a4329712fa59c8792b1329485da2611e0ca8f8bb2f24f448847a0243d5925585)
(k 9 28 0xa51532ccb09151724d4b1848868a6a14c32885095294368ac8a5296254608852764f49f96627a338cd0499622524a89ea78b7a0206693f4d4126a99831729785b1832724f49f92f19c3990312f52c2543e8b92724e89f987272948488992b2314a592b0c54ed2d2cc3486891a306092408f12521028782512a2566694a10109d4ac9c94a14a3394d0a512a879151a61a5295295bc2044c89d30443c6244a4958ae0fe9f8a693a6842190d2544f42f02eaa65844e8f12521c45c89905e22895aea256b291319a24c4f51518309d25a2949e895256a790d19a44c435394d4b105352d0914d57120652c248b91624a55b0b394b19aa997d09d4e49a9991394a45f50147c47c9695b10f54c7889d2c250c585350cb2de8984a961434668589353444e5032562524b4254a523e4ac8687719a3c54f08696260a8e4b84a93d19a8d8a78b792a1cd4f1061f4b296114a4aca18d323616f254d11724550f2da1dc628850ce44cb197d19a5d86289910e47c07f0ba9fab252c4792b2e41cc4fca58f25285294b40c4b49c9651322726294110e47c8184f26a9788f89112911e5292a14a50c2953b27e47c6b05c8f25d43994122a12ea590313d4bd6f0ac8fe1722cca096d11ea584aa0659c9594723eb1819868aea43c25ea7a5a4ac3b84089218aa185c91e21a428672ec254254730ce1b44e9650d21e4c10871061dcd327c25e13b51c9a91f13b23ee1a7e0cd4f486a722745cd1304364c9713b13a44d030e64ac418aea020ce4d45291512a5d85d8aa2b2608a1ac646cab)))))
(br 148
(br 122
(k 8 22 0x9089d53c95890a3e29e338958be11f484a692625647c4288d1ae4384b8f214323c6b04aa9e8a97f12127c18e4ea7e5288d2fa2b4b29152c65a49a93f0f6534438792565784185ba3e48c9589f29c52d6709312a59cad9211ae9784284e94e2acb495922a1ac2c84386b2dc29d6309d2b425d3f1660ee5781ac97a7e4f85791b2546b93212e0a713a3c8a593f1acc713e256978ad09d59c22a638a716e4bca489748450c4f94b0aa46cc186d2b25d9720951062d2579352fe8d985057ac66352109792e4085794b2425fc571961762bc3b91e1022d24aa2a2c69f84e95a1d6538990972ccb113f12e27e5652130635cb392b17627ea394d0b752c4fcc72da0f22741e54b5245fc4ba8627e46c958d74bcf1)
(br 117
(k 8 23 0x2aa9e4f49e94e21c3287f09325424cb71652744bc5794d27aca85ba6a16e249151644e4a5a8e14b4acf115907929c29d4b035a56979150a54846706712a608368c2915296184bf87328e25c9510256c699621621dd930a7a5e29e33afa1424bc5a8f12c6304254b123e4fc5588f0a788f0662949e93f2c4b095b16a3c46084b2bc6387a29e52c53d470fe2149f96327210e868528b51dc6085888dac65783c88123c15e5889d0f63044289916a4a8bf8538b321a9c88164c32c2bcc116a1984e9212560fe9e98e4184e8a794a0f2126194b72e41784f0a72844e53d04f4841e4388332b22ac2484d10647c6588f10a2bc2b8a71dc4389508693a4c83c8a712a6093e15e27413d2f08f23e4acc9878a5e51cbf95912b25e5c8d614e32a2a92d2da2942092a04792a2c6a48af1e25843c4d3939484a12b21fcb710e07f04f254b70e612e3882dd3522a20c6d2c427cca839304bb)
(br 107
(k 8 27 0x11e08d124c12b24a8650bb45429d3f15626a568a52ca3142ecb5040976388539321ac4383f8b513e3c83c89f10e46c97897a1e59c9c97216a0bb2548113e13e4c8438ce21e3586089f1e4369394042d44f8ad14a1ec3292b0814bc5389311a264608793c42b25da1a18aa69352ba2b49c8f13022954f14f4bca388d8c127260480a7a2c6ac85db0e24c2f93f0bb14a4ac248fe176358608f216ab389f1323b82d49f87f4844a87b18226446d0128e13229478ab227e53d1525663812a314b9861126a795b25a4bd2130e27cb2816a7a1765287f12d564808908f22c64c8284bb3c4b3ada0f2454389010aa2844fd210874d49783f96a2ec2844c98a13e5289f92f08e2084c93f1ac2423f91531c1264f8ad1763b86292f27e4d4b39632724050f12f434d3)
(br 177
(k 9 29 0x1432ba6a4868595392de4357313f524b396125aac93522a18434cc50ad2ce878639e228443c9d29e56c21c87a3613a1fc8f8539152723143684115a67ca384f2de47c35843c7f27cb921a4044a81c49d284524958a710a6548a83d286644c395b3c428653cb91e232a4a9472c252414e508f22648098e1152723f8ad23e51c808c532650c3b85293e69a9614e4b41dc284a721e54ca4ace1c4628569e226ac196129e32a3c49d22a22a3f95e0ce12b52c7891b67c4554f14b23c52c7f08f12ac18a1afe23e808af2ec56cac94b352292352aca2a12ad288aaca434c114d12a2943d9152ca9c96e1b4ac8c12c256c8d84aa8e29a46d3507f07f2ed4b13929c2dcd32861321ed0d08f92abf83ba7e1764d4c193f2e65844d88322a29c8f0219761e43688f2c250c3993f16a34c3890d18c2544795a0f114b1fc2f89d1a65b90d0e223c3993f18250c810a72cc5845994b27e644538712ce34c5795943cb10528af50c654254bb53c142388a531427ca787a07a8a82ba4191528453cbb56c4d48a93f0d61e4b996714e34c4e8c29a9524a19e229e18e508d30ee2ed1f0b50b7454ae8a73041854e48a95e47c8d8a7a6a176a59731362cc608ad27e29c699432c521)
(br 172
(k 9 31 0xb78ab16623c4d86d11a0b543cb90b545447c8505c8ad204a704f90f25a1e4468a72e43692e17f2e4c512a2bcd30ae17cc09670922ac3986b09a4043e88d25a23c3282024096a8790d16607f2b42d5012bc2bc8512d1264049707f2942d434c4b90e07a8096f08213e3584914a6284094b0af15c5990d2b6538878b52549914d2ca0f2404b525a2bc0ad2544b9322e4a50b910aca83f8b945420d2131c29453ca498728623c339725d814f5bc9f9432bc9e90d07a2e4b989b2969c8a39a6176c685b8bb2d429c2552d15e8785a93f5fc34cad0918d321e9c94b4042d48794f2b65fc4788a95e3c8b32c425c2c4af13e52c2d48a9472b652c7f12d22a2d4bb2e629eb38d310f0f22969f92152453c5a8e228ea184c8a7176639e22920bb2f24a84991a2b5150127042554323e59c5fd5b16212a1e8c2b522baca8a494b40430a255492d4968ca88d4f4454b90b529243c29c65176b285a86507a53c5d8a732a102048b90d35e4a1880ab69784a915484c1)
(k 9 24 0x5284c92a2953f27447c3e8b321cad85095e6442864eb062964547f0693044e48aa4213a2bcc51af3524545352125a0f28791b18a5b4b911508127e878c12365b4b10c15fc14a60d0f51c958654c10f24d42c59918a808b78b799650cc1ace13e978bb063895272574265814f49588d97d25aa58578ca352654c10972e43223ca2a2722553f0af16d5c49c8c117145452d3f484484628ad2725940e8118254af5b425cc52ca32d6f0f22e44ac9d12b2d42dd1511e4fcb113d0529734f4a592a5a44f52d15d4accc93f0991946a4ca9820fa8a8a699927a4b48d93f15e58858972878578be98325a23d4b4bda710f14225a4a9850b509d6551b04f4fc429150a12724fc9e98a18a388790fe12a528ad04398a5a48a88d2bc3144ba4216d272455212e42e42844e93925d2f0b5095654908aea2a302809821951022746091b19552c9510e27a30495ade2142849798a1825c93522a5d8c589a89a92a4b4af15a316878632962364087927e16d2549d14d3043120f55d2d24b49f89d0572ec1794d2d42842545796e1c426c97104368b7a2a15e6285787f4845c9622a815e5da724d49587922a5244e97f28651c242a49430b151d1b18212110a4b51b18a4e4a4a5e0f221c9793e162c18568b14fc64c2748d96ea584f8b10812ecc196d15e8785894b27e2945789fa4256cb30bb31cf1))))))
(br 92
(k 9 26 0x29656ca7a962b6ac89109f35cc198a25a56d55040a5e5f42f89f27e2e95d02ed4b14b53cc55244fd430a7a963453524625a9589692f59c28481827c66d4f12e9687b1222faaa957286628b724631d130a111e204628f52c48789fa761622745d8d331635cc094b2c65b4a192b2929c87915514d13b4d49c95d1a246cb096352c4b4bb08756ca188da9e29e5bd2b09fa6a43ca793b10d4e496825cb0b6e3c4a696727229c3c4b715453c87a062066284e9ea5885683294e2ec878792ae3055905888718e4fca716e918aca9231e5bcae93f1ae59ca787918234cab89a93f31e35c3d94f2de55c639431fd1351c3146b84d54f40cb38d12762dd210a49352ba53cac9212aa4fceb2f258c478269821064e82c9a20be92e15c3986b1061ec508a72c623c528d316495a722aa10a599220e64e4ad10e1a229cbb1131026282444e9665a8b7853d491d69794726a1229f8c51cf58c574a4afe11e3153916e4f84e81fc44c9d13e1acaa9494e4608f529eb284e49d53410a3d49d20c23d351350e44ec5753516a2942dc9f4845344ea5626a4ac529632b25d98e8f858d3527212e4e4eb14e1391d6aa9791652f2d68b2a6a574b0a96296a1858d4b3d42c69a9914fc296aa8aa8b15753b16d2aaac82055918e304304791a25752314715552cb6a3611f31e21cbb99311e5654b1574d4ad94328e2969d93f16f46d491ae29e0be31e46a7e2dc50869aee65458d352ba2fab684085aab25b44789b2c64e44f89f9ea1421e8ad1a22c54313f10231c819572ba5dcb6ade29e9d8aa8aca724d51f04311a5544edc5176a489a8d70b74ec4b95524650d5b48515)
(br 76
(br 128
(k 8 28 0x5bc8193b02ad152bc9794729a524a191f56411a478a793a29423c955bc4bd0328624caf10e13a538b796e2262ac7f4e41621dcaf1392aca79472864acabac614e1564bcaf3045654b0ab09f2742de8a9a240c970c6a56554aca1e25e44c53d034d429cb78ab16e58c1acb7a1e255730a493a2ac8112b16a2764e49d08f13a4ad0f2c6a98958899554ec9a95934c53ca59350328951822bcba95547c5654f44c1a5412a650c53d3d31a13a2d4bb9ab0e647c4a95529e2bca690322a304a09432c65d52315914a53852d634acc714b162314438952b214b4bc5986b10e2544d8c12d49596315531c91a1a0b548c4a897296174a4852d2b2b651d630af4bd1b0b1a724bcd7)
(br 138
(k 8 26 0xab316a49771d60f543c9d0ab6a4274c74ac479812fe31c4f99315a5ec47aa651c759812d2cc8d3a9e56c4f5431755e43d4488cd14e58cb2a7e30a16e27ed48eb19ae098b0cd6645597956448c5d55313a52c9ea760af15323c1fcc748c31d3b1592ac335ad1a660ca58699d65e45656313b274a7a721221fc27c970af2b4bf8cd15358ca398b256153524b1aae12e274bc94b16a9c8668b72d24ac9d8733164083f85892e5584b89d34c1592bc328732aa27ca58934e46994713a4aceb04e8fe27a418a115a4ac2bc8731d1f05704611f14e50ccd1a618e958c52f29c89c8c7a56a5891aea2724e8acab6be8e29e229e5544a9572c6594594a7a925a4a58f127e2b51b19927a564b49391226b4a4a822c63ac40c3f90f16e60ca58d362c55cc70913c43c54f2364f535)
(k 9 23 0x6b94b4b4b196f21e3d42d49aa9e2961629aa7e29ea1858a762ce12a588b52ca9c8638cca364e48696d33456d5910d25a2fe8185889d5546394329e67c9c8b548c25d1315b2aa46c5296d13551cab8ccb1a3344bc54c4bcb120624442977302bc8c743c2046695513a34ca193f2ee2446394e29ea58a39794b4534d70b28f55bcc3981053aca969571a654c5aab225a9d84fcc72de06b294d48d10da4e8689262c45aa729e8aba7a6692f2862c45a89d13e5a41627aa6a554a0853a5a28e6b93b0f153ca59392c69589584ed6f256254639471564d466a7a256a582ce7a84bd0f30a5c56d26a9ea360c746cd72d227a9f881ac628e9c89e95325e4349f9631ac4f55b13f5654905a8d72044ac9d2b64fca79132b21ae558aca1a2962ca56c1da364fc3290d13a4b52f0a789127c5888730a26cc09590ee2544b8b30913357912d2929d84e8b748c1ac898d310e2c42e8a50a740cbe95930a1dc6689521a9c98a28e0d355c4e93d1ea53d2b2462929d8a5ab22e62ad3504baae23c9117129a4ac9e93e14e2ae7589598e48d6315318e274be8912ca44cac8b524653cd395e29a23cb18328f55fc2ad3508f4f45249eaaa2aaab94719a9f8ac957326568598b515609514e5541fccd1429e935012ac61662ad1316352c20d59089aae5a86996e1ed6504127e2949d8a12c63098e15758c6985325e2d4eb16f05ba7a2749593b0f6638ab2bc27421c531d652c4a8214a70ca0fe4a95513a2ca9a93b296638578d30a6274274650ac4f44e96a226bc8558951ec44c4a8771845706893a358599260ca2ca3484e94e1841687d1220834fc4889d294aa866a6a2ac8f16f2c4274c54e51f)))
(br 60
(br 128
(k 8 20 0x19a4a95e654b28a516a2da29247a1e2924e8d318f2ea554ad95713a54d15023d392ea594268815bca5a9a51ca18169534cd54cb18a72ba13a9c8af4ac43c21e9799a11e578b7b165d46b9151a62de9d94f2ba52d3d09f11e53c538af27a27503047a722b29d88129e294a39532f29194d15e21c5b8ad13a654baa56564aa9470a14e45a8c112b4f43198e1635240c743c4089d524a522a53c524511a6654aa9911ae5dc58d6946c4ec2caa48914ad611bd14b31d35)
(k 9 29 0xa489f2f24fc31c58c75a3623c4e8f129e9a85e4b152c16aa795b1e24ad2d22648c1344b4b122650ca495356444c52d354e42942b4b110a1664e858aaa1ea8784b8a71422dd6f09d0913ac8794f1eaa481223493a4a8a73ac699652ba2dc5795516a53c4b8852261dc4d8ad0aa3d49f020d53166589554e46b8aa982095244274a50a54d423d5331224c9c8392ca1147a8ca0f529c6b8c119a1fc2288d19913a9c98e0914acad88f19a53c9d92f26a4083d49aa1e2aa0b13d50f08a5c44a92b13e2b49d27231c409a22c214a23c48c7a95b2c24b5530d155448c570da2d4b10ca52463ab29e84b81624baa69586988f13a578d10af69c2745884d34e488ad0608a5524509690931cc4793e2e25fc50963256244a68a989152599057aa62845b85689127430854d4d27a588479d6c584793d0cd5243b92b29c27a5395916a3345b8d1068a563f8ad31c1422949f08f3444e87a9551425685296212a294910c767d790a14d41a2aa88514a4d45a8b14e51f12112110f4f4c11534ac918a99a221e2444093a14e2dab294213a524959e211e274789bf14252c87a8e1791e29092b50c33458c54d1f0baa492b15a284918a49e29d8b0a6a29e2565b4a793f30ea485aa8e14ea58d72aa8d8509612b266c9aad20909e2584c98cd16eac847d592b42448f1a22748d87aa562845853521e5884e89d94715554cb116f5645389516a0ba488651791a45085bcd128635cacaca234119354e515))
(br 52
(br 180
(k 9 26 0xd1057a6a12e979421425b857a4210a4084d0b1a6a4b47a8978b725aaa9620af4bc4793a15e5389a9491ea242a79ae12e294538fe1ea31eb18cd29227c6b96d2de162a793f1351a63346388113a434758f129cac89a96729e564a48871e23353b1491e2274a79755945d46684d89d14e3f93b13e9584fa261629ca8e05097f2aa9797623c698ad9e20332c47f09717c9f878a1e282538789ae2bc4f9262424ec9598213a03323caf097142558508d313a16aa6aa60955bca70653042741b4a127c534d109096228468902153535990bb1a61949d88127e304498a7065275490a10af3453509526a1764e92b1791c43f86510a134408b53425657d05d9422bc528850f620c608418fe15a5395931d1f15535a654be94116113e9a89a9412722c5215245552ca395729e2d4b796523e2b4aa9610c2a566b4b10b8a7690858d21276a08878bb28ed389593513e29e638ab4e5a909d942162959e22822c29a955204484a0875a6ac085d9432de2d4bf97121e594ae96128e46ca48aaa567a8558398ab206162b790f0fe578558fa5cc2eca9aea1423384798e08f58c811a66682c69094234c5a9ae1e2aca2a14a4bc389952ca14b4ad4d1634544d8ad1152c429a294a15d46544e5152742c4d314d584524a6aba25e4354110f22a534d10c4a9e60cb39612ba5346991546c46cd710d272ac89caaa0959a2a089b14e5349c8d312e274528ca30501)
(br 156
(k 9 25 0x808bb0fe24c3394a21e668a387221e308a9a0610d4d49d09527aaa85d96a0a516a3b8591064fd3d12217c879630922d4950da2746154726a2aa1a658d35434b109d1554041c93e0ee404559355942c610d3534e35cac98712e34c3b95321a4acc2afa12f25a5549e90f2fa4885d2ca202538ab16e6283b953162242578b1a5619c6982452112a4e89093e2962b53545440415e909872c6524cc9432fa27a95a2a13e1cc2493f29422a3baca19a4053525a1564d5471a60a5838a024aafa2aca991327a5949d17d08f22ac285ba6a29c95913095121454ab06c54d3064bcc49712ce5746bade44ca9a7a14f1cc9d9132c61c4249012945512113a2e2be96a0a992a439030ee6289a89730a31475a1a508869c1136674b694922650caa8712567884fceb16259c9d92b3320fc3d92f2ae52c3f89716e2aa27e558a70ca15632e29c5b9424a8c52bc2ec9f09f2d42bc4f8389422de4b8a50fe4e8d347c121284bb1014545949d2aa114284b513d29c3287b10a1e2529812b21fcc7)
(br 172
(k 8 21 0x953345d84795e2dc9696516a3144058526c912ba50c878922b4cc8590c60a74b4812c429c2ca96b525548a9e20910aaa7a9690215a1c49d8a5296b8896b5a2e2808b2b0ab0851d3f04298a96a1a11a4544091316a334c129207712a19462c4190215614a4094e9e8baa021654044915b2cabe84098a1494fc969572ba5c4878713c44b50d4bc21eaa9651263d49789e91a2546086521a302809a21621550fa5f42c8b5163204209822b45889fac21566b855a768a8a51533441628a9e29082056f1562bc5684093e0442b4479a227a334b1976276334698712f23145792227e54c38965276314408588822aaa489fa8e2ec490c12ca2e28a9752965fcb1848a92344698c5194176bc9155f41a2a49154051f0ad0d120229d1f22a2549688a8b72764b4a18d70d62144a8bb4845a8a50c13c4c7)
(k 9 27 0xb29832b63ac6388506b294214479762022548728e18e8f85d1672d42953d19d454ae84e8f15b44bd990cb12e3149a9151566693f14f27e47c4f51514f55c5bc97a765744bc9aa1e13559d6303291e2144044f94a2ed4b1031740ee25e328f129c958bb1021748694f33427c2143d98a5a81fd1505792a4fd3d0af40446d7904799a53c4f8b512a26d2f10e4b8958478c52ec6990135c911a10aa93a8a93d19a90886897833a56758b713625e19cd712b25e43cab9432bc584869a60bb202979472b650cb089b08f35cae94b46c7893f0759764bd2112121e534b297930647c479672b651c4853f58c52c8a91b2ae176669672c24bc9ea6a18a4f49586313613a31457a5e17635d2106297623c9f94a1ae25e4892124c2449790d15e275010d70af2748704a90f236308512ba2bcb799913e4bc234a6a4225e7883094a5b823cbb16a58ca392b2ca1768a90d26a31c9f87b10e0ce498c53354f12f15d404296baa3e4fc9a84684926a8a8f111f4853b28447c4fc2eccd11f4f458d2b08d2746b8c71e28a89088a081334650cd46c404538d74bc504101244554bd553042544ac9a94d049454cc8b1a42242ed84a91a4f4455651a9554334eb10a5d850515304202334c723e19aa996125ebb83054f2964849310f22a4853b141092664979652020bb254615b419a80ae64fc3047f34427a9593b04258c9098508a2742c95d29a554be9824095b0fa1ac9a88502e982a38bb11a136204638ab0fe2344f93f3442745d96a294f5))))
(br 44
(k 9 28 0x1822dc244af21e1555049e9762ea6684bc909432c45548789e95e27c6b8e651c32845483204a082c4af1d691890847a1e5f423ccd123204bb0491a6304b196510ac8aa627a1223294e24212e504aa94345497965322334f11411e22aa9098a15e43c598ad1ae5f44f8f118a38823d3d12f2bcbe8c51a647d0114727a3c4cc90f2420912c4668650ce32c6b90f32655cbe8c54fca1a9a2462baa38c54341822047f08529c358a519a638594c51652560bb47c868f127ea7824c5d26a1dd150c75cc214408d72765b44a8930d748429cc72ea4549aa7a908f10d624c438d716e47c6989f15e254368510c2434c52845b47f051c8a93d2056d27451d590fa12a2b662862a7a16f27d1508f1744b8479ae21a1743b94e13a408beab227e43c46ca733411b2429e94e0f66288193a27a5d93521a174a52441222945b85d53c245631ae34c5347d2b20979228d8551a6454b291f16e2bccd13d25e25e4897d18acc88da1a1420bb204a513a2bcaaad223629e29e8da5e5d44ad630a547c8685292e35c698c209d2aa97ae60cd4acc70a7a1a9aa023d46a4ac9210aa24c6a49d2ca1767a84ac9096311e4ec4e9668a88a95e12a4f48a94e12a5087a91514e66982a482bc878a72443e8cd0da5944f8850b105891e28428a2a24ca390154c244671a6051254809a528e0b42544287d454d493a2a63086651511413a4a9150da10e228aa10e27cc70ca2aa1225557d15a25463953046468588e215e02bc4b96229d6f6148789323c4e88096634c23c671ae0b12bc5da0651c2ec8087331ca51ad4d46285289595e58c468850b1922335352aa144256579352e6588c71d634c9fa1a29e2b4b285998a554f14e421e2bc8f2fa27c638931824043290d1591211f42a811a58aaa15a2751529a372ac84e8ce30a32ade4342bd3509d22abe84e84e91a2bc4b89f31c2b4cd0ba9c84e94246cd1)
(br 156
(k 9 24 0x23c6719a25c878a99a64fc968af05391e27c2946727e34c968af244244a98a52d4202508e20af14a1ecb28912843898a14a284368952564e84f9a212a30a404af21a15e5a99910d1d6574a79973069a84794e5943451514a54c2bcc509aa1aa384e88f2dc23d0f2c4226274a114e4043287f302564c702a8972c40c88d14e4341c4cd0b3294628850fa194be8c7114032a024a95e34c7584e8a996f11a4795d2ec4545d9852ac868c2a8e31c4343899a19ab286696a564528a20a15cc1dcb129e26c388512567884685d0c258858922478711532d40fe48afa21423c510cd2b25d847aca142122588bb16a8f86684a96aa384f94e16322a554b28b523d0126a3142568f92b28e5d9422426287f16a2b42bcd112a8088315a51c5a89116640ca19622aa55c6890315a5cca3a261132c4970cd54c1624a96515a2d4428c50ba29d5908f35c3444851527a2d4234cd25a4fc3f8a25588096927e3ac699a52b22345cc9125618ac28510512d46895510a8684a8610fa11e568ca3064ec5b51f11a1151443892251c53855a7a54c868c5274334508d327e4b419c8526a12a388a716a274ac98e11518a15ea987116a10d5bc9510d5b420c8793a2b4b10ca5f44f8c710a228a389a962194958513c439)
(k 9 33 0x9a85348d04699a9a8d4a4211a3097622a7589aa7621c4a9d63b94b2425096125e5dc6388f21a26ca704394f27e4bc23501285650539422b8255155541764aab222a4046393b1ac1dc53d411594bca189b1ae4aca383ea9a5f4254cd1d65947f04aca74556d0ac92a134308ca0a11845596a153254f505d21411e46ca71a63044294f04392a5d90d0cd4d43049f15e0c627c391151dc40c6b0ac92a1352cccd15e3f84a9155542365d9031663049f8af2d49102699a594aa86b0fa284368c72da3d431cb50b44545384ed15284979e20913425947890318e3094a04f2344387d2da3d44a8c10d64e8668489472ca528850722d4335010fa62820643c5591b05a978d70da184509632da574a3941404ad94d27e2029d82446086d0ca2350110a4e848a425942449d96d256595150871222cc4e8a7848a561829d82327c284b70a131c1686147c22a5088aa020b45a94d13a594628fa0952eca511518a788979ea288de8951ea12a4547a8c11743d57d19a2029a82d3441828f85952f2ecb0897a3643422a6082d2ca8084fc4a93b1ea608b30ce15c3590d334454a716a3c49a8c514a228628b98d729e18a8d92b4bca38a5a6a09a5951f020a6a2444296d2747a8538bb3042ec51c9d3445044ac555410cd47c9d982584b28b5095274628f112b28453d1b0cd4d51512f276274a69650c55b48a91f0bb18eb18de8914d459cd313535c55d5940481)))))))))
(br 135
(br 129
(br 149
(k 8 26 0x539a51661fca5853871264b18a5850962594b193a2546693d02769e93a2c42c569296538b90a253d61053ac2162194aa8b52e258cb92964f487053b06b389e93e0a58b12e5152ca524b48d9316bb852a7a27c4a8a32929d9692ba61c389632aa1fc29c51ad652cb28cd29e5dcb3ade1822ec9e9ae292132a891527a5785bcd93361b29d9650b7b4e27c5196725a4e4a583f4f428c8709d2ea58c3896707e21d6b0b28a2306a68b327a13669cb5ac625c59cc18970fc668c18a321ccda022a24f42e5752ecc70d904cb2e55c528b52e4b49a72624049e83f13b27e3185110121cbb8af2ca59c66a5e2ae4f44f563163364c28b1a6a1fc29cb116f27e574ab9693345254f1552ec55cb38d71822b44c8a70f258c2bcb119ab58b514a5dcf1)
(br 152
(k 9 33 0x2653d06358426d4910e1323645ec952922ec9c9a213a2943693514632a8e5f42f64798910e6b458cb792d1625ecae89535a6249cb0652c2e2b796930e9d8b1a7a306bea9e5fc04c8b50912654f15cb98a506e0c633ade25c9c94923d4710e2c69f8b32facc98f2d62de25c9f99116f5645259927a264be89d204c587302c26595918c1b48110e5244ca8e4e44d97f0ca1cc60c3185694b274b596110a21c9db4e13a40447afa27a52d8b29c34614a274a71552d428e4795516a3f8d136eb788712e978194d928e2de4c85107ecb85849d5dc34421c40959176274b78b5584bc8950d9144276478b2534a493909d0c125423c812645346889d27e4d45988766429a2745857117552c5bcd33360fcc58b327e58c8f31e1ccb58fe1762d49755c2b23c85d4204272aa294b495912a17c65a8e132c784ea5e1325684993629eb5850ac2132cbade14a6c89789b15a53d7d0e60872c24eaee2c24b93e16233214b585b70971761fc33afa10e55da113b0aca48c1b168a88a89dafa6642c535316294d925e292b78288b55c4214145155e421c62c43a2a5bca497329c182ac8d3272274bc94925a1461b57515a162689710b14d4978b514a4c97227213a5649dac25784ed151614f4808bb1152ea294a68990c64046ca9e0ae4ec9535c5242963d86b11e13c630688f228840949454344645832722e4a306305a6684092a2d6554969690b5a8e5391514728c6693228e07b51ca516a08f51c5a98b2fa809353265fcaa96b31eb186c87e13a28e61cb5a0262ce38d721c15aa594d2d628eb98a49a2574b0851cd9564968a3ac6bb83c96318227a2149a831a2a294b182b90e2de4a961274524cd14d4b4ac82556f13e21c21cb93654f19519522a6c85194e2b453c5394b2c66253d04a8433645a8ad5f44545104ea9e65d470b558496a7610a4f44e9492ecc7)
(k 8 23 0x2de80a924789d2ba65c398bb2e659c628f1162364568a989d84b8f234cb696755cb78788ce2765b44394e2de4e8d78f15449fa7a2b24ed7d173162364b90b91532c45d979306314809492da2ae4ea722924057703653d13d5e4ca9710ce28c5386c98e276bf8b88995ccb4831d3b5244f4a789f14631c4e83ca92b08639ae29630a589572fe5cc569792c258cb9454aaa6a53407f69cce9670ce534b58cb1462054731213d51d5926a4e4c59991010c11012d48f1465445e44a93b31221c9d09931c5d8a389d4e4274c553c4ec4d5015844f53f0a7a8e314b90a9965092194bc8b92ea2bcbf9772a259d594bd2d)))
(br 99
(br 108
(k 9 27 0x3294e4b40fc418e659c3697713e4c83c95e5745d49728e1021e4092543c45508f1023584c9a21e25c96506b9320655644b95127e1e428a3e1ac4685530a5844d4b92ca26ca391b21c2024a82e9a2574b086728e50c4686b9724ad150871474c429c952864e49591b21411a4d4c19a2214529761022345c86b12e594c11392742cc4a8b927e51c609392ca27e3591513129c8093514f30654d2b05146c5bc9591b50c28e4d94f23e2cc2a89d21c2e4bb52c2045c49593b1314d41ccaf15945460c60cb321c42447cb354c4ecd726427e4c9472ba614aa84d0da454a98550de344438d209529c9d099099254d198f0de0fc3191530a3444393f2f623cae9532140e22e89523410a254a726c11a19c2e94e3446b13b26a4a44788511a18c358d10952741f88732614ca993e0af3264aaee05a0ce4c94d09d18c25c6f07e0bc2982993e0990cea393607a5785396605d2648f0ba91e2546b02547b264d386b11a46c47a52528479769e8538a505394a1324aa62144254871351c4b283c85391a19ca99770e22bd2b10214e4e4988510c61c4a78872ca428318512b225c408bca7e8a84a88f3440c6538710f221495897135264a79531021448319d12a1949a9150790a52548aae21c443936136294bb0670e2454288852cccd)
(br 128
(k 8 24 0x4a4252a494a12a1026645d5492952b22a05d254872ba5442deb1b2a2924a56d2aa26aa1810ed284cb62664295bd2ba1322563cb2a2c6a98b1ada305294f56f34a654b589710e4d4ae97b2aa534a18a72a25a4609750d66b85a83492e54c3583d06b1cc528bb4b43445e434887265810508ad16a53d2b0a26688f88aa564d4aa8b514f294c79530b56053909489751cba9552a2454a19492961769cab226a3065d55d099454255492722c64545a57552cac84a98213aaa84c9350792049c9592d44d4a595915aa38cd0a49325349a8ca2ea4d4409892d223c14ea5a921acac8cd29531)
(k 9 25 0x9486709ab664aca327210c358ca96108f1494549c9461461e52912eb88358d217b23e14b47c339356542186b07625db121c5254712b0a623c42b3608752ca4a860671a250cb7b06c392d05c89b32e25cb789f1a44a547286b389c815cb6a62424b78852644244c9462624a43c96d16a5244e50928415c08160ca121c6905b91a11ab88b51024d43291508a358b88811a2968a54f44a42894b28629ab78a1a765f4229152548f95d29259c8d85249ca8e9a84125a0ce9589ab1e0673d56b11f06946c9693160c4542c94611e9480d85d214a12b211a1e44d80d90a2963d8789024b4ac89d294568a583d8830e6204294791430d242a7a5ac2149b0a52b41e575135292aa83c83c94a204428ca1360d256866a8e27c4ea2a2e215e8a9464c85651f034a969485d25a59c958a385a4d48d94312928e51899069454b904ca561429d93f0a55ac4f5510d62b45c85ca2a6b816c11e1388ab1e569470962142e86b9420e617c4290927c9913a4a94e05917252423c13a9620d7110a11b2145307a27a6b8428d22364aca495326a124b4850ade1a49e90227a968c184e8a24389494b11a3d49519a0a24f4318348a525a5caea2a24b55912913d47c9894325a4acb895910e84812a2899508a5a44093a2e4349591474b425ac18a3a3e23eb8a1210e3d53517127a8d9a206b5442b4a32b2789760a3132408ad0a21a43789709917450853835a3e4189e96a14e4a84085123c15a8f9831e42744b8f12965bca985151c60cc0a362de27a254a707a968454a49a527a5943689711e2649d4a42e450d15234c1)))
(br 104
(k 9 24 0x584a30bb1365b85ba022cc6c84e88a9421142dc3492a1744243f9530f261c508b323425cd907f11b25c4a83c9463043383ca2a42428c8d9760f24e85d88f3642844ea72c18c602893ab79612961948091f1064d46c88096e25c9f0e611b2c45989b14219c168ad0a31621449d59c46c2544784a92e16e509155c46c85d16227c3f0d91422cd5706710913a4a95e2625c84515c9a8f52fa1628d8670ca2042d86d0e6304508b31462142d6564b28652022749e88f0322b8331535f45995e0fe20c4089d09f28c4d8a11662c56707f05793a13434962204b68be9b2142a995925c1ac9a83f9ea194428812dc27425d151a62142744d51528cac92f25a5c93209727427a5191f51c308a10952c428c508ad0d62c4254a586b25e4b53f23c162b786e28e8089a86b30e27c2192b25e47d530519621a6a996e13a51c328852de405611570992745b95e9d84042c447a2a52cac93b1014b44b4d95844553925e19a3645b46c9765242ed0109d27c2bc5da2a16c2bd2b12d5dc4b85d89f2041ac650a795e3f840acea9831ea989793a234bb13213a58897b321625086527628d470d90ac9621b24e92d212195614c42ae2c4468a32ec54c8f2ce39815a6bd5713f1745894b16351cb393b26aa99310514e51f0a3ad25242bc3d4bb10a25c9598f54c848990d61fc329392dc22a2988a8fe1a4b896d14b5245253930a22aaa8a590a564698bb1854bc25c650854b428d2b1ea13a13e5190915a1445da3e13a10a6c8d3162b38b72e487)
(br 89
(br 83
(k 7 20 0x4ad6327e6c9752b2554a4894a6a2442c69d95e33425697959276a58c589955c46d7d31e12f4aca68992b25c85451b3d42ca4d4be8c51024b52f12a46c52c9fa7a4e92f5ccbe9632da27c9a95910e5248d8cd1ea5348f85cb1e66ca5ace0b74aca59592363349f9495844acf1)
(k 9 32 0x1e29a9290de4b48f31e11e2146295d2dc14b5c44aa6a314968c125c2dda712959c54c9d96d0ce4c52f0a790959c9d96331607c299874ac524ae8f119a3149699d5dd7b01e26c6099b08711c23cabb06254218a4a5e5cc9d8b111552c60c27419cd955c668b111a2786ad7713b55cb986e276cb85b09791b0394c59717317c23801afe60c4f5530472a65fc97b0a1975c43c97f16260ca5ac206ca624a496a7e1bcb99a733a60ca98cd162a791512f2922c49a8f129e26a8a91b55c454c10a4aee7a92e033b4ea59612ae3c4c389500614c0f84f0f61ab10e3c43d9bf2023346c92f0debb89530e11d1b4ac1e49f1010da1e4585152522e4328f112f4d44284c8808c54bc468810f52c44ec288992724a484aa618a4a93a5b926021c28b7e4d55355ca789892b60c4f82c49d0b13047896e11e2e478b560975359714b14f4d42dca494b3165b4db90954c288a58e258c5299b4a425e4b8af32eb38c18a589f19a3c4aba5658ccd88f2365246716730e2bccd98f06e55c288a990e9f80f26096e252789092ba4046c8912924fc6ad6713e318fe013d4f54c9490931e9f8bb8ca2eecd96d2b21fcb18ad16e2121222642aea697125c4f88f0c12dd530b74a469d59099236c78a993a6c42a65c49734e4a4b1b369e833e9faee6dcb19a75cc2e64ba621b212ea99011625cc3f8b94d49c8ab8f52b24fd4b02d82daa65b88f10e13c2195d26a4fc21c7315e9d846d3f2e65f4668b92b252cb19570fecb866b0e132284568b11022e44f45888730a404ae95925c4a54931e4d47a94b2e64e567021c31a7a062424b496e4ed532622c694848aba0f25c8ab8b959c55d4b0af4e58309316e2a64b8730af3145882899a29e6c85ba760e60c62189127421c58972306d389f4ad1f))
(br 79
(br 149
(k 8 19 0x24c2dd2916520247c6c97158c629092da15c5da5209d2dc8f95d5bca7aee66c1724bc4a9012525b94310e9d8bbac20974bcf118f2a29793a2ec52d091315d44a8f50ba5847894d10e58ca7051b2e4bc2e4788bb29a539630a22ee4389fa525856b13b13b5dc4c414e6caba9494d1222eeb08539ea14e788bb92f21d3d11f2ea52c424970be53ca199f25ea98b18cb8b94bc5cca694e15d2e575097a52c885389d93a58cd79091635dc7a94f0e2b78b5ac20be24cb194f54c4bcf161c0b521c4ead612e5189b0d650c2dea8a5e5846994b2e607325d530d958c4bdab14e3d567)
(k 9 31 0xc129c569770a709311e274ba8ac94e13a1fd7d0a393a5185d455310a72eeb284eaa2212b381325396726cd914b29e6285cc9730e59c3585ca8e58c1fcad0ad29cc28519ea8f852c8488712e0a66c8a52ba285292ea4a8bb97b2c209351cb0a962b224d9331e50c8aa7a1755dcb08930fe6dc565a727661ca194b54c0f2329591474549d89713d29c279e228e2525249b15a316aa8cba9e50c2dc53857531724c79433664ec585154f42b49e9462ee52c584a594d1155d45c94351c52c9713d0651e44b8d317629c5851514666cc78949725b8a5ad6b885c8991e2948a10a3264c590117636469955129584a19530bea38a3b3e1e22846c87f18c28c3f06725c11e518d91a61462b87312e2bc53c7f21c4c4264f1174531692ca1e24f45c961455910585152a624c2d55d2865445d93f1469e8bab02115274651156441a4ad14a1f4364568993224a531172c385a8d917629c4e99122a50c26c7d1225f454d7514624c9514f13f2a232caea7a27a9d9311635f45d4a31722b51f05196b2022846ca5212932d3d13654ca1ace23e7aa6a28626a2d651da716ea5853a925742d68f8c51365b4aa901122364a198f59c5b4f127a5bc4f5534e451c564695474a49a8a393d28cba85387f1cc4d46c9726045d96f4b41363644b9850c59365396513113b4a49d1594f53f1593c44c4ad1472d6664d38972ba5f49d87d2f67a8acaa627e499011765bd2f))
(br 154
(k 8 24 0x2ec4c86f15e15a29e55c16ac2ac6a989b1ea438a38fe4b4518a9a5e4ac808872742c92f27a2bc284b4976194468a507e2643c8cd1465b967058d571772028f92d21c54cf525e10eb386310265c7304096e9883345a51f17626c219790fe59d5332a2eec099926251c7a92e0c632c7a94e2d214a6c9ae13f52ca893d2a612b1fc9f8a51b227abd87358c08695a9e13a54cb58af64418c9e94e2c652c32d4729e518b1ace29e4eca89ae4b529052d294c426294a7a54435c539b251c15e5889d0cd29c29c730b70fc6bac607329c4994716e1fc3089b27e28ca59321a3264264b13d51b)
(k 9 26 0xb50b12021c43c885182948cd1b259c2d5572de29e1bcb192d2123043c93a4ec32a4088d28c30294880a625bc848911822c44685288116228c451315f4205551a513a21ca697d2a69d8f525c0622c46c88514224c51a52244a714b1749793a28c9681a4b10a7a525096e3043c89121236425c5188e2fa9c8be92959c5345194e06b534d70a329416e5888a09235c5391a1ea4a49d82952935c2c47f183252a786bac6a98438ba3181c4970de28c3f8850d708129c8707e12e5284509d3644684b8ba16a274b11cc58c1cca502794e6c95309b63cbe8518e255c7a8ad0b72d4438cd1064c84bc9ea52454a884f4730711774ec5741d2ce948831ea589490c51065445321207e2e8a710a2b427e455292644a47909928c4a4d9182244af0a71290932d4990fe0fe48829c452c66c89d19404721220cb7204534295630d715c6097b2d64bc228714a42f84e8de1425782bca5a52244baa9e1746147aa7259c4a4c09152963345d89121c5119113a10ea48b8a0210eb48a498a5549682850916b654a7aa20f5212b89822923c86694b1574f54d1552c42743883f83f534d90d70d71fc498ad18236447cb792f2a25381d9623b628d01264574574b50af58c11d0929e32a35c6c94f6442844c8d71b2398a48b4a96574a894e30624d7b4a51b)))))))
(br 107
(br 151
(k 9 28 0x10e0ee5088f1824a4bb27e08a538a9ab63d42d8628d3053d512e44d4ad0d215621240935172508a504a902949392ec574be84d0c21ac2293b27e4e49697526a1743b8a50d2424b50318812ecc10d33c5212ca1763d462a7a12e28c788ad14e4ec314d327e294b294726a4f44c9262de1468d88714a5f42d9b21b24a44989716a252629b710e23c3159312909915a564c59132767897b2a6134d584a5472d434c930b618a21cb905bc8f1e21748993b16a54cd3304172b78b7a72518329291ac2565c8a727a4a44389b3642645ec4ac27946629ab136194568a112229cab4fc4fd3527c2364d85309917d244c51722364c4a993b4ac564b511b13163c9d9532b6564ae8c10655e43049b10e10a2d873364244948a99b2304d313b097314429730c25dc9d931292554488a510654d3f0d64c8812425744fcc11e22365a8b70b63b8a489953c30451cb92b62566c94f13610e4e4490812dcc9817d732ac305292ed0d051ca08bb17509b5a54946c6c939434ab89f0f254501)
(br 159
(k 9 28 0x2523044a8949461493225cc869352aa242ad9614ec528a10c267c31c9a9215d44a49085d0e65548689f59c51cbaaf225ab2890915544a194e07a94d28cb183990e53851b9e6443384aa2a14ca184b8f10a3455210a755d2b0439092b2a38fe18214a4a45198f0f140cb088715625656852a4218e4a40b942539932a21e25651526a1494acb54f4141264848639ea4c432d2910629a90839aa227a8a94e53c86a3654c8982552b05450d4ec276b397733e58ca3a5625627909095284a309520421c28d0d34c256509930be544ac94f2c22453d05d45413c8a9472522942f9912122aca98d346c2765ca2614a43446c5d2a611427c6987f0d624c4a89b1564f42e8a70b232c248a52052109f165434359130e61fc4351b12d27a819e262851a765dca788f1064c4788a38a544c25498aea226c985912b574c70c5946868558da25a22652a6a1464084a86d244106b394d4a48a84a49910231d1b10d2121a4488a52266284a8c721c13b29a4aa1a4a495963095574b2853a2a54cc103298e4ac8a893113294b909d82fa7a958f12724549a85190e1fc94858d3b1364f4c99431965dc4eca7ad65e484ace54c9f19512d714255852ea13c7895d262226528aa90a5943151527a1fd590b90b94ec628f11022629e9672a631e8d83290e2629a84357513146ca89672724ac46c711e254c9911b27a4e49a85d52b4354d40cd9)
(br 163
(k 9 25 0x9d86c9290b914a4a54f0ab08528c0aca727c4a48f05f1424d4a496316a4a4ac9394c43644ad754542e48731c06398217c539b21b24794618e3097b14a2d50d09f1ac28cc50a34044982ce228633063d4c78b75bc4f8fe17561cb19392a64a40e24f946204b3837a862dc949571293d52b2a65349cade2e4c184d53d23c525591394c4bf9a62622ea2524aa9e3048486f1a655c5597608f28ca08c706c8994ac809291422aca688f18e18ebf9492824a859ca0a1a4545d9530de4a4434264488ab1429592a5259f03fa563c817c6ca569e8868429b22ecb796310254c378c72ba18aa48790954544ad43153302808ae96f4a44ad4109523c5553d53c27a21a5d87f2aa50c968a723c949674d51b0868d92ec4b931272898534ca9a753c9a87910d12d5bc789614ec2ce21d2d0f217c7f2e62b4a084a89d946c1878a7214246cb3836413c9953ca69772924c49d846836a764f8a494267c2ea1fd8f454538b78be5186f18321caba5625abf84d92d2aa2e44c54f2c23c4a88c55645349d92d2f2564a98a7a6a1794b4a695923c2b29d89695b6a46597b26a664d08a12f254ca7a624e53d0bb10e4e44994113e3148082f89f18a4e58f44d03)
(k 9 31 0x14d46c5c98327627627a909091b2409431512ac4a89925a4e41fc5689b14e4545586ca766384845a8908ba9d97b0ee0d94ec558994e42265daa61b2454b89652fa2dca89772862044c4c714e8d815a5d91b31d2d02ed3d2a245480a36a491e1151bc9e8558bb25454c994ac15644c9e90132a1fc819835bc1f9652822dc43853a8630627a4797146cacb3e06d4ec4ecc72ca4e4b39431011b22ac5699b14e4ed2d1312048a94918abf8292c784ca7a27aa18930d6479674d411e4a94d2ca0a889e1e449b0627cc8a0667cbd8f516e9599300e26c89e2dd2b1765dc4fade23cac94605c8a10f22645bb065a4bb9932ce5655121c4b495a62262ad9790d94f42549d89d89daea1e43796528223cac93d0b91b29aa068a85d93d02e4934ed1548412a2945d89f0de1fcc72a64b4c987927a3143989312d25c90a521150de2b4508b52ca2dc90843495315831292425d89f04f31c9686caa6b189d8639b21fc5daae2ba55cb09512ce4a48aa0216727a9d895a5254c4ad352b24843651518a24c5446092d2ec146958f258d430a502dea4aa640cab9512aa9092d31e504489691725d89912d40498840d010914f42652d2ca5445caea18e3c8baa2a27a6c88a929322958969314342ec27a5d98e3645b9490814ac869460815349e81fcd931c869491534856746d4f))))
(br 143
(br 99
(br 128
(k 8 27 0x2262de14a13289aae16f2fa5549558d674e4ba971182204264559732c62ecb794d2daa8812a4c9651a62d42c9694e5590a13348d95326226a8a88a8a52ca4e4455a731e5d459d4d35260ca894f52c0a513a694b2aae364609532aa53d6726228c32b0a6949496d1826645a89d15a1b4a39952ca53ca8ac62045d8cd2e25d48aa4626a454ba894b2a624c096d2b2554608949592daa3951272102668d95743344c82d2ca34c58c55c991a61e5350ae8ab26a9c95a26a4e88123652c609a2043a9612a5185516ea799b16b2c6c78ab16b29ea39590a346c52d2916954c53cc11a2a48528950a50beac64a94b5345245596a3028a9510a5296948264409469a89c96b09f4d4b4ace29a4a52318317551d9514f14652c22947272296a688a99a2ea55c9c96929428d35246988a68a3ace334b48a4a964a44f9d60874549c94d0a4a964c8452ce29a608669b214a2a9295b52b)
(br 108
(k 9 29 0x2e83f04a0b40ab27c4192a13eb3895a9644c5184d2644a86110e10499099554be82d06a1342a8a32baba8b78e214d13e51c952ba25c368f20833044a91a04c4ab09e4ec8a93e5549511e1dc599a203c932418ca0d30f246c20cb31464c8552145c44385641f22a4a84315e44c5184f9a2575391932fa5d8348954d42ac5d85510e25ca8820a561742555932a5bc9884caea1322ad150994d420caf1462cccd051a2a5c80944fa760fc318b916625c5192910e214348b22ce4fc9589710a4e89c83b8538976144a88f0635d4251020829a89eab22ac5d4bb1325284c89fa2a3441e42552b09f58cab866976b78959151945c89d0cd2525445c88d11b264852722de4ac5bcd13065748d94755413251957236b384f83daea2ec9c8992949a825495a7a51c9c9830ca2e45284a8b234458d7522a22a4e4cd15714f51d3513d2ceac8669761568989ea76cd8254328b2264ce85307a0bc9a9551560a64f8871631dc334bb0ab2762bc3c899344264528bb23c5982ccaa9472564c88d2e203e3489f0ee14c5d8ab15e1648312b05327caa982c28760834549588512b2cc4fc8a97219a2c84794a115334bb0a34a4294650991a25545289d4e451)
(br 93
(k 8 23 0x334a125252cb889d29e3ad494ac1d653da74f4b484fa622622e58f1290762e5350a14e42de9e8a99494c4949394244a4a78631734849a9132dc5d49e9092a6918668aa5091b15a2745b89f11e2544292912928c28c5119b4243ac9192b2a628c710fe1d640913296a384a5515641448487f15709513cb295516f4ac8d1022b45c84793a13a2281c53d15455d3510a09e3181a4ab2728a8d0a466882882307a234c28b48b95d4409290435644182556316a2b441a122b24e43096510a2d4949a11063883faa246c87)
(br 78
(k 8 20 0x4f0ae4189f12a09f6c46c420cb293f44c558a309927d39099184510511322dc4282892a22aca8a32c69589c87b0d61e44a8a54f413c4a93b25c5c4545632725549594952c4ec172a794912a4ec328f527c424832921645293228c5b8a712a9e85288114e958a10b50a34844aa720a31724f87b0b9264479a217218c4a8b71822264c88110c27c4c8a32ad6f0349421444d48d8b72a659d1351c1b4214a58a214b594439311467a8d112a2968a8b393f22a4e44aaaa08a5f52109904a9e94726a5689084797251c439230ad3445285793213215e9584315a3c82b4511422ac950528f24b84c4991824245c8972c64aca387927ceb)
(k 9 31 0x2e52b2464ec9e84706b0d98ee0aca596f34e4a45c8528691ad2b61cce8630e6132b88428f22424f47b0a523c0944b956172ac811e34a8e4e49492b132132428650f613223cb908f1324684c956418508a51324082148f1ea0fc329550832e455b1e27618c948ab027214214a50ca2649f09926a4f40e64c8412945588f2421ac468852b4164a3016c6d2b42e8a30e60ee508508d211e23850aea28e2149f023204264309471025282c87b08a04c2489729a0844f8f24a89d84782d2045583c93228c2649d92a12a23cad0ad4a4c109f0348d6568b88ba44c3d49709f5342b4a514d1c42dca68a519420c20cad0e214a4288215a43856420b0a2292916f4c43893e554a382d07a21c17ae227e1063c82f07a10d390d323cb52e63ac258af15629c5289e9b52f23341696509a082c28a501c56f2b2b888719a27c0e8632aa3c8b88d212a9488d1714c48a95a2e459c438da041564aa9392625b4438eb0962ac578a714a2e54909516f15e2dca399a214758832ea15aaa89f16419a12a6a4c84a89f88a8cd11a2155913f4c4e6947236574a58668c62ac9086d10e569b71d64d4a490209f0792dc5c87b34a3d56f0d621ca384c91b3accd875a422ac634cd4ac2dc5ac89ade27cb491b0b758c4f4810aa21ca88b3ab25749092931e04a95a0ad3229e97d2e65a9b71724c8972d24848d95d54c4f44f466aa6525311591675bc3295d2aa46c53a7e0b527227c99256254a69532621543295d48c4e54709527e75a1213e194388810b2424c28f50f614c4285c96a3345787711e2cc558a224214d25425c794fcc188112b2640fc4c9154c427e4ca260b72644089704a8ba5a84194e2cc5341f8b330a2c8eb4f44842d4992ac2544f8690da235290690694a4ad3042bc0aa3189517d2bc2657126a5692b04c95a438959821325c82c92e15a5989a8652ac0d62886310a2345694d0952645581f8872e49f3447f)))))
(br 79
(br 148
(k 8 32 0x28c4ed6702aca30314994e47f4fc6c95d2a62848090e11cb783643f932304498a12ceb19a715a2d47a93b262424439472ba24c60901142959531dc21cb304a8a30a34acbf8518ca3d44989d05f2fa5443e893276274b58a633265a7e4b851851d312fa594b194f4acb5a9615325c2b46147a89e4f4a78298ca6dccb8a5a560fed38c98ee32cb1a7e27abbb5e04f56328c4995313a6acd39472fe25d2b5b409752c4f4af4ac809592dc364a701fca330a5b4bfa8e2965389fa7a32c4b9d62965d8808c113d0a31dc8f0832dc304a7326698574a896b2ce15e3ad65276276a98f52ee51ca78ae8c14f52b3269789d870c59a5e5dd2b28e1474fc95ad654c4c4979a62a2305635242565456314e27a6990117657475a6a1422de5d9630952dc2dc6b15a1425385d86d11a60811c930ee2bc698c115cb389796b182214248951fc59cab09a9724e88484f1466285389d21d21)
(k 9 24 0x1234fc568b51b228c698d106313204a9f89319515a1c4908d12de7587595e28c2645110933624cb798a1955bc4a9211821e4970454a58852649c94d5bcb70a730e2dc5d94927a4e45f49118a07816c5d92e52c5ba264e8b194b0d34ec4c8d91dca381fc62ac648c42843a561ccb78a734e14e1673448711e0d14e45f2de28429c279d6132364d296f1822845388f1dc18228c9a89162cdb9972124c4298e64553f0688a32feb197536e2bcd39131353ac909761b22bc3596309d29d3b1211d64d453a5e12a2269d93f146304970770c513225c9093126a5248490128c59d6b01544894625c7a94959cba92161c28c61cb390ed58488a111e404eb12109d3ad2f03b9635ac5cd6f2ec2c65d94ebe95618a9d8d918a9d8ab65c0ca2aafa26a6889d12b4bc5fcf514d0934ec559d60c65d89d85356f4fc534bb5dca392e2b43ac1f83ad7312e51b320aed383aca5946c5868ac618b28c8f0848979469588f1664849a88a9a23d45683f8f25642749721c2ec9d89d13226a3f92310e1946c94725e5384544b8c50fe5196e5c85349dade14b4ac688b317f2e45d9350635ac65db71964b89d06989d0c623c1b913276194511725b82792b292254359a72c61fc9a97726413b5bc8999329e5649a92eb388a89715a1b2b197f34e1949a8bb19634c5b95e0af09d14c4083717252c3fac625cb88cb25e23cd390121c2fe3989e9b21ac5c47f2d62b4b184393a69c478d34fc1a22ec4c8c1172524898cb25c9f9562ea0b2a7ea886ca2a5557138669cdb8a59a259c9e89fac65249a8ab51d53))
(br 87
(k 9 28 0xa7855cb397716eb1b0a5fc365550e23d4538653362443c8558f512229c5da7229e758931321325682dd6740415621c5d9422343c87f1261764a47591b1220de21c692c4428ad18234a156379b20b521c4996f1821e46c8b592f2369488515a24432aee1b2404990b118229a9489922a1941dcd90861ac4987f0212438ab46d6b12658c91aae5bd3f0a5252538b58948aeaee4c4aaa7e404488ab30e4ecb792317755c2ac6f12960c5dcab88715a2445593b0e6a984fc596ac59ceb15c23458c8d955262589570f2194608992dc0ca4049912251a560a72845bcaa9324ec4ad290e1a369f8c15242ec2c65099146c558450a121c4c8790b71fc28c930911942dcc1144144558ab9622724049588521c329091772443c8808713645693a122a4a56044da99d3b27049a9791490a11a452ac62b2525550496444a44789d27e4ad3901a56b4e4a4a7a12220c5387f2b224c410911c43b69a93d0875249c97609d162949ea1224a44a45595910e2c4669761489ea121223c84ad2912b1e44898203630e5f4948f5176104198cd21c144b713f29c4e44e8a70d61a43c871162b385b9822c84895a0a1274538930e62561c49e962256608ad0a12ad3b4843644284ad2929c284cd2aa4ec4c88da2a23615c930538b24bd3911b1322443f84c9b24382b88a9325685251b4042149498a13244c488a10a22349d08d02b11327443932256808d918a11e4192e5985c52b0992b40ca4c92e2722b4758b121c4544ba7613a2545693540455c8f15712f274b309912c4acb7047a024ec5687f1422144396b1dc09510c438932b2ab84992e5dc5b98507a2ae4784b1b22c421c5d12b46c8987754c2ceb192b08a8eeb78a12a646c9f9572ac2a6438534490772ac8484f1316dc9510a3045c4ad1151561bca111324c9c843a5610e4b89d2ecd1)
(br 83
(k 9 29 0x4fc4fd2b07a93b4ac18c4b106252294bb13b2527589488aa7e3149eae2d38c786358c2941f5291063d4534a49724d4aab222922b4cb04f460885212d19b71024bc918871b25d8992ce4fc534668c16145286683a66c4985714d3ac9890946c1cc55ade4ec1645d8eb146305290ba8ab58c1fccd2124ec4988d9d615c518ee1462c66c81d204c782c92918263c55a4221d2b0b12b41825691e12e3046511b10e23c5185689a9564eceb12b03c58c328ad16c2ad590fa1dc910baa362c6558a392329623ceb2765650104892b0741429586592221c810871641a4ad18214b2ae544aa9232ce40a022563284088a1023e93a25646c158c10bb4d43288f27e15c4e8812b21e44c8ad1627a92a2fa29258c9fa3625c13d4fc3f98d0c656cbf884ae28d8aaa5e564c193b29648c9109112c0c6aa9722ae808b192f296484aa965252b983e97d1d64a4a585c8ba0fe0911fc758ba296b28930c120c3342e8c10de6dccd8eb3a620c1bd572ce39a360e63047b17725ec78ccb064ec918b74ac55c5c92910127e4e8b74e4b3)
(k 8 26 0x62858d4f18a5d93b26a1fcac90908e2d4aa8cb06294625229a4a54d25228c4b94753c4a48f284ac92310e424bb0a7976aa85d8fe4a8284bb09312b2856f2ae5d86f0ae23c0765092e2943292a1fc428cd1a64182eca10fe1444b09d0a32547906089d0ee58d1b0830590f52c623c14a524a9760b24a547069cbb1824a8832aa55c7f094a36bc959276176698a30f258851972176236284699022e4ad02ec9d4844a52b2c651c32a721464c84c4a4a3645453c53d1b5bca8935276079654c08cd2d45244b85b2f25bd57246256195392b22ae47851932808808958b190122a418a699a4d442a3629e4249894901e10c8993d26a32c4a53927658c9d07f2b4919660a68d221cbb0bb42423cd30d61e42ec7f0ae2cc2b4990409a6588aa9212921e49d88d22a254c11351942eca304ba3615c328ad12c454a68dea6a4ed0106b0a68b22c625a56564a4931115304239232e44ac1dcd34e4d1)))))
(br 151
(br 91
(k 9 30 0x4ac344a497634a09546c9aa022c4404d12125649c8a0a9634c0692125093a4b4528c11a21dc60d1b1620c4b29392b25d85994e272176425834841a6a39723c4630688a789ca8e319132ec3489894e654ac8b916234c57a1a176564a888d8a126a5945a92d21a80854c4e8d2434b121a52cbe92b60c8088527a5945a8d319a4c47a9591d6195390d14243c8b91e2236404a70971013acb304d8b50ee3acbb212524508f10ce5c495a424382ed0d2b246cca8691213349e89ca26202654a59512ca5549e9214ac28c899720b125cb309d424c509d0b913a5992118a2425798b1463c44050d10d3445554b14e34d3b0af18a14b434418670fe2142493546c2c49e8c110a52c3f9a2057ade8091e1a25c85190229e4e8194c50b94d49709eb1a52c4d87710e7040383b1624344795b04b93a808a72b220c56966202758f11a64c85084a9823445c8792022564c8274632022643c8b95b4329671014ec48451d0d17259d950f10993adb915e2764c4a495d2a218a848f51013443c8809d64856f1a610223c698f14f416f264d329c9f09d07a12a1492ec2ed7113a528ad0b14e4d685291a90865090a565a8b69664042cd310b34f42de0a93d27252cf50b6a725c48d9312126b4a395129613d4ad956a4166b68b52966555b0a51662922ccf50b42cc53ca89672de9595b14f4e4a5afa2422fa5bc5da564ec4f94b3144852d09e9492cca7852a9628c2756f07a2bc6986d0ee2ed6504b4809762654f1723045952b2ce2ba29660a621764054912b484314a5a72062a9e5644c9975ec43967182578614958c28b6b7a762e64acd343529)
(br 75
(k 7 20 0x1260552c41942a9091064e9a25444f4a71532fa46cb30b31a22ae9a9b248416621c6d1566285093b0ab206588d1151364770a716613a428c514a948b78d12021225f4ab1ea1569586516f4348d84393a25653890821a569492a0ba1a49f0774c4848eb2069588f2925e455d3530a12a2294f0b62529085587e20c2ac428911422350d04189d1048707d10e5944e8590ce114608a1236214869a229cbb)
(k 9 31 0x19a5bcd9106284a88ad1354047892127607a932364d11222944681b24e8d65744688527c3645288511a2441f8fa13e9d83d49f4a44348324213a4a4ae966b3894832a1a0ca4f98a2e25d82189593f2b655cb88f52423593d15712b1acb108f1c34a4d997609555c35a7625640c9f9552ae5c4c50991a23f85d9032563144f90121a17694b0e9a96d2a63348495930a1cc608b514a2344c87d2924fca886b18a4ac4e4671554849d98d2e23d4ab13d1a20ab2063f84c8d64ec4349d8b633456c43166808851033c421455c55ab66284c8731e21ac5115710d5bc9f8b33645645991b1b22b68494929e2b47aa52b38ee0653141c4b11354042744acb11b2314668fe1e25684ad295dc2781acb11b23688da9e23c46cbbb0610a3b82acb111a4c4ac90906619c948f110a274568cd2925d8508559621624e8968921f4bb89ca02688588d91761b2a791b2028684a45895529ec397715715a344bb4841dca78f10d60d6238808ca13a4781ad7d13e62d3b13b5dc5a50d27e46c4e5530fe8181352425d81b13a2b42c87962c4c86b1b21fcc694f2e24055718a16236480a365fc2ed0d0bb4a4a9ab6202132256335012b60fedb8850ba3d45689d1064a8f109aa02434d1068a1a4049e9b236e46c4292b0863c4758ad1b240c7709e93a1244e4d915628c1ac7329e54c278852ba4046993eb383f8218cd2ba27c3f9b25990e11b0da23cb12121e4908d9182244568651661626881a2588cd0e646c872de4a4568910ca2cc471e21a240d0d0be27c931292720b3424a1a5655c5d8d31215bc264cd08515aac8908b34ec2365993a2369a8a888da7a8180553d15a4786292b18250c504912ca2ec9a9552025250d0b31294acf51593c4a7)))
(br 163
(br 79
(k 8 24 0xae89ea5a54cd92a25bc1ca464252310a4e8d31d6b38f10790d34a5390969b2a585953d1ea1744d29213b1551e405c952cab38f511e574a48f129c4a46ca6a13a2aa9d9494fc2549a891a7a29d750a727226a285291ac2746ca0214248c364b91ea2464ea2a2b212a272358c6a5227e8a853a924d53b2862dc4ec9aa7a28480a620be1723645bd150a71aca4852ad2574565391e29d9411395449a84c89d82b29d2d142405031430528d920629cb1a464a853ace4d4bf96b0d652c9f8fe13a16e4b87909d07915ca30951fc438294d92147884a93d40c14c518b70fea589485a531404a49092ba0f4788d63d4364a78ab1ea3ac3d4512524ed151431324a4698ab09952ca74ac1d65bc789491b20eccf8f529e4252b175254b585314e23c21d3d09b5645650312b2ac4f5430c65d80c6a58994c42962f93a50c84831a7e5742ed510a359c6993516e4ed13)
(br 159
(k 8 33 0x42853ade13610a0fea594e21c518ce27647819ceb46c28c9709705d132434a71721ac9195112c3d43394b574788988baa764a5150f50f42548a9492d22642550908f1e41fcb910e4182463c8a329d590b19592d246c4a8790c63d4b0895a125e4a49152764c4132919e2538d13342ce9191b2a2424b09551a23045c82f1462d43788715945428863051ace948a11294ec3597b2625681fc4788aa763c4ae92912a5947a90d26a539494e419a0e55913a5d430b4e3041e8b91e25048a9092760ac3350d48c9893512a14cab8529552622c96b2fe52c274a6a5621a478b1898a765949aa722ae13a9589646cd90a109b2ae23c5c8832366c86c95d276534558a116a4d5390d62b513)
(br 167
(k 8 25 0x17540c428a52824c49a8512aa4ecb79692a212a4ac528852aa968a8b062e49c82559b2aa504758832d248c8da2a1320f65c8a52d21e5752742e8a199a24650cc1852a5622a2623093513a4c95515d6244ad69091ade332439830d24d4ae94d3129e81fd5d1bd46c528974a410e309233349ca021832e45087f05a18ca186925211b4a53d2d2236669392ec50c455292ce524c592d15d534759832824c43188a9325a4bd939276ac81783384694614a808294672023c9361bc4793905191e9d851a5211e2e8818bb2021bc3285909d1324787f21c0ca4c8d119a1543f8851c409e4c91b25221c2592a20c1e446c8506723423ca525625c4e49d09613a4197212a22a2549b2364f49d8970b223c3f883304d90ae97134e59cb994d2aa5d4a9a464ed13)
(k 9 26 0x86a6266c2ed852721729689c89aa36a19150d94ec4d49894e10e0b514a9e932144a884399a5d4aa93b3122265c90922a918a48870a8ada34c8513a4b44354b21210e4a8a59ea4c48985947f1bc3d53522a0d14b53b11515725620cc694d2922845c9091d64553125a4ecb513125a9c89a941182274869511b20cd4ad9f3064c49685b1a65649c91350cbd8898ab0d921c8a90129216a95895b1a69c759091320851b10d25694afe0a508f15627a9494e4345c89922a2726889eaa6132cf89dab291828d672ea2645c9652122d4aa9312b217cbd8d12a69694b04c4a723d0309e94e3d52b12915606c3194d1322d4a5886a764e44a4b39011321025d49548c9d052a722e41bd59252524b49832964acbb0a111e614788b91855344c4990a5a62868408f11721dc698ae2466886b0b540cb393b44c48c81a46ab9510f669cae96b09e92a5b97f28227a9698329212a9584c4bb1240ad2549929c4ac9ea2a22619cab0c62a62ba95a522b216e9493d1594b448d390b18ce2e4a495521a2d44a91313a81833afeb389593d15144d431310aa564b18b185516a254c48511022ec5ba461e447909202212a69390c644ccd1fc1e4a192b11e11e4a8511722b25194b0338fe4ac2899a25aa68b1a725dc4ad6d05f0a5334a58952729882c655d23294519552960fe4c886a5a4e42d1512624e51311318c4b49593921a9d81bd234542549893d30a435293656f))))
(k 9 31 0x2b2334968eb1e2184aa8ac9551e4b086b242624a48a6852ab225466871264aa8a133e3acae8b5156918d14e47a8788ac932bb825d6b42448c8729e2d6989350c61ea096a482553b20c5243d49d26a90856842a42578418af2ca9185aca74f415c2142849506710a23ca529c518b910e4c8b385aa463f89094d27a848654a73040f25752b27a7884a84c9723047aab29485dc295595c49c8acac6434aa8a310e2e429d0928255ca7af20d61590f14f52329ca797f2aa252bb98f1612569d9355444a553053853a7654c9a94f2dea582a295a7605e0d22ba9e2464d4479412052112b4f44c4cd08315aac82565ca463f84e8b9344182b894b2fe554bb8f52761acf11591552f22e96503fab29c9ad0a75d4a48612ee4ec5e4ac99a4c44e9290cd52c21c3b9464d49945415a3f91507aa564247594e2522b443129256a884eb1e242a988aa4615a535551531092b44a8cd31e21c8346c5bc1c9a91824249a8d32ee555130c2807ec28ac9571fc5197365cb79634e4ca99913e534595410835d5232ee2ae58d3b13b5fc2c23f9412b252c9e8d3086aa827a69c672ee4249da465fc1588f13950c8689192a29a2c99f14652ca719904a90a5397f4a421c4a8d132a29c519732525dc5554f08d2e4b094b19a8a84ed131ac1728a8951791ac2548aade29c328a52c61fd311312529a83345994a2745353d2aa07f29c598712c2574aa89d2de1ac5c90a0994f4951414240d399ab1ad667cc597b32e14d48c4e8973365ed3d2ac4e4aa9bf4c42124a8855445440fccd4ec574595391e22e529143146a59154ac2ee6692346cd9))))))))
(br 91
(br 107
(br 119
(br 93
(k 9 28 0x142898952a25241a51506920cac93d10a2ee84889a5e4a41e24ac4796a26cac84aa5ea985089090644c368852121c82841d90d11e5644085725e1252125254c4245aa263a84585b10a3588991a08a86625e1092911a509391e251829c45902228519090d25644242285726e434ac849137204104a32542ac850fa12a43c9592922c20ca73142542844694612c899530ae56420caf0831a42286b0fa1bc4588f08329c9e8b22c660cbd85b0da1652f0f1114bb89b0a12148794615c578b18d222c4688f2a625e15c228af0b21a43688b109234aca260893c44d88d1ac2d44086d0b22a69485a8d627a5783b91e4dc458448a128c225591364a8a211a20c20cc093d11a448a32aa2144850917927a31484889254254452520823c44a8b2a5211c5a84927a3a8c20ab11e112788570c22c68a96a1b45788d14c2a64dc479732c644c950550c21f4468212560b41ca121bc20c8988d1d486949175224228810d215325555031a824bca72ca26e8a84d8a62361029b82287622a9490d28cc1097840a821841dc7d10f15c47942142788518a6114458af1362149313512f26a4844f2aa214948144f12543c45a8a10de226b2878a2a554412b425e8988d9461129095912d25e348830a34a42255311312a594255292844bcb7a8e4f4a5)
(k 9 30 0x87a521e217746c31eb7a562569b84a8a543c2044694e2363ad3512b27d2928c2ee51ac61465a84c90a55c58c24d3b2f653c830524c11d64a45c92129ebb9592ae64c484af0608b926232a4999f1ec469670b946c46d41060aa25549090f26227cac95f256d189594e30625257b2614227c9caf617221c358959825c4194751565656309f2d4a30909d64f48d9593262b657a2e23641a2a44c1a48da7a1b44a97129257c4f83089b9e2909592121728a88da5225630a9ba5a0f65bd6711b29c4ad4f27243ca302ee35ac62bd2b14c5044327613d58cac8a72ca4a48a9391464185951b15e4ec9e9292564e4b989f45c898898294af10a7894927214cb98b50b6454a793725643cb297709eab83c4a34bc2522e4368afa125791725e2044c926628948788852ba694b284f2aa4d49888f11a252529752b226c5a8ad13218a60834972578448f221c97aa622a05f5bc278f12ba254b9853086c195b2ce5649d849a2e4bcbd9a31b9314419572a644d47))
(br 134
(k 9 33 0xeb11a51824c7512a58429c9b0ca1dc4f85ca6a3725248111a12a6084e4a72253308b294518952a63049913e654bb9132765349092d0b61942a86d112604528690a53c4214b909f2049c85044f8c14cc8b2b26282948909e29c62a52146182458519e225e8d8519d65a84a52f2ae4e43e9350ea2145284e53310a5c9610ee45cd306689529259c2789f4cc2a97526a5545a8c50891261f4a892926a554b911a29424c750a52ca27cf104c9394ccae95511a2d4528b91e23c8304c51dcaf0af1460aa524a88515548982d2620e4224592ca2262d49a88d2ea55421c950a5282ca8c10551d436824a9213429489aca0aaa886a4810a2134248c12921b4114753142c96d3c41364099a564bb0a303ac6b1164c96a5a44f8250ea0c4468390b213612f2ec4cc3c8af2d42ec8b2944689f0bb2544c9121121129c89226e44c3d87522e4bc264af08910e5189e15e3485d9a609913c2ec4492a6082525a9121f4518592ca112468a560453c989332be45ca09552ca46c46843976ae8ac9a925e4d49c89ab021766096d0d21e8605c50a091229cab8408d621c224bb2b2528750bb14645ca98eb13e604acaca08aaa88d12a428ac85514a604578693140814bc998752ea29e9ba92664ac9612a2504bc93933501)
(br 139
(k 9 34 0x1125949e8650da1061ac0f47892a9493711e44c498b18f1182a992f2da4ac9b9471535d4c186712958c5310e08c1989b04790221c359060ee4986092f1534a44991316f23c2792b1024a8b796326e3c58711303e8ee5095914730495a5a5d8991720931632252910a4ec4b51327a2649f12909485daa64493b11a7888f13e1763f9471132043c86297224c9e89922c4a44e44a49b9425d89912627d0114e04ec4f87f0f24e52158c299a317664c469292bc9b92b10e4f46697b4542be1894840fea09532554f58c04e29d632ea4b45283f92ab78b7a5e12a1fc45126116558b7b0e318528b789e2ac2f8850bb20c5a8b911e29c4f40a113c8a92b11aa797659c0f63f96a68c1fd9308d1bc950b19763582786b5b42a6314950bb104808b922a578578b1a423c823cb521c53d2f09531e54cd78cb12f18258c4d86720c2524f56f67c11a3d4952bd8315325666a361821532d47f1964d4978a7916b986689e85a8770812550110a3148a8ac9e22c6668c6252578cb0631024b4958c11425d88091a2e41422a92b2765644c8b910a306608668f21023388b13d11e64c568cd0da2647895e25ab99262761f44296d0318a113c9daa615a2d8af04f2d47aa5e14240446cc11722645388111b2525a850896a9e4d4bb12f3d40f25a90e252b19068784bc5594156c44c9791e2045392b26a4ec2bd392e658c4b49aa8e1e44f8991161760aa51cc084aaba608992721765284c9163d49a8b196a29d2912f46c224a089315e8a89c91b2764ac9684ec8b19a908a72ce4bc609132e4eb09912125659c1124c8ac94e9e9354a4aa963276334236a4a2a16354d011293c45649d96313d4044385a8c145455452a422424e4b919a172334ac9e246d3715920230427ca114a0fe4997f2ea33446cb993b33e58c6694ea38448c112f28454c9589322cbb10144cd3)
(br 144
(br 151
(k 8 25 0x12abe83e9824a8b50521eaae95508946cad8cd1d456885272184282ca82524a8ae3a89b10e23c499391125093505a12d4244f8651261844504713e5384243192a34c668a71a415a4a8f21b51a44cc4993528255469b2a3d4669e2142519a30da4ec42aa21e4b9850a362b432a50a6654c424d32b6184668ca8b5304304c51ea3c4544a98ab10a2b43caaa3129a9020eb224224bb0bb34c12a27cad91251850a6e2ea628a9a5652831481182554578ab10e4a4b9)
(k 9 28 0xaf2829992b1330bb54cb519a2a66989ea7618a8482ed6f3040cc5a4c090920c54d131a61e51b11b0629825791522c46c7b16f0969e26b42ec2bd1510a1764783384f19a2bcab916142498c55dd3303358c2da25a78a6623c6685d98217649aa618228c2794110a2b4668a10a14541dcbb3ac2da534810b193330265529574b49752aa4b49c951133194a0a5602a94632caca662b44796307922cab8cd1261e2578bb58414d4a447aee5ccc795712960c3f899a9220cb193d0f608f4cc40aa6314a0a120834f4315630628b6a52a99932e66a4aa969256a68bb8c5129224ba94921266d330ada7ac48554458cd54d4105daa643827b2a0bb4cca31775c51b53c1469d8691424094d10e23cab9391e25d4568852aaa78cd09f294578d31330ae9151e2c288319a214dc86714667c569511292054f15621c8b02bd294d4529552a2a988a8d646c53913139314b90af1a628c608508950af1463aa2a1828484999a13e6284484a8518ea509e20af1d43f8892ec146508d316a564454c119a1825d83d89f1ac1126288a0752546086096f13c668d34242ec498789122c82844787b15626c9505db12518449a61a4630951823684a8f22884488a98208f22458d151a628c539931261e44f981272314308850f53c44393b1ac2245519a4584241d5292b64cc9d9121445091505a4d4ad0c529e8d85a93309f1e244ca993557c2ec4d92a2ac504a98d326a27c4d8792b43c4591535843053b10a0af86f104ab93509e44c2d4d32a65d96d0f23d44293b284304c50593342ee5ed4f21207c1f8791a624c5395f13e518b4a3640857c5689b2ec3088516a26a2542d4b78a3266409750a71e4f10892724f94a0459a653c3f8af1461824fa2a1026291b2e537))
(k 9 31 0x58d672242949b95e949312ea2ec2665d94228e59d1b2541463d4bc8654bb2d49892a28469a5e26e43c99887a6246c758d31e222c252809490321043a8a52d4225814f44bc4f89b9763ac4a4a310e34c4194e12a0b5272b393d4a4538d3264176979692c24c48d98144c19c968bd946224438d324c4045d81dcbb5d42548102853d2ce27c468af6a4ca9e224c284a31a610245a2a1121ec498eb09254c539132e42524c8b925e5687891b22a2eccd09914f1462b48b32259c52a666bcc789cade43cb9053ccd0f61ac9b98f2e43096f09e59c878ae18a368491332ac29e99a361e457c9c8992de24c308ab4a42e41bf2e4669311448d9292e24d41c95d0da2ac5a9462145687545411560cb92821d44d86111a11b60cc114a3344296f2ae54c4c8448bb926334348ab28254c3789f15a998c52042943ac9309315e236294a3314ae9472ae26e8a8cd4f413346c4098a28e4ccb190f4a4498ee18a53c5c90e1291ea2956f0b62d4a39534bc15f4dcc117227ca395710e4e45688d15646cb784f9d63345289925e538979421825d82293d1165349c9872a24dc4dc8d9152eeb18cd0de5cc22c5387f1762843d91543c4f840887a3618214259d1b0cc234cd0491d64c9390ca11694a662bc1763348113e5d49489b95e1949305f15e5584983197629c18c7a86514e60a5e04a43b284bd94136a5a4188b510a685830575d4b3823a7a334528948b53144f84cc6ed1b15c990a103f11ca70949329c8228991e4252408c51292941d5091764482349918a284ab07a9823282b87b0f23145a8cd1ea27c229351564e51528c95018c5193e94832899102454528a12ae4bd3d13d1dc2856110f54c4545092613ec88538c15d415cb917621c6691b34d2b)))))
(br 119
(br 104
(k 9 25 0x46c2bcb52ca52c878a31022a60af2564dc97a1227ca38a30af4e43092626a51d1308f52c44cc715f43c44c55ac614644cb147c5bc4793610215e2ba9e2ad415a5132f22b29e97d0ab5842bd6f13d53c4c5370af2262b84c54731c1a48f1210e423e579311242c451c890595642d97913d485891210ab07d2c244a2628c3188f56c1f49e96d30a18ea7a722260fa55937594a484a88d84631e16c4e5372e22aca7a5612a8f88f8723065b55909526e9782bebba7a908bb895aa61f418d1f1210e5630204978d24987d0aa2783e92f28c1aca98a35941f44846925e59496a263064ac2792122657a125d85551f21253cc297522624c13c8fa6a2124297210925c329133324c44589a8b5126588498c213c23c558c711620c4995e214870a39822bc4389b2e21d45d9530992963049c826d2b4f424d751462ea5ca6229e2ec28d2b2a68788d85895e43c479672424185c8b527252d1f0931728b83a8b125658c224b910651d2345455c2aa578811722ad1f18e43c4191308f26d3b)
(br 99
(k 9 24 0x2a65081d5091d652c9089b93d2729182994a256484b914f1722943590f21246912086424a316658c305310a51532553b0b5146304452261948494b2924dc9c889aae2149a84186911a15c4c95e15e4588994a1474249c8a114a25ca588b3125952b11328c55cb922a448b32628f828c991360ad2aca104aa12458b310916625c8994a27a75847c6725643c299720c6484878a32260d24b8b92526083ad2309b2e4358b30b928d152742341463051510a54c9e86b0f24e84ea7626a8f860ab21823a89ea622ea8484e84d9824a8788a589d4a4424a327a2cca509b14a276788b912e55442915166408f61392bc75a821132944a854d2b2824a4568349425544849594a8484a88911e234ac91526a4a4af9213ac2825294612d3acf12ec2843c4285390f11444e95e1144089caaa142a38a39322722b8a78672e42e47b0a317252d2b12b22625ca509514a8782244a8754e4438c10a248423e08a959124846116628c2243b9212845c8970952e24844b94a8481124ac692b24dc908a0946848f112e21447c812ecc5)
(br 98
(k 9 30 0x4ac9c843cf11594e495ac625c558930ae204428690f654c97853c9755c4e48795925221c9e8ab11651cb796312a48d3b12b46c3a8b510614f254359e229ec194916747c4ec872aa57c830ae2728695b13a4dc4e44e54f1ec58ca313912e2144384f9465c824627d4f2beb7997306554a491761c2a6a7af613d23e41aae1068d8418a302e53712ab793b27291a5627223ea9a1e0a620c4a83323628cab017d4f0554ec4390f10d1a45a84e43d2b23689510646c53c972c44e88510f27a5b48d8853c43a92657825c4bc8f96128c4091b18212c879721ec3b93d0c154c9587516a20d4b0c121e284a49372ec28c2724f49d8a13c454d4f2bc56d0d13a4bc54d1b1821824b4b293d2ecb88810ac9621a44091b554274991532363e8338535cc27a788a110252c4c87b21a4f8b292f0bb2b69691f13a4ec4b93d13252858c870832724487d14a328a78978ce2964f97230e2e454d4b29ea3a2621e13257c97a362ec2a82746910624c4b87525a4496109d17c112349560d24a85589d2bc52c0ec4eac613a4bc9312e0d2578b34dc224348348da0d24ca520d246ca58b513a24c8788512e5089488995e185210b51421b43d8b312a14924c90890a2620caf0b52641f45790f2745102acbb21e58c2ec4c88946c4bc531f45094625e31e46c8793a58c418b31162ac5790e26e2ac2969e90f2be47d1b2a62820ce5185193a2cca98c2176b78af1472ca508224bb4a44b94a0ce22429ea58971f4b787b0aa2842746d10a484578a52e509)
(k 9 25 0x6707d2b25244bd2910f27c968670b144c4484caa222a254968a30a245c228892ec9b13147c21e2b2a5890ad219ca4895a524d95b23e9d8898ca1123a84685d9590ae912899550f153c8d8ea13d3c48d92b0f24344788b9364a89d8ca29e2c4ac92111e2ad150f123654c5253113d44c2b95b0479068f8a99565a846c448f1454869460bb21e5ec96a9e1ac2ed950954c5292bc079224b695512b485152624ecb90a321e2965a8f10b94545d8b30ea53843c2e49ba2a47c538bb2824f4a30752c4114b525e2cd650a70a32962cca984192e0fa89a3e14e2784dca351c47c951552ca1149795326c11a4aa5225643caf1950a9a8e1a42749e8ea5f55508f5d4102358a35944f48995e1472ca2ca348ea5585554714d54c4514708d54d292ec5ca121721652c44ac4ea9644c598ab14b27aaa88b1d427452c755d4c2813c1eade5a895a524f4a79410ca5cc2d9175bc0f85717229c4d9131664f8948960a613c218b32260f48d9232b64a425b0209d4f4558b10754a46106106129c670a30692a251d2322628eab9172362e4f1069055256615290f114e4c48d90d1362cc479550fa5885108923432aba11e2969485911325a13a28d2f13d54cb9853844a52958ea1a44c44a8a38ea2129e951146435552eceb))))
(br 99
(br 143
(br 169
(k 9 31 0x950558652242847f2e2344608971e29e8bb22a5446684f89e9064c8d31ea149025484628f50664187f13a2ecaa8b189f04aa582553b5341564a87f0609292aa2145a8820ea4a86090219a4c84a98a25c8309519a5344e8432e253cbb4f42944a8f62121561d42b9063346b09d2760ac2f85b13e5ec5d8b913d52c630430334531d44c81e52c9d8a58c62e4790168a54f44f40f34d6f16619a294bda46252a38b88bcac6534bf9472fa554918bb44c534a895521e3348aa6e4f56f58c6993253cb49752e24ecaa94b2ba48425d2913e2bc574a396512a6085453d24251ca494f2964a49d9e2212878448568751a64c94a13b2bd1504a9827a81123a8971564a4c110a2342fa4495a1124389e94a3346b0a89e25d85945794f2965695518526e52d4721e27cb8869a765a4919a22425746693b21e454b95642bc178cb12e2941ec5d95715e52c6983f8d60fe8a93b182b78b914b27429ad289f13a3c8525592ba425550f5172438aba26988b191b2a255c66a6a2aa276265812563148486295d5345d96d10951c64529089212344ab8cd242ac860d3544c918484f12ae4245459319a2cc4d494976554a68d30f543c225154dc4ec254f519aa58ae866a122bc5d8d32ca534bc955246b784acbb2b23c4a5a921092249089f19a3145d92313555c5249d9230961645694d13a334650a492a484a58cd4aca50aeab24ec52c9d2264d4669722aa3348a9591ea988a20d08c558cb994d2be5d4d7a42664db9932de20ca79650cd5245bd1514b4ac525571a65ec4554724609f44c668af2420f22bcd114b242608d34f4534578a5972948909632565a4918a3a261e45c8a3a523344f4bb5751705252b16a2b455869334da99113759c8a9751a2262899551312849a8891824a501)
(br 178
(k 9 30 0x3362e644d6726a5345d56326e2ceca852ae215d58d010d34aca58358cd0f22e4b89350bb15d3d46686697219a3c8abb26296b88d9a524d4212b19473363354f34e418bdace4dc2564a4b926e4d4574af1b14245d82043b96d27a298ab1724dca505321c424c08bb1eac282e4c5334a303f857a125ed3d36652c4e8a59721a48a9a619a80abe1721e22e4cd11a598102cc9472be2942bd5159cb18aea7a304948abae215ea7855d392c62ecba8cd226534b788129e3450948c116674558b944cb8ac63343d8d12be9c91a2745d90132657ca6957142204689696645352b2de5d4a494f0a513e5a4ac9492ea4ac788a15742e5152523d49e818d131a25749e94f2924a4958cb0f6a582e54b0ad30a3d4a7a264a421d3d20c2bab18358acaba3144e95f2523453922a5784089d132344508b194a4a47a93d2ea5981fd632d25ecb787b2965d4349292562728085a86317232d590691722cc6599a272b888993a3c84b89b81fcb92962d44e89915e0cc68a724049a99b44cd30b930517)
(br 196
(k 9 29 0x2b22b451ca110a5549d8608448a112a4541fc831e22146916628c1a48d08313e304298f11a20ea698630492cc304a317c226508692b43441a4899422c64f8a32ec06e5093a1a20d25090e7a85098a0fe57c1fc3c8d22542995929e27c51c9d90f22c62833996095224559462ec44d311662729189d29412a9d8528c128cbd9131ea1fc20c45d1322acd93108312c284429352b21e4284af9e20a48d0a122a0ad2543a8852aa4693118a3452304ac9f2242c93910a22a688d311e20c6288714a22828491a9e524358b1a264dcab9552b227a60844a2a0fe6889d9a60fe988d210a4e95e2262262264495f2aa524629591a44e8448695d42bcd114630501123092909491161a48b9472964a4478953042886112e214569390b210e8087a90215e3f85198a14a4e93107a8d66883c46884d10a448f23d87a828d3d26e544699423044e54712e14a9d89d424226176469a248c5293b18a424cd11306b224a48ca8f213a45c7a929234685671135f4544a4aea11244c7888522c53d351662e251851a2a22e6284784ea462cc8788318a0f45190e334b9)
(k 9 31 0x28e0a151cb190608944cad05d48345c43041a8e1dcda8970b622daf25643c1824ac834ec2b5730ba91219a55a461561fc8351c1fd5f26e1069d845c836bc2552b0f122c528cd2e60cd20d230f225c87b3619a4c4ac87910e1ac4b8ad2726147ab321063045790f2961e4528976fc2c6ab92b0965cc44c528cd48cbb0569062ac650cd0cd344cb0dc95120c898651d4574918508c115625c3590f236cd8bb0832966fc4b9724c5151131562e42196f1961e49d14717242445c8915e4ec45c9d16f132214bd9492e222c8b83fab24844b92b2762bc65b363041ad1534c45c5c83f89d66c4398519a6fcb31592462bc0ca3448a89d0b225c439129d8cd182518448f528e1d448d9b0891a4658425631fc258358c61232bc7a8a306e12c2f90f2f64c59909eb2a51c9d93121e5ec2f9bf5b46b5730a32ec53c66c18c8b95d48d632768985189d24613958c7f2e45bd1513b52c4ec848a31ea274a59a60d319614c898bb13d48c4286922e254892da4a44e94a4f85284a9e22aca5844a4218c4189708492a25c269732963d49f22a4c45984f8953045a84a8af3441fc66d211665c84a8a528c1e220c4aac61064f94b1461ea2f93107f2e4cf865875146468d61462cc9e8812122c64259b12a4e82e47f21c7b12109906514a8986915e4f88719a6282bc2951327d01))))
(br 135
(k 9 29 0x2d42de31a9627616561c224ae96f1ed0919613a4d9c90a55c44acf52629e87894a654b694b136948651063446095523627a848214552e47a89aa6214214a948831d45755928c26c4a48909e95910e45c8d92d0ca4d48928e284a59710d2264a526214a4d4b91063c8138424ae88526a45c8db0e6cc564b9224608692ca554988a49ea6985253b15eba8578f507a8d65244ca560533d54b13911226ca59470aa2e4a30a3112524408750d226ca9a5214621d590ac9ea2e44da628a82bc224a34a41534ac509ea2044c93b11a10c9a843857aa6419292b28a84ea622945741ec4b9750a24b441aa68492a0ce6685c96627a62412a12a29a1227a57aa60eeb98a526e2124b4d797129e1042791522e31831a962e454ccd11732c27c66cb998f2ca57cc18ae21c9c94b09f4dc60d1b03618c1774ec5710e9484328e5188b966628958a49062cc578c11422249a92907b28cac9471324b44f84d46989f51ccb8af30646c608b79494ac34cb1aba2924d4aeb5a98a0222a544848a33224b49c935252204212212a7aa668ca591522e57c9a8a54f44b5590a491b54cac9392126683452b25a4a5b326212b15d25684a9e4c45093713a2942997711e10e51b060c65b44b09492a4d45292b14652c9889e99ab9834553146595010f53c4bb)
(br 139
(k 9 26 0x19c899392da242a48a509f1631ac9a86f08623c4388304488da92a99594f453c4f49b94255c9088b25a5644e4f12fe898a789e89d10e75a465d89c95e1e42ac599322e46546549e9ea14b2e4a988317625460cf528e2a63d53d057a7a918b30bb4ad4f0449211325c89093e20c578b512a28e7893d176305810bb1473d4b287b1e22e56d0eb1724f4438a50eb2647a8f15652909e8a7a266899a2929d8b194f14b44cb094928225a31e9ca7a2cc53d232be2bc2eca395f55c58c4aade2769584c99a13921c13e7884f97251c2245fc591421b539040a6ea5a261e266866a56b28a59821062ec59a3627290854c4396553c4346b1764ac9ea5262816c83484c395725621d532f646c9a93729651c5d83f8a9906176274408c12de5649528e12a9491b07f4dc2bc51c8321c2845d8830ce46c433d421c90a760a116a1a44599f13a234409ea3acac8419e2358a989f2766ac5d9472722649a875a524dc6312b27626c7591b2524dc4cb460872bc4f4eb0694843ac95a722ec94a4613e2649d9a627615a554ca961484359350ad4dc278a59a615e484c50874ac3049f2e45242ea9192b26a46c992b211a5c8c53341493d4758451fc4c8c52cd150c7ac62ae919732de57c4d94f2e230458c9a99b1a6554b096d1065246094f1a45644d4608d2ae866a2a0d68d857a5624694848d4f26e554b095f2de0cd4e5591595d4a493d2ba5a48a8a7a365b495a822462c62c6b29552ae274b49732ba34ca493d2de57d391234ac94aa60a6102918b326a4a4418891a63d85a51327d01)
(br 163
(k 9 28 0x52c9688f26a4e44f44d4d3292564b389529e0891ec3a9461822548d06f20c57457585212af8a58fe30a3ac9e95f4ac56423d3d54d29027939153256434b38a30872e45750929a44a5255cbaa460a5a5652486ade4b53109e9d62e47a95f2968d83ad4b2b2bf8cd22627a2464ac5349ea9e524b88a990212aac86f0c62b243a12246256509352fe758255754c410e9185312e22c9a8830fe7884aca152c66cac98f2965bca318546c2463ad4f44c2128988311348c438f123c668849312ea4d4a592b0871369689192b07c23c3f1231bc3f813641ade614ac9393d4234848f546c48d13344bb094935112a992d172252959a732a264a695f1762d44e8c10ca204368850de16c4787b2ce4f4951321764d8b948c48d3b0bb0bb2264e88513248c630952e2114408691321d42947f1e4304830eb34c2945d85b27a44c4e84d10a19498899182344419464f84394f26e5643c45da4610621c9194652c172b394927a58ca59571234ad3b12304face9d94917b4ac28cb907e55c9b18527a584b897f0fe2464dd4f21a55c2994915f2de53d2b29429e958810de4e49d94b1e2668334b92128d84dc9e93b272cd97f30a8998a2963343352b13654c3f82e5230cd4dcba95f12b554b493928221c3358727aa784e93b4d452c9e8cd07619cf50a799a3d51b0c11234ed5909d1064d4458b90fe21c5da62095a46a8941252554a493d2964c4bf93523663c2855f13e7581fc6b15f21c4f95934d15021d531469597f11e27cac95f2520c15642652b0f2534285292f24b451a4619a9c840a6e4d42fe959a62be1393ac4f87729e9185f26a23c9b8a329427a4e52344c294609391233ac408ad1422464e53d13944c2d4cd4c501)
(k 9 26 0x27a53d392424ec519310ce48c2425953957c4b44a4c53c46691b09195f4e42a91b1023044b8f119aa88c293b16648c2bccd12353c4c57f18a8a81858712a4544a47522609527494a7a3046691e18144c44d312462bc8aa0224226cc513a4f84d95a59427ccb2723342a29c8ad2764a4b2886346af98f06293e334b286115ac2884af63441414ec4c8ab2ca60c4095f58caaa92062a42b19654b4988335232765fd150a343427c0f44a4c10de274198a5172518691561463c8da8972964f4848a63352b0ad1234c49492d051a1a4a49693d2ce1792b40415e57ca334d6f13d15357c9a94d2ca11230a9c89f2ca4349a8f1296524b691525694860d291a613e13e3193a21c274af09d54c5584b0144af224ad1152a622abb8ca982274a59591d4f50a9a2a988cd1392a652c26ca319a6282b53140427c25a578ab26a9e90144c4a4b48a5306424669592624b43150d22a19c9a96736668ca588ab3e0cf96f4a49e93e2342bd5526218a95ac6282bf83aaa618a89a76358a8854d591533d45350911a94853cb34acab9312021666689c95e0b24049a94d26227d131010c64859b12952c2cd1b1215bc2244394b13a44cd302355342425c9d18a2ac274a98971a23c5211661634b51319a404a591b4f44a4318cb15655c898b312934c669312026ac8d96f63c13e288672021a652c3da5618c5596f2362cd1504589953c9e8b9156184789392ce156ac88099a42453d130870cb2bc668b916662a463f83353d29e5bc628a08ab16aa8965109204948448c61468086897f15659414496a02898ce93e09d2be8082ea84a9e1b46295f2929e84495627c2249b1132343356f2521292369e8c64546915922a4a53113d0628d252457ca98c548509146508a09530c548caf96d256256b7895a52334a509e9232b2899212be18c9a91514a4a4f10146af8f125290ac62ee8d9310674ac21d1513525266d533d4bb)))))
(br 117
(br 93
(k 8 27 0x4a44e92d21a4bc3b848cf504f2522c4268811d4c145c23d174f4a694707225e534a9a5229c8095122a55c5588b99a22e9c894a1a42427a8ba5a4a82524a891a82608af11e454b093958c29e19a2ea90aa65b497a2e2945a9612025548a93915332c4b5571294344a5470c158c532e6252519310c111727425529129484274a12124349c8572c295833e2044e92f2ae8b94d30ea996314156ca5965040982968cd21a4e4809512124c5130db92a2944fa6616345c55973266554989612564349689d15e28c9489f22640535)
(k 9 31 0xea13c499160ac368792925c412a3a8f125259c869131421fc32a8e5245c54b27c4b55509f4849d9822ba27caf10a25c26ccd08f0594a4a48850952bc4f45a94219c328f11561fd3912d2aa13e9184f9234a4334af9391fc1623a86732c5994e25227a29c7556c1d446ca999a27d150a725a4eca48ab091a8e8a8b32c223caa84fa5221457ac60f24f4428b525a2844f8af1324e4558892b44b44a44a54752c9199326a45427cad12e3c44c88527446c5892910e5845789d11527a0fe4e92954c2252312958c4f48a9662849ca561162b4558971360fe498a710a4ec6085f2de23caa90d13e224598af25a2749497228e2bea589a89d2961dc9caaa102b78b7a921128d81d4588fe438604204b906d6541eca510e4e4bca9660d291471754ac6f15e09f57c5792d2ba5b4cf98310e5250d1295640fe9599a1554e52109f44c51c22a2952b15d4a4a12422ea608ad2aa46c3046f0a12bc9c8654f4d30948651124c4b79493045186b13d2964c4a488b9821092ba52cd313a096304b308145d294ac2755509d4d452ca4894982504b394f26a3c52108909d304670571e21945a87d11e9c84f55556c27a294b12b41825249f4cc5581026989d2625544f9354ac9c9720565792624ac6991b2cc4acb92c4b88ab1e2524338c113266854d2926aa389093510a29427490a56554568ee12112945c9893e162aa82c4c11315f42c4949095444a5ad11a15ccaa562b49c93514a4aa5e0608a4a36598692de4cccd13e4d501))
(br 105
(br 139
(k 9 41 0x13947c0a547c9b88faaa588574a994947d4b25a9d8b1af250416658a520855644f1492b225827d3b4845bc6f51f5944ec344ad2ca57c3f9612524d447d370ce4ad150752c45a88512e2944c86d1a224c4e9c947cc592d35e63c8798330e13cb095717226e2c56f0861fcbc91b2ca4349495e27223e8a8850cc4e45c9952529784dd851154ec4ecb1115344aa92b21a1dc8709bac65544dc8723e2bc868d628e29c52d494f45d81643b8b311f344811622b447d3913b2c65949a90f2565c85a8b914a248b996325653840840ab29e91b0af0ca172256a48991621628da2a2142365894ab683b9760439169c92126a4ec2f8b315e4bc5d9e2434cd0b10408b34dc8699a584aa8b3a6a26eb189913a46c94a0224229a9b95f0de28e9a8aeb3226abe89095e55c1fc2ae52cf113a13aaa93516a13abe84c8419723285696616a68a3e9c89ba8226ab08ab89d15e19460a7a26e51cbd8a12ea554a095f2ae26e4ea0227a23eaba5e07f4dcc1a1a4b513)
(br 135
(k 8 25 0x2a6535312bc44a5267c29d632ea1f415e9da6e0cc1f4419461944088f09e4f8c109793e1a4f50a521c5d4b93065646683c8aea524e44ccb92ca454585552a256c4a4608b9132405530b919aac8274a50a72e458c7f0ea404bba9211527454d1f3d4b31291291021f41f4491824f91b17225e5989596f4cc1024f9261ac438bb28e60cac8cd42426e4549ca3e4d4958f50af09922a1ec4687d23ccd0a121c204a30af4bc2045796222a5d43d5352e252447858ab24bcb908f5845c52d07f13756c998bb25e2b29ea620668b94544dcb125a9d87f176b7828cb91ea184358ad0d22344795319a21c4547525a4bc6503a95e4dc3c86928e5b48492f17229266a3614611e4dcaf404d1)
(br 143
(k 9 28 0xa997d1392c6949625245185120219425c9918227652c5187b20428cf106613a3e8b3a6e1827a88f27c1429484588d946528c142454cbe8f51042c41b94b1ac52c258989625c8b29533344dd132b22c615d16a9593511e1e4aa85c9621e841a2a18420cf10933342567a909196564970fe67c1e45c83f99a2944e8512b420c668411825549a8b12ec1065882347f13a568bb44c54cbd91333e0c14244dca997510212cf519a2e2ab8b905d9820de5686b1462341f8cebb8998a519ac886456320c25c89a7608e0ce449294ac424898949822b46696a15a659162769c8af07f0529122123f8898ca454498b50a52043e857aa63c83c48928c4788993a15e44c2bc9489d4dca98932c43d4c127d2113730a4c4264f52521633d43b07f19a288a58cd4242b52f0b925c2527a8a51324dc848b90ea9d8988c11322e47a90914e4ed591370fe2ee948f1236338ac8788cd1e49c8991392e5131091ea2945c865a765259f077256809660990ee3589f0890d252c9787d242524a385087915a4ac908c125e84aa615e328230964ec15a2649d89da024e4a391e668668822c4519130a31212bc0ca23c498ea5342653b0973d4908579766683353b0be408235494c41f4a98690614846683f95a15e5da1205f2c666890a765885342bd39276405672f689833856d3b2bc978811ea44d354dc29a5082eca69429097113d264c094b10928c424cd0cd2124dc65a8e28ec58bb8bb0d232d310811091a4ad0bba1251c4485f1e45885a49ea8e5c4bd8b319b2c5132028d819c58991242554578b25dca993b1120d62c6428930f220458c8b09962c19c892124ed2b055c6b264b78372e24ec3d91a1262c45f12b27228e1ea959322cab899f2762565893725c21418c1d8ce2385896623c5e49093522a4ecad2e4d1)
(br 163
(k 7 26 0x1775b51b1724cd2f29a3d480915344af94934e5844e8f12a61a2c584991e2263b9632525bc63d3b14a25e252848f12de5ecb895d2a61eaa49632b225e454949592569893d12f2c44b44ed2b2944bc1e29a909294a30a526a1b93e2961729796325a404509092262945389d1e24a49d91b0ee23c87)
(br 151
(k 8 20 0x1ea09f52ca889c859a5246ca9a7a1a52b0fa3344ac870b69ea252ad9752823349c9554853716a2c4ba9412f65fc3e88721233459b3e27a15d4acbd95325a2b5292bc13e13ebd9214acaa90919a5fc2195b272a482c49f0b32b5330998f12529097609f3d5351331664e5130a514927656c531262bcb295914e13b4e4ac8b92b64ac8919a55432a1a5dcb891b21a27c424b52ec4c9371092765b4248994e42053117144c9584dc750af2ecb117b1944cc4cc9c9769a8bf90e2725c89eaaa3d4d1)
(k 9 25 0x2fe13e588528f21ac519550bb54463c872ca4548095b10125655c78939176276ac8a313b434565332365ec6ac95ace12954c25d21424af1152621a25797207f2e49d88f09f4256305688b0c127d21082594ad8439a22bc358a33d45fc454aba564245c8ad115344a088f262b78132578ea2cc8693111521c2652b0b3534808539010b54ac65a76256b799a16715d131d309d95e4c45c8a52ce1950d09715e4ec4c91316222a808a33443183a8af1b440421d150a61ac94a5616f34490868aaa2ec6716f58c2765648495e4d4448b92620ea4c92b0d62c4319291ea2948996f2b4af2c62ecb783329a26499959094a42848531334f4344a32620931a4b10a11623c4a514d6cc3d45198240467c5da264f89998318354cc98b0a76256a684fa6a2925a50d1151ea4ad4b2b22c64d4ac89359427c3d44f9825845696726aa8afe226162484a519a42427cc11322e414cd12561633d58710e56c8b09f08f404ad86716259aee1012724ecac9314344ac99b0a524b188da6a11e5984ccb3939256d99a213e2524e4692a2908275630cea52958ad22633a5d89594e5544c45c92b2c414e66a021388693916a5955709f2569e85d85f133344869010cd594948b906927cc113309f44cb196729a524aa93909993d4252b13964c4cd1b1392cc8696f0cd40444d350baa02988909674a44acb905ca26b284f84fa427a8fe2821467a92916317b09d312b18ad3d521276724ce80be7a89f2ea4ccb6929484c112119a2586890e13e9a8908672e44d5310a71722b4b30258328466697b2ee4ec4f9168a85789093b16246c809a262cbb89d8da2ec318a51162421d48d9850da4ec5d90e2049a8b356d5f))))))
(br 92
(k 0 0 0x0)
(br 76
(k 0 0 0x0)
(br 93
(br 139
(k 9 25 0x11e5745322a4855317b06c258ad33e27aab83326e159304aea461624988708932c5bcbd9210874f48a84787d2c410d3733e64cd108343c454499232740bc9629192b292448931755a45752f10e1534f52146c1629198923e4ac2252d15a5749a93958c55c51c65a7223ea58689392da4d56325a12f2ae5e49aa5a2ca4d4a595f2ba484a988f2aa3c44ea82ad8154ae96104e9126594b5ec9c843aae2ad3d04496530256cf11954f45e4c111f5b43055909d1f4565013142b6284b693d314cc9610ee564588809025a4a544c31821a408314978a62c91b54c959472824d44985253710154c55855a5611a5256326a1b48d8899e229c4049514f5e46903044b9022b45291f54c4bcf126a126588409564346305792623c4d91b11b03192e26c46a9224d5315316486913344454ab93d48c22c6889315615e4a86710a294868694e4cd06914712625c304952c48f88d137334428ad16a58409b2ba56cab96514e23452a7a44a36242558b4a561129a8448da16244c9f1131413044493a2421f48d8412ca4ac1985112a508498aba7a23c4f9652fa56c8f8579563069a848d41141454a688da8e6644fac612350456430a7a27aa68a7a42236adaa6236b081a4630b215e49844b4664c4b88da469b85a55744cd10491562fa5a95b095504b284491e27c2248d9822c69a85912127452a920da574669552922d4568a523e484468a126a789ea22a10eaf821e6097127232d4f24618295862a2a182b196d2bc18a48423ccb1ea1069790f53c3149b0af58c5886b29618c4994220529)
(br 135
(k 7 25 0x54c373044d94f2ea46c41881424255311534bc2bcb110e236424cd4ac2189594606ccd82624d94f10e0d266a5614222ca518c1122852b13e7a84b1770c6659590831330a9a364189b25a1f4450b8a1228823d7125a12c5b0bca123185a91512a1d44094725e4d5311091365dd8f11f11f46cf511b28c12aa98a34dc42595109084aa64e44692f11226c8326e28c8734409d1022ea97a122c427cf510e958cd05a2122b95d11e3c4a384499656493)
(br 143
(k 9 26 0x751122be4a48d14608f424930cd4dcc12462745592a27c53c9183325e256669291a431890846c4492a4a450a121425584a916334c5015e125094acab93713a5646698a52887050a126584ea020cd25228d210c62668d96208954cc98632e628c999e208b4241824843a99a21c5a8cb0933c450a9219a2c48aab248c9486091227c8106089093eaf9652e221ca69470c648cbc8a12b24a49c8f13d42049c8cb4d419a19a4a89d0d24a52b1624e4aca62027ab698208cb888d42433260ab24d5212022b27889aa7227a2c45097d1e22349c895225130998acaa651c16a47aee21ccd1ea4e44c523135224a785088913907715d54caf07a3042ad09034b32ca8892542b5650952041264cd992462249c96a5544c4a39393d412e262a6aa6c783a93e1c82b44aa123185594628e10e2beb1843aa65582ad635bc3354f12f4e44257715e958989331530a9a6e6dc9c95b37e4c49992f2e269ca38cd2acbb92355c1dd8f13e52cbd93544c0d2a49712022c4ae835ea98ad18c458908f526a53433847292499331569584995e262898a392f26654caa9351694c49583499a10d5746c2ac9b85594b15527a7a8871494c469c812e2a9840b261ea91844a6628c4dd39454d1)
(br 151
(k 8 28 0xaf544a998b10e4052b25a5942553d314ab95b0848894acb2a9e5544695d0c511b2bc669750c514f075424ca97d25434a42112aa8ab30453c60a1a0cd434f109492a58860a261370ee54cb893910e2ac3148921a9086928e204568b510a5949e9552023c489ab20c15d49191310e54c849590d24e44295513e988a081a4ba9415648999a4844485aa7216a8d8aca5a2724d85594f26e4b44f95d07554c4e4aea562fa4392119957d0926e5649514626c1697d2e21144f58525a1549c88495a434ad8424952ca8989b91b21a204b8985284808b15b446c2d50922622696941214234be8baa6e54c5891b4c460c228afa660b4484438ea10a23d652362a69589f0954041d571075434af11b09cab6564af554316559370894344dd6f2f252c968ac99a26284921654d103e86129215b22569149334908668558929c9a229d3509193d2724a52b25a594ae96d21a19a7895904f9128993126a2c4a5)
(k 9 28 0x1f475024d212364f4564692bc4e8a353c5594729a594318908ba8c529a29ccc9851364a4c111a304ac8ea4a5852aa654448a21a4478b51565345292a5445682554f51d0911322a18cb10c14042aa8492912926c429152ca2b45a87f16221c5290214932a3a9150c14ac4386907523c5250112b246564899562429c99a0af294669e2057182205212ca28c1088d0fa2c44d94207512a454c10a10af15d2b06b5643e88994a28c30a484c52b24488f202142788809020c52ea274af14aa48909625349f0c130602b92a358af93e5644789311325c56a4248c1d4890909828d8609565344382c9e24e4949ea4c414229a44a2652448ccd2622341f4b1182182558631314a50d15f252534318212448b108911b2c4848cd14aaf884a5216247a421d4a692a4c41e22bd215244cd23057a423684b489aa648c6688f2664c428852a121d4a6878a924584a8af2261d4a686d2840529123c48a8a22c412c63484a585512e1d4a693127cbb843a8e65818c498cd4849691b08944c988bba961e28a8a72ae27a334810f5262a490d25640451a6a27212645423d3113148c1d8ea06c48c58d5321c44866850a66a489992107560d090a98ea95891959654262a992b2b2a6890866a2a4b4a69312561683055319a12a5a94115a4c40d291b5611e4695627a334168298ea52c278892460ea5882892348442487124404b2850a922c48a8aca4619a988892042ac8482c8ae5183f8871461141a44f13e31829228d4f4c49192b05a3343788a95e4842559510e23c4848492b7249b02ba423128a81fcac95b0a44d89f10ea988f15351ca694b058a2a9884f8c615b4c49312e28cf50bda4258c4096528e564b494b25a4c4a690144c1268a92125a28c3191329e2264492b1ea1263d5574d41ea51c9a9121128993119a42442499a928d89a9132d21b4428ab0922264cca111a4c44d8c1434d1)))))
(k 9 26 0x668419e212e2b4a98a111234498a662265589c9312c61b8788b629633899ade4a44d4a493d0d14c43f971112554c49690ad48494a3625246ca513e2362949d07888958c2543a96219c898ad1a227622d392020ec2a6789332b2524bd8332623449f02b49554c4a44193e10cc1ade1e24cc4791b2debb8a9a465784b86694b0722bcad2521169c8a5095284b68c514e2745989f4241a24e44ed152ca3d4528c52aa0ea2428a93918a29498a462c689878a6a16286891a36578b329609d9092522347a93e908589134d45091b21a4e8688a996312a484848f509548c4ba725a85783a92a2945392112e1a45590d0ce6684cc5593b23629ccd1533c446c4b90e1624cc9d13b3d44249f1134d422ca50691a22345091314a22a3a9352bcad4dc44c0a268a6653c8d97b0de16c31497040a2613544c419292da8d94f47c4dd3b068a3ea486694a27c27c5a9ea0f121a47d37275470cd0c98cd252604aa95e2c4aa93926e46cc98cd15a0cec195e3454f28e18d6f1022aa335592e62cc4982f24e494a46334508632e654d6f166205011471a22cc538933d422424cd110e5645989d2024b8aa93910627c9695913a15a7aa9623e8987a91f13a44c3785895e296c389f0ce25c8b45c4042028d85791e6889aa2e4b49c8668b34dc4f88ba5222e2366891208b2c44f94a1624e84493715e274f513312652c598b51a2508a489aa3e2bcf10d14250f)))))))))
(br 119
(br 105
(k 9 23 0x4840fe9b93945c1b4871214bc47d652ea11545c97aaa24426c1c4b514e1769a84d8fa55457c9110e2364c8a30a525e5987b0b53041324bc5d08e4e4b909f16a4e43ea2a0ba114ad95f13913e8a85516a6884f91f09f4dc4b95714e57a622a24e4c50ea1123442cc5684b9a2408459322b2be8af0d112e2bd6f2721552bc3785792e2064f8b314a4e84e856902488a8a1a1022b68698a30a26c9593128e50d290949170f64f4368813144d8ad28e264f11311a724c68a723c4a59514d44d8892560f612e2a8a612e1e8a3a064bc1bc47c9729447ca3951112ba85292b21c22c3690f12262831539434b905a936224c14ec1e29da7a3444d88116621c40d472ae26a204388b31ec4eca193a1123ea5e2d41f47709f5bc27d8b2c210e4ecaf95d09f5dcc38bb2ae4bd3109f2724ed0d11f11f27d21314b29832ee69cbf95f0c54ec528811b251cb59430971b29a9411354bc5a8b2a1a27ab0a2e2ae8da26147102b483f13555c3a84eaf221c2041c49f2d410e4e84ea3e4c85aab24e47890d25211f13b4bc4c96f2ca4a49709c926a385352b2948a97228e4ec5694e10e27c948a722a2b4b3078a8e55c9d9531595548d90d252608ab8c12fe17226aab94d10629c4f8531572cc60a3e5ac5851305caaa979530b34a4584b523616f46c564812529e90d45ceb)
(br 82
(k 6 34 0x2522ec449231e22b92f0c61bc43840cc527c48862ada21e52c9f8915643d8a30bb46cae93509f4c4868811362cca3847caf262b188d96344c3c86c90305d2ecb90b92b4434a711e274758b5)
(br 93
(k 8 28 0xd22722aa34a260c127c2544e44aa621c4ab09d24ca895e226b28a39721a20dc972664909410a327c9e9a20ba9c87553c344ab2b28a84d8579372ac8b889a72172318ab9269a81068b95e4bd2907511345c44922076106a194f2b206b254774c419951236a987f22e22c5311e20c4dd5f2bc518b315a10637814c4f95e3e8868c6262131174388ae1152bc7d04e25c3b8ad28e5445192613953c24d3523e1bc519752a25348d836aaa22a3188a95626e0aa2e8b592e23c6887d4c4b90ad18222c418a30ea58c126579632a246cab89754c9b0ab12b29e564b912a1f41d49b2525948ba5e1632369a9311361f445c4d8de22e2ac931176142f25596323625ebbaaa899b2156262a98ada5e4ac2bd1f08d142a38ba8af27c2e48111702cb322544f5211d427d930d2554be98217227c9493a12e45c93129544eb08913625c478478693acb5)
(br 89
(k 7 20 0x117226314912d2365551261bc539730ac875554eb0a793d2446c89314e1f49f25212a4d88721e4d4b0853c9f18a26a4bcae921246a89850c5246aa93105198a2296523e18a4c5151365c82985198a2b28a89513a26c3a87914e3ac98a720b23acad)
(br 87
(k 9 28 0x11626a4984f95614f2ae9a88791b4547b1791740e222d4f27656c24d0f11448c9a94626a8984a47103b614c697f27e58c17236ab21d48793909315617235a5593e06d24d0f1060f62c87d0ea2d4788ba1561ecb198117243c34853122248252c290f14e5c9460da1891b03b9562e53b24646c7b0fe246bf8a1a2e21c27d550ab58c12ca18b193e388b0855ac655caa8a756410e25c2b8aa1b45591b16a498248ab20c16c2490327248858d4f14f57ca348403e926178530ee25c508b50ea24427c488922465188304f8aa78a9e0c455b321262865581c4ab1d44388189327c4e56312943c0fa4983bada58cac87f3c424d1b1062449511f13e54c9189eac6246a78a79722768191b44c2b6908a71461a4a893709326e4f89d92158c8b91b13710448a1a628eb10f32227c455590ab5d4898a30ab17491a6226426c8f12104854f1ec1ed2b1d4c286d08a2d49487892a4342aa484448ea27c279232522b8aa9232362585a52b40cbf88f86b0fe1dd630d91121b4bf92111758c9b89ba061124b88baca2649490d2ac3c44a91724212b484ab08946c8684f52b4a4c51230d94dc44898a52322c29212c623c55a2a6089c915045d394554f0eb56425d312fe11746c9183a85927424a5625624698a3e22eb1826453c7d2749f09f08b9ab14661d39242504a186b1264fcc1a4640c8d84493d20c106b38964dcbf84ba565589a82a84f90e45caa86d4545589a8ba22a259592e423e0725aa725045c93544c45d0f11f25643c2ad550974dc564b516f27e43c9d1132e481a7613f2ae55855a7207ea78a303a95645c2288712628c2c89f12a4e830a9c8a32ad590975fc4c491a361154c49dac612a1d55d13913b5548f1152ca4d421c6d11e5642e9720ea4d5130b9276879b224223e48c9ba7253c12e3aa7643c48d0314611e4991756cd1)
(k 7 26 0x3a87f1d4690fa17c4791b25e5349892108927c1a9552d2234518611362aa2d4518611541121c4479165d4c38190521841c83a9551a43682a88728c22cb904f9725691b22e6884592e2742ea9e94106a1f44d8ad0521049895524428e27cb18ad1d48b9150fa2e43086093a28c4d89114e2d49902d4891341f90d242a8929))))))
(br 135
(k 9 30 0x9f0af24c24c4f97209319a20ca388f16a26c4aa9e4b86696618c0ad3353722a2744595d13e4ac9485ca6a5544a92d015c3b254468a111208c179030ea2064197706f1dc358a190e1c440ccd10327caf12925a2e49a93926d1713513e13e5d5172664b425a2869b8c1a6a25a8191b2ee8b95e18cd108b8952be18c4e88728e2b54f2062045c8b314652847848a0628c40cb909b2044e8cd09557c9491b1153045995d15e4ad310579820e64dcd11474c451868a6622e9584f96615b27a8b8a32361cc988872ba4d49313a0cd51cb93d413b27ca523625214eb087a9152725ed472de46d3109f2bc4d45a4f530a4f49485d94a2bcaca6e1666696709b9b22bc2768aad21eabc87aade0e62bd2d0af5644dd3907315e53c5392d46c2552945c2bcc186d4dc418b315a2544089f14a5bcb387f2eea799b26627a15d312c612c3189896327445d6b2fa3c4afa06658948136564554dcaf91b1664e4408439722369589b8c6274654c114b4a531139172554a1a2e978528af03d89b344ae93523e4cc4683694e1724082e48120c9f92b060936378cb14614e344870a388129c5c92618c56c608cb22c2062ea4f45716f564a39352c69b93f2ba136a989aa3e4cc26c7713729c51c872724f8579032c2544a693d1963043489116a6b440d3527418a4f8811964d45c94a25e13e9e9594a53b05794d25e9a84fb5a55c4d4a70a7574aa8579371374bc468632de51cd106093e3448a89d2be2d4812360f6344b91370874a427d2b2362e4a509494e4dc958d122d3105384fa8e46cab8b94c427d2b30659c26c578c53161d4afa0622a8b9531fc0ae21c9f88d2560ae3ba6e58c378931172e4b085645c87740c9c95d0961bca723618c4099a13129427a978b090e27ca703d54c4d9152ccd3)
(br 139
(br 117
(br 87
(k 8 24 0x13948d3d122454b394f2b65548d92a4ec4786d31a2aa2c69488f25a59ca093b1562527898227a56c9c88f44c3c50309f2d413a5a8890fe6989715517624c4c84ed550a10f29e891a3e2064b91e20629e40c8f12414c47ab60f51ac8308911eb083d89727c106aaa360f54f52b11b0aa56c418bb2de5849e93a68860a1a13d4e4b39572765844f90d1234ac788ab0fe54c27c9313d56c575632064544b916021a7268868a6a4b49f91b2ba13e4e4552b63d45d89a8ba434468911164a4b9)
(k 9 38 0x1fd153061acb789928e4348188912a22c5bc2c89d0892f62cd1b2262b2a783fac20be4190d3441a6554f10f622c344ab1128f8a981b5745986d0520941a8818aa114408790b253c4a8f11690f25692b07e6088b0fa1664e93514a14a2443d8831262249a8811a251c95878a3e6982756b0f64d4458911e25651512b1662ac2cc9d11624452ac21a28693e0349564f445481236224669a22744587a8952d26094f06093e15cb30d12649b0d10cd2cd5b00f64b9a6a988f99a0fe24c8f8432c64fc4888b2ac8689d2364381563d4692a63047890d29e4f92b12b2642ad391125a86684b8cd2cc9c88b12224c4496311f2de1544a9822d45091e0b08d29e8a7a8e2741e496ad213a8f8c5a72434cb0c886922c6997f10e1049e89b3662642992b30e23c4a82a98258c224ab09590d26a2648f88b1420fc3597f29e3d43e89511e4f96a0a51ea9796321a14cb094f0be2648d87b2fe51c4588f1563f95b4a434c2722ae9592e245152462065bd3b0d322a3788a93515434d2f0b326c7a84b91e4fc9689695615aad89aa520e25297225209e0ea4592d276264948830da6086593e0aca593908b4542525585595a4e47309ea52698ad9e225c1fc6999a13e304ad9551323c4ab89b0fe25cb192a2728189493d132598bf89aa8e4a469ac22062ccb916143410d174d313e14d51c9e92930427cad2461ed2b29c1240ea54cae92b21a609350754b41129eb2625a6891527c27d390c125a2856302a93e94827c55196438305292741b4b919a10cbb))
(br 105
(k 9 25 0x2062b42b48110e2cc2c8911761e21ec551a22bab799f27e4f93930e3646751f0a50f2364f10532741bc5989f25c4d43451f25650ce489130e5c82253730426ea38b327e3c44e8d917225c689832ce4e5031212de9789b92f21c2c2b78ee1152aaac9872421364b93525647c4e8659b29e8408a5a6e8089aa1a9d85688b18a4355f09c88f9633444556f0aaa2a5c89b996256b08c515d4f458d0313740440cf11354353b2525781f93b029a7624d1f0a72de3445f09718a51c959e20ae3b812e1fafe32c3bada2a64e48094726a50c6f03b8d2af8102bfa3e3191b0688814f4629354bc153454730f126c498629722d49a98b1fc4bc7b05986f2ba294a38e23443b88127662c1c51b2be3c43d90e25602ba7a315392561a23d8a9a2a9b86f126574818aca0246c9a8689352e44ecf12bc5fc21d2b0a750c3dac61854e4959750de4bc528bb1724d43ca1a6686687b2e61b2868bf92f13b47c3b86c88f93927eb295e5742bc2bc7b584750595371d45698b09727445057a6e2a82ed352042c251c9c8aec2847d372be4bc8698b1961dd5504d4af434408de2c21cc63015c5b4b087f275651023a93b16518cd695d21a6156f05789b1d4f104589b0fe4bcb79610e240cac8d915e20c972940c64344187d3161bcb78f14e4448691326284089d2422ecb784e4f147c8092d1614f5552d6634a190115e5bca39651960c69f92f25a2aa9c89aa063c41422b89791232c3d899102628bb4dc4dc274b09962ec418f112e27a14c3d881314a50299892b2296b299d182575014349f07b15e2ca8686c902274299210554d44898514a15e4dcbf95f27e6584f47121a628f1132438b98ad2aa534448a113624415d5fc7f51c4593b0974b425d6f2421543451f2e411f27c7330609927c7f1061ac1324f93a5746288111621ca38bb2d513)
(br 76
(k 0 0 0x0)
(br 89
(k 5 18 0xcd0de3d44387d0e6274bb136294b191b09719a5c9290f23145384e4a74fc4fd3b)
(br 93
(k 9 31 0x1165640ea2aca591b0ae2b44e9ea3343d48330438822d6904088915a3488d1131dc308818de6092d1262548f121326244cb02b89d5a4489591f429e6692d4e42547306913e3d43f8892b2528608449ea4d8a3ac60b24b4870cd08946c4090d0fa1cc9c9132c6274d108b2365b4ac9630cd3d45095514a1749697212132c3aa521390834d45285d2e43a88fa264bc4b49512f61c1884308b23c53c2e8d1154326a7ac632cba91b1826c82865591e1fcbb86f047ac64584791a40c1d53d12e26c498979370d126e6147890d4e4ba94d1264844dab220632ca50731233444590312e0aea186f02b91e6683b9061361bc478a6055c9526a9c8ba22c8190111226c931032de5644a93916b4d41d49c8ae388454cd4840662989d20648c4489b1211249f08312a27c4e84921a57481921112528479a9554cd93922a1a48daa650c119bb0762943888f0ee2364389130610c2989ca062f641840ca51bc14c2d92327c23ccd32c60c4e5031390dea98819153344189c9353444f88da463c423c892854f03a8890fe1dcaa84a87516c4683a8de40c66a9e332b28831632528a89b92922aac833044916498ab3045949e9612424b46594332a27aac8910cb294a0834ab61968083915b4d44b49e8910de24cb08b7a6e26ea0896a6a2de0ee398832c6584ae9351e2529b209ca7ad4848916aa83a8cb2241220ee2b92a1563a982898608931a25a4ac8c4a6e1264d51f15b6fc1bc304ab1262345289492a2444ea4211a11b344751823aaa98972ba07432c8b1dc304a09571e22744a80ccd12ac49b262365084f4c11964a49f09e9825043896133253ca18c98cb5a458d590722851508f334f50cd03699a0cd352b257447d4d0930ae2ac8992b1222247a9161ea5092d15940c4d49f1154a43d5552e4af)
(k 8 21 0xf50bc99a50d1b29ca98832060dc4344fa7653c9489d93a0479226093944c2f61cd5315668cc996125210caf8a72d61550de13a418298d915d4f21a4dcad8ab3460688fa2348688f0ee07e4895d1b29ca26122164b295d22a56c948836356f0b7a26808a78aa8808d14549b92107ab795f2263649693b2aa644b29412ba3569f9535bcb58a725222cafa7291836513202a182b8751065949a91514f13a4e50114e5bd0309a8ee4344e48f28621a459033342ba9f9153d429ebc887089624558b4a2a4a44a8d946caf))))))
(br 145
(k 8 29 0x10113f3ac528b926e3644c9291821371374fc9986b11e264398932622e4bd95325e40cd11222629ba766894f1e21cc949331722947a97b47c818b51323049f12926e458454ab2a65847891b2527595e12932ca70bb13927c9d9a72de1e4b39371324a49f8d9182958438cd48421c9093114a86856c6c953266544908f523e53ca686893208f91e6890e1a247d6709b9763048b14e5788f92b13a22c5c8cd4fc9d881206ab88985d8a9aaa1ec4889f2c61769c8afa564848182ad2f3044ad4d2ce1e45a95e29c948992764fc77028cd162c7893125e69c9493725654c5d8cd2aea383f8a529e51c5398a1131ea1e4c38a32ce4ec5393e14a9f88b2ae4acb3)
(br 143
(k 9 32 0x9481823649896b2a666c4e8870e63b95526a24cd12b6ab8572025793f02a6688688ee3048d976242aa8572bc44c988f52369a93f27240456a6e28c4fd672acbb86313709107512261cbb901146b188b14e15cb79332bca5a7626a408154531264b8b307a97514a4d4378573365dcb58b32aa90856a722d4659010c60af32c9509c90e6885592e2eceb0609762e4568990560fc5184b9a25ac6c9a72ce2cc3188118a9585389da566984d43ac6985727621c664759560ee479a2156398a31063045395e2046286312b2cd2f07713a4a45c8d91e21cc498c118a244418a704590e658810d14ac318950cb23c2565792e1a6a98b31ec4c434d2b51c2769b89e89d9a2254ae88f1e254d130972acb989103a97660857d13314344ad0bba262d4d392927a1f4b3a7e1222ed2b04887d2624549495334cb312913a2b46c815a9d9a69b94a08944c9a8959b218c4d43263c4534ecc786312666ca987b1692be544909592a609c608812ba0e6898f12522ed7734e6989498a1291ec3face2947704fc7894a244a98d134d4702e94a5388701f4ac83b224af1154f46c97b0fe204478564af4c4a589d2020fa5d89f9292a64ec908932ce22a1ec479a22261e4478811f44709d1e22c61133c5371664fc478d328e4cd3b0ba9a29886e0832bc2704394744c571352b409515e9d87d0f4998bb2262044e9872de528a732c1c44089d14612e9a9211a22de89868a8e10eb393f1322a644d3b16a182598c553c364368a52561542e9720d12ac51c8911e244a883053711621d211662567893513a2e4949ea0689392dec58732665585a9e20dc479210559829497d05d2e4508689762cc5782ccb9122174df8b507e28c5ac2a89d2ac368a10a32ec7892928e4b818d7b2c6294988912f22ec9c81ca7e44c1129089dac65aca716653c6899618728e1473c49ea6a2c69f9962d4978154892ac398559ea29c5989915a4ac873ac9f)
(k 8 24 0x9d9754f4be84b89320621cbeb2a0874f55b1575dc99855b0a156b289893a25612e80a6a30413721c4b9a234e3b811e6890e6682b95f10e3783348710626c1689d0ee3683a8a60ea3345d0ee4395126618b2b2688e22744e53708f0d154cc295544c9085d441897344c29213341dc86a56075224b493940cab14f10e40c758ae95344c9f08d12a154c10988d9255292ec13527cac9852ba20c449212065d88729454c958991827a85549995620c358990ba12e8d8a3182b383a84b895062558830d21e48d95313e4ac4e8c12d44d46c887142334489672564849f81aa1a4cc4d5510f628c818992764a4b918a1532a221caa93d07113d4c4b51324d41fd1327c7589597255c6685290319a0ea9a97613b4e49a84f12e0cd4e444c9f4dc334bb03aa568d85da1a1b25c84ba66689a610d314a7))))))))
(br 139
(br 91
(br 148
(br 97
(br 88
(br 89
(k 5 17 0x318b24e8c125a43cae8a0a2a13a50860a4e21e7895b1351ea284ad04b90f275392021dc6591f)
(br 101
(k 5 13 0x4a8872bcad87914e24c49c9d15a51c46d4b1ea47c4e4eb)
(br 122
(k 7 21 0x14f1068d88f91e1d696841a8e41c4c84924212e5787d2c646c2d8eb2043f9070d61f44d969132362604a39712b22849692a48446d6315e5a8394af1dc2bd150af28e7883f88325a2bc1241254f0528d83f8d21f44d81e9412da4b48a87523c8f97612f5049587d0b19763949525a4546a420472a82594b088f0fa4ac751362b65c83592b13641c3e85b23e4b4788af1765293a08a91b53c478f108f2748f9764bcad)
(br 150
(k 8 21 0x14a1347513a0fe5682488f0a54e47582487f49c5049d09d11e568699e25fc1e8ac89caf2868d215a26a0ea294952ec2bd0d1e2314291611592550f0950754e4878ad6442bc254b518225c4e87d15a4c82aa9e1344b96715967c569b95e42658514e2f21a4a50c292ae0836936179296479532b61b53d14b17625d1f025ca55e4ac9c14341b56139407723ce52da3c9e20f4838150424d4a387f03a1343685d8aa2b420e148ea1424a88798a2c27285089713a2b4790d347c8114b0fe20c938a118a264394b50ee1823684ba722bc1d46046910229c4d84a942248f10812b4e90bc9212d24d49721e5b4b096329a56c528830fa2748f87295a41cb9)
(br 143
(k 6 18 0xaa564d29bd16a644b492e4d49c92132608c5399914b272b18a3ada2565a453d4b12b58ca3877173256118728b192a9c89c8a5274d309eade04914a3ba723bcaf)
(k 9 26 0x4785f11a1f41f43d03d1b43d883046176ad961139434a0836a4e1d25051524a0926282bc9526a57c2550f0aa21e8a897195254579412721842d915095535a71152349a91b53c2d48a91b5b453c408868da9384b8b5314106a79de13513a56ca68e9322314bc9012d25b54f3c492942036a6a3c462a9e5849e90d16a494a995b56405e0be27a9e23c778c629a4f4169350f6234ac8e9132584629ca02893505a454bb1325785d96a20c12a2349e87d24a26cbb1b434d4b0af46c57c6108f1fc2ec1308f13920c17c8086b0fe468c51325644d94714e1785d8af0d221cac9250fa1fc4c8b2236498ac98212a728ee0ee2542489711b0812ec46c972842bc7d0c215e7789d2942d42d0921ac5a8c51010ea4a80eaa790d1648f08d2c63d93d25e5784a8752743186990229c4e5470d352c4d8b183b2fe23c928a715e29e69a1e13a49c51cd315e28e75857ab65649587f25c21eb784a93a5b46284d96a1dc908612963c44b92b0793ac930d32b42da2745bd4f2bcef09313d404c105507702a9591d417c8d21e4785b0da0d28682d18a24caf0b5204242579a632a2bc4d93a0d251c3f87918a2049703a8772c24bc8f21e0b49585b07b1244e94a1272543b87b1042744b97272ae60ad25c368d31a4812722646088d2f246c7884795e534b68204933bc29e2bc692742656308110422a4d54f1d61fc3c85915e3e86305d97b2de54c4195e58c8a8ad2564e43694b1a61848d82090216c7715b2e40d23b8792944547292326a4943a8a512f564cc8492da14f4bd5d24e8684784e9e214153c7725e12eb99390578b625c3e94b2825845397f15a1b44e8bb21e9382d8a792e4e4538409763181d49d4345c82056329a4f49789d272434d301d973204eb0eb3bc56d2528565))))))
(br 116
(k 9 31 0xf2484a52b64942c86d1ca2547f09a5046594925a24c8a8f118215b3041fcad1961ac8d0a52d43c4a11721ca4c861083204564728ea1021e253c4d899102528b53141a40d610c6584a98a3484f9422650122a25c3a92d0c2099404bd87524652cad8691494544a8cb25a5a8b914922a48ca094d27a2d4969829387294e1355cc929151821930a14e49097b25a21c8aa9e2b297840972118b9b064ac2bc30aa629ea58928af58c6a4b512d26447ca507f17221c9296d1421d45a83f94a142358af22a1e8578c1504d31490d48950ea408409823c44787896a1dead8af9ca1ca4c860a82498509960969724b8872be3bc289630ee5043f89931424c6295e0b924c3e9632b63944c84995e25c3592719646824e3a895304838c5272538a53ac23e524b29391d4a595916530425c3f90223457828565454235811214b4204b90e52c64044a9152da2bc4d85a9422e61d48f94b11f51c405816a425d2d2823ac1fca49812964b5271a4c7)
(br 120
(k 9 26 0x2ba4d4a128a524308c13021241483b84544f8c096a5093910a908c11d651469081282b68a79324942d45792f15a7a81d456a5e2647a86d0d2315590c11421d4a393915a24c3d89910a274878af2da778468bb31c22a29d5b0bb2946288512649c878528a48ce5a8a4a022c6838b98a2a5a9788389791e578509a6121204ad87f1363bc4790f15e6b41293a2964c85d92f13a31c778a49022bd251ac59820243c432de4e4b695918227ca3a9e2424b8c12044187f14e24cd3947081194c88eb1a60a51949f0c125e83a921d725c838ad1d6ad8274eb3bc11a59d491dc1361fc9d2363144987720e564a296d12e48456a5a0ad284c708311e2144c89d1de454498c712e57858ca3a9659ca2a4a3c8a78c50932d40f4551ea2b42049d28e0c7284bf89715e235251215043d4968af2024c96d06a54f25e3d453a360f4698af0ad2ec778b359c4bc5ed6729693856899564870a114e176314b986510a29c808d229eca87f1260c712e349d6242b685f5654bc2ec2eca115e25c428c7294204ad0a125e7a8528499810a51a4604c512f21435cf504554926c470fe2da568b28f529c919024e44e4b315e4e81b4793041365291510e2cc3b88515a24c7a8c556441)
(br 128
(k 9 26 0x27c568a511a2744acad8c71a653cb185142096f3943b96314ab28638b5524990b38af15a2345289727a2cc4eb926c42c8930af674950930c45956914903ba925a8ad13a4d52112715e1452ec4c9692c649c951662929089d304102b18b513a2bc58d211215241dc8713251c5cd2f12f4e51f0ae92609e49c9909947c6384a8ad26a24e3589d23e25c6295e15e528b2a723c8408938b796a574b190f30634c4b8b313a48463a920952ec908d347c6116729e21c699024bc869352c613a3ca9212f5259d2ba2b42b5650ad5640a7295492d2b98a498a1025247727213a3147287707a25cbd9392642b44e8979824983c8728d60864a8871765a4ae88318a578ae829e529a72b6c28d32ba1d5492d224c9197b2722bd211a415915e248a7304868e526a12a498c705a164348b323e5944e8728b521c6284e94a48581030a7a2d42745387709520c4f46b18a2d419ca56042547d10229a3c87513d26a51c27d492564e48794d2fe2b5c115b292ce8514554bc5144bd5b5946644bc49a9e304c39391a660452449d4f15a12aae92b59d7313d16651ca689f12a6049590d76c2cc2e659452a9e9e92769c09553c4091b1dcbf8ad2b6b18578bb14a23c63a3e0934d45a53d13d2725a5732fa18234d4d13d32ab691b13d54c9789b139314ce814a93ae634c58d871274bc53d1b2a6a4a4212a2425d89096a264529651452369784a98204f16a408f227cd72842d49a88789f28a46c3b98110624cae86527223c204970829e9590e51661dcbf95915a2348f90e2bccb)
(br 82
(k 6 21 0x408fe14e58c8f9760b6b88b512e4bc2ed3915e1d8552e6564c68e50971fc4e8d748427c428e509098e3951f11f594288a116a16c3b8cb15e3c8408a718e524578ea0492ec3c8650fa1a44d87f13a62899)
(br 96
(k 8 21 0x58ca493d1e45249524227a41c9195b2baac9a643c27ceb07a5641692121a12a409610612e429ca68729025745bd492361f45c8f24983b8b18a4aca3c83f92a21e5092149c46c4795e28a1ca3e92e1021845a89715ec084987510408c498909a60fe4a8a70a758c394b1ab62bd1f0368751ca434ce92d1212044f0aa49cc096323e0810c215e3286d1247299523e18c3a8930724b4952c22ca929762920fa1245d981179484bd923234be83c8c6a423a82d90751c8684ba4a242ce92b145595150d48b91de4848a94524a2789512d16a4c84aa3e6049d)
(k 9 32 0x358871a49691f05a0e4568d713e4e886a5e24c628509de2cc7287f3220d220e758c722a2c6a489a95e4bc8f94922a26c358ef13e2d44b88f98e21422a3488d23c9c9761e446c699262e458c918f51d6539421412c635d4f26a47c9c8ef14923e3d45097226a3d5610d74f4394792743d4578b91490bb292a0ac62d4b998d27218e2e42304a8b51a4d70b694927a614a10a16549d0751e47287211a25c2cc52c8a98e2921ea6149aa9e2d46397625ca103b3ac3b65d8d76041d41a4ad11a3c8a69caad8b994122a56c2ed490692d43c8ad25e32c9e8d70fe29cc68e549c62a421a64c825c699420bb2b635c9e87905a5c43a9420af2be54ca58b31721e4429428d87f12e47c7288d8bb1a66845787f13e3949d2929084e96a3144cace11a39431cd35640c723608d23c9391513e1f46392a34c1a4491154e4b985548446d2f13911e31caf2ca5149283496a0ea4390d2844bc85063896915504a3a9e33e8392b23e4945053d0a7a42b08176a09452ca494a11b45044a81207aa425089510a4f446ab62cc7289ca1a27c9d18a264ac87f0f2288142758f204f46c9689f23e2542a9271d625c3087931a29a7287f4840eca7056d2111e2b2539272fe58ca29491425c9472821d44f8952148785c95a1726381ae5cc4f53c758c72c62144b91f0be4e8538c52921d48a91f13e13e3f85b12a2d44e8bb1ac24e46c979491ea4b442a420bb13c9295b1eab191f14f25c2f8ef31a5fc9594728a5643f84b9cab3821a5c90a18d53c1d925196434bf92725e43c970aa4543a89516a35c484ad282274758bb21c17c508a70851ca9782fa3e1843b8b514f2ec3a86b8531fc35c9513e10a5689d1632daa0853a1a6983e852ce521a4297118e314990b99ae69cbd92d19623c8f8c70aa25c5a89f1ea3ac938854f481)))))))
(br 107
(br 105
(k 9 27 0xa114a408f22b44e92d0a59354547f14e46c5c953284358a78b90ea2245689d13e498a7a5a0a1224a52b213e53d2f4844bd0f09322a2249689d5bc4c8278a11722043b83aa2a1422644bca71e42549d14b25a9082849794512a539155745648789925e4344e92124cc108104993e194c089d1722962e8a49152541a52d3045283222a2644e8a710e1ac908561722944ca7207f2422b44e9162044a8770690ee5088d0c11724981a4b91bc30449a5e43c610a1050a4208d305812d62a61985d15a2954f0a124c12a348a54b45150f0de5943052f0d621cac9761150fe9088928a5649e96f0d62343a899126578b19452ca2d44f92115d32a1a44c93512158ca29420d213cae95e09f2d5590b993a2da1a4a12b2595394040908ee24c4a87514a4e92f2b2a488314e5144c8ad0225891fc9796302f54c1f86d0348fe1b43a91526a1e8a493a1891fd8f09d26e58cb985d2424e45291526aaf84385d25eb28a98b79472a65b4a6a920c49c85d1321d4b99150775945389e508a483a8468ee509820a5524608a71322b48b0284952ca4bc692b230452a5a08924216c0d98107f254a125a4bc52ca711622a254a696514a4bc9d1264f8509494941212ed4f26a1dc35890ac6594a296d22a12a808930954dc4bc992b2494af3c4404284bb2de1ac538ad14a51c9b94b2b2234cb)
(br 73
(k 9 27 0x1821f44b4a120226460d590909592eca685554c1552f095202a28b9090916208a790e1ac2a4538991e42543583490e1e44c93a12a484788792bc21c1949515e1ac3c8a58811ca1e4c387b13e9085789d3c427c8b2022d857959116176a08cb1de296978ce09d52c90b4618252c52ca91e261d7307d0992bc5c8810eab68194729025845d8950794bc96854881284628979012da4e87b12f2e4292b292f0f61d48a89b25a25456ab2152578508a70c2102a28bb13a24a548c4a2a608a989530663c60d812e65b44e9e2878274728991021ac9785d52c338af3d42e4459168a93a5cc3d9990fa57497865204564f50aa19c968ac8b93945d82a53514229e4dc8386d3328a8e54841a4549590fe1e44592d13e1ec951412bc2048904a9521e49791a1766283d43c952284990ea15b326a59531b54bc3c8a48aa296b994520e0952a5590a6aa6b6835a4a152319e20e793a604292779162bca08e52a53d05394552c208af25e56c4c9210a58ea2649795d09d2358314b25e29c690796641852b28214b2e4628a125a2bc4a8f128a4345d304eb)
(br 65
(k 9 29 0x861ea534629212ba8da9e62c535451215b464d590692822341fc3784113d2f2578408d65956f28a0d27a834ab22dec397616f3d54b1391ec0a94854115e16c3a8a51ea14f2a656c9aa4253c952ba204838c122a584929490c51ac7aa820ad9763945c8c1484631011e4a38d220217619b225ac2243688f09519c7b1255642bc8394727c22a5ac190b63d48d1275945242543587911671cb78670ee16db3036594b58a48be1ec4fa96b185480721c6dca28a6ada242cf8f529697854d6325a12a53d7927a2845654d22a16cd18a70f62d62d65394d2363945d8650961ed4b196878358951321fc2e8c507f2d4174c113e049254a28530ce26c7784312f08d1821d43792a434890fa1b41fc3589f112548909725781a48a8950ea315491123942a4b51e40b657857ac62044d0a91e28785d88f21c204578bb21e24e5b48a8f12c653c951de3025480d4a905b2424a8790954bc778820b659d6504316a439420c113915f2fab18c14845c8d22642695905b59408d871de24e4f88d05b43ca59162f205b294b79470ea3945a91518a2851b14552cac88732c24223ccc9870be1fc53c8b161594a90aa2d43a85d2821425787b25e15e4f82d90221c728993d583)
(k 9 22 0x3c89c846a7a7594d1ea274136578cb07a1843688b057ade3587593734a174a91720ea608e548458cc98cb089565830e38fe4389e8f51e2314b1a8e0d63d46084f28e394968969de0fcc189f196a582182bd9725a75a5e1161164e89b43c292a085352f3c41523495d29a1b44d87f1ca3143aa422425090d12f2422848113d24265832921304bb0cb14514287a0202192a1522d5211a42680cc34a423b89ab062421fc17c478c11d65046910e50853c5a91b26a909ea07f2023145684a94222a608d21745c84a932d6956524a686b13623c8d8c525a394458a50ea405910f116a1fc525011723d8548b91423c95908f5941744a88707f0c13ad21095102434b78da1823c8609323945c8529520a12ec4b4eb58c2d5730eb07f2ecf50449526583c4691525cc5d8cb22c28aa489b0ee0fe3d98725e80aa60c124e9092b25e5cc7289516a16c3a8a48f11828a8c52024f8978a981f976348a70c125e3d85b12f10e5643c85b1323b8ac9e216d54d733462a6c18cb43c63))))
(br 105
(br 117
(k 9 23 0x2925cc1d2c087927a5a48d945162a7844a5a162658508a59121629e84f4b15744285a8ee1624c86514f1470a75c54916224cf10e91e258c3b89922ac6851c5a4a4912634598b553c868850b14f52d1495149f12d1e25bd8f07bb125c817a5e0491e252a6a27c9e98522a588a9aca2141d4b514f16a294b293d19c1ecb292d58c1242c4f15641942c48960427aac9711e2494b685894a504428b20b13c4529320b15b4aca5e514284339729c80bc58ade2542842c4591fc368930d61123b91b0f11629b8208b52364544289d0ca1dc4c8750a558d8d05a9125649e89319c5c95e04a962c287514a504a992f0ee5844f4978650772bc9f22a2e24e92d2921265ca420ee13e1d252d490f42087f28a0d2116a3840926278a3a5a2962922963c93e4b42e8b126e788cab1a1845c92f30415353cf70588fe1acb98a752c1722241783d096514a48be49887173254a08ca8ea30251c4993e03c94229c691722cc3a88b12a6081fca110e042599490d625442a5e1dc25412a58aa6578a58529815bc9c92f0ee524a28854f41a412c2744a98f2821d45a9651a4a117d5241a4190b50b42a82854b0b557595166116284499720b1284a53a52b12d06913a5c97124a25a9e8a78c20fe22d652c21943c8179265142084990229c274cb09d1dc1dd41161214e5)
(br 92
(k 8 30 0x8116223412c9747c43841874a3ea39610992149087b8b286725c9786b16412ea78610d621c9096124ab889d058a5a294a2a7220e5389a8d6274198b121a2a8a725e1ec29e2aa7227296841ac22a68a895aca007966a780e162a38231651d21ac3d92f21a2585984221c928a7a0e5082c4968a10ca2253925eb98958348609ee0cc598349422944ea9e1ec908a7a5ea488f88111f484428232b458c4b4284f722a514468b58e95254f0a55cc5148514e4bd0f0608f7242a785f0c65b45152f21a2ca21c1e9622149292603b12612e24c5f08e2043288fa4251429a9e1349b9610644ad2963a4a29530ca2954f2c24dcb89210d69684e90e06e17cb09470d621d631812143d8a739418f484c707f3943595e2c608f9624585f05613c4b8d21066388faca23e12cad14943c43c5692607a4b48a94524a264439654e42b52f0b143459822c4986d24a1e4b12c61ac5396139454c850b12bd59)
(k 9 30 0x1670a122a54c4b89f25e5041fc3485086925e54c8a8872ec952ca0aa5054510a2024c82b44b9d221c428831767283d84e9d232848469112404b502194509a508ba12a514b78870ba1e49313d0a1484ac8ea14213a22463a422143a8992941425d83f86f12450a7212a2783b8ea294168b51ca1e4550bb0fc3d827c550da4483d09520c07914c490f61642546d06d0441683b2ca3949709f4544995d2c425407619c3795d25eca9766145688094231c3d83baca2d43288528a2648aa36272202584a112620cb890f0da39495872af6112978c70b126a5249687514a4bc4e8c70b153427280892504838a9a2a5a43c92a86a9e578610b18c712e2cc9a84ba9e67c97a3e524c088725a21413e4e5530952ecb194d0950b15c46a412a4483d9625288528a504c78774e45c51514510c8d854c770de19c4b8872ec1531dcbb0a62949d14918547c5c4589212c64a85a4952c6ae87709546c830a50f25948a83d9d20bc3a95913a484ad53c47c294950418d221c3797632a3b94514f5942c5150ca2141949d0d62b449ada29e4845098e578ae83496d4e4a28931455aca484293a2826391b40447c4fa8e788b8963112534b292f10e408c1)))
(br 101
(br 117
(k 8 17 0x1d22947a95928a13a314813948a8a09121ca4685493e0c65080ee57952394bb08b2723a82c8bb21a29ea38cc93e2be478812365886911646c9c8e511a2b2839522243a84a95f3a417c410812d43a4c505dabe2744584593e5892629c2789d2c48696208c2995e3142542bd9d224176579420b11394849f1e41a49b89524a4d49c8b215e9691b0ce24e4e449c8f09d27ce90b7a4e4949c95d2b22d49b8af176314e509d142a2a461ee2746289c96218a3a91b2b6524b3)
(k 9 31 0xa92d62c44795b2ba3dc7282c42bc4e852a429e8c5404ac92d26a0a9405710a55fc9b84ea8e0af5749a94d26e454968a90af46cb50871272bca105950157c4f5674e4152809ca05e0872bc3e88b2728094723e5644091b31c27c46cc688929a1ca49c3589f40467caeb2627aac846ad624eaf8a7a6a2e250937272578812ed230b116515b090a9e3944aade47caf14721c2a55902bd5b49ca3962918548655ec4849708b1ca5d90f1ee29823c23cb134214ac5a462842085389e17c8794918ca58418b3a8252c4e891902534c4a8a2820a641962b78ae8972542a4330b148ca28468bb13e50841a3626e4848b05d162cb84853908c23cc70b147cad95e15e7297f28e2054f0c627a80846caf21c14516214d4f09e1ac4e8751451646390d1ca5788128e18cf70a28534b12825d95e26eac858ade5fca390110218d6d296a981624ea1e31c8f89f15b28a564a991f4044b8529ee598930f70f717cbf94529621c9384f14e2144b92113a31c5782181dc4f22a0fc2486f152234b10b129445565053c4f48c6128a16953c7b8a712e57c5a823096274a29271a42bd4113e0ee1bc5314f13e31823c438772c4932ec2bc6704e95e52c2f89f11e4dc269351d431c57ae63524d4a594128e2944f9452b42341545788f0762d4b10ce194558c710a25c4e9731261842c4ad13e448638b50549ee19c4989712a4182a54f2b44390209e9ee53c8113e728b33d429e27c5895b16a524b589715e938b318e60cbd844aa643c20cf729624ce9))
(br 99
(br 145
(k 8 21 0x31a314448e510e1369e8bb2724543c4850a2ab258c3d88125430834a0229e5094110146c2e4549152e23949e8612da274628c0a02204404a505488d13a5791514a2cca1176908969d21012e66053d28258c3a54725a302508a94f46088d161136b18b91d251426d4716639426cbb0e928e2e45287890e968c0b3a25a202d6ab213d574c996f166274a68e5172514b192d1e2b2a9e4352714706115a2245d9424848087b26a5849e9413dc0a6609390af2a4a38630ea254308811214b44c87295613e0fe909421394b48b08f1365d862890976494a39e2272104c09152ca3c46295f3a4eb)
(br 89
(k 6 12 0x2424e83d8a91363c4f53a483484408f115a242528fe1524554104c972628568a51654e487a4e2720e94ac7f2de23ceb2849c90f2ca5b48f8c514a264ac8c11d42941993711e47d01)
(br 65
(k 9 29 0x5640fe49d4f28e4494b1412ec8f8549ee2822849296126a534a391f16a524ac8449521e2cc9ea15233293941404504cca8a29e3d52b08d0c50f6959721722a410a34a4228a4f8f1322314938815b4242184f511510a4ad1f13e52c8a8b90aa2143085a8ba534f50f6254204f118a1e87b87f16c2e49b08756c3c49095e14756c7291a13e3c47509ca424aca593d22c1ea4497b296534b68c50bb1527ba821523c44b8952965142e51528256cc1202a9834927282494448c4a0247c8393d2567484544ac654891549c95323627aa295e22c308e50d62ec504438ea4b43a56d14112752413e508b18a7a7a5791b2563dd8110a15e3a52d08b47c53c6092b29258c7baca0fe61cb18c51eeb69531272022a5450af1d278850a96348574c12a62b44b8852964b42ca2b4af3c474947242ac829e578c54847b945296136749071f428a0c2508ad13e7b9351d25643588f8a991a908959ca1826297218a14216a2e4628d223c3a8bb11a27d2709f26c1ec4d0ad47c2ec4d92d0d641c9591f1ee3e90211227c2849e8850d39ee23cac95227c4588113627a448a59e23487b15e0873c49093d1ee46858c5694b484ada820fe1747888f0be26c5787b10e0d27b8349125a8348f1136564b093d13e4d4a49652561ec753d58309690e27c5c8938e91ee50825c8750499)
(k 9 23 0x810c54b4295210e9504204295495143dcc11452b27885c8a51522045d20208b2bc5c93209b224750908d22e4a114f2ec2bcab139052a42578a92ca304a485794b4ac1a4bb0a0a420ea7494b1ee2aca13ac3c42c652a8a484a5a3e15213e2ec568a1484928ca9412928a8449e224227c752ca5343c54515f07b47d4b05cb2a4f45d89503d284549ad29a198176508b9484728ba7a84c9d22ac4e88551cb795b14f52c548a5aca1525d8749ca13652d2703c8991424dd4b2941423387b9ca5c8349412929082e5375641723da3e0448d23c45ca421563d9471ee2ca7285d2b27a853ceb18222c3d8728da3147888515a2fea28a2a4a5cc9b9070b947c2929094f3d4214789320f69393e0792425c95b10e394568ab21e1365d8f12022422e48112150418a788139760f558ca91594041e47ba9e13e17cb90b927a2745d94b0be3d4479361ea4385fd21504a50a91723c4748c11560cc7a8ba17226c3e8ab2642844089b1d4484a793d13225cac8e91ee21c5588b15f38e1087291e20e1363a45c87e0f27894f1321442d85a9163049f09b0b63947b01f8fe27c3315f13e1421a4a507f3d4ad87a9ca4544084675aa63188d))))
(br 122
(k 0 0 0x0)
(br 89
(k 6 16 0x588369ee5c8870b61de4687f0c522c7887b9521d43b89693e60859033184908969e22e4968f258c3e91526a2743a9621274e48b099284468a93ac2a67ba3e1e2428a5)
(br 96
(br 117
(k 9 23 0xc292a664a09763145c9450f22ac504f71161634b4a4a8e4944b4579d22ba11a5d9691ee514a59ca1ca9083f89f13a0f24b5470a22a41d48112d12a25e3497612a4c8a989f17626c4085d12a264f7147176588348b1962728c614f52c52cb793e2bca495f2fe13e4946282d9022ca7299f0aa302a3852ce5292b984f54b1d41d49d54c3945cc4fa962ed2d15d25a9b8ae8748f715d57d5315e53c9798f4ac1d4604e525e8d8538ac93d395210a597628a9598f2b639433ea99812fe50497aca4dc90b4611e53c4ca967292f0891d42044482791e4f80bcac89e5c8a583958b13d2b0b95144ad1b0a39952fe4bc8d94531e6ec5b1cab782d8c21072962d8b13c419c9d02f2561b44e952179224548392ec5645c87d4858315d0813944a8b50bb154524750b51ca1f8bd98126e5fd590a6a9eb98a4a420aca9e67c9787515e5ec9b97f13c204bb4b427cca8e507d2e430ad22e65245954f5bc3945c92f13a4851b03491e2ac9588d1021744ad4d13aa285c9372a45cc839e2c992649c28464ca2af23dcce97f24a584af92b14551c5154129a27a9389d15d58c4f51b057a7a534b097133e3bc3e8b92fe29cb18f1306968184939992c25c54f2567489ea4243412a729474dd23)
(k 9 28 0x14224649c1844f8890ba1543694529a152509061ec7297222c0fc7289712a48cbb0ea2c413e918ee16c5243dd63282c09612ca4f4a690f2f64bc9b88dad25755324222a64caeb5216546c5893722a4852315d3265ec87ab212a504a696302da7a564af9631742349186d2927b92f15b282a98995145245645ed7d60d8f0a293d26e0cc2590f0ea484bb1321e47485dab245813cf72ac29227c548e50d27b9592363a44b96b1624f4ad88d93d48c394524f71322c5010bc9caa2880a5e2f287a4e06522462971162162728b54b41ee77ae61655244f8ef24a39496893a8a56c9b87b1165c95e05d9695745c89753c458ab0971ee56c40a8a4b4a39372965cc48cef0b91ed1f0ac94f06527a5cc80a4e5345d8b51ca1744a8813dc5887711643c22cef0b61d4630a90ea2d46289711228a43c9525622c2e297a1a4544f8f10812b25c8a789b8da1dc4a8991024d85ca420b9176a78771ca51c5089b3068d83aa5a29e5154b3462423dc9e92d10251c45a4613d3948788114e27ca592528e274959415cc93))
(k 9 33 0x12e5085ecb10ca5042d89513a3c42549707b294339de1fc4c8810c622c5cd1b10ea794b0ef43cb18ab1361213022484b1562ec3bc53c810fe25c4387b0f22c44597324a78858a8e15e74857a561364c8508812e40f125e9c8ef09b25d2d14d10e56c1ec7f13658c559422a6258771491724285093a48407f54c979e25d8c62b61fc3b86919c1369689082e47912a1d47487d4b4428512c22ac4e84290215ea08bb54c3b9ca0891023384ea56282b084487a0f23c4b104b9624348d87f0a2254558af13a2149c869394144589325354f2ba56c959471324549794b02562c8f25889925c25d612924dc39581112214208978ce1444e9721621e2979421ca3c453d2d13a224509493029084e4f112c48452cf11d4564a783c52d4bcbb24c4f43c53928e3944e8992364b44f4b092b29e58ce922a2141629c8852e439521176919d602e25895e4aca3a9e3956f10e46cc3858a1e1e2b18329363a44089916a52c830459e204a8a0912204bb29a788870971eca52363944e85c92621e3c852d4925a2bcb688b0f656c959473021e2ac8e5282758ada461164c93d5142543c458c49942a2a021393acad891aca4bd27)))))))))
(br 154
(br 128
(br 97
(k 9 29 0x31c4b8a7126184a084f8c70ee254ae89314e349813125e43c4408670f229eca9d25243e91315e0791a5393025141e44b94a6389314e5083c4af21eb082bcf1052184598952343a4e504f4752848791f12e35c9d88f93e29c4987f12a514328748f121e1843f902604b09a60a13c4bb03c5713a4b505791a1f43087f12e2545a87918e1d25148112434c234f116434c8a96121e32ca492708125c498584792d4124bb3024e4578638b515e234268bb09221caa8d316629c499e229e2cab22ce2929397b0fe2d4ac9150d343c598c72ea5e50d09509722a3c9812724347885911a688b08c721a13678999312124908b08fa5e42c9953025148993a3822b43a8d1136284528b312a20c7044e98e075274528c21dc3b6a290212e4f4a780e14a5a8a29711e43f88f87f1271a43593b0ee1a24988114eac81d410c7f22649c5789f31c4684e9021ac538930ee4ed7310f1590a14bc8989549c565154342bc8f87f1ca1dc5097d12629c308aca1a2748f0b512e31c8793b1a658c26c7912f284a294714e24c56c528b314e24ce92aa604f10770772d4d72641fc12a2495e6d4ba95d2ae154b19210f20d214eac89b3c449c1649c9e247cb082927a2b44d86321e25c3c88123c12aab96315e18334d392eac5817647ab2254409a20d30d23b9810fa254990578a727a26c56ab22943e8790791e24356113225d9902a9631dc538631a62724aaf215e2d44a8973a45984782495e72824e4a9631329c8f1274b1)
(br 107
(k 7 20 0x1ec508ab2f626e5d95e0f69794744c4d893a924ec878e513927612a4f4978a1176a49132f60aa27a35889aba2845a90f2bc58c9916115672906226658a489f25e434578cb5cc10f1a4a924ca0a4e13c4593728e1fca793b13258c9089f0f6454538d6a1e624a493a14f21c5784e92a5749e8ae96a48432849a7627a87959089434d3)
(k 9 34 0x5d8832424dc788672ea5ecab8ab0fe43cb98418bc86514a4e49b96b29a3a49594747c2949b17526eac95f21e10e5049095b49c22d5706b13664ca28b62be53c8f90f5cc3d98e21a26e4187913ec18418d622c258ab0f6638a09e2274528591d22a4c094534618e4c9730c39371570f22654f2be2ca8f83313e3dcc70509392b22941f89b1a21347b98e1063f8991521646902527435a460ea9d92f083097434b108f2ec4695e07ea4844cc7136598770f70246588e95854f14f3dc53d8f13b6dcb58ab8a65f4b395f13a2ae8695e6acb986302bc46ab6176478a50a510c2f89f1611ac56d7f21a33a53a46938578872ac13d5652361c2745491f2b225cb30af29e27c54927276275451c332615eaf8bb13e2c25c44094553c59d231ab47c156c9a76898be94f0c75c4b299d15f1ac1e55723e08d2be898632ae204aca8a29c1d458ab643472d8b11368ca38ab2e6bd8b096b27a31cbd8892922749397314e51d0f32c1762a47287b89912a2b4a297326e2acaf3445ec8b1e243c930938b294123e23e89aba102ca9bd0ad564a285d30224e4c8a094a55c49c2cc294451362d5130fca487ba1e04f2bc43ca51ecc711f2343b88f9622c29dac61322ba508cb15a14f4e48a897079514b08348993c45146b1262ecaf03d2ca2b4ca9452261845388b2c29d8508f61e21245691a30644d0d0a113240844c7d2d42828988988723e468f11262b4879791962cc538950c195e5d49e846a925088127411f1a43f8932d6584959370fa44c43a9e05522a484879120b50fa57a722643c88b4ec53d6313909ca7657ca096109753caf274224812c423e0972ba5792aa7890a7624c9b96327a2723c4d109b9625a8c714e18e569450af1654e4a088d22a2b45893726447c81564d3)))
(br 120
(k 9 28 0xf507a92a58c6691218c9694904999ab2868a5e14e344524a130c3347a92d2ce57cb88c314a9185788114b2a5590284c31a47a93a11e15e4989d05d2844a92d152588438b527253cb08a12765242a45a93b1a2498a4aca1632ce27c46976d185312e18735c878b924e25c8316331c33487ae610e14e46ccd1726184a82048730c9d0c31e407f3accd3a4292758931615149d8bda9e69858cad9862fe6988693b1523a4a0a9e2543f834d3b19a46cb18bb3ac4e52d10f29e4b5270bb3d4b151c59855d231a2194588931422a441858d570af2b2554b10ea1d96553cba858d575a4bf82c5835c41a420cb18762bcb914f1690ecbf857ae21ac538930fec0858c338bb53cc29670d65a4408752ae5ed5f0cfab20f8c199369c1392b25ecb153c5d8cd3025a58b26e29ea3949163163595451631634e49089729e9d9a617224644844a423a4ac866976638b18c70a12045289925e2c4f50af12a4e82cccd3bd1f14b11f14e51c2bd3b0a4a8e5c8aca8a10643858d4f2ecd309f17624cbf947296688b309343c51cac97f0ee274538b12ce93863936282514aca4613e2b63b94109da8ea78a39a226c51d0709f48451d0d1492b25d85d44e9475250f141147292748b1ab22c687945584c30871694ec3023483484394227cd30922a45ca9226e2984094118c2a44388124c12634d832c61dc9dab215921c4f91b2ea6185495e15e4ed2135d15)
(br 116
(k 8 26 0x29e16331c9ba425245288132a564aba3e14229c9093b2b25c92712358429cac89515e2d4528a10ea102b098613b34ca795924c31c8995914a5847593d29649c9788f9861d55b15b186a085591f07531c5c9590a2644b892b132204cd0418ad13e1612049d9866995b11255c4d92711e0c353c9391f11624e908409723acc70c71265781f4c725430c759272d44c847ca486b1214ecc75c449c5cab22a42e29093933451cab0cd18e65a2a1021a65087b16622c5591f6a4de89f32a898992964544b8a9050ac22d47d1261421d4419960cb31c5693b23e224cd09dac62c2898eb1ca2c25a82d91611a328ab14e4bc4b89326c0ab23513196578698752942d5273dc2e410289889a3e18b47d4f11f4544b4eb34c3955b0eb4f4294f71614ec3948f24e24e6587596a2bc44c2c91f2a4b1)
(br 144
(k 9 28 0xab8669963d4614af0c7274539413462c69b9931de1ae3ac9325e2b2618baa262aa29423cb088313e176658592c46993b1421760ea4e9ae2d23c9711ca09d3026587f24634c5397318649c7a8529ae194b8af20a11865d89f1ca638479371ca68a7a1412ec539891613442ec918b32b29b87b25e5593914f18e196938aba722acb18589d652c15e75a6e126668d713720458c6b9712b29da2a20e2fe55c9395f1864bc2eccd2c24dc9dab64e57d05490720c58c9d95a1a24f8d72e430c102448bc8ea5649e98e1728a85788a9a63d49d1570f46584699a2725881725554f6644f967276564971632fa5d8b188d29e4f4ac9a22ae284ab0af08d5f49789f14a2c4a922a394b90fa1dc3c8a79122d44a849942274438bea261d44f88f1a22a4529a71ea56c9e8cb5ec58c58cd318e284ba8e532615a9da6e8f8778c30ad2ae23c6b97329656d3d46c204558b0942394234bb161664ac9232c61d41eab1859aae5fc13d1311348caf83da9e1eacc8a79d608d2a4a531c56caf92729ea085853b27c978a09391a2698a79571362a4938af1ea5e4cb92329a56c5d8af89d2b64549d93914e659622aa0a960d571664945295b2825343c8a146cf7)
(k 9 27 0x728ab94f13459c8b24a4acc892f14f44c599a61a69d94b14f43c43d1524e16751d0d2c45788f8b321e6689f0eb13a5148992f13e19c4b96523e194728613bc454c71ae1b55e419a5889212a3a858852d131a45997d21a4dc3356328ab4840b2203f89f10225c7515e6392d1264dca28b13d40fcad0c70c734c5783351312b2bcf713739425c699632aa26c9e93715631c728c315e3387bb221ee2049e9371ca7a9321235e44987f2342bc1125797615e7283dc870752bc5892e132618409ea2c8c18a7869a5656c3799a2b69390f2aa126a3849a7a14f34d1f14b21e26cad8ab18e23493a7628eb189e81e9267a8669660bb3d420d4504358c49cb504d9066388db260aa5986f04334c24caf3dc2bc2542493d2ecc32e6a48478ab13b0cd47c33430915514a094b31c938235130c7292668c30b25c44797628a2ec469260af1d50d09911f44c0ea4a8993340792654521a3284686549c234550990c21d48f3dc18e8f89319a1543c8612e43dc60d5510d5c4b4857af21a68f9630aa28eb28a7a2a58a7268846c8316624cb889f28e30c9d9633025145c90f16713b34d472ae49c5789f1a2172728b521a32c5d9552c4a28569ee0923aa7224e4095b1ea2721a646c969575a4619912c65143dcf512728a8a8e511a525411494f56114511f28ab28a596321e49d490d32c42e4ab2e21ee40863a821674e50d14e1a68a8bd91521a49c7589f1cacc86590d15631c5a8bb186504a48f508229c40ac21ee334a08ad12a1d4558b921abc9370a5a922b43c8a49ee2c472ab635c5c53d56447c6389d069a8e5894a0772762241accb2c219aa48268bb0f64bc9697312a224f50bb24c8a88f8931ea58823c55a8220caf1726882343d46919a454b48b9344919252e644ca08c20e54e4a11d629c4e8d714a204a9)))))
(br 88
(br 160
(br 120
(k 7 21 0x1864b4c32e64dca7a8e28e77849a365b4224a512a26c4b4c50868c54b45493714a7581b4c349c24c17686ab62a48d92515b12ab189f13649caf12514f4b4d30bb2aa908b28aea729d853d210c34b4f5030c538ea349811ea3044f8ad0d329e1b4569571ea49c89161314064a93828a8669752ba2548a9632da25e8d81647712a22d230af314b9840a4e2a501)
(br 71
(k 9 26 0x2043d4cb0694f48a8890973a41869087515a4e88aa7215e2ed070e55844946189a26439493b1651c135231271548988312e4bc4995e45412a12a3b89330cbb15a2242d8a901a4c349c9d11654c7ba022023a49b1270578d21843f89714a6189b1011547592546c2343bc548592bc9689329a2342899112a0d2308349121bcbb1323a47d1ca11a2a846a7a1691a49d0f527c56430c564af1649d8ef3525844489908b3ac3087f0eb3a41a51b0993dc4e87b8fa1ea909151d4c10574c13d42f88714a44c7793b03a9ca454b29d63a44b90728e2cc4c91b15a4049ca6e14b1763e8a52b232cb989b11241c75a1a03aa42448f72e22b49c8448811ee8082bd01434ba852952264cd05d9ea19a1ea1124e5232ec9794b12618c418cb62432d730af264a38ad057a9e16cb68951ca126b4a362cc2548a9521013347284195e2b43a89549c0653b0832042cc970729362ecef0491ea1a4569730f512aac8578aa1d41a49b30cd1)
(k 9 25 0x2ec25489132579150fe25cb28a5296a78e50c222c1fc4c8618992bc469651ee3944488b14a4544913617625c4d8a549c26455521202294929652da6689e9d619a13e3a857932234898728618d31965744909931448d152360ea66a021a22728a8fa1133dc619362365285296d6c44e5811d68687289511a484a908a93209224c8921a13e7581da260929d8a92b2608e90eb0b08953dc7d15a4f4ad9151ca2265484124e13e34c9189312e454b192b1ca4e4af0ca95e33e659a91694544ace5152808698a39161fc4b94a26c25427a9092b24e4b4ba91b2c22948aad2634928b330c0af4e4a52343a47593212b1152ec7d3042c28992b1d627c9395b17645422ab49392da23452a023045527428eb48a511a25c4d9153822542ecc315e104509613d44f44f4394eb30430492a2627ab688992132c34c410cb2421849294a1ca45490a4e1a680856853d3d15a20ce91234045d8ef25e61820225492ad232c938a51de34a36202196448c10ea6683a8a51ca604aab323d448c454554f7484b6829322112968413824043d5610d3196554ae9253a4778ccabe4bc105375642b2908758759d252c8b0315849b9010ee32c6691b142628608cd1863acb28a119652c9683143424a236809551066589310e454294cd2a415530cb29762d20fcc88752aa2346d1a612a8987d08933425cf534481)))
(br 184
(br 120
(k 7 22 0x5d82bc45a5a43cc515934cb4812a6993b16a909471ea21d1f096a8e4c8e915225a51c6191f2464ec878410aa53c4d98245415a618c525a47c2bcef25e1fc8d90f1763d52512124a6689d8c50ad6154f2942c8b1916154d31724943b90716a21d1f044d65314eb21e2ec4d87795930c43c2c94f33486a7205aa42159132a7a5e3a4a398634d01)
(k 9 29 0x4544556924a51c2423aca91d29e89793913b1834f47653932a5e454913484a385d9011d29185bce927a92890ada27244d6312158425e4f4afad21044d96d2ca62c919612c655ca38a9132758549ea4e829ea995b2aa3dc668eb21e9d89d8f54bc8395f31651c9189ea4a242a6ab208fa7252c53d6120e44ca695511305953cb995f4f42a55b0a927226cf707aa3e3dd2f09e8b266a422761525643f90f176334af9550a90f29185da5eb789eb6a246d385493a5e45bd9928e8089e9320f74058b02c93b202394b989b2da5794b052cc35bd4f21e3dc9189d1161614eceb2267482a4591ee58427d3b14b5e44d89ea023a4b195713243c66874a2a1d29294d0bb24a455390bb2725d4a69591823a48f9632ae3dc80a4651d5323c3025a53d29e2645484ea4a334b696329a4e47aa56087a7a584d49552b65d4a58aaa2a479131ea4acd106296f2762da9e99913d5e52131651c688994b414247d212c25a42090713a2b42428f890aaa5bcd31ea1a69290f2ca4ac6894714716612625653c8792122c418a131441c20c6287b25652d4f47c22c7289b2564ec8f88f21e9284b93e18a11627cf72bc20cd10c525651c8f8ad21e234ef0b307f47cc307297b25a2342aa3e2be5289f15e44c9d4e408314c7ba42494b48f513a2b46891f28ead83bd3915e43ccd2e41760b78d22ed4f2ea2a53d054996ca875b021eaa596314d4b47b8cd484a392b22a3444bc9924a2e51b0968f71662340c8ba6b47592d1a230c699722741ee6292516634c7589d1862ec968771143e87b94a32c3a89516a9c80e416a728a95b2ca5542e4ab8eb2ea30c898bb2965bca395b2ca32cd491b246584aca9a0b922658450852a5a34c6591b3dcad955139454919256c44e4688cd16a1f44a8810da0a49191b2ba454b295b2aac083154d3050d))
(br 178
(k 9 38 0x1131a29c9471ee2ec9388f99a4bc9280bab49ca114ae8a115e6289b26e41c8984d91615e4f8250c51144acef1121f408b3ac728fe44c4d8891dec082bc54ceb29662ac223427ca515a18a1a69ba8e1a68f8aa91f30c34d150c515e3bccd1151a647c978890831f4468cd345391ea08b1a62ccc287b99a9c92f494b90c3172ad89292d30458c3ac28e554cc8a393e2bd1333a4bcd30b95b4b193b0da9c98129e0b930a8f92d5642255b2c249c7a84e4bb1de3ac8789725e2cc5798623e3d4c11391de284b095713653c6192f0c31dc4b5470eb2cc29441a4a2b24f90f3144ec92a2a25a549e20749a63c4938b99969c95b22a11f30c698da5845490f0e925e1fc3691515a43cb08699ee3c44d95b1861d493a4a1525d8f50f5186264c12743c41ee32d591862748f8b514a968cd1252ec9383a5592263344e96151c4ed150f214a548f5062a5a5c8d12041273943f90f2a6294c087516a1163bcf130e1726988f07512e26c9692b13a20c6990f1ca618618ae8b934c478cd21e49d4719625a5d85c8af1ca24c8f96f0ea2ec6588f19a7b81fce526e44ca98b53453910230e1a4938bb1a2b085dab63047aa9a2b22b214a698b48c10c222c628b515232caa9d61ca578b093a1a6314a5a1e0759ca47a72748cd2263d53d0ac8cd51d0d096ac24bc48d3746c1ca304b49812fe5e4aa98f2ea2a4af9472ba22cad8bb29e2729191e44cb189ca2a22ab092b0aaa2a9b844caa95312e43cb194f28e4ec409867884b8f115b2d4b195518239427a7285b1163a8669020a155cbb18a454ae89ea9e9384dd39102394608cd34c2deaa89da3e4bcae94d2b64acf70b4a7a58c33465a4e8d89795943501)
(br 172
(br 120
(k 7 32 0x2bca54e4458b533e2eca993b32661cb79752c61de918b9136584bc8c305da72314408d34047588fa9643c2bc8fa6e0af2aa2d49d9472c625539116938838a3a9e1dc4f8ad2de2ecc89131992bc5c89b2c22952d057a5aad88f8555012de9c9232ea4bcad89b0d34ec758b524e29e4ec2945a95e5e4a59860f222c8f8dc9de6282ca5a18a4e4b9484234f512112130d151520d692a26cb08c54b44695d25e534c1)
(k 9 27 0x1390e90e949d3d2963d430d2d032d2d53cf729a27629e6895b25a41cbca421ee21eada5e182345470eb4dc5549b87bac68f89b8a9ab64bca692518655c8a94727a62cbb12114a23e9b94733405f2bcc316127aab89b182574898b18834ec49d47057a727b975132272978b1b164dc668a7a3e535011b91964e425e579ee4944854b09a19a9b87b9ea0f7484ad8ad4ec17661a7a2728a861a8e43c30d3d2462aa9095e4bcad91521e58c318b32a647c2bcf728e16a1eedca7613b2d4cb13d1862ccba91f1349ba0214a11f4e4528e522a578c33bc4e4ad9d6106174e52963ac568b512d1d43e93b23e3bcc321e3dc0b5251962cc4f839449254255152c21ca549d2b78a38c28d25bc34c499ca27c7792103f0a99163a4cc92f34d1f0929a68a83f80d223e4f9ee6284fa2a6b53925e2644693721e394af09330c3945791f28e688f5083853164484ad1a23d48a99a1ca31461ab65c85d88091f2aa58c25c584c13dc6587b952202698aa99a48c57cbb4845bd0f17f4946889d92113b29a4b56149c0bb5bd1f2ae32caf96112d6347a92752c2a690a2a15f4f5470a9a5ec58658d318226c7a94729a43c6893d1d69b8608969a612d296574e53ac52860a4a27a48c9293722c3b869a3e2a6534f71694044ed150d332c43c8a952749022ae13b2bc87897af629cb587f2e624cab9531661e46588b1a610e4b424d8f0c56142e4b30cb1ca528ef3dc3448095312a59d470f719a29525157455391132de5ac5994b18a3ac928cb4dc30d2311556d0d))
(k 9 30 0x2d240452d3724e302cc89519a3442bc61a365e4898c08bb1968684c9ee2a64dcb0a5a28e5c8869e2969270ea254cc87d14a5b4899371d658c3b8a119655cae8cd16a2bc3c9792364344c8f13142dea793b2c64051f14f22612e5b4bc99136a6148985c95e66466a3e24e4b4f10d323e43d372a609189909a4591f15d2cc89972234528931a534c4e9ee0ee61ccb00b2629ee1144d88913a5c88f9a623c659371863c5550cb1d451c2751f254394578953443c4729762a649c528eb2560ea5d89d16634c6193712a32d0d0c8a564bc7b8cb12f5bc2bd1f16344c668294c33c42aa698e54dd01097a3e2467893712f344d89912a6434b514f13a26e808cd1a231489a7a9c854d4f172272b1823c3aa3e61c6099a34c54cbb1992a659cb594b2ea58c5d87531e4b4eb05cc5da725eca59535bd6d0b92de4089e88125a53d2311f2de2d46687ba5a1d44a8c13126289eab603a9632bc4595b1ee479134044f48098711a1fc598f72964b4b195f2a6304ba95b1724e896820d3d202684699071a4a98c52be48c6694b2b613d6248946c5cc53d0123e2de9c92d4bc06193a9ea7263cb1913296938aa87513e61c9195b18214a9e84ea4e58d610404832944a814cb93149c8b508927269c4691314a2548fb0a2029e8b093a5d53b05da725b4759231014ec5a9812c2624a599924e4b45c9e2908f5)))))
(br 82
(br 178
(br 120
(k 9 35 0x2cc3d9692b23d4a7896a8a6393b29219a1fd2547c4e89723649c878832823ac334d711b13e618968cd2048692f028e9c99a5e458d4913e174438452247a94f13620c6b8c306b28447d2f0895142850d11f2b62482962292f10244a5a564bb024a22a721855d1732244d89f0424bc438b913a1852529e434a98b3524524a79070821844b8e91721c826e54d491a48d89710e272208a48690e4ab89d172cc8869421d20af292458c318e27c4e8831a41c8a10c422647c9b95b575a11411122883353925e52c435410cd144224e9172bc98114958452420c771425381e50d14e49ca796d2c25248fab229a48c5d9532be604ad96126e53ca391b2961844e48faae27c5c9491422724dc898448d65845092f13e604ac8b91d2348516142bc5096110e1446695b0ca55cbc9450c20ee31c978f253ca590d14b2e455ca712552431d1f5c435cc392514244ccc89f23e10425ce92044eccc8e924647cb189f64435c579411665644b8c715351c1dc830ea2ec4f85c91228440a5a12f49c8d9252ea3a4b19812e25150f31427c25a6b92f22647c91976548b784e463a26332868a749ca689c90f4dc31cbb13754c20d1b0a9ac6226a0847a1a4ec5799a47c2a447d3948c2648f96607931c8d86112e47c5d92f2821dc1848113e2ccc50228f211a3b8cd10219a868a130c55ce940452452465cb99072ae52cac98508a2ba3f9c51130fc2e8cd0cd2cc574a747d3933253cb080656143a94947c9d97325e9c96129e535712360d696847c8b2eca0835902434d3)
(k 9 26 0x47cd32045c4a099a23eb688fa9e1252466593a23eb190f0a09d63344f8833142aea08621121fc4b8a94e44e5131132bc25c6993928423cc30b8a8a49c52418e448979022c863932cc8408c20ba18844d2726e2cc619712464bc4b8af334112668c326e48c5989946c5bc44cb08d719a9394926e1ae9d92b0d74bca90b190e30c4c9ca0410ca658c73dc25ecc95254c5b2261ae4393b0c72a6ab8a1079224306418b0a464bc668af30a25eabab22a631c9d8cca4ea48b091b4dc08a4dcbda264acb99575a41568996129e6a4a496f23624e44d833464ac9bb1e08324e6b8f73464ac669372e631d0f0c70c22644689f25e2849d8a70a932cb301ac9908118e3c96949c1e4cd14e2ec524610450a716c57953236334590cd2ccc34f41e4b489918e4dc5b5412c65e4898b4a8a47c91a9a28254cb093715658ca49d265af2918e923e0cb115730cb2ec728749061e4509492c62649785152715658c44d732de394879ae1525986baa61529587498a11e2bcc31632a62b4b792316625d371870cb18549ca08b30fc2bc5915643c4f4958b32a6a2857986284284e51133dc4dd490a90b243c3c89718a2b44d8b3186614cd31d3902a4bb0af31c7b8c544c215531422a69d81ac9db06a492b11b18ea08a9ae61425985152732c6185d96f26e1e493a4686a020d309b31c46881186508d714e214458a913908a2147295b152534a4ac20e44489d3223d4ac90d2e41ee508c71ae314ac88913a2a52d))
(br 166
(k 9 32 0x1ca9e9272d2524478a108986396347c749422d29d92725e112a09610bb1ca30d5b342634284a71ee19414e5089e9ee4789e8972c25249389f23e4e8658ef1423c82ed3d11a58d1b4843957908f51ca283dc6596f28e9c9632c246c9088315319aba89d9ad654394578c526e25c638558c744c9d94213944c5d4cd1ca314610c70892bc5d93734a3952303d99622c4188512e584b489d1e4598484cb1ca1565790f26e74839433a721424b88d9761e43f8652c22746698608a1a45046392a394659812e256cb091b26e2cd4508307f2845d8c71534dc31c590ca12a8d8b32461e4b8af28089c8cd09ea024dca292f1a6449272e2ac84bc46d5b302584599132c648c9389f18e34ca59414842cc97ada30a9088532a4ecc316a504176619ca14f525530b329c3a4d304b9d2758485493143a489246246939134f420c29e908c519a31d3b10a7b89b923236a389b8c31d2ac889869844a969d86119a5749194726e4ad1f09e8e91ca909632265a4a39232560e911244d3d584ac8f726e5059928a3d4810254638b32361dc4189b1d225cc30af35c538579ee8086189d8c2b88310790c7404810a09d2ad86b96f1122bc5a8a71a6508a4a8e072a02618c71163dc668d329654d1f1ea4c89084486398a8f9372f2226a384fa8a274b08e91ea5c82e45da425047ba5a050a5e18a4a8c726e808a71662727b840ab2186a395d17634c25e5da262ae9194b24e86821a618d726e2ec5093b2da9c9692ea58ca59992ba584b885d93751c8d886a4e604538714c5272a488694f2c24dcc095b514654ba9992e257474a820990771e55b18e2cc9c89f07952c439410ba96861880a5e52c89945169504668891323a481057a020fe31c4d8cd10218e4b8b510a184248d730c4049d14946c7594b1392b25d9231594b44bca70d749ca08b9484584a09ea34cf1)
(br 160
(k 9 32 0x658cd02bc6b906659490fa1dc9689b8411944f4812c65d8cd2a43dca99370aa335250a48a9a26226928972365485d8c658c698b31864e87515a90831c2ecd72c225cb992316630c3a8ad4955b1570a927a92a8e24a4c84e8c31a653829c9187525a214638bb0d29e8c339412e908cd2566287b8a398a334b68852ba3945d92d0c444c5996324631c611ea514868524629132f248c524af2763d4428a722452425435d493329686918644c9b96924e48d470a4a8e748749455643349914715e549e2044a425493714e12a6287721a214a28611323c496a7227a37a0c73dcae9372a65f4b78855a42255b0449761fc428c31a64184f8e52bc8393909f18641c9b8972b66284686914e6a42055b2faa487b9d29094728a434a1065a4e1e2ab857913173196106ab843ac23729e8ab90a9395216d22654ae226c13a939d20a913d665272043dc30d574bc2c6b497913212f2259928435c5493d18e21c668789d232ca9a92062226308cd2c248c748f13142ea6189798a20474a560789276557d1ae5249ea764dc285390af0c7196ab8851422649b93b1ee5249ca1a0612042546b95e09535ca11962a432cf71393a4e50b30de96160c6599b55c2bcc32da4ec959632a646cad93751501)
(k 8 31 0x2423944bd3b16648c4f880996246a39631ea408908fe2028f9ad065976bc92d24a27a3343a9ad2f2494969ee29c6983f9720cd4844f4d712131c7a8a712118e2429b8f52ec21d4524a23e5c8d32244bc9906b1761fca588f0bb1dc5ed472ea34cb197913228a5785da4629c7a88523e49496986242628448584919256045491f26e9e8b93a452497897a7648d0d18e6944192323e58c5388515635c458cd18a1ec7b8bb10e4849b86b91a2cc485530e53a42d4618e532c47c9f40447cb91525c496a720458cd51c8f98a4bc6189909927251ca715a43c106578c32d2604ab91f09c8f2908a2ac625eba8a708f3a501062863a3e30c6988f9325852d07f3d45a83cb2a23eae84bc791861a5212fa38a868bea023a4750a92ecf1))))
(br 76
(br 160
(k 9 30 0x42891a261949789311e7b91b24e0933dcb295925e56c89824a7a578b1848d2b3dccd0931fc44c20d2719a2ac4692e0ce334b192330c15e9b91334c2264195218e2bc45a2a3f8ab1364dc4f4891233bc698eb11552c19a34d152968d86689f43415e8a9261266b89ea5628a9684a9ca22a2ad2522615935cab93b03a947334eb18e0feb787d12e27a938a69134b426d153142ac514eb1a69784f44f2742a4a592f12527c58c95a7644c30889a4e145494b293b3944b89595e14722634a7a28e8a8b190d334f730444c7595512a25c938b30c70d2629590eb204548af12624a698638ad3343aca70c098a328ac8cd23c31c6682e6629ca2a4838ad3acab1864dce90eb0b32561fc45448c5586d15eb183a9ca15e9e8a28b327c24c9d14f0b32ad2b0499ca9798213e5152d0c154c5148507529e4accd3dc5688b0a735c9b9ea15751cb985695e10e9d8698d60931a649d253344555b2da182968608cd3d427c6b93a44c334e925e788a79472ca41c599131de22c928eb1a630c6b9370d32b43089d15255448c9d8f745462a720c72142cc7b89b10415a579861dc498a10e512b2269389d1521a231caf2b6a28254c75248a8064c30b3a5e186a789b5147b953246ab86186395751478a362721454ec8d9494dcd3057913514ac9ae2261ca6181fcc315744c418f731c27cd317924e18643447a725245d4c73621649e9151ee3a4af0b693a6b822cd71a2548b68c49a27886297509234ca48d7564690af0c70c7314478974e43b8579262269d8810c71ca6182c999274434a994926e2ca9c8ab10626c30ca498e18e4a9591243dc434af284344a90af35c4544ac9734c274579531661ac4497325626c9b8c518e34c918851263dd1b1f501)
(k 9 41 0x2bc13b4f4578f75bc1ae30d1b25ea792b13b55d0123e44cb48eb2c64b49394b13d2da1f4329d21d246ccd13d2d435c4286124e334968eb2c652c208c1314236959ea2f218a74972186a28969812d24ecf10892f25ccb685f3443595311e2ac4188b2f68986990e5bc8794b25e334498ef07504f23c8690f0ce35a4e94b30c34c595014f413a30cb2a022089eae226c9381a280863aca2347d0831361fc7285a1652bd7109b21c26d270651045988b01ea3e6986919a2acf70c311e3087788098e508eb08b35c3443590d28e27c778eb11631c10ac2912144b88cd0a635c6195511e394309721a65389784da2618e394a11ee4f46698a09315668a0e137404969272aa788b54e44b4918aa87528a58c7a8950750933442e43e8890b31d4d30d1144194c312a2caa285594515ec08b54e424c410872051f139112a68968aa8f51862d51f5c429ca924e14e30cc12b613ea484e4ab9a25ec408e51ae61cc99a92b622c879274f43c50d0b292f29a6141e95b28e684c697913d49c5148913954c2bd2318e6889c8ea28a968969ea204515711652a455868a1a5d411e9e9ca2d4f70a28933c51508a9e24f4e918a1a22264f46095b13d0af1a43e89513e30c8aa4e6388316551c5992f0ee27a9d89c8d629c44cf7087204498498971eea989c95615e16a619e20c34e47ba1a10a4ec918933144e427aaba5e44d4d08696a31c4288315654c458931ee58d4908995e5ecb59831362cca989715724c9d86b1162242bc639ee2143046398a58d4509eaca3c4bc92f0d223461953126534a28479826b8b19232765145989318225d3711310a674c986912a534c08812a65245150f1ae3049d9a615f26e9c96b2e653caa96f1e25c4629232a62ac4a94d1131a20ad0ea9caca5d421cc529a5144f95331cbd8c7a5e5249d8811828fa02ac8c08a917235c6986925e23525))
(br 160
(br 70
(br 128
(k 7 20 0x93a4eb18e53322744995335c2bd1b15a55c4b844cbb21c59c44c57a4e394cb065a267b85692b13944c9e9a61ca594e9127196ac85d89d26c12b2ccf70cb2764991324624678825ca919645844937176152498f10ee578ab8af3a446ca29592724acd333419a5d8e515a3c458c668af4e4334e91a6274c3)
(br 123
(k 8 28 0x5d46388529a2847293b22a2054f484978305a908252c6591b0fa51440a4a2cc698a994f15651513060a424e844857a4246d270c11ca1ca4986b11634c6586093eb9848d153345252b14b29e4ec3ad210c146c938b319f20c1a49d0c131c658d312318e8985d8829e82bcc70ea34c7290e14244c72a721020ce4e45499a31c4f9a211548434449457945224454492564f452457a3615689844857906638a484498e46c2930415e4492a1824b88b10a1124e8a499a1a29c8b326c49c2a6758d220c1b4af13a13a659390ab1044389d850a262bcc7081254246639521572bc438cb092574a9939102ac89192118e3e81d4eb256494d30671391d4cd3a456431ca13d4224758a9a764ac0bca918e32c698b310e2f2899390825650d)
(k 9 28 0x1a2304da8c3163524a58d7142394484f529e6544851b29a574a28acaca2b613666a8e5d8d30670538d318e524891ae26c598591065145685792f2422cc568c72a433523494689593c43ac939d20a12424ace922635c6685544e865292246b29751a41c86689228424a5db2a1741d6ca9d22924a85d9231863ac8993b2ca3a5813045685d85d8a1126d492115a2cc4399508a554428951123a4a91231a6304618a93441963444d8c32ca24250976256748ad1ae334410ab13a46c6b8b08ab4eca70b7982554c58b312654c9b8d324a574568e918eac8f54f455c688e91ca9c856c6b8c71a630c4d96f2ba1f4bb12a46c9b88725e214658b2942524ac93b256152689390d2868d48a912109e8baa489095235c124ac92a09749d812ca0d29d8611210fa3a9822924ec6511e2a48687b1564ec27cc70da5789328e3026b8638fa32c304d3224284b18d33ac304305593c41124dcc10d2a281d521104604ca85515227c9d0a91a63c4418564a935c6b0409e27a85d8579524389088111646c938ab09208f0bb3bcc1156254691ea4ec758c719612e618d309335c538b333424257454853166788909a62044d8c327a1a63495a2fa564669814e515)))
(br 116
(k 8 22 0x26cc73141646593a1662ac9788f2ba24c871252840b24e8822b421ca90a915b274568c122c1821943a8ad2da564808552a60d2629369e8938fe11321c628e52da564548c113e24c54c498fa4b8348c53bc16126c2087f1422a4f71965384e89d304c52b21043f87727a1ac59a5a24c638412ba3c44b94907a4bc9b19623c394a709d2243047293e04925c3f95d284484a915a75829ce512d44cd301fca71541fcad18a61825cc115234c31c8088f2a67b84995a484cd)
(br 84
(k 7 14 0xc12ca758932aa3c4bb0fa8a82e982274a986535cb686b8929828989086b88229c8512d39458c939131ee808418928fa5fc4f8190824b4a394f2ca394cb0c896735c968c12b24bc65a8a20224e6593b06ba02b192b0652c67b9250d73043695515f0da554928892b4cd)
(br 86
(k 5 16 0x3321845088a91246c6984a98626c8a88b13b395015a4788ac8b21123a92525a484454f5)
(br 68
(k 9 25 0x4993b1ae4dc6988725a3128a88a9a2644cc9651555246583dd4926e4ac8992f3d45247ba4a3d44bb1253c369652261eaaa8d711634c5d8611836a44e96910e9e80f72aa34a76ca8751965948a893095515010692d231cb294909208c1f84d1ea24c65945104404a49452843dcb48d71694f452420ca49ee4b56315b2ecc694d153554628f148412e4a8a4a7a1ac1a4d112525a89862b320d2b48609d622aa28cb0eb18e7a8410a3a9632c8993a27a5254d0d348435c9594728a2747a9421230ab49cc11421824d9210c11a4304eb3321044e8c53dcb2b021825149d8a724e314658d30d64547a8d110e292aa834cc135c4352b0688baa3862aca1040824ea023e82425946d0c70eb1b4f531a5546288b22a49c29cd71491ea2ac7f0f51f43d4970114f7494a282307e1344992d22a634978a4a7a0bab285d92e0ba6b9361ea4a98225a439015640931d4898499764b84119658caf84b98a35c789010f61dccd)
(k 9 27 0x773443f8f506229c6589325a2846292a3943688b16d18a4e8a6a422b25b4d483d19a19aaa92d36a202ca94524a394629b10621845394d0b2664276808484a1454e0895a8a584b69731011a272880a1a2026594925a1ee92889a7a284e52a622c6995d2266d4539631ee3ac9384ea8a4b4a4a9a1843280fcd11a64844509d0dab28a499ab48f51a413c1eeb289d1a41652136a27aca88305d9862e84b9ca292aa87ba8a0ee1d634a4e1864f4490b2a9213d1a559127394a29360ca274d714914e29258cf751c242a492a1691a51314f0ee6442d8b328a26c3a89527624c6b99a0b224c9292d12e332898aca421264a8a499a62835c1dcc306b9716f4691275941f49b8ea1ae149250ab0d266a92515151610b995330624e4f9710ea9e8d70950ba8a97d2aa1914549ea4213e58cae94d2aa1ec4585d10613a638d70ee23c9b92d1642ac4b98b2fa4dc4d88b1d630ccd524f50688592421d5590478d25d86113a25c4a8cd22a1c98222a09f3444b97d2ca0c4d887f1d635c5595d0b4a02668d2484538a10c2664654c093a292149254d124241c564c506930c1c8eb19a2a8f521424a2a8628a4a024b469069174154c124213a89945149202434908d3176ac85d9a23d42c64a8c133434c8693b072134b292125a3d4490c51a231c698c123648c909c1454f1))))))
(k 9 31 0x8f93a90834818861194892a656c9083b91b5545599a26e458b313e044a7a4a9021d272a020c23e87495556461561021c34b0a4ec40890b024a87d0ac92a31c69aaa2724f4b08592366184aa4e04499a4a8ca68827a90a925845258113a1a4d29b53322aeac8e91ca608484cd2f22928094727a1211a26d4bc9711d635c5787d136aa9a91a4b087289d0fa6084d1d42b227227aa49a257c5599a41c5388315e6d4b08e52140ee12726e9c89c9566899a2023091b1020d4429611ca3056509c93d2f23a46889d18259585031c69254408c123e12a9e89d6a44dc8f9471a223e749ca1f44494209d27a27aa4b5254c8d92b26e6444f5811a21823e9472ca5e4184cd5d46044f43950125e748ba93d2c648ca58e5316ac84f4c098293880a8e3029b85bd212849584853d2ba56d61080ab268965101214bcb2a0d27a8c0880847c8910a1245799a1e4230d229c4592713a5c5451452ca2bc5389d14222c408c12c256c7485509f2725c4b09792ca56c689475547a9720cd0515654dc5792f31e58d0114b29c90a7256cac8b92363044e98132a49cba8f53c4514c09b1332594ad8812c2644939752965c4bc8c09613047b880a92142689590d12e50d)))))))
(br 148
(br 82
(br 116
(br 117
(k 7 19 0xc50b34845083b9e225653c5092652c938730ea2ba14e9c92e18ca384b8732044bcef07915e25e698493260ac838cb11e4f816c56c751392151f0824acb28812c212424caf09f14e659ca1063948d8925796127a41ca387d0c62043a8a70af1ca4b8b312632cb10a113e2ccb5)
(k 9 33 0x4a8c513f0d325cd916246c808ad03892125c9f8698fe2c4af91b3941428096a2963d8728cc93e498628931621fc9b04ba964fc8f8b129a24c8f1660be162b397d15a162789612825243143fa423269f95b0f64ac979430b111e2545688527e3651b0b14d40e2264338fe214254c51261ecd30d313e5f4a12bc19c6993f28e15cbf89f23656c56a0e1a64fc3c42ccd93765e438ae229e5885896a27e57857823caf2c46c88513f3c4a184ba9634c2bc9f92a9c84bafe15e568664af0ea808534970952bc52c7716a4044988519672ab203fb261acbf9072924f86727ca695929253cad93f15a4049087f24a59c1644fa8608f12a1fcb10f2282be8ad242404928320f21b82482994259c13ebda0e4943d08f1ec3380f44915662864ca4943254928219b22c250ce50f619c2c5070ac1e43f9012cc4c95e0f278847c339a6a58569071361cca70af12147c2c8f12562841fcd90c641c5990a0cf8e65784328e0b6428f11028d823ce513e5a841c1fc670d61643648f08354c284ad08d4ac2347b13229e8d95e1d423cb513f08f53ca392b0ea1e4e50d927c1565390730e47c5a90a52c7758c0af57439947286124509812da47c429a64843c9de0fe2c427a3b89a97d2864f4a08b39ca32d011672c41dcc50388fe4f83153914e248a789511a23c328ad1325995e14f27c3291b16712a48c770650ee2056306912a1f44f88139429c9e8972fe3c825ca751c1063c8b11324f4b33644e4b194715a242728578d613e2b48f0d91022bc568510e23f90a0973642c56119658c8d89b0533948084f90a29c5693d1d45cc524508ee32c2bcb110a5a82c4e53bd27))
(br 88
(k 8 29 0x878f529e3f92523c2092b2021d4cf85923e2844d85b0e234c3c87720e0f65a85317613947c53d470ee49c3c8479e21e28790109523e49487887ab25d83d93a03f11e1e487a9e16c8f92b0a649ce50a3a3e2ec7283f3ac2b23d9d71e241cc19d324a4e45649393f6145d8c1b4a1d49799f2da114d910f0ee49839425e7287120d4b2fe1ca23c1f8532c25fcad9671424958b14b51c394bb0ee25a838478860ea3c829ea09ca9f85a8810a64bc9f8a71471ed1b1e27a84b4b50e51a6308eb12d1244ea1a4b81fc398922d42a841a0e0928d8570f22749388f0e50970972549386b0e615c4989d0f21f4478e21141914e09520e53b0a11e1dc418f124a1d4628a10398ea0ec4690f24a0f42494f2ce4b85aa1a1fc4e87d0f23d95e1422ec5747892b21e23c939852bcef11b0fe2ecad0878752544091b1d63d48386329651c568930c22743c9961de29cb3)
(br 53
(k 9 28 0x4bcbb2845d8852ce5644f94e48c39879204978832e42e4b527a1d6498389212742844f8c617662843ca70f21769788318a274205211fc2ec6389d1265650d0c38a4ac61ecc723e2ec47c9d0fe5641f84f99624d0105716a3b875a0e19631c7a89325a6b8b390f14277805391e9087931ccf9424a88f85d8ac98e43cb90c2504e504787729a58c9ca0259c2d87b0fa1243c88507a2ec1dc9518a3bcaf02de3c927065254094e52bc5386340458c9d0921849694b136204274d72824fc838eb1de214990811de23e2290f15f31c9e89520e2bcd314509510731ca12ce2ec3a8671ea20c4e4878c70f61f4b18bb2bc31c4c9ae2742843b89310407a6593e08a27a2c8a20b60cea08f50c29785794b0c24bc8789f1722543c9ca5640ce4f90f18a2547296310f2e2ac84fa960ce3b97f23e14c6b819d0f18e3d8399061ae558aca0e1491fcbd86713e3d48f0e517143d2f06108e256398c70a61ec2d9a623e27a4f976409b20812ec2e23394b25e26ca98bb28ea48408f62645685683b976ad8d306543c13e3b89b15a8085390718c2b63b90f29629c4e89f23c56c9387717618c6989327227cd70a727ea18538d715a142808a593e2024d8ad976638878638f5165654a289314527d4b09f59c52c774942745d8a12422145789b3bc0ee24dbb10f69c4f8a294910a43c9c8b52be5cc4ea5e1eab396d4acf1)
(br 60
(k 9 25 0x47c4b8eb0b329c29c7712a172698b88a110f1ec4a93d31c28449a4a1245c89f25a3957305f08c3087f23e0ac2485b0ee4083395e0a12425393d2140fe638af25e5649e8950ee35c530a70a731cad0a71023a8429961422725792b0fe2cc8789d3144c8d091b27a29616c5987732c8384299d23e56ca709721eb88d715e1fc5ec25c5085b5c4598e526457c5856f28e338eb96307735c68457ac21fc52d716442645787287729c4f87f12e1021a850b066c43282b16d12443cb18591ca24c3f8a62349511b13e2149390f1ae394d888d4bc0ca514939474f5230970be0ce25c6b9020fc7287a94b2c653d610a147c0c529c4eabe978af1ec49c4f46b92712e3d4969631cac883db42dc817c4f9250eab097f0b64fc214b31a53d429cb8ac60a71061dd613946bab21ae289b209e95e4c84c92a234a58b513618c4081ecaf29614e4d87f23e14e18d5931c27429ca135c2926392e1424f89a8a116a204308ee15e4986b8770be204e509d13e56c6b8b515a0fc8f8af0ca24ccb40457c538a18836ec4989b25649426c484b359c2746ba9e14ebf849a7e10a31cd90a49b224d0f13915a1848087f27e3ac6289b1264ac928ee21e46c97056bae25c9587520243c4987e0ee27e574d494e1271fd670a75bc508ac80e292a389321e4ac92b3e12b29c2bcd912e43c388a120226c4e89360c4fcc88eb2be2746c85387e1a62747583d9710a66392129ab784ea725ec29c730a720ca78930991dd4b02c63394b52443d4f56429d2513a404958ac8e20ce908ae95a4f853d2b0974049c90715a14e6b8a4a1e3ac34c044879b24681fc7725646ca98c52861d44e95e2ca27d8308313e28856ab613e284af87d24d2f3c424c7586b94d2c250cb79930f6a497f24e1dc968af14b51c568969321e2878e50af47cef)
(k 9 32 0xe513a24c288c520e1f43a8af01d9763b82bca758c2e4b306731c2ec4290210229e309e2176274d70970ee164578b31de394530af1065683992a0b93d4499411a61448f85b0c6184128730ee2bc190f10539425d89710a0947289d0e624834c4b92315e209630972748f83b8954e4104ad081214728d227c25c8f05395e65a4203f8d75247145914b25c9189f1a532c16c6b88221e35d672040b2408d20c210258c8f2844fc1fcc76e4284d31852bc5d9b20b19026399930e094b389f0ee4bc17ce50ce32c4e8f11260a457a0215e24c1c86387a89d16631cb90ee35c3a88fa0223c4f86395e1642ec491966e431c5785797650a420c52844989d0ce4bc72a7a0f12ec658af18a24c3a9992824043292b13a43c929b927a0c8e21662c2728810fa1d40d925cb395d5c4c08412722b4758d31764849505c8b190a24d211b21d46910143c58c491013c42545115e18a2e4b88789262042f8190ea12a809b921e3886592d27e34c5793915a1d42c8510e29e82e4638bb1ca908788920ceb887520243cdc93d09492ab20d91fc7a93f08123c5350f0b612d31ca120e3bc27243c568590ca34d9f2bc3883d48115e728578a23ac9903c47f0be4e4498771661e263853d2f3bc255074849e8e51214048789f11e5947a8291324d8b5)))))
(br 64
(br 172
(br 96
(k 8 24 0x16a5948783224c9709329c7794d2c45952d0ca0f27286c84996247c5500c8f20883649294d13635c4f4bc52cb2a8a06c90f4f41916a1ec95041c79594a68b51ca12e4a94532c31a6156133a9088a858c55254269650ca1b4126b28ea0e625d2505e19c0aa5390635c454ae9760f258c3d92f27a134178248b624ea689e0af97624c6597d0ea2cc9548447c4996a14e0f22d44f29a34890956a48be84924a594288970b513c5593204645447c3f8b308a3c89907924c24cb511f292484bb2e428a08e4a94f524729251562d4599610652e4588fa09f2e46387711e41c658a70ea24c4a87d09326c394b10e525c494418e216c1a4ad12d2cce9)
(k 9 29 0xad0e52c40d20be43c932c43b86710e69825d01052124389633021a4588d31ae19cb5019c973c419c9f13f2ac4693d08214c8389b14ea4811e5a8d32da3c443cbb0a620e5683d94e588ef35227ca4a5a08d394cb0752ec8787b24a58c728771e21a64187d2c42d87308d1e429c478ab20e12e5d9a11e21f44904b8e52c43e8a60ea599491ae2e24f83999619cd90d308092d2c4971de0af9b2588931967286713e1f4569d20f12025698e0b19e26287324e4f47592f0f22549284f94f39441cbb04b9e2394928e9644c68c711e28e2cca492d0d658c398629a641c759251761e46388f31ab087891a484878b52140caa493d0825348793f06549ca589725e6a43a84b8e21f431cb30f21a6808eb10f2d4364f111f1ca568364853a49902487911a0ea6c92e3c4428c712f2645986713e35c31cad3d41ea53915176524969651665340f421cbb14f0bb21c4790a1fc29e00a2a0462156516608711a698b510f25c5d85524a4988789698e26843a3e04d98e359eac08538971ea58827853a5e14cc38e918e41c69839ac635c4bcbb02990f19c5d92525a08310e2994d39421c8f1153d42a93e27e046b09560da21e468f52c4d915a10e1ca6c8ad16261c8f88389b15a2d442a7e0b16448696d2e2968514d94bd6909a94e1b2b397113f1a64b85cc5f4541365394f3945a8b997131443cb10b11ead582c50f24c59d1f161494790f525a0cc25c639ca56c15ac990a58c58d1f0d359c4b4a789f2fa5d8a78b55242b4d7484b9))
(br 145
(k 8 22 0x485731b229c15a7490714e64c2e66354f484bfa5a14731d872f609f58d6722a50c13eb18b18a6c99a725a47cc716323c358951634844548309f5fca3a7e027a5a574454a11b217cb793f05524d4f07f29d1b19613e25a7485fce909f29cd90b19b29f89f8ad16a594608e50ea13a80a7a0a127c8f05729e1048093f1062d44791b32c32cb194f10a56c404c74852702f90e47c479270fe588428569427782a8bb14222a9084f97231424cef10e2745a8f10ef2c4eb0d90a117c2a8ad0f22343652551410e29d1b0a73acf5)
(br 154
(k 9 22 0x14f2e44f8952ba2348f83386c8f621c5da9614952d0120e14e789610638ce1ea3c83d4d92545c94229653c7587a9666584a87923c21c3c8950792e4b514512a29e3d43c54552c5587d1724c8509010a114e17221c9320232d4b15f3d42848d12a585910cf91f604ae82748f9b2ca8274ab1a45a4790552cc6994f0a12ec5ccb51d69e857c778b9a9e0d6b195b23e5087f0bb24c5352d0f114e7a8e504b8da58c0bcb51ae2ecb90ad94247d010931012747a84f92e3ac698bb25427449d0132d211671454048f9072c250c4845ca9e17623e5cb2a2e64c8b992a4f413a90a7e4946b8909ea5684b847c9698116a4790753c6c823d0f49c0831c45d88f53c9397206123c7d0d929c1ca23c6c89525c7890728e7a85399624e4fcbf9690d24ac8d90117624e8791f1d6454af87d2742ecad0eb3bc29647c6c97b3024b48793f20e21d4f34c1b253ac65886394f06d17109f53c959b2484968612e48084b8c73c4328369613941a4950a734c6582a9270d257c4192b28646c1fd630973ac838cb1de5884fd7120257c959472c24f4a18349ca1d48d9272962844995a26431c5c8b11f4e9)
(br 190
(k 9 29 0x7f35c56c9714e17c25507364284f12022bab98bdaca176358ef09547c2550f11f2e4254b29072e6a486c91b050976a78a29e23bc8f88dade1ca5c893a9228a87b2214e2b45a8973d45944f97223c8d85512a11e5390e234254a10b611e14e8d8ee11e2e4b310f2744acb50775cc5682eca11913644c89307b2862845d89b0d958c3b94511e5385096a2b44a89d1ac14e6c8d211e0aa5a456a8a8086285a8a721c4c89d15a7882ec5502ec9514ec99a710e51cd93522e49f88f1d68f829c4e89511f2844d94331c3647598728e50c8f0d946c4ac973d415414ea2a926083049521e1accb52c34c29a254c511a2645595b364524eb0c56f44e9730d910446c9f94f1d635cf509f2cc5150115a27e5a83b8d930449c838771364acb894f1d62b4394f516a30480b2a0d92ec27d3f21e3ac698b55b428ab88e524e2ec6098719134cb906989d3223d54b47d2f0b09ea604238ef13623c4fca193e1ea418770a72143f8b331a2e441c9304e9ea504ad1762d28f87a9ca32c52d011010f52d4598b912e34c3a89f1d6214c68bb52420e6598290850c52d6128e4fc4f86d085524a691f2420dab886ca4a5c84546d2ca27ca11715b44547520214e4a83496d14f23e4ac759631ca1ca428832e44a8189560b2788208926285389316547cad04fac629c1a4eb15a1d44a927304e9)
(br 178
(k 0 0 0x0)
(br 208
(k 9 24 0x5a85f52c4e8fa64ca391534a6f4a998d074a2adf92d1631d2b6858d4b43c51ca4ace296b48b89bf50c3a52505c9913644b4148712b62b43b91f3046590102d3c5450ad0eb4948a8b52c62844bcb698a2da8f92d078a8e50458ca39d24b490859d734bc2daada4e2425c89796950c11e748875841510125e2b49684a9850ee6c86c8f23045ca8a0b9364a39450ee26c569271964b44e8c107125459d0112d3c4352ae9d223eb69211159505aa925146389d12a2843ad412c27a81ca4e99631c9698123e2145d8eb24a3045a8a11ea9e8a591f2fe4048788f8bd90d364969912be50ca486154948447d6d2feb18a58c125a0ee5aa5e2ce4bc6c8b3ac24b5271671d6304909ca1d628450d632da19450cb512b394a48a4b2643d810771325b46b8d91664bc17642972304255811e226c96a8a11b4bcf50c14f41943e8a10924047883d0e631c39469834ac64a8c13a54d0a115d4047483e8bb256584568d713216a8082d0ad4843651527ab69250d93d4284eb0d91ea4b4f1149095454928b530475)
(k 9 26 0x3ac604b693f2de1cab49712be50c478ef17c5d8a78ad41c3955314b43c7a8629ae17216a2f8b11963045852b03a3c4b684b8eb284484ef11e12e5d85da0e0ee2ecd720219153d0f16d08f47c7a8cb0ef3946090f514256d49010eb64ce95343047aa4a0d929ca495d04294ea289729e12e838699ae27a8791a078942104388853264843c92e2564388f0b91362d4e514549465852d2b29c46c729ea14e1e27795a23e8087a8839a66b89e97112b6ac7892525e4b44056d302878508b315a29c779d2ca8749011820823aca10eb29c364e51ea2b42648096a3a85385a5812ba09d285411ca43c605252c45842c54b3d449449c8692d1eaa597212b52cae8b0a1e16a314a124ab889912d12552c7a9e224a24e2d4584b91de43c8fa962647892d1e443c6a4a08be264234a125429e508f523658c659075b42c45a42c54b5c4d492514b5742e658ac22967a82c46586721d9f15d3c44c8ea29647d0107b1631dead92523643d452920d953d5d24a434bf90e0ce4f91f2e632c33a46c87292968af9ea1ac4685d9623bc2c50f0cb1ea2363d52d21e4948f92e23627d4b04692a5b4ce9010d643c928439e2a2ace0c52c45d8f515b0d947cb490d202a587a92d23e264a496a2ac16ab0972a68b18879632c415495071162a78b49d609514ea5a8a1b25c823e1495f2d243d4b14b584a78f1172a68a684a8fa3a94930459c365451a607a6b8eb29e32a5d8b515a0e2584c128649c02a6c93f236584b487916a0b4a10a794247cb98f531a394b493f16a1ea2f8c153451457d4d0b5404c496110e8787aa4a32a3a847c970f51814b54f0973045685348f43ca190108f49c1a43104729c29ccb1de58a7a0d327c1fc6990e3ac7288d88723c778468e216c264539152022b48f85b31c58c8a93d09f4944985b3041623c54f25c25ccb075060b16604e518a404788b39722854d3a547)))))))
(br 145
(br 88
(k 9 33 0x13503a89ecc873356254771075044fcb1ada132939611d69c91529e50c53d0d1391064d47a93d2ba3ad2b09d11e1eca18fe0494e44c87b1ea32c4787a29aad95e26c12aa092d11e8d94712b1d23044a89b29c07746caf13a26c28e4e447d4d2548d9650ea4944d8b523c2bd0d0af4d425423077454bf92b08d9ea2854304ab7267c7f0953042543a9150420d41591f25a3685089a92a6c8b92ec2bc20e478eb2ec9304a9391ea4d50713a454ae87927e49c3f95a065a7a0550da1e53d49ca6853ac62c257d3925650c49d0d2bc2551f0cca6a5d84a93a15e8d88d92680811a8092526a4545386b2bc3156504796a29c7506b2de958f507720ca38ad0c23564d48a92b04659c3b82a94216cbb1010d60af254bb1965fca393f14e17c3090e139282579470b620c2bca114e4fcf106595e2ec9d05d93527e0ac3983d2bc2d8aeb5e2b4538f50c22741494747c23618a5792a498284af1e42d4dc8991261e408657925236138871e267c4e8e915a1ec7f0f50fe2ecd909f8923643084113232ca1893ae64aca389d20e8681060a82a8f65785f0951fc568539260ec5c8a19071323650d0711e47884a93a36847d3917646c659473ac5904f4958f139e454a09a726a53ceb2bc9094315a1852bd273bc04f0570e6274b98eb5bc4f2f69e90d23c47c830a9a7add89eb4e2baad8230aeb26a08b18f526a929672bc2bcc50348752b2578d924a3d4870eb5fc2b257a860663d4908752ce67c1188324e5d81ea564bc9736bc9089e3149ca7e2b44d8b90af4ac7491b3941fcb3)
(br 52
(k 8 27 0x2741e4ad2bcb088509f27a132ac8938e2184d913d2845a8ac8e5304264728872da164358d49e250450a7e10e2d4bb0e51b23c44289d46c26c394c10e52b44e8bb1e24545a98e43449c992ba809151ea46c208612821f44693d13a364428ab18a2ce788a11763684acaf3bc0e231c8705f4fc8d8a12e4073282579b22ec4789e9422144d8ad16a4a84c8b9256454558bb18a1c4a089d14221c4a9d60af09250c5685f27c4a90118e27253c5d89cac624e53d3f17310e5a8a7b3a24c8d8a7a5a13e7a85d9d65084984fa2a6085a9962727785c8a1a0272a42060a7e29d7f0b21dc2987b11e32c4d860a4e264628951420ee8d88709f2144f42acd915a4b48f82ace530447cb289f0fe30472a02638ac8d90d626c558870ee4d4a789318a3050707f077454658951263acb50e53bce9)
(k 9 26 0x5385048714223c8a87908f304a191b2bc50c8da021b250ca793d16a9a8792be56d6522a3145a9791655b4a394d28a2026092d10a15b564a19e22da18a2d565284304ef49c2d45696d25a0da6c87d0871248a8850793c492820942274c70870ad1634e46cab22b27888f85a3d57d02fe5e4873c460ab229c534952da1843d4a12829f85097214e2b4a08a110a2542086c8fa2e43c4b5256394809d218e274494c13ac15e15e264952b21e43f8f136421c851ca3ac394308b0ab2608b0a2a26c254569261b2358728c10c21ad010d91792c64543f9825fc8d86114e23c428670a11ac639251e25d86c9721423c48093a2c614f1de61c35b021763d4af2e61064e89315a5098d13d4e42bc79115304304cb05da6a808b99ca90829cd923e254308b31962ca6084294f24e5092b15a1ac758931ca404e92344541565a8ad18224ce90388ab3a47d13a2ec3a495062b2a3045a8932ca78847c5398e22a2d52713a0fa154af09a91518ab191b33a9084a976508608e9202104e29a50bb2149a9250e9594728954f431c5a89310a2bc3c895082274990c10fa53c3a4b53221c43f8bb15e3145cd2113a0fa4a8993ac1e459c67c951ca608e91761ca1cc368bb4b4326454b19824fc7593517650c9cae20f2359911e22142c86bcc116a3c42025a89524e214e91c449c9c93f1d6214cb0f131423e388ad21c5cc969352cab08608c5485590504a19762cd210fe3acac8ad93a4f44a8e51327a847c3e9422ec4989d13215e4a93f0749823c5590e91e4564f536475)))
(br 154
(br 88
(k 9 31 0x14e0ad1764a86d64cc38d90f21fc28611a7284c9a6404ad8f564c5d91b256578655933bc46c770f529692841c772841ec1ecd31960e92548093d2b62b234d0d1764acaf14727e3ac7f0a11543ac2bd3f23c8d94b04b4bb0fea791f28e52c9f8ee27e29e4784e9a64b4bb94b23626c13a579d672829e808d23a4ac87d23c8a8ad90659c3d9212bc5d84a9961fc4d8ad29651cbf91b49c3bc3f8eb2e423e7292b29c0ee23c8f8ac8f12429f9832ce0693943b965106a78a70ac8a6584234e90f62092b236578ad1365fc5cac608f3945d93d33608cbf87f3064ac5389b28e3c43094b3d41fc1060d24788d14c1785514e284208f51764ac8d8cb2bc789b21950e51dc21c90925564418691262844e89523650c959072bcb505425a7282553d49c95895a1a06915a1fce525634c368cb53c318498870f229c6992b3bc8da1e059034b0a4a8d924a1342a82c9ca43c5082c86909221c5089b1d6364750752640424a87507e2963d8e52863c59f04b46932abc8564952865845090e104e90750951ec7298111a1fcbf90f13215420c711b45a44fc38af25842a8990da4e8a798115b2bc4991f1073ac4c89d2d459c34c8790156420a1a0a81ec4e9ca23c7a91f24a2843c8550c65c92e0d31dc66c4192a4ac928f5236574ad850cc09392bd6324e106a389ca022b459c3a4af14e6a45695d24e4b45a9ca6ec5d84349591b24a6c89d2023c48396315a2d45dafe12e2bcad97f47c23ca792d0e525c57a1e12a30646c8f95b286404af32c5cc4795b29650cef09c1364fc970b943c4e92b15a3bcb3)
(br 52
(k 9 28 0x1ca3887a8c725a47c9388f87b17645434c9353d212920f218e4e8439634043bc4123625c368770ad34c5796113ab194b27e4b44b8591a646c5384b9ea2363b8af8af2ec27c25cd31b43d8a79de0af53d27196908a787912e5147a90f2022ec93284404404ad1424c849817ca127e24c4f8ad13f1c45791f4840e450ace242938991963ac7296a08f9011766e47a8231a69087133e2643d92b284a584e9262563d4a716a26c5692a13a1a9404b298104643c7a8279764fccc91f126196404a72361eab485a8f64aca11d69e858ca10c2164959651322543a88a95a32c728d30af2d438850a3e053ac627ca12ca50cde9491968088092122a2025c4779bd12e2bca11964b4a485aac22e54f0af1724985c91f132242b89491962bc4a9d67485c91f12e1243b91521e394498af27a254928751212ec2bce911f1d25a949196ac81393d2c224c5c9452b211aa588717629c2087936413e16a8a9671430d65d8538f224ca114f13e13ea587927452d4514f13a7a8968a70a72963d4878ce4043f8992fe1ecc714f2c629ce90e95643a43a4a7364f1)
(k 9 36 0x28a3d412714f3a4a1b2a4fc8791b13615e4794b0c215e698aa25c498959761764a8598970752bc838bb1f452c664e91a64c8559ae0a789b166468cb25aa588f9a62bc838975140fa808751b2154498a29663c859d1b23e27c338f127e1b24b85d98e7a9420ea29c3c4991562365796523e32c21cd920e1e27a86c92a142b093a06b1c435ca78bb24e0d4b48b308d254a108a57413a46a021e43a8e91d69e87483a44e8f5285952b41542ec1d44f23e5d9ea61c9f91b09a0b4578cb10e1b45687b02ed4f31c7793a13ac085d8b218e11e5d8cb25435d2713912418e4e91b15e208e90f21764b835ca727225c5514307553cad8bb45425c1d4a78fa8084689724c35cd328422a42093071364a6932154209911ca3ac12a0325691f22a4c8e924a534659072bc3c5810f125c3e8bb0b258490ab219100f61c8fa50a42524308e5166594568cb0920ee31ce91323a8748f20ea2281ca4c97f27a1e4ae92156450c4e8af2843d82d0b99422a8ac92147c65a022024f581071254b50438e209a13a31c26a420e90da508310f625c5589d1ea194d908213a56c5690f1e425c7a8e929c27c7f2342743c91b21e364868bb10e2d4729261562ce2eca124226c8f8650afa967a86c9262642843692116a394328ad0e4264908823583f89d184b9)))
(br 73
(br 88
(k 8 23 0x22a0d320c07a2f95e29c9504194712a45460a9e21c538ee28e53cef09592e5984783f8af0cc5c8b52ec2547795a05f255012ca17692808317625c5c8ef64d4f12f5cc2e5811362b412ec98bb2362b43b92b3d43d4a76cc03857a4a594e52f64bc7a92130ed491f2a656ca694309708d0da578951663bd93038a72254d303b8b31064ba961e21ca4b8a711e254599d60be80869a8e32c14e3bce52024957f0ef2b41dc7284bd253bcbb09710d2bca694717683ab20a7afe4fd592f652c4d89514e22a2cc4a8f62b4a38278d90a692a65446a7a584b287296a3c4578b314e4549291e1a62ecbf8b999f4e4ef0b532c12ed9a364ad0f)
(br 52
(k 9 31 0x9f27cd323e2644e8950a62b43d94310e23c4f51b1b22e45d84f4eb14e1d66992528a8383c8fe0731dc9704b8b50fe21c478ee41d2f07912a8785ca1a0c12e45a88f394314604469b23045a90d0b53acb08f12bc13a4a8d49ca9083ace914f48417caf12f1d4b293d0e94945254521e778778bb28e25c5a8af13243c6c90121a27cb28f15b41ca908ad1e2594658d914e304d70a116a1ec65885132394568d91727a83ac304794946c8710d6a4a749810b55348083045a93e2647290164c3a4a69ad16a508604a6969272274a29833aca58d61d22027290e2b46b45a8ad1de9e8405452544f4f50758c117d211215b452c2f869942494d70728b5304b08749e21fc8091b2da3d46c8af1d44b46c9732926b43a86992a3950f6845849084f9ae1048683d4d712e46ca112f077484358b510a27cf115e1d63d4990b89726c81285097256c538ad514255010af0af3644bcb953c28a3b90f15e364868e519635cc09820c13ac4d89937a29c284b90af454808ad0eb4e41cc6c83394e1942b915172698578a73028d87592521c5cd6d0e5484e95f40ad4bcc116a15c3c8608b52641f45b10a1946c83e9721ac7a88a8b929235c808850d69089090e1046285a9e210a38843cb93bc1c50d0d925559)
(k 9 27 0x5383e8578f109f36460a8a978978821b2284438c516a2b48796138a404c0a9e18213e2b44ca9e748a790f5b418274a8e0aa29a4c91f25a0d35150129228a3e8cb0c289b515810993ac264568513a44bc4114329e3a457b8a21e155470959d626c568e921ed0897ada4a83b85694513a314228eb20232c9514f3a4438a2ada2d4729651651d2e29a14f41a6608bb0ce3c43f8ad35c3c44a8eb13e2ecb089d16a1c4509ea1010fa3943946d0e24c8eb0f13645d92504a8e92bc598f114e2b45a982164629615641b48099528e5846b89b14e284428771d23ac6288096a3c47789f1ac2746083e9d22b4395591e29083f83b92e2547788d13a48446c338eb10e1fc7789d12e27c5790f2c2484328852caa688098a2d414e6091f1d64947494f1ea364b08712421444e89f394658f22fa5b4728d99761ca1662845a8fa2146283ea2a25ebe8579322023c8578a120243c9fada0b32848da42a780fa789420fa609d62421cc5d8850c21c44c90112a394304eb4f465432a759d21ac4a8d71b22ec1e54b51c1f4789210e91c43c9011b2d083992a2d4419070aa1dc468b3304358871d23c4428bb1b21822087d0b23148684c8c11c40e61795aac82eca115e2cc4e8789b2264269ea3a8608850f22742c93f25a46c6990f14211a3f8468821842746b21a29c6b8870e914f484ac8610a21e4968b321e77825c87394b9)))
(br 163
(k 9 26 0x2966389713a3acb493f20e214968d91253c4a4862856afa508a5a820fe2d4f50e92e45f43c9821b21c4214a11d21b2608609760f1284388d6142808508bb1f43044a8f210e4e87a88513a5c91a071264749272da6845a87aa8211a80a7a0e51d21ac8512a0b43088d0f21e25a85d94218a808ac95a0d921c508b4ac210a3588d0625c82ba568f22844698234824aaea3e23e50874a2a26442949056b2a968ac8990e2728404e93144e8bb15d3c43c42ecb992b2ac3c9b2142274f51d4284534568749421424294921a53c8f93225c4d87893a1d6628b50c70c747c728b54042b56110116a388264d9159142748ef2ce5582d50118a2746c8a21b25d8274628e21d225c628bb16a1e4a12e447c1b21c4952841e47f0a21425d8b90d93a4568cb16a2f65589d30414274869a023144049d1ca1723887496a18aa0850cc713a1dcf10bd97223e5685394232c8686396a274c10a721a3c4728773641acbb1a429c4b49707f09e92a9691e142bd8508a6176a187723614b25cf50a10ee2750708d88f1424b92520217c8784fd0747cb50b512e2eca6a1a020a1e7292510634ca19152563d45d91b1e21dc13d07364659621382b479060a02504e99b90e226c628ad254558b5176132ac81a462ab247cc6860aba22a9f8bb2cea489f1421ec8689b0d62ac950ca1d47292518e4545389d0f246847c34d81236a59722c2428104950951d4a488516a1c4628a14b42b26099623e1e4f50a10a64ac7a853a7a67c4e8452b2164388539762ac1684a8d2144b08a59721d4d907a8d6304968ab12e2746c9493c458c9f91b24e0d92144baf61c4264eb09711a2144c972172235390a71d4214cb1152c2a7831c4f89558c7787112e5e480942195284628991723c54d11f30a3948a95a2c6404b53a44b)
(k 9 31 0x628a72e23482bcf11434549912a47c3c90f1ca0ee2ca28649d3d21a53ca28970af524a694b2640ee698c747c65a022ec3c4255011ca494658bb2343a4358bb0e956c132b890f1ea494428e2524209b2584394698cf8ee1d4991072bc4192a14e3f8570f61e4264b30bcba625acf95a1325589b09913467c6d13e0f2365452c212a3881ec7787910625c3294d1b23952f1a40924a89914423e32c4a95a2a82ec3298323c698d715a52c9e86d22a1044189b11515e15e6c89913632c8f87b2545991a0a241c5d8fa07f12a5797b1564949694b22a22a5684a88615c3e89b09529ce903c8e915a1c44a87d404b53040952ec568b50ea608609152bc27c57b2a2face8e53021769682d86912e26c4f94d2925386b10a32c628f54841ac9092d1ca2d42ccf506d24a4fc8a8b51ca13e7a88f2b411a9090a0d66c83d86b1441fc3048d1e425c469d21824c8c52e41d4728b504f92a58c9f94509528a3c87593f08d2e21a54527a2d51f08f94e2b81d47f1c48a84a96533a5d84c8254728ab2a62eca78321a4750951c45aa5a6088713916a434398e50821f4a58d6296628348495390622b41d4c147c968b30c529c8a9651327489682024cb0a1d43696d22a1a4a594533ab28c53c43a44ca9212a15a538e90a215c869490b221c3887d0d6314cb0990a78d2524bf8970f26290a25a15e2543894510a1049910147c868cb292c883a50125a4e4438bb0fa524428c50e2b08a593f202314ae9432721f4b691519652442a4214e1e4f508d0872ec35846a422c6a48b0a5a264485150c1144629720468e53a45c8bb156609911ea1ac438413421766284a8fa214788790952cc1ea58ca594f1c4629152ca2e29c85147127234c8a9650c420d8505c4af166389851d21d4b28c564492878a1e0da288d70823946c4c121a4c83a4f11ca2545c96129ca49b21c8b1)))))))
(br 154
(br 88
(br 120
(k 9 25 0x1764fcd90f55a43c8b90bb1b55b2aa21ccb96305c54f2050f14329c244991593bc7493925603ba7e29e7492e58ca587aa3650caf88d94334c49c7b09c8ee7789390d16a24c7a94f1fc1062e4970cd4fc4887d2c62e84b87f2ec12eba83ba7e46cb18f529629c1763b93b3bc8f0410ef53cba8792368781dc9708e2445597f2be1ac3f856c97077584b190f2964788d8bb2e41d24b8da2f653a06a383d49291b43c3b8a7256244b316304d0a094f2ecaa99116a20c8f56c3c87b12629c4c8e927240cc190f2565784885aac620453d7f09118c368a72862cc564b096943c50cab8a131226cef0d92e41dc990c9ac64ec4c8488ea2ec509730a143c4d87d3220f6208ac93b29658da913f6242ecb92828689d877ac67485783b86d24450a0e2ea2ea3b9071d624c9d8ba93f434a5a8e2c21a6a79432c64ec838a795e95a2a12e34cb184c86913b3a42656508f65c978bb14156caf0d3174408294771e4244ca9212726045905395b2bcab8ee5fcc095532e60cada4e15e5d94329612f2bc2bd5b30658ca59572fe29d030af2c62442e8b50f2b98538af34c584a79432aa5cc3587d14a17cbf8a61764d85795b4ec49ab227412e7489927252c5d89c8f258c698c613b5fcb305991e0f240a1e1a61262741fcd31d24b8bb1b501)
(br 141
(k 6 22 0x29ca38d912e245275045a875ad25c44fd8b13a2ec504aa9712bc1031fc2566c95e26c569a9504a595528eb183a46926434c7d1636043c86c8912e41d4cd1692c6554a39a215f4550715b48450c5d8ae8f27a90f)
(br 134
(k 8 26 0x14b29e2c29f92f27650c15c8325c4891e1ad0f25e15e6588aafe14f23cb30d12ec4a85d8a63263b8b0a72ac8b18b9a2a584b2ae26c92b2aa28638829ac62944891506d1ec1dd8925e23c6594f5ccaa8a12ce4ec109db0831ec6592b49c5cd790957041323e849344af04c87b2bc528a112632c5d91511e4e82bc7b34c274508cb2c6a5a020809752e23ac9693f13f58d592bd5b0992b2057a72a187b1026ecbf92f10e23c5096529632c4da02a08808344974e5471852562024c89b29c3445384acd925c5292d2e451c34cd141c454ef)
(br 176
(k 9 35 0x14a4e88110f087ab25053f3644b45653f3a43989c8d113a091093274831426c8489d21568195e0f62746c8688e250c399010ee20c1dc388a512640c3687b2bc7f15a1b210243c4fc25ce52ea16c968ad8e61a49589b0ee34d5717425c7b0e5404244ad0d94e44fceb15e5383f0ab0809a21dcaf32c3aca78b525a2ec5789d41c069a1eab92d29e1ed5905d624af93f0a61dc438cb1a20fca397920e2bc38880a725a479048a2a778a78ac9764f44e83caf2176248e5065a9e9c85594e20632c394af4052110f0d350c24450c1e49c87292251c971ea4ac34d5f1745e50f3644e8878f61ea2748708328e3884ea2a25a568878712ec27674a0e2721fcef09d34427477897484b901f4d12429c8b529a56c7a92d2ea4f47583c9ca0d20f42488d404bc9031031ec2e9152bc5390f0af244b28ad14a1227285d9d61ca9e82496a3d496ab209195521e4b469176acb120724e8395215a458caab820f24e57304e503454b905d872a0658d3951c24e2bd21276594568eb21e5653f1592c62bc728f51d64b49fa820970c27280fa3b8662344185f2bc5093b097204838728c6092758ef15d51c5992d3a44f52514f0bb1593948135a18c29d3f08144cba8b30aa57c28e7293f4f4689390ee58c0eeac8391830ea2693b302614348a10e21e4174912bc13d55c25d3f2764b425c7527258c688bb0752bd5902f5d4a3a1e12e394578773a412ea093a24e10287835a7e5d44e95f0ee2bca53648f)
(k 8 22 0xeb3a4970b197f2aa4ece916a2ed5913a0b53a4ac8cd1ea2750705d8e525c2d247c6941cb18831220a747c5d8975652105a9d24c84b92d13a56caf92325644cb1889a7e12e9d9b212e8081326888387167d4129a5549d86cba625e2358515d19a25c1251f1762448395522aac8388691132ec55d3d22a24456ce54845a84bd1f2b6394489d22c68084f5252e61229fa065784b85692b34c43820cd3484204bb28e3160a11768fa0e44c4d92522a9c89c89c92e4e89d8812c647a9e4849197b22657ca196320649c488bb2b61244ac9f9970e95cc4789b15a1d2b48f512240d8b2b272813a4b9d659851c972c63947a9592aa12ead9a20be171564ad92522640ce09a12d21392264b9595ccb184b8713d58b139344d92e41ea51d8b2ae4bca188132259caa91543c5542bcbb0958eb1572bd1f2f243c9391329650ca7a72172b28578489727488aa824ec2847488116a1342d8d128224c3ba8e4f4ef)))))
(br 82
(br 108
(br 120
(k 8 21 0x3b95b1720ca1764bc771ac404e927653c29e749490aa4f8b289f93eb09491dc1dd6124a0eea797f13a43c5c85c8ca3c83b89793e2ecf528615e4bd2b0630ba24c3a4831722844115721e2ec2084caca1062e91b12f56ca58d71721256710f25e11e4f8a59ea10441b0607f1dc4f8f52860ee2f90f51c1424f95b25e23c4e8bb0a48f2122ad9471a627c5d90109950c9594e1326b902047a8e2ec5794f1dc8190f27660c5942287f14c9599a21e3a4808748a792257853a964e44e87493e4acb31970f625c3f8d713e2ecac85d06b2e453829a4a194ad96125611ea3847a02104c7)
(br 128
(k 8 25 0xb30c709d857acea28ab1944f94306529e565732545152f14f0bc12a8f8a2ab653c4f89786b2b2479230955cc7704a8c7514af9650ea53c4f87921e4ec938674ac5ec978671cada81e52f256cc8af88118e27d6113a1025d40ca9391f514508a2a9e2aca18bb06b31c9da260812b6b089928255caf99343cd895b2766045588f0ba6144c9b52822852729e5349791312a5d53d06ba8a31cb994325e28a9593d29e25e50ccf9671022749f52c15e5589738244ca78790aa27ca598b0e549ce9)
(k 9 28 0x23e302bc9250af17930aa28b1a5635cbc8775144786695629634d7d30659c5152f01a98eb9852d714f4a1055b16aca92039284638826d42843292f2d257c9f9a10a7ace1844b93f11e4bd1f24a077514cd089922b98284cd25e958328ab51c0ba23c9160c2bc6994b12e1d56507331cac8558829c853cc72721dc7ab6213d5659909718b2bc7299908274844d7d27428a18e23c9525e51c5589599a2ec358c0b3213e48a926d434d7d04ab02208a793a44c749021693a4ad96728a0c2a581d0610b314c4f8c712b1acb3999524c09132b2274328508821027a9722760ab93f1e49717f49d5903c92e4ad830795d427c4084baae74813a9e8af2f23c8e9172174210976dc24e5385f15e24c6b88215e4f456c3c92e5084e8a3a4e2cd130489d227d3903c8f6638acb0229e102898a72ae56c9e823ce91ca578c721eae8899761722cc5390f2ea204208c2b08196c296514235c2c6578ee4bc56d455242bd6112f4f4699771ea8d88d8d712e2ec524bc93d31c20c9d28a12eb08939251225648982d8971eac5897a5653c2cd3d0d71cab08b0a8a08f1d43f98e0ae27a639a62e83a82c64a97631c1b9422ca208e5306274ad95e1422546b84195e3d43185098e18e2089d0944bc5785091e58c538e518e17d5e49513f52c958b0a7a3584883bae60d695857a7a514a799a05d5149e8cb11e5844e93e14e12a264ad8e50d227caf0b234c2ac973a541)))
(br 128
(k 9 25 0xaca8a4342bc479222ea3085792e10d2bcab88f064564ba93b2ae52d0305531c4d92a19cb08b504f8ce7885a882394cc89d0a299f3024ecb1a7257ace1872ed4b1362725a84ac6927416a978955d4525990b995e2d45d8ad136ac82bd2f15b40c4a93207263849d2f394b08d61ca14e4e9630788d6208a598e25cb09022e606b091254af29e51c6584a93e23c2bca149c27d4b10325e6b85089d2965d84c98e33240a2615762d3d06b0f10fe6393b0a49e231c568cb27c31c284af13647c3d8cb15a4f49d94e106234488e618e58c81063ab22e297893196515990978af3c4565750f11cc515992962046592e1a32760ee9789527a40c898752bc3f8631bd25c2ccc71024c815e4888112e1cc1dc578970ba5395b0af4ec43c935646591358414239961296bc86389f0be47c8187f2f27284c96a28a5844d93912647c2f865a9e4ecb189ca262c2bc93a3c81e4584f10b1a722e8e51a440859c5d0af2ce31c568f232c8f88f8be122c083391e5e455ab20693c4564c72fa064410c71e2cc817417c7909723d6107931c8f9791792841dc509561022087218e4a93d0b29085343c83f89f1665789b1261225383c8c67885912a20413e594ad9571021dc538af3c4499130b22549708139457c50c3fac62cc3a88112e584ab09f52ce9)
(k 8 24 0xc23a44a8cd0b94841e225c3f8c729a3d5471ca5843a48112213920e668d318e78a8e1d24092d1ca24413eb28912f2a09611411a631c4894b525a12b24bc57895179484a70970c71071073c41948f86115a1647289b12a31c5b1ae4ec7aa8e5e4ac94e2d4578ea0a7236a38908f115a43c4f97235c4785c8fe12129ccd11f56c5a8af24c29c14e758b0a76524508af16a34c6688fa8e46ca58a3a4e53ce91ae4ac87a7a1131745e41dca11e218eb288d8b25255b13621ea38788ea11a56c908490b22bc3a87293e20c6b0d72542bd3d0af2b42e4a4902142489762721762423d4a4a3e5c8af1964f49d)))
(br 64
(br 128
(k 8 30 0x29e97a922acbd89f1ae4ecb18c728a13a26c6b29a594ae8559453322cd712c230a584979713322565844d93a1645386921c6f4b087d174c88698bb13a1d45a9413325085d87915631cd109918e274498691421e4699912ba4a82c24894f3a2a4a7a296898ad32a0455144bcab13a28a5ccb329e58425c6ba26122468ab8ab4f435c4892a04a94e44c438d7274b089f154ae81035c4a727a2a94929e5085385392a1dc418931a623c4889f1a42c6508ab25e19c9e9490d2584489991ca43cbb364908508ab0c713e53c9d9270c73944795a7480fe69a8a2ac818d712e2cc164bb18e16127c4c82d98e5a8728d323417656a421761e4a789b14e16ab18d33c431c31c491564a8a49630d20c50d16305995719c538488f228a729321a2434950911a46985511a13e5d95d36559)
(k 9 33 0x3345a92552c4a82a99a5344f86890e0c25a97634cd08688ea4b44549d1260a152c4b8b22964a84794e1e2a38cb52413a348adaca1c465ace0aa34d1f046d5b52478a5e0695a53d2262b434424d3d23e2d45393219a25ea4b3202aace34ac202d4f1122ad97610e8a96113644c4a8a71323169eab21495943c51527a5844a8b51e409b25a1e48d8d30bb274499423486995a334d08e52aa1843a959484103455212764949f8a12ce4bc7292d1ea44c4ec7a91324627ca792d27e664b294547cac9472e447c51c30995147171594585152e43e88a9221dc6594e1943aca385f11e5949313b4f4928638aa1724c895053a8e58c958ad284284b1853a8e8d89e91f1613225056539424c51ca713225497053841c7d5a4a094924227c569423a8599e218e2ac3f9552c651ca08f11423bccd3a44f4b496328a2345089912a6c42369e91521a5f4bb99933e53c6986b35657cd091f13d60c5c9452c6c089e8bb18e68832ca3b02454d09ae2ae58ca788fa8a2ce2ec952e623c6389e9ae40c8aae21715944897d17129ead915145284928a7b02a58488b2a1e176a292724a35d2f1572ba6048d8d312249ca79631ae31c8a94719518b6047a94f4f41425391b27a11e264c711b3454b0b328e8981549e94239432868963254bb5040ce28a55a922cc4890d2364fc8799a14b1ca488a195d2964b48f93e34c5d87aac608f56c8f92f0f62644694e2ca86872827d6129c598ab31c53cb292f1326b859a1e2c250452452cb92451510f10f584d4a7a1a22b64f4ab25412a8799aac81562cc4983b1221a9630fe7044389585327c478b0a2a29cb90a70a7156b08931549284b8ca2e2ac895b621d4564990a15042849503598e244ac99a156172538970924943a95d256234a09ca74859cb315b244b18bb0a13349585589f51c2cc8a95943c34cd70e929c43c4f89712b4bc9d3c4d9))
(br 58
(br 120
(k 9 26 0xa78cd04b9566c87b10617413a5da96ad8992c24e458c1ea41c388d12724c90d2926699527653d470669564bc870cd1e429241c3f8c729ce90e91b249850a4213a29c7a93e0e2484bb865126654b50cd2b6ac849c92a725243445d9b22964e8b524256491047b062ac2b9672561ea509420cc7a873306174358872ec21c7f33e20c3c87d0a48bb4bc911672744989f1de2d29090314e2d4af1360fe0673a44b93f1dc26cc713f16ccc8759261222ac9085913f2c6434ae9492d20cea588f1a4879421d2ba87494e06729c550e946c698339760695249d0a1364484d11592bc3ca2a06a5272bc4d90f1425c44998b2ee1a224d571ae97826d2729cae93b0a158c284e90aaa4e56ca38792ca6448a97111a58c4995d276e88488393325c45094f31256d21149142a581c94913a1644c84fae25a8b982bc358e21d256d492ae31c206359320e22c96a15b069484af10626c244970b20c4a58c734419c578fe1a2468638f224c698a75641b2689570b2574cc89b2063a44bc9d1032b25a8acac634c2bd0f1ae12153ca69412aa584688792b2638a765501)
(br 116
(k 8 26 0x161244ac8391421545690123e164469410e21a44c91e22a47c838eb2362345695624c3689514e24225c0fea391513611e4bc3f9221643694e2cc46c9d94f2b29e8930f21c4cd048ac27289f9a61132acd90ab3bc1010a711e9095a0a7484792922ac4b8d20ca95a26cb0ac645450434869a2aa789706928293834a26242be9420a183f4049693b12e524a08d2248a08e227e53c2d51f2d220e4f88f0921fca49b528229c7d08085682f29c3291e26c2f94f08f1fc4b8871661425581a5152024f4b50e23087927a4fca5ae2554a49392d21243097d36a5840d25aa2a2cc4f4a7282de829ca123e10c728792922cc38850b2a46814e69a024549f81937a2ac4b8b30fe1c495034d0127a4ec9691f12e454928e50ca2cc388b56a43c9992640e281957166524b088d12a29c9d92d564564599b20a74848a9413345fc8a8d946cc7)
(br 104
(k 9 31 0x1761229793f0e65d42ad1313f654a5852cf531c524338d2292ad8a5a2a25e4789cba61ea47d210524d92ac265150ab2ec2c8611222cc6989333418e5d9361730972442a95e808ac8b38f2489750be1dc4183d12e1c43995e3d43e88d06c939564ab12612289965113284364479760f25a44989d2729089b0d351c5a43c9591712753d0912428aac209c956ac93d226156908638f23ac468e51262724e85da0e132698610ab3bc4bd0f1394fc53c32caf454254132579592accd0bb27c2644e8ab0ee24c4f9660d913e1ea8f9071d61ea4e84e976559610639765084e9de40410e2449ca3e26422a2f8fe27c47c970870be41c4b8e60beb083f84665c6acef11f1dc1ccbb1065783e9261560fe638772cd9f09709721c15697a722729089ca262b243c7912131c58d1505d98ea582bc8f0e22ec6588d2b224c5999a3388a87a93a13a5d936c582266cac24bc2453f1d61549e86c9761242451f36a2aebe8f50bb334b484da2a2b2908c711523e6d4399211f42c8790c724e1cc2c8970f2508931340af244a5a0234c9f857848893af234cc19b21649cab23343acaa8c71264fc6696356c3648d2d21a63e86c93a15e4e4bb1362722ed47159594265410b31568a86c942868564690cd2ac3c8b083ca0226ca588fa725649d8bb31c4989d2b40d21223c8a499a484551264fd1b)
(k 9 28 0x272139584da9672267444997d2b65c46b8ad89f15e58ca79710b25d9896a41a49109e8d253d1f1990af49ca5971206664ab96a4c9631ca34cbc85098e2549082450d0b50ec44cc70b553c595590c713653ca58a721ab18e50aa9c81dcaf13625c2e86b1ca5f4908c711a2549e86923c530ca4ac5a91f0d488f1a46b2262cc909d110e2549e89b0264348cb5cc89afa2e6868818aa24e52caa8b32424f49f14f35c910aaa72918d489931c4993a0551a4478af1662d4cc98908f58ca789e9ae17421d79226292acac2165010b8ad2ca8b1826d590fe3944b8a71262344a8650af2450109c853a024fcb498928eb0999274790939634049291512e2e65993f1061966542bc8f12e0da2cc6729640c14c9f27449c771714ac23d611ae2b235c2544bd27404264710af27e55d7110344c64d6110e5581a51304a95e5342d86d33219c3d8971ae2cc18847a8220d5925652c5648d0f263840c9118e308598ab0971392fa5748f89722a5794b244504c7132508558c729a0baa49612ecd90bb081ad28f8931ae164598af0610af2848190f1132ec6394b0f21c4d92b27a84fd1f04c93a2d24048a94f24627c5aa4209624680889932638509262b6b08274691c41c85904e87f14e348f209d23c3c8b498e18e5588d1a62d4498590420e45d8aad48254af11e19c3b87927624d5932a568be838a1a1e42c9992822823099a0d90f22ec3e96528e49ca11323348a87aa926447581e4a15851b))))
(br 76
(br 128
(k 9 26 0x17515707d14b28e56c5991f31d63156d4858cd93a45a858d732449e92f16323c0d20fa2bd0d28e23c5255b18e3445d4aba563a5a927a55527055834a4e5c463b521f513097b520fa638a129626d4f093a5e1365cc3b94f6f45a93d35c06b9b227d711949d9912722ac748365711145094d1662d4489553c40a72745084549c3c55725658c7489b1664f48a8b56640f635c5798e644a586c94e704508538d223c1acaa9562263e84a9136d413aa18a123e55cc997f21eb381f49590e53cf10a1076cc852d8b22a9eb022c619c1fcaf27624c368950920b52bc498d718e1b4b2a1a25c26cb314e18e10c4b8ab1940e4770f62443f8638da23456ca78e2578d71061221dcb30ab10e52c6b8d610d2545991f27c3c43b94e4f42ad990539e23c9b20cc98e53c3b9b2344d30d913d2ac689caac847ace5e4ad90d29260c29991256c294306ca3eed89593e43c3469590f4bc1e41676144792a4bdc112e508a196752c31d13095077564ab0959b2174368c70fa23c299432b62acf115b2b25986380e64a8d215c0285905a0f43947d15924c55d2f12725e898788951fc3644d2bc468579660764e9a21ca4d94f07735d4508f8d229c508489792b631cb891f0fe276226579c912615e48ab2a28ab16a28a53c898d6afa0d2208b52742b6ac848b52082638b522a206558a1664ad)
(k 9 27 0x4541422bc9d84b9268a92530259ca79551ea1031de4ec5a89329e2cd4b2745c5590a11ea6692f3c44543f94f52429d790838653c48a96729e6c4c08b315a3945a8af12a44c499594e46844e9810fe4544a8cd3622bc6395947c3a5910ab13a15a382a28c722a1266684994b2e53907f4348d8b49e20954555b091564d114f14f13a5c9252764fc7596319a2547484d142564710054cd12a40ca48a74547a96714235c979252b244c254e91caa0846ce918e1fccc8951ea1ac3288993a9e94712653c9723e0ce51449a7e0ce3f87323658c358d30f21566052b0979a22cc4787907f5149f09f1b43a4ac9ca08f89327a3295b1e251c4f92e0b325d1511a1dc3f8d3236488688710d621c8995927e58c8194b3d4344594f123627d0f0c735c2cc2ac8311e1e4348912740e65592a0792543c4f511e34ca1019cd125c508953343d4a081955928224c898aca723d49589599a46c33434a2a21e9e9a21ea19a8a88d24a1c4a114519327d1f0cd3a42cc9c8931424947a8e92567895b06890d086166498570d6504698ca2744689f24424e4e48f0823a44e47111a7295e145284208a39150fe20c2688d0d243417a56282928e91492444e8489ca27aac8451410d721c9784f491564868c71a952c52c918f2082b48952561795c4a0a723284e9031427a8368ad8cd2561492f10e1340894324a3a4f129cd9))
(br 108
(k 9 30 0x44cba9655844054522a4f44a9991d225e0ca46c4b94e08f52c27d2f236394b089721e35cbb11b4f415650a2605b14d5144390f1961ecca93f2844b87125421e2a8e512e808489d2b887905088f0a61c43b89727a53c87850a76b899a13d19a24c898432843b9610ca4bc3f8871ca46c7889112e1420da4f95635c2c84886b29c2445393aa081424a853a5e1944391b23e524b093d2ec639131d21e43d89713a69840c58cbb23e4bc9f91b21e27ca10f21c4f50f12021e2097a8a4ec372263a4668339611e23a49f18e3d4a10cd1c41dd0109f32c31ca70f2b884fa82272728a082ab02404748cd0e23d4538930fe1943c92a25e4f48f87f13d1cc8d8c71d2394176398c72364a8650f26995e19a2442ec6542c2c0a7a5e4a28aa44c1cce90878aa668399221ec1a24884f98e438124bb19a1643092a508e50d125c31c394910b24e8898cd21e4ac9e9611221248a84514f2844aab65ccc0889ac24e4878c71d260c8f91527a244958aa1423d82aa0224c3f84393a3943295e0cd56ca08633061ac3d92b2ca164b093d23e0ac899493d41e2538f2c482764e4713344196121a1244f8791ae1e253ab208f0ee394ab13d2025790f1ae2021b4a704e94e1e46b1a613a29c9f0953a43083883b94e194728af244418d218e0a64789f27e17631c6712613e3f8970f244c27c5592229c29c651030f22ce58c9f3d421c638552ae52c9f87907925e8795b12634c8d87b22625cd10790ac93e3392b3023c40f24f92e44c328e908646c272b8942388a592f0b2a5e59cf11421c425eb2b721e234868ac20e263913274b9)
(k 9 31 0x1a6b8a42242bc95d2e48994512a334da8612ca51c90a9e514b38b2a2658cbc8ab1d62543ac6119a2b4698e515e0ab2ca688e524a2e21426893a6445799914f4846b9769c8076a29752c64fcd1242254668af1e41723d4a129c4e490ab24348d861447d7914f28493975485150818690b61dc659274e4da9912ce44ca49650c22bc869750b9176508715841a409213a818ef1421b4899652eca397235c57ab61593ac2724fc75858c2a97290a3e434b091b13951c565150cabc8af03881a9722bc53a3e1943386922a4e8509211847292215b3454111514914724c52cf52065c8a589094e3c868aea1ea4e4ad9670a72e2908358ba24ca1043a2a2ac9085b21e22a499031ea4ec5987b2ce1c457ab21ae2bd2f08aa96092ad87f242308ad8a394e669e20245492eca09b507234c4e93f3443ca7a1720931394849d8912e4352348c28a86388d95e49cc497922653ca113918eac85395529e52495849ae21fcaca7a2542ac6386109151c3c87325624c7899a15a0915e4b9163284b29b547c28457a821c4e90a708727a5083385394227850a421342bc930ba13a3587f013caf284284a71ae292c48a4af212244c4908f27c439760ce35c6113d0ee4a8578bb0ba698348912b44b84a89d2c62ccd109115e072328d712a2b4711ca1e23c8338ad1a61642f8d711e1244a82795eac8558af3a501)))))))
(br 88
(br 172
(br 119
(k 7 18 0x2448f9d627a6084ed1f2bc2bc49a4a16ce90c12c2664ae88aa464bc499395043c8d321e28224ea39e21152723b8ad47c4191e272cc97930a4bca18ab88aa864ed6129e2824bc6993b1767889b4841d44a8908751ca2724a91e43c6988134412647cd31765c8939390af48d0d)
(br 87
(k 9 29 0x12d2722644b8d113d282aa83a4833945555b22a0492548a8cd24a5d85dac21763949312f43c5049e89e8a54049292d141254a693b27e1231dc9ea3e0668a89e8a522a5e4b197320e5541dd3f1ea4949792d744404791070ee9c812495276534d48290e26c82c8aa9733344e44927a3949db723320774f4979974049293b2d420c294e50ba748c9890ba208fb7e908921766690f1634e43648f93d4941dd1554c24a278770d225a908b52060fa608729d21e487ac20ba0330e2aa8aa01e5035949095548c6c8ea24c72895161614d123c0fa4c92117627a4543450107109c8f04920c438729220924a94311554c22a4a8e51a26c83884a891069395010cb0d2368f51821ea394d90951ca6887211a07511a918971dc488469cab0868820c77364b489712a264245211741c425a2492a174e92ac23cb199764c658cd20e9f9933945388f20e334ae8934ec97883ae22ec87847a7227e4e59f2860714ed251234042f2728450fac289caaa1ca1d446907176554a1aca0722c8b503a88d10e6c8390b253c9193f12a246aaa2a2725280e53931458d4107511e68a1a2464348396f2aa272978628b22725d880a763d4bc95b12f0ba14a9c8b51ea1e4174c520e5e49fa422765551515b15b434ae8e91b2a08b88c54b4f1)
(br 83
(k 9 32 0x13d15528e7490258cae881a4a26407a92e40cab0b6534839b20a4568eb05589720410272a5a27aa09630c1494554479662542d86d3a4304992f210241c590f2b784f4d92821221226c86d2ac3c94345408247a9a409ad30a5d41a9223d43d4790d225a494a50fa2c6b88394411b44687720e11e4f5033643945fc47a5a049d3d1fce52fe5c4839033645545f3a41dc5988f0be9199d58447c2e22acd90ea43c3cac29c83948f0479ca304ab0811d42c8ad0d945436497a1e20e4e4eb08f9221b41541d49124a4088d0f211a17cbd8953642d8608729b24b8b78c11b28189f83688d2050f4f5d10d924a4bcaa8aaa821031fc2f8ada7e7285b11f12a1142c8d925c51d0f08f94d3a4eb2861b29c89212527ab7939334195585152760b26692f0b18b28f92d2861d69c8e511f5e52104b90243c488630d91b4ae9210b226c5686c95b04b8ba154f513250c9c8ad2427297202f23c4985b2c62c23f95f0992728792328647d0116519a1ca6ca1a1b23a4a387322a2543b941182157495612424048f93d132698918698c111e24d012b63d455c4799325e4852d286434294d911543cf1)
(br 75
(br 120
(k 6 19 0x1752061e5753323a4c52862eca090f13951c6993f1b23d4608a38c51d226ca79652069689392d1b243d0d03d8ee26c878b91661142a85330a2447488d1324846d13f1a623c968969d2304879021224049394117643d15)
(k 9 33 0xcc8aaa424041549e88127e8f8909ca1824c90f07723e9c8a3a5a20e05e4088f92a2cc759d23223a420c711255e443c9c8752cc1ca2e8a50bc3d5a113212aba877040982839b22023940aa4092a4843a9a223e08f4850118a26c5cd7530a43cb280e690a3e2ed551994f41ca4794a3a448474a5a0e5664d108a92a2942e9b21072aa248bb1ca2952510325aa382cd730e94f440c3885927620ca193f53c08223dbb2e652c9d97f1824fca192f43c53cbb0479b2c289d91a28eaa85aa0241c4044b4b9a3e9083647134448492a2a408bf8d129e23c9f8732424ecaa901505530b518a4bcbc91523e282599010911ca4045da424e4689261ca31a31408339481244398691661b4689554b42493922a40423ca18f525a1a52109caca4849e9672f245480aa6083204aa9392024557f0812ec23c106408d114a2ec818b52aa969151364050f0810729022f9260da4fc72a8e03f9ca2045284798240c2087716f1b4839b226c628d32e2485251ca594bc9030820a4838392b626c398e92aa1242a97516a114529214b449d15127404394790a51ca9c8394d92765c42285516a2cc4d8599824e469a4a043d2d29e4094730a45423d2708a6c9212021fc749390811cc598b520c51cc51a22bac20e517617cd906c9ca478710922641712ccba93f2862648a8d136475139154364c10690ea3952108118a18a2e8b32aa2548a9432720e4e913b11549d012ac51c114a69b21ca24aa3a721b2ad89ca0e3d4908245031b28f869a2a1253948a8e90fe47caa89b25e4e46288aa423ac83096a4a134ce98d0e2664979852864fcae85529a294468591325544d91543c1b2818f522a11e7297624a314b3099344b90584e505c9022e643c9520e4944c8d10912cd2d2864e44684c93961449c418d327ea69b25545a8a518a4544bd011015050d))
(k 8 27 0x10328ed49792c21c43c96511a7349284a90625ec593b0953053d0a78795bc0cc732c22ea4884089a9681fd2d4344f53936453c969722b44d8364d12ec5a83c8e516a32c5d9752c64e50113f3c43c46ca2a0aba5a494248d32ec759630d10bb484748f112d24a6c82deab92325e24ab28f52eda90771023a89ea761b2485870d93348f0d324251d3f0b7ab653ca393d2ae60cb9923276344368b92a634d1f0a394f19a36458d531324e4c29d1126234628a5244cc8d312518210e6c8d133a34d610912e4788054c1172204698f12fe2ac668e681840c9112536469860a423ca0e04f4d95bc5c8ab2a6164869411d63342cd151e23a49192123e52c5a90123c5f)))))
(br 184
(br 145
(k 8 27 0xee539e225a4549e8c524a24caa9032bc4e83b8910f524a4f44993b29c5698247c3c48f08a9b24a88109d94e74aca44ca198124a5b4a389523e4545a8e90e923c9d89d27a0d912a57a7e3353911b2c640c8f9660ada826c9ca050a824e43595e2723891f11e334928ad2ec47c4a8813ac1155bca195b0cd29e5d89cac25544e4e511f1e48d95e434d104e4af4f48994f2aa534ab9432824b46693b2b69087591f2e4264344899531e29c8b91d250cef0cc95e16f53d3d1032ba4843ca7633501)
(br 163
(k 7 27 0x2f655d7317661ca596d1d653d392aa1554943f8bb4544ec8129a32c4fc7a8eb29e47c4094d1728389c9b23442729284b9d2a088f96f4f42764e51527ab489d94f272b0892a1a256505012061ea53c9290d20240c658d929a23d1b12543c41c5c92b27a4fc0fe6c89d1762e4478b53d440c9e9671763d56d07f11ebf85c9d620e434d10a5b168f8a084e9326087aad243d2d)
(br 82
(k 9 38 0xb90e90b2b8a4b490aa62cc25cb924a53496965122494ab85b0e659c6995f27ab794b15a5cc9593b10740c59a3e09ea3e59c9292b5bc9d94e9c95b0578e51ea58c9590f0f254c6cb8a1b2cdad20711962b4488b31cc7148f21ecc8e2902040a5a6c92b16325a39925242a085788128215e6c93a27a5e45c9252421729cac21b23a43c8b924a1ea96a3604ea720c25ca4227a4e4d921e2b4bb0eb15e43cc521a102484928c515e78874874a7a808788e2a4277847c7898113a4b4b086ca5625475a7246c2728f91b21ea686cab623e6288f97948418a9ca4a1b2a18479de4341d69c9612369e890879405a11610af1b92ecf130a1644d8711962b48f80ee9c8f130655d6f2c21d4a089b23c5050108f20e27a8d9d21e24e49d8f21b28184793a1b23a48f93f09692e479210f232c568bb2041032764944192b18c972e425c27a4bad24e45d8d917247ce513943c5987888f08f4ec47cb91a61e256841c8f33447ceb0af32ca70b913a3c4ef0b94358f)
(k 9 30 0x18f16f4f4af93f2c653c8a8a7a3e31eb2890aa629ed985da3616a438d11a112b5044953d3a45044549d890a7a54c9fad2153276b494f47c68a0e15516a3948989d0ca8d24fc9692eb4b322563944390317646c669132864bcaf94f30a534ae9150e26848691f1d26c8236349530aab48d13124b47889d2c25b4488f229e4fc5094320e106629612565949290d1a2364b914312b24a50cbc8eb4e4908a5a2a15eaf86891e24280867d391d25a44e52f4f44f49c91b25a0cc4e45119aa685393d12b2e51f0f10ee3a468a0e22a4f49d9ea14f19a3149f865a72908d11ea23c8689917215a2649c8c55044e4d90d93c45049ca2a3a44e446d3d4ac4ad011010d12e51f0972fe8988985aa0e92b6617225a958ab85f25d210e62544d8d1132364e511f18a1f44d8b512a4549e9134e43643ad3923c4e45c9221dc25ce915a2ec53c7aa361764e4a116f1394550d050a3680817247c6c9250e63d47125c8d81b49724a4ec899d22ec658ad21c2bc8d8993341dc578bb1b244c808871362b4479e21023643685b12e2c27489ca1a2bc788cd13b404a704a91e1dc4b92b28629a97847ceb17c9f88d8b953c4ad5505091e56847cd329c4884b5034ec34c81a4a12a5bc628f51e264caf12d3450763c9310122a1fc9f88f1a27149e91b36658c968b924a3d50f04f1e223e9c88f8af28655c5bda1484454d312f34447cb921a14127a4ec69a4250ca990d25622a788d12c21a67490243cef))))
(br 178
(k 9 28 0x1b25741d4e52a666462a7211e9e8790d9274598810d9504102a0a3624ac88a0a5a2b4878b49393c47790d0e51020e52be2bcae8f5504d911b1b2b487930a43c2c64789d1de66455a72083a724ec8f15a52cad9552565e49e95347c12d204d92ec12e4098a09314e47c569071669c9431de5c8b083a9b22ec598f521e2b42e9413c44e443d3b19a5d4938b0925505150499b243c5c843c9318a1d4568b93c48f8af1b43c50d09912d364d168429e29cb18af3643945cc7a9025543c89915a3348994f0e92564993f4f4cca821e4c48992f25a45594325e4fcaa8ad125305071072e42ecf121e0b92069385799a58c7586d0a53c4cc8ab4e4778508e91390ea7885c9022ac8793d31444c24a5c9d253c9e8c11568f83d56f25a6890d14124a5843ad394558f09dad23c4cc95d3020e946d2b06949ca996123e059294b08792ba344698ab0a554d3907d6245048fa2a2c246ca19551a2574a68ab5e43448d98f26486a020d91d29e9892f2614305551724ec2263a4ba8cd3523044c9812f22b541494505031273944f4d11414345cc504f12768088da1e1d22e4868f13bc4054d23e11e13a7795d0da40c6595f0be2969f86994e43c688eb0e547c495072a69c853c608975048f872981316314b39251722d49d9393a4a98749e23448790d4b5470d913f0af8899e24ed392c646cb08c08da156959552bc5682bcd92ec770d9434364b31ca12d22a33492932608478f11ea4b4c48eb13a364668b3182394791020ea4f49f8812a656c348791534549690d075404bc9a21a211f4e4aa90d2ba578a53bc3946c9722c229c4087f3a523)
(br 160
(k 9 30 0xa993912d272a3895a4619f48d551ea494334b485924e495150ab1e226cc51252d248d211b328e4053d0f515e3bc3a89d3043949093b25e4943aab61ea0ba6a49d89d394c68ad2aa0ef3047511a4fc928f11554344ec92a2a3024553912f2362743a84ba06284454af4046a44a9810e53447a92521a2ea8a8579224fc2bccd3a665c49857ab621c7594711512a3d49c94e2ea7889d20e918404e50c16043e96d21a4b49f8f119a3d54d0e5314990e528e0692da8092d2ba9c84791b4f42495b1012724849293d40c838909de2cca512510346c2952711b34c2d83448f2ec4f423d1b1fc3444d1471ca2724e8cd0e53d424d2f08f4948a90325c4fd2302a69e93b34256c6588d254438e61d48a8971324e49285d8a513256c92b1e24448c5709523c11b2558d24c2689d0b7a461dcbc9610ae56c2692f14e126479ca57856caf0d6344928cb15b20c1ec870e5122654b68721fc5995f0951ca5383b91e0cc48d0325e5581ed5d0da2944c9e26c824a4eca79a1394668a50f54ac9712d58c910d61dc5985f0b224cb687d12a3d4468a51611ec5088313d23ca712545445523167093a4a54c7896727e34c971bb44c4956313d48c4e8cd51c658529a92c25b44e93f1823c46890d2ba6744b4928e515a304868a11a21c44e9a9242ca89e8a56643654d0833d4690d90509a919a46cae8bb51c9292e244728928b24349089215a1224789714e438ae8e52c624e8aa0217634c309de314aa9021ca19325c508c124a57c9f8cb2c68d85293d36420496ac212e9c89692554c534ae89911a5d4529e224a097494e52761023649d8f11d61ccb19551d43e8ad23c25a4b8a115a4949d88f24c4bc93a0205323c249610ee54c788ab24a1b4af13b32a4f4aa9c141c34c9d8af3bc3bc8389548ce9)
(k 9 37 0x2de12a4043a89eaaa4bc728bb18153d850fa5798d27e479071362cc878bb33257427a14d011363349f8b348c778931812d413a8995f2c653c40567296334979a2176a3ade20262848cd114a684629632769392b4e4608272c08753826c45390721e2ec5588fa0212668ade6647a92b5a419a40495a72a989189ca8e54d2d034a721345092320e3d4488749de5c91b0479472463bccc90725a2642e9554e4f12b624e4b56116d31a23e4bc0952753d20e3343947512258c1a4bb63c3bdb3093684684d116d272245535bc3944e9536243951b15558425c4e44e4af294b098902b17453a0214a0eea79432c27882902991e248c515609a5c872ab627a11e34e9e9932ae32d6f2a640c23cbb18a3c48d92d2c253c8395b28691a4213d0ab47c2e653c5d8d15bc8f25e43c7892b16f41d390f124ccc89eaa614a5c8728ea654ba8a396f20e5d4cc95b1a29691b1475847a9b216a09713a54d6917234ca192718a5848d92320656ce51691d42e48fa5a12147d632fe1569589e97616f394c58d3172a390f0ab9531a64bc198ab2ba50ca5ad246c5d9472464acaf8c513b43cb1a022021e4f11a2097394d91ea408728394a54bc7887516a314c092320e32c8d9272864fc4095b28e5850d)))))
(br 82
(br 172
(br 108
(k 9 34 0x25a49c248b902fa5a0ee9387f2c635c4288d1323c895035a7a2eca7a5e0f24fcb18bb06b2c64fcc2a1e27a9294327649c6b8412caa489e92d106ad8968255714f52316124e2e447a8e0f22cc4aa2619949c918ab18e25ca98b928ac086992516149ce90bb07927c92a3e24e48c3a91f33425ca2853ac221e27c57c9da8a48cc794d09f21eb0a7a2a629cab9631a61d4b0a0e21e539031661cc2e8e925e4fc3b8cd1766353d29e5e4c295d2fa254b1a4e2ce4b51f07296329cab04f8ea47cbc90768421e93b0215657849c5593f25a9e855a8a6b8584b32c652c585951ca5d4898292066144b5452f23a4be89799a47c8f14508158ca98bc92e35cd68af0b32063a48f0ad8cd5249e9796142924794560435cab19115e50c9e90f13d664a38d32eaaea4a4881ea2092a102a486b2c2514bc89396625aa38adac62b65e54b2265f451cb1a4a2ea6689e9473a5411713222cca08a9a7a27c248c524a24ab78c728a584228b92ca38272a72041c9f27e44c6b8f210231c6b0810645244f9ea53c2263384fa925959913923c5e45c8dda9297a5a52c12e27c5989110219c9d8492f6264b38a3b325952d286cf90309f89f0992bccfa5a514a794348c74811523082c286952f5744b54119a7882557327a49ca684f92f19c28a08a879390ba9e9532fa08f63d132f258c49d5b39431c49d2353c24e4bc81282cc82bcc3a5ea4859d271962bcc795329a28a729231e42924ec31d0f32a17d3d2f252c349632ea5349cac20b32d253455a5eb8806912a3a44695e228b3122394478812b63342647949c4e45f2c64ecbc94d29252cbab0a14f0af2658547d01)
(k 9 29 0x584e529cb495d3164e4668b52a69e8d315e18a978488a2524498c70f25148687125a2ec52409213ea4a5a24c9d89fa46a385789313627c5d89392248c4b51304b8eead89c96628e2928687720408234a826283488698a2e834897a72668246b288a24cb89433a4f110d2864bca49390e54f45793211e18a5ca4a12a1e46444f4ab2442888114727ea994518e2ec96a3e13e06b97129278ab627cc512a334728584a78f52e43151f2825d8ad2729084bce509518e18e7298b0c748c5d859956584a9a7a12a335750695a458449c579492fa6049195323cba8ab3a44bd4b29a018a5e5a472a7a26cb082447297f28626cce9792ca5252f1a4baa8a0b5264c286928643c4f8590aa2ec4884ca8a53cb082098e54d390a1922b18638388650e528a938c74f431d232c62721142c89f16632cb194f0fa48cb095e5d42654d1e42bca785cc9129e938cd1362d42442452f19a9c8bb0e5204918c72d258d0d01a4628a70f607ca68ee5790f29631c5d89b2c62d44981ac4f8b30aa234b196119a9cb0a25e488579d248cb88812ea0978d2a094d34a615493c42c62c64eca795e31d8547c204654911631e48f8e50710af1e43c491156156729990b2978d2a961ca1caba94b15a48cb1aa615e2c63cac214f2c2664d098d2fa7898512a5bcb191f0b254c72a7216a6382ace50cd2042c95317631d4348501))
(br 178
(br 116
(k 8 24 0x2d9792865346297d2c2524a593f15a29cb19471723c424c40431a2639475875a0e2e6539613022029d9472c69c82722ad711c453855a028f8a08852964fca48c513f47c699612c64ac811012cc27a29d2f2d2604b095d28e58c75a3614e9182769795f28651c9e92b3029c818a9ca76a9963282584918a711e204a789ca023ac9f0af0770ca2643f8790ea44c2c9b24ac2aca109f1c429c8111b51c5a83892e0fe2bc499d656c4e44fa7a2a62045ca3e928b18cd1a62e4b092316a394ef)
(br 92
(k 7 18 0xb4896a5e50c778a38bb44c4bd49132514f104f835a3e23e208e252427c348c7364364a72068f83f24a664c29491ca214348f206144c3c949166b088f89d2642cc5d85910624c4f98a2c2c0a7205931ca384f976314779422e627c4d8b343458481)
(br 64
(k 8 27 0xce3948d9232c609d504ae92329e234e490f13e024b894d28a0b35748dae258420cd709763c9f825d0132c7919950407f25c7910492913035a8242880a469e89791e28220c0490f13e23ce497129a515a13641b11e4728852920f2c793f0921d4be8a49a658c5052534227a91967365910a0a7a1271ae46d3d4045051327e11b4052f1715a4478ef26452d81025e19c79524b486522651c1488f1762b438a4a34c8d923132534e49453c40e66c89e8f12e2236809612463c91311e0f225c8da5e3ac524b514934c27cbb1de5081caa089f19623c839452c653c4b9b21e2898ef21e6052d14943423c2c6929010f21dc25ccb3641fcc51254fc07680a8a27a8384ba1a10a5d8a08c50c21c43589b0b22b43a90d2642ecef1a66691f)
(k 9 29 0x53c23c5596307931d3915e0639ca9ca8a2dec88313021992d4b896318e1a46b049d3d31c8d84107925c6649c8d28d658cb505d16a18a925844bd7909713d2bc2bcc75a411f11e9c89c95e35c992ea0c43c9912c25a4b8a261ca13263a8207a5d82c94513a58c6993f2fa46c2ac4ac732bc2c95d0c616c698971662153d0822828d942123174c7093a7aa589eb0a0fe34c4b82c98e30845058d6f18e3599128a46ce50a0a5e4ac2853d4b40918c7284598b8b1e2e83d03a1142089d0ca1a53d3326156102ac77504264c72c24b4228e544c0ce67d711e453c9e81d54d372584bc8b48f2728a485b6644f48d9230f24ec87ae203ba7a5ccbc8ce3196309c9ca89843c478ce67c499392cc194c79130f2c282e88f27c1e43a87b0fa5341f5392565d4c7093b0a4ec9c92f52d010c7a7a44c83880aea56ca49871a658c3c89e85f1ea56ca790718e8d94b2464fd0336413e2ccd08338ba2a6978b1a06a49b92260d6ae939149614685613021152509727223c23cc701dd014e4c89810524af1dc8786b10a508791660d20625cc5143b2f25a49c8455c53d03b077404590405710d254d3d0fe43ca68c713d524b1b326c84689310a2648791f15e8189c830a82ae880b1a0b2388a0a7e282928ef334264163335691a4209232f28686c86c89da8e3bc5985133451c990e25845851317613b24e5f4209134bc668511325845cc8192720e614b096d2c648cd909f9131ae11ecc9672761b2578ee27d250792cca186c92514e63a72047a724fcb099130253ca191b25e24c3888a4ec5d97129a5143654952c11348cd92ba5254103f87118e668bb43443c3729c94715a3644c94329e5052722655cb0886a9a5d451d452e21134e4ba90329a918baa962465251b40416111479092174388990790b88ee229630771ac5989f3645c5473021b2a090d4b4f1))))
(br 160
(br 144
(k 5 13 0x3946995319a2bcb18930691252eca11e21c42844913d2444e939)
(br 108
(k 9 26 0x811ecae93b53c968af246524205131495d424939196202dc897a5641c17c6548f13b394bc8818ca9e83f89f15ecf82048f2564bcf503f8f6b383981f4af29c3187b0ee56c2b94712b1fc2bc7513d40c418699ae41c6283f9ea4c92a2144e4808ce17325a3b8a69ca28acf8b320e2bc394395270771ca35d1b4f41e29796111e4f89d8a131c40496a261135e49596128e4053909f1a641cc19272060e69793f07f46c59c5727a2c62f82cca12bc2bcab04fa5e4789e92d0925349c85994263868d7914234c2c901166898248d72c627cbe88f27e6e4f525416644caf94705e4fc3bb3e4e446d2b1ea56cb085093b13e9e881a5e25e7889697552446c8f52c5d0af9024bcbc8b325627ca59ad09ea4e4b4818d71ea4fd4928a4e4b1a4a1012eca49571a62024bd270b624ebc893ac22f2898cfb2e4fc4ad07107256968729ea12f2055b10125adc883a060b19735254b1764ac9c91349441c9c91348c34c4f8bb1422bc3b93b12a5d4584e515613aab8b698e25e7a895aa65741ea408954b42a6ae92722691a7a3589c8c711e0674044c8c51265789c8c718c2e28d8c710a0e8ab92e12b2644787b25425e9ea064fc4ac9f8af16628eba99d1764f52509298e11e808cb1222ec3b8c525e4099a2c22da1669598122620c9d83d19549c9f95d12b4949c9611ca579030412146982c8e525c4ad530af2565849f029d710ea56cbc865166524313c44f4928971a63348113d41ce9)
(k 8 23 0x132728990e227c3a9492bccc8578713c4a587293a132638bb0b394b13a9c858d9f2c240d493726649184359944c3153b1ca48848829d753a49199921a1c52bd39023862ca85118e66a023d43a525072a7231c9283c525256a484f99612a4887490a2924e878aba1d22c85cc93292868819763d54704e89512e34c429320c53c49119a2ec248f51844ac978538bb46c869991ca34c4293b13a09f495491ea40840cab8c710225e8d9270254595d54924666425e3154f2e648c5152b15a26c63a720ba2bc990af27274a02246ad8d327e3d49294228e9684888136a6649191319a6a49d9950409ca2bc50895927404699533a42bcc51714947a853af24b53d)))
(br 144
(k 8 24 0x24c5c43f872a02584539d22e2404ab17631c3094923614eb18ee579754042849f00d684388ef1ca15e36a9e9d20af40561050a028d8b88e966429c6550114211e498bb2b6664b091b1d447c5596131e26c63d3d5a411a308358ea638d212606b05f23caf0fa26ca5a0234c214808ea664b08669762028d89c98e142308a20ea2488f90118e3c820c71236628735492743a44e432e3b857ade4ec818d22fa59897b8a1674e5a111331cb09232868083a5011014bc9f92d33227448ae2124f114f25d2f18a40c7789b20e58c314eb14e5843a4d318e276a587291b2ec4054310148c9392d1494fccc86b89d1a64fc628bb3322447791f2e23a4919951ca9e90213a47c2ccc50d6226b09a10a626cb9)
(br 150
(k 5 16 0x3c48392729e1e27aa926e495897a7248cd928e272a5878a26296c086cad2296b08e5)
(k 9 36 0x6cd8547ca5867246a28cd0ca3144e8e52261c43643945789d59c66c7917d3351f13643c55cbc97b2969795f514b48e935a54d011536346b489a8e2269e9994e49389593d28a5f4a1b0256c09d4ec27513113394b18d70e553d392d240c879471232c62723a4b195d2ae3d4a9a3eb895b02bc7289d20e53c5a8c54e44e57124640d1f21e5d4adb021229382c62743ca3e364abb0a41c339812ba51c93923136a2ade0b89b34bcad9475bc54c668bb2f25cc759632564f4a38b54e44ec74a4e27a628f55243643342449e92f1426c89d1669c99927e57408f8611dc9ea7240c7a8972026c8692ea41c6b871226b884904a8c52bc4b8b50af2447589e8c54fc4c95d16674820658d3917635c48a02514e51de55851406cace2441cca15146286111ec2a3e30aae9990ab256a498d28e5e47589d27a44c6ba720958ab31a35c338e519a6c8714e43c89d2b6b89431390ab91f27a9c88097344cae8b316a27c8795e2d2a48d706ca723a4e52ea1e46983946c95f18a2d44d8bb27a9c93a3acb68f52b69784f45da025bcadaa61b293b420794f4a59450919134e44f52b11f514b8a0249cc710110f1495a52f2468d84bcbc8a9a7a19c728b188f0cd11f254ab0ce4f4cc95301250879028a725a427a9c8d6638d29d26c83a8420510730fe25c2cea293d2bc99185245390991ca58cab0793a4b49714043655b0e2c884f8a7a5e2ecb6967126274918b8a262643c897949404538cd0bb31c2086c96612f53c525011dc5255d13625e525072962c643c4b89f2e657cd69692da4ed2b3c431425e19caf1ca256a596318e46c91a021245da1a1692e2b78cd33225e6b9432a66cc639471014acbd895a9653c758f527e2928f88d94b60446d270e9684898a4a1a48ca28359e2408276748ef1a62bc8793f2369e8938e95241ad2311b2847a8491e251489ac206953ca392325618a8f89ca26142a48812c256cb9))))))
(br 76
(br 172
(br 108
(br 83
(k 8 37 0x50c594c110165c1cc515bb43c83126608a288a494a69414f45788f08f23ec28be8420a43583b89a3143687f10e2ac4688506412a9c8222023e8009854343048f87d2824948692f12765c918110d321c3c92d2042ac6387707718e80880877052134a186b4f57304ab0a272434772b65049e92d24a0ee368b885234803a9e84d0643e8290c421427aa2973156103195490d224a0893922a4041e8390621f4368ba2340ba4e46512648c34839062be83b8af12e43d0d10d314910978ee1e4969433c424a4899a0ee204e90af92f3948f92d27e27a08a47c8116658c249992fa1e4c709525e25a7297d3041949110424a34d6313e28aa381c88331c4697d1e24345785bd914e420a0e08f524ad845097206a292512f59446896a82604be91505225e20841a4614d4b4f117947cf5)
(k 9 29 0x670fe0ac7f1e21c44092d1133443391f122418394c71a239880a5e5cc17443046a8a5d4cd06740c1fc898cd1d2454928851dc05e97897a1a4f4394a682f1744b4e91393348a89f23c40c3f8d61d2b183989f1ca214950852ae29a938cd23e10c9693f2c620c4a98a2062aea38f110a1cc8a8cd0d6254419633d45bc3a43d48194f5c49e83ca024948692e20618815c9710a20c3d87916c12eb79651a2514c291332e60d3913f182494c705708191e16c0391349cab85f16f31c978ce24a49c9793f56c4b43c46724a304931010c52925942290d11f40423d2710a25e499251ea4b88608647c4a9731ea59d632cc12e3042f10a31c4a8454c72a6218f51e227d0f1a641c488870d617ce520e3d41e8cd0ee1cc105412924541c91f10d48c3a49f05d43c58c8a90f254254b298527a47c869714e413e4a97524a23c879651c40be6395b04a9632b6504c703943438a4e47c11f4e4a48723b886a5e03292a1c87129a5583ea8a4f50109e9820ea1fc3387b0f22ac58c7708d51469a0254c9289391523e288f521e27c2547a8e212a668938cd4341823b9222584888f21e12a8690124c4348090f1274541dd39126504f112f0cd28a2faa1a7253cc69712b6524a68911454b487827222a8a86821a968fa2c6a28cfade10e359532f22aca687313910e0ac8f145504e51632b643cc69492da49c2e94d25a3349509a19f29e9cb0a25aba8b187321e7a84054547c39408a7a688488918a7a4e9c89394504a1e47493d12a8088a95b5c44e49ea4a4bc1e44a92325e27c4b05bd3923c63a3e28a3c48091524c1ccf504327a31c3996343cb32bc13c6383392217cd7))
(k 9 31 0x6151529a5946392d2a61d43a4568f5057a4e55c9d9ad2e28a9e2644978928b8a7a4b51f0e50b2594228c710462847d711c429c5c84898a5943151518ea48644b924a1747a8ad28a18a4949393f25e1e47a9c128a525650f11d49e82ad1f0f25148799a3324554121a2d4810d088a9552ae5fd6f1494b4174e51e224ccc97d2a6514595250b248c5252f322a088a8f22d45c91f29a104899821232e41748f8e20c43689518e394578cd15a234288392821d4b29154e415e2ca1c95712227d3904e6144285d1822042b4932a62e4329a12f2134ba8f51674b4d1097a7a07f2d44d947286ab955048d6f2bc2bc1e48f21a5a8b7ac635ca590f1633c448c910950fe638694e41ad4507530455c9d9392c65d4b313d21e514a71d49d9630f243ca38d712225c609750578ea638490af5f45bc810971224f440848b323047704916c7883943e88d12a57a1a0fe5949da2a04e5652bcd12ae26c9d97d166a289e94e0d15146949c2bc5598d38a29c4a98530231c3051511543ca18d12fa54c4f42ea8a28aa5857a1a10d2bd752c6a483944f4750fa09cb1843a465789b1661ca5249f29631c4aa821230a714f48cc72c656c9d9450961e4b38a2a5e1a2789152bcad0978b52de2b4a797f0af55c5394b07912a12a5a88731d3910254cba9491828f8578a5a1a5144bcb322a26c568a718235c91926081956244e52ea16a8694f067524cc9152ae54c9191f0f2628359552923146089715729c5a95334d01))
(br 160
(br 145
(k 7 18 0x3587290e22a6090d11518e1f4b6885254b3a4e2de8a9632ae254968ef3449f94512d44c7588096329a31c6089328a56c3a843aea788a39134e41e27785593d344cd08098e394e9044d392bc928911ca59ccb8b31451664949f0b33a4538a2a560e522aa79252264b53d13d2ae4fc899ea1d2839b20fe4ac4d94f20e284868eb1d22ccc5)
(k 9 32 0x302514d903b9b234c4d94f40439459922166788809a243414ea5a2a0e5494f50f51a26689398225e394b38ef1ae55409128a978b33652508a94e31c871a244c494e921a1a22be958ab8ee16c4d8a10a723c5994f22a808cd097a923448a98209d34480829d7b0f511b17449d6d5bcb48d318ec783049d6a4748a108f08f29c748a12563bd811153353d0851b2202a292503e8e9302494a28853649eaca3d48a93e2361ca9789d2263c47488527e604608f502094e244598c135226c898e94946690d256be855880a8a27aa49992261c4438b30626a4214e90fa1b2488d317d2024e85b12b3ac508cd314810cca02494968f527a244ad12f1ca29c689a92c63d4aa9032361347495b0d9494a490d256304af0b79b29c95b4bcba8851a94f47a8eb27e3264f4a491325615e3a9a94b4a58579d2494868599013c4344cd08e20c3b8c513925a46ca293f18a2fa6c8e50ee1452cc628ba494128f10d93a42787f19a4b8ef1ae26c095a5ea28f10953349e9b23a47594e09518a1d4809b223c6b8d11d25089e8a72aa29672925226334be90d304404a28f11424947a8cd2b43c51524c1032b4c719a12e8a8c11e23a41ea50a5a1562f8969ae24c8384f98a4342c6749130d616c388871ea2747890d1263052504e9b21b292a7215a236558f51d6958569de1822b650c6690728a5b4aa92b254b387a92719a9e89d10e236106338971ae5f4698c72ce274334f528a16475a4a25a8684a8d74043353901fc8685f1225f43a96d2aa4accd10d46c9687b2ce41c7730623c818c713e5d4408593c43048684aa4e778ab89325a2743d46690352c334851793bc728c52922545093d1ac11b60525352554ad94311e25c508cd20e2da46d3d1e2404e929d47))
(k 8 24 0x204b884e8af0af46c9fb0a27a24d2f0ab244204cd2ea28e3a846cf55942acc5093156304a393a31cd90d954c604969d225a364b78c11ea35c8789d2362ca68b42a48244538e53a4508c12e2274b90579ea788b791b404be843ca487f22656d2f12f2925a4a193f46c788b928e49d0d12b0934049383650151c6691318a2e4c095b23e5f5450d920215e9ea460c707d13a23caf25e334d110128e2ce9193d3643089b0808ea48815ea29b234c339651011d43c8970c25094b0b391348ca29660770428cd1dc97afa48c3352b364478750822743295527a2444d94e1221452a65790d29644cd10a295e8088992d09e47c3447f0d121ca59071224e8a11de35c4d83650129ca392615610410e2ac6521a2cc8796329e44d011423ac6698a2d441c51c48cb52ca41cc530a26c538c704298a508d12e424c91947093594aa8b53c539)))
(br 160
(br 64
(br 86
(k 6 22 0x12f2144a8693a4a28610694049f84f8a734c5a4591662026695503952f0ea254bb19a6088092d2440652ec694947a834a2a1d29087293a12124a1d569284564f1)
(br 108
(k 9 26 0xd32849e8a789da7a4940b65d9425944683b9824ac4f54d27c4fc488e524ac78559033d42549e89389692a4b95720658c748412262ca4389390627c9794512a4b8d122610cab8c510a21cb187f17c479661ca11e968c10952cd5b12712758c69893a7a1ac919714543942acc50ce23cb1a0205f2ac35827cc10f619cb32748d8a38870ae60c3e95b11e52c3f89e84f92a194208871565d8559821ac2845989f3a44547a91a0752fa6888512eac98e2c62842f9571a646c9f869ace3a44ea0e09d0bb2849fa5e53c478f528e16c8196312631cac9150be27c3f8d31826b8508968a12da46d2f12b51412e509472fa4a855ace19434c85042a565988d1252444955909e9eaa4846cb329a628ac8609ea2cd610c112a46d150728914ac918cb11e8083047f2364ac4fac609e28441c5092a3d46b14b2be4bc4bc8da561ea4f82f12f4fca284aa5a24a6083599641c9d05d07f0b21dc5d89f0592742ed07122428819ea23c8716511a15412e6287d494508953a4a70a398e4ac7a859ac64bccd)
(k 9 37 0x539151a413d174a2890a4a5d8f50ea18e4e88385d3d4c098d0aa2ec4989132a46c4e9210ea5541655924649472a7a5140b22ea2a29ab094e25a49d471210e45651330429c8504e9130d63944297629c8d16928a555010524c1454b309d1e22ec6644e90a2cc3c5132421749e98a05251520e51cc109f2ec349670be5a42cc9d10a32c592545b46585d2ca09532e60ca48ab2e626c1e86d27a56ca39a12cab480f5212364949196545469181214598f5062508304bb0ab404cd014e53c3499d28e28e558bb52414ea493665c255070c8a4248cf54541c861115274d492f22643458cc88a49764ec9192f1ae394a3ab61c46592d2c2608a4ad20753345996908220c2c89f0d621c8992b25a3956514f25e2924e9652468088504eca48d2574b69893328083d2464fc968b310a4947a8592ca50892025e9e85e5c4758d363c26d6312a25a40cc72025387f09d8aaaa88719a1c42d921159202284b30ca27e42825cb69810be564b195f0b60f12ac8720e53c498ef12a1a46983a99a4286d25608525cb31064044f98a234e910122a1364f49696509d9567290d1ea2923046993f2fa8a8d222a4e83051b1d424449d152cc454930b3164d1)))
(k 8 29 0xd10612723947886d28a12e254d10ad1a646c369222ca2bca10b28095b0a14942850d0a12ea9e850853a4a1d28089e9a2254868f50b2a489c8a12ca202a28f50bb1a4ba93d274564789391d29087882869ca4249c8d9422eaaca2a12145420ea48479762ac1747d18e2b5211e264449a2a514329610da1c4ae8e51a22ba9eab20a431c524cd51c8985d92a2747490d30415e5089f8898cd2bd2329212aac850a8e2143f8970a397d19a2143a87325e086559012846987f10e25cac8691b4404f107d1ea0c74accd12e308ac92324425c579260f50912843294e1a4838950ea35ca98972728187a93a24e48c4b87f10e34c9789315e3a4ac8691e24049f0933944f45090134424ca39751ea44c13ebaa461fc236509752acac8970f518e256ba99a25e46c539a639422a919390d224cac8912025797608a92a9194b0be59c478650ea2c69d88985e25c5599528a5947292b25e3a44e94d304d9))
(k 8 27 0x6c97513e2b2608d30f21b25783f8bb48427cb32fa12f2ac91857a761643c9791b224ca39432568085253d54c4042c8792462cc6b9792428d84f55558416647ccd066a026c8e54e4404a7093a722147a8d93c43042acd11d21cca38591211d256575102214728d714e3647892229e47c9186c9a220295857a260f2309655141a646c63945254268a281ed452966a45d2544986712246c80ae20bb21457901126289b207352442902126748c109310a7896105792a90875199242604bc98f19a48d7532a1b2514408c11d2b28f52844f4d4883a8a58460849a42122364d1155204ca8f12740ce4f89d10751c7484d166204274a2a3e3d4b91490345594bc728873644bd39145272565011394ac1e24049ca964ad47051ca1404ac9392542e4364f12562044996f1824052310144d0d))))))))
(br 119
(br 129
(k 9 32 0xc12643489b12a2049c8594928913a4a288510e282668af13a1e4bc95116312a0a8aaa5d497860aca24d3d1d4429851414941d4929671221b4c28852b6bc89ea7e1366685653d256664c2a5a24a7483a53d2b4869321e2104a10a14e4a70cd2562545793b102274ae9893022d4bc95f29e54c63878a629a89a94f2be535210f115a4ac2c8e9294688b90ba8b9125264aaab24ac3a53513124cb2874aa21325689d0752b29c84c4b395909d2bd4d1726885b4e928429a539828f82c6514ac8a8932245353a46082b4bb92b24a514aa9392ca7489a94e2bc8728e099564568acaf2a089d0e91822ac3f99b31a29cb79552564e5211a28a8ac84fc7895125a3944aab22d4e913a4345c9152725845092131458c5682d4e90f12b48706890e2ac9916359c3c460ab222a4fcb90770dc47c4395e5fc2a24392513b27a98886a8259ce50c113d2627297f2562b8788fe0f123e4389d1262e49886f0ae1567593b4e41568f8b921a584518932a64bc9f91e2c613223c4096a394a9ab224cc28ad2ea3144a8a53023347594f04f4ec3c4a7a5e9e84e8f611e5c8d10a9ac62c6be8a54c41d4244e554428c9594f1754f46689d1a28a858d3d0955d4305152722954114d2763c498afe2625044891515139460a1aa38518748993040ea9e8c524a7889ca424c48f82b4912ac3c56b0c51569784da1a272958519725387283a8a52ba988e92c24e45649c96a156be9852ca1ca6894f165204204a69753c45c8b298a147564b2a1a48458d3549cb1)
(k 9 26 0x21d3928a584929211821e42729394727a629350ee13d0913c49894126a5f5272ce5883baa22de314579422725bc9889f9a211d1f16e1a228451ce915a294ac94131c5949c95126a338899214a49a93931cc78910d614eb18b928a2d44a4908872269389091327414e948a30f22d44e9d633416e7593f12949c9a9410b51d21e47d0d2334b109c8e919a7592726a2e2b1840a822524cb022526289a86691316e9c9270755e41629c869234a2827ab786b344508c514e23490a821621ac3f8a718e594418ad256514b09211e26083ac56d4f484a28994a4af07589d5449e85442a9d2334b10f216e4e4b92a61a4345791021624689c98e51460a3e25215e4c93509a95e5885ccf15c4aa9390608f15953f10251c4fc3ad8b28a1d6b79d20af304c70b19625bca08b70e631c9f8ad252305211352e55903ac93a421fd290b95943a4f118a1424e8b50a11e4c78911a215e4c96327a47c8545408734421cf14fc3b8470ce2dc988e90d113d2722be9a9d619c53d410ac9d69486888d13f5e49c89fa5253cb795e1e2344748b12dc4fc948539d63983ac5c92913f5954715e3fa2a07594e1dd151154fc3f88714a535210c54b4930c74ec5340eb4ecb14842c49910a4945292f28a0834eca389f2ca494a28652c20cd13a28cf1294c50b14d44ec14a628ac9627888518ea08564f14b413227c4e979172788772aa4ec1fcb129c2c4489422824b4589822b2276a3a620ac94116e59c5187f14f574988a50c2588651364b45dc93394428bf8e52e4638a115924e455474a50d))
(br 131
(br 99
(k 9 22 0xac89e89d1511433024b58534a3025aa420d2304cb89f59c58ce94a44848496f4f4a719a63cabac653c5a9712765d4a2942554748d1534544242afa725c5350819453a41d5590a21c4574819570ea59c66902182849551a28f85c85398f2ae67cb7a423348494f0b947ca513515b3a42425694d3445589f13a29a428a7a5a2a23a453d3d2843a41445091e17c5589f11a2d44e9511a2408aca3e15119a508e923e8485094a23e5447484791a5c85a91f12b0b5484154812da29e568b93a44693524a14652895a8a14f4b4b2a4e1462b49094327a235590a153ca0ac61d48f93d26a1549396d28a274ac89095a2345292a2e659c908c0ac64945185191a2b42096d2b2106b282f94a788235212be6949296528a565094a4bb14126a3c49c92b14a2e4cf9590e912a3052921253ca990d0a359c6893231e27468856d390f62744f8831362825d895a1a1e40b53d2342bc3f0ad8ea608668d2081a3e5182f03a8e66884309515c19c7b0bb9463b8bc98214650851496a9a9589b1064c857c184cd0ca5dca2a56494848e92b2182ae8aca1a538b904e55f29cd789d31e1391bd411393c427d7912d5644d82fb3e13ea785395e03629d5b0a147ca5167057cbb14acc9461bc3489d106264a98b184f1e45387b0b791f4f484a5614d2548f9590f63a85c44a93d0de154a10d25644c8a728a2e4304af8a2ade959d22ce28c58d252ca13ca297b14e1322553d1453a467d274e44950d4a4d9)
(br 129
(k 9 29 0x1dcab1d53d12227a9a9d2494b110a19c15624e58cb13a45088516a40840aaa06758cad0a8ab20fc25eac8ea2845aa42182468748b115a2d49315f2c649c2846728267c9698f4e40ea748da2723c84f4c119a2d4a288d47c2725d8b13444d4a693a1391d43c8b518247c49c4d4b13025643387903a8ee5448f9632aa564913220fc5594528e304e910a2744e4d15e42c4b904e4a31dc8f94a0951825d9212720fca88ac94d2345c87927627225ea08528c128a29a4e8954f45c90d36413aa89394d44f427827a6a8f93e03a9225889f1420fc2f8b923e344b38e90b62145186719a1462be51d9723e3a44d9632a6274d92643a45dc8128e564564d12f21e45091f09d2640be338811762344f8690ea55cd908f9d25a854478895a3e9a9721d211e53c7487325628c56d2d19f4e47714729ea88af94773c3a4a7b1e08f27aaf86e6dc2729ea4e2b64a82ed210f266c93963256408b912514f13cd904f2723644e59f24249d2f15324a0da5ca3e0f24347a9a25890e0a53645c8969d22749098a27256c5283b9220f11ea494528ab0ba58878a725d8850869626289d1261763149f055ab24f49509eab260810e4e41c8711ea3b8952c4990a897668853ca2aa25f4a992527a2949aa3e5785789525e2c427c9a9452ae27a28a9798f51c959e22ec4f4c50adab2908789472e4484978991629c83c497a8e56d7f02749928e5c4868a2a9a978408871bc5289796225e9c93b3645bc4e9650ea3045bd4d1568f833840a5a46ca888d1622644bc4d4912ae5fcb09e213e9c89a85d9224a8488bb1b44f42c4d91cc3647927614523c8f9461e246ca389533449cb1a422ea254c13a4a7)
(br 104
(k 8 22 0x162071274d395d2e25643b88f1561714e4594cd15a2449792132a5142c5590b11069aaa24243495e49c4f9470ce1651265148684eaae11e595091ea53c8d25a0935653508513e5c8a29510874d51f15e1591592ad3926a2c25c90d1ea589762a22ed1b2c64face2544888510628497848ade4c83c57123459d2b2ba25ea98b90aca9a2bc5349790a1550d09f1a425e9c92b28e4ecb195f29e47c3795d2ae2ec4689f0f23a89c96f28e1e45d8aaaa64b45c96205192b265391222343288133449c43a1246cd9)
(br 134
(k 8 31 0x3c46c95d2f2484a28968a74a44a4c52bc5155f32e252565470771064a48f03b94e338479290992523649595d09542453d2d19a4bc53545032a526295e2b2a3ade0d92c4948992044acb70a314759cae9ab2ea4849f15b2caa09432ee574a88a73464ad290305670a711e5b4ce98f2a255458a42a0ac613ea39751952e2978cd0a513e48897a8a242bc858ab2252438579e229e25ea69b21511674a4d388558c6c82bd8f50c97b262524acb914529a4bd871564d42c6508951652b2528c110e2a25884397212b102a18c12ca2dcbf9470ee948588da2b29aaf65d8949671092b2a18564d9252a697519a2aa97894982276788564f15144a52126a938789212a2057acea194f1e258cc89450eea685da824d51b)
(k 9 27 0x38857a52334aa83383995e1d43a4651673c419c812c22e43a44b53d1612a24a4a291f30ee88b2b3a2bcbb096a7a27a949652741429496f30a578493644885d9025d48492d07aa524f541129274950579652ec8f90e0ce2be9496f29c66ac60af1b24f4a096f1d24b4af88158cb126a9588f3262a20af4a48492d1565f4c797f1d251c33eb18b921214a7485d8af25a30465129674258519672649f13925a51cb10b15bc5352f13d2a29aa560bfa524a8f1172acaf614f2e65745693b28a4f52909f4e4578912b62b629cb12ca554a0a4e13a4d5570e946c2042369e9432b24d4ad09549c4f46709524cab92f12915a578a89225544f4ac9412860a70c4669412b25556f1223a4c792f12655d3915113d5ec2be63c6689e554ac89310a4d4564f523c9385652d2824e423d3d1dcdb87aace102282102534950d2234b989eb39cb4a4a195926a63cab9270ce23cbc8b953c5642863892726a949630a129c4895731e142274ac8ab1623d4ab9271224d5410c14f45f53914a578ac90929e2b6409274bcbb04f4810932dcbb1625545189131427a534c79612be554a88e9172b184b19a24c97897a1255d2b08d15f4f42bc3a43c49c92d3266dca18ab2845ecb933a49c8497612a234c10bd97651a5213d2ed3515f176cb86292961c4993e90806b5bc9a860aba9588519a3c42d9932f646caf0b7a563c48496511e3a458b7e15126a4e44a5092be23c7489f2544f09e935254788b916e21cab96516223c748cd1b4cb95b1024bca795904acaeade304a693907a95aa7a52544b998f26a57c978949392c66295708f65c4fa4251d53)))))
(br 99
(br 147
(k 9 36 0x1034e4a39812ea4fc9d95d17226215f262654ba90d264aa94330a53c40a025749f93b10d4b55914f276268898c25144688190d236a683c4529a723627c991461b4568812da5d4aa8cd182808a140caf8871d25849d8a691a344729132ba4fd3d0559e250ca6a421d24042024c829e4c8a540d310f221a899650a52c6514a195f29a2bcae93f28e4ec53a7a21a72ab228e8d85093142440c868e9226405610e521a534989011729680f681ab21d4be8b3a5a408898b7ab29c9b20d909916e4ecb38812c29e9215349d0a11b21b24244d8b90a6aaedb94a21c27cd1159172478e92ec212aa85bd672ba1fc1b2818a7ab24a8ae90e808808a52ec40caa865276214e9084ace4680924ca06ba94516710153d130812c62062ca4c955404294bb0e93646891313aa38305030ea3c4665010c11b22ec40d0115aac8acaba0d940ca51d29e84044f4d940c4789d14e11ebd94329a42455a361322bc568d11824f4a78e939432eaa9472de23cb594f4fc90a822b2132304d90d951c7890d1722ec554568bb2eaae8e92024851500f6ac8fe56c9e9573645383fa720871fc5b8a307e23c56c1d47484393264cab8b72265754f07e2b64798f15713265c68aaaca84c94e0dc0fe748d10d25f4c095d48414e2655517b56c56d752ca3449eabe1676fc1f8a710e3445099714623c9f15f0f6504ab404206485613365549c9651032645093f25a4ec5c94510156cad1012421a25793b3943a4ad8ab1ca344969652721d2808819b2434bb1312828d83a5011b227427c992368aa6a1020a7a362365095f272b393540428db1167684365611451e49894108692a2741e47516a514a39822e47884d50115a2943f87b11a394af94d2822145c8f148416d4f5215cc9d85c8b9a02ac8ae85354359ca09650af21c5195f28e4fc484e510115d48460a1a4c509072a7e5343656726a2ce969d228e142908bb45529)
(br 143
(br 148
(k 7 18 0x4c4404c11722120a758c51a725446c880880a8e714ad0a74ed6705d9392be4c4b8ac6564e909f29a9a842498a9a2c6a893b28ac98ac84a8ee7586084e9469f843aa2254608e92fa57c9a95327651c4d54d59c989451d69582ed2d2b23acc98c4ac6a793d)
(br 154
(k 8 30 0x564d91761768983650319a508a72ba0d962cbe94530a574539552f21e539322226c08614ac8833643d86ca7223c7587d0821fc8d15a2745b8285511768a85d8d908d4e4ac97217130a3349f9594e4690acaa26047292b0fa3ac5a89d15a284810d90b958c1e4a89d22849589d15e3953103b8754e4989591761ecd11031034c4728ad16e23c539910e25283e83e9322ae3122c634a064545d9d255415d1d464c5558c4eace2c6408ab94a0c594aa69512ba664af9554e4189272cc95526440d532ba16e4e4d109f2b454cbb1032955909f1326d45d95d14e0ea4a858d592b4a69572aa272be89d14a7583f92a5782f264d9062394268b30da27c5d85516e0952646107721c4188f12b2d43e8a793a3ac1844e95a13ac88539593225e4aa8394993645d0d9344264a1604544ab85accba0655d753926b4545912b22945d95d15d2043a47289d14aa98a88e92ae564d92aa9881b98944d01)
(k 9 26 0x15a54c9f8cd2f253c9e9152063f8428cd2ce454819b22e46048194e2c634eaa96522a57c56a020d3b32ba95525a206b88ad10a4e46693d4c40f2555013441594241f4d11092345c9454e440c5d4cb9323953106513a0a3145275391534c4991768985d50121244c5c53933220c72a5a2122348199a02657525a514229530d2574d688516a818d14c4aca9e101206254348a1274969750ee142538b519a5643f81a2aca725148485510a334d90509329f884a7615ea78bb6140969012c62d5312a281aea3449c887276514264cd27e2e52b0a993f264b38d1256334264d9204146424968e53264ec9f8cd364608b51721065382653153c9c8bb0ca748608b19b254c3f99734e59c5d88328e1b29c8e50d93449f8b74f54d0395315d49585d22659411e2dd1314e1ec9589f14615e29d6331a5e4819573023ac265592be6954d0e22b4ad8754c98b71765c4a993921239489a9a9892d2550104cae2a285150911e2148195f2ba2269890213244c2b5592e41b212a9c93b2ba4fca288d0b392a8488511e5b45ca9a50880898a126685c881ab2605251594f4a5)))
(br 163
(br 148
(k 7 19 0x284c096358ca6a1ab39b223c3f8ad16a2ce57427ca70fe4b45a88311e6088d9721b22643a92b28a2b45a93921c54c9fa2a3c54f2ce1fc479ab2f657c504e527229cb793b1514ac9f9d209dab2a89452724b42ec51a123a49fae62725bc5d93a272272968e92b23c5010cda125cc4c9a52864e4a28c126223ca78f110a404ac92d1e43023054f2864049696114e6853d)
(k 9 26 0x4042b5031a22125d8d910928c5553f10321c58c5d8852c25549d19a4949e84ab1e67caaa825649d93913b14d63ccfa06214c28e51415142825bd095945d49d074aea9e84396f0ee23c9d9594fc9291a212304a693d2028984e8a0a8a4b49d9592a22d45b9430f25e45c95d53c40c98abe1d24046887914e202424ba925364b38b92be8d84ac9893f2c250c8d87717619453a9a1675745ca123048999f2b28689f9590ab63c809394540aba62a092d16a23d032864ec4289896729c28c9f2be4fc2ea2e6a192b25a4c45a8791cab793f146848a1a72494184206a795f27e519090da23c3f8b916a14e42850b3e1050d0a09b24249c88f15a6688d90313f29c428519a21fc5c8ad11e4e8404d94544c440ccca0229e6c87490a5b4668f113e57c9c8b7a2a4eca293f4f41d46c9013022dca193b1675bca798744c14e5189519a1fc8a93d10d404c09531ca1e49c8c109f0a357d0316e2062d4568d11ca1dc8f1154fc3650912504f4c55713f17930a5cccbaae28c4fa261514ec988eb53c29c81a5aac9321033024b4ac93d09508f44d39404284f10309325188527627425444c992760c246ca30952be848898a34fc28c2f0530ee2143d91b2123785195612a5085193e6c82064a9322849d88d8ce274428f129c27444c9f11e1fc5397220627a29c2895f2764aca28d92ae50d6f24a14540ca7a625849f8ab8d944c4f8b8aba21444cb90813c48d8f207f13653ca095327e4e42e85913f28cd90d22b4388f11421424786c91b21a4282547f2ec404509091bc1bd3b334a5))
(k 8 30 0x27c9eace4344e8b934a948852721744389cb3e4d4ba9591d23440e54343f92d0f2564d288118294909484788cd14d44cab81d4a10ca4f43f819b5c53b2f2584a283aaca9487f2b4669571724e4688a78d12261fc5190d2864f49c9320fe4349e9431722bc4e4a74d42769c9450fe3049e93a2b22e555057d51484408690a35ccbd8992ee594cf95d2865152b4540f25389510a23ceb8a333e46c9e94a1672f2cb8b31428989d4e4219251596fcd58b914e654494a09732a257cb59614ecbb94529e2821825c5592c2574454cd13a29c688b955486851ac60689570fe89871264ca94513a2e46095d2827284684199a848a2a561d22769c8b3ac62ba84a52106106aa8a307f27c5bce52a24949693d0874d43951313a408959091453a4ab9391e2a681ca5bc9e8af4e42ac788fe89851a565349489f2945546693546cd9))))
(br 143
(br 87
(k 8 20 0x1090aba9a59c8990315712b2ad0108f29c5b9322dc5aa02494848ad27a4543f8bb14e334628809b23282847311e2dc559012064f4a508094f53459cd127a45429d030da27c5b8951424e8b38344ab0b195623d0121c598a70bea5e594ae95b29e564aaa062024e4528f519aab8b711354c265454d44044fc3648a9011dc669321ca5b83a94e6088184e5152061a41dc43a6220c4e468a724b4770a64c44e52b31624501177304ab1771e434445489aae4e898aa626a156454d136423c21d3939454cb714e5889c9822dc6c8bb2022c47a95f29e2c69dace4c4a2860ab227ea98a70b392a6bcaf97729e67d3506096f424b327a3ad29)
(k 9 24 0x1352540bb59c954a49f92b254a395f27664cba8e919a5f47596529a32d091011d65592f17227e0b3a7e9494654c2989fade14a978ac94d3ac2c61a2b39011093a49597528c6ad2f51c9a93d1961591d6bba2a1d22025d8eb15a4f44e8731965393e1661d29aaae09ca7e948a32a64c46882b5292a64c4c08cd1722ed5904e8fe3ad3505384eb0e58ceb2a68099f2ae11a598a99292024f4e516243814d2de9fb2e2ee9a94654cb592f09d0b921ca99bb1964bdb316764caf84c8fe09113a2853f29423a26040474a6ac38990e61d69f83b94a27a9481323baee28d6f27ca987f1622ccab91e0ab09d4d4234b961c4bca38b926470c9fa8a30413d5313109d404aa953075132acaee26a1b8af94a14adb96f046ab22c45649f1ea23c568bb1750b14c43d5592e42ec4892b2842aca52ca0b15bc075452fa3d43288f5343a895823823a565582395a6cc5896f4042aa11e4f8bb2024556f1724fc5696528e608478ad0ae2345c97512a0992b46d13d104e929c4549e92d0b94c4b29390b794e55c369d214e4e852a8a54c5d48f2be0d913e2e44a94e0da5885314a3949917d14a2b8539011623644794f2be62ca9a6a3f8ac8ad0a32945a88d0c509f1024c86295614e245390ca6c89795f32e508188a5404264c107354c27c8716223c771a2818728a6a124949c93d28a5647a8a117527407f4ac5d55319a8086d11e10c2044d4424e92ea23ca297627c9e88539427cb9080a6a8aac62a645472aae1292121069a976334429451322e48a96f16c424d12262ccb7))
(br 147
(br 87
(k 9 33 0x2060d11d56f30a5d44e92d2624e4be84a96a13a3f8a719a2840ea8098214e8d83b8e530a254ac8cd1422ac3f89f535031594fc990994240d159d0127e584aea265142ce6893d10657c3f97d1664c4668a12c25544e90914e27e8d95d13e6c82027296507329a50cd596d3125147888f3444289519a2d450932304265312122750d10321a5d89ca4231413910d1e2584988b313e2da9c859484245414049690917650d5914251443484a9a0b3564a6a7a4fc4e450aca07293b564a09315bc8d8a11e229c8694328a5349f93220227ca09b2528434a093256cb095d27a404908bb1a28a8a781674f4ad92f29a4ec96adeac8a0880ab21b43e9213045fcd114d2ec0fe728a7a0221c68a623150302ad6f20680a724fc6c82ac564a78d113ab79ca1e46c92d0ab25434472a9a11e9894144c0d1405652ea3144884796a2946cac229c34515098a028d80d24fc770b22549797325a2ec989430752b64b481901262a78809a2aca1a1594f4ab94f03155929e4f453a068087928246c898d922a20cf12c427caf9552762b4505151154843e8adafe4b49c8e51751790a51552c4688b31814ed5913b29d0d2ba5049095736a4f4344206d594f07e488a711a2b5610d11623c8588bca424bc688992ce44d3915b13d29e59d59077454ab9210a08d62849f13b2cc15b40d611663444ca7278a020b09569c8899a24548d90d28a5d82aa588990f21ad5913a132668a112a4c49794127a10d6acada2622a554a728a2aa59d1b04a8ee434bb159132604a284f146284b29152765049e88d27c2ad391013940ee5591b2c2529b29a828cac8b29592625ec598a74050d28221ab08f10f21b25851503b8b3a9e1caa683b976868bd8a60ee9f941272588b783b895404c68a1ab24d48a860a9e2b29f8bb1ca5342ed410774e4454f1077425210608a1454848e514a1424e8bb12a4c4538992b42cc53852ada3953d09546d29)
(br 83
(k 9 29 0x5890913b2124a48a93f1592025554327a90858aca5142cc9913d286594a39552625155d0908d927aaa901504264ba88f2be4e4a39315345549093163c202b095b2ce4e4a69312aa4a45c9454d45548492d2723345892926a194758bb20228c9895b5fc4252f0e903a53f1724b55530a3c4849662ecb39472024a456d5f2ba8d89f828d3f26c405471760d929a9f94720257d5511e28e9797f129194594aca5a0ee252a3ab62aaa2826d6528e242aca8629a1596549b28a2953108518a594bf9432aa2528084fa8e18232931129484a289094a5d466ac2099244bf8a12ea3ac789451762b2808cd22a56d354344d44044fcb791aaa897a1a27298823d3b2c4ba8bb0609564bc3c4d927215c3c8e92ea9e97905953b1d4508b951c2628093d2944045898a14151c5289516259c9a90d3962625544e8aaa6a8088f15a3146646648118a294668c11621b44a89fb962769a878a8a9e93256c274968ac8992aa9e93f30a5fc4f56d554b19bf35e63cda88727e2b48d8a11d25fd670a16445653b09d5f4565890b78a12d621cae8f14f581141141554b69675e4555450e0aaa156ac84e87715a3a97f142574a296b4c45fd5b15958436452901434908ac8a12ba4fc5853d262514ab9210a53c4ada6aca8aa8c519a1cc3c97511e46c4e96d142514608f12724b4a085bc9b06c9322c4528a119aa3a62594908ac8f12726b4408789562b22b22c8bb276604508a512ac293523658459d214f458c2356126a5e44c9bf2aa4e4a3ab60594f44094526a3345d9592823146553503)
(k 8 22 0x1290b1095605212fe27c53d6f099142688d596f4ec4044f44f5292845bd3b5cc2842b96626a1a28aaca0c14844a8b91fc27d3553c9d94d2823a4ac9390ee574a28d119a19a47996202968574b7865ab255ca0a425344c89d9632ea304ae8bb2aa55ca69651a24b55b172b3889a8e26a8d90902d47f06f2ed2d12d23ca28cb1722cc4e88490a21255d2127627ce504c9954b425a94a6a4c44bd4d12d55451ccb1814544c5450b120256caa93528a534424c50d1454599ab4ed0d)))
(k 9 26 0x4fc2b25043f90926486ace24ca792b11b2cc4f8b391a5bc4e9571665556711e4ac7591b286272848689094b42952129e2369888692b206a08b7aee808819392b29e84989d4d459c468a52ec2c4345391e214f2c50321a11a84840d592ee4c43951311e2ce2650d052a9a8488494f2ce2cc95873242ab8788bb1031fd1b404424958b3056d571622ed133449a8b7a1a0ca3c486a7e0b79a2ad8f51768d9b22b64e42cd590fe44ca2a7a3b8a78b58959d65fca194f1394fdab09946c544bb1ab1092362ed0155c2ed5b0af925202818ada2646c24c2195753c4fc489b22aa7a9620bb48455d011ea4fc818f115b3644f8b32344ac29eac97646c899454f43f87a913090976bd8eb27e40c8488d932b390e10e1e41e4a528a2069c8b3a124f4424d931456423cd391b10a494ad943264628bb2ae574a293f2723644ac2cd454249a88d9012b29084c4992825ec529353c43c47a9622564050d29c1e2564a78812121942849d404534a08a1434ae92d28a096a125da8e084a0290aa22e4434990aaa027588494d28a2e474899272544ab8505094ac808eb2aa56ca7935166b293d131066a828685ca42394534575651ca8484c95e262688aaa6a2ce5da3613a484579ea08d55ca29351623144e90d1722643f8b344cb7)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, false), (106, false), (103, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.result
