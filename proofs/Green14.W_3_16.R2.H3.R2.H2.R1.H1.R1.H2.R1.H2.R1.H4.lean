import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 3, false)
on 6 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4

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
    ClosedState 0 238 (0xc02200c000000000000000000000000000, 0xd00b0000000000000000000000000000) ∧
    ClosedState 0 238 (0x802600c000000000000000000000000000, 0x40d00b0000000000000000000000000000) ∧
    ClosedState 0 238 (0x802300c000000000000000000000000000, 0x40d40b0000000000000000000000000000) ∧
    ClosedState 0 238 (0x402200c000000000000000000000000000, 0x80d00b0040000000000000000000000000) ∧
    ClosedState 0 238 (0x2000c400000000000000000000000000, 0x104d20b0000000000000000000000000000) ∧
    ClosedState 0 238 (0x2000c080000000000000000000000000, 0x4d20b0400000000000000000000000000) :=
  ⟨(br 137
(k 8 27 0x29a3046a9672ee4b49784d8bb0852f6498bb8ef11a6a8c5aca0d52ecd10969354dc4395529a52cbd8ef16e24c9893a14264816ac094230567172948988c109f4d424d1d29a2655119a1e21165295326e264a891d26a10e9489499205baa613514a548b753c399a94a52d09794b4a48514f2e4c51651824b89892113253c4480794d4449a25d8a92b6534498989e23044caa22e4b78972f426a94896ac260ccb95f2de56ca694328a2c23253930a26ea88b290a142112a6a421925e84dc4c9792c29697524226aa293130250c8e95f23656c5152f12d0b7294a29674e4d112f2a62ce9c8c50a8aa65b8935cc2ec689370b326cb933c4845346294329e5bc9b89b2d65f4aca722b6b293112e57c8eaae142605532ce24c4c9892de9c95d139544d598f2aa146b988517a25c929212ca514ab95f0a9885604ab8bd25aa19312ee3c515)
(k 9 32 0x2f44e451d6132451c8d8608ad9471ca528d54bc5188709b04d8774bcbb16e09b5ecc788b17a67851c9b4542dd1b0774ccc94c43245e91213517a25e55c5e99e2dc999514c4d10a54b431a2eea69532e2ad89b1731d4609152f2545210bb1824dcad93329a2448d9532ce314c194b53c3245b82eca126c62951266192a28529122b2484850c92344c8564a13541d49789b92f28e4494b18a4ccc28a32f44bc5e91b3444545649893646c928acaa24cd350a30adae6ac96f1762249985d26e534a5a9e5c81391dc9b29e224c911e34c1269891b2dc5a8b310a4b419e64a42126608d118a66853ca5a9219e9b95129628c4c8c912121c60a922dc338970ae1acb1867a2a10ec28b394b3143a89094e274b914b65c565650ca2cab0889052ab252c6a94d3025447289d1823b8ac9a24b52918529e131594a894907d53c4a98214e3486507d34c2ec4bcc126c3985494a1494a44d9124e4305731291364dca1873122908870c10d25c85e9aa3344cc989a229e21cbb88555c294294bb1721e2bc85cca52e25a4bc8b92f45a949078a3654d210a90f124d3909b12a4bc9916560c564b29a229224c870d126a2e492aa22a694897a662426699e0525292a45eaa22444a4c13151d)),
(br 104
(br 108
(k 7 21 0x242174b12362e49f0ba2949b84e8fe46c438a112a9a8b089f2042ccac96d13a4d52d1210a8a5a588e213e938898ac9621c4a915f23659cc493909d1369a9372861c49393225a668a486788126e2e5592d460857d352da664ba8c12365249e9711594b4bb069135162664c5943292564b78b52a6979135944cc8f93d17649c8d8810fa23c4c8a90b927c8d)
(k 9 37 0x166234d512112f25aa8812eac8f224e5c872aca0ba4c8b3a6616e54a3a2b24855b1216242d42e97a2a24b40c95d2ca5a4b08cd13a4c4348a95c4564549aa13d57c59a222ae524888b517aa3962222698a889f4d4146ba87324e21c8d9532c4248a105d674c493d2ca3545484b0dea88baa922144c8972223345b82dd3d2665ec429532d46089117a34c9c94728a4486988e9114dc5c8d50b72cc3a88d07f16251d5124e5144e86aa5a2362e44689928a7285291159c5445494513b17a4e4b74841fc294598992dd530990ae1e4548870e64cc478b913d3542dca323a2f44ba6a8f83544dc8d97aa897723e26abe96f2b60f2589710bd4cc2c44f9a732e5dc369752662a29b9272429689a96e09ca5a6a9673125dc9e8bd162a384eaca25a34849cb15244d45b9592421d44fa621524e48d149093b4226ac387f11e23409c9a90e14cbb8bb8b55c427cc12621368daa21674dc21d1f26213eb595727a0da244608de235390ac96223c50cb94842c49b9592dd1d0b12ae4dc6982c51b13d26c4396e26657cad8b727c5c5310794d427cb9135275112ec4e413e9a8b317613a9e937272a8895139284b484e8954c44745da5a26a4c84bc9d594274a508b25c474b109ca3a5a82c52d1392d45289929257c4dd311334d4a2ab223a2d49897a03b9669a8bb47c5b859d1d23e2be2d4ae8a117a515591023689890a26a23e4ea220ba2de9b86532e634c19791514b43a93107156c362388a12f44744910a35e9c8285595842dcbe91a25a19ca51374444dc4da5e25a1cd3d1392768f81e55125a5849e8614d44d545484cf))
(br 106
(k 5 24 0x26aa8897a8e56cac9725745651f0d333c1c9314e44a98d2ca1d43f8931122745e93d12f2c44292d)
(br 144
(k 9 27 0x9d822ca726c548b71432ec4ec0ae4f840abe5d44a8b31165eccf1764f422cb70fe4f96710e4bc33d432be52c538b314326c224b727aa982052f2764b49ba9249c54854d371664ec5389b0562a415c54c811525b997081584bd95f24e6084088fa5a394cd2c43942251f34c2be26e5d8a729249c9e89314a5891e26e4c45ba3651413e25c16e34d3b2e4cf07929c0825b9522b24985f5370ae5d89d8930f627c539821532e4699672aa285150a946c4dd4b13b236a480f29ba769e82b82b9751729d9621125145c8792b2524aa96715246c52d2557c284ab8b70b95f44ed131264f45489d8a9102589672bea18a8a620b90711e4a48b314e2a49daa234d2f13d1829397a2a633c9b85d9373644891b34251420433ca9aa266c5e83391a1a4a28e523e5c8a99453363684ecb317a4988f8612dc1666c99a10616ed092f2be11a4f87f0d92eca913b2a65285e8d94f53500c154481286a98bb24e588ac955292454598b722629ca588116217a19ea1a76272608a18bd49c4e4bb26a5c896a362369885a4b14f42860f25cade9b8454b919e4dcd311b2a44eca996f14a4f49b91e8e823ec38872ae2c44d89316e5853b2364e42c46995f2a6164b086927255d3d14922a6683f89b27627cc10ada762b2a994913e2c46687f126584b3955236408ad83889b2e4b395509f4e49e99e27a9284782e4bd34c428aa96a0ea319490bb3042d47f12a2344d85296e2723089c89c98254d3d15516e28c468bb0b730454c4f95924a5f45c9550aa1ac529a619e408952245446795532e254b591d14926cb10b73342e4528cd1364f5354dd11)
(k 9 32 0x26a21c3e88f1461b44092f4d43286f11e204ae8e5244528ad0fe24c4a8ae95246c9e819eaea624d5251392644d49d1435144291516e4b45a88908d8544e5524b09152fa2ec5248d95213e49cbd0e55153130a54cb382cd311764dc545492ce2248aa3a1665c89d3044d4989a611f24a24cb587326e23c9691514a2d4b28bb1a64c454a722c4729421464d4ae8932662248a96729233c4a88d2a666826a4894916229cbd0fe2643696d12a11e8a89b0a32dc26c5b9352e49c89d10a23e23e8d88f162454585250b354c9b9331322d4cd13d2ea5744a87f1362dc368a98b94544088513a4e45993110e4f89c840a3e27c5c9312664dcc10448b52f46095309e2a65645d14e2dc4e9151721ac4393919a69a221272662442442aa5e25cb925a5949e82e42e4aca6a46c4793d1e44d51309e5985d92611327a6793a14a4a8275351725682ec9694a5485d52f13e5f4b297111650c9e91f23624a5248daa21cc4e9372662543893b2c42ec4e8cf234524679710ba2c4b51352642c42cd592e220c3991b12a23449858a5a4dc4e8ad16a21c4c9393342ec5988f31646cbb8b14c4524b2967272608af931454d9)))),
(br 92
(k 9 29 0x9aa4a5f4ab9392e228c53d1123e2143c8a522610b05325e4848a8bb2229a94927c1784d52107b1e4b30a493e4689394eac90b26e49cbc91b0d613c369250a7444a89152661211a4a885325e4cca1a6a44c9b0b3194d914d22414a9a95129e4c4358a314e224a28b72a48e82e8b311a4749d83645991b28a4ecbc9362868a95b1592621169a91b22a474a29795852112523ab991f13523a888458b315948446a92143474aa88ea8a58c8933c1944bc4ed4326e2768e89d2c65448d9252264cc9b0b349c444c513b224a79621124c8a498229a5686291524221c5295916272849c8ea9e5149793101d95b2ae51ca982f0bea788511e3a8b994e262474a28a32b428c2b4539162cc339130ba1bc4b96e0ad29c2b4b10b74541e48d9b219c3d8b34842165b93526e184478b31522143993325e25c5311126a29cc504b87b5cccf2f433c1d4bd24229235826a4fa162344b9b216ec184c90a3045b4691510d95556f0bd5742f472885292276aaaf22a2a28858b756c4ed710b747c1ad4709a94a25cb894713244c4691d2cc26a908b3a3a9c8a311f1461468591226233d3312123a5d81d52f274d1)
(br 137
(k 8 25 0x137365532ed3d2722a64d98916a50c4386712e5aca295f2769089f04ece54a4a293d2865d48d9392ae6289493d53493890a4a09b966a99aa09f4a4ab9591b24e44b89b17697822aa89272865e8e54c42ec27ca924250c9486710e2244d87f47430a2f5532425b83545089f1165d88e8d7a724f4ae93115108b2dc39a5249d1f1574bc1c45b97a16e9d85d89f10a294938971362b4b58b52740a54a49d8790ba59c4b885122114938812ccd93442a647c508a98fe598570ce5ac4b8b713e27a284d109b24c24cbd09f4c4c1)
(br 142
(k 9 32 0x52855c5489e9432aa5891b484b98bda3e07eb28ab9261512a44a9394d41624a8e626e52c9d92523e4ccb39632a28885443a87f12e4549793d0be1cd352644d4d50b127a224b509a9372cc5392f12e2d4948891f4cf0bb2040aada97b2ce19ccf8932a258cc493112e264b288896a2225d8692a6276b985990a53c938589522dc9f15a15112a3b8a19352a2099254a995124e5545ba2aac8988ca3525683ca7a166bc82645988f2443287724e29c5b97915a2781f4792a2294a309511628d691352a45642b28a8d22b4aa8a92361f521179121564b12f426c9493b13e2dc979825a49b1611dc2986509a4c438883099936595590b89324a88f0910dc2c44109b2162584d8aa242c485f2f228c24c9a8a72b25985905916e5a8731891823e8998bd2a429ca50bd0b12451f0a72244ecac94b25e4c48fa527285488b0499525b89b25247c4794f10228c4846a9a714e5dc4d5571622248d97627c29490a2216a428ad1ca43821c4a4598ee2448f87d33c4785b9461d43983b91214621cb511f4cc2869d8359462864d9670be1cc3e89111e8585284589b14a5b8d513d0ea664ac87b0fa1cc4887f2ae4c88f1a42d49f1212b42a421c2451f09617c4a8cf1e45981e51f1f41884dc7926c12a3caca0792b4430791a44f91b1165d85b98226650ca890b11a2644b9270c22dc1a4a52f4d1)
(br 147
(k 8 31 0xce5246288515222427cac9364bca295127a1e4458c19ca48456a524c4468990a48a12b294850a621a28f89491a2a4315451294f41fc991213940d1615291214c4339431522244e4990835643190e274b709f14a4bc519655343d8aa9452b25e8729210459492f4a529c276948d13544a4b10d92421fc9d9392521b26889c93b1ca5346c8952745895127a14a6296604398a18a52a6a2c44d4e510a27a8f862a8e485250e50e50a92c49ea92264a196b14d2845997327655c9c89530418a5a8b309dab2584b287511a2b45093d26a274b68509321cca39310fa23c599ca4845ea2a1aa2944487927a1d4468e5162254568992b24844f46a935042a926c8c515a5b4a692f28a5e826a4f9b29884f49f34408b27d3526c91)
(k 9 32 0x1369a99e42c4d49f0fe2744c9651124e44d4b709da7a274908752ce4bd291212345384d95a122a78988599226c85b96a0cf26c7d0bd14647c3f88929e274568992364e44692914e39833cb72364bc8f8d913e29c870b34441129d94504a9532dc55d3b2dc98a4227c3999e4cc33d1b13a24c28a9094e2763c868ace252978989ca03291646cd111e2744989b2a419e19ea29732ae6d4d089d8ba908a72c646ca38952ca2ca3444f87b4c44e9660fe568c68548aeab252468aca4cca583c871236174728931d42b4678a9484bd1291662f54f06888f90b13e988a716350cc297a2424d87f11a12f4c4a90794a44ed391672b4174b509f21ca79b20bd484af8909294d51113b13653c568472c64cc5a91110e4e44e88909d4a43449496e5194a0cf29e42c4f8a728a9a9672ee54cb89652222349488715a2d40ccb74541772ae4dcb094d14a2545a8a92b62252127a274a893312927a544b323e2f4cf2c422c51c9a89aa6e17aa691b13a29c42c6c83306ca6a534692362a45988593e2925646c8b313e50d6513a5289984dc774bc5b8a327a2668593609f2949091b0ae4f4348ad13a43853ca3a6a5f4439392ca688a49354a53111a2c48897625214a4a44087d4d4c18a918759ca58b11225345152f1ca46c5e98a0bb52ca69530d622c6287912a60ca897517a4f4294339294bc2f51b1621354a45987912a2645888917a3e8529354e42f5152ce6a84bc39468a7a9d95712a149131395593225d5152725348d9672226082ca27d35252274518d54c4a98ad2c62dc6291116239525))))),
(br 107
(br 98
(br 120
(k 7 21 0x4d92a11a2668888891221c9f04d9264089d04f92a2d28989d14e2664d88d90e10aac96e14e2d65b91325e5653909130215ea295914e1d4a311b256494a684490e44cab94b25e13e5796a11a24428c8910a55c4e8a72e4494a90771e44b52f13e54c3f9495949f93312f1744cd8312d4dc5854b1164e42c6b2a4a25a88897ace22251d2b11110e4bd1b0b90754b44089692a9a85952d25e5644092544ca5)
(k 9 30 0x82aca969330ba1d45a4d511a2945b854a724acb887f1c4368b522a9488528a5ccab9490d525a46c0fe59c5ca824c97522a15e2dd130d516e51d4d1131aaa887904cc97a72ab90b25648cb2a3a28e828968af12f30225a35a660895a51309f2d45f4a5a9215e829154a4c10a8a5a13f252c089798132255ca88952c644d2d31a5d42649fa8a60915172224528a226606e4ac94889a2aa091b14a408428d50b61dc5a91326a4145287510e234578c217211a578b51464d4ac8a5152488bd0ab98920a48c6128e24c29e5b4a69455849b92b0a72464aca2a8e55c8992215240899b020f25e90b0911468a96515b1394cc2f453a2a204aeae22562e28aab213a22a5191325e52c959250928b94fd6512f46c45492a92a0838838a2a21c4c8a71361fc4e8810a9595293245042dd3927e27c4995923a16a9596524a42c4e45aa5223a428256488899729f94714e47429d1b1132f44e4b75442b29f92316a5189caae2d20c66089592524454ca09474e4c19294cc2e45a99130655cb290b23a4a45b82498244c5285ba362f482b0228e4ccc905a96e304538acada1d4388610da2f4c08af14615452a5a88814c2084a94a3052d08352425e9495e2144b51116115e8e8a7a2a2a24548e87b16e898104b746c538b08998979754b4ab9132a427d110da3042224f84f9221b48e8488a50da1748d89495e55c8e952c28c79110af274c911513e4084f86495e42cae9511023045a91122a34c8d91d5cc22c968a31922049996e328a482a4a34b45b897982324ac8810af474af899a222442551511616e21d1b1dc51c9b8a914a4445d4851262d49a92914655c25e5b4992523052d12d092a28978b6a6685899a3a5642051526d01))
(br 128
(k 9 32 0x444474889294cc4e84fad61d44684c95e26e8998f2364d4ac8a310221c529672a66444594555cbd9492d65ccad94f27223a888a7a5218248454a5a242c1890ab24541a6b3854aea8d88a93a0c14e50510521c26e6acbb91257ce993126a5b4bd87d2e65844b5971062aec195b22a46d132dc0a8a3a99aae53c4e9732ca504989291454b4ad95942c2bcab9490ea63c9c96525a4a48291b14621ca095926a20452a96054ace2745a9152825649505ba7282894a9625c4dca351c4849a89920a44c519412b221c52a7e10a2d4499aa18f2a41bc474a95f415e378661054850b08d982a385f0ea28c408a52b24d496a5e14f2a60ec8d93714721cb72b241428c8b0a54844886d13e4fc9795607754c528ab2c65044e94f25222aa39352b25144599d31e242a5860a7e5cc5140cc9b0ea2644489f95629c3487126a2344ea5e09b484a9a6e25eb28548b746c24c5ba260a54844c5131651168d82a52f1461d4829592424cc6d26a454af11b444c9)
(br 133
(k 8 29 0x3553316e2645491d29a515754c4929830c159cb99812ae58496898a960934bcc09832ce4749a95524a2ac489155041ad5114f126192978ab256948ba91d0c14c43a88f2aa4d4558a54444a4b514928a504428d525e2944c8b5222ac82f4429114ccb91111aa439050a5a824c49792944c112544c494d2e25ec828912ee564649450934bc8aaae63c929312521722ac648af92f2c24985494a12a698348892dd4915f10aa989796a16e958d48c6ae62aab08a6a5622c55d51173324325410c925ea28b099d0a655c6a5412e6a597a15520a1848a96d55ca297729a4949889113e3bc94864a5e1d455ca51dc2942a4bd4b40b95352b2fe58457567192494b98afa82554a495b2523bd110c11922d4529252524c454d5f44d21)
(br 138
(k 8 26 0x1722dd212e655caf8950bba66648b52561822d453933256594b79631de4c4bd29e192a389d14914724299aea6a43a89f16a2e45e96d30a4aca79610f24e5330a4a42949732aeb385445ca7e4c49c87f0bd55d130988ef2f42824d9924885b8c914e2ac48d132565449491a2266a88984297243815e49a824acac89113e0e2324469134a46988525a2d46a9462925051b064a724ac505232c25442e52926246c4092d17a27e204b0929126898b54d411a898952925a42dd350b928c3c9212b22d4f1)
(br 148
(k 8 26 0x57a9e4dc2b9650ea4bca393f13611213a778a93244087796511a2a4611aa1724c8274b734c4e46b1112ca2a4648b6222a484d4b91a45446989b1525a8908d54b4224648fe2224149798114b4b4a48d509f2d4c11332a614926c354549122344e8a515628c4c8889723253713365cb088b1333bcc785c92d4bc2b2969235945652b0a92bca712d19263c8888720a564909771054fc918d529244c2752f1dc1921deb289f112264c4a7e1d4458829211465793529654453ca395113a63c458909825b8484c14444cc978a94e45951301a4b72a52d0c1135594d512d26a4943a92f20a2949f91134c93)
(k 9 24 0x4b4888888813048284291a1e255860a6220a9c85c85ba222444d9052942a45ba922924b4d51495843049311b12a564a48492f417a8d88da22514c908e9234843a88525a3c427d1105451d246499212ea5345e8548ba93a6484a93223a494a292b2922f4a694f21496890a221365296e17a26c9194f1324e48d8d313e6748e87510a4b478a5e354a0952484a49572364b424d2314b1fca39111922640f24981dc9322214124d4b2924a82aa42194b708d4ac24ca492d222262b28330925443087f26c2a41e4d50fe2143292b1362548892e1ccc104bcbd13924a64926174518970b72148889925a13ca992b1e227cab03485e89f304484c911d2942556d139234485511324d425446935192888549de4989789e13a518549a6222264968ea57897836aca5c84a869824c951512149b0d25146a92f09b074445493045c8444b928c5583bcc12bc12124c0e51126cb194512f2bc4e8a332425e908a31aa34c4bcc15842144a84aa2209f44479111182b29491462caa2852a5a16e5585295e2424acc90c958c890a38a52ca27cb9083304498c952c4445582f0c13242a5212f432497854a4217a4852d04a9828886492225e52cb39321823253908111a2949a860a2224c979e2192444a3194a74cc0518872564bcf10f2244ac94e448d3152222608484c11726049a94b25e2a48e93e5cc3052d0b62425e8d515e264b5))))))
(br 137
(br 91
(k 9 30 0xa58888a9a720b954c9091a1825d96113a1d49695e564888154c152c4553910ea08315415342653112d294828918429772b21a4a298550ca59794742b2544f1595571392b624c9086297626d2911120a5348e8a9a62454aca021828d850d150d6554499bb30a584a695b2e641488890a9628c948c515742cb291b26a494242a1a466481923e85da5a2aa4b4a6965246448b90b9314594a51451e285842d2126252d1d55c929352365e8cf09089d2e65745c8c1136455310bd95e26c3fa82202218809163c446c9a98a26a918a69552a2484a092364c20298aae22a30a9089b18a1fd4311528c3c54b57c1531522cc5e9430fa22252a5a3243a864a722e55710b59c8e896a4617641531236236504cf0a94d4949a215126a5d58129a2a4ae8d12965cc8891d15528a414ac8a51723249a8c388d2a6678c0a821721292bcc113233c5b4c908b4049a98a306a8867caf07f282468992b23bc5a8c145446cb4945152344bc9011152bcadb362521834a4af0ae5ac9f14531a5e4548b919e5046887f47428a5d8498da2d43f91d0a618c4f88b2ce28c9a9835cd39181214575232ae2d25d48e957296444688a959423a9c94d2965942364055150450583151214305153c448c7897a2724d4a09591011650d2b48f14442ca62b1a26aa28a284955c18a21c52a225a84c8a12f4404a28fa2522bca90578d21f4ab94508a15e4a54130424c0e50119e46cab94113617a2047897636e2aeb295321cd14b42523051542d4f1651e24b49085c84d99e2d43e8b498228c68a2225a3143145a9053044b4cf0c152c1f48e90a0fab28b94a42d415d2919e5e48e86928a1a2b28a91e2314930469215455712118a51422262a5a55ca51293245c4a685aa524d42d51b2b247426ccf28a3c44752109314659ca18be19e2be8894a09694a68aca5042724d8a2a5a2842f8f13144a4c94042423448e8c92f25d9411e21a4444c52f537)
(br 155
(k 9 27 0x2ae29a7893126aa897617a5c88d94a2646a85d9572d22e44c9821352ed2d1414e4648689773422e44d92d4841267895929a0fa2e43c85d91248551062a72b688d89f1654b45291d2644145303c86e2642b97a0bd544528ca20a1c4771514d4236a888957c688c94444b85451b14a1361a2a8a5a25a445390a53142d4b911127e26aa8a622d21025a9351b41a2989413266e46298533a4e54505a9a24b48897a126648c082ecb68692d62546493688a426784f92112e204519670ee2cca890529eb695312e1dcaa9592422cc484cf29a2724687d192888852964d45495d1ca294b28d102389326c5a84b09b1a4908549121663b85711e25c2cc4d9a21542f8608e6102284344b52422a4bb0ea1525284e89909b26a3685718a25c3999e13e314294bb28c344cf98118a126608b53552d0a8a725a4ae8971a2504468a928609b314a126a394b94a40fe4d44689533c4d4bb09a99e5452d1e225a9089714655c33c9907d27447426d2d2d44d4508992be55c730850371529695930229a78896aae0d2508573145149099218a4bca98972be2d4344b326a27c4c92204725a2ca7889d2724843b981054aca4b4cf12218aab8b512e4db3a2726a85349f8f116a5149091d25e49899342126968c93041228d8a8a723029484da5a18a9a80fa59a36af8af94a26a688c944501)
(br 75
(k 8 25 0x3c4bd2ca2e42b8610fe224bf97730e26c4ca022865089b35e2e44485ca8212142ca1ace222328968a128626cd11672a44b47b0b910a445650a0a42bb81e4d11722a4bd33c2425e8b928c1a22725ed1135e204b6a7e1fc7890127442c3984995e5ac4d982099594b309f92f28c5789b2862e55705c85ea165cc7889d0b546c489574fc8085c9824e48e9251364b45189892d2cd5109f13f2f4ac84695e4d46789a97226d1514316a5052912915e4fcab8750fe2cc5184fa2a2d44389b14a24cef)
(br 67
(k 9 32 0x5784a4a92fa2fa4c8989722021365c942678f12423442d4529461721dc8d93f16534428531202244d51690c50da3c52d2b648c5a84a4789769785c8b51a425ab48d11dc4fd7b2422441ac13a5c961112254688b533c97877285770c528652c9491510b15254478a7e4849309c92133ca88930fe46c9194b2a622c4689f13624453c7894d1875448d91d2524d49c8af3142e4a34442729f888a9e2044891b20251490898a2a15e454468a30c631490ae620233c690d62d25ec4e86b12222c404a3284bb82853f1464d897890952499921013141dc5289183b2861dc932224742952112f42c24c6aa5a5d86293218a264404d52d4242859422424bc9691d2223c45ccb916a1725d89912a0ec3b9312bc3c45a8b929e50ca591d0d14847292d2464e4ad8978e5314a90bb15211148cc513654c468b9545570889512964849f946324ef1392ec808470c622c3d95226c8a88323a3bca191b24a4d4789511324a46286a96a1455a45294d0c250c3c8911de26cc90c53c52f23a604a88324808f14bd390b29513022d53f4d440464a2a0b565d1b2424a45088324c136628991aa4285085d9aa5c86913f29e8889097322a2ec445633061dc6a93e2721068091524a4a45082397208629e418bb1221c4508b91123bc1268d9291ca494778a9314c90b4b123bd6116a5786489b21654427cc51324a44d5111de24c8d8d610145431ac3a525ec4d5451a21728e89ca2248442d5b0af22aa983153928a9789a92523a4a56533d67)
(br 59
(k 9 28 0x1525788095b454809765348594513f24c4fca9101294c910a28a5e88589ca02688afaa6282ae8e529646ca889793947424c42cbd3c42be4bcc915292892a2217625e809820f23245789b2b214a5494517660cb998f2d65c4a68a69824e453501236474a9a420a51fca888a9113044e8a912f22a64826d2f29a354a592d42c1a22a4a89664848a8af1923bd39101474484a0a462f21c4284214bd344808c111a17a549691aa2cc4e8a88d526c23a6083a9a25453906f2bc2847794a2ea394a58b28e55148a8978979529c85793613698856d2f3bc56d23324bb55c2444fc33c54a0256ca786793f544ab8d509b304458910ae59915112166244bd0a907911a2a41cd31136a889099e2a24851b1412628a854a5a0d118256c808a5242549155b4bb026d310ae5d8b4a5e53c918e532413e5e9de0f109b33c978831269f95b0bd52c349150bb3544c88a9212ae56cb99111ca494c929e85aee00ea5da5ac999f2c61822ed3926a5454f24652c5957b0fe48529)
(k 9 27 0xa501d9650f6564418e52ba56d2f23a2e4af2a222a508ac8c11ca4486493649449af65bcb59630e620c4594329626c6095123649464833d733124946a8aca7e305152b69c8b9901216594f110121656ca8965139474418b9344494a296929e5acc091d2a252c8a91b214302326b497b2965754f2b64bd2905353f3248d95123a3045a8a513f33c94a4205aa42594808cf26a9f82344aa9e2747789b282244459014e43c490aa210b48478a9618a8da2206522a3c4508d53145e9211921ccb98b90a625e404968992424c4918a110132424c919012ba4c4a7a2a30aa18a8923274484ef2bc354475015843bc4c4530411c42848d0299924e86483a13a178a794629e59860c9322a27496880a5e54d3903e992328918fe1926a8579725d818a608c92bc4a9530af22a13cbb9532be4844e90122c28ca117a1ac408ef1063548907f0be5644c8a30b326227491aa22243495f1726889785e851926354bb0bb4b4a788923a85aae08305e2749484a99e54c4c8a909c9523943898f11a3d8bb0a62f47786489922caf16618c3587f1a219251977136c388f))))))
(br 142
(br 120
(k 9 26 0x55c5e9764e4ac89516e21c308a782646997a514269394cc348a92942a46b0911765582565ea1653cb91662d41654cd672225d4a586914b2e4c106912f3047f0ab8daa564cd0b2c21dc4cd7912a1fc4d8930b92ecc49592722d44c8ea2662166991b24221c9c92f2b2d081264aace25ca58b913342cb99750ee266539122f2135176514770c116e27c934cc42d653122e455d5909321cd10a5a164cca185195729e1d41e8b516614c558fa4e442d590fe2ae4988908597a6884993610b55c870793055109792629cb29352965e4519591022443a8378689664c8ab10e2ae6984396e2d452a0225614e978911462d4918bd2bc2d42bcaf2d24d44913224c64cb916a12a3a94324a30ebea5e12a5e90b2820ba9988b2c62f65d4b68b726a2e4cf86b21650c9593728212ab188b332625670a6a661b4548b9166214578f22662bd3912b5442ca978b916e2d42e450c790aaa884c8ea25e4acbd15725e1e57912b5bc5155f1012541d5692c612a9b897a7225685ab21724ccaca22286157514989522dc9c91b0772ea9b854a66266888b508d8d3444579452e427c578e63445e452895b6a684bd1310d34cc5ca1625e42c87484cf)
(br 141
(k 8 23 0x958af8cf4e477945262344bc93712a2de4e4b594b2ce2be9ba424bc4444449b9670fe3042be6091216ec78bb2aa90859d3953c4e490a0a3bc485310bd4bc2ce889a29982952133c5b9391aa3949294112ab78b7a0a244439632ce52ca7931182a4853d3924a4d49892b2423bca592f5cc3156509b89ba5e57d450c16345149135654c24d4b097ad2aa860a622d45358f13154452cb394525621c538b719e5e4a99374840925488715e63cb59670c126e9085296b5145b8b7937624485311a65454916720a136909612e65442ca9ba96262578d110ec09411670ee2ec62a6613157c4c49544501)
(br 144
(k 9 32 0x1cc222585772a629caa94d272222608449729985ca8662c54ca29392866782aa5494116e9995916a444488499112a64acb0877262504c112b22262482aa2578489671824150112b5cca48d394926691833d2b1a6444488c1156294498613562ec2a433267aa2344608959b52a22f50b50c21429d232ce136a085495e5b45998b2c2cb895a9a2862865398b13663ca689189e1dcb3b061121dcc4a0215e42d530c11a233a959012e2585312d20cf545790b0a46a49390548af05d24c63d050fa1ca5c9821442e46915123491844a2220acc85c96a2940ee58495aa25e8809511d42e4d1054d67225390b91a62544d8a89a261488939282bc84a8af3925c4a883c97267a660a917a2dc5c8a31ca1d468a664ac598809a6266bb88752d570554a29592be2ae49a02604b68752f24d8295011525d8810891895247d1392445a83b94934c244bd1570be5b4c289b18234ca49722b24e4d997731214a678b93446146084aa82564aa949445370b7936948414a494e4accb9372462cc5dade64ccc99e5d43e8730be1d4438689490a495e6cc378b52a501102244558b79572e448d331ca1612964e4a1953266be9230921024f9b33042bc4f8a9a022043a88d2ae28c254912f22941125ecc14cc5c88763c0a9525293262e4d308d0b78665492936663c5586f1a248c40891266ce8c794d0a915e34ccf2f42ee3b897156204ac8a530e55c5a8875cd2f0772f65aca497325e4a4ef)
(k 9 30 0x3442a69494b122345392622145e90126e42c1820fa5b88115160c3b8d118a2549aa7213c4085388112e2dca91de49848af22f2ba82ee3baa28083050121409b24c314814049c8cf26ab4aae068ae2286414a5a825d4b0901102ab94560431e9c8d2132404344176ab936829912962ae518d519e98824ca913720a25e49982315290910ef4e4a896a26255ca50b4a525445194f1574c4b90a90a93144c8ef2724c45585716e25c2024e4988572dc4b88090512e548ab13229c20aaf85b93e20aab92620a94863d3916d18a53cafad2534559a128a5852f046a5e2dcaf92b2c225cab8955949198214e5c8449461512a4cf2bc09530531256614a29610fa4d4bc8a30a8af2664d114a4bc5a97a9989cae652406b0b292a2d4795a45a49b0fa2946884a89934a4d4489852621d4528d31a233d390990d14e44f05784c9361f4468ab3045d0792e44e4699691225182e4bd0ee3044d85193222459d395444945a9391a614a689910b5215794cc5d52310e56511))))
(br 152
(br 87
(k 8 32 0xaf85e8af96e888d317a524a2951286829151722a42dd2925a1975dd211535fcb092b4cc65db70a712ac382dd7111157c9094125661c9aa9609d57ca315f336ac8af9052b2484958a3252918ba90e25c13a829791264b49194313356c54c789515949a8256a899eac8ad8bb21c266958bb2228085e8999924d4a304aaa619ea19811764846097745434ca187b202a594155c4844b98725255c8a9432b25dcef090933202af8992222f2a99412962a24393522a25d1b02ec80a662ac438cf65cb994f2b655c8a8931461bb4cd652824a4ac84a4974ac9a9874fc21c33c8095219e2385f1361525387513a0bb0bb29ca92f255c728809364e4c917230e55cbd0484ab89313a0bb2e53c9585f14e26c5c9a62c25a49589b4a41e28d8b49874fcbc92b29e1b451891296324809574d52f)
(br 92
(k 8 20 0xb34bc9184a53f2664e44bd1b28a2ae5188753c358a7a161471464fc99a1646cab8974544552110b2521425149c9761468a9332360c95cd210d560428c9d2ae2ea889361464bc9094e5e8cf16e304ae9450f155c7291b2724cc9483a83a86a90a2645e86a94610a85ab2514c38c145455c9f8cf28a4552115f146544abb0225e1d4a88ab27e42caf89f30e2dc17ca3242b986488719e4e85e94113e3544395125217a5097352c2749ca22958ac8a31ca4449c8f124646c42cbd0cf484d1)
(br 82
(k 8 24 0x2366486992d0cf2f44d89a0bb484a1029d5b5e4b725614332478891a8e4d475064b1a8882ecc91523c49d0a689f2ae9084fcc913234ca39234145b852d4d3c4b884513a2964e5111461a63da660bd3c454854a0a1ec558452223084c85dd2133cb30a935433c3f8b72562aca589d12f51c8892d14621c33cc93445cc6489910a3c4a496313627e5d8a490e17a6894f28e2742f52b25a2b2888a28f12dd0b15b10a5c4408c933c4989f8aa5cccaa423c4ac98d122274a29352224b4484ab1aa80812446cf1166978d116e17a1e495a5a28c5150b222152808919ca4cd6509795914e67c50aba39529)
(k 9 32 0x2649a9470a911c4e8a4a0a28e948549aa1428a867024a8299e2ee909523949c8909a655c8a91b0a94d42049d1291d4968979aa5d8ac92d21646c4393344410e6a94625c4b45194521645472933236484b70859523549513725646c9989513a4bc909e20d52eca70b32ac12521ca928e4a4c09330a494d0ea90925414485590a4a424a92b0a9266ab8929474e4274b707b16e2425d9ca1752ec9591b13a8a85489794e16e858a4976354a307b0692751109ca6646c959152b255c2a521095444ab0ab9524549932426e508a728e4ac499912e6524ae93909f0a734cb689baa6808a092616eab85bb1a29eb297b2d65ccb1899a7e26e5d929133202a3a0a1f49595d4441ed2d04f9531de28496a664a49fa162925d52f0a739478895a8a10a53464a3626629eb2aa245417d1264aa022ae2dcbe96b13e204c690b31e829510a145496a4260848d5712115229ea49411aa998828c9604308648ba9765e44f92f1e24e84cd572b24e478a8e0d14850b11b2163c44d92b2be19c2ecc114655c4c8975cc28eba89d28221c40935236214498991aa28c55d211e28a8ba87795f4141dd0b10e28c929352b28885cc3b86510a5f4bc9492364ac4a8415395348a85d915354c11025049a9591462a50104f976414438a90f61826a8a334c1fc538991262eca88ef22a2a49a9661aa27c508a286094f2229b8d525e12ac68bc992584242a8aae24aa39761de2a4971216a44cc699a2093524610909111e4648971d448d7307715125c60899222344a7a16192958a19351de0a351d0b16646d152f491))))
(br 92
(br 162
(k 8 24 0xc912122a13a2a43899e4cca795e097a46564af3c44d464a5615ea586b0af0b64ccd3123157484a39252364cc4ac97921234a58911022ac4c8bb13a4284284ac978e5324af14a1ac408992a262815e909330854bc40a82604a49820912bc4e85108a5345589f26e51c8595117634c9a921102294a305d8b75045284d9e2484d10c24ac8a94d14a1ccb89774849a8c9376594ad8b296b1215cc5b96322a4d50b16515e5194b0679e2455472660a73c45484f2364942e88112233d850a30f14bcc50978af2ce15c9f91529650cc50ce46c67a9e13227cd12f41213244c8a31554cc43890ab6578a526e51d39)
(k 9 27 0xcf4e52b094a6616e958bd2ea3446751128228e25688a7261c11160d2b21cad9462522ae21d3919e3045d10b11c67c6710b272a18ba8858cf22a2942a95d29a4cd2b3c41654a46896b36644477851aea859390a6304b795b2669f8285294dc4dcbf86996e42c2d51110b21c608d11294e4b58bd2ae57c4a5352823c54b0a3a525cc5ea5e08a8d52de5c4c389f25e4dc454bd1a25193360c4cd1116f6b42bcbb27e08a946628c915250c469772aa35460aea33d230524bb15e14d3c4aaaca3042ad334bc5b9511a252c8891546c0f29b8c92222465048898a174b489b95219e44539062a462149c9ca2723585d5152f65a5350535cc5385a422cb7a52544489153662acbd8ab9aa9c9472823945e8bd82852927255c429111a41c4ab17a28cb7a7e9582651506a9714ad391021a42468896a524728a910a2f48909c9111764d5372822445e97314e57cab94752c4aca593749413f284b290e4ac34ca92e22445395712b444af94128e1a6a58e524a5cd0b1391394a52f09496a176728b71524d4d109a8b798a50c548d32a65048a8ab4ac51c4dd9f1d4548ab286264bb97b0f6a89490a8a9e9f8ab97b15c53c9f8ba146358438b711551d7314e91834d4f2ec4fc9a8bb14626462a1618aa5885888aa24545b8ab2925945d8959324d8859a214e4e485a5e788509152a22dc42c4bc69a922528a8bc93e2ec3a9511564d83a99214a324ad9515cc26e5291519227c959511764a43a9122a64bc918ef2bc2822d6bba6e5ec4394b15554c34c4fd2b2968597309b2ec598ef19d27c918ab4442ae56c9ba2227c5d923282544b99431924bcd10bb89733c454a0937316958ada5e5ccbd48559))
(br 87
(br 167
(k 9 33 0x12312d10e5ec0ee979112f6554c095950425a3b94528227c4995f1a65ecaca02544565152debb8c3a860874bd291454d49c891825488a464394526a4049c96f4fc52c574b091b4bc88945057524a88d34cc19e60d1128a5046480c14cc97aee3b8e5282544db9434a4219352de24c9ca0a25a129152394b79612968289529a57cb295512925a97897a8225a789152b250d7726acb815c64a46518404c513e3c44a8b514a264cf8a91a64552b0678c54e4b08ef312c794d29659426d111ca5249a95116a9491528a4fca08f12b21e2202574c796513f0832d58922a1ec9799e22a5e8c129619e52d3307e95821d292ec1a6958c9306a182f6998b6a0a4d4a58b2946266728d32a210c5aa524545594128a3c49f92b2b250c3713317a44495a3603b46c932de19e3244a4182bb8b53068895f2721774154b256998f128a256a6888a820954ad35133064a665951b4bc32478951296504a193f26a252999762224fd5913345460c978bb21c6759c12326aac95b28a5d4b393933c95891a2228ca58b28ac94310e325232ce52c3252f1826282a4b294b2aa524a893f2ee514a09430a4aea0205291119256d0127e174d69772c660cbc941286544cf0cf28691880ade28a4bcbb15426a5444a8c1132919752ce5249c9014540f2889352464bca1a6627eb98ef20aab818234c9c88b1e52926a33c5e94d2a6264a098912b2a6504c909925433c969ad2ca504c18c113256c64a020a30d2304bd9971365f4559534a59f0c0a52404af9652ea504968bd29a54d431293bc7286489545428d230625114ac5d8e52862568a901152ac82a92924643973015cc1129444448992ea404b48e52aa57c9a94d27266c3ea668284acc920248d4514505298a519e21ad2ee829750d2594a995122a4ac4e48717a20a648f112b52c54d2d14b5044152346cb7)
(k 8 21 0x9592f31256d412c227227eb287d11e50c6091b29610ead851a666481331852f2a6564c95244e4a50294a08c95bcb894d16a6783052345459d1b484304a091b12a56c9992f2442ae8a92f11e4fd3512f0c14cd051524497a2e6829872ce454959711235342c88f2a617aac8b548451935266a8867955167454ac8a52a24c8678af92f2ae919392562b2b3822d2321c48ca324a2568a94b0a517a9084aab6246a89e227e4ac29a52823571324c697934226418ab3a3610a27d650a55652f1814cc565410b3a5e9a91505ba6a9684855f30e2d4ac95734d01))
(k 8 21 0x2a45d8a1a6e26e8da0248c9a88dab613f1052a52110a4950b12e2025385252124a2ec4b95726a48c9595609333cb50d126a42c9291b2dc126859a60c21121126494f2c65e50529a5c49a854a56684538990c946cbd14920248c2e98a0bd1a24ac9bab262c9189914e2746284ad0112a22c858490ba624b49594d52d04ca5aa389c96112d404a6a6612b21658c8d92316e324699592a45e8491ca4ccb889d5945949784d976242808a71124e429e2e9a60c29582f5212cc2ec9690e17a518678b992f404d116310e5a85489687128c244690a91744ac8912b52c43939314242678ac92b42cb89332c651cb2ace494f1))))))),
(br 142
(br 132
(br 123
(br 129
(k 9 30 0x9b1521784d8921f49f10a28e4b86109b1d42a48708e15c27c6317a11e3d96b038ad623caa9410b91390d2b597d4ec9692509b0612a25488b2aa95811654a8e678b59322545695625e37867833d470ba22c4087515a0ea4d97212e378950f627cd308f06d225590569521ac9285f20e59c4087d11e49823c4493922a4d8570c20979122be8a9361ccb690112a15c9f0a934c3a84a97a16cc105d0890eab898913225e1387116b4b41c8812ce494aa88f1165047f12f02e4a90da2556b2aa4945694d25a514ac89318255a3e15f0b18fe5584faa25c86f0ee17c304c887323c4a89297a1ec49a462f6152c69a129448c9293929e52c4d85ca56304ab87b35c504184624811325148a9912821d411d510ab47c528390632be918a893b25e23c9f1574ac47c408ae5c89b0aa404a30548c2514a69230492a2554b388b29651ca0abe2a2218770439564a85489a4ec13b152a887f2f2194535611721048095628c3b8d609f25e54926202528a88a90d2294ad12b35c6099204c89197a53c91112174418c91912465294614a678678e225e294b912b40418cd705126c5141dd3b12e24aaf89da9654c96891a720c61dc4186b136978548bd0fe5b45ca0e27635d473024049f0a9304c5)
(br 134
(k 8 28 0x25e34d2f27228cb388b12f5ec3c88f1722ed492aa33c4f854c67aae5a4458bb10a34c770c90a716e4e4309822944e49b95218269828d732ec67926102b181bcc529a184608a90a32dc2dd61342644bd0bda9258d2512f1762f42f4c518313e4949ca92102af87b1972dd4b16913724cc487118a2a4428b6aae296929632aa4e5470b98b0af652c80a5e59c9b94d2aa4e4348a4ac693854c698c91729b8bd18a21c6798f2e65850714754416d29054d5719f1dcb794714932e4fa6e1269c8b72a263cb994b50451c2dc14c4fa8e34c398a395633cab8c8a5e29cbd09f1dcaa8a99572c6a58ab9414dc2dc6d4ac2041a55314a2dc2a4bd13752c649732a24a581)
(br 149
(br 94
(k 8 25 0xb72d65b95610d6315a264458bfaa616eb68cf25e16c4885149d8e62ed0b28e012c97182a996e2144f89114c2dc5595929610c4c99f2d649cb983964c33d7b0a725e33c568ab2b251d832ae2d61165b8489766282a23d8b709f584c50da55c308691e2204608ab14742c3c8ad13291854c315631723182246328e2043485f072134678d70ee2b4a592d1b4539570865484ed872e25148f9372da5045589f10b1562e54709f31451d2f12f56428e8596348c59cb194f26e5042f92714e5d9290530c2342b889f08e1ec5595202d10e22c4b8a72e43e8952dca354c9793b28e134948732fe1e42388b09f2543586121613e5685190217c2444f90e0de18c858612825d8691820de2143493b28e194438a315a5483e96e102244a084b95216cab85b8870de16e169461cc63c992e4d3)
(k 9 25 0xcbaa22ec918a5031a9247d630f608518ccf0ab32447c9784295625c538d72e218435c528ad2c62ec7714923ec69461123148918a5c46b8ad1321ec4d86112e2763b9461885c84ecb915a34c679222465daea18d1dc538ab0b25ed6f0a728ea588fa5a18a3362dc5c96b544b8853b6a47ca4aae08f87e2a2979461646783d1ae2685598207a1846b8ad1e216e8f84d9825c43b8c91b411f2ec538c90b2488d205ca765195928e52d290891714b42ec1c98921451d0115a0852dc2d96d0da24469a3e09b28c488872a418cc113220228c528a70e62ac548ad122524979074ec2dc438a31322ac39aae1232a61cd511ae2b4528792d21dc518bb1826843499225e5ac28ca90a726c4b86f1820c65d89da161825b8693149508910a12d5c4a389b4eca39456cc4ec51db3504bd94b17155c489270855445c5492e42159d0b88592925c901122628b88cf1dc29c5b8772542e4859ae0da16e808d20ee2dca90b924e55c10a36ac2144a89492023c45489115a5582153b14e1dc6b8ab9322ac9497f0d26489192d1521dcbb22c524458711521160a54eca922a4889d8a526c5556d09528c2a52d32e28e938cbaa210e4bc939292465d85296e16e5246d0bb2ac4eccf15a27649c628c12a25c85b862585152629293241025bca59762a2a38b75ec9f))
(k 9 28 0x872a24085b8a0b3254418c9515152c349761764dca3899276b38408fe25c5444094114623c4d9a60850da3193b25a1a4c089711e67853c83aa21221b41293b11633cdc8891564dc8525a2d6a09722ce24a3190b27651c9195123e1944dc5cd2f27642c5454724647c511510fec084ed716944b92d31448c85aae1762ce4d9472461323492721647c9d8b912e6084393b09127ca29670e618c51d2d049a9e97849abe25a918d70a92eca8821c9347c24c3694e2a24ecab14f12a17c498a913e29c5689dac248c2d9572dc8584481f5512f6514368a224c15c51425e6287b18c6988728c8394f0a308e21ca097633e4484f91e0de3225452310e41c9519e42c28c93044a4e11ca8956488488b1b1a11224c6d2a22a228e9392314e24d9f24a6045055734a4b4a92c21ecc5116604478932f26a42695129e08e5d85495619423d0705597f245730e635c538691542449d873126254a88248fa1943489b8f21345388915622c3690b25c48c4a96e22a146a885392e14e5b88a83a122bc828d610e44984591235c254bb0aa11e1b4ab92d11235ca92040b63e89708942c13e48a4e1125496d1a660a925e8c9))))
(br 151
(br 128
(k 8 20 0x7952428e4f82d96e4a52b05196e9d8a488913e2560d9020b6438609560a48a7254b71a45682553b3243144899e0b72e650c9534e244598c50fe49cbb0b717633c4f8c9122194448ad29e21c3153b2be50d670992b2bd84aaa2182d69c1095664949494acd99a52da1664086d0fe5351f09f036498a18a886d34a0872ec4f922a48cf15a16e52cb7a3e2945153b15319e2b4c189155c55c26ca33242043c966688428952ce28c529a331a1b4af857cb72da244678538b7314c18c155c2dc2ccc105a52c518489762542444a89f0a25c4678b31326299517332a1e8b489334a28c255576343046d524a1826431487166564558b7524afa4e4a50d0ab0ee524b38568ab28c5442498a18a4288909f24451d4309f25c2cccf0c557c5ecaf89530503)
(br 143
(k 8 20 0x18529e122112bd86097a5b4a39c12f2a49b314f65c5c4acae614e3159104f0f25989d8e20a7952a48b332e184648715441cc5995a15132e2ec538c1b0eb88b89571515ad8b075a92b7859b6a2b2b39730d316e6a4ba96b12ac287e5da9e69c3997b0d633c3a8a89a61c453d7514952cb7ada16e2a238b2228a61ca59594a434c3989118a2cc2785b92a60a561294ac698cf1731c4968bc96e1fc9c9e21122a60932a451af65d85d8b92acc1854a46172528971822f42725e4a91722944b9b334a5441e4bd0a528c28c2d8870fe5d96e07924c5196668834c2ad7b2e428cbd0a33246b1a22f4ac86f1020fe518a79a612ed985dca924c7587712a29a59cc90b9146c885c8d31cc2e467966a88499822b226424cd31715cca3851b4e324ca8174a933c3a80de518b35449697a1465c8c131503)
(br 148
(k 7 18 0x369265b8a19121452ec43c892a44c86899e1469385d9e2286608c514e34c57ca89270e6314698628ee2cc5386292615264a76256614a390a10eb08c113e5b8ad04996e2ac599a204496e4b972097344a30891e44ec990b714e788a98a78a363ca89520f133c499a63149397a0c15a4a894d28a6742a2514bd5c478a4a0b95442dc8918f3c428c319a22da608d319e0b7674c299b1a21dc9b94d6ac629275ec31e182b494716c249712b228d0d)
(k 9 29 0x14a4d8a9344598d30a53142085152418a48a564ecd982f8c20698be4ec91494524731372760ba928e216e2a426c3e95281ad648cab9272442a5970a954c2b24f95713231e5191206f2f47914e2060a21754927624c950a314e3082a56b2fa48c65ca72b2958b73140932a4c51c42a4ad15613e2dc4992519e524b302eab899e59d030b733a63ca494b09929c1c9032f4b914f29240c54cbd3444ecc910209b1dc538c59531a646c6b8952a42586896e33c378ab1660cfa5616ea791b29252d8f0b75ac28c4a8d120453c95ab20551025b8a4a4e1226291b1a62cc5383094b2a59d2f412226c6b98d28a6dcb391b166a49b50e228a68926175224689272a6204ad172324bb5442864ac538811435e44d87114a244449390d25d85da6e494969e21a25349ba1a3042f40c233c5388915627c9906295233c5e94b1562885a54925652d6b0174c527c568a909b1bc558b725452c4a926325510c509328c548c914eac83acab9524347114a05eb22524b49221842f469151224598b90e2324545a12ec126cb81848715a2e4bb0de27c648b32064082e667a069c94d02dd0d134434c51920c28186292220624d6b14321ab98519032cc494b5a560851021a481939126d6893b322454908690365ccf05e855ccf2a55115a2dc6486d1023c8a494a1271452a4bd0d2286a48b3172324bb0678b72a42789b3321d46489f15a2e45146d1562045d8e2b092d0868bd2922084d89a244da84d92d29c29254840869132868278864484284a97a958a4ad60a289e25499314265030ba6081f449aa649c388970fe28c428832ae4944485e94e788bd8a9a5a5cc5e4bd28649c2ea5eaa217a868bc99755c2f52b1391d42a50334547))))
(br 81
(br 179
(k 9 34 0xc747c408853025cca48270d63249b8d75ec3789529a1ec4f9892762f43a95f0b950c51c6b8950c655cd290f3661ec51d892da21aaf8c729c598818d72e255c5997b2da1bc8f94712b1454ecb889f21d1502549112650cbc9031929d90d0c72822be50d610954ac504d7302a385153b28e9498a1264b4c48852da6ccb18b321a524a189526e0932f49f13647cbb0c5166434688d718e5ecb68a71768088f92b1362564f94913940cabaa209f434818548891762b44aa3e26c3b8b31033447f031c954ec8aa4e1372f44292d2ae524cd88fa761d64986251f5dc224950a71124a49d849a3ea386245d94a32501089147184c516b0d14ed8703451f1d650d6b28e3f8959871d65249c85ad1f5c4ab95f1361fd51095a1a6b85e83e92a57c4d8a710d4a46ba4e0d14dca28c91434ac63a2a5b8ab85e5452926ccc88932969d9472a2404292a2a3e2ae4ec4a87717643cac9472a2688c1943126684b49592025448f94d2be52d872f6306a78639434a42968f95f64c4eca394920253cd989709c524a39431fc1226388f8a95c43fa4a29a2766394949c2d6448a50894ec5e9a72f6286a78631551bc939832be28a8f9474ad0b)
(br 193
(k 9 27 0x10e4ec3b93714531c47cab22a404498bb05c59f2a25cc4092257c23e63a8e35c48c29a2a344126a3976176558a3891a2a29c8b1572464eca78bea4e858438a70833442682c8911a25e8bb12e35cb90c740549057ca1a4617aa78d70ee246b196b29628e4553b1154dc454970bb2042e47f0a398a49a922b44ed2920243c9f0919270fe2944089523e29c6b8345472a428e8a98e28e4385e95608ea8901296a48a4a1626c56af60fe2ec629292021546397b14a12a1fd471d626cb30bb2a22460f64dd3b314bd891ada50c51c9b0de1b730a9d90e13e938a292742c1dd5f15f28e1724dd3b2462cc4b4c71275cc18ebaa3e29868854a4647c9384093b42c53c9398f13e51c7b1271bc2a4eb10e5e89d84b51f5ac315370deb8851c9397a4ec4c897172294449010549766395610a10a5d9ae9589d8a90ae48c638a294e1bc5590b2be35c5d99212b35c6397717a1fc4a8551123d8aa9222b45286f51c2a2a3952604b882a53b2962b45e8a52f6ab89c926494438ab25a204a08a087f29621c3a92b3225c51f02a53b51c9b03f9126884d8b340503091a8e2469597310e28e3f8d70a1a92558a39125c4c092514124c9c8a3a1e2a2ab849d230c653891a062d29b8d1127404bc8af8934a50d)
(k 9 29 0x8f8224812da969712be18e9285da8624a62893a6e18a28ebc97a2be47d41091455490ea17a9483e9e21325995105051f5250107b51c8728649c9b94f35a1e4c78d10ea35cb5895063a16b88a88b757c50cbb1664a42dc298952f42d647cb724e2f46306b1492ec9f1431662a45b8d11762825e86322a4dd230892a22dc9b9290854044c8c92d255c968751a255a5638a614879252724dc5e9b52d63445a434551634368a492b4044dc772f24a50d0294c511551c910ea2cc969410c550c3f88120226d0315128e17a9393b0a78b747c5d945286a485455521a5ecb69492824946b87f29e50c4395f40c1a25e83da766044292d2829489d84398a808514c52aa344a886337e5c43152923e50c2dcbb4ac4a469d4908b4b49297b24e51d0b52c33aa89a12c6534a295f13e1bcac94f2724549b8a50c70c74ecb889515634c42cb71451dcb99410950a398e4484c8fa2aa5c89394a172698a294b0ea31a3e16347c858daa8e52c9b95f2ec4f9150890b628e859a211229c5b8d111f2ec3a8d713e4544d09504a94e9d9921762a2b698b34e58cb49452ae4dca5848d0b14e4dca2ac257c42d710a3976ac83e8de09951c51d592d64ed1f1711562e44c93714e8a8544bb504bd4ac3f85ac5cd474aca189f1925dd0108588590e51c4c95f2e64045589f1591a25c451d6b2be176a09372965e82f5512d23244c8630ee5c4b085ea868aa565349caf62462649d89f1761fcb30bd07d2dc9301329ca863f8b317a52c95923136151224a91264049da0612647d791431030d11525e8c951c878772f24e44993743575)))
(br 165
(br 53
(k 7 22 0x58c9d88110a55c969932e624ca191f1490632869594521e4b443d1f1414ecab88fae65b92d4acb490f26e1fc9389b23e58cc797b0a6604ab973276a388692b34c04d4aca193b24a4b4ab98a34c4787f10e2b5030a3a0624cac9772761123144ac9f2f64dcbd16329c58cbb1632dc4b49b10317a4ec5689b27217a499a22be256a390f20c2ec544c51722dca0a9225a2565a4bd4a4cf0a71768084d893049a9220c278572d25b8a71a65ed0b)
(k 9 30 0x34c9325a17a9595f2ee224a1868b0628e8197129218c51d3b0b725a504c08c0a6e4e4bd9490c65c4a695f276a984ed531534346892b2868084f84d8eb2cc5685e9762dc6b89d92616e1ed1f5442f45689d9a249cbda162da16e958eb18cbd8531a6504cb91b1ae5dc8390f0fe55449aa22a29289f24e4e4a184085b976276a085113927c544cf286a4817a69867a3e26c5d52d4ac54cbba4a58cb38932f643c93939276a38b1854a3e24c63d1b13631e6989f0fe43c9d927286324c092d0a20eb2f5510e2948449511492d63c447d292f4aa94329e49d0b0bb21655c8395f256176948bd14a28e4d92727625c20c47d5312655c3f96e252a18a193b27c2dca383da3e244958a66884ac9f25224c8593b2ae8084488f1a6344249691221fc648951320bd2a4c52ea29c368850812e428e5e9552d653c938d11922e4a1b062944d82593e282ab9011515250d04b23e0fe4f8510e215a2e96b1a2204528751ae26ca18c92028190e0b317a678d726e26c21cbb1391224992d28649c2ae81a7624e4f8a896e42c2a69b8b91762f45b52d28649c9d896a16688818bd12b3449298121e0daa488511b24c24c62a762929390b286af88f82594713618ca989333c40cafa7650c968a8a1618a868e21264b48f8bda165248185ea1a27c5990211e27c5289b1392cc4ac3a99e2a2858b892d256449e217a42c2f52b27659c87895abe435290bb13718a24caa94d23647c3f99e50c859292765a50109b14327657c4354713ea889c8b723e4dc9d92d33c49d0b14a28e47ca89392922049289109b2e4a19272d611f4aca492d2ec53d0b6842cc55c93af65a4438d7286245010f11722943892728e42c3f90125a47c86a5212628e35c9910e42ca48bd0772444d8b7314330cf2c2534a49512d60bd51c224a523e5d88fa5223e4093b04faf63450113b19e628969571a62444c8cf42c5111f1761268690332479))
(br 172
(br 67
(k 8 21 0x2f50f25242cc28a9a925c443d4327222a819011470bfa8e5d48395154cb5863a7218c4e54f29a2a2928b690b5242f431d3910281a3e0b72a22f4b687518a8f8912be204389612aa404a49435044949ca1a0c657c9491f25a53cab89b2e660c9c8ab0c198e2f4aba8e64c50d6b216292398869a693831a162dc5d90120c75866d0b55c42cd31ae4344f8a4a0e15154d4114953c93858cb714942cb98d325227d6b10b18a27c730cf40c292b19752d2554cb9292a253c8198357c22aab9512162bea4862a0e49c94a860d32ae47c34c3151f20c96896ace42d9f11f25a42dab0d35cc34d7b12918a2ec80855a2aa18299ae2865ecc6a920d1224678712023250315718e1ec4897b0a65a52751d2b)
(k 9 27 0xd29b99e57c1c5290fa16e52875216454225010a931447d510d11dc48c49a0653447d3909350c1543687d16e29462925176a485990a12e1a64f8759525e8399570d25685688a8d324e5e8c5136294910c71664088592b0b31c46884a44b5791a65483997a5448194d292224cf0b318e1fc99063a1640826cb89e28a85e8cf2444a4568914042cc388973157f0a18a92f44489b14a2643f87710a31467840a0640448d1f26e24eb49290b34e420c879231a62cd5711f15351c6894924e454948c5102968a19490ad2ed0b11c214488bb0bb24c8189f3240fc5b85498a18a428770a093743448cd130a5c49318317a2cc304c721a244a70bb18a49d491232a6246a1af21228182cc5d8ab6fc0e2559792e224c42aa22f4a68d30c11a21a21c8c51e2544a096e2c64b50f0ab49d1f0bd1230b724ea8976246538969262823b97129240c9f0a495121a2865d8a521ea38c70d24e43b94d2e2344b39032aa28ea29852f2af84894715f28e60895a863424b4da9a22be50ca494d63459ca49535e47888f89354418aa4a4e8580892ad0323e58c9ba561dcc78958ea6e4525710c6a6e5455f0ab29250d2715f5dc16e8faa60eaab8598d124c5444aca1aae1d44994742c55d4d40495))
(br 179
(k 9 27 0xc51722525499d2be50cab8c91221c48588120e2944d8bd17628e5b95514a5a4b1b3a16eaf87732633c514baaa626c42c5e95555d2b04ba5668835ca3aa2554a687114a26c80a1a1524f8a3961216554688772aec088f8694e447c9ca9212b54c51d832865841655720e102a48d114743d2d0459390fe1e44296e3144a45252d27228e4954327654862a1e2524e50d0a797a52480a3624a2b4c924c22c22cbb12d27c29c6398a12e3794921a0de4ecbd029cbb42c3f8472046483f8d124c73097080a7618e8f9410fe5145157d20e43c5154f58c86829e5da3e2dc5e8a71365248799e2766482029dac641ca892925a43c868cf306d18be93e25a4186792646c4ac9dabe0e618eaf94f17625c3f91b3425448390f13e42d4302a48597643c39a8646c7587b10b21e31c8f9064342f49f5ad25685632e64344f89b11663cc087f2922169d8732d26dc9c98710b57c4ed4312d35c1928f94343c759070a8a528daa63186789292b2d646ca995f2863243f9512a46b90113681825a24d1f0894acb71ae10f20ea3841a3e15347ca18d13062152b17a5d85ea6e2d623e25a5baa64ac630bd292af84acb72cc26c568bb2565442568f8c65385352d13735c528912be21c3190727c58c59a4e2be3981666394f2a61b4a2a3e9d826c598a551c49a062564ec398d70de51c4f89d96655c344930b331c58cab90640d010b5aae43c8f8a91a2324318a797657c4ad471554ec344a7a9a16d344930a7176a48958bd35c14e3d98e36a5352742c95)
(k 8 27 0xb72e653d230fe34caf90f0e22a45989b0bd4ec25a5997147c324d127241c605373522864dd8554cce8a991f15331ca39851920e4938855544e45e95721650c9388fa6ebd855d5340454451c4387529c225970856a451cbd1415ac47c7d0f21c4648d10b710666c50cd709734c2f4638972ac918a50731a6538c90bd28a4ec1ac55d712dc648c115529c528aaad20c21c58d054122a88d328a2aa538a51823ea1614e65cc38d72865a46087524e41caf8911d64dc648c616b1828f88fa8e27ca196926e57d010a384f96e5e8871561c42e8690630fa8585e8ee17a429550b7191145184758a7544448391668f88f8bd1d42dd0106136a528c92ed2b1572765549b8a2a3e40579080aa224c648c117a4ed0305ea4e5b4a695f0930489765ea8e5e4649710d21dc51d3727240d0d)))))))
(br 120
(br 119
(br 105
(k 5 18 0x3e8931324f8ad1662544b8a90be1a4978912f424d1b0fe55c9d8a7)
(br 94
(k 8 24 0x7b93e12a15124c7d07a43c4194619c568b71661464bca709f276254978ab1a24b84bca71a40d23e96a31c1e42b42b88f3dc9d86718e43c3091b24427c28cab0f24ec9789510a5e4858ad12931c8d8a716e3a848c49ab24bc4aa2a43cab93b2161ac499790ab2b43b96925e25491236132538b312e122349292a25887525e2dc8594634442c730568ea4188591e1c49d86b0f727c1483091b0fa1c4ab0ab2144a84b8832642dc690811323dca70a71325a83c8ab31c872a64bc2992b26e8d8ab0d24b49d88f0be48c9394522655c998c712d2a25189f0b715129d0f29e548a389aa3e4a4988d12c24ac9d8ab25e16225450d5914e9e85b8d24b4999230a316e58c63a2614627c6b0918d214e4c9290f22cc898c705328e2b2559462525ba2a156236538b12a4eb)
(k 9 30 0x1565447589b26e48c998d725e4e42acb110628c5982194e49c2ac9d90f10b12cac9390ae2cc9787755c2be998a344c4ec69098a1648c4f99945407755d0b10e4e4ac91324627d631151ee42c67010eac9ee49c9993728e8a90b10b2462a9312765445148793b2a43389916644c9c92f47cb51161e4968534c3a8e6cccf98b2eeb98d715744d0f2c6294a792326e4bc10f21c9aaa64dc9192f2ae4e4d3a3e2141aea888b0b15d4979674ec5148f9ee10a4d8ab13b2263dd2907b8a94ec948ad14e35c28d5110616c4b91f4cc5e43884d0b627c318ab31222c4282d5571a23492915a8a87b87b9452865649794d294a8868a522ac28c7515a51c9195326a29c4ba5a0892269d8b4a7a12a3c96115a4d491844a5a1125293113b4a425c3ca3e10e1a44d8a716215aabab212a2c83d8a728653c21d1307227a3486508714e948ab24625a9989daae1aca942cb7096856a4626d151662dcb49390b31a43d87915243c4a94d0969121fc549a308943c9e8772aa438a38d657c44c9690a16e998a384496e948a8a762262a44ec4495a5ec9198f0fe24439826aae15c308998d61f44ac7b13d112348518952ac28c4894726a2dcb595714a18c9187d2268f84485286b2a42a4910ae1844c8558fe4289d88f90e5aa1610b28c4a90f29cc707b8b110e214a78a52665046b87b5cc4f44b4f72be58c8793729e25a998b1096aa62acb19372864bc949d635c2a4a522a5b89e87b96a4dcb194f48d1b)))
(br 149
(k 9 28 0x2a420c50c5d9ee2c4a926a49c2645492a5584395357c2f47b05ea6a2a4a71362044a4d11a6162599ea2a634ca0b1e1662f48518f1666785e8b610e3d4418b36ac4cc3dca94b44d42e88125ab989b8ee09f3dc26ca314729c5d831d8314559c89169169264a8943182585750a897a58848a4612d265990f74c42ccab8348392f4689432a648c8fa7a17a3c88f87b8558d251c4097a30422c710ee15a969510f20b24b4639511763049f09f0bd18c969320f24dab21735649686913629c598c123e2b4d302cc79136ac99d1564b4a1885262664c49452761a60f2599321c4638b51a26786747116d28e4c53b26e1dc69a528a82c4f517629c6a57310a26c67a5e26a0892ed2d0d21ec3e8a512d2642ecab09519e588538912142544c9a60d31023b92315a5fc4b8990f62ac6384d8a194722467a5a19e2eca50968a72ed8f1612444b4692625485dad22d24d46782acc76b42a4791025cca98530c634c2c5a94ec564378b11064b44087328e34c5d895116608538871462c4408552e21430eeaa8634ec6096a15633c3a89110628cc497316a10e5d93d34494838854b525c439895182022c883e9a22b2514590bb1e44f4691a928e4f48915114e5ec40873182265311272e2488c694a2fe94a3e04c48129c1c85929e20c5a84b12e244678715a4568d30a731c262409462ac09a4f4870d20e4589521523c9232525ea162163125d8ac8bb18226a42ca38a33443c8cf25e15621d511272164483e9a68f85a8c12142a65d8c75a40f64d8ab16a25c5196622c4f8c48b31a64f42c87914d2c53b13b4a501)
(br 154
(br 84
(k 9 26 0x2ea4bc8d89f08721c5188b246204b094e5e8a895631c688b30eb1ae4bc4d94f09314e3ac4d8d712a9e8d12ec27a61c97ae61c85e8eb67435c858fe51443c21cbd14a6785e9511ae53d3314317528626cb0a1627a939454ec11e878b98971ae498912822a25e85e94e0524d887ab20a524c488d727633c4a8ee21e2e68d8d72762444d8b3282209621511262a8b30f25c4519a729e4ec368cf2d2514164419531a629c639431262b253c4b9892a651c32af62a26889142c26d33246ab8488772fe2c43296708f5844f4832621264ec9b14a46c6b9ee1629684c424c712d65c42c838a4e344870d248c9685ac873425b4c995727a4945453113d1a4c4a1e1254f4911473ac978f72828f86a4b114f13327cbb06887a3f855d3d29c5454715147c58c4c93b4c44f56915127a4cda10f708e4cc60d3d1431546893146c1555925a48c369ea2661fc3d45e9d6244689310c49512f50b23e24eac852a7634a4f4b38652962542c9591a2ab8ab8da10b21c6b85896e1fc2dca719e2c25293b00d88127a5b88b24c1dca792a27a0e22a8ba27a46da70bb19e244998a527c27a2a87216761c759b334e1743f8d714a4ec4d0da8784d91b4b5b5)
(k 9 35 0x5e9229e88128a4cc1c84d0b745492833c5d9571a631c3f893244408a713642d592a20711151e44a90b1025e86114e31c4d8fa0791f501034a2a54589068c794044f90f2363d49d92d09a124a501e50122a28d591ea4b4a393b0c246c9e96613d12a33cc8ab251c564d310b12a1648b15927c7b92d2a20d23dc6992d2a21c94109990f12255ca188112664421c488b72a28f814a7aaca2a16613e4986992a22d0109ba0247ca094724a194a18f52a2e489191f1ee504aa9632964bc9995127a34cbd19e2dc4b8479d635c4889b14a2544cca7a024b46c50b5645645e93d0aa54496aae3d59913d46c5648f8bd276544492c40811a451a2a13d0d25e9622b22498927642c3090114a26ca882198e5a8808ab1762cca290f266544458a897a134254a51ea4b4d108a93d16a1f47585a8ca53cbd0c726c8d9011010a31f44996624e528254c72ac10f28c4897a46c5587f3522cc12a5e90b34c758d70b326c27d010bd2d4b11312022022028f8ee2ac0e87f25e2546383b8b518e53c8a89f43c2550b0c726c33c63a5aac88d9ea17a6885a88a8b0a1653cbd1a229424cb304997a33c638f216a55829c773dc7ab124c8a888f84f92655c6988b2c4968d098e2d44c8f711f34539))
(br 169
(br 104
(k 8 22 0x13b08faae4cc9da1e26ea585289108f9572864ed3d21ca911f27a8081ed1f14a27c49856a022cc9901a56b58ca189311f54529043a3e51d2d1012a250c448a91324a49693b4bc4ed3912f14f4b51b19e5cca1a1e21c919312762049789914a47c5589b25224cf517109ea1e4cc91ab24c43d53925a5042549ea364ec1d5a90c213e2a52908312d46d2f11f2e65449da022089482a51f43c9789baae50452cb9a0250c24c8f8a0a7a4c442d295442a28f9474b41dd3912d25e8d8558a52527a8ba07916e164638ab1120c43491b16a9e89da523051509f16e22aa18ab1261568591b1325e825e9e97631c9d91525212f4a52d12d42c8d84389f5cc48c4f9ea2f442c97a3e1ea2b446c951290f22f244936216528948c210e3f83f8a527c4b5392dd13)
(k 9 29 0x204348b1132bd8ab2d263420d330e257c9d8ad28655c21e20ca916a9e9432aa4c49694529c29cb11321264b84599e14e5588791b57c1948527627c870a915a12329cb11767584392a0a943c7a8990f64cc968f719e25c558be32643c459524ccd08ab31a1844a97657cb48971621d44f87913233c910711cc15a588b08a195a43a2a22a29c7d0a928604a9763ad3d19e27a5393343c265150fa22a9496911b4c4b0aa212a1f49b89f34c22c488489522525385396248c2b49909496e3b8438d2156988b58911cc2ec49a260f229c951315a45a4538a917c4c453d291f50b0cf0f22545e8cf43c919ea4b49985ba3e23e4a5470a910f2dc472ae236294a708b4dc1ea1bb2e25c29caa9612ce6944f56d2ae2649893725a4eccb896a52758948bd102264b188b12e46c710e61f41ea46c5e95f2d648cac8994f48f931252a888f899404266af93b12e4dc9b09694a47c26d3b34c1e44c8c2a5228e3ad5909b34d150f525a132ab89495757c13660a76152918bd0949ea1268f89512926c5e84da2a5b84ec9b405132cc4481b4254892b4528b517a504988a593b266408558b20fe6089e8d208fa16664969125049895905e2cc1c8430438ad166878bd2ea16e9d9572829e826cbb13450c5852d1823f95223e1e4458bca76136968bd2644c44cd0f5a42dd3913b27a2fe8589d92e4c4a392527226ca1a522165389991f13d42c4f887252808438bd1125a4948c14541fc4f4948812ec2246317a5343a8912de26c4c98322a4ec2248a93e4042deab93b2f25a4a18732524c50b44cc7))
(k 9 30 0x8990b10b2de9d88a8449822941dd510aa27a50d590b72763c82ad0b1bc44ca19764e5570aba2a9b81ad3314aaf89b8b0a76a38a70a70d62d44ecab11653ca39371062cccf0a32d68090f0ad1562dc0c6519764ec758830a351c4ecb326660c42ccf47c0854cc1e4a317613b2252d42c42d7716620c50cbf9254a4af90f12d51c18ca719e548b191327c4542050b13e2646086915633c42c9509529cbd13b29a584ac9692c61bcab9832ee4cc2cd0f28e7a8558c494b24c1264fa2649c4385e4979592aa5b4599831322aca8a5a49c5555f28e2d5290932529e84991316e5e81dc5e93e50c9492743c44d571294ec25a498a31664ec9e95528e2aca8a3e1362a2af84c95651c2aca2a762c2348791472766853d45417a4f89314a4b49d8ab1362dc5499e2b21a43996d27a2444c98911f49ca1860a7616e28d2940414a968a8aae6244f501143564948498a328e4ec89a3e12d5649393b16a1ac5285b95928e4cc9d9521564f49387314a4ccad0bb304c48995cc28c558b72c25ea1612f2ea3053b10114f33d5709da02a1833d0f1564bcf50f546c50c8da5a2be8a85d92913e1229d8b513b4540a89793b2246e4a90c4a76c08691012ac4549799e26e968af92d46c7a93625e2a489a3e2eca188312e1945295218425e8f8fe1ea8d84491f1b4554791022ee10e5d92a1d4598448a91564b4cf1594cc14a678b61122acc10872364984cca52368082950f28616cac85f0b24a43493318246cb509323e16ca8933236568225732361b43a9810f65049b94f05b2deab93b0694a446cf526c312609751468a96e0872dc8d91513227cbd0c716e2a49e8871795f43796b25213355c932b22aa2aa5b93d2e66648995929a4a47715127a8f8ab8c716e534b59594b50b5c4d1)))))
(br 128
(br 138
(k 9 28 0xa483495909f4f4429912ea4d8a30e64cc2d64da760ee8f84c89f0cf55d591493dc9b3225d4b384d8e613ec782dd4919e27d3d07715722c8714627c7ba9233c308710ea2cc5a8b10e663c5683a1491f459042a925f4519472442ec5984293e324568da0f713eac84290e28cc896720410ea38cf2e2292af8ab2ceb9827d6b16b13d2cd4913122c448a4a86324ab8ab96970d3b0b147d2b04f8b515a5e49989113622ca19574ec2764c84ecf726e49cab833c792cd4909947c21d7909f3247715615722c9d8911a53515323e8983488b18a2b4598b50e64dc9985192219c8d8c10abaa6264939371461cc598ad13e4cca1a7a23e6785a8fa2ae8998e0590b12ccaba9244cc4848af22b4162a4ad21664584d9922648f88910e4982d8ab0c9058855922348488ee3254915a9e82253d1343249911b146d48a2b220ee4ed671432560ad28caf94f13e59c2b8b728e1cca98cf4ec87077136bc85baea0c130e9da2606904d9623b89952428d4537244c308912ea644608fa24ecc89d8c914610e5897b3325d4664baa264cc226b98ce1762dca29330fa1e4c113d46c9307914926a4397d322514a09793125d44ed131351562dcba8690e62189d9220c444c671828f9a218e5d4ab91b0f222c609ae0339821a25a86d1ee5588d99e1f42c51313d27c2d4d71352f2344ad04899ea0859ca7a7a19c51cc12be154c71473246289eaae2cc51817d471824f42c4a39ae31cb395715619c48a660924cc0929a8c127c55951236bb844d3d0f727c59957236b582d459a6a19ebf96b182314c48a309951c6488947c33c5a96929234c3187716961c0ea22c2fa8e4d9672ae19e4b8a39a25442acc904da7a6384f98a0ab26cb314713651a563125b453d4927a292609692821566887baa218d2d4bf9a616267826d570fa598244b49332ae5898a18a4f5674ed03)
(br 96
(k 9 35 0x2ea544b194510a55c9d96929246c9388b0ab4346290b0f61dc0125598e126a58f71a61125d9130f2254254479624882ac448a494e2545a50d10331c91252324418869262666893e13b27c4997125240c6489709d92234c5d8a72c4550b51a22143b8c517631c5390b24e3dc3c8951622f8498639564bc3b8d32762ec589031a2348b316e157236598a492f4ac49c8b0931666885882dd332cd1f0b731c1663454918e47cab05992634c638ee1732cc95a7603196e538ab3dc5a44b8471161243688f1221542655116a2242ccd318e818fa2160b53dc588c92969d91316646c4998110b06d2763b83690a0b35cc4193b29650d2f0893dc6482cc5ba4e46c950a393e2dc5b0d11814dca292624e42c68916a4842d2b2769984cc9315f27c5591b05b9ee28693a9229a4cc9894b2fa5d4af8b495655c28899192124c694324e978ab8f744c49d294344f44ad4911b60c60477322292869752b244c5cd4b11627d53054cb59892ae57c398b34f54929642c29d330b644cc7042847836a8e7b84492e24cab29644c3c8c9133092324488ce2541a4c50ee2664f41b58d07a5d4b106f126ab8ac8a1a9217c448972d40ba5598e22d0326c09b2c4b58b4a76818a726244c9496726e2066287f143524a8837a5e42c26cb711625e8d88198e49c42d450932ecd7)
(br 90
(k 9 26 0x2ee3ba4e4aca388d9354bc52d31524bc89792626aac82244fab2144ca8ab12226533027c79112a497912654cb8a762668f89989d92f27c959ee0cf40c528812e28d9350baa493b049a92c38a313e13e69833b525e440d8104f935244438a51366a4388819350beac8b73dc205b10939a2a886108906893549c4185912e66467963040a06684f70f746c2c6818b72254912427c9d83dc7f2ee13e1ccd308f50c57c678c758c5184f9ae07a46c528930e26049b40c9908da2659a8a2c4028c7d1e44d967344868d7256245330b3214126689121974d4a58cf2a659ca893e049922868ee2ae63849b1200e9ee26c3c835d3517c368852642a83103ca5e5dc4bd9309307527c55a6647c9aab226a0ea50c55a6657d790790c997d28e9a8b31ae4c8551812c44d4310cc50c899590be0c2959a625e2acbcace8184c96711f1643ca4e2f21b924cb5a0651c9888190a0c4cea36ba82dd1b12f12f46c810c7256ab84d9ee18e99886b020771e4b88cf1272249e9335cc588ab03c8b12e25149f1332acc496312f46c0f24d8892d69586999e1a640a06137244588ad1120f240c9b2a21371e4d32164c4930448a4962819512ae42cc49274ec24c3c966b48214448ad28e24d4513b344c090d0f22c529)
(k 8 24 0x8d96b18e2ac8693534a24e4bc99127344315590ab08d92a5d9122ae6787b95a14a18e1324a94349c2b2959225c4bc9762dc6394312957c2564898a34c4bc9905ba5e50c812161225dcafa4e0c749cbc8cf4d54912f12b19e2ac6392264cbf8832a650c9f0870ee51ccc8cf34450c3dc911842445d4c72e24a4678d129a4bd1f5142924bd271ee264628f213e1364085d0e244cb30a88b725e8fa660d22cc3dc614a890a1b4678b33126b494a56344568794ec344568b72d24d45992612aa88991121644b9430912924ac4c98e124b8a8a13e628488c24d469881087344214a311b6042a81467b91b2be23c314cf2443893d19227aa189b0aa204688b3112528449431b42acad0f2818b1))))
(br 104
(br 156
(br 138
(k 9 30 0x2864b44c85591201756b0c751cc786f24623d8911654c28a060e44c8c94f45c93b0f216c3b89e93e23e5d82e2449564d4a187d15a27c919470b50e4a092913210e6493b24c4b420d3513610e2d43c8bb26a1f44c8b91fc9199e0ad1e4b313b09b4f4b70b710e48c0fa5b8a633c2dc9f0ea29e2dcad11e26424c24c530ee116c393615710e4ec4c926a182989f3bc03124c8f8731323e8970ea1e84c89f1360884983ea361324f8b721e2e4439330ea47c7f02762b8fa2649309211c2a8b90ea21cab02e91218cc79712d616c5c89912612e50c8f90f1b42a2558fa062af84b91b25a43cc386315c1663f89b1cc2cd3b0afa8623c4b86b0e643c4d93b22c4b4b50f248c11ea193b16a2642e92333c3ba0658866c871622e49e8b515a24435a8e24c479570ae559b91350473bcb79b92e263cc18b347c166a392e31c12677a6e18e57c631363465b845ac616c4a47702d45ca06a39571224d44c9b90b74b49b8632525c42d87743c9980f681936286558b896e16e499452629d851d2d16e524558c726e4f84c831b06919460baaa62242ec45b2e2eaa0a5a614182b3a760b1136b6ae217155d890b75ecb98968992e24ccd987d0a661ca28c390f4ec63a6a0a32dd1f14319e819231233bd13)
(br 129
(k 8 31 0xeb51cb18971822c451b0a58cb89af29e2e4c7af61d43987b14729aa88630770b52241e44c95a1d4488548ab3242a28f97220c60a5e0fe306a38c162428ea893d52c3bd1305191312a9789729eb682c58525e8791b0b528e0a92ac934cc29e21d4750c2ac55c5587714351c3991b2c463abe0a924c4c854956544b305887530aa38b90f257c458a8946244608648ce1dc639360ba9412361b85111624c9689118231cab54c2a261c2924d8eb51c55d432c4898c74ec2c451d1f18e9181542e4872a4588f50fa1cca189e91611e568ac84a98e154ab0c71225285296a18e9183c92616aa68498a92cccf)
(k 9 40 0x1625a9264d86f1061449188b11216a678971562ce3a8c912a2642dcc70771342d4490aa1845246d079246a38ad28a17324ca90548b1524a50931cc524eb1720bb24ca392214924cc11532de4dc978a506d51c2d4eb18e9681fd3d2be156145472467a85cd2f19f33c9393716c126af94726e4c42d94d18e33c779534cc4f44f46b1712c52903d44996e4dca29832a4a1894aa629e4d850c56a5296849aae0795c53b24616a5ecbe97528a60c4891f13d55c6793b4bc55c679375bc2d67a93b5b44bcab937276998a187a84dd434b4a69854a435894976286589a50b8a76b68519375aca288da5e252bd89ba666042f667ae655c1461ecb706096e5f47594d6249da3eb3826d3314d47c3d94130258c4bd570ea244459431334ecb785baa648c2d4c709f1fcef0c3867ac65d4b08c737aa792328a50ca59534d5130a889f16e3b95f16d4a49394304d25254d2d0bb4d4a39330a926628e55d352a26bc21d6b1822d65453b08749c59d3d47c2a4a893d16654c2ed472662649d92f04f9722945b8b333c57c5994726620c4b87b1324ecc13d428c6394315a1cc4588311e2644893d2be30aa385893e13e3f9de0cf5c4369472661de8f8c14c50f1370a90792be54c2d4b74cc2945499e22c59d1b14b25e25ea39821829b8acb02266a89264a50d)))
(br 168
(br 138
(k 9 27 0xca3bc859271161fccc86f2460e4a08c71829e84f49f2e2184a99490aa174859470c72462ecd99271892f4a38b50ca0c4ab244890fa2825c84f90207a27a5a8c11022465d8b91e41751264b94121cb70791494eca08ab2ea2926087d2064b45c88126c25a5a8968c2948b309111b13640c9d92325a2e4bf8f26a4949310c224cad07910e4c84f93d09b1265584496e2e4c909305b90e4484389316a33c9d93643c1e4ad0930871fc7114916a4ed290ea07927c1e43f8bb2624992921e5d47d0930fe4c88787f2e42cc5ca060eb40c3288192e27c498751362e44c9561571f44c8491361365c9750553244b5290f408125c568bd2524c4b927a1dc5a8871923ac498c25883b92312b40c2d90b2e24ec4984396e10c154bd0894a4968b30205030ee276438490ca10c479925849487d13e24c5e81dc8917a1c83d2c45680ca1f58310cb396a19219d2253b23e2f45687d2f2ba83585897a2242687f23e25a48d0317607c16cb52e40c71548916a9e824c3f10e25a2685cb0632424e9d88590e2d82987f1791841e8c91dc6d44d4778b7674d99272f460c9e8439de48d031e41361e92728a27c3f8c918e2e455889264a3)
(br 96
(k 7 19 0x9797618e4493327a0ee48a3627a3997503b976ac9572769693b29215c4c8c709a4a4879270931f45ea1605993e5d91b3ac1762686712e5c9524b4d49b93121f4a093124e4ac51d491024ec978953d41663d4b71568f87a9290bb51cab86f2a64ec8f90b16a2644b8c71568383ca1a0b947c5985c95226d03)
(br 90
(k 8 25 0x10b0f28d9365b8a485d19c4086112e276948a90be1cc518ab90e26648821ca941c21c2b9d61521e94524c938ab8a343c524a992f11255cc487313e24e8392315756441ceb27616e8f84f99e1762dc5983d0ca48c3f89b23e24c6791b2a45c4ac94f26a4ec9893d19e14c2a451a1e1123f83d2468583588721633c3c9223b8a592325e2448397214355c7793b15724e4ed330872e44b4cf07f4a449d4912d1262b51f11b0cf21d070894bca289d9d62d84991b4342dc5e4a31291f443ccf11212943c972162ac3ac930875242dc598ab46c0e443c9f244bd)
(br 148
(k 6 18 0x29624c4d89b4b49d877126162879125ec7a8998b919421cad08727c24c58a0e23e41ceb0419332247aab213b43ca308925621c519532b250cb093129247c46d8f4bc4c90d)
(br 84
(k 9 23 0x67a3619e9685895641c8691f0cf43c48c6793325a4bd5713223e32458a7615626c5188b25e1c425cb11060f43c8389661142689940c1366795a05b2545593b0961845985f05b1660948f93b2062e8a316255ca18b712e41c931531464d52d28e4c4a7a164f452c52d0f1328f8ac91f2c622d4520e0baa185c50b52442d3b08787b11655c4f94927650d532c667867a0623e6484484b2f60968189513e5890d08185b08942c97a5a28c128c92f62448692643816c6b176254498cf11f4bc6500e4cf2762d8598ab47c0f41744394b2824c52d2ea524bb0bb4bc33d1b0338ba1ec4188b1362cc51a065142829691f13e40cad2e411ebd88927a514439272462b43b8c712f28e4ed1f0ad2cc28d0f0932ec41c9f0bb4342c51b3ac4f45582ad1b2c418c29a1e4bc43c5d84510e0c69e88327c1e45d84396e518b30879629982c45da3626c4888724c1562a88740c6e4b88b924e2ec598b721e8f823ebca1e2ac8189305f4ccc489b16631c488b94ecf5)
(k 8 28 0x31c2cea393b09933c2ec3d1b556418759cb12a67aa1e0fea58530b114321d2f12a10e264938ef3726a49594929a1169d94b12a28e5d8c726654c919593ac2e47aa360b141c399261660fe518930e6224918ef12a15a63a062362ec46cc713e28c438eb2ae4d855c9b17a4ec3221fd67089286c1949296564a308933c2c49313225426c4c89531c14d2342c28c5c4b92b247c878611031563d43793527a1dc4a94921e6785592e1fc1dc93024e5192347ca292f0de2f43a8cf2e44a9120a32f48b07915440c8589990f2926798e18e33c9b04386b2ce28c8587d12a22cba95626c3b93d03f956999921728d89993e09393e1caea7550f0a61fc2e8810951462f4892562ea9792312755c1dd0b157524a287aa0e1ea5588592614942cc69412864aca395325e4cca68ab28a6488593605d2ac6789317a8d8519722c643ca293312641d1f0ac90724e1cc5c9231024cc7923624cad2ec91))))))
(br 148
(k 9 25 0x23626c16357c77a923593d24e4cc398359d65645288714644c112878ef4ec2d5070249165882dc932d44b90f10b28c4f90e0de5aceb0ab2647a85883496a4d8265130a19125a8bd1433aca69a12825847a86219928d270a1a3649c265070aaa48449de06d1464491329a5c825c8984b96e49ca68c23bcac8550690b22c43290e27c4c89b08716a1132d6cc8872c6b69452823bca68925682655533a644b69412764dca38312c618442ca196d10b16a564ad1473bc5bace12eb0885a922962e89f72428c67c7723e24c4d927216528589131262ec2c444c7b15620c49b2e12f44c9b0ac936278b68d6226a588989794aa188989b28c2da8994129647cb88a507e25ca390e12f5b54911b49c24ea48ad27624c4197926644ca1a1611213e2dd1313b226858930b94bc8d9473bc15431d1b1127a85a8559620ee1a5631ea2ce5c8c741ca90ac84d95a5b83bd5529a584a4a1616e5285196349db112f0da0772eca91662ac4785c93e2c226855932132758730ab2f44b83596a60a5a14604395a2e5674b44c82d8992761d44494112d184b108724c112a494511e24cb889910b28c9897a0c2338664ad192524989411322e4332b39412c4190b73228d858b6230426c999632e2614c497b26e514af8c1051899514bd216266988499de898499131464cc33830ac66c49b8308ab19e42c4792713e26c5183f98d3bcb88994b4a09c9292b080d22a9a5524b693309218460858a5a4c4a094519d2764b4bd0c515)
(br 152
(k 8 30 0x236548bd0d090e554ba9132ae43c9d952152b69431135e4249b915a588250722ae2685a9de23e216a9947087184778bd1b442d2b06d2052d1994f4c485e42165891321e0c4ad372564528b8952969a10fa5c8858ef0b125642ca92642a50d14b5242a4c109715626c568eb10e2644a93b1624f4bc91b1d4564bc91b132524911570a32f45d52d13547c282584b8b32588c48ee19e4985ea7a3322da5c88716a174c48d2182d49494545d44894923e4f4c9)
(br 164
(br 138
(k 9 26 0x10e5a89691f2e422c8110326c2c65a8fa1562a8b88812f458d3b0792641fc59845a865fc5a8c68b907921651c5f1d626e49c334b441cbf8924ec27ca18ef23e57c3b87f21641d6f09688e5ec249770f613eb7822d5f32457c57d276641e56b13b5c59100f48b3621548f8776aca083ca5a40cb898108b3255704b1835fc60c7b1351361fca193e2ec1dc349923221dc91b3217f1665dc4b19112e1e8551921cc5f0e8a766fca09032e2cfac609625c1e94f1768d96206916a2ed5f2e248c678c0a364b42488712e2e22d5630771fc584af9725b8b895f15658c9d85d8b51242a84590b2f41e4992fe11c64af6504a98bd33e47c46c9314355c8183c8e64ec192b194623627cb18ab3ac3ac818733562248d89217627cb50b887a27c938b703d28c26cb5176968af86d0fa28e75b320795b48f89f17a4ec8d8a32e4b110326a26a8f8c71925ec22d0b2ae51451485a762be4ec85a4e2162c29391f276514b510324e3385193243ace03597a47c819451725185189f2243f8cf0a32ec638b506219c8d92203251b11223c438a321633cb095711b1548f9564ec5e845976488b305505a5884ec9f2c60fe5b848aae40c1fca32360f65988d976236648f20b78f217a93ac2325990872653d0b70b72aca085124627c2685b23e4ec818930911cc5989397a264c1)
(k 8 33 0x163152a396b2464d49385882590e51c6799f2a48931a6c44082ec9b11c2c59115606416e4d892112348990b12f42ec5b8ab07928c5497214626428c9b12618851a461561564d8a31cc2241c89531c0ee4d8651561a42249314623c4084d8e60e4224b92d428c5b8cf0ee24c1a4ab1322541894a8592f14314d19e2cea189312aa386791220c33c239763acd88c728a5c4a5a3607a14750ccf1663bc63a0612a1322ad0b3052d12204398d42c0f55729e2163985ca5e41c25e7794a14662cc394b28e938859829687d1032444b4eb47c49c5842699317a3045897310b49c4a86650b2de5d8c9ad6286a98b88a352c14aa98a31663ad1f2464dc4fa5a24eab8939221434b503107276a2859cb146c51cac94b20628e9b9232da5ecc495f2ae2445151f2164eccf6042c624e8da8a3d4438eb16242d3d))
(k 8 24 0x4cc41c8191b15f28e2dc8f889a0654c9d8a34cd7510322c2f56311f059a3e8994353c9197f2d6584ab8ef11347c4f8b327609a5b9522669a833ca92ec938b592714f5e51b05e467d6750ca593551c4f8c724e48c9da0e9685e440c7f2ce0fe8397110731ca28552ae28c50d331de96883a3e24486ade26613e4a8b910347c4ec4489f246899822663a8818bd09121c588b180050326e124458aa664a789313b2064885b8ce47cc90b146c96844c599811b46485e90e0da5193216211223e559350922dc38899324488621326085588997a27628c9126a25a8f8c12e51504548191f11f3ac9392b304398bd132c48ba92a28c5688714a6e4bc89d8819823d4bc93323652c304930ab1d41a83d12a58c5e99914a2b44c922266ac8cf1623253d))))))
(br 100
(br 156
(k 9 34 0x3bd5f2f66e43186d0ee35cc289524c3acb70a269ca9ae64bc9883bd1f44c9494d17507344c8f84594b0ee4cc244f715a9a929051cef25e588f258c3bd510a90ef1462249786d1ae878c22a6a09311369d8ab18929a26a4886b46c21e8f93d1361fc2dcef31c5442c5a5054ae67b98d28a6140da3492a5346393d52459c225493041524bd0f0ef4ec7b9232c6534558c129231d5701229794d2364dc5c88b29e51c244ab5245b83b98244cf72824cc09b2dca48ef224304790791ee21c3f8a32f22944d0c12a45cd910979332245487788b55c2257928244d611131821763c9411730ce1ec4c94d146488c21224bcc515f4c4932528682c42c45c9731325149126e4f84509a174448488da2aca086915155c5446126247c60a2a08722aa387b07f0ad4d42a26b95220c0f23f8a92822942785c916a3895136122454c512f22621a44ca198a3781dcc50d6434929130fe2928a89d9725cc7b28c4ed5301885248b1469da8e6e4268ad2a665c499250ee0c4a18d71e42251512a2a48996228e978154d750457c8792f24a58c338771fc2443bcbf9632962543b96265cb98a52822b4899ee15f24453cb1a8e104138d722a6293e09b2c4c109f0771613dca283dd7328c22c6d57c51d570b145451dbb0d6a8ec29411822a24a99715a5d4ac92f48c0a34557512a0d72c47915124435c6f2a659cab8670a321a7b8831821521623c857c9f11c8a93613e979234cc10e979472a28f848853cf721a184499de0ef13e17cc09152443f8da0aa99832a3e0fe24a4546508aa8822a5445893b1942091b2441949524a22c2697314a9a8208a88ca3382084d2a25cc5895230412a4bc5490d0bea39871de55c318a512621c9b01ac911941b4890eb0be48c319de1221de449ee24a208c115c59cad2ac304224ad31d03)
(br 96
(k 8 24 0x11512750446c24e349625444a84c8a92145449e93e1527598d0b73dc2ac27c914542a47b85493e55ca68b6a491f0236558730eea488111e2444a89f2245393323e43c42d5710b2461fd4909a49c999432ac2d91f0ee2dc479991ae4ac98899454c708944c55c759262820498895444886d21e256a393e4943e88b0ae48c50d331512923b9621ae8992f0713dc8f8c740c55c152499ee43c81855c5595529a43c92927224b69612464bc349754cc859311411850d)
(br 134
(k 5 13 0x2c21c58d504ba8690ab8e2988950c22823b89b94968485959093a924d4389332b262929)
(br 138
(k 8 31 0x569261a458a769a8a9814e46c6915627cc491650c4c8a32d65452b0fe16249a9229226898ab21840c64889b0f221c628590e22e43dc81214116afa82276162a488913227656927093504858ba8892dc428b5aa62764ad071dc292224bb2a2ab824e6ad4933258cba8a4aa22ac4293e6843495759c154bd9512ac8598713e50c20c5527623cac88b14e23634922104215990c24c42ad350b21b42444288b204214870852dc1b4ad13215a8998e1511551f04084d84fb221fcaca92589572ea19cb381d6bfa922acab9160fe0fe4494644c7b83c88924c26c7709595627c4c91310a20444906122226458852ce3889aa3e26a2e52309b1351dc8d8b90e222ca288535c21c22c22c7f23e265352b427c27c276ca8aa5898a1466393340c1442dc770638a20c527cb14ec3087112650529)
(br 84
(k 9 34 0xa34c53b0f707b3dc912a6134359671061e4a192905b21c49aa21a46b811e4d4d287f24e31c538815446292229e4d86942c1744d90715467c2456914e2ac288b71ae31d1b08211b18e4ec6baa24a5311791b4236694912464a4a189b1460da938550b606d41c872c446ca5049aa275a922968987b8a48552164992f1312ac349bd09ba923685b16721428c5b88749c9daae1510f713e52d6127a55c9292f4ecb9a662ae30a31c4f53525e9d97b2ce5650f0978872763acc696f252a4848d571d64bcac9615444990f22618438a8a156514a99a730652c9486914a4cc87a3e1260bfa8e6b49b18a18a7b92510650c9795927c12329e6289b24a4d45552b25e2055128a5181ea3e1ee2c413e5887f0be564230b13ac0f4932ac28ec094a31d0312b10b4d4bd8eb2e6ba8428a1aa228c6392b31a58ca58eb15f2a250cca85d34e53cbd8b70aa22c638ef55c93929035d4935653c5b8ab2ae28cbc96f116545691434ad3b28a13b2f654c95ad231d330559ee04da4a589812aaa88eb09f0e4308a898d20c3dca30ab1463f89288348c5e4a89554cc5694518e8184acf71d64cc2c50347d41)
(k 9 38 0x46c898a30a309b2ad031764f41ee46c51aa240c51103282638a510b0c2b0840ab20613bc6391f28643c8593d2b2c282064ec8926650c9a95623c898c514626c3b8bb0bb31c44d5914e43c3150b07b9562ec458a70c71744a89914627d3d09a8154d2a6ab585d32a21cc096225492a925540bd4510250d0311e2063b87b94e2369e9270ab4cc40c5b14920623c3896120e4cc851351de26c478790b64f493877102ab88188396b2acb989b28a49c979330f24f447a761265d810e4297627cc707b8b14d49e94b266264498ef1764bca687710229c93a3e13651841cab23e1e4408b111616c4994342c31c4ed3509346d311570a72c50f0819a5276a488120e214c503dc588c51166354926a818a70ab46c4793321e42c42d311765caa227a04486f29225e279ee2eca195623e6388b0b6a88771020559ee3bc9396718e3ac99aa21dc9f1361ee5188194a15646ca70a292a2e4458c742c40c6114131429240c5529a4ecaa865172254b112f18a4f4a694b55c10740d510a2a067b8c714e4f4858a1a4e176ab86530a5a4de8a5266b08d08a288917626c5296913229c9e8c530a5254134aac82250321627c4c93b1b44bd312ea9592221e46d29))))))
(br 96
(br 148
(k 9 28 0x4b4a584b54724e0a951c51ceb2962dc4594f24e1623ad630b150c2acc746c3dc1b49b26250d0b0eb24e4f8588f713e8aa920ee6988da6616b25ea492d0ee27c699331cc11550d0b0ee2aa9789394716e4f93335c53d1305ba9244c44c3dd495aca38eb1a64bd3b085a964bcb90b11260692c5152664ec8791327a59885855a0e8f829e54a924e49994326e27cb093b17b454ac8c70c742c2dc989592d68980f2448b115958424d130ee3e92d13e28665ca7844a16564898a7ac227cd710f2a246c55899166112539433acbd0a90f21a687a0e0c09d6584bd0ba26c9c8b30bda36a486b89b2d663c9ca264c53d03e8bd43d1f01f45389927a5e8d746c838a49132661b498a1614e1dc691061fc8f8d31727baa60a88772d51530a59c8d88b1521a6a283e8792f49e94b0bd4bc52c6d11b31c2dc54a1623699851d453ac0fa8d8d717226c2f50b2665656923e9583dcbd14e1a43dd3363c549492dcb58998e62ac5c89b12b3ac83849a6e50c545630eb09f4aca785b8fa1ee9b9631562e43f8c513650c83a8e07d2f46f08943c43c7725e1b40eb0e22a44f90f0bec78552921a4bd21441c5d2261534cc2a44f90b3122cc63abe2867593129258cb585d0de29244d371360971e498a1e2ac83b0226634c4789b1662acc18990de51c97a4e4e50d)
(br 152
(k 7 21 0x1ea7b9471754ac932463d4588b757c4989946c758a3a5a1ee55957276276baaa22e655cba8aba564e4da9712361a49d8f54cc5255910b10b2c47523e3221ae3dc59a566249c8b918e8a854d152169e813286a965649e83ea2a22a5654910b4b452ceb2f44342a5511393d4544eb13e4ecab94723e5d52f09543c26c8693b12a48c9797318e2f48f90b2663dd13)
(br 133
(k 0 0 0x0)
(br 156
(k 9 32 0x49a7a27a978d31ae53d5309351c3d96b28624a126b98588b351c919c13227243dda12a25343e8eb1514bda50a915426c8b0b16345454b0b324a2643fa7a07a1b4950a91811dd451222d5490ab1ea63a361622549f0f7027d2f16ea48ee0632a67b88dabe5ec2654718a3aca1848a1e10f51d4d0d7292c08b514b29e604a09432e2545571810f757d3708d9ee50c5995649a1a1262cd1302e6979a12e2504545533021bd29a5b4c093625eb094f57c3dc549568691b0ea4f47a92644c589234cc52429a59a8e55c5a8c72e25844f8898b12e287a5a2a29d8226b0aa62f665c638d3286c29730f26641563f85b0e648ca28b506931c96943276a48f745431c5c94d25e43d1f0b106d51c1252c4790e622c488a388e20cc386712e1dc25d150632548993e04b9265496d1224550f03b962ab86b96a2e40972c4a92ac04b84726d4723643c899621842b96b0d724c7b0970671ea46c898b92a4b585713e598a8826d3324d2f0ab31c08ea38630ce4ec2449734c4cc699471d415f2a2558670721e4224b90b655c2f87726c6b82ac4c89526c9d8b92264f8b689d9412da3d42f82eaa299826cab55c4a91b2262e426d891a6549ee1ae26497899a8e22c4a8b318e9181b4f512a1cc4887d1722d43b85496631d1f13b14711324d572be1bc27a44c399269995313318c35c3996b12a1d49f1334bc24c6ba1e06751c9d9533ac15c3787712a4884f8abad6564b91471ae91827c4195248cc731503)
(k 9 34 0x1472768187f24e13e5d94918a22a2ae2798e5c48fa2a2f4cc9752a2558a90e63d440ceb1ae448992d211f13e35d0305ea068a9263140ba8a94e1125d84d96613e2ec628a7254156939334ad3d04ed0324c628bb2561ed4b1152be34c8f8c53325d4a88992d22a4a584aa66514968eb17a4ac598bb54c5b85d83ac4887f29e34c5985d1126248aa7a1363b8c52bea484da5a0b9a7a4b45e952499332068d893895836a928d895a5a28eac8c50a947c2444b51b1d61fcabaa212226439a2a25699852c96a8e4ec41ca381546f0e2558610e6264664750ae1dc4a84c95735d3d1472ce1d4b48630e66a49e9532760e22ba661361dc4b8d71ec8f855c54c8394f1691749b23e11e759250ee548730eb2f43a8910a9254c8844932a88a88a928e6983aca948d0309b1523ac5393724e2dc9195313d46cb32c417a06b2a431a965344ca6646c286a5a062ac919913125250d0455575644a97129646ca29252764dc31469a3e246c48bb11b23e549690d718e9984fa1a8988185ba2a10a869721262449185f0e616ca8895a362dc8f855836a3634c5b85f2f426e52cab8498b74cc9b0999266b89ba0e1dc2a4bd2568684892b5644acf51512e42a24faea1514ac698c516e26c5c957276a286989f44c245150910ab89f2f653c278910da5dcab0a9144a699709f18c4ec9909d9562c2cb925236af93613e4ed130a908527c3d91b2ae6b8388449525e8544ab09f2764492505d204308750ae35c69972236545150890932a52340cf7)))))
(br 92
(br 148
(k 9 29 0x6945420e5498d08d8a726652c6d1525c48990b28622456859a82a9859aa29698514114f0a95a4b09594b48582ac7121631498a2a12e1c858a1e0f24554912d266564878a354414e2cca494b32246c9787954ca0899952544878a321420e42cb109c282a7a3653492949286a993724e1ee9989f2b24bc8990f149544988a32dcbd026549544b489f22a5a84548996641c5684bd5322643c588a32f45a5670ba22aa3a7620e28244c568a321e96a3e02e2548c529e388cea822368994908541d530a4aa28a836ab25e8a31361445a8a0966a28d293b4e42cc5e8b13d46145884545b8b326eb49592aa3697b18d5245492f1465c4a085493b17a2768aaa217aa58839ea1ea9985e9155142ad1f4ac4cc878bf838a898a32dc878410194612a4a55843dcb4a824dcac844a5e9692705052d256614ce952a287b87ba828d844d410f2534d698513b4e4bd9a1144152b8a3e51c5b4b10519410309467b959236166588d32f42c9450a21c4b69ad2728a81fc79146214a290b5242c497a6216e3dc2dcab0f627ca3899a162164b4a389f24e4c4979464e458828c61256654b687f2622c487a2a2169d85eab221e8faa27785184cc613dc9b95926244c979a930a41c9390f0a226c369912e24e50d)
(br 134
(k 6 18 0x691575448787527298971352614144890911e4959910a5aa24acb504d2be51d393dc8d87514e2ec6295116e4dc9192b292a08ac91325e5e907)
(br 152
(k 9 32 0x1152b222a4cd0b2ea0b12a265c538d73dca194d362684b597b2c653c8f9332be46c25a7b96f2be4ecab91f1621625e835aa493b2861ac6d23e3185ea661ee4885b9461ee1b8a38ab216544be96b19e16c9989123e28cbb454a592f4ac1162c42f6322b491b26e55c479625e83108b1243fa2a4bca5a6a13516e28c998852f5130ba8e622c5187f13e48c9a95326e564aa84d17a47c6d2ae5891314752c188bb045a2a67854cb154446c5d034a5652ca8a664bcb313b015ab588f2c51514e5e9132962ec3f92f0925850f159256525710b313544c7b96a12d11b19e2d4458ab0a2a89595244b53b11b2f45451f2f644cb895710b4cc544b321e2769a952236236a4a7209f44c454f72362c4979510f751c15d4914e29e8785894914e2d4cb8aca5a44c7ba161ee1a689a7626654c8985ba364bcab889a760fe589361ee26a146a385a8368c6a487b90a8a85eabe2445485ba362a29987baae1ee9d92f4ac28c7b8b747cef)
(k 9 27 0x5245255109f2a22643a889059b225c4a18da2d4b0a5a058a9e9aa761353d49109da6a898f704b8da5242d87928a2d4898a313e54448a2a0972cc4c8ab29a292b89c13623d4455511128f82268aa6a47c44a822d6584898458911a629ca387b28647d3b1474549192f11f24655891a3657c1ee4b4afa2a28c8fa927789a89688a9166c49991f0993dc5b5ad027146af9710871ee48c6b8224d727628e4384b0e62cc4b93e33c21c8f1e413e3c9150c62ac9b08b0c66996209a1748f95212e4944d91f1a62cca50449521d436882047c4d53c9291308927c2c94308933c5e5512a4568111320a28a8268ea0da1e8969620847aa8224609733c8b136628a0a8e1cc9987b2262cd4f1a61f43a8a316250c92836a3e31450c2865586321c23ccf3063dc998b38c54ec2251f13b44d15023ccf2c43d8f20f62824b5355c44cc6783d956528558cf0a91b4628ba15a5c43d98d2da59c4487507b2a44c8ab2864955111f1513dd2318447c5694f09183fad619cab1161e448ca308b50c12caf98a28e4794f23ea495909f0ba2ae0a9232669a8a493533c0940da4f83dc5d18cb128a2468a85895112c48ca291215a4c83687d1123d8318f733c28cc50c40c43697910619c458c51510daa486115a5481ee259520c6679ea07a2be51c9f14617c339410f622c3a8f526c2a44d88734c910a91224cc8f9492d503))))
(br 134
(k 7 25 0xa20710aa9992f08249c4596b0b621cacb3a31cd721e1ae9884ac5a5330ee5dcb5aa26e4559ab14643cb19d65e8b51511ee41c1c52719e1fc8592f14b24c8793363c0f72f45b93121650487aa24dc8385d146564c2b0233a3482893644c52939)
(br 129
(k 0 0 0x0)
(br 88
(br 148
(k 9 34 0xafb1e498cf27649c63d0b18f2a24cca5836a3658c398c50fa22d6914354432e499a92f2644a690726ed288aa9236629d3b1a6a98a88a49332868a8a319e0da97b3205449754cda86b2a4a18d36345a43ac7b90f22a498d30e25a88584e49cbd0a8861553454bd24eac8a49692664ec4d93124e52c2f4838612d21f45194b24e4cc8aaa243d47044d532864f4a69590934cc5a50f13152c525512f49385e93b083aa21ae8a92644c8d93324e17aac87f63c1bcb495133c54c34c4d87f41ca586996946c87a8e0839263acc893163c2b94135222c9990f0e21f4ac88390b1a646d152d24f45684ec0824ea4862ac65c49995121e34c34d691525e91327c26c8d8ba1ae5b8a511b14725e499511a64ec379332b223c9b96110b28649c628d32a21749796b0d210e54c8596a3aa42c9b18f236a3873146a485e91610e87849a2629251c2f4d721e4f85855327628ceb0b52165288795a02ab1a28d492c22b475a2a2825ba5a292026d3728ea9a2a9681656914f44c6287d2be3acc08a717a4f51b16728c306a491325ebd85e84d8da1846997b2be29454a6611b4b54b0ab49c4b50f16d22a59c5e92714a51d3b14f2362b5512cc41c2a650c559528d8b32b20772d257cac94727c1f90b13b22c5589d89d8e21d6a198d21634cbd4542d646c548ee5b851c8d8772621857b2d22869d8b509b34c22cf70bd42c1e4b6b322a469075a8e9994b14a9583dd07075a0e4bc568a34b43e90f47c14b5852d2a29c8a885587909346c9788a93e10e518859ee22aa3885a7622a699132f445939087a725b87d14a26c22c5291b1a65987f0518b79260f25e855a361fd151664ec93826d1534c52a921131d69c90b47cef046d6926649c5298d25a2369585b96628c8995233cf5)
(k 9 27 0x44c2cc9aa1e54c7b91b11b3d43dc6787a47c23cbd11b5d4a90ba93b0928784d95223e898991ee28e42d350eb54c24cc7a365a85490b4b45e45991b3dc5e9553021544596b2c648c969772864dc9d849896a16a58b7a9e564a91ea2e6a38eb2ae47d49029e8dade9693327a6a4b58ef12257ca48bd13e48c2d52f2b23222b2ba84c9ee2d45687d2f62454727617a8f8eb2ae95822cbd34a4b44a91b0c223651c091154978d70e22650f1a617a8d8cf1ee2ad3507717429c96a5623643cb489930225a47d2b25446c7a9365493914708143c758491562dc9589511626c7b87d1a64d44c91b3bc52ca79430a949419e7b8d717a8d87d272254759575243d4b354417608b2dcb31deb489115633ca88599320695a44b448ab20d22b43e8a30b234c612a21131844887a11610e6993d1de5443088e5e815a2c9130fa0e45b80113625c3bb3201b2f44590b2a21fc911542643496a1763bc4912d2e633c9d91f4e40fa4c8a99134b47b8488aa2a69d8968924e44d4931762dc2d4ef1024f826cb513e2f42f5731570924d52b0f7072d684fada0aaa895911b19e2f49105b8da599390b52b22f49952515))
(k 9 30 0x89a8228e21644c4bd1b2b2282c08b51131eeb8a361542f86931a564c090f26e25ca39b54b441d8f085a5a1549789690e25a9993d2b251d612f55316125a528969362369c89691b1441414b45388527a51d532cc4b43891b3d40a790ece8931465b43885ea4ab38f725e55454d0f27641d51017aa89123dc9e8bd88231ca28a8a82282428b30892d463c5946c998a52c242c9da5603697a8d8bb0fe4cc5a98118e174758a327a5645990f226988a88892f44bc7146cb093d2760871c50b1391a41c4f708728c4f84381c43d93926657cbd9692dd6144c4284f91e04990e4cc4f8972dc21c8b1465688784497a538389a61fc5846b98a2162565b94a1262266b87b30623c3f8c504127c558a71a628c46d3d28ea0820c518a714a3098e12d294544c71444bc9e8f74c45444bd1b2664e4519133ac4b49b0a52ccef05e95a226cb8b318e1dea098527a41c50477a4e17a7b9311ea4e47592b47c2f416aa8863c3f91f1ea63437883544f711649c5283dd0b52c511662dc29e8da62514758989461715452f27a56549)))))))))))
(br 133
(br 120
(br 132
(br 104
(k 8 24 0x12b13b15624c9593f11a47c5da522524ad311552744ecab95a5b431d230ab2f45a4aba5e1566085ba262a2ba8564978488a518e6352327e2754905da5e498b08ee43c24d4b28611f31d3b157286a68a793b44d292ce66c8087b2c65d4c494d2fe5ccb096d2ae54ca394314348cb7149276aa847ca315a294949651365a48793b16524c21cbd12b2ac608c74c55d0aaa929381cc5e94631c5b94d09a4a40e24389b10224c2dc4089a6845e92b2e21844a95a21413c21cc70ca55c9586307f33c1c87b156214499232a458c5d9822562ec6904d2744ac2acad2942565197311f54ca194d0c748c9d92751d2d08718e49cad96329e4fc958790ad2ec4785d9465943487d29224e1222ec870f6184258550ce17c56c7d16e1a43a8932f44ac851122924e8cf1491124acab0ab30515)
(br 99
(k 8 23 0x23e514a30a343c8a9772de57c25651a4e14928d3107314c28a5190f0aaa565745284b1029d851a624394d17151c4ac2dd1f54c14a264732aa2dd730a292d5d49894d50c57c631454a4256152a29153a2a397d3465954929a50c51db307725a2e8a69491e5750a1aeabb839abe2b45942309649ca9a464fc2a64fd1f29226cb088f862a5a202a4a5628eb288faa250c4ac3a8634ec8788fa5224618caf95537a1cca192931e0f251d5314959455d7b1434fc4d14927e938a4a9a13f2763052b2b652462a2aac84581cc8b14947c5e87d1324389706310e4d8398d629c5b821c95a8a1e44c88107256c378b72be4a4a68a2a1e49ca310f0bb1cc9559c1532b4a297d2ca18a52a7e2b25f4529454ec4fd5512227e918a315b27e8f82f53f2ca93898a024a513)
(k 9 33 0x2be28a538752e22be2621eea48752be14547cb3aba292ac8570634b42ce96b124a88793a5d853aae4ec4eccf10a28e2ae53c3b84b4c52e6a286b13a29c1eea495733d2b2965942ec9194b4fc2ae5cca1a5697891a6224c4fc87096194bb13a2243588f12e1ec4993114e60c67a3e12b25a4bcc997328619c524932ca1467b97648c988be12b28d3b04b8bb14a9585da5e256174692f2594989a610e4acab05392b21c4e8390ca34cc1943246a88438b0a5a4ecb70c549c24c96a262768795228a146959132b64c43b89313652ca1854a76554559812da5945ba524544c89595723e136a2897aea1524083dc6924e43d650ba5b44fd2d16e54c8a8730fa52c8989530413628a2a4515710ea28a968ab0929588b2ec4998122a55c9d95a53450c061204870722ac918c14ac348b398a1472c691aca4c4a587915129a264ca9711235e448d6514551c628794bc4c51324e1d42b44fd6b29a1d4b492b1461e5290830a310248d2b1292f21e45495a123584988ea0695144397618aa4a5a1022ac4c8f729644c93849a5228c2a240a921e47d0a714624c5b94f2f21e4a394b2ca56c9391f262878684408952e221c5c45d09633d2b2924fc8989f92b13233d231451495e53124e1d4910409230b2654c8848afa14e34a560f74ad4916e56c2ad270b3a56968a39432ca4b5750a7304244518f225628d2912944c4ad3145424452c488fa28e238499a619c2b85490e0fa4549892d25260c7b9232ac2ec4b14718a15c8a8750fa3482c8a91261046988b2ce52c899821464a84599e11a2544389329c0a71dcb09512a4b70bb15228c4a8ab2620e491848d1524453848926568538a328a0fa4acd6a92072544da9a128a53c8a9654c44b4950912a481574bd)))
(br 137
(k 9 29 0xa30fe4398f2c65ac1dd230be2d64183b8c53bd2912919c1465e93b0ce3bc7d2c25a44a80f25d95a2d48a95518a30447ab22b29f8568b12aa54c4a93f0aa448990d21de528aa8ad05e92921ca78279a23269e9230de0e4329332ec17652aae54813f2b296952534bb26615a8a89913325a948ab96a2c4778a110a3149d93616a2f46884991f2664b451a523a85d93129a4885da0249c1125d8969de4ec5889d0b51de0bb56445936568508ef17c564950aba5a5485192d22a49cb097a25a2a49992f24e1de4bc9391f10a30444a5266cb4a8a15225e5e9270eaaa82fe58d29266bb94525e49d310a90a90b52ae5d93b2e2176369330fe688ef162274690850d12a622ca28811622549889d0f61fd2d276106aa8bb2948096e13f1575541d455c2a53f2bab29810aa5c4449a12b46d56b0a91a45645d96b18a52850a62136b7a5a2e24c53b0989593061acb595721c3e8992768f8549220995649886934e514bd8b51122454d0aca5a55d3d18d0e628d232d20d60723a84397694831e564448d10fe56a5a9385d88925248cb798d2d24c49e95709928c93a2a27e49c8f929404c7063ca94fc5b87d20228cd3)
(br 147
(k 8 30 0x6388b0f2254548c525a146568b108093129a4b4a31565b84ac318c12c24a52d0ad344b4837a026145b855c9784b4f428cd114a624a695525a2054912b252998519521564b412d492964bc5b9294c42025589907728c5094d0a34a4ab92d4d49b0a71622d431c6318a3453f0b713331d1517a18e22d7326a5f4b588914a234628791322743b88116a29c204bd0a712c2f46708b1322d4ad0ad1293146899325e2243f89d16a8788f1cc31c9b28e2dc31c2c52b0b718a808989522d4404d11015444e8f71494b4344ad0c71d4a30ab1a22f46296b15223c5a89b28e9f90e48c26a5b8752021e49e93f0fa4544c92903a946254bd11e304d313112a2624787f0a629456877102344ac89b13a1e44490113d04490e56c4a8990bab19152464cc3c98e17a264ab91f0c2404448a513a2ac569460839565e96212329c5e98a0a32f4a910134c91)
(k 9 33 0x12909598e0a35fc16cad27e524ae8774a47b8cf162ac844afa1569a895a022524985692a15a548498ad3bc55ca28bb112664a48ab9623445a96929e28a87863826a87afe146a5a761a45889317f2a43b863a0e2d6274ef29a28a3bc688b14b4514f74a44ac5d8b120234487a661454b45692a5284192b0ad1266bca294929a1cc9e8559de34d3b17643cb995728e2544f5011022569aa5e0a905490e20c978a11329695d1493bc4a53515a10e409475142da9da1e129514688795e48082652d25428a94a9e14658a3e25618e528bb1263bc688a91152c49117a1169e8bb2a624c5a93335a6556923e144c494b146204d097929a2b429c22cc715623e5d94926628d5905151f26628687a7a548878674bc16a4389525e50cb493317a27a8a8ad08fa7a54a7e2922549d04f4a92925e9a617a19c638a314e27499068a2a3bcf708090a4ec1ac1ad4906929c9486f1321d52b0c7554404958b625e204770f7102508809460812a4ad14b33c152bb84a4a922a304f7266534bb0ad182514488771326a49d93327a204979012aa3bc4a8a724c9b0a59a231c978ef2dc2a45b9591553bd2d0a90d321c25d2b14229c5688b0b1a5234c1c9332dc4acef0bb2020e4ba8a7266638690b293b12628c958831222ac5694b47c515012542d45185192a4c8285292767b821c4ca3e254998f70c29694a9889982f9461222d4a18bb3442587317a4ac978b18b712b2eca38ad1222529892f1322d46087ba7e2b260c2598e2f5451634f418a18ab192920ea29b53422749e97f4d42454f0a51f43c8b122a54523))))
(br 128
(br 134
(k 7 17 0x9f82849b1562dc26c5092f2d25aa4e44c44d4d26a12712c409132e63b88994a1764a49313316a1dcd7256077182575492a622c4994314a5349593f55c2ad2756d4919e54ca19471565a9331825f4448d72e253449aa224e35d65)
(br 104
(k 7 19 0x4d8ae8414f5272d43e95309b4aca389784d9829d893aaa2520c94f5272744fd1f064aba20c99a6a16a4d44c851a7647c911135340ab26c0c62ada72d44c95f2aa5a416ebfa5293a9207726a4ec6494915693aa225224421d3513230499a1e24e4ec9a94a095a9259cbb16e294ab8ad2762ba6497d0959272d258436a9252cabaca16e608aaaa2252a697525e44d09)
(k 9 28 0x7749c6486914a574bc93f0c25944c87927608709d9924a8cf0f20772ea4a9970f25b84c89a848b12664f42dc60d3513242427a459574ec1dc849452b26496549c4244ec693041dd2929a13a304a2881091644848a4a5e63c3044d0815949ea620c126c3c85b85393a1121065b8c12ae4ed0915d624950a34a44394d0ab1824885149889113a8485ba5e59c4c9024284a85b90e50814e2ec9109da125349885d112459650b72149489908532428c9d142a294a958930a492f3260b728e525455c4a893f192624bf96b262848a2a761e4a6898a4e24e275351622122ecc12aa24d1f048a4e6b899a262d42b21b5750ae9812d2544aa89ea8a16a9a95f49d492d614650850a262b22929a96514a59c89afe534a99432de24e5749e94551c26cb28ab14e938a32ce16c5687727a5ac43aba294a292b2a6534a196f4a416a274274a31655152716550c10ab2a2628aa9933043a4e948b2aaa5340a34c54512a1e4c791329a5285aa6a9f8b29290b096b1cc5089396518cc39774f4b884ca6a136a594d28e50c898872a66b8508a518251c9993512b2444ea1e093a6a5187519e594b895f0a28e64d57312758c54569050a4e5a84d91330428c898860f66b851a9651ca695328607b16e51caaa4e2945d97129a44d3355c12a95852458ca4946958790c63b95b2aa4c4a390f29a44c94a1208993249c64a8a5444c4b5135524448939454a46081ad4514928c299732a2624bf96b28e56ca69550c62922b2a2a7e292938a3a62145525830ad1e45144fd4d44d0947cc7)))
(br 132
(br 104
(br 138
(k 7 20 0x5b82dd6722649c9f89697656cb9246122988969262744fc9d95f2b648c3d87d2a24aca38891226384e8b95242e45d9921766084997a0912ec8f1ee59c3b9470b5b069683ba4e0ee3092906348c53c932f44e8b28de0ee63824cad3244487f07d2dc10a988b2a5a16c5253b06348cbe9292565c94626217649c918b72f4ab)
(k 9 36 0x4fca683f0d62ce94aaa5cc4a4b998328e2529d8910feb199f14d3124fc4097328eb488faaea494718256ccb91f36661c5597718e53c5655713f6ec4fc493521d45b9533066b4c896f33e5445252b48c87824451cbb524b58b397a64cb99570c667cc8983256938b293f52c8985d85ed2351c8f87715a59d2f049d4d5243dc9312b4ec4ad691561268991f1494bc6390f33e2f5310aba3e564a68f72561548791325ebe8aa847d554c4a191325eba84d92b0c74fcb696109793f0ee25e8f9763054913f1a4c0863ae62c24bc64a761025f45b8892f45247b97f3125d4b58a4a7e27ea598120c3dd5314f17147c9312f17a8989d9752fe4fd5515955c49c9492f5340ab2eda324e4ec498a50d230463a8e3264eca896150c176244a785bab249c528cf0ee4fc2f4f70bb2754918e5541ee6dcbba9212c939510ea56c648ad122534ac9552ae31d8322650d2309395330e4fcbb34e53c4789385449121e5689d52c91849824c872f43ba5e0de33ca911f24e6484394926c49ca508717a558594ba8a58fe1aca32e6256a195317b44c1dca994f2569196e1222acc10a49464eca194d0ea33c5685b8fe5a4609ee22623e4a44e94d4ec9194931d31574294294438a90d644c830ab19c3f85b92614a2588f0e61712964ecb729a24c3f8a928e4d8a599e0b219c6091329a5e43f8cf31c16e4188511e10a6787f1565c8958672f431c9d1554a422c9488112a23c4183907f1065193f09b18e678aca560bc9956349f8cf2962697155c2dc610a32ac1a4930b90d233c1c97a274ad08905750ca395d2ce1a43b88f13a54c1125188b0ee6385192a1cc3185b8612b49485ca5e2e2988c117a33d0f0b398d28c1fcaaad216749d4918f0a35252b2462d2988199676a4a994b18d50c4fcb3a8e2d228c448ad2dc51c9596d0721944794d2522ac4089d0ee1a45687331c31c52d7522c0736cd4325e4c50f2ed2d))
(br 99
(k 9 21 0x1843caea958d22628f8988ee60c9f850d711322052d09daa64fc2ce488e6112968b592d50c4b4398f21164c84ca620ba2b45488b20487043a8e15a25a5d84894e122558e660c1221a4d0ac654ca88c60c609118c870ad15629c730d660d1f0928874ec878bb50d590a91571595245254d0e220495069604b084aa5a9184888f51c3591525a265750f6122b597d1752dc18d8314e5843c8811525e81952524eb594d34628aac91536624a55d2708114c514a69152b6ba90f1dc43d43057d2729a3bb062561d45253f48c59d2910f4c424a1f8448a692210292991132324baae22569384d13b6042ceba93f175122a490f0ea324daaa22ce948528994c51f14507b264b294d2ba5c4b3857093922c182704b88f2448110e1223c929087091314a916e5e8294224bb08921c2c87310f2643a895262408548f26442a5754b4a30c911f0994b44b49b322136388b0a46146308d0a6213a349292b422cb718a0ad28cbd08935c62c478a32ea2629f89b2ec1769f8d7192684c89572521c44893149d130478f618c268899161a4c1)
(br 94
(br 174
(k 8 26 0x1652043488b04a634a90898723144491528e1f43a9225a4bb0891221a46288f0fa6985484490e53848ca72a2244296499a65a46b039843912698752a216c2496921e204102549ae29c970a71761a6978a22f2224a89652e2246289562f2624b289314e5c462828e55922a892a06b8da44945092254a89ee10f5441169292233ca496925a4a44a8f20b093125649ca790f0f2604b88ab11621cd704a4a4a90d2144b705d92b29c4688b12e52c176979272561eca788b0a752c469ae1ee14e24cd71a6ab818c6b11e22ca5952093112538d31162ac6d07b0539ee558bb1060cc20c6b89186e358811a41125ba2612e24c95023cf748c498538da2541b57509359c2d96b22639844922608772a260c1f8312e228a9184bd27276a783b8664ac2555711a2463d89395717cb38ab189102a384092e0ee2b49192616b1dc958a4a8e6292229c1e4a38399264392d2522dca3)
(br 149
(k 9 29 0x55cb59430891162445489907a408c55c42e4548870b928c1e93f15629c448beb0a1896a444976176c8841916a892d0a310ecd92325a012409695ac558b388127622c558c628acf8b5b220f75ac6baa21ee28cbb14327ed68b588315628c5495f0a3264a3b121024eca3922276c283584bcb38a21a44110eca8a798b33e316519632d26ac9397308750cd693b31e57ca9b060a3a8ab5891a7e2ecd69955b4beac20870f75844b84b8ba1ac2c2489460824c8b93862fab4a8a122c49ad32e0d08c519e6e43d9b32d648a8a4ecc799d1612dd71151614b6aea0a312e4ec678b75846b9471e412228e5d96b514408a7112594b88a2ad20a451c5936a61454448ada28a5b87925416e254458a314e12ab194f27e12f18cbb0a733ca9a8a9884bc51887246308a89529484483d92a3dc2587b9232865acd684197622cb70f74a4489820558a72ec4b85396e55c51820cb715228c5d9311aeb585da3e2d69fa8a3154913b1232927b848a8a2e22e8b08525655c4811436840f462545292a89530a3161514a99a124eb385d85dace1ee3c96525e5c43692d18265d474940c27b80c25c8d32dc559492ea4b8bb0973041ee2e8ba9722dca388329c3dc51c919565249105c54727e48cb593b244b396525a4a4a28a71452dca306114e33c204a3246304991474c515)
(k 8 21 0xad11525a2a291902091a8a5196925a53c5d08312c28c3e9260ad1225184b2fa4b8a591333c56c9892351c24415c98a8a2a48f891a9a4a4a592d057304b49762fa48cab12309124a1229391f25aa3812293a8e47c9692f2d6d4832a621472246289319ea788f88f25e52c969812d62768a88aae650c9f88fa9e4c5710a9049922518489a65cc5b8ee296c2859c52d25514a193f054a8a4fcb1a465a43dd150f207751492946146245270c14b43054d2ec16b29a265234bca18d1a2a25ca58979a349449493ace24ac788b29e0a6988a28b71dc55d2d35d49040951167226a891306254a8a928992ea2268a8ab12a304c096129e3dc35ca69250ee604b09a92fe454a396348c226a2a7e15a27648d61026094304950d316c52d3f1561027b8b59765a421d470922d2c090f4b425a6b88998225a5687921e94826416c4b0da438650ad254609610ad244a79694c553)))
(br 166
(k 0 0 0x0)
(br 84
(br 149
(k 9 25 0x4a55d27e68493849c7ba924bca1973276a8836982136146aa99f18233c4e91f4c428c2645c8a8af633d31182634ac8c50c2ba8ba82fea88a528e21cbb0d633ccda926d42ed8d0c22ba6292212f2e45d8c918219c21ca896f2dc9493f09490e2ce5d8990b933c6286993113a54c9196e2526090a25e6b89db2634c429612aa5cccf94759c20d6f1592a2a993f24635c5b0852ca10ab989730ea1859cbb14635d6b1672765cc5d42ceba9768f8b3ad63144b8ee042a5e6b8a314a5549fa92a28594a4a8a5cc3093b2b257c4c97f1920212925646490a4ec308792525f493ac22ca988519ee276524aa91f19e57c938aa9894c44c8c5192ba84d9822683885d93b18ab08612521b464825c30a8a67c4e8992be4a46793b4c406e358c50f622cc1149244690850b71464ec4ba8a1461469da5e47d0f04888332e2b459c529921929f96b2a22ce4eca496114a5acb95142d653d67286624b293f55435cc11ee48cdaaae081276274389450c232449d652ae276a3ac22c2c49292860f20e2948bb10651c4bd495c44ecc1097545250a30a3087594cb85da3e5bd4509d2549385b89d19e56462a760a34ec4c8ab13a3145d9ee48c1c4b19232b22e240a7e10221c7b975156265471272e2a48b0893ab23dc628d7156255a10a32e24ec8789919e67c4ea623052d)
(k 8 21 0x2ec28c5c91f514628c112d51c44c8f992062ac2968cf19249cc0aaa2525755115d28a9889492314547d7b14514547ca892210624449c4e98d1261dc22c48ca5a624fd5d16164cb597650c9d848d270f74ecc516b2c24ed4519b19b49ca38cf17225d2f034a4660833cbb3525548f93128e26d2d1452d64bc96ae226249c498418933369789713622cb389796e3046289925a5c4a588735c35c5bcbb0f228c5294710e3465b86baaa0bb3dd3116134c2e25b8a31443044d956087145512761362e2449221224bccf0448b6544b097330a3dc6b97228c8925e3dc189b909a1a4918771ae29c678528a25942e87930226cc549549))
(k 8 24 0x648bb28a4c49689713a264538ab0852e4294515672de67c298b649ca78b090a5ec53c4caae28a248428ad102a884b9ae092559721a42145b89f94e648a492d2ec1a452957192488648ee7b82acc906488514a9d92525a2accc8b8aca16421c7b902524324912e4ce87728c2142243245d8aaa760e28f9595442ed4904eae24086911f4c54514a1925d4409472fe2945d96b12f27654ca39430855d4b595130ab2967312564ab851a92ae8429a61363c8348439671235d51f0bb2ce49d5900e5515248506334c515892ae4ec910b71a614430a5a06f2149925428c14a1a45ba76454ae852a926256136213238848b4213b2444c9490e23b9290a49223244c8a55642685390a254978410a26282ec3d86f2544b48f89d09a2147b95912e4c49d96e454929291722acc1))))))
(br 143
(k 0 0 0x0)
(br 138
(br 148
(k 9 29 0x4ec28cad34418a344998989922d53b0bfa9293828ca196ab285b90a262d0893ad6262324c70c924cc092d26c033cc693118e959169d8ab0fe2d4998933024b493936ac84d8a14342ac518d32625e8ef0c916e43caf8a31625e90727e5fc56d6b21e0bd2c48b2461fc5d8c953c17a519de2d459c544d11dea484390a15a968a48b397a324438750f243c50a4e1062ec95a1a167306a88d614243465d2b2762d5590aca565ec5688321e4cccf9270fe4345d8d116a29242a620b2b0e1652b21a21ace898af625628d4915a6043452d14208b2dcbd1310bd584ab0c92923f8379593bc5a9ee5c84ac8796b0b2564428b50625246497202dd2b2f5650ef5249293b20e5655109a972c08930ee5c4639315141e45e8f730411e25d352a209ea48498f2514988b71062344589b13a1625082d4f7304285590539822ac6285096e266304bd083136b28439234b4ef0971de3b860a1a21a648c735c2ca2a6624c7a866895d17b16353cbd06d5c46083b992146b78a1a622c6ad83454357c99856843afe9d85d93349c325590a33bc305450a127624cd716f31d13)
(br 152
(k 9 26 0x1221469e98e142589924b4498bd9627b9364cc698851064f44b96b15a1ad2b1a45a8349de0a3324390b2093156589ae1222c4348d319e4c8ba8f72e68685b8bb1f427e56a26089aba6389e9de1decc88103e9de23c96a9215f524f714959449826d49434c1050cd724ea48bb21c6849a84795d14e4cc4b56916e12e439531a6348a310a1c4418938fa2b4096589325e48997a16a2b44f4c90ad9922f4428b51821d43388b2a6574324c70c92ed1317527a5b86392716444c6484c97a2d42e92724427448a92034a925d8489922849d8ad0489925183496e264f70b111331c5d8bd16e2d22d463aca192518550991133245e8e62be2445e8ab2ca2dd4950c244a388b13a24c3dcbb2c231cba8c117a2ac264a312b17624c558a30aa2741c95121e164b11f449c4988332650ca98ad0ab2445a45da260d244cc70b71762b489946439a217a14f15a4fc624bc9222dcbd10a4b5750b15242b5730de1944d90d1763242d628ca489a91651cb10a3284608b51764b4868854aca984283e8af90a524871491225896115a4ec188c15644344c8552be5249d8311822b417a9a8ad136292459650b150c67895abe20c21d0d6442856124a4084d8a317661c5b85ea4e8985194713621c9f8938ab2c45a8bb0a31fcc38c10d21475d52d19e21e2acb73444ac1b5690aa35c51cb506886d5949599915f2041fd732a62caa189109b27e22c5192b524094b515958428c6892b4b4a290a1732565950d2c2508bf84b8a714695868976256678d716c514595432be292146a1a8e44c6b9533bc14c51c55a565fc538651364fc53c7f1432d4778ad0b5132688a4a8a332b093b1a451d253dcb9)
(k 8 30 0x13f0e69384d82e85087f16e30434a4e9e8990a329cc70b709b2ec811272c431c6b1ee1e4122508790d28685d851a1a2143c972142494838b128ab882ac3249b4ecbd9672be6849f9811224f4bb96b13d0a34ec5b8870a35ac869a112b51c5757349c26d5310624c0f22ea5844c972325270b94ec26d5312620d3507b9722c5230cf18e2ac499671464cc172519921ee5d85c90e2569e92325a0bd28c9d8b5142264378bb0fe1a58917a59c279720de3582f4a31e46743f8c117acc864b2a2be638b70912ac5849193b1614d451d753329e83f95b0bd2acb102648513a2dcc91422f455aca26a0694d4af9762ac5b94721c0d231c5b93625a4e1562ec670a31ee41a921352e44d4f75f44d4968f713f4ccabae26885585d0f22c41e55f0a7434d707f15677913)))
(br 148
(k 8 25 0x5c8609763445195910e44c5085d87b82244d8d159452976428989421a4a90a15c42a4a492620e13f26652db529250c498a52c25c4608344b08c116e938a5574bb1322852d151176344ae949554292b1844d2d2ecb88791422c88992d2f4126a8849d612da48c8992f2929689897a2c22e4892e22ba5a81f498a9629657cb492d4cc93913246609aeb492d2be48cad95328624ca48c11332ee4d4a924e31c46ac24c44392335c2ada912d28cac8234d71361f4d48c5126898ae8b217ab88304d717621cb4896a262f4ac8a32e42f44b4b914f0bd3dc9392335c53d59262a886144d9a92e2b58f715628c35cb72265649a89314a5a8b58b71262ba594d72b244c126a594327e2c2aca5a1645291209713654942c0826c5a972214750b90a92b26243596d594c189995d17a7b8b54ac14e7b850a7e3044cd1324e2e4c9)
(k 9 33 0x60425a2541a4959ee094c114b2f4688a104daca97a62182d08870a144c518a51231367b896aea34ca591309531c5b8bb19e2f451a62284214d11311a2d088990e09b4c4519231a62dc5e8bb22621d271751a22a955052d7325a1275d56526a989a12bab08958c9292529520af9522645944d4c5590c163424c8918a1d44b43dca714228c5d875342308999271e44c45e8a11a215f314da96d31a4944294d10e5549aa4e24e7b95925644c3a8612445a4959552ae4b44c8bcab25741c8892d41021a4ac8a50da524938d10830bd2a43a9491761ee9985da2652cca97103d32a0ead38591326e451d711b46b8a187ba66b9a5a2561657b16553c5e581095aca6085492212d2045498129e246a48d12d53134255c6288931a5c85a8b91892b20c73042a4b959452cbd4c429a98b0224eab849c8705ea4e5ca6a17215949c999a2918488791123b87b8bd35c4982ac43a4e24ea393328656c1e833c77972172548bd29698855aaa3046b9714b42849189398250cb58770426a496a920b951c4d8d71265843b8a349551)))))))
(br 145
(br 120
(br 132
(br 123
(k 8 27 0x4eca48c14ac9494d2be2644088f0c50a3252959812a22044789927e54894851a92604b29532be1ea9f92d23e2564b47529a5d8398a314e3d8ab8cda7e4984f84586d2a4ab0a533c2ad2716e0bb13a4687723e2149693b0d215438851a86146529272a21465483998216e36957344122688f50da49cab93b13e568958688948fa5442523ea5633c459430f617c3483a92a1225589915f29c8d06d1225485147a93b14e4bc8d1562544c92d13e5686752b244a38bb306518652a22341e84892a5949687509e54c9f84b19e13b5244a8a2a825b43296127e6d4a896525a5749f0d229cc50b0a2a344268612521d4458ad2a29384f8ad18a28cb72f435c7f)
(k 9 27 0xb71ae11a4f95712249c2b4751571fc4989908b12614a5b92b276252678949d6544a90731322525489f1264ec1cd5124e5980fe45aba272498751ae244c50b30fe27c6b94d0ea3d86b8538fa52428ab29123d4514611852a21ea449652924fd4105eaa29882dca19510bb6e45395617a49852932112d39270fe28eaf93b165292545830942eaa88a8a823a823e5b9312daa988927e4ac93943292968ae93b15d22c5d55156c2ec538931522cc16e4ecafaea3195327e1d428e4897a6289d2541592345d4a90e65d92914960c4489d06307915d19b5049125a2c6399432f53b2821aca89292ca494968b30e64f8c19124e4c50a497aab8570bd29c314d724e0bd3143b84fa922a4306489762043088f91249c2a4a70a9112558ac97509f53c8f82b8a62ac6b92718cc712911f31caf87515a2ec558948c618a8a83e8952ae1dc0de4886322a628a72f40c68f9020e635c5e92910218a3e95924aa882b86f50c1e45e88113a59a5612760c7f0bb23e3ac428930ea29c8a8c513a3d45e96e0b231c990930eb2b21ccbb13a6894613e51cb98f524a5344e87125a214519571222645294303baa227c4c9472ae4b45595249c47cb29272b25bca39572a62caaf8a2a7e4b4c50bb152ad89f99e03199925a494a097657cab9521d44f92718a29c9c96e2a257c4c9a31ea55c4f95a14e1651a4bb1451f4398910b73442ed431514fcaf853a560958931dca3885137514a32a64fc5b8a70d20e64f98a28e53ccf24e5ea5e2c60ea4fcc70ae1ec4997f18a2c64fd3716318eab9270830fe534ab8950ea3148a8b314a2744f96e11a50c5b91f24e68894a7228c53c24cb194f2768f85193a2249789babe16e8a87f12d50c2a55b09b97a6288aa7e2869c85b94f26e5bcbb85713e4fca693b0912f4a195b0de1764fc968692e65949da2a638bf93955d5d13f35d13))
(br 131
(k 8 26 0x4b45d9470629ee60d2b0fa1ac4b4b12a61453dd2527a0ab0fe1d43989d27c588852b24b44983d98a18a4087912a55c5684893328a57cb99571332acbd8810ea4aca69652ec0fe5d8ab31cd71293445e82f96d1e4b192d27a495331021dc45989058a666785da8655cb785652d4acaf89a83dca4a525ea8a0a92ec7b94924a22ca2aba13326a5ec968f75251b1290ea35c9289f54c2452709491b4d4969a22ba17a7b95a1952a4c49812ca5e4b08a4abe1d4a987124e264a08bd1a2609ea0a29491522b4a527a1d41ae62a761ae58862a4e304176a49ea969512f62d45e9530fa24575)
(br 138
(k 9 30 0x5045641e4bf93e224f72521de224d130e1a29b95716631c4a4c482246f2ec688b313e4dcad09e9de0c63988d28631c990c51de24c5f0931a45b8314478690fe274688b514e50463922292ab8b32fa2dc2aca12ca1d45692d33253cb093e14c3f8bf96a1d44c8810ee44c5685587f3322145a9461a4538c114731c5b8b314955cb292d564524628b12822dcbe9650ea4b4cc89915a4495105995a94a4e24e344608a49431325e8c715a5e49495119e24c5b8b31295753b25608327c6289a9621613dcb51351ac2d44190227e898ad09110229c4e8b528c31cab13f1e45b8514608774a4214510c118c1fd8f1224b40ee57c27c8518c948a29421832dc3f31418a29c6313ab98ad0a131c4a4498ea25a558244631565a83688128a525653bc28cbb07b0a49ee2dcab1264a43c8bb1a4d70a70b527c6749b8b527a5645686730e30e4f8691562929384688115a538539325e89e8ad1ae5b8a18b52c2544c497516e13a13a2c4b50832f49e8915242d4690ad0b72f4790d72562243487f13a1025398a286504a88ea1624c85e8b10ac9ae5b87726e495293bc51c9b9273445246898e24e1de5b83f85d96ea98c712935c31c9944ceb)
(k 9 27 0x47c584b70d10a7aba2ecc298e61d2912949460d7b1324ec344b69874e42dd312be4bc4a4a9a6e2c62dd7718923e18e62aae31a0eb2ed2d30a5ec8f8911325fc9b8b12f42525b8d127ca088130a224b0a8a2545189908d4e4ab84fa6217a3187f18a25a5489124a7b84495927627c468992be24a54a7e25a31c5a9830d61fc3d8bb16e4c45195b2526b858a4e16e2a49384ea5a2b24e4c50a92d45689da3e1ee5e8939664fc2b45b86f1ae6389f9621ee35ccd87f30a47cbd96f0d73045ed270b74e4568b116609f5fc628b72f42b45b8d70de63a5277829ceb1621525d85d9ee05d95253c93a924887ba621ee5285248314e4b49f8ad142264d70a91e44c52f2720a49769a95131a2b49f8eb25412d2a54926249c9c87d2524fc2f4eb30427a9892d25222ca79270319ae2f45093729e3dc3b9827784f52924a27e2a4429ae53cc50559434c4a392d14a49ca88eb2526884cd2f29e1e4a689311657c4cc4d4d72eca38ad0ef4e457c77a4a2723a853cd71de9480da549ea7b89a82a9d65e87a933344b70979224e4cf0948b13d43e96316a2b4999668d92b))))
(br 122
(br 132
(k 9 31 0x15217a16e4a95514a2b44686097622c254910fe12a5993f1272646b44a8bb2a481a8e2e40ea5e9462b63c817d5924e1d4d1183274276548bd1326042f4c113911e12c3a8910a92ec4e9a20d12dcc0b0a25ec785d8a32cc5d42dd2f1c42f56d0bd96d4bcacaa61a228c489812342e451a061523f93f0911e51f0a38b70e653c5ea5e57cb193b33c14316e57c54b0651cb793f4acb08510e249c3f98126254d290a289f25a5d8912720eaae89d13761cbc89930617abb8aeade16eb28712764bc4dd3f04e96e6789faae1723047f12957c3454307756c1a2ada4e8984893f29a51c3a857d0327e16e288488c60b44fc7527c9485c8c213e4c89d0f6254958a3272106959532dc3c82e4890f24f8a291a1b417220ca32a4234730f61dc22c3485f254258548ce23c0de519221d44e9a20da93e5243ba5649c4a87f13a40c44a822523444a84a4d1295311ae08d40c5b85c9525582f9530fe498458b71612443b87d11e3449889313a294cf1031564acad0235414ac22c5157d0ea17cd113f49c344b7091292312988349a24a4a90b70a3344492ec12c24aaf85596e1ecb68da16ca094d1835142a424cb729a1f44c8951ae5049595711ea187314d16e5d849031976489270632c63f98228e2c24892b29a5142da518b93441223193f24a5d54308160450c48881112a082ec688c6ae89298215250c67aae15213e608a097628c27cd12ae5b82448918234413e68aca1223a8612522b5272f4f7)
(k 9 31 0x25a4f53514a27c5d8d731a51caa9852925b89cac21ee1352baa29312ec758795145b95f24e1d49d94d2ba285130a14bc5287b94d0f2224a303aa26599332ae6889c855a62488999470ea4c84c44c4f7112264a38793068d8a29312ae4cd2d2c227cc109a9374a4bd92f2be55caeab21766797513926a33caa8ad1424a5411390759334b4abaa625250496a6a5d420492a925c8c68d11462545c9312be55c489852f6182a486b87515a27c67879172584ac947574ba96213d3049997519e224488f72f2584ac94128e634519570f22e4304d12f41a23dc2d9971026243b92728622c3f856d351a23c9412ba19eaba5a254bd89a929514a98bd1225d49293d182838345351394945895914e4cca39492529f8166534538bb282968d11ee9485ca724cc5b53f1022f4609472628f8968b91224f4ba95d162304a0a561654e4ac94126a2149e89313a2c42b2af95528e5b48f8a1116684ca97d2ea6244a8b130503))
(br 131
(k 9 36 0x1a22922a48f856c911263441762b255aa28f89915223e3492a156244ab87b13212a4f8a751c4b48699e2749482449f1322a44e9613145c8244bd17a4f8630e24b4bf87720655c3f8951322a48b06e12b2e43198d12a5fc1b95649c4ec558c533c58c689062a22a44e8a724e6348f08317c17a539471a4214558a71cc4ad5509f12b54427cd10d25689314517a0224bd5249127c0bd515492ba47c1b85f25a1a42d9a211a678b915a2ac524a92ecf742412a5048f8bb156534d885db024a454d6119e12a4089917205da826297b2ae23c558932be49c569813dd0926a09f3dcd129417611e558224a912a50c6289910640c3b88f1021523149f0b91fc568933dc2b47907f4a50909531c4e93335c1529494210d13b15d2acf72f623c538c70f2848d10f74a42ed25157274a493326a648b5051cbb0b905b2ec5144f95628a4895713b50c55ca70fe122939ee055ada4693b47c24c9498a28e458c74243c9513045893d)
(br 132
(br 123
(br 129
(k 8 25 0x1461724942244b0f66a59f2e62644945eac213b2c251b12629221724684fb025342f444a8208d1ac18c54817d2b2f4a30ee122b1aa231613e518fe4dcb90a25c93e5643483190225a3a94103f9721d4a087d3244fc7712a2343789d29a2f4d70a91723883b8bd24c58422d510812e4348a51222f4ad0c53041511fc958a927c3a8a88c60e2568a509f504ab8611221ec2a4c134e534499061461525e91e0cb91a2baa896108a1b4479722745285547f24a584348a3122548514a089932e4fc5289d11a13c3388f58d7312a0674ac1ac3993e5e83895a15d256a8992558549a215111a20c1cc8b11e122548b1b3e11e9d8cf8a955cb913a1565685f17a24ccf)
(br 104
(k 8 22 0x2fe8985ca7612211612916cb927d2714325427cad12711cab879122518770961d42b86d2725545291a13e6487b1520fa2b45492620c13e5e99e1723889d02349383a929154bd12615c2356525a4f853549292554a32f6a891f25a24ca288b1dc1124692727428c3788e11a418b289d23e454710a4a4e2f84f9721a424eaf871106568a92ec11e5244e9762e4549570f660813e20c090f64ec14c570c60a6458a392f25a95946256528854ac1c53b09f5249c91f17a2543d83583799727cb993923e3e828d65276254c912614a3084292b19c56851976305450959465748f8bd0f62344989515a368568a9145116958d211322d5705f54cb7)
(br 94
(k 9 28 0x6292266cbf83d0b21d45c86518222425a7e22ca38548bb2ac2ec670a924c2a4d71321ec1822a4519574fc4994e12667854d452f62a45189124a1ac9f09f92229c518ab13e56844c172dc08f244bd8a351c2c2a38812ec224770bb17f20585040b0a28eb0a8228e61440855ac20c6548b09826b84892d17629c548aa13e58c156488caaa2448a9048912929650ca2aec08c128e5b496b3e1761dc6b84488b2ae3144994e33c5b93b152264515635cd4905d8b093e28a55982614458c50812e43c86b952152505570a92b42e43eaa217227ca35745040dcb0a8a12c2ac4eca32ba12c3c8995440ea518be0c6548488d2091514d706106b314ae9650d21d43c88111229c4ed431cc5b45b4aead61e4548f60ab2dcc1046a8a50c58cae93e33a5b8ad1464a4548559ae5d85655130a292b297d091694368a8b224a45454308d3044ecb74944fc2ec4595d2ae1e45198a33c568ab0bb1165b8292488b7644348b29322244091a2ca2dd2907b3051513b28651cab8d74b52b)
(k 9 28 0x4b4608b99410b9252ae847cb99412e44e8b9aca5843b8930d2265493362762e4ae9892864c4a88910ab5ccc28a34944e498951252a9892a5a5487b02d95327c8b077122019922a485f17229419452aca6d4cd86923e4b49495254c458b0a8a1242d97613227c518bb28a5cc968969721452e4ab916cb85485588b2e4cf0c91461525d87f2544b4574544a315272c4edb509f51c524bb2ae28e4ca7e27ea985492d65cd489f99e14a2ec67ae61223d98a0e233c5d893156234ad0b908920c4f96e11a08b14eb79874ecaba8a1b41b87931a5ec4189d94658cb70e20b9192504528372c64287325a5584ec5395d33e524ca9166285149526405b29cc5172488538ee25a6b8539821566782356318a15c47cb71ae4b4948cf2ec1222926290a19225853a760e25285197228296829d3b50c28c559ae182214a396e4f8558cd91f08512f1dc988c61ae2689928c35c4187b25a4ec4c8771b41dd2503d8da3484ec2e4ab1022b49896f14e51c4595719e2ed550d2264912a52b))))
(br 137
(k 9 33 0x33c2f45989f2d65ba8a4542fe8f97b1d65b98d112554c28912c269d632e663c499792ea56ca0a9a5bca18a285fd2d282948a2aca24cb997912256c58ceb0b2a8a629152de57c555432eea785fd292b2c3864a5e4e447d3704c454ac68f96f27231464aae24a6243022a49ca3e22d6d2be3828a84495731415a63a869f89491514631c4a8a92b62dcd712d18a938304b08a7a2a5998327657ca18952b616e678891ae49c0e64484f8bb3043c89b93b25e4fcb295724e5485c88947c2ec98abe15267856d4128a564af9253065e4a68609ae53cb296f262a197a30a2a42f4893220826b9a10d21e43894f3145849d9732b6112938ad15222ab784999e55c4a8a50bd47c4e922272504a69372de4fcc79770de49ca189f2761765e85d91f17a628bb94f56c2ec6ba2a2620cccf1832de56c9887f19e1528f92218a2b55731c2dc1125ba3e2ecb28bdaee1395ecc725a252b6863ab629aab85d894a5a9385b93b4542f4b295930e55c6393b29a2be56a8668aba29a2520fe1d44c89518214abda4e20cc385baee24424e5e98ea18690ee24c50d6f2c63244b53f2be35c628969291992dd410a094d286324b7ab69785b99e24e4553715b29e45424cc955d0d)
(br 151
(br 143
(k 8 26 0x2e4559122b44e8930ab344b718b4e46489112b60c6084a891192b685ca06182598398b716653ccf0b70eb0e653c3c881122b68ea26417c19268aa2282b68e2176324389751825b4488990d12cc9ca622a262ca4a9a0a32a640cbd9592ae3ac3ac6f2e62ae3b96f26ea28468e62a2bb846a72cb82dcbd49428e2cd5d2a6264cd8a38b74ac9c8c906f40c574cf0e24941d4c13142a6cb85bada9689b94716e254538fe19b53c33c318488cf2ecb2831a723245f0cf12c5dccd9d60c64c85b92b2aca9)
(k 9 31 0x28c95b2e27eb08911522f6a487f24e2b4528519450fe1342d9391a22cc938959370254d7214ab34e4349295929aa484fc595271aea68a915a4aca0a8e1d61f45b8a228aa194d2824c44083d0f228c92aa215493846ab624e0ab18cd72442cca28913044c444875aca5497a14618c5d4eb24e1c43f8ea2920be17aa68c951c2f41bca92722745692b35c18c9594ec78868b305452751c6ba9a2b41f52b1520a49ae428c6d084a8d11262b45289d0e21d49287f2b64e4598a39523489f8a88bd262564b09411823449f9995242364fc6886b9521cd510fe1c4b68c15946349fa4e24e648a6a720a9122a8ade0d21f47514f1ae4345187f15249d8f1dc0d71724ad495443494d177344ac8515511525d49291b27e49c544939225bcbd57cbb02acbb12614e6ba8e1cc24e538ad32e598d129e1263bae618d14e3ad4728a968264d71564acc18b30fe2942592755c818634bd15214907749ca993f2ee63c2b89d2444192509f35c538b709d55c4985ea062cd510912823a86b83e8a513e24c3f95724e4484e8610bcd085b8bd14a2a55f2b21a40a2a88f20c63885eb6a1d41cc4959427c26e959462ec8197215227c9f8691832cc4896f149434ab90330429eaf9921d62926ba5a2be2ca95a7214e1ae524a892d2b65187f15124c8d8a5145324b78b31374e4990a921a30696853d411765843c92525a5e84ca921a44349304d32a608608be8c28184c8e20d617c7597329e12c3487f14e13e5d8933062949151cc50289720f2688711021a44c8a514f272b082f95d32a314a6881b164882f94f21a9894109d0912a45595f13227ccb9b327e2ec5689e16e3582794e1cccf))
(br 81
(br 152
(k 6 18 0x106488ad0ea5944985db122dcab93b1161ae2eca787514a95853a3e172598288fe1526382e4a38a22454912b2644ecc9)
(br 193
(k 9 26 0x2764e4910bd29c4e82446b98e4dc9ca2a12212255ca692d31ccba3e12230aaeaf618ed88a496625a5349ba1a2864ed6508913947c8a94d15a234a787f25a4dd030912724b4868c223e51d2b0850a797a10a2f4a90a1a924e45ea4e17a7583595a17a308b91925d85ba7655c55c5e83ca764dc4a8ea1654347f0b2a1a4989b84898e8186483b98e4e8568c90c635c4894e0ba1bc40da10892dcab85554921a684525ad1ec154ae895ae6b589db6605f1ae289272544ad6513750c5152517526e55c9d96b2866b4ae879185454868936241228199228a5e481ab20de1228196b24a50c4ed5d2ca63c93828a1a208a495726e49caca722ae2a450d0d2761d4514bd0bd2dc2f525184c55441324ecb28c2575292564e41bd573149b8aca8e554548ad14a4ec5e97a4f87718e2dc5990d0772244ec154912a4c516b0e55129a4b44983e818e5597a1d64e49588918e4dc9f244c08931666245c92d2ec5148a8238d714a31ca39553122ac2b92224ca692d1124c8598bb2744e4a78c4aae49d651031032449394d18e434c90a49764b44b48197224e5e8569262949d90221a9489d86286d1924ec4489d15a51c40a064b4948bd1262ae8689697617a9394d1841125d883252324434d712253ac22562fe0459725b98f0eec9862aae2eaa3a9e21a9b9b314e5dc50caba922eebd8a7848a5656ca3ac62924dd3b17725662c9d8812a258d5d09b8bb28e869730bda8e5b54918e4a4d70d38a3a5a18aaba1a47c648bd15a51447d2b3ac35c3f8c940c14c31c911ae5445292949d410a495d15156c959452ec244a398b2c657cbb81e13e9d84898e55c147254449392ec8a9571925b846877152324930b91262b49594a14a1263e93a1472ec8a9d61522251f0a940cd1)
(k 9 27 0xa2835c990bd1e49c81d03a9322e4610ae89511a16c818a22cc3a8429326145e8ad0821e43115f0ab3ac9d89915a0a227cae9ae548959032ae24c8a992a894d25a17617b47ca3820aba58c9ba5624ca68a384123e614a798129a5b5490d70a52a4c70bda3e594610bd15528a958d72aea885e861454184c91151721fd035041a10b9184c4a8e5b5152ba4dc549492aa604498308bd2ecca8c90995350d13b0772560f2a388f2f45681dd4921a57c9583f1922942b9762ac2f49305e8fa8f84f82ed491f4328792aa2946488b2762142648315a24c8d1492562b44495218e2924aca8a6e5fc2ed4f151256c3895abe12a2b8d724e65c4997921a3189d84aa3e16c49b122a2a685454912a31ca724435c9d8eb0851524c8448aa11229e33a53c635449389917a56ca4a8a49c544bb2da5745490d1914949c83695b0a6255410a52245754f3143a8298752b624ce886b0ae2ec4792711235c56a2a0c62a24694e4886749114a53ca68ab176454c90991fc674b716612616ea6863abe56cb289f21a28e56c4f8a92ec3a9030189225e88f9322062ec6487f454599024a44a45e95718e33a4a5510bb2dc458b314956c5445ba3e15f4a4a534559)))
(k 9 24 0x913365481c982276488751125e49c85da82a387f0a3a565541515152b1f4c50aba8ac28b2b02262ad8930ea594418374ac5687912223c558bd0ab2ec3f8930b7224c0a3e14a554ae92d0ea57c6095b181594488a38fa5e49caa625653cb68912765943ea9203729c0fe208c90ea5d85d8e62a28f86914a1e42564f922ca88f8c111232449a06112314304bb30255448a1a0a7a568f8a28a4a6e47caa98918a1225249f14929d5130223e9884f932324598c1017cbba3ea094f54c5450d14949c81898abe318608b30c2434a09510f23243488f9320fe49ca492240d4d04089292264c5697620c2ec930be1763a93b1322943885d88118c3d8b309c91a28ea492d22a5942a8630ad1fc3899e1a28f82eca515233cc50a92ca9482385ea7647c4290d20655c499650f631435ca9115204599390b323e68aa20d21a23249315a27c7584094a4546296e1222055114a1a4ba88b25a57c6349c9f32615c5292b0d25bc912ec598a913214e648968693442ed5b0bb25a3a81d54730410457ca90da1ae6092610a1661cc538a0a56608eb0be324549510f21a4528524bb14e4898a0855049d8a0a5a57c55899206204488d11c45d4504b70c723416e319522a29d89d98a53c5987f1412645745b97a16ea68489822822442c9791a2594388ea28296a3e0b2a3e2ec251391475749f90317a28ea8893a5a448a3af2149182448b32b64fc81a9a4358125559)))))
(br 138
(br 104
(k 9 28 0x2764f89914620cf70318bb31230450a923245a8ad04d17f4ec2445d90a2825e8752e428c3a933182215290911c463851d494f4224ab166938558244bd1922d4a31061ec678c71662f89313d1a40e27b8544bd17255c3a96109f22c5a929182274508c71662ad271f42ec2fe2e44597620c638b3142a494f0e24f43093b13a33c49828cbb0e24ec418c716624cb0b365e4959294d416a2245e97240c8f8b52443b867096284568610ae7b87518220c3d89d29e4f4638933bc2f42762f47ba4e18ca789928c5057b0460c45ec6923e2ec4b5332065884d5454e4126a389f0b111e3063790d0b10d6264998518ae4345082730e4f8588f21c5272720aa15693a6a1272c4c384f88e7788f8969471de5bc8f9972ae24cb197727251b3e2d655c770ce4dc6385e8b1aa24e4638c908517aa1850855a822b5270b11a42ed354f4eb020c8913e5189584ad3b27c0bd2718255c4ac5f0ce1d4568ef2a67b96e0eb272cc85183a93e5c84f8f61464e4c491f1263185198e2866485e8b5176bc8b306333cb693b1391412e464a6a0fa33cb72be1631cc6ac969870f633c5989307d26e7b88316e58d7f0bb1a42ed611b12b425a418c20c25c85699225a60864a7626e3bd394a513)
(br 100
(k 9 31 0x26e0ee868f709f2449a94128a5443dd1b2d649422d5715a146146a88be81844a522922921469d9ee2141ba561129389b92726a2846713b23c282314a3434142458a32ae4342687f1025387b8ab47c5d9724f44984a45c93e2451309f142434b704fd3b0f619c9b95714e13e28a539374ac89972274478c115a2ac3f8bb08b2dc22c4fa6a24c58d1f0ee4f5390c10ab27647c418a714240c9131c15a4ec388c505b2dc3f8418589462445ca6a2528689f9824f83694e1d41dc3d8c10e620cc705aca327c8512706331c388b126a434ab0ab55c0914fcae93e2ac9589d0fe2dc0aa4fa6a1d4588a32842c4a894532a29e1395455f126518711422344e8a095a69c54427d3511a19c388854ec1fc7514f20c608c740cd710321a0d75248998e3482145253527c388c511a2b2948831421d44c8132a48852ae244544c511a2844ea064f493877042a565b94623c18a58926206568518524a191f2aec1a6aa0818c5088324a19caf9572d6819562ec8980c247c468710ee4ad3d1744188f132274568bb31ceb)
(k 9 29 0x3141125d89d44c35c23c24c891325e96a1ae3f81125d97a7585d8d20449d64f85f0d24e49f91616e27c518a10ee2752b03caa24fc758a12ca1ae4e85ba262ca9c86ba561a42585913223c3a8ad0fe1d65e9271567788989d0da1d635c9c8a10829a93b15a1cc348990ef3149593f19eb689394126e59827c3a83e93e2b4518b31ae1fd510ca224349621625d88d10a2a8a884f9622082f4b106413328c5642f4b13ac2f08b14c46827c959d635c468cf1662ec42aa217a2ed9f0bd2243283485090a2344112d13b2c4348a21464ecad1e40bd28c9d95d292c1965142a0826e5e9621625d93b28a25a1e42c4bd21a4aca310a36828d3b25a031256588da0d25d8856c433c2888914e1b4b50a28a14ac4ad470574346b95306bb064b4ef0a321acf8c21351352849f276514d88850d728a2b45197a18410ac0a1a1ae504a29de2ed130a39122b42f4a32a22145096119f0a8a76a2a5613e3f851ac61de6b89f9062565d89596a7b822c4dc9f12b3dc5b9420da968458a34fcab82b29a9420f2349490c24dc329661574fd1303c895aae51ca493f22c26a9694927e518b52829d8664ef0ab3ac8993f35a2b49a8bb19e4ed1f0ef2be1de588d70b22be678a12a21ae2c4c8975524cc8a288a13e9a857ceb1591ec7913b3141ccb30a12d457c269ad29218a1fd510c8a762d86ba6a08f4ecb114251a069c9722049e8a082849b8f72764f8a71565c90318e1065e8b1b1a1f43493d13f2ec3bc4a4a793b16a2525e9332f64f89d09997a9e89485aa925d4bd87f2ae274b70bd2044f50311331c5d9ae2761ae20cf74ac2b24a4d712924e9f8ef2062ac5992b0d2588595490fe1f435cef1162cc639131564a49da722865045ca1a07785849f2f52710613e4984f88b2eca285ea2654c3bd7907562449c990d731c3bcb92064e5410f2704d690d244c1)))
(k 8 27 0x4945aaa2264499491514b481896834527142c08d127e5442e4bb3221cc498772c22852d4a481893a665185c8d22a23e8184a0a5249cb99572065243888114252849ca18aa97213e7796f29a57c9ba524fd1305cab24dca6933292504899ae0939765192214135cc90a12545442e52d132284678948cf44c6491b26629d3112d15d51c958689312ec3a98d0c22443c8c516a9782eca88a72e495889126314b08b0952ba844d2d31a5e49f957292594a3903236192998a7098aea5752f15d26244d4115d2264a4c5099544c1))))))
(br 148
(br 120
(br 132
(br 104
(k 8 32 0x2e95504d53d132ba534ad94b0be28c9f93718251c2caa1a5e3ac54c730a918e3484487f49d2d12d1943048d0ea17624e9693a1f407bb2e0d28996e49c4989d4b4568652941827b8a310e51c9790f14d2aa58ca5927404ce85b89e1948a98527e2748512d33c21444d2d2cc9581524f87530426d010fa1cc558870231362acad09b1565283d85928c328568874549f92b0ab1461ecac98e33c5985993a9d84b88515a24c24d7b11e0ee1524388f2ec2dc5d9462f67587d0e60bb4ad5112b65c28c9d0b7156274aa87d18e1cc479822a22a2bf8a8ad65992d24e8f828e5d8f72a414c1b46314f20c469471265b9b50925342948508912651c459390e6b387b92e2724d84194613654cab0bb4fc3e8750439763dc4b87d0ea214a5a561765984993a33c1129ca5e7a80b64f85d94607727cc12348a8cf0d21565b8469661ee0241e8391165684909f49cbd)
(br 99
(k 8 26 0x4b44ec176549eab387d0a3ace2dc3f87d1661cc478a719e2ac7aa3e18418c5b8831c4bd92b28a5ac5fd3b3264e4c289da0e50cb28b6534a7821cbb27633c5386d3d43eab20fe16ca188f16649c23e51959286146564f526223ca914e074a50a387d0da3142d84f8f2519530a91c431067a3e23e3c8ab2643d4a98cf072494a691525a1525b81fc630b751c3783999e2956711f6142947b14e2684b47a93b0ea2355914e22421cc51a4608438af93b2a60b2ac8a712e30539139624ce87b326534838ee11e22c2b44786b2343a93b24e0d228cc515d18a3e861132454538c12f43d42b44f87a90e1a4574a506d26c518570d65b854cb74ec4ecae9535acb289dade17a878549452621ac3b8a326e4ed1f0a50b73d46f07f49d130630bd12b21c608ad0ea5345b4b320229d5915650d3f)
(k 9 28 0x93514bb1164b487153286759830f62ca4b52f27619e6985d8d627e558a386b25a1ecc103790ec685da1e1267b87f2a425651ca903b952438f507f1e4214ab0a929c5152d27c898554c51ae1cc3e94313634c4289d0874ec5388b0c25187b88b2641ea549712ba6ac3b98f0fe1d43989b3aa674c08ab25a56851475952152538549ee17c50ca315d0933ad2f0a912f3d49d88f10a1cc17ca316426424ca934c43ccf04ac8d28c538fa07d1e4c50a707927c10654c51ca719e2582b57b28a21443d6524c0d6628ba5482344c8972a4678de0de132a39310ea29c2a49328c8708f276176678d249c20c5195613228e538c215629c939825e87b94725e1ec96864cbd9634fc7a93e5a42488f12e1fc25e5494613e6990f10a03893e54a7625628c7b9160f72a4ab14e2645694a15a14b08e14cb195f28e4ec1ed5329e4385d0a71a420ca30ad3dc6795215a3a84190a1522f8611823ac6296e14b23e15d4b42dd1f1523d4ad8499762f44ca262d29d89d99e31a4b8a754c4e40bd23ea9a9e5dd1313226e6789714e59cc78ad32e878a9a8e1373ad3f16715927d2b11f17a4ec3398213b4aca324e2acb3)))
(br 137
(br 119
(k 8 24 0x978c11a64e49e8d70fe22421cc51534b44e8a50d70890ce2749f24c27c609a22ca4588f0c126c28d1f03dd7127cc697f2aa69c2c89d0da2a49e8871a227a6b84f97a5dc27ca521e9d8498732b449cb318e0ee3dd391621425693643c4285909b28cc282ca3e136688879522aa5e84e96612d2a4629551464cc608851164185088527c0ce4d8999462d24e8a917cad8458a31525544ed0f23e1165694a1520da97869116272a191f10f4ec15256a8a2722f84ea6620cad89f24c236b28b313e13e5092d28613e978429364e4eb09d33246cc38c11461dc419970a9b2e13a569421949e8cca5e2b60d2b394315a4ed2d35cb7)
(k 9 30 0x2a42349f04993e1bcd993914a3d48f88b2b216a2f4529652721269b91f0931ec9688795f63cac8ee13e26c9296b14a514a913724a9d8afa5ea98305533141f4a328625e6145a89f2d665c479431464ec870ce0bb1461a42f9432345a88513211c3d8632aa23c549ee10e699271ae2b4a92ca17c3593b2be1d43288b11a3dc698bc9ea1ec308879422d4998a313e126758c10831a4428c50284b2aba46c3f85285e26e5e92d23e65c25aae93e3d42f8ae90613e9885295a1622749b15d405532cc4496e13e3045a8b315a2a45b44b54f29a4549297b2d6a984fa1e50c2b86f09696753c9c9332ee13c07ea98790d22945a976051a9e22ca29412d644aba152b684d86930a22c368a531459c85044a5a9d8428bb4541dc418f52f40d64ec8743c26c4f88321e2f45498210a8096e05488d54c428c12761ac518a53062ccb747c22c56ca349cc70bf92f2365b83f9ea27c3989d1762766085ba2a14b2dd2d02c91a2b44c97a2364bc5089b11657c9d85ba1e3045985995a5484992f09b27c5945b91a17ace93b0a128a2f5892b62b643ca78afafe46d6d0a11122d47f093069284a905bada25e3fa5a14a4bc9da3eae8608931164b4b79371421f451856a5ea19270931465949691f1592da50d3b16d17463da11ea136528968f5126284608851452a43f8a307f0d649c8f92f25a438d9b2656c21c608b4ae2bb85194a2ee25e498be2ca5c49790614a808548d223eb196e16e0d626c9f11b0fe9c88311b4bc2dd0109b16e6090f5ac4ec24cb714d1847a8bb2cd670b70b188b53c9d83f0d64dc2dd0f24e1bc890f52ecac87f202638499391ee3d4236b697a2a463849a5a47c31d3b0bb4bc24d430569ee22c27d2d20226c4992f07b47c3dd7b0932ec6089ca362f42ec4f51b0a926e26cb896d2844f82917a7a8574a543cb754cd1))
(br 131
(k 8 22 0xc993f1762c65a89db0614ca187b14e34c870bb3aca905dace13a5a8531263ac9993e126608558a721e5e8c709f49c17647c9293b13e49c8718e7a84189332650c46c62aa61cc51cb189d3d43b85d9a627c5155f12531c9d863a5a1ae2f45d9472f61ccb1a1e11b2aca289f26c27d2719e9e84ecd713b17a8787515a14214a26d3b2c6564a78ab21e3ac5e93e1525d8538ab0bd27c8b05da361fc4cd252c64ec4d9ea0f527d2709f33c6996226616a6b87f2f63d42d44d8a546c4596b2a634ca792d07f33c4ad452b21ae2d43fa2a47c2a45688b14a9385d8a99332ac8f94516a33c9d97a7b8758ab14a33c3dcf518231cd1)
(br 135
(k 8 28 0x14b14711f3bc3595b0d21dcaf97b2ce22c998b349c22d530e62a64f92f25629657cbb95b326634c09652de5a4aea9e4ccb18890a32a428d6b2945692f27a9d8979260874d49e8ef13b4ac60a620209467786448927a65c9313d29c2c4ad2561de608b51760d61ecc725e6b822c2dca32943487d2664bc4184e9664f48d8c11761acd10939655ac54d3b0d62ca9791b22a4f4a68529422ced68590da24c850c51de29cbd09305daa625c939662d4b587b10658c5942853d0a15743bd9d2dc35850946126438a9b1e29ea389c8a92d624c9ea76177494a396b23658d3509d9466892b13b4bc4f44dc8d98933a554a28a725e5b93116365c4f55924e2969a893abe18aa78a7afe0b753d6b1356ac2aac2b1e09f53c2c6c0b0a54c97a8e2a69d8af92f4ac2a25d9a25e89a8518b34f4318891825643b83d9a253c958bb47ceb)
(k 9 38 0x8915a10e3dcb51822ec678a98cf2d6638a38f21a22b4b32625745ac31c5149d9d61de5252705a9363e850c874fc6087756412b21d431266b89dab64dc2b25ecaf9632769395d06ba4e29d490774d41dc6f17614351cb389dad634c55a5624c49c6b96e2ce27c35c7d4dc2b42dd3726ca314927624c778b30ba26a5e8bb18298813e9d93653c5594709f35c459311062ec21d4316b24e5b8cf2a67b8a39492a658cd09311664fcc786b92627675a4a12d276518eb17a99a2a13e18e4d87b2e2494958bb12b35c58d6f2b651c4949313b4dc698830d728c99826cb71e44ec6b8a717616e4f851a4e4cc9b9253ac8f8cf1ac14926e4fc1f52727c448d70d209b2dc559de28e5e8bb15a13b27c6b90e1361363dc45a7635d2b0b717a2b443843a5626c67a861dc35c77a4a8a8a9272294b112752ca68f527a0eb2ac568f50f50a91ee20cab0ee1623a8a38832b42c54f0a74c4bd13117a778224eb34424cc51312943c83f8388bd09a843a8e4fcf527a29c2e9521163587b9a217ab28775a4124b11362d4999760bd3d4d30a393924c24d530e6274958ad29e4045d9312c629c2ecb114a5985d82f45987f31a7a8a50f516cc59262d4a196329ea58634f506d0b52a4998b12ac6292d0f63043b9ae1622a4438d729634ca1a4e15628423e53c54d472be59c1fc449767a8d70d72d45e8ad2a42a5533662f4bb8a11125ac3d9832c61b44b95f15647c3396715524c284750f713c5d8773d417c6b16a688989360b1aee57c6326a93851c4487f21c939a627a599330d72c424c999de272554589490ef21c449330a135c284a93acb712b1332eccf46c1473d45ec9895d2d25045697716a176c99a23ac3d45497a14e2dd3318a29e6b84ccd728229c8f97712d2acc189314f4e45e8ad3bc29aa98bd1ea958528e62622f4d346ca19271465649d94524a27d2f)))))
(br 122
(br 132
(br 104
(k 8 27 0x2491313e31c4e8851134b49395128a5b44984f1452265d84112e1ac20e5d9272262dc8714b2ce24c7b85d16e1b48d0f74fc07f2745928c57d5925e1871462949d22652c9686912e554ac8b72cc0aa9465b87b12e5444589b20e16e4f9122724983d0ce1464bc8303596710e4488b24e16e3f89b26e8993f0b727254cb583f25649c8d88326e4fc4993128e41cbb08911663cb59512aa25c5294711e26c9d83d926a5849849a5e5985d86b2961ec4bcb32741b43d8968fe6bcd885baca1942dd6d25616e44c9393725e66d7b27e26cf72a42143d98d15631c24a9a04b906286614968754bc4ac8b08754c3f94d18b59c1d47b2dc478a197616b16c549691d61ecb393e08520c14c9f29a5284b836aca5587316613e09e1fc3d96e194a68b310a2ed1303696e10a0fe3687b1644f9465c8468959131064c4b694d26e1dcb728e4ec3a95325e2cc5c8358ab2246783a86d24c14622c2b8cf5149f24e0f4bd)
(k 9 31 0x12703997aa985482dc56cbb2f42e87b116504898730771e55308933c6988514125c3f89d14a2c250427449a5e5985d9461271465e85195234c3f9323089f8a325e4f827cb90fe6b44e8610592dc27c8915613e44cbb14459451417ca98d724e0c45ba5e694ca9510a22944287f13a2cca90ba1ac7b94d2aa9885056719e1bc504519130fa26c598832c25b93f0f20c2528ab0d24c4a398e5640de1d46798e2e42264187b1a62142a4bb27c31c9d0eb24c4681eca929458c638d311a52c4991623e55820ca92dc2a49794b22635c3a87b1562dcb38620872a4c187513a1fc989131a62dca592f19e24c558b2264710a28e21a65e96333254c2ca8a2745d94710a1c5410713acb49ad05b963332a297b0bd2ec4d87d10a274348a295210e2745c8f735a388eb2d2c882245589b504468bb10a1c45d0a392f514b2827c61ca95145d9632dcaa9690a91651521d4698732e45e9ee16e75ae20da082144698b92da97963042a8a7b9691bc20c6995f2c654cb68690f61d43e8ad176038aa25943485b2dcd08bd14e234a904492e6788512f274610f74c457c389471361529295519e1121b54152c0c205bcb75149c93f2aa684a898f5c4c286f3dc5e9722745485d1472a658ca1a964c48b16631c2e4638a905491226c3e8752825b8b308929c544bd13a518b88c7146504a5012cc596f5149f9632a44585da96174b687d11a3dc528570ea33cb2ab21722f45d8f70ba614ac8cf1e422c598a70b90e2a3851c598a3514bd1522743c9592652b))
(br 131
(k 7 24 0x2ec2c9625589723e689811361e4428a511a264508a715a1625c8558d11ae24c09351d1b12b50c1c96314a47c27d6b2ec4cd270b91ee5695216326654ab21532a468a8a11b23e524a09592ecd319e0ee08734c4788328658c2d8b11c4c692714e0d724ca12922aab08b0ab25e8c70ab25a27ea28a294252424d532762644285086114a54cc728233d3d)
(br 141
(k 9 29 0x8525a5240510c6235451665a44c90a132558751261564e85596729626c5987f2ec0923a8bb0fa294499626885143f89716e35c568a71a621c9593a3b829d2f4fc16216255887275350ab22657ca887b31c1dc7917a0712ecf727a19c3f8a5292449330f72845454b0f228a9783dcbb0fe52d311311dc2d24392b27e1e43193313f514ad0831264d89892e14721c28863132539130b385f26a5eca487924c35843aa22b41b52f26644c539a62d64cd2d2721452ad2b5c4569390f2604468a112e4fc458bb2921fc9694b0874d4529131510fe5397207f1565d9a21562e4698f60f217689966050a5a4e5531a24d42ad6b2961b4b395f2c618c5993314e44cc70a388fac65dcaf8a4a5e3ac498d6296a1869aa60e253ca29272a20c69784bd2b1245157b25a4e44c4c73021129e895883284758a48fe15a22543038a8a4b49c95124c604b88d72ee4b4bd8c0a8e9a8a88389262a2699392f624a508208b61fc968a898e62ca4ace438a495f0da64ca8817c934bc9392b14b2eca18a5ad253ca99a22cc54c3429c93a2f452820cbd2244589c9a215a3449303f945344294c72ec19d5544c0cf906688a70672847f15a2ec959311352a607b1b42f84b8fe688a715a1061fd312be14e4e9811a55444aca15a41b4bd12d524f72dc1dc22cb708910e5d8790559763f87b07f24c35d2f2c4a9)
(k 8 31 0x272584bb93b1a622c4789b047d6b3447598127657c552661121a5691394bc0c628cb387b93e6243f935344aa8bb2e4a919e1d43e84f8f20d11ee5495f54c5143590a1a25989ca8202a96e27ca92661d4458429661e4a1132294272688520853449a87e01ac9c9526896e4ec45879282152508750ae4cc6798e02a92611216e4394224e13c711a6264a90f24cc3dc9f19e4bca095a0a94d4999620b731ca08d31461243487b14221c67854c1fcb7136548af9420e46993327628c4387b19e9a92f0b72cc4bc790c72241ac2913216625a3449f0ea588a52742ecbd))))
(br 128
(br 132
(k 8 21 0x5b8c51660da2dc458b33043c827cc122412e9788f2962cc3049f344264cf0af98924e688bb1924aca50c92a657c898958c950c698a299e10e628a39322ba59857cd1146aaa7625e10545304989410b74ecb0886a9a2769c94721e26426c9d96610a1b4a18d12761544e8ad28aa5868a6e0c4a7660aba46c930ae99225e1ee9d98219246c5753b132498ad12f14728cb311b5353f0b30854358118e28e1a25b8a531214aaa8aaa9a20c9f96d14e146182898832961e4b308d2645546398a34d1f)
(k 9 26 0x428988b32849b04f4c71ee4bca12942952b1a218e14528c438a3274ac94b10a2dc979a23dc5898b1061466294a16e3155d1471b42ba638f22b298a3e0a1594a58f730406390e5292f28e1e44bd2712b6351b26a09b25e51d272a64ccd152428c5144e4d13165294b2ba1b4978c51a64c460a7627c16a9a85195309e94a9a94216a688638da13d28cad8a9935294348d31424e84e54515a46ccc94d4ac2769a92614a14749ca316620c398d32a633c95a3e13529531182878a49ae28e1829381dca48d7262609693dc575591464ac35d2f21e16a9c82925a8a349c9588d1924389907ba7252a1a18109d16e638a78b25095527609f53c5983c84198e4ec5996a14f2d49926e2729382847910e1cc468a51462ec4c93b3dc302164a787728463a8a1664ec498d714a21c4f8992745840e4c715a2ec610f71a62744c96324e276a288d18e3146d1929a8ae859aa618e9c8c95a413a9c9161920731661e55d0fa294459424ec4990a10a1065a85d96e28c368d30f660c1dc932e216e4e9771394ec97a3e0c75742cd1f1ae18e4f98209d16e24d450afa8a574dc9ab3421363698f1065a8aeac607b93a9d8830fe235390d216e2751f0afa8a5a49ca4e4cc2dd1b05b9362ccc134426a1825b8b594326ca089c89e16e698c918a164604c71162725984d4b533ca1054ca68d313e31442b02174ac86f1815ac67942614b08d1192b48bb1462645292f43513))
(br 158
(k 0 0 0x0)
(br 132
(br 94
(br 104
(k 8 25 0x4f82c94309217ca8821c9b8630e64685f0921dc2ac4389f0ee15d2728c459760612ec6b0da0ee498438612b42ac308ea25c27c2484f9766081bc8d1a41167b8851565c850c9f0be1cc4b88711349c5c91205b0c25d99e0a312697849cbb29622c9d8a344cb311503d8ab08321d2b21e4b87707759c9585d0be1bc9395d0f64ec8684d1f43592d0da45441897116519131660ab1825d92610a19c5984118224c2d8a30bb1649f0ab0872ec598932b4b7)
(br 96
(k 7 29 0xda4f9ae434458d309f2ec2254f0ca1d44285f13249c63a2647c9d8a70de25c0eb65cb728e4fc9585baa644c20d2d0d75b4bd86ba862149d91f0449ae57cbb24e2644b8d34bc27ca391e0b726e51c8f93f2964ac248992345396608d04110f2ccb724c4c8fa22616e418b318e29c478990f63485147d0da0ba758b313e5584f8a724e3985d8991668a8234ab14e24c3b89f1ae23c4c84f84494ea19271a62a4f7)
(br 172
(k 0 0 0x0)
(br 24
(k 7 22 0x5586b25c5b92ea087b04a16e459124c43490f18e2ec2e8c508912651ca711e1a643c990891e42ac498bb2cc265130a72622ec458c727e59c7b8550f24f8a090f2ba1d45d94602c9120824292d5047b88b0f22e428a6b92d1452e42a83d2623086913241c214c516123ca9)
(br 48
(k 8 26 0x6325e20c879892da4b8751761dc3dcad04196e53865cb72a2a58568e61121122345ba5e22ca58750893dd430b718e2ec7916608d2b5130a728c2dc2e87b91a15a898870d611a868390f22cc5192615421ea984396e2ccd30d722633d310b716b4fd270b086b90f25e44d8d14b0a7a8a3dd51644bc90721c43c4498119e1749db0a28ab68899473ac368a38d212f2a2a294b4c45140f5470de4c4898f7146928a28b20da5144c5131ee52d711252ca604468f72a224c2c98d12e24a4496d24e5b81acb198912e6154520c56d5f08931c839311321834acb193b1b4514d72c2154870a9a8a7584ad456342dd1309328c7ba82093514ad0891ae112a290f4b4a90d3151083036a8a358d34ac3c9611614b4a691504b9167b96e1126b8a9823e5ba562b4f72ac34c991661d41065b8f716653842a261151d42dca728c1329786f0ea44ca69154c450c2a4f72ce2cd3f10f0ea33c5387d132868868ab49cb9)
(k 9 36 0x2dcf725c338a394e5c820c2187714e3690e2645991308910a34c9f0b72861d4ad06987b0ee29c871241d45694610e2b49350420c4490f1662b4b884a0da314538932e21d43d0a68a6aa6435412ba614c681462cd1f5044c94b07a2bec2863286296699ab09963d2b21e2b4b88b21123acc70938d3156248c52ec16c5198515a25c3389f0971b4550498da30a2a625e54c6796f316959632dcad85b8661a62e5a120e4fc0a990659cad1454acb72c60de628214b72ca5d8655745941d11f09f2565b9434ec54d2d0ae9722b58f0b712f29c8389f1ee08629c7b9722d625ea2b22106328990cf1ee2ec55896b68615712da1ac429650ee6349313b25e2aca194f18a33cc792d12619c20cbb17c1b53150453d0f02ed8525653c504b75749f9d61532bab39992e246cea95b5149690724e58cc793f18e634759430b3a5adf9315047b98121e4ed470b1a824b42e444b1e24c878b743420d252a418e1bc2cccf08d2ac4ad2f176a0856ae2154538a3072174498e614516ea0859d4b18f24a52c8792721a4b52f13144ca90ea12e5c8c71ee6b87d05b89929c690b90a720ca691508511a4f81b4b92b425616e6996f2b633c8a8da5943dc9714e13457485176449310720da224931ae1062e4628a714b224eb051a824bc454f72ce6049da8e11259cc71411d624c698a92762b4448c71ae4c87d0991a5610870106979525b44c8852a62cd2b15347cad873514758752960b6ae85689928c21414616cb728e684c794b4aca98519ee3acb912b1462650d04931c155310faa8879))))))
(br 143
(k 9 25 0x20d0f16d1c4b798514a624a5955515530831763c8ab0771b4759830b934c12eb39532761742e4d30f61532dcb3a963ac55a8230444c1268989793b15625ca3a9e4acc12a22941524943487325ab88f25044acb91d659829d8325e25e5593b19e34c6b0548699510d658d452765acaaa565342ed1324a49d310b73dc1ec25cb705148714a63d2f0f6694c390f2965645ad472aa2ce9d9631d625e98952518a596332654c2a55906d3dc608b399e9f89d8528678872a47114e28c20c5193b1661e5470fe49c5585481125489d14a3141f90ea08ab16607e518790d21f4b70504bb21c9d8ab32428e2dab18a32824393b156a88548994c4274c131c62421ec58a3b422ce0da1ec7baf24acb71832264bdb718924e2dd3708710f2dc575744acdb94d544574bd97114a1743987b312594276ae9ee9899101e96e534b88bd87d13a2ac6492f28e31244c2b2ce5649fb16316cb81ecb7272368518871ee95844d8b13c5eca38ae2a6156518d098b1ed5151416e58ca58cf25e4e4c99a9574b89672a61ed2d0930da545550cf41cd1)
(br 150
(k 9 28 0xa92cc5393f14624c5b8eb2d267c3585495a1d44e885097a1a33e6349f95213e6389fa76296a38d30b92dc31cad0b72740a94dc9daa652ca289728e2b46393f2cc710a92c6a197127e4ec3d8732ba51cd489fa4e106cb854916176478529260724b8639362ac3dc9d05292731cad1711526988693b1a62ac5b88b2e47122427c6388f0c52cc8989b1123dc358a314e2b4558b91a633c990a921ad0889865d4f3665c4a18b32c656c4c95d07f0c513e518bb0bb34c5c4a3a8614a59967042972b4a5e31c33d890f741d0d16b2969f863a762263dc5485bb2e34cb696f29651c59aa622650d275040c68d651c51c3990610a5d8d709297a1a25e7595928a31c9d8a9a1e41c50c548428a99360d6448a993a5b8990891761d44e8a94bcac863a7689828e43c6b19729653c5b54721e97a1a14714750d0d33a2a57120e1d4ac8ba2ba50d3f3042da9788905c95a56cb1849a262cc16e22cad2c6272898b95b46389793a12660845943224aa84ea1e3688790a6945285b4a187b54c3597732656c0cc2ceb6ae229a9ca5e2ee54c979552e2d28ab1992da6782dd5351c25e5b93913a5dcaa95b29a51da908510d2a45f05c96e4585b4b743c0f65b94752c8304dccf44ca18ab0a395d14759d6d3623ad2f0936a41764ea1e2087b8b38bb4bd3f1551ee9d83485b94a2ec6385c4b71fc2f84912f3043ac850a543c1a55d2b618e9d89d27e2b85c85c93e684638b317608928c5d9520da5684bc8727431c5b94a25e55a4e2862767b96341cd1)
(br 157
(k 9 23 0x1250b32a45c8b70a33143144c53f5449383c9a650c5c55513f5142cd1510f44c5143153f0da3248395f24e50ccf98d59c0494a35857159cae84f8871363245999122a51455ab214328d4102ad8330e518439161463b8838e2a8854aa20ae698cf11c60cd296116734d65185264558ad1726cc2a4c915150c172ae9664942cc614bc2a628c428d32e4214e696e2ac214a93dc314690f7132454598b49169884f9312de1567b87b1d643c50c6b16660a5614a1275048716e51c3c95908910e3881cc7732456c4d0ad94528654d8354427c8a8c929e2dd1315614528e388d24c41dcc131c28c3692f226564a59632a659c16e4388914a23c2dcb91820d26389f50c2242ce5b9153dc4e92f62c182369362a250ca90aeaa252cac96126e938548a89ee0932ce58cf72dca986d18350cac9275541464990f2561ac3a8cf0d228a2723d824cad4546355515543c4bd2b2dc4ac9d0691261d4758b930424cab0a331d5f0f741cd1)
(k 9 24 0x8d14e2940fe2942346d4bc9f1461849889d0c90978ae96e1ec8aae25acac99b31a554c114a688369321ee458368bb44c27e714db898a1a978a896e52c4bcc699228a9c99b2aa54825eaea262645394b12e27cc49661552cd1b12f1612625b4c69672b2554a894f4348393943c1b43dd5d226554b392f21e038aba2954106451b514ae90f1d6548549320a91c4a099230a608aab621844bcaea62131575ad0c12deb0860a2a9589781c4a927e2247589316e17c398ae966295412f2604a9b3205d86f2a4c909f20cac8a50aea5e5987b12e12f3dcc112b2e408d2f20c528b4abe10c3f8b329a2962ed1314d2d6b195515d43cb705752b2869795f15c16e5190f0ea2cc4788712e36869cb91762ccac8b094a1663799e33658c5290f49c4ac5152f4fc5742ed2f24c27c52a0e6888784bcbb27c5387b1262d6a595f1722622f643d2f33c1b43f92f3dc758498959765183f851a4e14a979562562ba978792a215352d0f15521e4bd130a09121e4898d15a4758688529125183049b3145ec53d2f1463ac3f91324e5c96e1433444bd9f20e25c5a4c5132aca1a428c7)))))
(br 143
(k 0 0 0x0)
(br 138
(br 88
(br 94
(k 8 26 0x9222cbb2563bc318b326654c498c10f20b42ed130822644b87b21e1534d4a1855a4e52449c9a8ab35224e3e9131de7593e15f24c2785b0c21e4608ef18a23c5089735c6042beaca4e184959911824942acd74c41766b8d211e0f29a875855314518458fa1ae988c10b30ee61c7b8c144c07d1553515a4fcc48f72862d4609511322241508391621c34931156388d30448d10d22642e933182c28b314610e568ae9d693a7613522c4b8b48751463524ecac85915635c22cad6046d1690f412c188d75441bc5692708e3bc6b90f12e30856c8b1de28c2986916635c7908734cb905312e0e24988b05528c4d48391b2d66b4cf8d707d2ecb1869038b02a18a72662d41c55912e758499661421843a88902a916368298e24cc4b84f8f21461c4872e43ac5192721e13e498b33141b45592b1d61e4a988912635cef05d90e6989599d4c54703c843c4f8961ac9a85322c2c97223c568b509f2eccf)
(br 119
(k 7 17 0x4ea1e5084992eb28509ae4ac1ae1d495aca518792dc2dc56a8e0aa2749f24e09f6040bc792e421c499a62ac28cd11821991549883e93a2663493a3dc3f887136344459591a64c4931822624ac51aa22be4c4459772b6164928d32f63b86ba7e2668d834c9f49d49)
(br 104
(k 8 25 0x44c28c2649b10f0822ba34a4e4d4b0a5a146168a88775242d4073524a149c9cb522a649c5b04dada2dc9314925a44c3244995613a4f9d61d613644c369122649c96913a1840c8591f433c52411236ad2594691d65c89f9472ee46c2d96b2a6142678ab09baca498eb172988224b731e459355a43989f2724fca8859a1e4cc9384d9461162e83d9924c458cc19d61168989a9511364984c85b86926633c4795a27c44a5a1131547589b28444c9989b0713ac9d04fd2b226348932625a849c4dad62dc5b5391dd3b)
(k 9 30 0x5a434c9732626e7596e314398398f61a6878c913f28d3b0de10e314a117602da765c4c689618caf95317643ccf06d2ac6089f9311350a31362dc3f9262ac3d89db0658cd71370f25084d4d741c1e42d86b92633c4b8e626e41c49aa643c1545b89d9ae3146795344c1363c89905a1ae4493113aa488787916a28644ca98b641c4e90e2625643d963156304a793316a14618ca787326658c5b8c113a2acaf9ae958224458c516e1e4a114644ca1a4e05a9363c8bb18a0b26b92b10e4c4448991f40b713649a6a44c64889073284eb014c8b1d64fd3b21e49c6b9330a9a764cc7592721e1cc3c8aa0ad4ec9988f2922244c86f07a519130591fc22c43c3c9492720fe3e8b74d49f87b1323143a9422ecb927c3d89d12e3045a87113618c1c4f735cbb9531a62d6c086ba0e56c498c9a264dc3f90f0399ae1ee899530fe26249aca49c16e9a8b514e1ec4b86113a1a4518d7284a082aa5a46c13b24e5189b1821365d858d3b0b625c6097b176b38519a64fa7e2261fccf1dc1694ac568934ecc689f1825ec9991b25a1fc5d82dc60aa63144c9332820aa4f8c289b4ec284a999e08b53d2d44c4ec95a8e2ac1161dd3b11c2b93f0b725c4ed49167226398a714928e1a43a90f2762ac9fa4e0d20fe4d8a10318572b64b4a896b0b62592e264478136164208fe5093e2ec1360bc6922623c4f87f1761422999e09f1fcab2e42844b84ad4f13612b60d331474d4a093109f5241d59109726a24c4f9312b6146a79514ec5256b2dc8d8b5a4e4dc4e454d612365ad130932ec1fcab3acb3))))
(br 92
(k 9 25 0xf2319272dc5149f99e51c1ae8392752451468a7616a5089d8ef0992f4d30a890d22ca11063049b2dc838d71122342f46287f25c5d86091e32412e5e90e2b4790791640f2388b317a2645a8c60791071fca13626842856106b8f25e8c10a15249f0ad1b43044ac4d9421b4b29de1162d436a62ac83f8228a39de2eca485093e14234cbd1923c9410a20bd1a64b8c234417a1e43488514e2cc30ace4ec6d0a113e2a8c11040c2b38b51761de4284b97a116c18d110614cab087a8e2925b843cb7266594b18a3abe35c30a1a1061643e9391322ecb28ab15a6885b8b614295868a760b61e45a93e0f2284759452ca57c958d71564ed3510d13b2926889f32414221d4721e164a293b2924d44f8ad2560e46897a0ab6042dd6517a5ac9594926e1569384b4d127c60453a7617a1425b88550421c9589f1bc2842924590a64ace14f4ec4ed0f0b23246b82aa560ea558b55645245ea625183789b95b54cd582cca12ca18c3e8ad1de1d428cbd112146309851410fe4349888d1b427c608830d21d4569a22ce43c43ca1214b704f87916a508d10c216cbb8bd4d45d8b09310b72b426c299421425e99e10a648af896aa65749a87913934c60a76898469392ca44c4486d07114228628c8986f136594284790da868b2a76165284c113b2c29893e13e6485096e0da4281455108b149514a12d21841b83e96a236368a48d758427d0d1829583f88b09b2262d84acb72146496301842b9490de264c91491fc8525a2b4a30871363986783192e2644389f0de41842976688a383448b1365b93f2b21a21a23088d33c434ab12b2d2388a9a921e49c98109b304508d225628ea987f0e6156939370b727c4d8a9a2624e699de0688712dca8a5616c478a10b226428e2dc7528c5382ac611a628cad12b142678a286d19c1b4b487912e1cc5593e12b51cd72f4f7)
(k 9 26 0x5244e81dcc728424e54487504a309f1164eca98e60aa0b728ca10621c49b04e87713e9d8d6051a4e508311325946bab22929884f850ab27583acab13e3140aa518712dc9890a26a2144d4419532be1ec398c510a22c2c9428983b89b2a651c89a1a142434428612365449f88724c50c224509ae26449d6522654c4e9490c20ee5d8850a34ac5b9ee17a6cc26c58c9d8ef44c5dad61132929d97756444c570d763c31cc91131ac4c45043024cca1286585372c64b44ccef1762f47b85a9ae1811f44e93313e4b49da1e8996e0f72824cc9f0f71ec968571cc44c968bd0d21cc878d749c13e2c2a983e97a2ed1327e4e46484e4f756449c575131161fc879ae1ae3dc4c8a7292778c7256af84992709615c3a9530be1a43e87b16e4ed4706993e20c319530fa2145e8931bc2764f956608cf17710e2ec64a8e1d44c8c108518c3496702ed4314327c9b09b324608ad1165ba4e4cc4187b1672ac4985699e2cca980530c65b9367b821cad09b2dc4c9464cca98930f733c28cab099304988b34ec0d23dc27cbb18e1f487a4e4cc498c116654c678e617628c9897a0fa0491c44cb3a0fab183e982262d589a9530f71ee1fd5f2142185ab120fa3098b2662be339872dc2dc5f2c24e424c4185bb16264adad61262ccb58e610e13e5993a0922dc4984e8fa1c41249b0bd264cf5941632dc4d8732848d8bb11621433c930ad264608d21325b454c1a42aa9ea18ef24e19e999710552ba9b853c414e4725414b45fc184b48f72b421d390d214f4e47d17f2e29b8515350e63050f03dd45262439929da260c927c4b451cbb0ee2644b88b17a4dca318e226599d66889d9511371332dcaf87d0b516e6b96504b55911a6a4c48ef31a544d72f426d7b07f3dc0fe50c9f8c925a4d88b0c944d270bd03896a575591ee4aca887719222ccfa760bd44d0f3041824d8ef21a4d4368bd03f9827b8ad0e225c9905128c2ec871d633c79)))
(br 150
(br 92
(k 8 25 0x26ea580a2a38b754442a4e54c304d702894721e4d4d4aa2b186ba5e08908927c6996e89826cb71561896d2b22a2448c128e21c6287312e5b5971a62cc4ccab06bae2978bb1c426444c716445e93e29c518ab10e20cb18bb1ee49c878a52b20a55fc5d8e24fc9a9392d6c08608d49563087b83a93e50827ca133c6a4cb93915b4bca496f28e2266b93f2c65b54113909b16622c508993045e9552a258c8783d8a90f25444c8b50822849f16b26e54c998a11825585099e1424e5590a12825443f1130f23dca513718a9a850d830f74ccad9591824bd470c12ed4f06d06d224112c1a8e59428d6309796e106a38b321449ca88b316e2b2678851d62d84f95308b33d0f10f16d20c558d210e0d64bca193516cbb0a314a1843695313225c5496d26a2ac438f61465e9a221e16750c6ba8e2ac51d331d649d07)
(k 9 32 0x4bd392da176aa93f0de0b3ada2da27c7144c879550c2133574938c718a4e431d410b73bc4b9812945fd950f71a449cc12a444c7307f58cb895105b9121bc4bc2251312f29625e5293f11628c2eca08a754c2ec6124eb08691336543dc439375441263498217632a978b726e49c638de18a2ec638b527249c458a310e4d9632a40d24486f6a43d8b68bd0413142a93516a31c16d1c4a91462d44d96e1d4d493e6b86b8750fe29c8988929e2d435c2ccc124c1049f2a24c86b8979de4fc5d86b12e5749bab210e05a8aa9c87f10a2cc5e8c512f3047b97f2661cd132c6294a105509b49c5a8730ea2942a4691275643dca126e1264c9a92ac2843520d22a4459272724d9ae624bf9512c650cc10a128c544f712f50443d5914aa382ec208598d28986f27e352a39d629e3dc9b8b72ba1365090f2aa67851ca19524ccc18a11d683822626c558aa5b4b52244d87f11e22c7b8b30f627c678ab1262842dc2b26641c1f9521944c8ac8a151c3088385521444cbd0b70832242e8c71665c4aa9471561527b94a17654c5589917a1aca388225e24c558156b6ad633ca9a7258cb89550a943c5ad470a94d45ad5117c2d49389390a398638ab0852ec9a9d610643c690b68bb44cc115325cd1))
(k 9 25 0x1469f87b8a14ccaa92b28e226979a120e26225e35c9b20ea48439311ae1dc8395549c58c790a3a4e4c4898a52565546bac21d64bca3a1e2960eb15d634a4b02938a590f24c1c43288d2920a58c2c08aa6b8ae850aca2f46bab2071574d295905526c2e85a1ae0e27590710a1e85d9332922845b9ee33c2b2256c897a575311495555106900f4692846b94159427e4bc4390f2a249c9586959433c850b2585311311841756d0ceab2584b68851352b29898d2f46349894ab482dcbd11251cca95d10a4c40964392f14613e5b9421ae5a5350a5aa24983887588519e50887926084b0ab217a8984c4a12a26049b14a5a9520da27c1ee33d330f750443853d5d44c214a3a4e302544a0a92142878a08b6226928a78d22923dc53d5d4c45745d8d72aa9789884d9425a95229e1ee5e85eab217a429a128243c6b86d0b73ac4c55d2e295828e33ca10835244f8510f71122ec998a512e51c712a4b294141cb909596e1ee9884d92f1bc166b58bb25e555270939512e498a8e32427cc08b71dc51c3dd3324c8789b87b8b68991722d45d8c516e3bd335249585ba1e26665c4cd6d2d297897a4e58cd70b5aa62a6142524599554cc8792b2d65b9473ac27c1ac2dd3321e49d4b35c5396d16a0b437b0251cb482cc5387b3ac7d0a917c3992f0d225e988ab2f414f1369985093143c21e758d7224b185b9920892dd2709316e3243e88f29a53c6b8773dc584878d754c54cbb60497a26608608a797231c598c51250795acb093f2c61bc9a9270c127c43b4a12e5a85492631a5347baa629453ccf0cf1723046355305baa61f854c5524e584ac96a2c2358cc8610d6c1a2606b304c94e449c192548b2ad2439333521f439851cbb3ac564aeb3a1132247b9271263244b94a10e2a8348931b419254a622ca1ee2ed3121e3aca39820b717a9993f33a44cae8eb15649c3a8c913e51c879724e4d1)))))))))
(br 154
(br 120
(br 135
(k 9 35 0x7793107f26429c29d590d660c3f8931692746284c99e2c42dcd729e54d3d0b70a8a5e6048d9432d65b4ac945098aa2af9262be54c599420934c493a8e2a2288990a39765e8b109333ca90a124e9984f559159264a29512ce2c4c19712a60a32a4a88b317a75a3e19e2753b045abe2d4bf94323e2ccab8498d210e1a53b1476244e8a32a212624e9d95313a344990b12dc2745d99e16e6ba2a0c09762dc4a8b116627c47c633ac565a714253c3995f0fa534488d117a4ec2f49918e33c791474e40b129452d3b1a45a84393255c2dc2c49958c264390692762a8284a56643445909312f4e424d3b13255c9116d0b52645d93a132a881465292f166534678991624ad390a5564418931763c82dc9792a264d740413d28e54c9394e584ac89f14722cb18390a650c9d95228c2c8a9ad23443c89d9665a4a928a53cbf957286144599313725344696b2be5844c43ca4a6241c9672b22944f92b1465d854ca38b32561e44f93b1a25491f16959c979891464e8610bb16746d390b31692748da6612b1e45b98e0b32561847913a5a4b0931116494cf03f99e236538d126424c4a89f11e244a18a30b75a425cb188b564644d4892ad21cc978792b23481a4a95849983c91b19e53c9992b079564bb0bd264b10538a111a1e44e9472a42a4390bd2ce8f8549663449c93305108d952c192b28e5c45e94d2d25d85b93b2d21e4c719e1394acab94516e16e548b9a7652c1fd4f1394cc2ed070b74dc9e89ea624bd59544f5)
(br 131
(k 8 29 0x9da4a2f4a79451431ae27caa8a511b1d62a45393d16a27d4717710692899a3ea488a9321ee938a496726650ccc8e60b1524a192557c57ca38bd18a2869d89b24e4cc4eca928ab48d314713e2d48d8951a247c5e8a2a56a983ac5e8b55244d8314d71d65ac539532da46c558d31a22f4a905d89b18a758f21762ac5a96d12a46ca50d72642a54524c3ac5d95f0bb35caa8a524e4cca18d32a6ac822c628791321628aa762f42c88317646ccf11f2865149988b25a1ee5a54325612c478a72e634c998572ec5a4139562042f48b11b1e46949929e4b4a2a8e1262c5532762ca25cd113627c9388f8bb31c2a46989349447c1fcb133cf5)
(br 138
(k 9 28 0x29c1ee5e8d12ac4ecc709d2dc5989e97616a276639ae28c629610f2488ab2f4c48812764394313b34c419712021fca98b312731c4989396e2562f459a621165d827c558b218a488b73ac4fc938672760b27b8b7146544b509f16e6b8998bd33d5906b85b96a25a2c84197a54c67ab22741e4a36642dc5387f20233c5d93b0792cc6389f1a20d216a559220b73dc5d97a13e5194102453b0bd2ac4aceb0a622ca187719eac8872822c89213e33c3dc1f49f19e5e8ab13610e1fcc714e1a659932166156245270ab22c4989599e2dc47c939de166a38bb0c535c2f44d879161059166244ad8b71d693893266ac84cb1216a6b93e5885589f11f2d43b8b5a7613b2f5752a624c2ac3dc594c42d49b05e92226cbb14325a35cc716610235cb708716e1764d8f213a1e45d8c701e49128a2ac5b92d14e2d4a30b7204bd3ac2d42dc418bd3dc5d89313a6885d97128e58cbf84991f26656ca3a7617f49ca109da4e7b82c8c535d670c514749c598bb0a135c4995316e18a2f4aca76122e682d13a0fe3ac790796642f4a08b530268a7a1ae1273dc4e91b14e2d4a196b13b35ca99222842a8931662dc25a4f85917a2085bb3213b28c3c85597a50ca98d312626c5b90e2ec1ec17a2393e5641f4ab0d629c4e89b16e23c2cc4f92613e6b9d62d6b296216218e5588f17a3142f4bb1a62cc2766393624e404d10f216634435c871433ac5d8831a65b875a8a17628e5e8ef3dc4ac4ec912be5b4a28f7106405530af9ee4ecb98b312b2ad310bb1d62446b9263485e83c8b11561fc968932e22744191b1764cc9b33d49)
(k 9 35 0xa284aa762ac409572d6194958730fa4c4698990952ec5a82545b9710c61e4a531c2ac5b90e16a294638b31326880332a21c4bb086b487f10222c5897b1d67a85316a082b192707a8a3a561fc999764fcaf8eb24e3bc5e8419a226c1334f43d49d14a26c759270c2b492a292538a4aea1ee508b30bd15217a35c4aa923ac598a12c4ab0b39252ad390c51761fd2d0989ae0a95dc4194d2be7b89b0ee2f4598371a259c5753d142184a8ad210e28e6b8fe1ae3dc5b0bb0fe5883fa3e7a85d8d72d45d4589d623e35d2707f16a3ac68a721ae9987a8d727225c4e8bb2ee58c3b89b1d69696e14724a5b8f22651b1010aa9524ac5e9251ee5649d8f528a9899e13d09116210e5e8b70b71662c434aca2d2d889ea6613d2dc9b97f2be59c58af62922e8348e67a83dca9162314a50a90af952989362622f4990bb262314598ef2aa928544bb1e4162558a3a4a2dceb0f51069685585896e2d467a728d852ab2166a2852a7635c930bd04d8b72d2558930bb2a2af8d11a652c14a1ccbda366794d1321225e93f28628cab9474c43c8a99d62c4938c507f4b49c94f2b203392a4cc678871462d4408992954524a9789f))))
(br 128
(br 138
(k 9 27 0x1424f4a11a61165b96b18e1a44c834d4951c9985095693893b12146bc8284a3156594c90b717660c4c97126654cac88355c5985b83d09919d49c488b30fe50843aa627a49c690a14cc24e9e95624e314559ee4d82845bb065c4318b614913293a3e40c244932720ab34427a59849ab216a22cb707b16e6285b9922ac539361929880e25a97f26c5189d0aa6d4a993126e43ca193e1492662045396a1a49c8791462b481922122b3a7618a3dc2445aa626781dcaf8730d22ac69a4e6642dcb30b354c5093920611618a2cca3859a661b45a8a726c488a795f1223dc9e97124e1a2c3a9212255859a629d821c68a762042c8c9116664930508910ee4d99e26629216a5096116e938a4a622ac81845a72176274818a33244ec9327cb1028eb9992156a490e28e8f93316629248814e9389d27c8185256b11e2ac4985919e55c9c8b71927b8939a22e6b384e9669d895a62a2827c508508f226c69abe0f221ca296e624348489a216e9c8ba88b27e638b30c1aa657c6309f9221682a9391440a1324b09330a24dc1e57927c3dcc530e4e4639710d22cd03021c40c9b21aaf9892725a88b19231c688b30d228c9904396e4e51f0a111e23423c992e659c9b8ae83dd592d4569372f2514ba858a724f89c96e1626291f1a227e6385897627e57c4f8a127240cb30598bb1e49b33c50c13e67a723442723b96618a5b97726e0795655d1872865e4989890f26489c93f13699a768984082753b13b3dc1dc552ca5882d4b128412427c5903193e2844b83d9364e4b510e1c451c9d9921363988d0de20c21c518970fa2449340c284a709d1a43dc8b09f31c31cab147156868bb1750921c4b186717618c458ab10e594148692ae5645a8612dcd7)
(k 9 32 0x29ca28b508b05196a1fc9f15a1626889d96631c5d89c87914216cb749c05921d4554cbc84f8a51622eca1953062134c90a7942a38a281769596e9c8d207b2446492b13b2d5330a12b24ed310b5262678558d090e1a44c8c92a61566382755314251c64864a76264950559a23785296e13a5985985a8812dc2dca399312a324b1937266264599a2544a98f20f22929899e8f8344b51221e49316127a2d416e4e9270e6124cc8811421b44a8671225449fa8a2929889893e9785b84c8d30d357c538b3524c096327e05b93e938a5116254638c51662729797129a5095319e2ac24469126324b2a1a13a13a938c918e574458ab13e6b82d42d4a31ae23ca489f0921a46485a9561566388b1a613a59961514568b10da1e4ae95121a3069da062722842dc978430fe29cb509151ca994315f4dcb1849cbb53c4e46d1273dc2cd3319e2ac244690992946b8c927e5948189326cb98c70b20a44893a54c8f97909233c69855116344ac8604592ec3690312f13247cad0c917631c458951845e4b32ca12f514b08d718e25e8187b3023dcd48264f717628c688b318e47d3303c8a15d4b709f9326784c8cf1242b299a765a85b91f11634c488c71a41592e6ba9332aa5c4a68c947d63027cf75154b06389f116255451762dc5cc8689f24c588498da16e3488fab216a4893b4c412a5b89f0a2abe5a9652c2938ac8508ac8910d28f97d5d447d4d07950cb89412d64c4b082dd6129a9d834a8a49d5d1316242d40cf13a5bae6508bb0792cc4585a93313a6898106893a5fc8788f0ce136698b34ec19c5d8f72441e45090d21c126979ae1ae818c70ba87f266688cf1a62444a8c511e1a24cc9f97615c16a50887175344b70b31b42644a9ee19e8185b98e8f84bc7711e1b45d8b11162cc3189113e345274e513))
(br 122
(k 9 32 0x27246c4c51b24e5e4928d327e59cad983146584978f72a55f1020a32e44188d0ee1f4598950e2204b482c44a92f2ce60ca38a309329c6986b97a3dd5f10654aa2152998678f20bd46d1f04c55123e4cc5556415230a2611644c8f8ab0ee2044a8b717a2a4a10bb1ee22c9e93328e2f43c851102a485d841952968508cf5144c8c720e2be0af84ea5620ca293727c9c895a6654c5eaa24c4a59791534f42cc4e9394bc2cc4f52f51c2c24dc51967544a992f34e2652d13b1668fa1e15255896a9227a2c45982397617a3985d8ba1e412ab385d14a2e43c87f4e4a5a361472ec1ec23a3647c5593b2dc2728d8b30b34bca788d9624ec5b95914627c930790599551e43088d2fa5144a89d11f4e50f15152c9e9610b20911e52f1324c49f94933c16e8d95726653c529312c617724e5ecb72624b42a93f2ae4cca925621c9d92f2c25645191f3dc3125989998e20c7b92716e899a20a9244968792b227cb29131b44e44e89914e3dc9694717a2dc4b46d1624f4ac9252924c54114b11f2844d8ab15228ca086d0a3296309132ca46d03)
(br 138
(br 104
(k 9 27 0x19227ca351c3245195626428c9d0a324c5b95309d4ec6781568f8cf12e2a97a2ec4087f2e42092d13a41caf8a10ee2642849b1265884c8b907917243cb12a620c4985c89923e1dc4dcada7675867ac607921c4d8831221465c87592624e5085cb02c1858a9e3e81925a4a316a939ee09a2d43589316716212e8f84f97a17a6785892b13728d3b0425c8990c927424cf713b2442644393b1772d24ec4f94656c28d910e6192af8c89730e62cc4e8ab2beb08bb9ab0e6b680d25bb4e4cc3f8ab17619c4c97227657c3fa6e09b2ec9113b2beb38319473266e49b8bd2be4ecf749c27c5d8991221fc2f48713a16cb28690ee2664991f0b39769b8518b13244ac9ba7675858a36a4828e9d8488d220c5d89da560e6b184897a0b45089904749c64a9219287864b7a9e8285831264ecb387b813a5191b64495a4e58c204959d6a48291490940947593203f8921365ba920a45e94719e24c1c97115a2644113b1a451c678b72f23dd610b21462f43093b2e5452261620ee648478770e2514598ad1627581dcc95e42c4519321329e8a491f25a2f44c9ee0b7324e4a2617a244b9047c912e4cf04e9262f493949172b4a82056a3ea789919e57cb6861cb88992c428cf71562745d52d15756c2c51f0f71dc498914ec3dc2743e8912e6594c48f72825145899e16a31846d6730e4987bab61225cd71067a1e28c638b528a2c53b067aa64ed3f07d1222cc990930b34ec5ba3e0b759c63a668989585887917612648a3e0c69d8310bb16c3b8c722675a721362ec1222d56944ca389d8aa0aa2c817689abe2444c9492ae1fca39922f42d4cf11349c5585094729224c44d3b16a2f4559462a6758264bd136144268bb1662c42a85d0c71a45baea1461752c4bd10e4ecb91131422446785913a2ac4aca318416a498772a633c4f8a31662dc588488b50725084509a47c1a4bd13a122648554f531)
(br 103
(k 7 27 0x1644e84389944cb488b15655c5992b13e3d92e4acb10ce21c4d8a716e434988124b11220de27c298f2234a109a0a65e8bb0b51765dc9ba26276b38b3881a262f5450ad14f2f59d15912b26e2ec9d962a882683094259c598d30b62ec514bd50414c3c8818a12c4ab91b1364c45686520e3f84885386222cab02d44128e4ec508a72f22b53916e2ac329072ce162698bb47c1b440c8f8a10de204ac86517a504b1524b909f2267b893)
(br 100
(k 9 27 0x2a2284638911062ec759650f629d5f2a616255844d5f2a63dc489591472a62be6b84d95658a060eb40d1f027c4f13a28c4c94247ca3a4e23e27c459571ae5b84f8818a12ae4cc4188b35c5188f09b1424ccb184f93a22ca886298129c47a7651422c4f95613a29c35c4d946638558a754c0aa4f8c50da31ceb0f228e27cbb013e409622349b09f1e42086d0b131403f2049f35c5585109d93a508832dd49043956504538a124e8684f8409590ab09f2ea21cc18a793718d412c41144da768184596e1228687589a59c5384f9492841e46909f2061e4868a13145d81fcab47c40d132e428422c9990f132565030c613e9f91b23e1dc610f626c3287311e136488a48c6264468b90931e40ca488611626284daae9d85c851d032c659c999430b61a44796246c8f8773ac1624ec5cabe47caba56142082524509627b8244931424aca70818b3a8e5c8eb2ae3dd531760da22c4e89b1ee0b92449f2ac24c50a1a1ee1ee5895330e2eca091f44c24c348410ca29c419130932b41a47728a234a08a123e5b8558bb08726c538eb31d3907715a10e4e8c71722848f84884f93a2e53b05087723e24c418990b24ea7a0da4ec388bb11e2e45249106d0e22b5711362ac5096215a2ac4c8539262744189b09218e3b8a10691761dd2b22c524458911321225d8b915655c22648a1a1163493d0b731c1ee3b89227a8f8ca0bb15f2924fcb11ee1d66c45d8d38a32445b9475d4dc86053b5c44193e1428695710d1a42445d8632ac1424e98e1620d69da2611335c7589109126c538bb2ae21c4dcab24c29d1f15531)
(k 9 28 0xb715658c9baea6d4a993d0ee1c44097d33243c508d714e2d45d53f0c246cbd22602e9222d44d9561fc3b85694e2763188b0632765b91314f24c6902a8611648d87112e156568771425448987216e26c4e949256598498a31564c89591334c0d222c5187f2ac4984913a26c4dcb32a21dc5b97616656421c5a9a63dc1222c8aa274b083b8bd2c222d6913b0911325e93f0fc52451cbd1ae25c75828c552442644fd5962434c391275a45249d0feb582c976292498b71270f626c598ab07225c4587d16e5093e0d20aa508bd0a347c27c084568870c25e91b1a626c0a65e91b24451d2b21e2be1ccd70d207d0ef0a30a657c552443897a2ccab0fe0532562a9420632448787f1de21c69a3e588ab858a3e56c3faa614f1fc27c109625643689b0ca2b45e96e14647c3bcb72062cca9850ab210e2b2538b50da2b448a7608d314188818da4b42a87927c1849d8312b2264508912ac4fc28e4893e47c958a39de27eb383703b07f0f626c328aa4fc4b2b20964b83087d2cc132818b316b1f44891b07e4fc2d88b14728c4ed671b460c5994318a5243f91f26643c9588755c2cc4f94e13e2ac9f8871420610843f10f0dc23cad2ce08e34abe13e05527d3b1663c81549f04ca061f45095607b40c308f234c1e427c871564584f96613811e3e8a127c438ab35c15622c4b0ae35c778790f616c1ac9f2be3189590f23e13e758de0a34ec306c3a5635c47cef2dcb14e41222c49ba7649c3791f0a32765b86ba0621ebb9b905a8fe3bc598ad0caaf86b97a8983489f2ecb9))))
(k 8 26 0x818993145d8939130910870438da6b8a1244a92e229460461314638ab1135045b8791492ed390a12e4c90c568415236a5a2b2264558bb5445a8bc8f74c42be51c558b954498869142176998648a8976284ab9261ee5e5a11515041765052d1261ee9c9571d64c4a9344226308bc85e93907246cd09412e4d12921025a931087887292694c093720e5049f97218a9691b1ee4cc2e5132844a99e24e4b40ee648bb2921b4308a13426046790317a3ac9992d2a2b481352d504152a897231565)))))
(br 132
(br 103
(k 9 22 0x1511e21b49f8910e6504244a487f24ca992b1522024acb4a621364c4d10d11262ca548734e42eea7a0667c2a2594bd14a60cbc8ab0d30b292e3154f0ee24d031360669f85c5875244c4d12020e6598a4a6ea28628bb13b17a31410e5e9a64f85e9020bd2924fb061a6ab856ae61fc122a485397a1c45685e8ad1b42f53b2ca2623f8244930fe595571562e4a909709f34c5589340c4ac2ca5497a224b70b92cd25062ae216669a5a1a609e5986b0e621c4995a2e45386308534c24825c834ac398b30f25e85757b14753d49016e44952a28b90a92cc248ab2ec2cd3920212e06b06b24a5693b0fa264bd24c4187313a2ac538792442a44492b17a2441dc5b93925a15243976274528b90a916e1c4b33441ac2a41472b4bd2b22644087934c494c525c1e4b3059aa23b8a890e2a26882b89708e5644986314a55859a0281a3e10e0a92f42249f1713449697617a418af9721525996905dace2cc929312823f85d98d12d21c9b0b32a625a68a6e2e647c9683d4b29035ec9d9312cc5ca7215a6984898a15215a5e8b313a1fcb496e0da4ecb984ca3e40c98a028982b4989a20fe13a898a51025983727616653859cd313a17c5390e0b31ea27d39122404958f20e24b8ac87f13a29c628a51cc34c6b0d308d1a62a4bd2724b42a4b314a5d8544489752f6564988f11661e4bd13a2944c8226a997ab3834c814b4494c527249a1e0b70bb5ecab8692a428ea098a13e958a6a1e14ab88448c240c20c9590f13e5c4bd0b72ac2f53104f04f4c4b303694725aa08a08fe23625c96a0655c4b53924a5345ecbd051c8516c3f89f4c44c50f2e45242052d1e428e428b4a5616c3b896a1e4e42a4ab9262be8184697a6885c8711472cc3c8599022da9888797a2064b862ae24c84185513e29c818932ae1cc628b30da5b45584d8c529240caf9391564c8974050d)
(br 123
(k 9 24 0x14129213e2b45d8914fc4b4ab0bd64c9c9310bd3d44d9831490c69762445253918ca383193666c5595215a28cd30fe2a21769f8a318a4b43f95727612b3d4a386092628c96824d934fc1dcc527c20c55ca92942a4cb95f29a1d43e89d18a1525289b1765b828ca91265585495a1432965144ad4928e7a851a7e35c5d9312e41525d8a313e159524911971a6c78b892b2ac4982e4811225684999b1465a4db9272869f8a18a31264dd471832866b97a31e314418c10c12ac2f4a317207127c32e4f93618c4e86f20427c488810c21bc5594a15a49a06928ae99209caba2f6a38bd1923d4809466895316b16f07a96e518418c52d62ae7a952146648c113b0b728cd314e1565d8a28d317653c5155d2fa524acaa618239821cbb1dd2b12629e9692529a28a16e788cbaa2176a09250bb5242a45152b2442a45d95313225c5149131428a5d925282cd81b42dca34ac5d9a65e81455ec7a9392dca687728c24d530a31fc4e851851a6224ca91534b4d10631410a78c6a895624a2825497a1266985c9a240428c9b98a3050347c4dad24394f0d752cb782e50357440c83504538a084295d5b4ab0a349c2ba136818d34ac35d8d27c57c5e96e2563482f441a7e5bcad93729657ca78ee10128c558d729664ca389f19317aa18d3524a984389f2922acdf8b70ea57d39052a623f8548d3062a069caae24c28ca189b1a6087504b08bd1d44084b93e2ac184388811525d8d114717134421cbb2725b8518d764c584b88d355c2f417aa097235c494b4324698a3a86a685d8168ac976498d32ca1265185d94a4ac5c503147126558b8a5a262182b892b2dc2ec6b8c12fa5c4a69652f440c489311434b4b94950d)
(br 128
(k 9 26 0x62d7b2ae54ca88874ac9596e324598c113a25c3f95729a4ec488d189e2a6439a2a2862a06206b686282ec872f666c6098b0c640d2b087534bb85d896206398a29565b45dcb365c1822dc4faa65945195b2e621ca793b2be50c254c91570b309b0b728d5709e5b42dcad1922da4fa8a3044884891f33e5ecb79692ee4dcbb34455d4118a89821c5ccd12a226447d6d05990a4d861553314afa8a053a3e5444c859adaa286d1366acce95f5c4c781b4598811121cd450c659c48897139234608c540d1b0898a312a27c9d95f5146b89728e29c5595b27250c4d9511034ad3f08f9730fe5b4af893226a284d84096e599432769885985b9a22644d90327e09946d4d1221666282da8d94b2ca54cd10d12549f903276608b68b31535ecbb1031451823145392aaf94313ea482a250d710b354c538c50850b74ed2b0b71ac2cc7312b2ed4514524d0f24e0a48a72ae6f4ba90f31a4e43f92a25c214a311a0a32240ee418fe528519922ae6896e29212621eab8b71dc52485192628a69131a216c6093e2928182fa819712c2594b493129a2dcc127e21c4f8a512a50c5188519255814e26d4d2625b460aca654b88ab05290a8d8c52722daa497605d863294539930bb1cd490ea4c4af8be95644c2ce428c50ea57c9c8518ee5b8d1192938a4846cc12aea68730e22945187910207e89840a4e1d42349920613262881a56292265590815042dc958a724e1444b8611761d4518a50e2205312cd0d)
(br 143
(br 91
(k 8 31 0x930921723692e5ec6297a29c5282249da565189d22617a5d8428bb144274691511e4256a080932b495951146a090e17ca78f50f244c3497a184a98bb05191218cac96f2da5cd2b12b34c5589319b2ed41276274bc821d2b544545495145252d0b62a2274448a314a63d252a40bb306a28d32a4710c7aa657429d2b0e21f45289d12a6e4ca8ab2765343aa6228e1492ba439522742b52d0e2224928549313d4274a53c45245c84995a314b305e9761d4898772ae05f20d2b2762ccc10a913a2243a93b0a9544558549ea1e44989598229e21c224a50fa1e43492a2e2ab92d29a3c489a720ab2ecc90b32a23c4a099517612d2a43a8d332e5747aae25cc648ad1fc262b8855c394e428cbb36208c544bd2920c965c5d8a895a4e49d9495140438fe11b06156ab8568ea2eca88574b89765e8a38bb2242cca9a92bd8449534acd1)
(k 9 34 0x630631261bd670c25cc3587f26e548570ea4c4408ad12b3441a22945049595228c870ce4dc2a64dd7118c69d130c51d49294d2ec5c4a094d0ea21c2a4931a2818122819266981bca50a5926518990ea274970ad18a0cc3194d26e1ac3f8c90b99460c6b68c532a5349b97644c3a81188340c40c571a61cc4c97212660825cad03a8a325c1cc672a62ec3b92611c958544bb21c1a42248712506128aa892d1ea17c3396508921c9308314634d2b08d043aa6574bb08e19c698f51651a41bc44c7711a55c518bebd9521462b85244dc47244328790720c43983792e53c2e8244a324c5156525a0ee928378d21d6448959a6628244958f529a2049886b28c990ad1465c97a17608d2ecab93b0bb14625ca089a5e83b8bd3143982f45d13b204ab84b0e6958c10fe34c648a989318251c6492a294a704490e1c4ba91b0de62ca68ad12e1ac519533455108660c369730a64acb68731060b5a06a88c610a25cbd12a17a2340fea89a224a4b92617a344750a93045ac648971461c44a8ad274538cd94a08751c9b853ae65d9560ee1e44a87f09d952176a892628c1764998a1cc5bc1446f55c18a3792e176698ab0790de344bb8711a62b8544d12a65cc6283c8bb29a2e54f14634d470628973ac2f94f1764ed2b09329cb3))
(br 98
(k 9 31 0x9fa920915f4bd13253c6496b04da4a184494b730a5d48d8a4a8a33ad98ce98f296be853c5152b1456b15726464aa22923489294924c2fa5eada1614950d0772925d44c96d10a2545eae621e3244d94f2264ad3b12b1725d4b69492d65f50315727e5245e8f12969689d9491122e42ae1614352d2a24ed5b2263c4a792b13e52481ae22dca2a722265cc27d4f19d30a46c8905e2a2299611360d72725c46495156c7709696756d6f2765245b92b24e5154112240ca58b3276928a29126d4d08a2b225e44d97d29e4fcc69852ea49c9c8b9a1a524b096d25a0714b495a821526085e94157478ab227e05352443d570ca22434e929831a626ca79412364990e2cc24c2cd2d0d254475149236958789491264f8c1895a1a524288b327e24cbc895ac243c3c92514164460c5152506e5049fae22e2185530b9a5649d6b0d2256788a7a5a5e8269592725244896132a5f4505270d21664991b2a24ac6994526424c2f51b40d4706155d2da2ec6b899276324b8967504ad92d28617a8990f12b54cd08282b693b18759ca1971322a292727ea88498b31720a25ea4a2e24ec3592b28e1125b885126564a090f0c9514c2ac229e50434c7125a2cc4fd1327c584a88c928a46d030879271853911b0c64943788d96ea4851859c5b94b16744ca323614630a825e4928b88e232428eb0a1e16728d590715a428c214716d435c3896125aab8518b911325657cb898d17aa090f1920e2928a2172126172519571aea0844a4a2e23c8519572a451d0f25c2ec3b83889924c4d8891721a4429031fca48494340de24a499271b4a08972ae1fc5d8eb2725148d850d0d2568795909f926215470a488793e12e958c62563a83197612a9d96e21a4950306321e1d4ac93913e49c57d2b174c112506327e6843495910a51cab94117a514494a3ace4ec8d9272a4879393c565)
(k 9 27 0xa489faf650cb983583712e2449314309327ecba5a1534fcab04197a13686a3606e95868c95b2e4fca30a32920369fa4e15265cd30214930b22f88312712c408952cc65d0f0b3294434549920ea21c2365b4a798720cdb8a31563c59d2f6a284ac39574b09712825e854d6534417a98a4e2369f9390a92a62745598312a5acb898f13e28ca1a9204f87a5ea4a24a60cb394521e1ae4c5531924e4a098f27e10aa49262565249293712a29cb315919b25a43d4d1a650ca88b291b2a42a4699495c4545251491274b53f16129e244594d105b5c4c2843d9724e3446088d12225a5497b10a44a1a15234cbb9275cc1523449f90e2cca79511ae4dc930872a25641698329a46d5f12d1260de5989b93e21a699511d44942150d1a25581d47711a0d66b86926e24e5686712a2a655841a861562b8469661d6494234d115250ca993727c53829ca925a2e8a986734c2824c44f9523446990e0b3a1a49435c2f0d25482aa4e4dc49c6708734c34c5708d25434cb314e4097aad84e45b4d117a54cbd95110f4c55b0c62ac8d9732be21a226698d12e62ac8d8631364fd4d11b5244fd45049aca5243499715a34eb985eab24b4d090d16626c64a4a2925baf227e1a224e59a9234ca295310613e4984fd272ce54843a1e28a8d88da562ca21421cb8a5a126a684996628224c9292b2f649d831611264c4bca928684291b0a94345389f2ac112b294d29251467437acea56c18a6b1e53c49487a5a2562a451054a1e2a886ab211aa084692b24ab98a9a362cc53c20c8734c2444483796634d272f5472ec8193b))))))
(br 128
(k 9 30 0x398baa061e4a694a5440990b33052b2da5d8c92e22b42a8610da5b4811e22d43f84aaa29884ea0612a4884b46c206a2a822724c5590c50a5254a69674fc2e69f90316e55cacaee1035154f0ab0a54fcc194314655d270b2a4e6885344e8991e23149394a4c4bc8c91829d85953111b1a25644294929e1e424d3b1e252842a4e12aa0893a7e4380a340c59a723c5451a22d4a99312a23051f1ae05d89b18a2b5755043495930e0a095f32a4ec85166a286d12263c50c93955276315590b52b21b45689128655caaad29f84fd591323c82344f8c540c5d92716d59c40d4516e9c80d71e53909b2b42ecc94fc55c8109b18a8d8b3abe2dca1a9a13913249c408a534423ea099235a628b116a2dc9d08509f18a2149da7e55c8f9e21034f45d8aa91a2d24e4d68952cea68d70fe514a19271922dcc115716e16ea684f4b7514b78c92f216eb489ca363146b85da7e5b4af955102a98688f113f13b14a3249b9a24cc6b9754f48f8a2a06595710bb9362ec5d454d572cca191f4c5131730810732363b8beb424cc5d469126a486bae213252559077584c2857c775542629394a292a6855d4d1222944c999146674449592c2898988a684c4773a224e529615257d04a8b58daa48d216e4987917556435c52a1e2da534ac89355c55d2b0d708755c5285cd4d2dc4c89896612655c9f96a13e67a269c8a49311127444c5593426645252714a42850c50a4e2cc5a5833324fcca96125655ca694b2aa24cb690f59429a609992b2554b394319e2d4428871928184fc508a4aea938cf15624c5cd130cf40c67c85127654b88c92cac682ed135050d)
(br 129
(k 7 29 0x6092d2b224c8795127a59499a722a28f89993a1f42849129a10d256274b08810de24ca69ee4f49b0d129446c25a46d391a255cf71222cc4995113a4cc8f93d5045054511f1727593b15726e47d131712b44b4bd0b92d4928a2a923242269c98a10e33cb1)
(br 92
(k 8 33 0x13128e1a20afad250a623145aa563ac28e988bb49c9985da2643cc69830fe51c3a8ef07ba1a9393316a18a8994d10d2cc4350f2f25080f2b997d34250460a1a2d4548a528eae8a7176224aa8d12ca9c8bd2761592b6868891ee60cbc8510c235c7593b27e534b28d116d036a1a285391a630462a825549b85d8c52ca89886a8643c2ed274b444c685314944e56118d13913917660a362441c8890914942a4cf0a72d44f84354110e534ac9991ee33cb094324a968bd256345490f721ea88898872c446d450d147c29cc9)
(br 88
(k 7 22 0xd344d3154d2b28655c3f94726628c4f8cf2b27a8b31de3440a92cc564146a89522dcba9a224cf52a62444ca1e21e1ee98a4e12b3d51f16a5a4304628bb37243d1329649c7a9e2226d492d28e47ca88b317a564a094949464939)
(br 120
(k 9 27 0x892dc9294905b89f1562b4a88b504d8a32dd2d3bca0896a924e8144a913146cbb0ef29c2ed2b07796a5ac2d4a51ea2245b98b2ee26cc187a8a52ee499333dc5249599e51c176b887d10e5447b8cf14a2b45a8a08eb5549d92b09f3d4a39a22269389688989f19e3aca913653c938bb0bb09327ca297d19e25cb589514e49c95a7e584a894928e628958eb17624d0f0cf1ee24cc695118a3d4bc8489132e26349d9512663dc938f514e314a92f4bc8d2cc88112a2b4d09552ca27e528d144ca7852a9a18aa48a497a5449592721e2443e844cc13d4678f213d1ee988cf1312f4a290f2640c53bd2d2de18a24d3d2a618a4cc5aaca0bd4b4690c51fc2ecd121e2647a95119e4ac544a713f49ca38f7292ac854828a5b95930e28c5a91b21c5288d0fa1126289912234c5753144c345490d34ac9d8989253aca885e9ea51d1f0be94929a9898b04ca62498eb09e96e8994511347c3d5832762342ecd324e4cc304c50b743d39)
(k 9 29 0xab16626c9989f28633cd11ae9696914904e51b3d52d19e2b45d9952ee514690d1564434730fa2d4488870f52943dcc92562f43d4345390ab9ee959472aa6841265499221a3050f0f71d413243d394f45e45d96a1a22f4bc8b31522ba87a8a12b2dc878ab372204a495f28627c6894715a4e8534d1545310c14ec1e4999d60ab18a43caa8289570294c5245492aa594988c1324698b31611664c4d99590ea5d8a190a1764e4d117a86853aa22d44e94513f4f43052d49c1822cc699794c44e468aa22b44396d47c12d35c5084c4c146ccc98d082154236548a10ea4b55d14a224ab93910e8693d2ea274a895911b324a293b1d649c8fa820c113e13e1766b8d124e29e55cb733a555330a6aae344770d22725d4c884f8b7304c51d11825a85a4c121455d314340c535c9b8851422a50d5bc5e93b16d2722952d05e8a125a86ab22721ea9689b2de214988bd276244cf13a25ab28764d147c4e4b88d32865553d28a89815244d5b0cda627b95943449d471d62d28787913a4cc5a93b25a4f4679452a247d25)))))))))))),
(br 136
(br 105
(br 129
(k 9 28 0x17708f2453125a48451c2cc5093a6686698a276ac8bd0af93a4ec9793d12e898890a106693a262898672cc4989709129c2c44c86d2bc5548a86912629d6909d15e24c5389f2422845aa9216a20e6691323c2848909793a628205132f44ad0158423c5894a0b54ec908b32268e82648992f18a2bcaaac22950909891d29c44862a1227e5e8a116223c5989fa721dcc782d571262454b797716f554d3ad62d6ad83355b212224a493f25e4e4554af11eaf81e4cd23a8081624387f36e978b30ee224c0853a125ecc597f31e57d2b0438438b12d51d11256c9c90951d1b05cc9c91b1dc525612be2249092b2849790723a86823a58a8e57c9f9570ce2845a89913a13c4087505355425c4e91212125d3908120c55c2ae9f92e4590f09125e2aa474488651b4412721a4198b0aaa4c421a8e0b6ab8a393b21a56c3284e07566c1990f0734ec3b06d04c244208420e618c2f15925e4c48e92121e0eccd90614a224310630d60cc4c839a762783688a0f24848784519c0ca9d890912458398631644244bc90aaa4d432931204a711525a2449090f0b1224bd090aaa1223684509e5fc5393f13f58c5a85923a14c9c95e16121e9a8a3a72838ab85390925e4c4664174a7162a383321c63c8b15162caf99b08b4ec29c3b0a613b29c2f14b6bc16253afe0a8ace4c48e99121a5e95e10e2bc1249711616c3f831af655cc595f59455c5f1492fe2aea387f2be838318830feb7a5610f25e106aba5656c29c06c830f619c56d0f19419415d2b2c429c4c89d454584b1a8e23c2943d88506e2bc23973142299132ccb9)
(br 134
(k 9 27 0x5aa724cc369652ae50456d3510a4948d84e427e9c8d25042d55944d691595444dc2cc5a96b14e4dd3f26a214ab9514b44e52130a0832cc5a8af0ce5cccd0564793349ca562724bca09832ce56ca69730cd56426d1318a484a50505592665b52b13a5c49793529a4843a89793e2ec8d8c6a625456103c99a22c2dca513e2ec29457a262f45914d1135642944da7e94899a0e1013349ca925091d0cd4b499899a8253431a564a44792f176294988b309599a4e85da262568d8969575542669592d2365545d96a2563351d0668794fc8b097a562bca09793061ec42ccd29a5249b97723644c8e9330ce56d21066a564cc8ea0e266266959312e62622a89596a164275074e4484bd2e412b42c8e896a5e5a559042d592e5212362829988113a78890890a6e4ac5e87929253404b484ad86906258cb94fc4fd510c21021428996a16e29a9b9674cc18c2e53f46c28501057a6e4ac999072ae57ca092f14a9c84093a3c489)
(br 94
(br 173
(k 8 21 0x5445d88f28e4f4989251514cc9490f16a46c51c2d478aaa4dc94963048aaa588419334b4858478949e24dc9f0f52ec4a478a7a2aa5f44589728e2ec928390b24a47a8b94c53f07aa525e45c899a5a0b15e4b506d276a489dad216298a6a0af1425c9552a243c2bc5085ca3615eaa90b26a154408a520e4889696227c4c45c94b2262c49a9334a4294ab96728e604a487315e41c2248d94720e488f52d42cc9690f16e13c5a89f21415e27c5d9354bc8d9290e6294b18b13c55d0911422ccbe922294409121668788f21621e9493d0a12762bc9f0892c42aa27c3a93d3d4949e21941e27a83c9423b82e4f544c8d85b494ae22e5610489ea5d82943c88329a4b447ae22ccb090b28211e4f8a11372ec4f52910f5fc4f44ba362050908f1722c45795541d21)
(br 151
(k 8 26 0x1ea1722964dd2b2761249992e1ea4f8932362eca38172a8a4227d1d10a2644751326225a10e9489f12d4dc898b123624c5784ca3a5a89084b8735549a93f484439a72e64c48e9612164ccb921e24c12ea8a362f6a389f9475bc2ccb51494f4236a88890b32d4b39472569b84488126220c8f96724a574ac84ba56b489893e4884485c92210e2dc990f62523989597614a4983d449a929b8294890f620c5988148424c5b8bb28415e5a49284d0f21d4528a11220dc2dd0b33e204174ab88921d2b34e1cc44c6325a4749704484186521c59a520ae528550fa2444847327d090830a52e46284b89917b20c11cb91671cc279a72bc1eaa897927a5cc969351741724b85f26a588579091593144c8b127c292849760bb18cb396e13f4f447d5d252524968b913d31452935284f1)
(k 9 24 0x41a424b93d0ba13c3d85f0ee1c4438849122ec5989f22613e4784fa6a0874ac4f9622d41f49a93f13e27e27d211724ac4ed0b13b2c42ed132844743c49f20e2e4af0438da2448d85c85347414d330b94c40f4998c514a49498ab2172474a58a49220da8d83aaa205c87a474589e2455330b64c4790b943c54423a528a59223140e51516716c279250f44947a8ba84895844962b484dc9144c137564f50a1424a491b1022dc555290bbab224c47955176244858b721c3989b8732cc5889ba3a2ba5781e93f2e43d50713b585210899324741e5331624848797d11346cb567414b3d452d7b1b413ebdace5444dd0f08f9e2ab91b0b30a55542849f4842369092917242c8911d44c10e7a9132d44dd070b920e3c4b112510f48428e485091ea41d2923e2044dd311322bc898b11721152e49094b0e21728487716a43d1d13746c42d3f09c23a908b91492c458d5912155c1124f8bb4fc1248504946c9884f91d242848a392116227d5d16f15d5645890716c2945d8b343c4751313f1ea454879132361cc8e8af2d45307b14a4745789f12e4c427c8e9252628488e9e226e5894710e12e5c90721648b0e13b0f64cc4cc9f2167896923643c27e7a8792d43d427ca14545d53104face13ea391b2624dc59d4915766cbba121ea13e4c9314f42843c8471661943989905514a8485f0f12bccd91b1021ac5c84e26e454a48a52ae5a4ba895ab2276848a5899a7a78a3a27e8989f878a5610e3d93326249452d0b0f52de4251308946c5a9222ee27c4484489711e5284b94d23e59d130e62bc8d85749f4242aa448f124455d0b0972aa2769590715e5c83c84894a2d4b48a8a128ea422ee1762949992b2764752111d21c474308712bc27e90b122628584493e2ee1728e87b13e8489091d15e8a84dcf52d42243291b2161cc8e8af0f244d3d14d71)))
(br 89
(br 154
(k 8 25 0x3c87492f19c144cd08a9e2334878775cc0e633a3619a9b8669360668ce664789ea9084d86744c58961065137475751754c45aac219c265912c62dc9c89d99f4ac1758313952c2c47712b2bc0f23b936162b383c9ea09214e274479725a44ec5cd634e44dc9b1613d4cd0991724e47aa263e8a387883b2429b93f0b9554b4895a721624bc992b627e4dd1316122694a5a25246c5888da6e574b3a7a14e26e076149a76245b86f10627c624a511e2644ed470a8a5e484f51372bc1365ca2612b2c48993d4a427e9d8369ea28e668898ca19a3b89b0991bc27e96ac62ec9580eccd43c505152044848a9330fa4b425a9b9625f49c89947423abb88ea6e2d6898b71428d8bb95127e4e47a8b72ae59ca389f1362d4b193b5cc1366ccb127e3145096727a204f1614474899312524e501)
(br 144
(k 8 24 0xee4096a424aa9250ea1bc8e8650e6122628cd0812e45884f8912944cc978fe05d294668b90f64742b93f1624582b8b92564ec329410573c43f8730b92c25893d23a67c57aae1e24b43c4b126c3129f92f14a2383b91e0813d46286515e3348488f0e6504204f1172474334b113b23e4f48792b1624e44f8ad9e2474910554672046690f2562bc589390af20c102488e64752f29c26c588a72962049687f11e4bd1b15113f18546cd895f4f45a8afaaa16a2c45c8cd30e47c4897d20425a588b934e2d4489392eaac884a4a2368e8c4a2a9b8bd92b23a17c3f84727244cb7)
(br 137
(k 5 15 0x1e88099a18c9e87a3353724a2d24cd2d11b2c2ae81eb1e4e45853b17706e0895b13b11c5c92f)
(br 164
(k 8 22 0x8d94e2729b86716e2762e451cf55749b91f274b49312022844c81152f09d2525284caca4dc4dd552d45751b29a14a9e85aa3a29646c9893b1e29c8f211e2d4458770ae29c595872364dc2289d45414a95814a3e93a9895907f4544ac6d13b3145746509d1dc9e85ca3a23a19551034a8e0ee3e829a7209c978f126c26e8ea025884745c88313627cac88f1223c42688122a1441c85caa23ca1216e07935a4e96230a1ec911ea4f40eca513619b0ec4587d2120d25c88aad620d6103e94216a488f5204294488812364ac9ba7e0f2284488c6a6e29484ab203ea6e4f44da2a5843149110a8085c88d8b9204670811724799a0b926e8a8a393d11e4dcad91524a8488e96221e4253b08aa7646c488b295eaf85cb1225614226492a12a8829c854c42e4528a113d4dccd161274e9)
(k 9 25 0x554928ee9881dd315f496866ab24ec528f12522bc3669b9292aa264979571e23a5850832e44ed47041a6256c9788aae21021229b99a0734ec98898aae4055d0b128e3348d8da12524477177053aba9895931257ac22622b25395726e26eb1a7a1151a49b81e99a0d25c85313351c4dd1b25e4d8264668b08f24a4a70cd47c494771573c44bcaca7a27a1b89796732e504b49472f63c4470cd27a27c9795b4ccf50590da15ec781a484a6e408afaba34e4cd9b27a2be3f86721e47c46ca597b35e494d388133e43c9f9734bc56423843d8f4243c4c493d2827a83495e0e2ae8b90cd2122e43f8ce0ce2052f2c6b383b858c814dc9e91f25e43c2b86f0ce67d3b08d8fe4dc08e26c9f06e3a46687f62c26c4f1311bc4589fa761161e45386f27a20c3f91b19c97a8e18b5749796329a5f436925136b29091e24749694b23e4dc9d9472023489b8feab812c6d2524b4c49390fe4c41d22844ecb197211c2b8d2ae89d90f07758c3f91d6cc13a58b3a0964ed3723621e4083f86e17c9796e0a74bc1e4b707951c4bd3712f59c0f84ca7a1022e4e912f14e318748793364e89b91d09b1422449f9722ca4dd6333e5ac978af33429cb595725e06c2f8330c62b89485a9024b49c83b93a3345c86f11607c4dd1d4ec29455ce923a3d4f15c52b)))))
(br 79
(k 9 26 0x26e2c67892d122bdad69b9692925fccf94b31e26e2853b09157caf26633626c419ea43c4c85096a2763144c89b29c1b4489512962d49797b0f23d499a8e1152d4810f52741025a89d4c426c4c5151223c44b8770c614c4e84dc9b32e5787f2c421c7a858a6e5d82d49d09d0da4384e94e4f42748311212244c8f0a5102ac91509126c14259c3288f2724b4b51361b48aa5213326cf112e13a122789292f62d4c504a53b0e62747492b1dcbf883126564e393d18561cd392f32e44caf03688996a4a48a97115e1e57729261cad896ad64f4454e91269b82c24dd130ea1368a8ee11c959251374a4138a525e25e43843a8e3c4bb065050a6e3c4448f217643899a2626697825c5a94251c9888127694821c912742d450881264f54fc14e0a621d4712e2449796207d314a52a225a5a8831372ed1d05793330243c5a8789492728e9625cc2853d14b21e544b392510e4fc9110229c4188f13a13327226c78a765289b9762ba4541f4b14c412d28ec89752ce23d3b058a6e8e858976b081b4a58a7474a889f9224c49488f3a43a43c4911022645388e96a274c50f12a256c9996b1764fcb395d1062845296d2722744dcb54bc27457896a6e23cae8bb14a2ce3c9292728982747910229c244a12727aa6a16226e2c4570a6454314870da1dc1c4910b126c244588ca2764dc9589ba1212e7489b9620ca4895e2be43d9f08991222a50909106be89b84d9592c47310925a5644f4a52664544d4a691318a1c4aa87322a3a434a52b084883c8674ec2255929c21257aba0a72445096a16244c294b509b29c74889212226aa91520414222a4096a7a825c913128e859c9b94930e5fc8a93d2564753b10625e5384d49786733e584ae9427a858a667885291323c44c9b95b25643c9795d1893d4848a52ed21)
(k 9 27 0x5b8d22e42926142c8810da49466866862349625c41751d2f621eb28bf8fe32607e25c3b8960ee9d80f90e10e1724c42e96252c9e89d19a474a726e4d8ce93700c5da3a63c878811222846293f20e174cf9470189721728e89d1422be5293615c2446694e0bac485c8b715d0c469d3109b314cf858a8e2522e883a3a15c331632ec34e1628785b1e22445da7225ca3819a0e438188be27e20e4db3610f2c667db727e1744e45bace4dd3b6cc0e21188717216e12c830d62442f8c513916217ca733e2d24b8588ba0b763d9b09751c6305296216e55c2b9072e25c87498a4f421252976172668910f117443a160b7294538990ba204748538912c4788f51423140912e4b11764d89d22415426e4d87b25a5c85c98a1721dc9701e4878755ec44ab25086299a10e25c508890ee5442e8cd424478930c515b0fc2285c94a284348b11261dca70424892949586d0f61dc5389319a5b8349131e21b43c88f14e224848ca0b712e26c58a269a843c958bb9765c87716e3343d89126a24cb506692e23c5d93712617b2e49b4544dca084b89112f4ac5b897a1e1ec4d8692665c85c86d0921843d88f1364cc891e27a82950f12e2564d85a926256338f112231447848a7e256b3a7615f4dc4d88584ad371022b6b094b2c53b2ee14eb88932aa252848448a12ec33484afa1ec2c48a8bb474224650a111220c4ec9b3c4252529ea1092244ecf11625ec8e89712920c4386b0e21dc368cd1265b88f08f8a72940790de5b9121c53b15962c2f88713b1cc14a958629123d53913b19c3d84ba3a272574bb0b10f65c43387f2441d43991e256508838972ee60c9b94b1592ae9d9365c916908af))))))
(br 133
(br 137
(k 9 33 0x5a85450d17a2d4b195f0de1a4bb16205126c5a9a23b87f086a3a58c9713e26a58cb894d27a2c4398cb1922844a89793143417625caa9314349e93a5045bcb09222c220286b2e0bb4349b09b09b21cd10b527c13d2ba489512461b45754117a2666c97625c4c8c50ca1acc74fc13e4a5332c226c27caa8d11623149d1922664a4b097a09b4fc94971202324688cb3640834fc434d925c688272e44cc8e90110ea585c98eb382e44ccb54346399a0cd4346889713631cb70cf93ec695929a544a597f19a15c3395d2aa1dc4a90d18a364b493d20c80825c97a1a2749e96a2aa5885549718a2c4b09962ba9484a90d0d22248f05c89f4fc9b02d53f20c809a20329724f98e09d17207213e5eac232ea0a7e554d79832da494a89732ec4049d95b2dc8ea5a0621723c8d10aa25404fa7e434b925d7109f5fc25c8f0ce13b26a4f49fa9e3b826d9d17127c3f89509523c928b0a6a172ad8670f64b49193d5545b8479920f626c9e86705e8ee21d6757c23ccb13f2e25d45a89509b27e8692526a1fc2545091e48c5f54b07757c4f94127a5d82155126a2dcd399718a2943381e54f2e2cca5203d92eaa92d16232c9d97127a324af8d11422558704ba525c4c58c947c314534aa976176968632ba1ac9198313f52c9d87f30e5acc74842ec2dcbd125176b1814aaaa425943297214a4885d9963342ecd12e212e2dc9b0bd3244c8648aa92e4f82e29089124a4f98a1a22e49d04f8969369f93b31d09)
(br 145
(k 9 33 0x27ea799f13eab97129a4a44892b27e454aa9b319f4b5211076dc4ac9fb4e20ecb841c7308cc381043cb3e63841d5962c53cb10dd8e62c4a70d608b27ea691524a1ac4184736667cc38a73a45248a86b27e434688a88a72c455ac608b53cb7020ca71cd2f16312d08b484b70b618c9786b2664fc5a86394e62c25a458e608b14e649631634fc27eb198e1928388383398e4fcb19225599a0ab2e43e90d1a2156528ac92a55c5b89d0bb53c4f85bac618e478770dc31c628b50de1ac3f8968832b64a45e9971a263c4f9b32be61caa94123e4fc97857090b3e65c9792b2aa4544793f30ea78ac8d65c8b1b1619c3b8961632dc2449f8294bb08327c204a71a25545b98714908b58caa95f0e663ab25c85d85c916176148630ee27cc38552524bc9e95d53c8712b08f14e2e4bf9592f62c2ab8a52aa6d5212de14f20e62d2150429495a1a53461c5397f2de434ab9e21894556324a15753caf96313e9988a93d10d4cd731071415cd2d23e8e88389eb0e65831d5f4c42dc29c14aab8a71e24b4b7a564c4949b30a74fccf95922c2ad970539724784fcb194e3985e8b73444858712109d27ec393e292504d998b0c661c9292919a10e62d3f0cd47c9896b31c31c9085b9d22ac6888f1424bc53c9f13a5d86289d176364b787f25223c558d132d09)
(br 153
(k 9 25 0x11527a4b4559670c94fc9281b21fc5652d16a638f216e2acb14c44f55706c89d3449da9e0ab9672a24ec792922ac4191516527d5929e21e9a8a4a96494b90589725e90d06393a2ac9b10f67c5d5910a72c42753d4c4274b713f4b457c8f0ae92d1a22c4539494c4a50a50a52445b88329227c95ab227e868988274b726d4f14929eb388aaae29e789512541e25e9d224a5449f8544a58515c42dcc92be1dd4f1761671b29f9512be53c62863ae24944ad7513f1b45449f0ee344ae8955642ac6704da5696a42484be973136b38b717655c3b8b39a22f4584ab91e13e23c5397717a1e4b5095ab2144a598e18e928a8a1a21a2a2564b094d2422e42dca897a0f24fa9e0e92453d3c42cea794b22a242ba8a7ab2494a09635bc2a2958788d10f14ac5e89598e3a4552de4945c8b9a1aaf84f5752a28788a8d111e435311574b51d0ba971574878832ca4949e93521a2ed2f0909512ee5eca597315159ca48d12baac97f16a1995c4a599b53c52c74992274524b391524a27486883196324ae8c516a3445e94f58c2963454f1b256495853c3fab24d52106893e23ca8ac629c5a8909221dc5e96225a9e89541c2ac2de4b85b8ee254528630da2aea092f14f41d0d15123a3244aa420812e4558c527a62cbb93119233a5c44a8ab26d3f09b2c42a24fc3c992314b08e91622e4a70a504f49b5750f15647414d572a21b29697b13d4d45443c87525a839210989229f8b1a1a03d9722549b28215cb38a107b09a5587f07f2945a8b196e0b71ec2310f6cc41d8b0ab5bc64455cb710a57c508b5156294b78a609b0ccab8531dc29d3f07f25d2b31ccd)
(br 65
(k 8 23 0xcb8a723e84855a3a5352b12b2969a8959614f447d2513a0b94849a9a215752d2d090a9e5bca48c516a594c5895a4a5549e9354bc41d1514b26a4f452d1d43c5bc2e45589596e29c5a87727a9099a23e4bca48d118b4ac4752d22a43c408b713a4a82ac969b72be9590714e524ad95743429659d090fe2d4a490f0a716e27ebb8479552f487a622124c51f28209ea7e1fc5589129535109544ab89a9094944251d09ea3a4fc315293c41569f92a13e2965e9291564f455cf116a5bc4a8b70fe41c8793523a9681b2438d12e50d03b8b5434cd4b4a48ab2a25dca093d26a13e988b397a1fc488952be61cab8cd16e41c9291d4541d2cb84b44548716e524a89412e49e8ab5644fd4f12a24412e4587732e3245a8ab10d29c5b90f3342e50713126a5049e90d4744746c8ab2ae53c4387717a2544095d21e2925a93d3c43345e8748ab19a5b84b90e10e688bb08729c22ca0ab216725c5587727d094ad63)
(k 9 28 0x1972ce18e2565c8a712e5591512a668770a72c429d67055a622c45c9854d42566698a26213ca594d27a5a49a8c514e116aea5211259ccb97747c5e89596a18e5d8b09962cea7a7e61c116958d130e59c6284d98e2f465a1e25629eb39e20a752c9590d1729285caa211603e94e5e8b95c4298691924f43f9870bd1ec2e4d12b232c30e4397625247cc713f1a255859d2b335090b116a334408bd09898e5c93505a99a8686cb6e4a421a2d44e9551569f93d17a2549a94b1b4d08959e2344c3a5a22a19a4f52d41c55c4f410e29d091222d427cbb15612d5753d09f2f42ed4f1592c4ba8e912a0ea5741d52d0915f44589d0c742413e48a2a09274a622d24553509693530a14c208770da314c596731c31d1f3353f1095456313143c4c52510f2d2294688c7109574a48aea6249430e6383da3e23c7895162cb0864ade4043147896717a2ce4fa5a23e21e9a89b2ce6149e94924a23e4fd291732ceb08b9abe18eab89e8a52ce10e5c96f12a2d429cb10a532c4f53113f584bd16741c31c478c90ee41c528cb1362acd158d3b13d2ba2ce9aa5e1752e44fccd1b23c4a89552924d4a696d29e4950d2423984d48f9490feb989599722a534929312a261c9a9771a223c838c623ec98b991555c25c8f98e1514d5b311568c504af8c726a41d830f152c4acab8c74b42963c45c95758c2e53b1764b41ccd130659d0f21a4851d)))))
(br 98
(br 132
(br 129
(k 7 23 0x25ca396727241ca795b2ea59465d57236334968498a51fc2925caf64544941fccd27446c9faaa12d25d132b230a14e358cd13e44c2e8a52ca11444c7f17a1c46345394215e44866aae9e897ad20d614e6698e11b52ca48a50a55dcb591314f48cac97504fa7aaa897a4a1122e53b0974b427c97942172554c90b956d21)
(k 9 23 0xb948c20d2b10f5943489189a4a41a44d9410fe31852a9219a9f821c878c648c369572761fd632ee1ec398538a50fe2849309f9d20b918c5287313f17274ac612322d4912b14a1fc9b0b91ec508919061069784ea260d644c930c4a4625c24969226274cf95e0a76250f065052a2648d3709b23a248630539223983389725a5c84391320d2127c24653ae614a14ab88419321ec20c69163324948538971328d8f11265b829228e9f8734bc4a5591ad52c3a85c88a664274489392b252c8e89922a5557112f1c47889e06d5cccc8958a8ace43c9d9e2332b087326e30a1b51b13d256122aa9252c225e8e84c9474dc2649f9550a2184451152aa5c851d371e24945c94aa48172488a3a361844e893165891490f1544b696109b93a8a91d5c4e90b493d236c4a2613e2e44ad1b12b1940fe8d8ae4bc294612b227a48cb69712b2b088d92f2e25651d25a4a5212cc2521ed25129454a08a4a365cc12e27c878af4f52f12f48cb684392f47460c43c4f8c61164888508b5cc579234ac51cb309913f214448933a4898c692b26e4a487a5a2b65bc9487314f44c284949414f48d8c493d2cc4ed2302b9222bc538a51668ea425e82249b0f67492306d44c2c84516e0ea44c990a65c84c8d214755492848a2a4b4369661224b8748b90692cc929132745242a86d13e26d5909193e26c5d09f13244cbd0991225382e48b09b44ca50899322ca5384c8b21c48791d24a12e5286d33413a069274b33a4368530d62924489f0ba0ba5291317a9e84489f246294504bd14e1ec294b348426c4554114e10e45896aca07f20c6b0871a45ad3d284c7))
(br 102
(br 116
(k 8 30 0x4e92a2451b2ea164878432a21023291525a1bc2e8610da26e4a89f91620c4282993d1c44b44292514a0ec9d08126a4996625646c9f9250b313a24c8986b27e9b883039a9a1944388323624c24d4920421e59a5a3488dade20e5242e8872de274b912b2642549713713527e8d89910622c5c94e04a8ce1d49f87721e4741ec912cc24513246136398650b613a3786b04e8692cc8b10621c2444289d29c1d4970ba09b29c9f93225620c20c9d06d1d41ec9714e0d28784923a1164fc8d9225c98e0912564dc8d94d25a598b907b25c2ccb715b20e4f4a087b29c8788310f5b4475134841f446c95106274af)
(br 92
(k 8 23 0x6d21a0842495716a5ad6312f0814acb086525a4548f9065cc14e95a464ec26d130898da25620c8122a3d80848b1d420473081116818a09220f613a3489914e41c2647508326c48d710418f69584ac830be2e24d8a0a9e21c3f85309b0fc058418851cd650b2a9e8984cc7f24425a4191520e4ec9b91b122bb83da06638a097125e4e422d230972c42bd032265dd2110343c29c488969362dc5a8899322bd1d12f0f6474752441cc3d9621f43f84325a2dc46c3390a1224584505b1a43787112b2721944d90f1224e85d0979361fc4586720416e4e8c70c7214458a61365785389d20cb3)
(k 9 35 0x14e5983f2cc999132462542d8a70a21cc3886d0fa2141c87f10e09513a599021743a90d0d620c2447b0c714a5085091325c5916a24c2c65a8b1a3622c8986f06f2943a87d10a1cc5244a92b2cc32852859a5607c2192d0aa1ac86a6e01f9890a251ca08752cc8a86d10a2545086f2442e8530d62d43d88731c46c639610fe20c4384521a2d47114d202122528a12361162d51521a21c81058463907142488ce24c8192d14e4344385310a4e8d2166564358870fa1bc2284f0864b42a8970da2749b06925a5b81a49ba7e44c16ca513a26caf0998f601d14a1443a83492f2041a57713948418935244969661bc20c970692d4214af083102b284087b2561dc25cb516b4044aca708a2842cd650a1174378af52444cb7040a022849685126c8e89211613601fa7e56c3f875244908711029b92d12d1162724b4692941368d872102ac88d94e5988d84d845966408598ca9584e51b4d428e8da0658843c9c87d09e1dc1e8e61fc2544088524c4889d1422d62048308e9265a829cc70d2c082945088126c8d80b12e2d52b1631ec09d1dc4d8814343d86396a14e5086b24626826cc744c0774aca893d20c44c811365b84987f10243c2c94718e41c8984992a4ad0309c8e617cb094b22a4dc4091b0e21ac4b89b13a13448ca10b62c6d6839b02244294932061ec8b1032c499)))
(br 137
(k 9 26 0x13502b9224fa6e20c338b925204fa7e48a722723f82728d88907b2e49740c2bc418c213f25c9490a09e94f4dc80a7e4e4cf96612e2749b8da14f2cc9a89ca06b4846cbd2522143f90e2dc1322dc4faa227450853081224369732361ac9b98e0890b70b91ec5289f966a793a57cac9850ca8684e9292361321a45ca1a16225e5c89119432c32a6e26e19446d352cc26489034a1a554a596e17f27c4394b23e4ec94937312494aa91d27246c3597331c58c8e89113f31c44a7a2ee4bc2729989ca3647427d8153cafa065a813a9b90d10e9f93911d2366393616a27e2cc4dd6f31e2deb38b733e1fc9484391d2da254748a513a63a9e17231c892e61024d44e97221c4b8da2dc4a8b1132404528b323a4d8598c20ae27c5991d2148d85b9374bc35a4d49f9870c763d4f16e13953d6723609f2d53716f60c4dd8d13f48c58cb49834cc5dc508a7ac648d5116f4bc2d44ca022e60f6a7849a7e2cd5b4340da31d3f25e474bd17313a224638b317a43430ae218e4dd3d0208bd14a4fc498830d64b8b30ae16663863ade2c5034b42da29a4490d18e4f88315f5542529b8971372449b1372ee59d1d1294e42b25544a45c93926d3720631cb39252b6534418675bc5449996f12e20c2e42e49b27c8698710d26e9c84f98e12e2ba7e24a4e44fc4daaa2982242c5551554e4a8a6e16663a7a07b24c09f2256730e2f48d8532065784296e1724d99205a9124889c962194748419922e463a3e10a564ba94d11b17b5bccf91f252aa8672721d22e45dc531364e49715540c4a5670b12dc2e42b98e0f617a4f8a527a254c49412724185aa1a09f10e3d84389716e2f44888120c498cb27a5089b91b25213e869033242e48199f1031664e44898f46c9e8528b931c5650d47414a1ec5786735a5bc9121a4f4a69753121663091d09131d7153d21)
(br 142
(k 9 27 0xc23243a9392b210a4488709b05d25cb90c94f52109d89b0ce4f4a08835bc8d89311b2cc31dbd0c74cc23648453a3655d034bcb990711b48c2154123e4ec46c62caba0629c91a562aa40c4c98e29231d2510f13b485a50934d49988db0209746c4d8a7166564215442949789515e246838b6a3647c46c4aa9209531d811854d5390870af93940c958c70d23a51b17a0f6b888197113e56495869584b3883154910488489262c46587b16e26c3084995e236185331729082448b12a10cbb8732ce52c7486928e1ac5b98112e264b489b31c11646d212cc9a863ac69b81d22c8b30af4842cc348a64bc4844c92a12f265032142a84ca02294b89351629687489aa3659c2c4b30e91945e90305989b2065cc91524645390a49663495907f2064c84889b16e2cc3086931c1642a9012b22066484d51b3a42364889710621d9709131c4284212b264819352921a41a4a486eb0846cb10a21142c49915521c349720b312625c358872441cc244b31264a96713e40c48d212b21c45b86490a1226386397a0ca31c288a720627c27c7d26a114349723184a92110a12264845972564244bd05c92220c9ea0631c0b1255851a4244710b91f4a489912411640cb90992f4264b70912cc4d87d1351506309a5a4c08a512a15464890a66594a3901434151242599722dc1093912e2bc4384911206b2649082120c264950a71a421c4cb0224240cb10578b30c718c9109110e5c848b02122918890dc14e5889932c0dc44a1a0b346c9311b404b5)
(br 157
(k 9 26 0x634244b7925282a68c4ad2162b081ea6a23e9b92f04a96648c9c831c55166a6a420f1245551754f448449a5a1224b82469ba426585992b2745842dc599e22b219228a4227ebe897925242a493d24a2dcc716214c294f12a2b78ba84898ec18aa899a7e5244b95158c4e448a6a044a5a39a6e26e808328e924c31c9d15929e21e4f90113a9589a863a66162598931924045d26c2928795933e5a44b84f98e4f418e748b12725a42c52b58c5e8968a54842149312148d2905990a4bc4883248b2c49189793a1165e8fa14e24c27e58ac6224958a116e3582444a4f113a4bc4d94a1364997d21c5a85e8e92522d4968891924e430e9fa4626e2dc27d293464e43d92f2ee26c4ba421e2b382d49f1354dc2d4f158c1549f86914e24c5b8e94cc0fa1c453cb092d3c5890ea404538772cc4dc0fcb32ce19c4d8870d64bc5b89720e9589593a57903094ac21354849691510a2750310e21e3c4488652964cd6304856127c2b91f10e61c9bb662062385d14710e5a83247b60c484b0a464e413e2bc458f648c28e818a6a781cc9713a44881a0e07318d2f48f9592964592f16a4cd7308195726e59ca78851e25c4909162746cc971d25cca092f4ac2ae9596e2424cc9b0488e65c426d2116d1a49c94b12140c4384fa466382b8b12822643a9510852828a84d93a27c9c82c4a709d11c638672442c4a799f0cc5788793952c2c52f0ba2d412214e4f93725a3a45b8c70de4089b097a56428af272295212ccb9)
(br 92
(k 9 24 0x58460d2b08909f3069591f27e2448312b41c67c2596f48420d7708919d41c3593f0d24dc4b4e922a4ad4109f4bc31c1749715e29c8393f3062950301b52341c5b8a514e25c4550312316cab89127e588748530ba99843ae62c614ca388929620c358c727cab8912ce17c8b26625c9b92f0971cc5b8fe1061d45a86b10a4c89989984b90695889147306298908a741c58c7316312b52573034a568f8b191628e86899a5e25e14c5253312f4ac2c56340c7b06d09093e9983692122a40899aa2244a4836a7e2bc4ac4187320e4fc909162c6869731334bc9b0bd0b11224e4a388508512d2b1394bc2986393612222c3792f2a220c429022d48689c8ba09116a19c4fd612049c8409162bc418a5484b304346d26e908f1102206c391b0f15449f84f98e25ea596312d12d4ac4089b04e27c9f82908314c8391b21c014d334ac7b14a5040ce9981792e21c9f4849f963046d33484c710421d7312148c10a29827c838b714c529390ce2444b82f1065dd2122c21c21c4198e1229989095e15e818be07f07b2142e85711620c19a420ca528b70fa2644e9892e651cb31031549f0ea2644483da5621c5b8bd27e09b10e3695e1f491840c508da16c9191609b1b49090310e11c3d0be2cc4e49181e8bd0aa8a92b29a16690859ab640c910b28754b42a82529254427c4b93f1362cd1529a2489a845a7e28e55cb31422dc958bd09b25c579e25885981fd9f26e2dc4388b12e166bda56166ab94d0634b49f83c4b326c2cc9f8e62c641c959592e65348f9150b348c7898e13e3c45297a0912cc4d8a548416626d2b25e336488b115e12e5e873192999d210e24228e4f89592e2429996320c20c5f08e0ce59891a2a242208409220f64e84b8410da578418c712e869032d54f)
(k 7 24 0x22d2912962448a464b583624f119627cb48e92543689497a26c3d89b95558ca4935048a56584a592d2424fc978e91624dc970c924c1424ba6611620e12e9993e60cb092b12acf8948cb15c4cc9781f81dc831544b92a58c12f2522a9064389b0f667c48c7306132449850a028682422449f9234dc9e97721a1dcb3b125982a8f11225249a8b31924e82550d1225845252140c4849c93308b324b192d21a40495824c9740d1b)))))))
(br 91
(br 89
(br 102
(k 8 25 0x1362050f1164cc2898525a3d48d93514a4844549695116246c3ea5611631c90ab217d4d49ba7212b294908710825d43695122a848294b14742c4a721a2140651ec7a83d1161bc4ac7f2364e88103185f0462749c83f26c9087d0f63a8204790fa494d397b0fe8789090f2141e442a3a0ca4349293508a454a488519c4d42752b1ea4cc9086329c4743ea260da26cab2e44b4484288379811a48998e0f69b9350fe0ca2044dc7f0fc95053842254309130e22944090618e46c0f24aa921a4b093b27a1dc418ab12d162528a70c71367488b2724350110d23627493)
(br 99
(k 8 23 0x15926c3b8452124f43f88115d0aea5a4d8610754249a84b41d93a1d44c959454e912d5041e51d09d44c1360ea0a29593223a328f2116ae89c8c250444cac9412123f94a1028081e4b92126883c86d0b21fc9e9e21a21723c9130f63a5210b920c4842e47928e4049e8969321bc3b9870f620c4743c8772821ec8b2a21724e9152141364e85327a3a43a47f1a24848089e0ca484ab0b90a522c3d9471067a8408458f21fca892122a1b44287b1063a49506904c8831e420c9a9392e411aca4ec20c30b123c426d21282494279151131067484d93a172428908813d41fc2f879254a1)
(k 9 28 0x294751561ec8790124a0b91b4830b11243e83a92a08c454611e250878859474242408953d41392464949a96521a538e90a6344a783c9621fcb90811210962d93b0b1484a397243c5387710d2644e5011e47491b0792ca504348d11322048da122463f83fac65288484627a264ab099254204589ea1724747a84f0812c43886d1212ac4a8749324349e9093c48b06d102294aa859212474254b1202898788691063a43290d2aa43c8084b2764744c8bd24c1e25280d287a7658858a4213c4a91d1291948d852a1a252454a88510a613c1b52d1d2194a797221a809362ba4bc2ba3ca122924c87f126404424898a53445587892b07b2f44f12b5442521e4a4a5e3c4899012840f2a392b23a40498a1a15526c4aca53125042e4ab10617222c5ea3a4f47a820a1223626cd107517a2788ea260f6508934842424d90127a4247a8a145426c952142c49584e43a895a1e48c528592c497a760cc8d80fe958cca5a5881fca7aba97a622620a543c5c962262978c8ac20cea788787625eb381169594f1e25c8b227649a921624544c8f10b12e44c52f1042949aa7a29e24621e5c95722a4f5492a226c53d2d0767489582952b3a45252f25a5345253d1551b425e95a4a12b3a5154244a45c87f1420371f4b13d41027a8749624a80cea79724b41e969132204a88f12aa12d0d14f0d3a9e47d3944c9d)))
(br 137
(k 9 25 0x1765a84c8c91625848f85a87652c2b86527653cb39371064a42b659c4d9692e64e52f4b53510a42446c2bc528872b224c4d961284949090573a44b4830a51062d47a899b363344b89b276176498690f616a27831afe112b89021362c4c908159c2c46548409092d20c972f41384f1423244c8cd2721fcb905dafa46c3249313618c7a8812742b6908c91370c69993123a2553331a584339250fe4844289714a2043c951133264cd2ba1355443686b0c6204c495d2b2494989292b64845d96a16a8081ec1a589132474a8a9e9c8a78c78b9a72634908ee09c5c84f11b18cad8a795b202c18b4a6696896a462820ec2847723607f404284bb4b426a9c93a24a1129c89e19ab28b3aaa236264b51554dc1dc630aaa36af85a93931a494988b92ca5555d0284774e44488117226caa87b17a2149b941326ac9a34bd0d0bb0afa360ee5d929484325090b54bc48537109266b197120229e25246c5d8933363b93b2462b6978cfa1229ebf8b926e9c8528970832d44a89c92124c4e46b09514a31886936252a58570a54244048109714a5c8324931834e484a3613d4849b92f21a4284990926e8faf627207720c4d49b1262ed4f09e6349091d2e25fc5c9374b426e4bc650b4a728693b13956c8f8612122142724189910a24d2908526a6488692d1268085a902b39a20de2149984b13a0572824e48fb36089102a787f60ca584a866528438d22963d4a884a84b0f221c198908d24cc328bd192102668484692d4204a09092642641b53c830a0a9e2f4630970c662cbd8cd27258cb391b26e2951d022aee17626646d6527a2ba46d632525c54f1374e41514b44d5655dc9e9394741a4c912d26a574349394049b14f24261c868c3a5a5ec9b86348c20453c431929d81a4a11924d46689517a2045a91f1934ec2b87f1acc7)
(br 145
(br 93
(k 7 20 0xa14246927a2c44e83f8a7ade84a4255c998b52722744a8b68a13c4424c727a0a1255311212c4a50e92123e89092d4344b49088531260c989152824f4589a22924e42d4d1058a9e909093d41b55d142214368c92562ac23a559a20eecfa42126949090f12f44e8c48c90a54750d07746c988370a11a224c5b17b4ccaf)
(br 85
(k 8 18 0xa78624954ac34424268a2a12a5a87f13a7a8909021423444c94a12a98852a1a12a63852a1229e5c8c492a2e43e858c95594848b514ac08590ea0da31c9914f65c484a78b918c4099a121142958c908b18e4cc4c8a50fe0be4189314e66845972748294cf9162bc368348a5344484c90cd21431cf10d12e42541f84918e2943f87d19a29cb51731a25443593212a2d4325212561f50d155242324689590d12423487d21aa4a3a3564dcaf95b2ae70cc991b10a1fc24c5788532e15e47ccb83b21a41af653d2f)
(k 9 26 0x16a3190d13a3445791b02544f192424aa87f1022849489d06e298b293321a55c578cd04f604948be13a318ab8871dd7b03b04d2aa2f8579a21dc5386350458c5e89d25a2ba0954b4848a71631fd2b11d5255716531229c44a1a2122aaabaa212a2f4689920fe8d88e9151a22c44a91b26e10e6690d5ec294f10c48cd1592aa524a092d2ae27a1986f10e68ca5474254454d116f2e440a5623a5385899219a2f4948812aa49a424582184a90e14a484848c922a5441a47102e29853c534dc172a785e0ce1bd3b0993442564247894a3b98e0952f46892923e4bc3e8cd1722642643a4c919a484978810ea368368be132b1824a8e18c4a52b121236344b106d193484338630c910cd996313246c2f94e0dc3f83a96a2846b04aa3a264ac931212334948528af242242474f12122425c8cd0fa1a20fe4ec952c431cc912612a4e8a709dabe276ab831c8a972544870ae2b29494115e0469ba5645a72256aba425c8f14ec9999f23e14ec584848494a5454f06b1fc4843298e1923b8370be2d4578810e212b1d2458fa17211653a1a115264528b12564cc638b5344978630f52845b05c82f99a6395b11657c31c9507934486921017c993344c49493d0f12d49994a04aa564a43b931266ac93d1ea484a1084a925349e8cd28ec185284c99aa0a9e1ac3c443478895a9e2f8989324b52f14f24c3343a87d2b66b4c492f1262944a84c8bd0fa1d438879102284528f52525a9410da4382d96329c284528909a224c989330c9194948b92bc83)))
(br 153
(k 9 29 0x26c25e9491b26e2ac4e8932924b417aa7ada2ca68cbd84e578969623369589c93b0b14aca497b1023c5590c6192278d22148a849296494528712522849e9364e861057c3eaca51d2b12652cac8b11e4968b510d2bc454588850651e45290d3442544090d27a5b49697a9881564e92a3c49d9d20c789eada4ed312ce2725655f12d5044b4e91e24d896b3663858813c9495e9d8b69062daac849af61fc434bb12e18c6392d0bd4ac8d881484484959412ca31c3192521aa889796517643ca39630f618c958c71d25042764d9629a85791b1322de46c7d12143412a25c6d2ac324850d10692364a96a156528bd826c9546c4b4bb2c4484529d213525a434a509e12c558a71324ec428b50418f2264bd0f624ca89e205287526c7927a4ec378630f61fc5586d09e4542948a969484428c90ce2f45a8891d2544c747426c5647b1652748e89708a2ee2a8af14e194a484094a272c293527645426c31c852b62243f8af12e294538a79029086388150453c40925292294ac93b4bc0794e496aea4d4128330c921425d150fa264529a211d2b24ec52a42204ab0409650724a4c722a13426c9d1321f4538af14a2ace9031d3525c1384f0ea4943188914a2144c92f14e5e83c87b1025897204ea5625a2149b0ee17c37886a6a1843693b2b22bc3f92a0c926c2b84b27617c2d861106214a712e2d45c81b50d2640843c88506e24a5c93b20415127430985324ac91d0da25c408590188751ec0c4c923a13a348f227a17c6f0428971e4830fe136214349320fc26c7709d0b91924d8c631a5a8136164a8871325810ea1fc418b510a264ab31c0955ed0d24a194258af2ce46c21a4a9324ec428b51d24982647707b10a4d44b8319566388690213a498419d22b25a89a13d6045a92d4840663c87515e2741185912e2047487f0c620c9094a2c4cd)
(br 73
(k 8 20 0x2d24a8ab1e22743c54922c97845a3663446c458ab48446d650d11ea5a866a1a2ae22c5590d26e4844f13b43c11616a9093513a17722c314ec8684ea5e594d396f68c27645ab62ee47497ace2a20f28780ed1d2123351b04a97a284f112119a53cab13a1ea4087aa5229254490a1a23eb284751b2424245e88495e21a4e83b9e23d52f09919a25c4e87d15e16c3f916bd83c51d0c93350d4bcd188b0ca47c7a8812962628792513b4b44745a92d2f44b4d10ab17a8484bd7b066af6a7a36b98a88484ab3d4a78630ee204878a110f1328487a9092f44bc8709946c2844c88b3c422c7aa6a12a4d85793a26e4848d8b5202264cd04c99a46c7892543583)
(br 157
(k 0 0 0x0)
(br 134
(k 5 24 0x4e4ac87b1d44490134a5d463ade524a69352be6dcc397910e2422e5512ca5dc789572b64944ad47)
(br 177
(k 9 27 0xf129e5ed350a71363d88519a25a4e98d0cd2d43487f08fa6a4c4409092e21f4ae89b13a1b45a9762ce17259ca4a961444393d10219c2e50921e4044dce90a6989250da11c9487f26e4e4848e92ce4f48e86b0e213a4499207b2751f08b2f42947716a2125d98e112192505352ac4545e82c49b4b43e88e8f52545a8639764245289688b09546cab3443d49a86689512e2749b8fe2be4d92d09d22a4b49b8cd1ea878b4956095334a784e9ea4245c8f632e34443d7b1765a45c8ab36e47cb3b5a0b12e4668ab12e29cb48f50cd2546d15f0f52125f4b7a722d24f4b7a36a08af8b163408b2e4a88a55eca695936252ca0853ccd22a1dd3913919a4a92d0f563487822cd3aca6250960c2546696a12a5e85a51514a3345c88b07f4245e825d8f19a3692d2ce47d1d4ac31cb2817255c8b1a4328771022d40f62492a109594c709554459c2be9eaca18e668631152b0af14a6ccb39e225625663a96185644a5a8e2f455c63863a8e404689092de69c4c55f2968e88498f4b4069425290d9a56638f117218e5c4458a70ee4b4d9a3a56cab8524a598e4ad1f0cd1a24945e8a51022e58343c26a3b95b2ae5fc1722d41f47c4a4d125abb8a48cd66c4b42e49e96715f31d0950483)
(k 8 23 0x51c2e52b62d4b16a55c928bd13d5049a9210bb71c2e4a0af62544846381092a4d4cd33616a4e4bd9652aa4f4969351a2978504a8ab261c51cbda12144cd87d2de22cf505c8b51169593d25ecc942c988b11269c9e88aade2d45292f4844c8a892a09925431cb9334c388faae12e242b08a10b531c8a8409322824aaf625e4e43d8c714151cb28bb25a78a9e06892ebd88f9165944a8b519a5648a93d24a4b463aee08b18e4856124a45436825cc72844286cc05e3c8d25049783f14e9597217622cf512d254204f116f55c9b11f09725e4b48f94b4ac5a8a116716a4a8bd2bc624978a792d2126cc9c93d23e29e57a566dcd595e3344c8a52d21fc5c8f121222c2082552b12f3348a94d27a1ed213664956f031e90a56bd8c722a494119ab326af8909d22ce359870b2916ab89589b2c23c4c39570f6a384ab16558332a093522c4098728e5449e92d25e62c6896719a21d5b)))))))))
(br 154
(br 49
(br 122
(k 8 23 0x1994bc67266c2afa5c897ac22fa4e90f26e30a7893d12a52c658bb1851854bc8993d29652878878a724bc9b951079334beb6226e2927892614a2044bd391f42922e4d887d0f10f5512f44e47889c99a2f4b2ad20f627c4389d27a9486145d8539665c8511561224989b0792941e4951393343c54b07960c24c8b3629086ec279e26646688b21e5b48f82ec791f4bc8b4a421029482987925221c9d012b4a26c6688b0fa43c4a8aa574b107912a2c49796126e484d1)
(br 142
(k 9 28 0xb12a2489611a23344986d0fa12a29c4d84a94a0de9688307110f4dca792d28e26c4189512659cb30588b52444b89519426cd10b1334790cd092be88d84ba9e2ec838b2a9651d390b50a70b3294559222923286d25a2f4c70bda92544bea0229c952361cc3f85720e23c3b8d116127c24c7129644cbb8870f219a194a51612c45e85256329644d3709090623c438bb17a44cc72021f4c909c9928681dc2d4c8a9e5b44da727885288d9213344f866ad22561566489545428e8d976404404b111b2923e8588912421e4294b3116788bc91f28e1f4bd16926e3c49992118e3352d3a417b13641d3951c25c09f1f46d0f2bd83e9228a87498e44c0ea3ea0635206751d7322624a4b91b4cc15648a8255453c78a960a70f11f57522a25c4daa21392a22acc397923e4dca3b4a4bccc8511622361e5152962484883393e23c5443110e28e819790a2454b508db0a908174296638ea1bc4385114a25c791791b41c84d22a2663c47d0a50ea544538ab12e5a8998971765883ca42968122c291311e3a89b1922822892508a2d486871334b9)
(br 102
(k 8 26 0x27a16629c4b89b0fa24c790a503c9132cc3685d0e21cc5a88a0e65588108992a0a21c48993a2447b09121e2b9b21b229e1e483b12434b2a721562c83d85392a24c9687d3a40e23122ca4e8f6504ab14b06621c671075dc1084e88a44c499920baae25444e94f0a72ac9592d27210f19cb092d36453d472cc90889a0628e4ad0d4bc20c8394f0b24ac3f8b31ec4e86d08a4bc288f21c4648870a719c29c7d0de13a478ab16a25c2acb883e8f61562e86f10e144928b512e26c9107b15646c9f91f10e1d49783d89b09b085470ae409720ee1661e4648479163e822c3684a488a513625c40d2d1032042cc6490f2565dc438970ec2cd130c9484b1)
(k 9 26 0x51d3325a998bd25207d4cc7f2d647cc389b116838b304192e2ec5992b4bc2745113305d2446710725aa593f0bd1667480ce3ea5e4b4b514b4dc20c4789d13658c59c4d1162448709f08397623cbb94b1064fc9b881116434598bd0ae16c43883a063e9415ec1667494b31c2069691f12d4bca593748425c545331471765ac4889b116838b310661c9f9370b110e2a23c9374bc122998b311e2ac9b93f2065a8c704f8974cc4595507e6b4a096b1394bc9ba4225628e9990358c5d4a896318e5b45e9871164fce96142e4a593d29246c1f50f0639922e45988794b2522e4458f20f29789ea06ae84a55d24c26cd10b525226cb2903192b485a89b122588e912f13713723652c9593f1e4a52820ce278648d621e2448712b1752949b92a1562f5030598ab24c9b0930ce748959722c4d90ab13f2cc2c4b52ba8082f5751622e429d7335a5042c474a0229e9e8a09062c643859b2226e49848a068aa6212510625a5291f12a4b821cb9274388c90a523c2f5370911f41f44f87914a1fc3989d1dc3644b8c91224d85c84d9b229451021c6493a30a4896225a6c85132c17a26c2997215c3898311e2944e88123e6c426d4131c18e418ce404498689370910fe638bd1621722f45886523c4989b86e1894dc9f09d16224c4e47b61c27a9b89f0b10dc748832664e49504e2d660c6386515c5849b9014bc4bc1e49693a404a892104e3a4589290274e45e87f1dcb30d108112e1d4419b258c294b32522f43d87d09b93a5c83b86626e1ec910b91b219c9f91e2721e440cb91894dc4b8712024f8948972c427cc72d513))))
(br 56
(br 128
(k 7 22 0x44d312da1f4a392b1222048f82d5314dc588588af4542bcab17d1b29d82da89a1a2cc9da722263a444cd931c40c49a96256595290b096a40c8a8d9192ae82bd150af2ac868c7544624488559623a41e4b52964351d09112f2562ac9b96a4c48e93b2941028a95113b364c196725e4e50f)
(br 62
(k 9 28 0x4343789caa2be91b2c24dc13e5c8c944c2c84f8f24888114a34425c9f17a46caa88121a1148389b5444a8a12640942f48d8eab484f90e3422684f9622dab287a92b07243483a5214a5c8732c44ed031364dc9f91b21a12e898a114726e598a782b966ab889922162878a89ea2044589c91b2544a5312745947a93107b25e8984510220e4ec25d1326e43c9893e21c1e52923a248254af0792c4488591562cc2aca51922f46110728e162254790ce4dc4789710e24c4e5131362264c84da3a2447a88117a36852d4f2061ac278b31022f49d8d10a79722944789d0820cc3c85c90e19c27d29176898ab0cca62544dc9391a21722742bd652a24dd4f17a9789892f07544d69068a7241c8792b2064dc8d8611661b45e9812d28e86053925444c1e51d0af4a4b107525641c558bd244b514f3a429e5791d17a2043325c8951322c23c93f13a58c9d8b53125a440caf11d2ce9b89b2c42c453d3716a67c418932e619c4889b12e9885c88f12a43858a3626e9488e93313f2e4e94542e40a65c9665a44c8128952a26483d8c922c1b415cb32c42bc5c9d20b92cc369892725a99a2d24ec3a51d16a4e45c92912b1ec4083991612f2665c87514a26c58caf13a15e7a92910e4f8256b3929102339611364dc5c87b2ccf1)
(k 9 37 0x29e32c818c72ca2544185f23a4c4c38a511e51ccc8cd25e5993320e0b92ccbb0bb21c2646b10213e4bc730f132c10e65a364a413e2cc418bd2761998ed98970f10a113e5c8bb21a2748b05d9330e62644891d11ed988320661c668b325e25c57282095a820668f90f28e4cc978572cc41cbb1022562ec870bb1ac8d89d996043972a091625c2fa254b317641c418974758315e18313a102668b92cc358f50a52ec578b39221fc44c8728e1212cc66a0607327d3b0b31d2458434b310e72ca3a5e176838960bb2522e4a3b6610c9d92b2ce1ac818830cb2bc4b8360c7172a08971412bc9489f25e46cb98b512f2ec1044bd672763349588998e15cb304199a3c49f9391ea32c31d1359418e2e4a116a2545d8971324ec20d2f13e35ad60e659c9993b0a54749589789f0ae2428e899a761cccb8c72cc688459ea2064cc8ea0e2bc1fc4748f10215c398860e64b82b92f16629827e66a9e3a45786f10251c832ac12a6886889527444ca10d14741b49926211b2bc98a2a204294910af1427485783d93a21cd909b0d9434b08912764a43288f142294c91390ce6686689d1b2484ab89b26e32c578912ac30246cc940c5ac0a64a47706ebb9152721423c44090f59c26cd911621a23c1dd3733427266b0e1324dd570cd14f21a33a8e07b4dc33a76077265310771312943a46723a3444a82732c2749b93330e194ab95e5985788720e23c3b85b21e12a4f8f50da0e63c4912522042bc991660f23c43c575294bd11d0af2946692e498b1)))
(br 42
(br 137
(k 9 25 0x3d89f0c924c658911023a43f87f334b515e3c9891224f44e97d08f21aa884d8a513a27e579b213e2f458a5225e2b6b391d2764a4beb0e09f4a54b0810b12f2aaa420bd2ece90b140c29486a72122344908cd0f62745a8b10e9474b192946c2525d90123a4e4688af47c770124b527c368499222742c8e919236416a868869b24848e9291d246caf09f13a4789b09d09b3645a897a724a44f9762be4043689d0fa2bc64896a521769c8c3a0647461d1b2c4870831222041393f14a284b908687b53c979832761364e4bb9735f45dd6712646cb091d0ea29e21a3c86683c8cd5449c8a52e5790b947c2e4e90b52749e857a020bb93b53d2109f2d427d392364cd290af1362729989111e15cbf86b27e11e8e91f2025892e2a23a42f4c90bd3644fcb11552d424cc189d29627cbb1721d227c7d19a0ee15e4f97527e9689ea3a25a365011211922bd294dc27c1362f4748951426c57720c3384d9922d4b19010bd4745d53713329429ea08a093a62413353caa8664f8b52e658c8e93713f23a8d97623a8f873090820d774b4d69410cea786b26e46c52ad64ecc7)
(br 129
(k 8 22 0x11b5e4668f21f49d89d15614f4ac99afa2f46384a90716215656c9f84ea665791b11516219a4aa3a11d614c70c72f4334a532431d010578c70da1ac4a91d13e2f4808793250d0cd204126668a70952d44f8bd0b5294588cb2026c84783d92e2668397b12255cb110720c4bc5d21a25a6688b53c51d3110719a28858ac619a2c4a707b31c156bd9331b23386cc9f1924e49790f2369089688f19a4ac488d916a16129d772ae25c908c72969d8324a0a9e2c22eab6a564b49f95b24a09e5b5211331225e4ba98337613ca095127243c9fb32141334832aa2828691b14715754453a5e2ea0a666ac60f64ecc7614b9)
(k 9 30 0xa894f10f4545ed2f23e2be8e88faae2c253d3f16d46c324528b94c42e4f509d15129e5889b1924ec668b51ea3e8878f123a262ad93918557cc78671314fc4352d0971414dc4f91d0f657c33a9e27e1b22aaab96257c8a8c91d231c8e95127a14e25458a1e19266a76b18648a5102574a88b525256c8793f13e4e44dc74a764bd0115b23e21a9594b18e2725c8a091d17278897aee2727a85c8f118e26ca591d48447429cf543c09f53d392be5dc7488ea2a3d4878b912b3344e54158c43c8e83e93e324749414c41d84353940443c1b2a89571d251c80a562728e9294b49f90621a1b45a82ad1d0f61745a86107b1e495066a5e1e48388f0b24eca113b3c44886c90220e1928e93e1922e64bcd90fa204bd0bd12a53c5086499a4c4474f13a41e446cd910e25c364f11221b2658a70fa14a4e881142067324cd0d92765ab262727a84f49f0bd3d44ea524982bcb101f4af2c4c912a4f42d427caf1e426c47caf2ae31c7893d12adf92f09507d3a229c2ec9528e48447962294cc9bf1e246c8692f4e42544183b9366c8e909f15626c5dc59d2f2c52f4b44b57524225ab382510625ebb8838ae19c9f2ae2ee9f92b53c13b25d4f2f453d4b0833a40a651c3996753cc70e92962889784788113b274b117a10c4190d09e3a4958fa1623244d8536fc14e25cb117734463ac65c8bb83da76294d68af0ab19c20c570956fc3f85ca5e4884a44e93e46c9790d1562049304d90727a56ca7aee4e4d687715e1024e8a512a24c58cb52764845592b1626681e4398811362ac9489d2e453ca89ad0fe2ac979572969085e92a4f44e4cd091242334b11391f4f51632422b66c8910b266413c673621ea9c8bb126242648e950466448466afa2c4b08931791e43348f0b22568d8639d20ea8682c5393c42c42c57921a454bd0e9236294b0a5a11e1e4b547533)))
(br 77
(br 128
(k 6 19 0x27649a629b9732ba584b68a51064344c52b13b4b497898a2652c44d3917b4a45b45cd3131c4a4b989492d4ec97a1e0914542cc8994b2c51d)
(br 150
(k 8 22 0x4542bc9352ccf84fa9e55c639771760de8796528229664c6887d0ee4e44ca3a46c9789794f5cc51d3f2cc1d2959061a225231c3d8af11d3c54f0a7a3a51d571261569d93f14e5c487a6616226e63caaa3a4a44ccaf27e1625d474a7629ea58a5a3620c474a793713a57487a5621d6305fd4f4cc8e89511624d071732664ad0d13310638295874a0e43c1153709d60469d4f27615629e084c71662951d0af4bc43c9c92b2c453d3f3345948691b2e213e999633b61ec9d810b067047043da6e1fc5549fa5e21a53d3909d5444dc9d8de0c727c31cbb19a16531d392c625d730c726e8e86754f4a513)
(k 9 30 0x2c44e89114a254978cd1b22ec1e4490cd3242647a91d122334398650811320fe3a4b11a24e47d07d32424c668b12741261e4b313a2c4a504c96623a2ec9313944c0f4d90a114a6693b6142842c4398f23342486d1b22742703c9264a8ee12647458a0e12a1fc1fcb314a2a24983b93a03c86ace26e41c2c49b8e63344188e3064ec9293f21a53cb19311b23345d4499250fe58cc192f2664e49f96620cb9a8e06d1622547d21c2544988f0da27c2783e966558589160c941c368770a13341d49d1311264c8a58cd10614c559291d2b189b88e26e4bcb103ea3648513099a0e1dc1dd5d07d1b424c2703f04eab9211b2b395e12a2449709516215e3b84889f1b4908810af22c4194e31c5c8528c72ae5449986522a1b426ed890d3344cc9c95122a4ec988911d21b46692a7892f2ba5048686510224c3a45d08a3448a86d13e1ec4a8ee1a25783c51d1220f2688cd1063243f9320109371edb125e1766493a17627e63937192454579421a22946689d14231c8a852a5220c868931924756718307b4cd070638cd50431c7b23a2bc13ad8a0e4bcab11b51c324124a513a4384745c4a56c4668c924a4c41e2d89564bcb994e1390f2488950af26e4e88799a19a4c8e925219a8a88709d2944bc529e229c7d1720450fe364458e924a2ea4897214f2e48109f32453d1506548444cd10899924a8558bb0f43247d0912841b4f10991b21d24acab94725229c5592f079474419816f42483c9723c4a5097a721e4689ea1662545383a86f2e47a87aa4a1392cca50af2ac5d54f1472c64ec559392829f84549598e43ca38875cccd61451)))
(k 9 27 0x819330b12665c9930ee28eab90708e8f62ce659931764384385da662ac598fa0ab47449a8e12cb59030ee55c4395d13e41cc983f252cf94a25655c439330ee23c28e2fa0e43ccd26e11d2d4588cd17231d5f09292b51c4388b33261c908930874bc8395b2e643c9b95f0967a8830f523a13a4b92d18e41c9884e9514dc2188ea36206438e618e26655c978256d388b67cd991b18e5cc81a8e59c5f26e20d831830ab8a251c4b8748fa34e3b88ea5a19d3310e306474b08a10fa22c4f8b10ee63c4ba06266d996b0c74c4a5825da710e51c9496b0f68784b94746c57c43c2546f2cc638b52a21669689713e3d53758c28e5996712e4b464c819063d49098713956c4741b11e27c6584784c896334658b303627d3310324c20d6b06692f2ac2992d3963d43995b09592e1ccad9676cc52c366a3ac2434a884bafa0ce1dd5f0ae94b3561cca8b1e64c598ab2f663a6610e49855ad61d828219b0630625ac60b3b0622cc394b03b5ac8eb4e484c9a0e0ae27c2e44bc33a1a9989992e23c09797286a66a385cb0e21c0ee9789710e3988b1470d3a8e97a062064cd070b90b351d150a399a6382e52f52c4ccf55cc12b2e43b28e58c3da5204eb0659a6e0ce02e8f24bcad90d2e494a6632c1e49089520c274574b11727a8ae89d2422ac9794a16652c97aea61c3d45c87d22c0bb4ccf52be5ac5a98718ed883a51d12e50427cb124256cb588112a2649c8b3a5e4a52d08ea662d45596b2be27aa88b31cc438a3a0e28e60c3d873252205373c45ac0ed2b1166acad96330e4dca5a62a781d9552c63344e8b523623c818b897324258c419395acc182c4972f63343e8950ee4dc8d8a512d2cc418b51269784b56763c27cbb17330663824cb318e1ec8e9010ce20c9c90310e63cad8de03b4cc818c749513)))))
(br 77
(br 182
(br 99
(k 9 33 0x8e8a72ba4a44cd211333a43061ec791fc20c9993b6cc3c45292a45458d0913306358c4317714e3983a9092ac898299890f6594368392e4278f11d24f49485d22a21c66481175264488d20688ea264b910e4f51d02ecd923a4ec690f64a8908459b21042e93d1334746694a09985d10a5c8f11b2254488cd1e4a70d9504558988cd2421b22669090d5d4458aa0a11e46c94114a89834469252474264d914e3342647b4244cc26418c7a8f12e25549497214e528f2454298ab1164248993eac8418958ae94d27a51cb285c90299909276454b984fa260f6598a715622a4c8898912548eab211464aa215d4c4869292748d853c55a560cd51c8e96710d4dc8792b27620e53c7318d21eb2ac61067897714f0eab981ec852ca4349599d0ca08cc08a71025c44c83a9b24a45748ea2a2ac1e4950b91b24a44e90d31a528529a223a788348e92e24849e8ab19a2746889520c5748e93d2a2434b289892a344bb0cd1322289da8299821a5c8e919a4ec55a66242a09420993644283a81e42388f1d4908d21949489922a5c8d1075284172b294a1d2228cd866a1a4e8349592ec565891592764f45d989079274528a16340da5c8d14741a48e9e2276a096613b26e4acb903a9b214c278bb262475331e22648a85d92a2146886c9560ea5093e15d2845949d2d63349d9672aa264a091d14a89a5a1665dc8682299a1323d89f0b34745386490d18c948732260e62854f19b55d01)
(br 104
(k 9 26 0x4b453c4b53123a2542148f13a4353311d46c7a9090fa2de2cc5d90d58c0fe9695626664a669ea5227a8790d2423e94b27609c4a81e0c61f896b26212b585d812cb30fd830af13e7a8908d914a2548788121a08511d2d212ac8b395f13e3982c5594bc274598b296207327c9514a898d596317209ec18f515e1ccb5af622d3709992f2e4832e60791630b622c4557303c1b52d075364b110a1ea4e8a103a9b2484428ab2941ec3995e17b47486a260792e4399292265645290612a3e897a1e4b85c89998f25cd198311359caa8c91152ec25c588fa22c4183aae62cd7709ba7621a9595f2ee324bd8832d62ec979472e622c59aae12e44d0111323a4249090f27623c868969724385989f14a1cc4a8ab15e264d196724c0925091512a1d42524f8752c44983a8af2742548304925a1263983893a4345897613a364a50a511d14a2c45d8e62764090956413a5888b14a44c908af212648ab9370b10fe5d8c90d60d29d88711b5c48f04caae25a58a020e22c65890125c77)
(br 134
(k 8 25 0x13a0348ea5786513e29a98855364408a710e1b2558254c92ec27c8503a8ee13c4088b13e1142a9a5252654c28ab284285211311425284b9474042564c8899922845283e966404cd121226524a097928e4c49499514a364b29550b3265591214742ea4cc4085512e4a4429511165cd6f1372ccb189d2e410222c3489f14a2e6ac939072694b90b92ac5d8870cd4848982951319a156578b92ce2264b94710e5094f264cd20e684c68ab2d2404752621b4898af16550490839252ca851cb910e4dcd90a525e2ec898851424e49d14f28e4e44ac50ab228e4dc99a62334808898b3265750990872c65c9472021144bc9d554334898ca25e1a40de3a9665042285d14e2945d92a96890959102294f1)
(k 9 26 0x5649993911e0ee7889515611c5c863c529e222c4e96327a4bc4ed0f4a44dd1d1bb4c443c8483ea6e5cc45a8e1330fa9ba3613a09f5648e8afa62589710911b48483f8912e46684a8ac90929e789311336cc5c84310e5acab9764ec9781e49f20c13e589024b4848991422946c93119a1626487f0a72e487ac655ca399b3264ec8b0c18962ac3d93b25e1064f95e025c6489d29d474cc4390f25e2e5731590ab9e20f51b4492c21624e89488a1429b91b1dc5c8ab052ab22c48103d8ee4bc7a95d2ce2e45899a11b03f205374b45641b44b4814dcc89a733e5248d9312ba238bd83f89d9b2244848651762748d88ea38668408cd1225743887b09e2bc3fab21f4458f503c03f2b29b88e4a9669584bc77077212ac8e644c2e4a889b93e0bb1072e49b8972e210c3d48a9832ee4bcb88952049d8cd23a999550bb97689ab219a0b94a45595534660c7887319aac95e17284862ca126e2541dcb114a474ae9662668d852a6e5542c51d53c5085090a162ab92f21e0852cd3b17721c4ac9720e12e5384295613e2ec6c8f12bc154e9212162668669060a526e999292aa55cd195130621453c2ed332123348121e474b94b40bb1dcb312a154398851b2334488ab20e21c538af24c54423c933242cc9b93b2ae2042987317203c8d96f12e29c8389f0c645a420ab2c24b43351b32e44c509772cd01))))
(br 168
(br 99
(k 8 33 0x4e8ea564488f508a2145f11e09c458730ee13c2d8631e25985d11204b4754cccd2642450f05e0f62583d90621c4f825451112504c90c922a3c46c8811ea244969760ea2ec968a60f5334898bb24a154259591e21744488310e3244c89f1fc4245dd1329208a5990d10e1746693b13227ca113921e4fc8a92d29e20c4f8a72b2808648bb21a4b42665d8fe1d51d0830a208b474564b30b34acbd89cb0a59c9f95d2d64ec2669086b19a3a49587f1ec7507f21c1d4155574751fcd984e0b34843112132413a288f504e2154911526420c489020ea226288870f6228c182d8668f64ec9483da9621c4c85d144908b791324a4cd1d02e8f63d55911d24a96ae21061e4849752422441e4b8a6625a4ed1322a4f9720a0a362649f99a356a79212522564a53b14f21a998449014b426433499a824842e9090aa4a44492556429e14e4e9590c64fc929091326685d0d622494aca1333249f133474334f509f284ab)
(k 9 28 0x968bb1564bc9d88712e364c187713a2121722e8951ea1d4ab97713b2123b91d2cc1442525991d4ac4b8a72bc1374ac808952ccbb8a71426685c90923a23c3f8a119a4c83b89520c14e5585393322a64c8790127c9d8af32409d2ccab9470b920d2b2765dc2e51d13e3248b14709519a266578439720ea58c8b1091ea53c4a95913e4045c8a12cc46d2f2769597757411b2cc7712a21c29cb912eb98794ac508a49ea5348a89599a614b790125a13a5dd5d1092ec4590712e21cac85c90612a278a720415e15e7a8cd05792aac8a49592cc1f4451021664e82b22490f13760c3fac655ccd9472764584aade959620ee274730510b291b2cc948ee2569b850976166b989710e29c114b909d9472ccb10b11cc64813d3327a23c9294f0914dc429290b93c44ecd915d26657832a1221c9f0b326e4bd390c912e4196f09d9372cd0113722d3f0b319a23c328e91b21cc4286693a254448991922bc8e88714e2ac930a089f4dc2993d2724ec554b7895176978c91622e41392512e21d130acaea05ca66125591d45592522a2cc2e52d0c215e2b25989710e1148d88f17242827c588b308a68427972154d912d19420ccd08a885166ac9130ee46c329221624582252d1564a8c90479922049303b88f2265bc4985512246c6694215e2cc978508bb1923b9070b309d3709111c2eda109f2ac4188b0bb254334a710e3645148428227d1308b2244990110e2265d83a9422ac53844cb92bc928898968f127e4acb91412ec5987887913c4c939564328898fa2542265c8af2741373644512612cac8ab0b31723d949079284898990954e48099a2824e4999254750d))
(br 150
(k 0 0 0x0)
(br 175
(br 128
(k 7 30 0x97831c9b9572cc4e48dac62ead18b11025c44894b0d95544fd5d27a0c72cca3a1e98863a9e26e9d8d10488f6669662646889891b21a564a513914cc492f13e32431cbb1624eca39a315e21c9b94f14e9585988da6e499290914742366691d64c0bb31c6899b2aab194f13e5dca392923a4bc830b191b334418d12aa53cabb060734dc4ad6121e5dc34459a3613b1dc932e621c5381ecb323a638959068a823c328732d25353f21a2bd13)
(br 40
(k 9 30 0xee6890f24a4ecaea6608e2ac7314e51c2188b1022628683b94215e6685387720c5283489d132174174e90d62542544899a27220c334324604cd20c0f86314a4a43f842891484504e94cc14a668991cc18c6b0a53c4ab09f06d20ca131c344c71d23241392a294178a10d61e44586f11e1fc9793b21e1ccbb95708f15e4bc789774dc530771222551303a9a24746689914a60c4194721a23c3f90f1222848989f0ee4989b93b28e18e95a0e21c0c66386d0fe55c8a898a664bc908529062424989093d1126886393a0ee578274d10a53c4f509f06331c910c72622747a86b2841b210250a421ea68a265d83a45c44099a29427c9514212a5d8c1a36638930c734423c530c721c8990d5cc1b11065846c98e266365592aa45479159524458230de0d25c4632e626e3583f88aa66668ab066a561a47889f1591594ac9d8f21aca48af1a22984a55d1a23984cccd43422a9989999a5248690710eb3899a5e08f0c43a9650ba0dc20c9f08e22a838a712959c579d22664acb98a099a266978419163444cc66a6e21d3f08710d365132e43a42ae9589d9026c8cd15743c368869721721e46690d22643c370472542ac7891b1721a48e92227250878a9214a688295470792e4458af26244c9791b2ee3c4688952ae2855d0a395d5644e48e8aca626684f24a19a43c4c9d21853351b1e20d29482792a638668a384a83899a4e55d21a6393707955443d250fa2ca9493d2264bc4993a133334555131ea474578951221e24fd3d484b3)
(br 172
(k 9 24 0x1fc4a84cc9f2c6272205212122265782ed3325e424a79e23ba7e2ec2bd3331258c8493128e26244cd94dc4fd4911613e2ecc1947073073364879621b2409a2226439070b109f2c610c4a8f2214c197129c44d0d049102254830b13340e69b88309111c869830a38f51e4d108310c908214408d22446694e4bc48494a262c644caf018ca72763456322c0d220c868530e6b192141cb90b925626610ca75cc4cc2c4908c63349d8432ce55c29827c912045d47f10a2625788321a1b26884f899a5614c9d8851a2a3831ae6424839561154846895724a474a396710e434538951562946692615e2646689110a1fc11e2269b86f4fc5783a8a51026690f11c2942185789e1b86443b8862bc1b85793e43c0c69f9220b89b84dd3f12a1b2b19472964546688e5dc334f506e43c1dd576642ba999ab1e245455cf52ee43d750af21a1384f4772524346c8910d92545c8a50ea13b2924344751c7903c9b2294d10f1098a8eba8949ea5548aa7230613c9483e0e65dc9b92922cb305d0349e2364a506d474848e914e4546688e9220d12547b0528d2334848668f64fc1a5410b3344364832645041a4b314a1741b86b11e21ca10ae83ca56999791334944cda307b51c1a52922a1331a53f13162423c90925252454d98a710e20c8b0552420f63c93f11621cc4b262660d2266a09b30d621d2b20e58cceb0619a1743c83a8f621d731332c652c454cd1e21ac90a3a5c82989d8f12941e208e3a8a50c63c9252e48a8b188322c5050907f2442e4990e92ac1069988f1161aca127cc7)
(k 9 30 0x2666689b92a3a48d94b25e2840cd71cc71721fc358232363a4979a72e6558a49622769091313f1a25781baee266418489a23c4772124ec398651b22144242cc7488321ebb93a09c8e80dd772941dc2eca52541dc5282e264474cd09f3245585595e4989b8af0335372ca1b96f2520fe9793f07744c1388324d0d08d8c5a6e166b58bbb06192a58ab24c62dab10627eb9963089a7e2390f31e31d971710999763b9212920ee8e81dc93434419093065cc4588e88e8fe6383f9ea43cb1aae08e4dd2b06312646c6684f0474fc8e8e3a9260cb992b1164344194f1562cd4702c52b15e5a48495729643c6393b25e64c254ae9291224aca58e925e2c48d8af4cc5548694931e2044589e93e2ac978b916246c730f548431c959061dd6f10a4fca70791a21cc8791321251c9b89f21a2bd6712b2c62c4a793b10f64d0710e13f041a7e239a21474cc58a560bb21e238c60d10652c44715e13844c2c4d14dc6d09f3c43257711308e4089ba92162ae8cd07309f3250d1132844dc84ace0ba44cb311611534427cd921222c4089d07325427ca10b32446686899224a2267a9762928783d8495743440f4d90bb2542549119243c8e88aa9227e364f110f33423a578cd4357701ba664ecb999721243cb791b17658d2b1dc6242566ca6e124a383ba1e1c48493329432459c4f90910a238af25e24cb9883166558599152965244593b11e344878c90372543982597615462c9d92660c1cc599ab4dc1dc95ade1665588328eab82acc912b12a5889329c2c48992b21c162b190f2ce334a79932764a45589341c7d))))
(br 89
(k 8 30 0x202296a390f0399295ac4ad373351b404ae9291eaa383c81e0ea2d94b14b4bc3455929e0b9565671e24840c62789f1ea4bc2b24f8b623c3994f2269f89783e28e4bc62d594244bc33537274470515dc19abb866a8e52c7d04731e404335391374547889ba1253c3996712b5643e89d1594bc9084e22c16c3a8730fa364af2e655c0ea574668f12aa6744fd1b06943c574f55dc4291512b55c55c271574044ad830fe0e60d24f4aaaee272808272522145ad154dc33432899142142248810851392950d15d3d41249d4bc7704c5014dca5828a723c48a95d2660694c50f15d2e45759b12b3d48496706953c27eb284cd3f5042788b1130f213d77564296878f147447495b0615d2b2b2aae028a3a3c92b21253c2ce8e92b11d42486ab22022292918d4dc1b88e89e1d2244a49572babb895a8223c4e88098d2c68d93f51cc70a5055c3d5dc2752f0da244278ee1224285304f59c3649915e25493)
(br 88
(k 7 15 0x3f90f1223347895d1674ac4e50717746d6315960cc992f14d09d1b20fa0faa3a2a688f119a2ceae93f11c988af31e3345c90f03e88e9ba5623a9080dc2d87715eb793f11b27e204baa4212c2992e13e2ea9091541d33098ac68083d4d104089519a5740f48513)
(k 9 26 0x959631ab20e19a4c431d1d2b24a54724299899b2615d2b2988f52aa60c9590924241d8f1334bcab859da706f2d60c923a1989f13f1948d8ee8985325621a838214771ea2544891d2b2bb88b09d0d214278889a1a2565593120c41c0e44e86646c4592b09c2ee41c4f86600c0d96b1564ac3707755c2443a8ab1064b95e26e04f15913e198ab2641792111209c4e8830ea0ba4b95720e13eb595e2624dcc718f18c7309795e26e8994713e31d010b581b992454788d904e9b9470c643cb389113260c4089f14221c9303187f0e6638e92425286382543189323a4bd474cd7309583ca66638a11e44486b10e52c458811d24249f0e64845785090944c2de6393a2424985294725255442a1a1473a4274f52544350107527e4844992b0de1cc978830c622c40895244102848c72ae4fc899b20553c490a3a0b798e6c9753064bc8491312b4dc8e94911343443499a420a64984582898e4784c4c7226504498439164e88e93118e8a88a90f2268099213127c1c469242434948610691b4978851021428489795d27418e9892113a8a88995d22a204455311b2a0863a3a689762562561394ac8aab23c9410d63a4909770834bc4f92926246c8793f1770c712108e4f89f9d22bd590ac8e931d312822e28e81e4c725c4aca391528213cd109fab297831d5933431d0d4cc1bc2825755931d1313328e4bc4fc4fd1316caaa6e07944c87045a5660cbb91d12b18c8981e49f2729994713f3446689fa1a156a0ac610913a21a6c91d19a245132561834dcbbac611511c668651d22443458325652caaa8e2564fd8f09f2bc60d5718f22c27c86a0e0c6b989f84889f1e41063a9d233aa58669392364dd8315d272348278b61ab1a5a30b3b06c9895aae0c63a5730d62c643884866a1a575131152aa5ac9b94f0a64a4ab91d1cc44cc19332921947a91b1314743d4395c4c7144b9)))))))
(br 168
(br 63
(br 92
(k 9 27 0xa7827c27d672361025090f19c17c7504628eb18a388e0ce4e8b107a8beab96612c58d0711e33e156b19552b623ca798712b55c2cd6721e46c8b09f14918315cb325e1252cca6a461ac2588f2ce9b88e8e62662464f891a0e4742463a9162ae15955d4f2cc53c670ab09f2cc9bace1620572cc9f11239859d3330665cab9872364bc588b367d2109f02357d13016a2d98748c9f1ea2148d8732c62645090e1291eca09552d64bc2669096327c4c92e166226106b29ad4b492895a660e64ccf123629e90878a8224244d550a3ab221c6688f156484a49552822244b9254741664090a86851d1524a22451ca10b120e62c979970d64942593e15631633ace156458558ae12119d550e61152ac4586b0f60dc59858ac61cc8f03996611e4583f21e51cb1aae0652c427c589562744c92e14727c8709713e89a061060962585311217441a4658c2393e2144cc4f9021ac3a45f19a1924e86f11e0794cc7b0e919a118429320b6274a59672ae2044c8a10d63d4870b193e2424386b142818909331cc21c818f50d641c998cd23621447a3a1062044c8408e64b8284a092153cb18428f61cc8e96628248c9092523652c9991d44cc7)
(k 9 25 0x952b25888312626e5a8b31165242cd1b25216674a4207d3c48396f312584a48972c620d2b0398b323a2245d92312e898f12824850d1372561f4509321552c48092f272244d908996f474508d92ce2144989f10281859d0327411d1661cc44883244408f11425a95d252504b28d913a22c4398e2920fa2c92516a2144c95609998e51c6592f1621e4cc8870e224c3e8771322545249f24a23c913242065587705598e21c9b8ae5042292f2261423d8951134344986383ca564cc748a115d1b23a4398592749789b9620b210c45895a724b46c89598e5586c94f0eab0858a260f24050d2cc16a4c8390f216658a3a0912cc3a8d912b3a44384b96a44d210b1106156458790ee254c933410a5986522a4e44bc9115d1d48e85093e25e2a85d0511565548e9631f42cc7312e18e4c88910332c4dd130850912c641c638891b21752b2ec14231c358835d4aa85524a32c3988b08a1942e8d91022246689748443a12398ab2aa5849791330612a4b8588fa17c3b8871632265d97310624c2c4cb08123c4590908b334244244ab142254be8572cc32a599650ea24c5a89510e44c4493a23a29e5882f9665cc3989325e21cf10791124a4176a089f2844e83c99a08c3988716744c2d45d31cf5))
(br 129
(k 8 31 0x172899812b222c358971560b315615cd908a6687913224c8085999a6c93b25e4842490f1124e42a89f0f21444c92a10a44c3c9420b32263a8fa10a438cb1210a2274af04f98d27e504498970852847533a11440a120f23345d04a99a8e82ba4a8752da1dc45893132668af2c2648668af2fa5845c82049d59430879242588910371561094ac6312e5dcad95724623c8791d0b12c29983255f30e5cc6396f44c212b892b2ae3253f4941726c8ac9224743c97a1563348e8b12724044c89510e2bc87a7a25e4842756f10e4f4658b3a260ea484af08521a8e8b798e28e31c6591316646c409572f42446392a24c59c4a85c98e12a559924042445c8af17a4caaa12b0cd474ab24a22c4985591e1928d8451024fc4289713e274264b12ba484b087927221c2cd09090a9e59cb09570b5a421f4b397b4ac9293f2725c8479611625a46391b2f42e4af11d43d15)
(br 134
(k 7 18 0x16a4389591d08eaea55d232825789ba361b2b289c8d61425552109fa464dc998792820ab48d550755944e9720f22145d495202284b289d0bd2d440b4a14759d63159494b1aca57c27d372c2484ac8aca7e46c46c9faaa5ac4fd2314f2aa949010b94745544ca821835d53944c1d52b2d246ce48a113f1425a599132b29592722c6c48cd96a2668984dd1b5dc20e99a4a1335944aa821722551d075484cd)
(br 144
(k 8 27 0x1371023645c8c712e4ccbe8aaa5217753d5d31e5ac2ad41137424424b31094bc5e53b14f454878458b11668e8afa560752844cc27c4591d2ccb911d1ea5e8899061724b8398b521c838ce0c72544245c93b1074749793f19c9b8b148c31631c2a9722c45985c9564246c8810a09ea67497aba0ba948b6a2a13353caeaf21674cc8492f29643d251250f54acbf97121e244918b34dd590554911372e5132da4ac555412ba564978b88aba469d90f0b912e2d423d132368e85b45589723a3a98327a1cd0909f256504978ab4941729b8e94544dc9f93b1372c4979eab78564215090f620caf21e21c9495522a1cc8e8791120e66c8b514421c5085e9224989991d0b92c41d49127a3642d48517149420c999ea24ccd)
(br 149
(k 8 25 0x12e1560ab10aac87d4cc1e45ca3a64c9f0948b93d4c7055a660dc258b13348484bae606e358ba90958c8e9070ae204b98c757c51d8f2ae1dc219830de5d86c9160c70c6998be17a4388e95720e1dc5d89f2bc41d6b2762e22ba4955917113a848cd1024f42e4b113d5045746688b18e2d44892a0f155d1d08e95e5ea4612a17251c474952ed2f07b1564f40a6d987910a2744c85c9564f857b3a13e3b84f8299722acb50872042bc9f84c96a668bb0c719a25c9e8a7a6652c838ae0c7574a78871e22e44885950424414cf52f467422cab47427d2f20c0462445783723e1320f93d0de23a2f44589617cb1881276122668ce2c42b87b13b1565cc41aae2523b819cab4041bd1b15505712a334928fa2763787711658c9e9012b29b81ec9d1422642ac9131cb3)
(k 9 27 0x9f58c99a8227cbb9a32be43cab99329623e9e855a524dc58d3b23627a254504cd99a12a5d93b4cc4ec9bade404c711b2bc23c6391b11618d830b518e2ca6690748c2847892609b94f334c715e1dc9e9011261f45896611b1dc5dc4f94b25259caa96f2d64ec9c94124a48cc730e4dcafa2611f5044bc6384995e46c9492315517731c9c94144c31c31d132cc52ca399a0f258891a2a0f56d5655757b11315d2726687310e13a3288f9762baac85d15d324575ad087224488994245c44dc9522612a7484bd7724425457b3249416a13a488eeae89d8488eeb08978ca0cea38928b884aa6e59c2e52510e25d131b22c25fcb28b91ea52cb399731e5ac8088730e4e54f11325e9d84955d42426e4895d25e3d42285916220555123172594ac87d2ba1b2929d23329491527c2e47a8b5112194274458bb0e63344b8a62443354107aa264f4b58cd2549d82984892a59825429a465056f0e913e1384f848a8255889a0263823cbb14224c6484992251c2448993e09f44d2f1134cc5bc49a7a29e4f49d95728e4dc8fab24a453caca2a0c747c5c9293d45a44f84896a9297a9f91d))))))
(br 137
(k 6 18 0x732d51b1222c4b8a6e20c9e8bb0daa3a4a4a09722d4589712de8d95532e56c4a53d24a535211213345555d10152c3450909f21c21d87)
(br 167
(k 9 28 0x356b38ac8f217258a8e4bc7493d2520ce7a886a6206e668ac95d252595bd0e69988688193a3b868a960b106e998cd1062663c94b17216740c1565ad475d4b31332ec2cc772469584552b1394bd9712b2524c44ad1522c4542c53358c4ac335231d25a4b194b4242069590e28ec388e95d2aa3244190321a13e5c93d3061cc559872460b0a665747888759c8a95b2464f57518733461d0948409551c589932465051d25e52c9887717248481a362422b89591d2b260c978b1163524868d919a2cc474f13260999ea1cd9911d5d46ca422563a49092f46c4cc47921102364669151162ccb912b4244f4a48b9236326999712c642495a469b83d5232ba4246696523a4e4c19472e659c58d0d048a72454408d92b664cb295d24281881a8252d0709f2c63343a4a594919a364a38732aa3c5651654dcb993d16522aa09070b2a6640c5a8ab14a254a5a361729188a933046166cf8872121cca38a4a464dc9c94b0aa9889b933262ac8a3923055334789731234c46c54b14b1d24351b6245cd010488c94e427cb91332d27a8850954542e4e90290464489190e236908ac8b9334398a3a1219a46c5995628e4ccf10891a223c648951544f501474c7)
(k 9 30 0x1e45989184749889f176bd9092cec588d9212cce392b3064cd3711620652c988630a664c3b87311e2596f0f62ecd5b164dc8d8f52e62cc9998e2361557514d07762d8704b2564dd570c70bb18e3981713359d9f16719c4e41ccc9903176c59672d649440c1ccbd95d2de2ed8b2129e96913d4ac12d410cfa568a89eb060b162d5729220cb990f296838b38c751c13d0ee59a924745d50f14919c6151b29629248cc713d4cc2e4d90f528e52c8799757452c63a1218e4dccd04e4c7282664d38515948083da6618e8e855ade27c40899a521668d91532e1092aa7495916a1e4454f527a3353711b2c48794b4ac4cc474954340cd31cc086308c9c8cb0fa2e43c88b16223ccb90f29648c11eb9a8e81818cc716a4f4a594716261c359572e640ccb8ab19620c8488191e07808e5c8c71064f8b51ea03c212344232964e447483102254bb19623c66a0e156266688a4a065542ad2b01ac8331c319074f41383723619c4f53706698e4587712b0b940cb109993727c3584e91e3d83c903236424cb1591392e50d07b0ab31ce909f18e2945083311e55c262aea665d8962662e4ab899a1a2c448d491222ba8a859a061768490f23639ac6031972b184732660c6592f2364840b92128385c91d4848a96330e4f88112a16a6587323691865a1a08b2e50318e084ae64f4b596930e52c668f52b662c9092914211c659933063d90f25e22d670bb23a24452871212504458c924c87))))))))))
(br 133
(br 132
(br 104
(k 9 25 0x9e89eaca13aa693f2e25242145693127e1768997a2269784f49d992958b597a428e29924f4378352b20c9214a90bb26c324a10832dc5c8c7156948508b915216e648bd15613e3a88a04290f142b597a9685d89d14217a328a91562dcaba460ea0ea648aa25a252136568878632262dc8f92f2f45092313d274851565c422c479571122845c9834841929e8ea192ba9496142265089d15a20c328911561544c4c920423e15a9d8ab1d49692347421c9e84393d1d4b293f262274a48f715348496864a521925943257f2ae5249690a19256c95ad61921ee5d90207d3248e8850e652448ab213625a418752dc525231492624b48ea9a12131ca492d1022dcab5544fc262899ee4ecb99931534ac4fd912aa27eb3898ad6256ab98307ba624b5750f7524122bea7a2264a49598330e31c5b94f48c5591d4543dc91823c96972172ab89105d2f4830872a414c9792b26c20d771292565249793b27a1843b8aa9e2204438458a62a4b71290e617a4fa2615255c7b8ad32c2dc3f8731b232cab12112127a27c4783713f26d532761362ac730c60e6b391331ca5)
(br 99
(k 9 31 0x15b13d244809312522accb8ad0a63251f1765dc2d69e855c8b29a8f83c51f3165d88f8a610e9d894a6215666a7e5042ce9da3a5bc2b51f2aa3989da9a3248089dae25eca092d2d6594bf85326256c4d8bb2ee5bc8a9495cc5cc5e8692c25fc3c96b29a284b38532b655c8e9a357c29239839a7a59c5da1e4849584585e90e14147ccd2aa27ca69b30874fc4787915a0dc5244accbab24d85152b27ec584851f1ec13690abe1454ad0f0792ec4848f94d6dc33e3144f8ad08e50494a5623c6487717a1ec5d94d2b663cbd843a3e58c87a7a61c21d770a294a14e558b90dd88e5689dace1fc2645c8f625a27625296b7616c4f5671b25249b13e24a2b48e89dade4f480abe1454f4ac9a715a61c4fa1e14a4385695f0fe5244d9751560e29e97610f09a1a4298770fe6693d32e1e4378c517a21c5d89e3982a4872fe63cb58c911e29c458ab19f25a909c31755ec37690a7e15a6689093623e494a4ab22c6db9870fe31aa615f157242334a08669492c62f8ad47cb08ab96332e59c8795f4f404695b1661d530d62ec4d97709656c9db062ae58ca693128a4fccb89f2d656caf88f95f1c70a55642f4a113a2b24f91623c870b099a4fc5d895a421162d8668c62b44b1210dc2ec909312b61fc648b913213c538b199a3988fb0e0e6b78b194d14e2241b94928a4fc27956095ac247d3f6cc27e39b169194514a554be88d1923649b18a244c59932f62f48f97522a2c69284393f59cb9898967336574a89452f664cbe94d12e2344898b17ab78969614ec18a9fa424a45d5230c61acb587f2ee56d13)
(br 94
(br 105
(k 8 24 0x832565c89125c9e8650a21d48a8850b915a144224691221d4468990f62262bad60771124b56b076234428510872643e8b5aa60fa5489127c4a48b16b1cc4acab85144bd7d4ac3a9652624b45ad1531e2e88b29a5748e9e20ea20c43929087284a796b22a2644f91323c2d62a8350ea1f45c889122194194a910a43c1dcad0548ca9090205347c9d8bfa96296958894849693d24a5fc47053094b783c8b3a5697853c8716c12e3c9160e621c488f12ec61c418be25e4ac5708725610e41abe10e4784397f44c4ac56c8b2960e6a985706e16c23cb397f2264f84f90e15a5d83288917cf709113e8789e92f21e504908f755c3dc2448f26221c3329422c081284971121ac3b84490a22d2b0761d422c7d0815c48e81552112b2a64188e90e0c25285f0ea14a3c84b91a1061e4a10f65c84c93d43c0f2508572ec08717c4088b0d65c8898762244c8ad0ee4f4a911d1762a49d8b93c4b7)
(br 65
(k 9 25 0x969b2296a29490d9584af93122a47452d2514b5d41b52b12b55c0983c48724452d0f06d16b3c419c9121e1165ba7a1852923c52b1754f451525125534b094123a74843891043afa4b5450a212e34957294488458468f82991f0f23e8b196e5bc4f46588f10e1e45f2be27a24295a9e1671cca7ab661c4849e88f851294948971214b4dd87d22a9f843887a8a56ccb9bb1975c4ab98707330eb3ad60e632c4789f14e5943e99214e12e1f496887932439212ae2428e97f16b1024c57115717c47c4396e3254b54c1452b42b47730e204959d216c47db333e3645d85f29e0bb484b712121c55c9148c29e9595710e59c18958ca78912d695a3e16359ccb9872ee604a99575844855b11d2dea491529a52c4ac8f9212929285b8f22964ac4f9612de2ec91895a1e968204a514f3644289111a2645f05b9e243c9585f14a9eb0625a21c918891921e2184648ca21459c972ae2563c4469711922645687921e15cab94b10a5b82f9724fc2e49f14e14e398bbb464a52f0b192e4fc2043c86ca6216ca511a1022e4308870ae5085f49748428a4b92127e2ec47ae214f2b4910a11222d62949092e2dc27b360872ed7f0a992e4c8214b732425c25c6d27d13)
(k 9 23 0x27d130a592f2ce1cc8993e55c27c8f12b2845d23a10a122549920c644c39963192b98b593209089125ca9132152898731924081f46310a1e425e3190253827c731123c45d23a13225c870731e42255b10f48421e398771221994a14e95853ae207d0f21cca732409754ca51920964f8a60878be12ca78c62564b87320412c878a10ea3244305311d1cc152a992b0c6649ee2a627c7b84b2e608c649670be1dc17c54d1f10253b060ee6cc21c929ee58d2322c045a7621c9e8f70be1dc5329e0448a64587aa98671e21e23a84b0a125e648850d644cb715a10e448d92ee32446891152a28a10438462a4b193f2563c5292a62265b83310221e21c4311f21e27c3293f14c21c284f722c1224f8471cc0a94fcf70a944c3dca132e52c2191e28a2a4246478810ae9085508119c23c7308218423ca121e11e234d908f244ad0a90690fa1cc9f0244ad0c243853294514f105f22c58d8b0a28911e25288b08b2a46488d0a64bd7718cbb07912e4b9531325681306623a478c90f62c64f83994e28a8789890f1921ec8a95714eb98a2a5e60c23c53963176918294a712227c918460a748c408970e67884b92310c5084f88f16348c7b89714a548be89f0e96345498f0ea204bf8438732ec2c6bb9211764792313f2ce14a7b9928984f87b0ce1cc27ca523a1d43c90f0c6324918bb14ccb)))
(br 144
(k 9 25 0x2cea9823cbb44c9193b30e2a64a4aa9831833dc489921ec1fc4b8d9122234508c92e4604968cb10a48cc50ad176558488cb29c2442e8ad11e698294b90b9324324b72b216e558ab8528852ec224b727627c3889710e26c2943295b2e26283994e18a2b26492209b20cd90558e66686491e1b24b4aa93110e25a948c924a5c4be91d125234b904894a2ac348bb19231aa617228453c5b95d2c23145392b10eab87713f4b44c5b31831ee6ca460a108f4b45d91f29423c692b20ea5b9a64585251d27627632c8f0f744c468b389724629c4692f1ee9488707711e21c23d232ec25c949a63342ae28447cd325c918852262ec7b93125a494b9129085474b70cb14a2ed590478b914c6489124a29454c630ce26cab2a45043255d0850e621c4d88f9575042e4d92964c4a4aaa172698235412c20b4d081048d53444ca090a29ac4853485564235230a911a1b4978c918355c2e4d915356416ea0a46be82246d0aa69844cc91763644ec9592f47c5345692b10c318ab8e6256918d31745ba9a1c4c488f0fe1cc5688513e26c5596b0bba9a5d8899962466c9534a4a4a8a06c97247d551d42b4428978ce94b27e4bc249891964045496115444c854a4a48cd0ea96865864a7647cac8891b24c49694925e92827ccb1133244b88713b28a4888d1125246c89299a25296894a9a13b24a584a49572d6a292d0ba48c4a48d192214b914d34c3a8ca0831612dc7490e28ad08b0aba202d284b4bb2b4564a2b1216e92821cbb32c5585d8b908336e0b8611b210e54c988e9684c59ee0832025b99a2922aab08f211329247c1e459c8754c5c8339a63027b9232ecc395709f23c43c9710131a53844cbb04920c9d88b1a66844496e0e622ccd12319a55a9a2b61dc21c1e4d31453dc6c9064ec29a41b4228a3889d90a2a434c4195a2ac3dc9d92f62c5555f0979766589693f48d2929481)
(br 84
(k 8 26 0x15923e3245388b15628ab185853d25e948a9aaa0c6a4973048b0e5dc648a71ee5cd3102046d4fc4ca5a17669848a4a17229ea289d9565ed1d0a732e2946699f22621c4749130e53d231631363f84bd4911a244658c915aab88e92f19656452c5c976878494bb14e1ac3d91d0852ac184b913a0f12950f0d32642e4432dc929570f61ac9496b2b22446688125c3f86925e2ac9182ac6f0565649497b19a25c3f85f0ee21c3d88b3dc4c8284ab3243383195a2aa5d840891aae14a5585b0532e4879290ab4f448cf725e07f53cbb10a1572ac4096f25e3596e0c918c6694e15347c3f8f725e595670224b720412e8f8a2a5a5c82ec5f21434812e40a8a508990871ac1e4ad145065204a702a96e3b85c8a53c421c9f05292e076b386b13229cc534d2b)
(k 9 24 0x2dc528b926c3787f0ee0ec2b8670d625a538a98a78948ce1189714e17229c58c3b96e16e5d99b09760c9b0b91ac830319361368791f68c32418ab18a70669725b94f07615c8312c2ac538be23e5fca096f3661dccfb260be2ae4dae611f25a334628c62dc3b89113229c8702049b16e5ec6485754f2a65d9060465588724a68cc99572e64fcf70b395753c5d862ac608c1bc770b921cd19931635cc67cc908712e3dc9b10c3a4558ab97269c628d91922ae6684b0be6cccf8912be4fc5086694e3dd230b91925540bcbf94f0ee5b9294ec204b0840869504788504f7284928650bb23e59d290b755cb885ba3a16e1724193214a9e8770a5314488ac94e141204cd34c2822de0f66cac612cf70d61e458d3d14f25c438a2a1e282af92f07b94269863ca129c176b795f48c21ea2a5a1ee9d8948ac93129e1921b27b8bf97295821d5929cc983dd6114d6315d52c5753d0a53a41b2b1ad65342ca5d92d1963151316731656c9d8c515a978968419b222c97850a2636e3242b4d92144894f19691a7e2fe29c6294d2b24948e8cb14a25c8794f2cea486c821d291d24f55361c9f))))))
(br 142
(br 144
(br 101
(k 7 36 0xa194d1ccb484b326af9a736e71cd187b1066cc5487f3061dc4f98b0f754c5d8afaa225c12e7ba2623c2f8b385514e4389eb2e2662ea53b1e17b316af93322623c9aafe48c33a624f733220c19d3313e1eedb94d07311e51478aea33ea1899b4e1e23ddab32e1432aca29130ee3dd8707b94a61cac99d25ca492353c294398d10a620c5647715921c54d2308713c54c3b9ee5ed5702a543294919134b451455a0e2a24ed0f)
(br 94
(k 9 33 0x791224f82a86508b48ca908529c29c418d25a42a5492522242ec5495a15ad98788c763c2e24f92d06b2a421d2318e12b20e4594e29e3d84f8724a4b9020cb94d43490d2522d44496f18e57d1312908b0a29a6454aa82591252c999132ce16c238850790b88f2ab94128a31e949131d24186b25c59c7b11a1d465d0f2e42b45518e097584f116a17c21ca71761e24a96e2462ec288393124a45b9a21e22ec5c8a716125c999130a911312c7b15a1726985d8724a4b109f0551cc10a1549f31c838832ae2dc2e4ad14e6490f2ae3dc318732e425ce909229c50d3d20e2f229c339411941d2788ee144226748492761549f0731066282dc792261dc9186710a4388f2921e22565ca8a172638710791726980f23287125a0e4b086910a4a4b914e6248387721e19c610389d23148393d29a4346394525a5249516a292688910a73244481cc851a6184648912b423c429750ee2e4449520ad116c788725a2a4a29492eca5)
(br 150
(k 8 24 0x1452d2534438d12b2524698b5306ab93b2f233e4acc19712523c4809352822b4ba93b5b420d4b15725648cc889f584524733661061cc999675dc16a22557252584ac87336654c91aaa09a15206155c548d2344788b5179154a50d989a1f855ca516a2e48505494a668268a90aa438a285c8d12245a8f1162644b71990b15e53505598e25643a464a5431614c40f23344a8a950c1a45596215620c6f2b233e18e2e55748c6849aa96172286a586f2fe0e6ab86b2565bc4495926c23cd341c8984cd9f1364ec399312aa16f54c478d318a2149a8bb1521529d98744c838549335dc54ca2913254f7)
(br 157
(k 9 29 0x3c8b881dc731e24a94513161ca593660c19213c9b1622e4638b744c3343b04d94f44c4b08f0748b11523b85d04a8ee1b4311a24d8862a610a4d54f0fc1450f0771362e4f70a91ee1e4668b92ae2c45387b8e62689989513e5588984f95633861d0122c386162399363582b46491221c9894f0da2544b8b516e2a443c9f0731ac1cd1350c1ee6486f14a27c11e458cd1dc5305d1e2234589a61a630e11e698c52a4538a793652c53d6f0d343c34d9107b2247b853c5321e4f96709f4cc2a6299a20a961c47a261ac1724f89714e3dc7310f31c5b0531432de61c7317529a344ce9610b096f22d4319223d4f07311ee18a08b70a51e5331752560649161bc5d4a51cc5b839886116b796d19b5845aa86156998c3a9eab845b4652c4cc439572fe4a4a094b256534a496f64c4cc3b88773c2947310e27c1ccd12e20e6c09c7252a198714353421cc38a668ca596929210e53531366286c98b514f1edab0c396229c6386b0f632425c8913e2d42257d60c2ac52843916338478670a51923ca2605fc7326cd594d0c893621a8652cb087b0ce5a4c19292928785b85310e26c2a4b90531dc5a85b9167b8368b52a6302a285c9e244c9488f34c69)
(k 9 31 0xcd95348cb0967514c189713661c3253d08b14a2dc3f98727a48c479892023c464891039992558ad15111e4a8b509b03f22cbb1a43287f0de17c5d9890ba1cc9e84f24623c2a8b515a404788c910c18e438b714e54a8608f20d4b1233dc32425d511523dd3308b12e2b46d07309726c568a51e453c1a6a28f111ea582a4629363347b8b114e3a41063c9e22445d85b9a69984d8830cc2a231d33176298958d321c4f4a7b1208b53c95a460c92ea5441e4b11ee999451a6398ee08b0a71cc9199f0735dc2e44312360c3c8f7214a68a2af62fe2d87b29620c9a8bb9a635848c9116e05c90a2462acf70692dd9f14e0d2bb8349361f826c8518e3444a88f16a2c49188621c5285c8459431a48089116a2a43995125c0fc5a95102921c2d8ce0c725c5a8850525447912310e26ca59531dc53c7b863a8698842891aa252c2685b1061e4de8b105b8b122c691ee358c48b514a2c25c8a59d21ccd35244f42969eaae87913)))))
(br 120
(br 134
(k 6 24 0x69852a660ab8f74ad3514a1eec695f2f263c398952f44cc6918d5642f5650a9544b88b711e29c4c8ab30aab8891725b4bf979282584a695f2669193116750c2b2ab85b8b90ba1e498a661569190a10e3dccb)
(br 104
(k 7 16 0x3589b1742a46927632ca687516a25a4f8990911511961a48a93d3325e44489b254ab17a29647cb903b8a955c3f8531562d4918bd23e4f4b70349522626397931252a5a55ca18650e620c4887513e2b22345309f2d44d49197a0a65287f09e8d22944f89195212455c991165fc54d3b2862f4950bd32c87)
(k 9 29 0x8725c12e12e748f726624414eb9a462e6a5843a7aa997a1d22644d97125425db50a512c2e45d0a51bc2257d09e96aac85396205d1ecb09591122944d821ace23e5d88b1965cc4f5231ee34ca79521221d2548f729e2dcb985b8c72e44d8b10fc12e4a4a694f13d4cc3b9572ca5cd53196bd80e696a8643d8913b0e63586389b29e544809712465646592d13b4f4c493e1d2053c4b9d25884c936ab8cb14e1c4c48ee27a544468b10be162538bb11e2a64389b2a41764a94a0f62ec478a89962d82d4a9196295650d31ee48c9f1160bb21c529611060fc269432465b8439451ee07d132515a92a45143e9d24cc594a50a93124889ea1e3123a5692f459c55c514e92ce5a435841a865e90f136564b9025d333122e4acaae52c9189eaea50cc705893250cc88a5302504ba8a98c70da1fccc93324622c4f977584aca5a16a2b214a749672a45d4b11512f4b4834c5e8eec8896aaa5b42ca54b0a1635ccc2a1e18554c5d454a8a4b48b0652a2bf8ab9512d29e8b198531d1f4d42eaa892321e2a6a194d1d21434d4a78c729a564b089b52cb795f14f4cc968f74c44b42ecb38895d4c99731a6a292a584a694307496726a685452f43c93d31e5fc58859d1f38ea893b1672b23a46393b32634ca6961286488b3a2a17ab793313617aaf89985aaea2664d842a864b4bd89e91229c12a2a4bb0d629c58a4617647ce907f29e25cd30b520c2c49e8a72465eaae1622a42947497a0ba968d3262116ac85715931c59c4b55923e224588910fe3c8c793e2664ed5f2e4254254bd14f22c3587b2525644c8b910a4cc3f8891062ac2f5672fe4b42549b0b797a4f84f9670d353d3b3dd2b)))
(br 123
(k 8 26 0x2a47d27c2d9724b52b15952c4d8a512b5044b4832264ccb38cb12d26659c898b5153294505151625e8be91e1cc664cd151282a28959222564a84cc658b52a44a4659250ee2ec3a89f2de1e44a97314a5a466a62524a2a1a2569189da6a55c544524959524d408b2ad492623144c8a50772a43993327627665827d492f49115314a9489a89aa82898558a515a52c999292621e429e5ea2a5c8a099a2d2869921164ecb294f14529e698488e657cab84fa4612b27c7911e276514ba9412d21e4478a52542e44a8ab3348988a9962769989197a52c52c6993325648c428b72a4e9)
(k 9 27 0x584d129a5fc3c92b14e2dc4d8b926231c32cb9ad215216ea897a1615453b1315bc53c949a61532ce4355117225c2e5a72de172429695d42d4488b12b22ad5701cca197124634c86855172abaa2a08638a9a022e49195915320217263a921a731c2dc21cd103f524a69b315944c524b4a6217a3454b54d1f09193534447959584524b89692c22d49d9411a620c5c9512461cc4ad595bc5fcb18ad28252c344524b089d94b4041cc8b23c5caae29c5b880ace27c9596205292a4044faa64ec3596f15a214cc89b2c22e4ab0d129a2d4558831a62c4b4a52968ac8c715248c4c94f26a18e5c90d2be2765949a90d324cd0a913b1969a8d325274810ecfa5658cbc84ad9950c255491674ec4d54b2264a50117248cac8bd4b47489f0e257c488a09924354505b9a22fa515352920ee0ab624648b73447482ace94ad570b5292948a48439a251432d6127c34448d4931c524255570fa29c5a94121418ea4a5a0e955c53cd111e0a49163488525a5045696e2ae2c8458c62764f8a715131cb90c912923c2263254f2e4988a71312c4a285bade2ae918c72f431c31c5449890a344588288ee2f45c8cd3244ec68afa226948a4ab20d129ea4a4632e74abe8a8948b52fa4d4294be9352f6b3975122214b48588d13242549489f15a23ce90d131c13e9596525a31ca894d079344a7ab21d258d3d06352c26a9697a1160c717a8a95150cac8851a647c9592314a3a4a5a8243429650cd11564d4919520bd4554519a8388a81cd6727a2a459cc73443453130634c2a2ab94324a534b79612beac85cad218e5653316127a5344c5334a426ab8894ad22545453132e55c41a962e227654c9e8a98bd28663aa232c968855d44eccd1510a5244c29351064cc968d32ea334b88715145242f5453a50f))))
(br 120
(br 92
(br 152
(k 8 23 0xd165caf94b25e0d1322959ee12eb190e4b4a58d325e4ed551212ec58d0f23e594a509e1644ac4d4a125a52c8f9320d23dc4b9655dc53cb294123e48c6992f09e1644b8a113a264b716523e538bb8b752428a9687b942364a492f0d12ec908b74343444356312b484a482494e10e5d9352a23185a843c7925a0715653f29491895a3e0a75647309b1ac52c4514b2b23487b09b26410e9faca12321d4109e6385d8cb93e242c39352ee43c638ab16e548555210c74ac5b895a1e29c5552f12f34c5054b08b344bd)
(br 134
(k 7 23 0x27e3654d50c3d9530c634c4c8a2a5a286a0a562dca485e52d1b214a3aaaa5942dc9682e89925e27c5287b4acbb9652fa5e895a2a0aca42958a9aae594a497722a4b57f0f72ae2aea28295594b4b28958f22b24b51558c53427d214cc294209570529063c8ac8a711e43846956264978b748c154508f70e2294c492d2ec5148a8ab81d4d921ca49455649795526614a0791d44c8c525e135591764ccaa8c49b22f441d754b535)
(k 9 38 0x9f2b614a27c5493f2eeac9431365549d89a82c86d1334d44295708714a164c7564c28aba921b2548bd0b38613dd454ac2b29593513a5c4328590f252c5d8bd34412b2948b2e20a45098f1754d4318b72ae13e2a91f09f36a22cbb90f29439806ada13c3d852a6a504d918a0ea29c9187e2d42da6c8ba1774b4a105aa6ace8958b208b1542685d604a491f1221c4554852aeac84888794a4b80d9585593420e448a6a2d4ab97d23e504388e91b41590fe4bc8792b28655c3d9771d44d8ab1122143c9b2684a496d25a6886cc751363585d4a507509f29e4ac439b213c328592ae3454d16a43c1f86b0da5c469027d7516d2b69a90f364364a1159524564abade31422c852342aa1e5590d61ecb89770d225a9a95226a50cab9330f652ca488791a2448f82eb3a2aa388690d95343594110a2d4c714116227cb88a90a92445352b0a967cbd07515750c688ab8a61cc61cd5a1e2ce5349f4ec534aa8918911125044189f4acb88d989f1162945c47b21e50434d4b16e5f4bd022c8313e48d2b0e634c878d212227c3884d14a9a8c188321e244610458ab1424d49f95716a52c549b25da8a9085e8b18b185314e9590f18e17a90a6a29e5b858a664b45a4a49452a223c6993f25a504aaa7618e378a79632569184e83ca426885e93b3dc2f4a292d62428658453cd94d4aa8d31061bca28390c64fc348cca5a21427c9693255c5b8c38f748c5548798e156a0858a6614327e43c999411222349d96231c3884fa6a55c5a8854855914929e04f90eac8e94d4aa93359515)))
(br 152
(k 9 26 0x1dcbb10a4b49984387d0bd5dc2f495106344ac85484196a4c89b0b5274524a12441762565e96521c5d09185d2022ec4a86513a17a5a8811361bc912b2348a58bd50413a4d93b25a1a4659413dc31c6589b2ac6c9330f22643989f1a626c9108796a4086f1355648685a9523dcb294111612a5584d98e274970c72964f48794f0ee3a4978509ee20c9988a8ba275290cb1365389a8c711650434486932254b707486ca3e57c9692308343cbd2b243443cbf92d2b2908909222a658d010a74ac18c5b8ba97a52c4852331c2dca912916e20ca790d2ea4ac29c53cb748453ce926c2024ac6c92a1741e88329e3a4ab09f4bc09250c8714e5cc919332425a89089796e2424f8a72566982dc8313e4b4959ee31e18e6c9492ca274699631214cc53d4b2e62462f55f0e961c51458d7529257453d3f14f4845097f47c1752d09fab22f454a1a0771d25e8c74a447c9fa5632e61c99a1e24234c9f943256978969293dcbb2941c4284478952ec5dce907920c624970f632c4e86395618e4c820d1f25e48c558bb142344b70793dc2643c94e07f1426389513a1425b85b90a0a69d853a821325589f9d24d8a68992d42c818eac8a68822d4b294a29c365411ee2dc8698910d4044e821eae94ab493d10f1562d4488d12645345e9d2454438d215512d2ec5e9652825f468896a1a574a503a5a513a529234d43e85e92214e24874a2a14f2645d95632c5a85920475)
(br 157
(k 8 32 0x4d95f2de584a79572ee116b38f7484a088f0fa58c2995525a2f54327e22a4f8b50e914f50c8399d4a44a51f0f60b143c1cc5893e2b25b8ad9635bc554bd16a24254831d0f0cc16e1e85449b27c8a8b518e43894a3e2ee48439a9e364429651a252ca296715625cab93d2aac387b2c647ca88b540410110f0c553caf93651521252c396720e2747b95150c27c5846889f1162acb3a029685954c9788a8a525ab9812e21c75152404258b398a6dce98439122a68393653c1585b0ee1c720e4d89723e4fcdb9d31122aca79161c326cf70432f43d84d93e2d52b196097484bf94926a58c8f862a525dc4ad570be23c5b9a60a5484559712c65546589d1424f454915026d2122a22c8388713a47c698bd1ccb116a0b6959221ee1628a8d109531c4fc4f9490f64f496a4210c5a8bd16e136878cb12134d33)
(k 9 27 0x29e5542d82320e214b09211120e925e9488925a4f8458be4187f08318a868a99432c6434b984aaae5244488520e1065387f1ee10e9685f4ac21cc70c524425c959520419164bc869212f47b861123314638891223984fca11d2224a58990bd4bc314a908b12e4a52b0378714843988947c4287f08323c2f49a922698968951ee3a49795512b1423649aa424d84589a92220cab12f23e4b49a96e21c969b23dc2e8650fa704ae8238d2524a587112a09552438952184b483484a9b258c54a820ba2844b4951221c4549612d21f4bd0a125a674b99432c6554d49811215e4549610e2174b494922425a22c9f99b484c382d9ee11c11ccd93e52c27d630d90d2204698532424bc1e8b70ee1cc21c5094b20c4f97a0bd52c9095214b20427c715552912b0c2584a48ac92a089174a687110290843a964ccc707494227cac8749525cc4b4c70bd3dc4a9615943a4248b184dad655cba9a16a4b985e9b2084b49412c231c9789515224490a6a0ee284a69791a92250d2ec2b69494b29a57caa96733a60cc993326a4bcb589b12a5ccb09432ae2ecbaa1e2ce1731a4c3ab2020a9a23c2e8a130e25439885484558b9a6a2d44c9b22420d25d9d22c6be95f29626a87895a8259420c2542a853d5322ca48a9242106c194b5d4c393f0ab94f4d56347c54c969434a42649092b21a4a45493f4bd01))))
(br 116
(br 144
(br 137
(k 8 22 0x3b88f17a9ab1e605530955f42956f2463246997631420c9f08f19ca086996e32c2ec1cd9d0ae2842a4811a66049d88f5143245b8bd61c1025d88f31e244a68ad0ad4ec5e96f1925c86c8dc8a52f46592e052aa6398bd0890875145b9021764789299261c5ca3e17a2a250c792025bc1024cca59450d2cc8ce69ccb8438a534c53c3f90161d2913b1452045c88f29a4a45f5510bb34c4eccb13363c4a58757c2b4548a518a3244b8630fe1ac5c8831a626c488698ad4ec2a45d996364f7)
(k 9 29 0x5254315a143324314a711e2a4568d90c62ec9b17a19620243c7329247ca58bb13128a176808c51225bc4b94b4fc5144c50118c4d4ab94d6642de5e81cd452ecd910f1454d4555412a44d441c5e98712e284569ab27632cd90732441cc850c50852047907320e5145512b26a1b2a6a7e0ad1cc244ab3242ad410cb1b24ed2950c17a4a44aa8664cd592f1521229d8d93dca50cb032d451225292b2e227ca0a8610ec185eb1617c5089b0339313062827b94a14a3a8a125223cbb11a1452f44c4911366485296e196629060afb325d45688508b2ea338551224d4988c90bb32c515870ab1767b8c516e17a2eca90f252a461962f43253b11a136949352822a53309d89f0e62ec7928a14e2925d9225c43b94111e6987151532a23414ca52ae09f2ea6c8b70c22354d116a089f3325a4b088d0d25e4a88b722a3a8ad0755c4488c918a30e2aa2ed432a234c4890716e3253513533e2b4348c92922ae8a84a08b252aa90a0f712e1543f98710a949712ea544699950429532be5544f94f50c524c938e6745b9162445686ca821165244b8ad1b25c557081534365350d91020ecd89491a643ccd894a864d46494aa28459552e22444282848b3249a81762991672c489672a6a79331a629e55c3b14318c324a68d921e5f4aa89111aa48ad5dc2951f08526a34c2e94928a28a508a524a54830e0427ba9a63c5b94a244568a723e2a4b89354c40daa185f30648c8384b83254f04a41ca50a5514514839420825391614e4284f95229e2a47b0f7494285332f41b23c839843094a865b9161ec29cd311e2b450c910f72a40ec54a661ee4acbd16714e60c3d8ad2562a49f4ecb90429721724592320e284338458918ce6488f9432465b83191f1b210aaaaa214147cd30b726a2846d0b910a538b384b91f4fc698870a529c5c89b0811b4a895a0808e65687b0ce34c508c914e2dc7706726a4c4364468952a64c5712a4cd))
(br 74
(k 7 23 0xcba2a988d914259c4686c9b255d3f1ee136668c514e2dc26cab11332c44ca115148ca5a6a43c348b72ba5443299a2444f8c51622764e8bb0b71ee564aba920ad4c4851429594d0b1504514a51134bc44ca90398811429f8a71622dcbe94b11e2ad1f0cd26a998bd)
(k 9 31 0xc9514918872f62f65d95d1a61e4b182949f09f2ac4f9ee1726c9872ee25cb88cb14ea2898a7a0bb2155109f1b23286c8aa15a3c8c54fc5754b14f1fc59c5ca1e1311432c648c852ce4ecb88b75144fc5d8a715a4080dd3f6645144905d94a7b853aa22c4508878f25e804a1169f87f1024297230817a429723685d9311722e228440887a761fc588458a292e98a5612b514ae89f93643c558ad1966c94b08b5449d0428bb192a2a660a506d14d364d88c5292a28b73425c42e4a94ac468b12825dca58538a92f4152879454c42e698864a8a9984c50f0489727baa213a29a564948d32c65542885ea62152488c92e2a2898aa6ae84f8959a64cc398752a63253b4941eeae94520e4bc8f8b92a24acab9752d24cc3e8a99529a84cd29262534b49530b913e284b092325e2dc418a92624d54523e2749fa260a610717625c5585716526a4397f0c6a19b32f612e3645855713a244b4951292a78b28de3241a4b70d9962324b097b5cc2149d8a134c6cc649352a64186ca462b216eb2858afa23455d3519248d632e42c653d492769886c84b93509113529e514d94fc5386ca0e0958daac8c93dca889d0f227e9886c8e65c88509a92b14e5c8ad0a720e4da764f8989350f74ed13058a266582925893e48c508ad2ee41c4093d24a4cc4ad3b2ae29c628b71dd1505c8c916e534b0a565748792f2664c46c8852822940a1454a292f2d6958c52262dc3b8732aa294a593327e9a8ad14e47ccd04c51311f514649592d629d3f29222c698832ae50ca69610ae27e9793d13b2ae2c49a8b74ac3983649a9520d31765497d2b2214a49631b22ac648b7116a2869a564082ae62a7e324cd12b4a501)))
(br 128
(br 135
(k 8 21 0x12d12b26a5246c91f061c9b2a2a9a422a6948669522d465a760c926c5b88329a4a45a8b14c4176262524a6887485432b654c8f98e25a07322c948ad12f5853b0a95cc48485153564ba94910e19c4b8c9296a18a925e59cab9533645a89d996043a5a5d9752c629c4ac908909024d86505d1cc204b516332d4514509f2d4b18d112a1e483031d6912a324ac93124215d2b0c71cccd2940a556454a8a31c4c51f1312645889daa6334910a9a4252c9a823066544978bb27a2444b48315919a4d42485498e18e488990f6242244832a2a2b0619a514d3)
(br 144
(k 9 27 0x988532ae4b46c8b517632c4182ec36443514628cb2621b228a4f8ad1a2418a49350c70b726c418c505f29e5d85ba52106658a72eea18820b71452a4688a750c9d8661a22447305682ae63a8a6ca861545b87123e4ec628a90ee4a8ac93126a2ec638f252812d2953129e24446a86314948cb23e62c630ab2de5849f9620c70a2839aae6c94a262428b0a9e32c5b839a76a199202945a8ad2b26ca8a6ac5650d11a314b892909b0e6364478a715a2d53b05d90d11aa28a118a4eccb15721a3a86950c4c4b121c5349f8ab80ca29a9ec389a93f0da3659128a4accc9512925f43195526ca585fc9b27e2b4cc9512ae5845a95529aaf96713547cba83141048b36e4b45596d4ecbe96129262caa89aaea17514c968a91622d4629690f24a52b08b312af85554f18725a45a6228653c6329628a4d4a595929e4ec5648b47c6587306643843156276bb8c714e28a8f95f2c24349e95517632422d31033262a18458c652d3f2942d45d8ab14e2dca496723e57cab92d2ea1924c57d0ad204b89610ab262a689f91a4a462906a9856840a6a6981144a9b1116a2856afa554528851610569124345a94a1d4c299d2da31447cc1aaa0ceae9515640a1aae365592ba5450d2fa6149e93127647cb8b120a93248d0951872dc50cc72a23154d15518a588584a528a968204b125a284869a6668585772524f44f8589a632c5153b06c9021948693b11e1b24ec86aee16269a7e0e61524a4971620ee9d8d361c13f4d486873364988911625342ea9a9964f4948d32ec4d44d45daa65352d0812dc21c2054d13b4a454839aea2f652d6b0bb344c3a3e17529a2ea2245098129a2449b16a2053f31d13)
(k 9 28 0x19f386504b5a3e61cbb8514c7152ad9b533264c479430c494a86852ac20d95145d56d2ee5243c96b1a2a9852ade28aa58990874a46993d09716b073145434668a564cada5e196a18a1b3e1294356f2c663cae84d59f54c54c8f16d31c31d4b44c52c66889b6e4d886847ca55145156d2d62d29595d1a2524b885aa6a4f420d2f29634d571132522acb106698e2a6959134c4286958a69351a64a45326223c4f8732269d81529493526c31c4c5431312b28694b1625d43a83719a16c6c94a15614321c2d8ab06e528978c714529c9b16318e6c8b18b193610e458c712c3658b13128aa782b4cd27a4bcb88b155d2b0a5145564588d92a2254ab97529633553016c6594aa28cd162344a88e6066aa652854a6a664c58c5a8234494a3e29a1634d454d312563451f25e4f4a192209b294ab8668bb196574a890d1364bc968e6c9868a7612d13136663d2b294c497110d5049a898a522865893b16d2824a49a95726213c4d9870cd4349eaa64bc18e959351454a497894b263443349887325e5dcc39352a68693b5645311f10d23e669a609b0cb25c2b94d08127ca7a8a3443996f0851b225e5a8979928695309b23c9e864b0263c4c53b0cd1a21765496909911e5bca99312d25a8b10b163d2d04aaea2ea54a3e25a0d2514a182952d2da27ca8aea564a68bb26c264731222ce8f82b18a15a508968d62d42b86d09f62cc709aa5a47cd344d3f)))
(br 165
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 138
(br 92
(br 144
(k 9 27 0xc91eea195711a5bc699230fe27ea28919b262d4121e4945ad2b2660a117aa793f2de898428bd5dcb684d8d12d22d42dc53cc926634d414ec1b21a65e87f50450995256494b69625842345d8958ceb024282ec85364176d58d31ee54499ac219d284c913f2a234c54499a26614b68c92b4878a2864ad229e25d5133a43c9f9331a69d8a7987266545074a42be504d593f2da2c4baa864cc4cd4f01e1e46983b5244eccd15f2aa364928d12c23dd311432a655c4ec98a1e544584a136e6a4a28ab1929a84ad8114110730e25cd92340855fcd91a49883885a554488c0a4a17613f6cc2a9b22663dc7f13f61c628690871641e93112258825aea05a0114ac5586b12e46846aaa514628b552441cba8ea0a14ac5046910661c998c728a24442aae2568784f95a0a12046389b0d65549890d16229c4f8ad24a64829eb097716a4cca09c52ae13e569b221e5d90715651464a6a0791eea19493524fcba8ba895a864591324a2ae29e4fafe27e22cc726634c878b54ed59)
(k 9 27 0x9592d1325dcb290d1451021165149f8595649992317a4c5812662dcce9552c450d3b15a2568784ed5924661ca2808ca14fc8689d27c4352d4a425c61cbb8ab2c459c4590e29c34c6b0b528a6a4488bb1569f86994541c59d0d1614b5353060bd4d5750b11426484fcad1222849d97313614f54c12e4f9424ec96a522ec64a2655c2ec508ad25a2ceb09752264c4488b396223c244bd08710d2c25d53f1872e65a496a6a1ac2b4bd10d44c4fd7725c27c5ea1e2a64eca290d41c435573642dc4590d26a364c18bb08692d0fe4ec4893314e408b70de4d5672b227e558b3aae17a64a8209f5446c9610d25043f99124612b17a948f260cba8ab1921b22ac4a46ca5612ece88d17a588948992ea54464a1a16e5dd3152420e14c9f2661ac919772ae2144e8ad106244898b7058c95ace44c4fd3525a43c8714f55c6493326c558573442c63694916e5ad2b2aa29286a52244ce894962045a5694b1e12910a264379420994a54911a55448b0215628a98a82256b98ad12b262214c90c916e5e8a188517a13e9897344cab88993125696822c2a6388da16cc48b515a58c55a525cc489131a65d498a762ce256869872fe41cbb98312b34cb995f2c2504898912ae9284b53f17a22d2306d2820d25a97b12216544c7f2ae2623929d92d4ac27cbd246689ee13e1ac2846c858513504ab90f2ea13614c8792b0fe55d3521c21c4089e08b13a2dd6722643c3a9751a422643c872464c89497a2563d8c92666389889a8c721e1922648b28450495a5a2343186d04098e26a46907364324691312c4cd))
(br 102
(k 8 24 0x4342be5098e3dc8389894e21a4f4998373124ecaa92555c2d8b71626496115909d93622c9988316e48c868ab2866486753f2265084ecc919ccc8409a621ebca422621ac7b96312a2743389121e1923d8831a622c31d2b246584349321e49593f24a5843f88307b26cb195641c3b88716343418e5692e1f44683390215a508af94f22c12e5692b11a58487a421e41564c98924a1f4568792425a813645a42589b226a256434264c718aac8a716e5452d)
(k 9 28 0x1551214f4a49070c90c712e5688612e266c89620ee10d4f08722c31ca71ee27c292544c724a26437863a6a2426c92d0d9292494b396329e4b559116274948791210772446c9292c42929092e41c484f71cc0d23244fcd92c44b93328a2145304a464aa65889d10a31cc515712929e324c8a420924f4b39570f22acd109d3dcb70bb0524c73242aca712e2d45681d4ab364731420a114e2b44e8ab5dc6c95921e61c830c72b24c8324833dc2f4689020ad1322f450d9727a584879730474cc3f8e64acb10d915313a1dcb10bd324999490bd4ac1e4ac8ab192a78648b13dc631530ab1322dc949a2176b292d09f5643dc344b75bc1025894157c4cd3f17d13a344429452544d4958d12ea6c8aca1a2662dcc38a72923dc68883133292a1a4226a2649489d27a638589331332a65b83baee434688ba9871334fcc71532be43ca78a996e2b252492a66908a193b4f4c926d311a648c2eaa09452de574c395116e5a4a195516519660450cd918f4ccae95916118758cac9914d4a2839992948a0a7a26a9d82f5551763244ed710baae29a941135282b589d8cb5444ecd34842dcbbafe0bb54cc788f13e5d46ca460c92b21749086f0f2ba86d26ca896119609b31ca10fa13e5e97634c1dc4d90613e4c88713a1b22ce648ac849266544408a114126cc78c90d111a484b098f246164438bd1223998e5686388d1024b8c50a8a6a17a9096a12d564564770811a26c8c92c53f05056758421d5332e13d2ecb3b0e0d117a408c94fc18a948ce5bc4a46484d9b2a28688689764e839887282264628ae03e97a408b512a4785aa1aaf84a4bb1a6594b992d09732c418b70bd1225bca29412522746494213b4849b1311924c85e93f1f42ec5aa1a1620a9acaa19352a227416a989029492127a4fcb99410ea2449d8991961762dc5689da525e8568bd324d13dd13)))
(br 137
(k 8 22 0x871324ccb527c254529415549794515213e554364b92620f65497302d4835fcd10e67b8bfb2e135344908d919cc385e8a787ba524949686516b2424496125e418d32624b84199a0bface1949f31410e5c8364b9142494669353dc9892125e1dc9b1672aa6585087b9b226a2f52d12a2644e85c9a2242628770ce32d7109f31c4b4b70d094a25e605290ea2345e84fd2d25e439730a11522944a9455946585092d1292665487f27e5c44a868875274a28fa05e9529f89a9362ce969213641ee5e93f1cc29e4fd2113f4c4b98d10fe4bc204d92e4bb03e89b2425489f04d952a284707d19c2b86d0e620c1673649b0d91cc4c47d1213dcc39252ec628b906c9362f4c712f2dc5dc908b72a6674ad9872c631d290d9334c9)
(br 102
(k 7 21 0x1720814cc5653f4d4538b7282958632b23dc3987525e48c419210d927e5643986713148c909072ac2d8890a129c5b9920775049085d18a2d4ba9250ea348585354b40d29590a063a565089582ad5950c6489d3644ad2f1524cc1b2638a748c2ac50cab9721a45b87725a314a88a92aaa09321571361e496942142448a926a554504771325ccb28852621d4a5)
(k 9 26 0x5492d1332a232c969ee4946992318d1795643a9a50a9324a89714843257509d13f26cb88d34bc48c9282ae54869a5628465895624b09b934220cac949262648b517a534a52f21cd212e25454505492d485550548d1052aca2d5594c4929230d660cba95712ab18928c904b5312b2548751122843dcb513a1e4538d329412b294f729a13d333065d4ab83aaa259c4a8fa1592a4978bb3642524c4870aaaae29a4fd6f16f2f417617a4b8b72ae2824a55553d432922d648cce87b17a095ae25543ca9a1165e91a1bcbe9b21425145e9a6157614a284baaa34c5a97524a1765295225e4a431c839762a4beaee14a365314842ea214c48b72924c44ca8a554949354b4b1810e968cea829f9072e6554af94904fd8129a439492aa948baa5e0d2ab92512925626a968ab08525c839253644b54507b30e5444689f92b2a2508d893e1a42fe92a5a4c45fd4914524a25d9d085554ba8d90aa9b248c629b51020f44f9452920972148326234c5aa9a5c46c45a8a70f66546986918a0850f6a688d284ce92d4a52156457c286524b712f55c989511525dc8397d53c4e9731552ea2d4928c70de6c92d132514b293528258c27a66042a62344a531e59cad95f2c65acaa9571b253cbe9712a213129428496a565d4a29652aa5ccb89632a21026c8529a2ac9491572620c24c52d0da534a489591a1a45249893e242b88429a2242aa9635040d12145aa561cc36949264214204d90831a65a8a88992ca4f8aca4a2b21b2b2aaa13a10a909764b5291570ea18c2c86b0e623cb189f2f4f7092933262a295925258c484f7324b9)))))))))))
(br 142
(br 134
(br 120
(br 123
(k 8 24 0x1661669585290a4bc1bc529721ec3a8599320ea5a8ab0b351c47aae2dc2d455c3c8b70c61b40e4a097225416eab93642859ad227c4b9394cc2cc5ca360b92564e45d8792cc3d87510e1644486d23622c4b89f0a52d45b0549370e66848d933282494cc8870c24242a4b92142e47509a6d4448b51a44dca989094a16ca283c8999472c25496631a3a8a89561652a46912f4242c8999321525a826d572242a4b724c2dc52a421a4b19312c24949a94f2ca54897897aa61b89b972544c78ab89aaa6958248a55cc0f45b88916c2e45ba8a1354ac830932644d4b52bc14a1f47909594a5c9470b95441c4af07d4bc5a8a793311659ca89612dc4dd1b0794d4234998b70262d49907d07d14c3492f2a4bd0a095728e5489321212e978952e620c2f5330e621c21c2a47d2d4cb)
(k 9 29 0x1012e255c265510878952a4286958733325e8af2f228a9bace4249c89a84492a4e4529372d42645a8bd46c17ab1a6617a4249c9a20fe10f4d49b9432661a4bc94d272b38a51e451c439960a92645ea461474ac4197231e2f2594a19b551c9a993136614aa98328a4dc658af10f1dc4dd5328253c0b917a4d45d54355c5eca7a8e2d41dc991a2262a68baade17555c9a98131aaf94128aa8a4626e8490117528a2d425ca396705d4a91562147d29a674e690913206a68aae1325aaa20f2269554ac21d3956455c80855cbd10a4944fa9a16a1268482a98d2f44249b05b84f926b789509f26c5ec8317313c4395e312564b098314e5a45c8bd30e48d5f02bd6f5cc808cea28b992328ed58a997b13726d0f1474d4202a2a8614a3989aa6616f54c4d8733062ac4f8b91064d44d5334e42a6578da97a8d8549432124cccb1330da53c46c36ad26343f84d88d9722bc4190a50cac8558931762b25c84995254c9994309726d450af17a294d10a916e1765e94543c46ccb0af0ee54c51d0f55c2f6af95713e64ca98b9a8e2e6b78c499753c2dd0f2d22c28d8c4a4a84aca27215e3e84b93609a348a72660ea5b8564951065e82145393514a2f5652de4e4b91454acd34bc55419c294ab9392242c86120263c2dc8314e578510fe34c478ac85d4a9aaeb793926c1c475089152578d335646c3897d31e5b4b0959272614a50d226ca086b0ea4683c8e60a92bc871810a54049512b15528a1d4208795bc469a208555cb905796e5a824cd34cc29e53499941256b78d32860944684928a1d41e4b90851046884f12a1843986934221cbd0af32d21))
(br 104
(k 8 22 0x1d4af264a387734a0943e88d192224c69810aa40c438a38528bc94311262499a8a684ac9314bc1dd51055c555447906524c949522a2b28b28528af0552dc8726e0aa279750551ac2cc652da5443c85297228aaa85952f2b23aa1228a424528990ea50ca89962a212e1532665ba5e23c58ca54e4948a93021a415e52a8a5a831ea7ace5c498ae6584439872ee54ca19594bcaf93730232c2d457903246a88af9515042c25351b2a24d5010cb4a42941953359513024a1215408727cb512e2bc5caa22344c97a152468c92521ccb0aaa4c41e94d2721244b8930491941a82e82a4af2dad28d58af44c404aca0629aaa85790e152a282a8a68ba8494a09b11a2a8350ca36852972172154750a52f40ba5486b12e624349511725845e8492625342343508a4e4498651e425c529452624cc288cb1262f43185e8f20af2dd391031fc21cac8d20fe1ad290a52a42bcb92d521)
(br 100
(br 144
(k 8 22 0x225452de524c519f50cb389795ec497a40c29ca95bd8d12b14929a9797d272d28549ee17226c4496e0793156d0790f45853305494a4cccd0fc18a1e58917a32c9999529a4a850d451b40da94a3c98a2de3f88996e15e4d8459b529e5047b89b14a0ba4a952065a02a291a0793144488d062a9a564c8ade25e5b4898a940450d6116165415e44a8ac48234af15231c66a662a8578b0a123345c93718a15e2ac4f95925e4245486d1742e4792822022483514d18a4a857d4331e4bcbda723584a9a10f20578c23dc5e8955148911a4cd750c506295e1fc5e94d154ca83d0da948b09532262f495933252504a496d3420d44a82257514adaaaa27218a7b8b7a5e5d44bd550f75845bd2b0b75141522ea4aa5e8091316148c1749c9494dc5bc348b7a9253c438c721e4dc81a8612a3153305290f0fe2ad5f2825544a94320e65a3628644c55ca52c232c578bd1724cd31)
(k 9 28 0x44c294f70da4943dc87504ba8579010ee4ac9189ca66534aa97563c2822827b9525d4a6b0243c14512a50cc0a02494a90fa1cc12a3e956564418b940c2888932220616e28a529350388aa1e4c511a685391551b459c7ba0230a44ac20554e5291032d24acab98931a3dcc094326e1442955524643c9993524a5656502ed454bc0bb5152f28e4a415297926b0897ab228eaa894a8214521e548631061244bc7f0e622c5b98a23c565810a918a7b8809551e4564a29411562ca949552640fc8d81f8ee0c52a40fc79236498594438791c42483b87b92630b1226e2e9a512f14e202aca06528529728485142650127241c53d370a24a49195924a5494152425407a4bc255754048785289a14a9c8b4b02272899590499132a6b289ca066d469535094565250aa54849a522e5310af0a72dc1012dc9326c55822c639562bca51031fc9a81888b20644cb18690c61243592b1c4a28a74041292509a10e308c709504a194359071164789c9572ac0e2404a08a512a5148d9264d84a88da4a4e54904d8c2404438ab14a579521521dc1c8a71492064a83504d2dc57889264174b933429c264af2da0f42a95913e23c5d8b714a25648c479552a64d4a19572364ccb49590f7504a90621443c9490314c44491312a5e84685288d4048986d0ce58c0ee14ca48252b25485d2bcc8847b02132988b9a8241c0ee20ca515e1fc3e8c511a7b88d9160aa4a87307f21ccb))
(br 92
(k 9 26 0x5655140c2f4a089914a21213695a0e17a9b91b0da4ccac9ee13e898ac8f228255ccd0615245a92f06720610a5489f1031e42294113224a529950a89522653502290a264b51252f531052a620e24284518a2343a9490c226c9999113210314e25c40d1b2664d5311526690711210436945594152a89091092665ea522a20a528a9c83dd474ac9193540c26a818a7132ba8a8ab217aa4852a624bc5d4b50991b4174cd1364a45103096a10a53c5a84d2a4c28549364ac8384104d1c45e86d18a10a94895b22224a28cd1a4262294be9251564ac4c9232828189797d4244e58d1395145146d13926a5a83097a4a44dae20a94c4184668a95048184595120627c55cf74e42623ca662a22a25490a0f725e99a52272282848da05ba125547126a2f4a4a8a12e44caa9292d448c5447116a5149a95941caf17955c9494118a614918b311a0425381a46b2a44d84d9a14c42f50719d46c850852660da4d91b1d455cc288a1432154d27211610a548548e20d25589f07123463d1b0da31e2dc9701bd8f17a19c852462ac9c8b30c44a43789198a3095e2d22861849498a5f4a89310d248c839395242a40a748c558d355c6b1ee6d44f855d5925c08b33e20c852245c52b20e5e8a4a36a28ab8578ea5a811b26242a92b796928a55c55cf7042aae389332725286293114a41cb385aa86524a084ad310974bc53cd294a286a090a14a38aac9436142142ad2f28250c5291225e48c5a96f67453d3315908517452afa1a5294629430ea1e4ba86d16a5653940d21)
(br 84
(br 128
(k 9 27 0xb43287d0a0a8a312a889225426c21d091662628989a91b3dc9904dca39676247128229297838a8a0251c5091894844c44dc98a424244392f214514950211e42aa909494a41047b9325283f86d18e2d49b8f7212ba8a49650af12b2146f0d653cb39471210b71bcf706f21c2cd2f0a50ec2ae9092a08546ca2ae62825142952140c4dc2dd4518e2a8ba88511e31c4bd472da6244852b286524a08a09ee4a42112928e63cbe94f28221c5b8c70c7295091450fe50c9485b18e25489897ad240cc50a706996e4a88f13632c4846f2063147b89204d14a44d450f23dc98929264691c52dc528551965244596f2ce55c32d8716551cb192b12b18a8182f697af2848ab9a6a296d06996d6855517b2124c8c6863ad2c48a3aa20da515431753126345d5210aa26416c90aa240c65a621035d5350854a45d052ac225e2e9452820429583894567414a4dc212565f5b11452aa1c82e85b8f6248b09375d4a88694a54c4cd)
(br 152
(k 6 21 0x710c2908be92a1441355928e5040a242aa21f4a48cb0872f44c9610585512b27baca0694845a9470a25441887d282264b2b6a16aca8cba4a3349a973)
(br 24
(k 7 23 0xf733e5f46389918a51ca9aa22943c9674cc9b9430cb4e43345052b0854dc6392503499a0fe7b88d5841c50f4249a8a896a132ba9450a28e23dc929552a630a9c85ea8e2ec4a4852665a45a84caea4d4a1a5e0cd0cd2cca28c7424294cb06913c5e85d1091e4898a2109184a094516aa4895)
(k 9 28 0x9989ca9e27250412e998388fa51c9c97b2aa0fa3f8b55449b9ee2723589c90e16127289a1e16aa48a8ab21964e52f07ba9244cb28a20932b248d492824e4b09811515147b88d2ea4cc50c3152312e5e43dca295126c348baa66ab87b8a29292ea5849b6543158509540c658339161ec1b8b21e45d48d0611544f86288d2b27b82ec3c8baa88baa660aa56529139044246388ca0931123897a0bb3dca09432464cc949560e22ec9c86d2fa5d45b9595845146907105d236a286918a42894941362584ce9750ca4e421545614af0bd02e8b20ce1dd4f1762dcb08850ca25c314711451a45e89f2bc4d92344c0552bcda91b15925426c51174a081d89b0e41c49708558410a438892f5550bd2525a820e2722de499126293311e1b4aa869174cd0248aca722666685d6143885b5b10af504b08ab0fe4bc6c50317a2063dd89634a48b68710726249197719ad2823c5986961432c510891044d8392925b43890a2f2272292d28c25857d044b6a5a8448999572b24dc4b9415e4b489b2865244ccc712aaa8448ab0ee31422ccb30e2d434824c712f43f92f161525290bb514a54844cca48b49ee4e49912304f4ac10e2645dac20ca5289c99a2722e8a3a56272d886d1c4d0851d2f2de58c8391b0f254c9c866aa2308a887f12658c54cb1a727b8a89a120e1b4d89632362ae9c862a8a2462e82e8a50b266a9e0cd0ca494615245452915117a5248191b0a504d314cd0ca2147b92950409b24c7114a2369295118e32c5e9631614a442a1e256c08ac95324651d3715f05d15521455ca54dc8791b17a4bcb08aba8a0b35143dd4112e46d030ab8ba5855116128a2944b8d32463dd4948509))))
(k 9 29 0x610730f61ac2786d116388f711e25ca88668528c21b44b95e1ee558a70612ec5044103894a116598ab18e2dc57824c5b8e22bc248a7156144368c710a524cd07b91b24651caa94a6d4358a390e0ee5b96d50418aa092f0a25944f8ab07f1c441091a825149c8b35449902a8c554c1dd2309bade49852a06545210fa0a5141315211213dcb6839aa2594a384490e1a404a7b8c20a52dc630fa1546997a0aa3143a8932aa2942bc5d8ab0e22cc528c20aa3c8a898111e2ec5989f16e5641a94d26e155751512143691a1210fe18c5394a31cb48b32424492b2e651c3e92f0620f4248551211e4598f7126085334952dc4bc1fc5b9321542dc638c61244848d8ea292265372d4b68334852564bc36895046c89294ab86b12e51cac9412c63dd491661dc579362346988998a132a883c84d94e34ca892111a2ac6682948b18a31cb70792bc658bb03d18e2bcb195111a1b4b34244ac44cf716e19c3c9514d5012660a097a48497955424b29392a217a878552261b45a94926632d2908daa255d31))))))
(br 129
(br 92
(br 100
(k 8 22 0x5785791a27c4d47911a629222729094e0927b89595e122a783491214e5883690f04e2c4ab8e20c62987b8ce3448b0590da1c41e4692124c4af85390e6683183693e6388511511a2f45395a1a21a263932085484848c529404727c418d111a174912ea1223095711606518a3c94e15e15e538da11a6683448d31c234851ec4848a8370f621c294b115a494308cd0c72444c84898a1ccab9670be344428fe0da1c42786b0714d44d44488b2c4979091ee242454459392aa19a928359622b4334990632147f0632942444c915344ab)
(br 104
(k 7 25 0x22490890aa2558bd29625e4c8a194a24246ca3abe15625c8f89927655c8f12f13d2d2764ac278572825b4bd9332ae4c49095111e564469622a28987905d24655c8388f2b2294a901a4ad51c2e9231321d45290e10e294558454ab12c5492108f162919161072ac4c88310e19c2a497116132468f62b22643d847952234c707122a2d4a286904e2ac398991150e43385712e578908a898e11e338792262c4b3)
(br 132
(k 8 22 0xd65e8a39412be468b083097a5055103a922b88b8a422a21ee276469225042ac67c8d2c210a56a4211a3c8908428c6134c49750c21443f88f22c504aa85d04f98a7b8978a092f485510c514475092b2e6b43c94f29251c9d92b1974bcab8c711eaf8234f721c282468c53352305cc85544b892503e9ee3343388d48c48c8b18f3145e8ad0cd0c551d6104b246335410652cca9039048952494494510c22e8908ea0ba5688b12f1165e8b334cc39532da4bc9c9ee05f5975c52f11e2e82e8a211e6696715152c495ad0c551ca099905d1d4272b885d6442b45484799a6641244512364436b1e2e2b0819c3dd6f1529194b4847103aa82314d8836826a92b08712e228ea884795548c990439a62be90869a8e1414ec978a7ae21a11852b2ce494f70b3314a5)
(br 164
(k 8 24 0x4c4455352420baa881f4528872c4669552de236908f709ca464d44386535222d511fc484174611121442089119a0ba3585290e14a119a90f6584a89520da4c9a525a528b5132214a59351ee45453c8f2b2334489452a25849086d15e698988b114a1b4b0a8222a2d46687d0ca214aa9252464d4528a1ade2aa294a92e22bea091f13554445432869147294a78b133a3129a8a8a4a4e5316b412e4845392b28a27c4194a624b09251616b4428993144848a88f2c247cb29512e6494c48992e24d4a38b12821448d)
(br 144
(k 8 25 0xf505aaea9590734e1755116629cc28ab2aa57c66838a2a234a28d30388f26288a8c50525049106d1612442bcd316622a58848a6214e7a87208b1c4b095207917452ca78ea5aab214308d1ac988750d221c2ac8f0a931c1563192e0725e8a79312cc1acaf87309c67c3a916ac90a045a8652ca992f0c54cd590a934c4693b2be5e5390671a61a6d395a13114e4cd430872b422cd30459a64cc419432965148795725c1ee1a698a9e9c84e43f31434d5f2944e45bc9588d2bea094529660c69a3615925c25cbd1562b49d96905492d2b25eaa2166638a714355c25a544ba93b25c1e5532fa6d4cf8b30ea29d3303b03b53cc28ba15926622c4392d53c98b4e2c287818d2d161544f51432ae54ca58a196d2b5070b3295351551455bc26acfaae10730e31d511661a4528b111a3154f0f711a2c49c94111e22c438d62ae9d84bcad2364e4ab8f757c15aa7a2a352554988f74cd23)
(k 9 30 0x296564bd08d9792d458a6a1a62ae51c5a8c72aa34c9da5616a43899079194568a89ee44d1514f0bd34c3f96116a48d2d1151144b42d5752da48c5d5350722c5710a1ae205e9a89918e0c6244ad3342945a8f709e14a698b315e22a5e88b13e334531692a212e2144bc7133252c48842aa2958b4af221c4ec5f47b11643ca884797a29821e27c71174268bd10a2458d0a88f629c598f71222ac3098d1162f4428a51940c25a9411416342894b124246299751ee52d2515325e898b49510c2b08269511131852d0a710e668ad2a41fc1d4793124c46988784591b2fea193133234ca893b51cb283a9225c4a2818a4a1220f2a398a0f24684b571125244628ba15f41cb9965226514b89251a62b4629312a26657d04548b2c44c88351c1b88f2960c5432a25c4698cc8f224451cc52ca514448a19ea494898c20f2314494494592c25b4369852448a93148c2463c869b0a2280f2388612cab88912d429c479330998f24b89f0fe5142d52d18e2aca094a12f4c425eb29131ee22c5328a61416a29ac2226928b0a0e1ee08b1346950441c9107f10e22c4892510413ea090f0fa29c5a9611221ec8902944d0f61b448a824682355913e22c5586b33212c8d961282a884f8a5314569520271e4234054913222081e4712a64ec5d0494ab952388b50f22984b8a728e55c968a950431c978712b407d144791520f22ea0e09753c5687911e50c928c715629c2bc872c241c4594118418443c50d4741c9193327634c9785d23e44c5981d89713b11c4792d266a78a08b325a184530352b41f42687513e62836a4a5888395115753d4b06d2665945c5a53d411315a2585d2442446d0d32d47a93208b13e29c7928a3d4568ab1062d4a54d539))))))
(br 104
(br 84
(k 9 26 0x1771dc545070af484ab94706f25c2088d0af2b41ad092b2a293d2722cc2cc5d09782e8950d6264b19964883884592a57812a2ea0e2344b91228e4783d9472ccab09511e1dcb10f215a2cd1303894a2245887920e5a832451c51c9192a1fc3288e558b52ee55c1962d4ba8a50fe134449092ad070670b1254af08f1dc51c2ac9525c1924a91628a54c57a962cc2cc790c944c7d0578930bea29092b24f45a8b11665544bc4bc9727241c5a9571220d29e883955484ab2a61e459d1358429e9793d0f22b4a589311628ebb8b32422c45a98b06925c2d4598b12de51ca509e89551c4b879162b191306f12e24c6492304e11caf12f2465455f09505d5444c9612121fca2857aea4e4a38c916f5e4478b11632d50746c4845687703083d9924f4ab11a1dc9188906f2945687f0a64a8295212cc2945445d15a2a84b8ab4242948f0ab166484568892d42344ca261323c98e03244898e4690f2c21144b84b0b222c7b04a2c45a86f2461c4568a515e24c87)
(k 9 31 0x5891b0a39565a8930ab3242ac21cb52260dc8d996196569070f21070ce4bcab0d256412e12a8395e2b41b922156ab84ba36272a388709115c4788d88f2f42bc528992b25888a8873250759cab28e2cc2295918d264ab8c92ea2421b82a92e1229985b21e594438328ab2b42ce5788b15a16c8797508a25c8991527a48459a8a06f244448af29644c90848a8a21c568922365e82e91e11b454b154419641d390d2194565012d424c598b11e4710692b22ac5298e0ab86488d8baafa422ea9784891225c9686d22a1f43ca9e13c35848ac61224c8950c913254c1b87720e104c794b2b251c4b86b0f22555122608f0d2564a08a7a5a839510f244c4b9212c4174528931661d4588691921b4968792b425c4588f1264bc244cb16629444a120914e4978892b21b4968790792d44c8559622540ba55893132b786390754c899ea1661e4a083908a26451cc917c31c871fc11616a5784ba361fc3392d0f2a19510b1083a864f43f96f46c59b1e1169184e4b115e2d43c8c90b521c899231843249e8952464ec4c9132c61dc5e89710e23c1fcb316a0e23c88b244166a898e23623614a9cb1e51422c4e4a52661124aabe121564388d24ec454c91394b49187915411e2c4870ee2b4558af2360664ec50dbb2ce5648792323e8383f8ad31c2bc589492624b42488b2a24cc3f90f0aa4ec3791f25c18e558c91260665a8a1b3e12e8983f90e2f45887915ebd8a894320e48c9893b25ab6aa62ce1fd091cc46c324731122d45e8c70f62b23247f16216a31c4547f0591432d49d8ad0ae2645790915931c838c90672122bc325072769092f07348c910a387d12c972ac1563f96612a2c40625a8cb21217cab1092b4598a88b14cc564c70911bc9d91f2464788e21257ca887d10e4e45148489312e1d41c5510870baaa8590ab3d422cac9961ea4c83e8ad50c910ab254122568f23245e83c9752c48d))
(br 128
(br 141
(k 9 33 0xa39532546285285a5472d4a48c4932234c098d143454698a392234ea28b495342450c730c754457a7a162cd82d25a9451222c53d0aa6146597b15a6ccb18c5112234a8b0625a15317453ca186d28a349522c458c912e6668ba94706d50cb69732c260d7718f18e19a544a944c25a28eb49522ca629510a95f48494515150ca69711475044f5531515dca4a96296152668b1226584b8afe11618e5385a8892a250c6390e2b453cab1665ccc58af2c6958cf94f32429c5a92b30663c3b98b0be5dc629130e611e598c931a2bd6f0c714721c66abe04b9522bc458ab196314958470ae57d4f09e94b2f62bc9595f53c7708b2c425da72925f457c671665fc57cc71925bc53a420578e225c6594914e5c5511922c416a3d84999232c24caf09312e528a795628e599522a22a4658b32de1522e832a8e292588a496a0c61dc490a51529089595e14e6498a19654418a498b52f2544aa9612e632c588b31dc95949156af854cb994b3164b85f38e5bcaf8b314724c7f4bc1225a4a99732924bc5598d34e1fd4f2a22a2648b314e2aa5456d0438ba69853ade31d312cc958750e219ca888d1a61fc458930fa32c5683712e57cbb8c909e92b3465dd476dc3256f16221cc587334e44cd792115e4c43b8de2ea604196548af1226044294919a9e99b2a6534c6915064a9e51d512fe2a660d212ee57c192294a91320fea88af8a90ae488a891a152668528c91c45a4668492c20925a87531a535a11752a2a3a5e2aa5242b55111632e9594116aa28d39c12e6154449b10a5484378b131a5152d12b15529414a9792e4b4c50c48b50a51c4a90ea2c4a695315a15263c3494d15a6acbbaf62a22487917326421c668b1156624c902e95252445ada16f54c6f4c4f7)
(br 99
(k 7 21 0x7d28e2424898107962c528cd3361ac1f45f14e1563349687911e27c5384c94a19a648a90faa1857c7b314264258c4ac6598cd94331658c35aae12e4d43d94b2da2eaa89591061e44acc529a62d1f12b2a4428ba5446686f2b2144b08990ea12a6483d93e534a181554325a2649595a2943f90e0c657c6485998a39810e9a8972faa79692b21d4378b3132314cd98314a2a513)
(k 9 27 0x908578cb18a1f434c452124c86919a18a1f43484599a5044a89a8d615350c46a2629ca903884f95a5844294112f54c89952b4854a9207b95a2924f8a72bc29c4f95215e52820ca51fc2943894d10a2548b32450c9a82b4a712625ca9292318484c90a92945a91207724c59c2246486d4bc24d3b2bc3dc7f07722c264970cd55c4d4a71a613244c324a53142b49d83199a4884ed5f0994bc539691225a89789115a3dcb30ad0c52a234c45a9e112ab96347c25429c489623343888511a1bc5285292622419ab495a44c20c9f0214ad24c2c86d29244c4f94126a4ecb98b13240c55649713e4b4a29092be5446488511224c668f61352b4cb0529262c21e4a712d25c448552d413b2c44488529c7b8972be24c4f916a98e65893b27a214a69610d20e23588d2a20ba6987309150c49945021cd32d4a886911629c99212286528458933342945a9120d33342a4891221cc468a51625682343e81f57d286224b54ec2f9090e6294acade16a418a194f3160baa285a90e2347b9510ee65851ca28674eccf8730cd1dccb98b14e17cd38f72cc1524d42a55308750cb50a9334468a69622b22c55f23e51459a264784b4b50d22ccac8b111623e53caf07d09c5547315a196848c90b1122234cd0af2945444587314a1f4848c628e192a291525a61c848478e21cc1c4af1215444f5350c62344f4cb03f95a4f49588d16612a5488f15e6682e92e3385a8b319a28e4d4469622646494e12e0de588c92be2b8bb9671614ec4ad972a625e3f94714707f0c611c4c84d4bc9d8ad2aa5cc584891062a2484a29632ea20d5f53c4bd4d05d0b32949a8932ce4688f0a926a62d7f3dcab)))
(br 132
(k 9 28 0x12e5146997a1c4d315a4943d9690ca1142c88311655ca899a06d2f466a420e64f85e91e154318478fe2a26585687f31c2f49796614e17a3346387b5444188b0721743789306e25c5787f13e13e25d2111b1c4c508f039aa2569212ac242264c518e2cc5e85e9a65296d09311632c34cb696618c1ac14e498279661bcaca4213e2cc514b08ca7b8aaa920ae578528b32762bca38f2628538ac8a52ccaf89f10e6386d0628e61265786f2b21ee2244394a27c6397a13b10e5f4ac91f13e1acd30ba32c5387123c5441b55f2ac911570c631c488a727227c5285b4bd5045bc5789d953314b684f98e908568591fc244ab08d98a1ccb292515a534b68ab18e454a093b272c28558bd14a31c539472764e4510bd15a368b08e2648a982444988d0be2465986e55832cab18c32465aaa2e2a58cd09a21c3c82c94714e234309510912cc6691e16632c5e8c9076514438cd50423ca28a2a9241caa855a56908558a291223c0fe598cb3dc23cd30fa21c3c94a2a2484c50a889908a658bd10e51c648b30c93dc195650f2334484c50b4314214af27225caa96524a2ee555451071fc5854714503b4bc558fa28a28a9094a17716c9094f20e6685054f2c63149593905d4bc3b8b18d629692857abe0ba5dd4706b23c529220bd24c3e85e91e1226484794a22c428d30fe43a361455543e9ad32e1346287911e0f6494b38c54ec918ad08f4e43346325a07b49462a7a122334b31455041f4a531ca9)
(br 100
(k 9 30 0x26a4543e8cd0fe1226294314e17a2569087d54452823e5786d0fe5cd8152407124caf0722642b82b4830831c49f2ae5cc4a87b19613e4587d0712941e4b10ad11c3183184492a59c429432b20ac1c88d14a15c8397329222c5888333413522c5692115e2a94e0cd2424c4a885308e58c6595a3f8499390fe27c3882910a5a4a4890aa2628658a72441ee418429261fc658a1a2a13e4587d0c52544c95701856f484a503895e6689a94e24213e62a9224244c38a7213e32c53922a28e60898c2a09212a410a2c47d0fe2b44188911615c5382c4428fa1fc4588315a224f72821cca2858822c9286b2c42e85f0e220c4484492a47d3928a4bc5a53113514155cc093924a13555cb10a9525511312aa254494b114ec5922083a6a4a95510a12a4ac5385906e50ca49675444c87f2ea2b4244b14544d42b4254911c4368b11512642b47f20e1551fc58a922a25499a2864d45883f935544448af15a2a254a4214315a164a493b2625b453a4228629ccd1794d45492f12a5295612b2c4baa8e53cbb97924a1bc959832a4989130913dc295210f73144846d2de4bc18c7f0f214e4e44885398a49853854493314368bd1624ad0708921429e58a2a14712a439631ee14e8396f31a4549094f2be1fc488f61252a4389453340da38829a625243583708e14a2b92b0ce4841f50717a11a448116529ee50c8a9491266283689589c8f65488b1125395e10a29cb48710b651c24c6d22a22a3f890a721e42625781290e548492b420e7b96f29e61c5697711250c9785889151c4581c523162584cd0b1694245310891075452106d14f41c028fe1160cd50c4495137e319a529cab46c11a1b4429061dc21c5e96308e4e4428792548d8310c22443e8106469433349c86915a27c3e84729c33412a9a922558990632941124889f2962543c8870f62947f02e8512423d87f10a0a6438a79392ca5547706231e488a513e44c268ad2a4c7)
(br 76
(k 6 15 0x5d2865843a8952f62bc3e8a991b0e6084cb15a29c3285496609523622c598a94d4ac97d34c152489560ea3d44d)
(br 144
(br 84
(br 67
(k 7 17 0x4f48d82b51b5445d2b2272638a723c248379a63dc269590c231cbd0a291e44863b1a12623c638a22362369e85e91e15e7baf219a2d45e86110a1246995918e3481d94a13523c578971121bc918a52722367b9620af2548b)
(k 9 26 0x18e544544cb13d18e1e5532c265c3b8a70c72cc5a8ad17a1552bc9e84b0b515ea78838af18e5295f46c2ea2e8c71841661c53d0b32acac85d334161544b495f46cc5031ca512a5dc979563346296117a6041ed9763455ca889ea3631cc09770a8876cb8a795160c544491892c234c8d951194675352b2a289e81dd1b14a0baa998353c9d97f2c22865f4c7aae56453c2455148c27663ca8a7ab38528d32ea22c579612a62b43b91b57c1a50f0634bc5e88d8f2bc848d4f2760f6639750e258453c8d0d62f4288a78be29ea88a70a892252c9c86929e12aba907246ab87923c31c8d98f2be59cbba261222b42bc5382f8c089594a5799b41cafa360ee4f8c396d15a584d09230d218c4593b13e3388d8a72cc41d6708b03d86f41caf92f15a8d89256423653cb38470d64acc597728619c66a0e34e5989f2be558a78bd23c23c41d7555c1dd130cd14154417444aea0b32952d0f22b48998eb792241c3b8892a6504b39572762d4428a789793d09354d1b2565645e55f2ae59c9d94a12216824447865174448851963d8af8b34e42486f13d27c1248d04ac6124423d3d10a18c2284a912112aa8308710c61bc4494a11ea888d18b32cab0579261a4ad0a50a50ecc511b5841228d84794a48c959572ce4ecbd3dc112ba91b29213d6d4468a729615ebe92f0ab4ec5a96721e9c84a93d0b42d5610955444e4c50a515e3289a8c6a722946292d0da1a4328920a546d1306591e31471023ca515e44cd88ba1c4b08c55bc29c478a5334b10a78174ab5549597d3dca18670c5a9e9887baae2a62f855ac21dc2bc6914e334b78a898e4b43c91309305a9ee4ac1bcb30be5596f0ee166638790654b4a50932b533))
(k 8 25 0x6588d10714e55c4691e2b413d5e54346c2be2348f15a27c7f11b5a423c4891b12a1845651515a0f2b08cd5442249c84594a1bc8392d0f746c27d610d6628615793365349693114e55ca0862ab232c4692f2764ac56a4609725496ac2c399729655c91a9e4784aa8629c1cc3d89541c1c43f1535f44e4cb0a78f250d312d22763589ca3608f5d53d15a9a8b48c50e266c289432de1bc32c89246234be8ca2b246ca191514a2b2b7a9212a22a2c8f51394d45a86d0f5224d687a8d21163888a99a0e2234af2ac44c2ad4f21e52c29d572765dc1e44b1353143881fc791161649a94a2366687b8d259cb302869a83bab21bc528a79eea98e62ccd3))
(k 8 22 0x11f135584b78479521c42c8af27222c568751ea1a5692ac3c8b09392da1d43c88b12a25c7a8af21e5bc52aea1cc4f4a796315a3dc8f9a60598a72a53515e2b42b4d333434d2d16121e4cce38ad3364b4b79392f68a89c824547292558a7aa652c22ca9aae156b785399a266968af08f14e3c8669a64bc87a8653cabade54cbb85595318c23d3b09644c438af1253342a47917a1561563e88715a2bc7108aab2334a48e611eb083b9a6152584bc8cd2ea16456a6a26a24424533292634b08cd15abe90f5442a42552f29e5dc29cd312e21c4f4a796f24a5285452f4d41fd4302f1bd1b))))))))
(br 144
(br 131
(br 141
(k 9 31 0xa8a82c7abea786897708b21c3dcaa93d2bc5fc9b17f5442c27b98d0fe5346289b2d25b4cd98f21e61cbc94b28ace8bc8951269e8d1162534649693b65dcbc9a32521fd812be544a590f2fe6749cade36626ca28a715657d2b1a52a26544d95f28a5854915f252145524b794a6cc6cd391923346cd3d53d5309b4dc4f414a61464a7a2d4689455f4a68be8bd15631c5499328a9485eb365042fa1d4af3364e4a6ada6aca4854d2927ac390f26e2c2a582bc2bd2963d4f17b25667c6390f30e66c9b99d2921a254ccb90f18e61c9bb06aa82a657ade4dccd98729e1612da524af12953d8f30631d7914918f26c1cd6f3665dca798326e4e55f0bd2f26e4a59872aa9a8578bdaea43ca78c518e2aca2955545430c68c3a9e458892ea504ceb1e5c45a8952925354336e1dc639a31611bcc194525655450d371a352c53cf70549264aca5aa24d4b4a5a09e852b1e5795216a295490a52e453d510bd4b406f2a4af25a24caf8bd1d24a9a61d25449b8aa8bb29e544a98a70c61fc4785794f4b455863c3324c156969812e263d9f30662d6f29204995e4b4a69515bcb09ee316af8b896d32d23)
(br 86
(k 8 23 0x2f5771524d8931ee5449496f0c659c4394b0d120c34cbd54c4ddab15753c194578b92b23dc12c8f2ce5bca888318e2ad830699368782e52b63c63d2d02bc712e45d87f1592de5f45288d3444b4c712d2ac2bc328ab16a4982a93634c0d2748d325a2f44493d2a2564950bd25218c1a4af0e90de4d99215634cab9620969a63783887f16a244931924d4a918112921c4d8731a63355f50c18e2ec5e85e9065f43793516a5c8a1a6e08327cab1a62443b89312a7a89b8a98e6658c755cbd89f3065fc4b4a8a9e15ea98499521069584b15328a438abb024e49a84a9ee57c5bd370c9ade5e85ea7a62c4e4f518b32d23)
(br 53
(k 8 24 0x52c4dd571672ae9598f0f506d564428bd15e1943f9491ea2e88516a4b4628bd60c3d44284e10a15eac8722b2668c4858936378459a620c36a379d22b24887a8e94d4214488af0af20c5e9920553d4428a91d26cc628b51a2192488cd06e63ccf93517aaf89695128a4d418c8f19260c8750c4dc2586acf52aca48851924b4658136bb88b31ea1aae69c878e60c929c548194e91a2424648752bc4a59b156296c188f24c55c5ec57ade6ecd599b3065fca48f71574ac2b83d54303aaae5794d2be558afb6605eaae66cc78c52bd610ab9595bca18734dd23)
(br 42
(k 9 28 0x5bd4f26a55ca884f95e21c65a46548cb1d25bc3a87f2ae57c17cc5086544918cd08f21c544f514f63d53054a6e4d80f4b1112614b797725a3141e4a895f19a1a43f89316a31d231963983f937053246549a21d2418548584c5294658ab29a8485552312d53c9a98f2be0e69e97b2525849c9772cecf8129584baaa65bca7862a72da95129a36a9a9920933a43a951192152248449062d4478c709f1925585599a1162a49b0952ae3982248b15211c2b85f0d21943781e49f26c4a8910fe23c319621525bc748894b448c4a5591224d4f512d28a5bc3f8912c4b09290672a49693514a29cab17a1621cc4393923c244830af2141949319a0d11a4b517717a64c3a923152334c19d216221414a949d22444a98a0ab2bcc90911d2324c767d43049b665849c94d2fa4d4425532823242b88313d31cac92b0c75444ac58abea585e4f517a66c4dd7731e60ccf8ab926214968a198e32c2d4832528789689326e5dc18e22cbd09e9575dcaf2525343a58f030257b0e644be8c9584ceb6617724d4b2b20e92f55f18522a1372bd5728a534af9591a42bd511673d413e5e8c61525452d1292f660c7ab36a18126294a93362442d447b1e1cd431a220caf8f526a32465a9e3068489689695e24c9b8b6b023a4648459ee4f46595f1ea91b120a71244189511e15e48854a721523c8570bd4248a8730693a4d3)
(k 8 29 0x329520cac087925266cce94925a565432bc658c70a924439846a1211a668748ea18ac785484998a584a8b0618a8a83f8d22122bc8a9a218a15e8a9920a924cbd12d1452a4b38c715632c68a6a1567a8549232d42a42a4bb16a2bc949a60ab0ac22c4f95e18c3f9a73266cc27cb7a9e33e9a98f21e26cbb96712d1d255c55c5595e1cc2accd16a0ca5e95905a8c50e694ace3245bd370c966c13e5db061161529698e0792bc1cc630fe1c4ab8bba2a6883c94f15e2d4f502f9292a2bb84b02f85313ebb8a48f518c234832ec1b824a9e6ac2b2458672e424c1d82611624ca78d1956b7812c8b15213c4f83714e2bc328b5066158498861fc22c498831561fc4f8471cc2ee2f8558e66384f855a5631d831450a917d22c3f94f18e5156f2b29182ec5588d10a9484a43b31e5786724631c3f98366d9f50c50c538279266cc3d8630ee60cd30cb62c172bb9592a21ec8793717724cd3a961f953)))))
(br 135
(br 138
(k 8 23 0x9e8f506f16e3449a89505c9eaa98a728a1ea588850a7324328a99263a415f3d539525431755dc65943324458791222d4b48baa260c922cb90b91a2a48219136ac26d9307b60c658a29661875149307914954ca29d215a2d4a885aaee6989e9491491a4b14ec1431d4348512e25f5392624d4a288512632c588e93165dca4ac20b712a1d4468bd50c588b50a719cf11534a426a60cbb8d34ec9493928615724c589291a26645e8f51a6276d899b292a99451535544d489ac21162a69d8f55f537)
(br 148
(k 7 18 0x2f63c8a4aa64e4a285855329a9e81f93929a4586253d2924ecb0a96276d584baa22da38e4bd49272614b896928a57d1b0a691b524c7aaa14d2aaa98b12a26252d14915962c17ca4a964182da9baa6544bd94b0b52f4c495f27a1364ed492cc4dc3140d4b528aa48c7aaa2364ed2d34c2929793b32c5453b31e6057f17f2a228a9da5a65c5554d31257cbd94b27a19c6993916d2aa57c96a3632d13)
(k 9 28 0x2aa2e4be937176345b32be5847338ea1898af61eccd867d1b2ccac85b52d1ea324ac93916ea9859d4326ea49570c50b32a62fa96143326328a28e625cac8b93663d4789812ae22c6389695529a524bbaa62929c85354363c2a6a4b361c74bc5354357c2b4a499b29a564ab92d236989362864dd83039aae4e46397f064a6eb09af36e5dc29d870f61dc59863b266ccb48a1a9a52c2be45a922926cd0918754d3b07a975236524b33364ecc98c962c1cc624a6863a865291b1774dc2862a4c72eec78baafa276584c91895643386291b52cafa262ee1592d263c730c94ec2154954c276688a90d1286968bd31c2ee50c9111226c97b2e0ca4b46995529a1ccbb91b2be55c50d3b51454c4ed432922d4a59310cb46c4bd2d0891d56113b0d12d267ca488554ca59ea12d50cac8a197a16e89869a622a6ab82e86f5242f4c90890e627c9a8ad1a62d4428c94ecb912f425511692be5b44184ed45584ba9552a2276a18bb9373023993929a0c951473624c08c96f45896f30625d3b34e2249c94d092212418570b732e2f4b7a8659d570bd292bd8b094344cc789a85981897a554628950fe344cf8b50892c49c84ba924d4648e6157366598bb2922125e874b1e5c45b93512a2d4534b1192328b89092a250ca954c54ca89350ce57c4196714952c669430c92142b4528832265e89d95226e8498e2ea57c599b7212544cb94934e554b894b2ce2f69b98f32c58454d390e219c6988512618ec49693d42c49c8771664ec428bd08924ca69692963a49a8588912a4f104aaee61cd799726e60c699b115219289863a8662c5548738e524b08cb46d3d)))
(br 128
(br 137
(k 8 24 0x1436a4c19752f22dcc496d2d24f4a698f2a22be63d431949887333a2a63dc549610f727c3dd671a91d2a28b73561ee5fd371452d226aa795f09f1cca695131e5785c4c38ca23c6287328a948b09291434dcd34ec2b44488315c5f4579511ee214529592a62dc499663064ec2bd872525b4a694f14b6f44edab33219cbb95133a63c5455334457cbd93d29a50cc78f746c638398cd0b70b7334b786f1ee1dca89122bc3689f1665b4698b518a28631ca994b1291674eca98a996750c7487b18a34d4f0de54424821c9314a34c3b8b318e5b95205514a6245796105d69ca94d44a4448948a52a4d1161010ac2c78a50d15345696296839896a525ecba98331e25a4ed610968e64a55313b3dc2b8c391e25a4ecb313d46ccb)
(br 141
(k 8 29 0x14b0c98aaaa6a4abe5445252b12b31ccb8a795529a5f4bc9752e2a28c7a7a16e34d3738628ad99a314d2e25fcbd8a7ac2544aa95350c50d4937a685372f25fcba9a72d25c46394b10e5349596d2a263ca9b060b72dadb8a9b0e60cc58af346978554a4a6ece8318972a662ca7ade2a64dc54d4f36668c5296f3dc4bc09b54ca73163dcbd82e8eeaf9ab12f6744dcd13426ccd18d31cc26c578932fe4dcaf9b329662c294732cc12634c989a73225a4a6b026acb78bd9666747b9292964bd7701cda32565354314f5b453c4bca528aa9824d6d3dc1525898a0ba34551050c26d9754ca492f18c152a7926334958979662869b8af2dc34a2d4c28bbaea254a89692625354f3465c4c194b2dec78a99431bc29eb496d31a314a294b2c2544c48f12521d4748b32e2534c19a69685385489694a5146297d3dcc58af12e68cc18a798b4bc294b30de344cb)
(br 149
(k 7 20 0x52a922344388531c2249b25a4bc4c54f0c522a295490b6a9ed9826d5757c3dc6354c5249695e63c3dd3b15710678866d5728a0b5214b797d322135530e91e29d8788d62ec2bcababe18159cab0852be4b4c793b15ea48b38c64bd43057caf50c8494f1434ed2915f4dc16719ac095e3dc6ad3b2a231c9685645d0de2947baae25a55c6f4c72dcb30f113729e9d86f0b74a4968ba937514d3)
(br 155
(k 9 33 0x60ca58e93361ccba93115f29e76c7716a2ec539c115e14c4484f092554ac8499e20ee478d160c5ed8b0951cc564852ce4c42f6c1815d7b2bce59bf25e59c398b13362dcb318e06f5ec478d12ce4bcaf98b1922dda755c5fca599b6cc324a597f5dc183224dc99d15672c2248b08b2ee6885589f26c126abb366acaf1572ce2ac318c72b498859d8157c97a860af08522d431ee64c8484317b3a45dd4b09318c124d318e15925ddb06895f50cd392f2d23a5c7049af622cb795f18ea78c48d334e66cc1b1615e5ec458a1bb669c50d2f29e62c2e8e91cc2348a89514a60cb312f34698a921362ea3b8850ad24caa84d95916a52c7b9714c45ec98aee2f6a7935366a98498ad1621bc2945d8cd116a182ae4daa6314d38c9a9e59cd29893565b84984993e1dcaf0f11a22c4d294f1cc624b318305d254d30ba8ba2c2bc8e94d52d0aba8619350c27d6f58459d4b1895a46dcb4a9e09f5bcb494f28a326ababe25aa98628c914e2bc5b8d128a59c315834242ce9a9572be3145b9092cc31453ca994a2bca289b3dc126e08e0a6a1352a4be8b12f230ea2909154c68589e22125b92934d3b)
(k 9 30 0x1ee0be2ac60ca489f24cd9a8a0be8e6a4935149514aa8a69a21a42a8ad2eaa98a98a8ac22acb338e0c5524a29552c2ce8a99932aa2c4a69e22f6948339092522cd4b1836ac2c2c387950c1a70a552453af6554ce857166c18bd9e24a439854a866ccaf02f95625462855a8a6242a4f10e62a69a853c430872eca88ba93668c53961056aced58c993e1365585599a38a578a98af5bccf8a8a9614a3c43a5351cd430ab2cd2d04baf66dc4f9a314e62c53cc58ad54c2b45890e21294827c871ee29cab8330f66ccd186d15214caf0af2cc244988e665825cd11520ca0e95147329e2c41cd292a223c8b14f1671ccab08f29e25c558a616712e398ab27c2dc39a5e09f1cd771290e90711d2a1885196314a68a29925a45a84d95a12255b0e2bebe84dada1bc4f474a6a0552d4658c515a2ac448beae2325510584c52c4558ad16a2a45b9ee28a8494b54c604b395e78a86ab8b3a5a424a89492d2286b097713e534c58a8a5e2c27b94f0ee1ee286ab862a5a5b4849510648e63caa636626aa285a9e22d87b8a296d4bd2905b0e64781cc1e54f26216ecf9091eea98c1b86db8af8a1aae67ca88f70eed58c38afaaea586592904faee6482a8891221ccb511615712e2445a8ca6341d98a16a324f709b2dc4f4f11871ee55b26498e785ba5a312a89ab0b7524525092cc36a5a83c4a9212524b498d1e43782d55727a1a4a6949604534f734a6145fd1518a2dc94855d3d2c2a29a69d8c7)))))
(br 132
(br 123
(k 8 21 0x548cb09b1a64f4429b30a795f5d5532a20b754cc512968c54d454ec6156d0b72cc57d670a7a7a295530bd34c3a8b32d234296aea6cc34ca998a18aac835b2a16d24c69b0a166a2a6e25e2ae4ec628b0aa61529688919256537031a6e57ca88c92e4684be95913734cafa8a3165149dacec18564c526e6154915315a25c69aaa17a60caa93d18a59c0f82d07612414a5998315c5c88905995e15e5b8d330262c2945f10e155532520a534d3b01d972c78c94ac28a9594129a3244993d29260418a9789f11e4a4a093d19259cc0af632cbb95f20c0852a43f8c5ab25053728a1729599d13b2ae54c55cb33142ccb71552a6a88a096131a5443aada0bd4dd2f14163ca686296125e4eca6a5a2a65e45855f52523)
(br 148
(k 6 15 0xa992f2761729685bb3a62862b122b4a68a9aaa0ad46cb094d34c4dc64b2a2ce34cbd92b17246c578c7614282294a995915a544469525546296613b294d112d2364ed45)
(k 9 34 0x39e314b38b70ac8c5a824bcc38a2ae2524b6a465dca697f0a4a5653d7b1456cc65c5f5232aa4ad8308b126629675446d4c0860d7b55d372a257c428871562dc45a7632ccd98125a63c979ab13d684514c513d634b696732e48c55ca898b13d2ce5c4bba764b4ac8572da1258307731c5d52b62455c958a79574ecac855a5e28a31ca493b48c5c85b93b1725dc4797b2cecf9663664b830a3286595f2ee60cd98c530e59ca79692a29d94d0fe9e85731e4b45b9592aa4ac248b952c5ecaf98f34e5fcc389eaee604958bba6e8d8b08276af98b322604bdaea5b41487f25613b55c970a95153d0a2093152ba87f1925c455d411915145516d5fca6895a462cea78a494166c18aa4a5e1495451b0ab554ac92d54c46c1a56d0a229446d9709eaae6acce99b2da63d891575ec4dc9dabe29e919711753665848d9532fa9795925abc81411263452355cb096714f09355d2f0d625ca694927aa88baaee27aaf8a4af211e6584993d54c5454b3024b483015e4f8a731ec497b176604ab9972a257c4d84b8e655422d9b29a2ac5b8578bda928d85258312e52c1d94d2ea2dcc895529eb389b91e498a7a5629e6389b8bd2fe5d4a695f23663c638c62ea69ca697f2365e497896a9e0e9314545452be5049d97752459c9697934e5fca691b25eca95554c2b49d84d96e334628524932443a57d2361225e873053d8925e2b53b26e554c889f0a95ecc08b0a5a5242dd1b2945543c94534446cb90d12a64ec11ce91bcb30358bdaaa615452f224cc088f0e6534a09972da18e544319592a6694ce85ba7619ada96d0b75354f14e2ae979872be04996e314cbaae68cbd9a515715ea295f1456cc6758b0a51893141255f4ec2dd554dc554a7a3691ade0b09554dd3d14b55c46d8f0d226eaf86f0295574f4b48c4ac25c43485e8b31e53b15529e5c8a293b26e15cb725a564514629494bcd3)))
(br 138
(br 123
(k 8 19 0x2a628a29e98ab262453d391535dc54d57149174af894a6e13e314b087f1162aea885531291825cb917a5b96e3144899b2462d45689b13934c4f8672266253b0a9a264ec9ba6a24c3140512bcad18a4f8cb11e2ec4ac630fe2dc22cb10932acc91490b115a9b8a9a624f44e4710c953c2dd4509a8c92c5130c94ac3c92a0b755c314af26a1922b44f89b2466153b0ce13b2b4b09290e222c931231923145c849a6a34d370b731e0e62e53b11e48c64a26192659d21352469b94f15717a9d8388bd624f1)
(br 155
(k 9 27 0x244399332262f4598972f24e426c16c489710bb1a43faea2d44285d8b51e24989a9663c8429721534edb303d89b1e4de8b52dcbe8649962a6a4850d3b17216e0d66490a2442685b0b92cc9a814cb11dc4d4bd0a724c6591616e3245e97126a09b26ace8b722c2a8cb2facc850c1e8851435f45e94f0964589316a2b4af8793d418926a9d9224f4a29991ea356d99610b544ca995529e2763245c9132b52308f1626acd692b17253c4d99932e5543b84d33422d833447a99755cb09b31bd57c6f4532ee555431570d12b41557d09366c5f46f18a1165b84c58732448aa612666cbd04993525c2b93e09b11a3145a8cb3462b459c951a227d436ac54db706497d1a22d45b89b0c92ad433461bcdb99b5bc26aa98b609554c1949313e6ac324cb2be898d58b78e63b8629352cc55d2b0b11a22dc428c511a2cc584f115a0d65ca462622b454d970d659c959761a21dc5f49b1573245e8cb14e2cc4685697216e4b8c54ccaf05d1874ec498f113b2e42dd492f63d4d3)
(br 175
(k 9 22 0x9c92326a9d83c9ea2722ac3c95e11e5e81bc874a4585491492dc16e338bd09f2bc3d8ab28a0f69d8d3166256458a888b2aaab8568959161483498f143564899870fe9884d895a6216eb096729ea497224cc489d8ba97a0aa428bb1572ac588208ee1645c89d88f4c450d530851564982ec9f44c0d40d66290a2c44695e34e1cc2bc42a4644c5885218b48c4d95332e9c8ba8bd0772bd3301553b5d44ed510c72f4234af0da2a23f84a99a39a3c95a648ab84d91e1fc89923286a19511261ac989131361fc8715159cc48649515144cc670c92aca481e4c92dc3252b0ad0ad2dd290488f521c478671365c819c950f54ac9198e68822c598d227c8988508d3142aca79131729184d8af0f222c9509b1d44ac1ad235242357d0b30a71ac2a9310621346289b0e22e45785795a66845822c6908f5d53b157134625990554ac22c7913e08d22caf2266483489119263c9482dd752b46292674817a53d2b0b922c4998750ca293d2824ec564b894116a0d65caf216e5856912b11a5e4bd993136505892522567482e53b1626987a8d34ccf1)
(k 9 29 0x3493e19c578b71662acc185589496e5453b24669c6599713b08f2546686398a234214bd03c97a2ac949e22527a85d4732ee3c4559232c4552921434ec6399726a9880ca898da99226c5652918e2dc788aa0f2918e918f0c748c6594916e1a29db3e2ec5c8b521c54423c2f4c963c5585e97234c748b10698ee4a41cc874ec1563a53b1a2338c7b4e11e2e458ab215e4a459d4532c2ac2558f4ac3245b9591969189a89493618f20c3097a5846893931c2c4918b73d4ad1332264ec68815a5c96e5885b8ea08520c0a65b8f21245a8752762344a87711e31e5897a0530c620c6996e4acb09e2106a489592232c0f29991327217a4ecacb0e9a8ac8ad19a3146588533a4e4638564b115a31d8f0b12dc5d0af3a42f49325c5b45a8a9afa5bc378bd28a5e45e4d5a7227261dad1e209a748a98b16f44e43716aa196915315361d3109b262598388ba8aa478dea569d86f58764c4f4b08659a2a88dea921872a264cc1a7624c4786f3165243f8831662dcac9612d23c4d38b51e4aa83c53b31e60c9a89353cbd82bc3ca864ac988f129e3a4b49550cb5b45f4579592d24e43c8b96ac62a661562e47886b30254cbe85b47aaea5bd4328a28215a5caaa286545892f61e2b8845af20ad4d4e916d2de9c853857ab26249cac22a65e5490cf8aa1dc538a195a15e359550b74ccc49492564ec7948d57))))
(br 171
(k 0 0 0x0)
(br 141
(br 123
(k 9 27 0x34ec997d30263cc18a78ad4c49597115655414d4f28a578a78c618a2f81ea5e093524910931cc2d4b317229453d9b05843b91628a2495e0dc244733262dc5c45f0a968c2dd9b36661c95b02262554a48b516e2946283c49e94d2bc3a8b116a3145b96627abb9b311e0be5c94f5bd5305ed83604959c329e62cc99a34dc3240ad4f4af54c4381dd491835fc3153726263c56997366af9c7316918125531921525b8b928a17c4d8bea6e1d4a8a2605312a0ec1dc9b0be549a32562ac5993725e2e53316118a12a18c5588b19b2cc6296e6242e5511136ac4d84bca511261cbf88731e17289b2629e399a30af15318a5284db1e5053330619326621caa9712825491311660c2522e94954c2b4b70ea498a99d212a156528b32a2624b889b3069584aca913635e5b8de1315bd230bbaaa9a824d2f4dd2d0c085e53129a2fa89951326a99ab25eaf839a922f62f98b27a33a634578ad1626ac9698908b63c57cc90a54bc248578529166282eaa23c54f1130d5abe4b4a495e23cbfb0609332e116a7abe4bcd190e0a557c2be9995e12a398a7b3622c24d2f4dccb0a524613724c919164cc898630a9124324730a91d2468b516624658815abbaaa504a29232662d2afa6a31e5d424cb5123314588b315f4d5510b30d22bc5289118a3a8af94f18a2549981554f24c5996e1692445288712a7884dca91663242cca52e4bd)
(br 158
(k 7 37 0x34ca49521eca88731920bd5dc9329a1a6a58675a4688bb91612e659b718e68c899a72562cc52d431565f4a98bb9b70f6c78549a66cc8993332e26c638ab34e2cc2e9371e22c54f18732cd198b16e4aca98286bda9e624b89b72262cc959a31962acd39531e25786f2fa52d6d306192b794526a554b083065797d1a669cd092b26661c1cd933166c55529632d8105b58f53d23)
(k 9 32 0x898bd1a42bd711432d4a48c50fe2ac54d871712a6a29550d3326555ab0c91665245bade05ba82534d599b1a621caf2f65157709b38e10ecf9b31666398326a48c292a992354414e5dc4d94d2dac09132a250c63a662a209314c8b25634c988948bb8315292dd9d28a4c42555f16d294675a7129634bd0a896934ec79552be03b95250ca883b12625c5c87363c958b32bd3315529651587052952638948c68ba9690199261a49b14a3144996e23c24c7515675c31c975b466a6630eddaee1d2c482956d3426ac8705cad2a69972965144cc5dd692eaaa8b495350463ca2989282a8a5a0c7a524c4af9332f4c918f25a918af95130a624d397915334eb68730b712a69969246a483989125623c5987702ddb718a9998907752c16ebba861532dcc48c553425ce90ab12aa08cba56968224629894b45993369c36e44c579312cc1dc936ac214a6a92286c3850d7530a634c49872e223444a463256f53c54c9198312963cc393332c14a3b9a3054a5a524a710e57c2ccd318717a17a699c72e2136bb95f09b24c53467d495bc65c6995e5b8af96f5f45242dd6f3245edab26a16e5b4aa9770e617a54ca49c7166498a726a5f5511552924b4d3a461872eeb7b06149544b798b3065c4ba96915361ca299716d5dc53d612724d57915332c16d5dcba94d35e334919352e2969ab2c22bcd198b3065ecb795f4cc16ea889b2be61cbb979292988a7857aa665c4da56978aa96133a5d4d08d0afa1d2504beae21d2b69792622d45c92327215f316a4977149286684bb9312bc68c57cc1af644c5992f13174d5515515f2f4a08ab1263152317b4ac5a8a4a72b793518331a2eebc8a196e624a492f34e4d52d15525ea58b79892e26ccbe9392c24bcbb8c0a96316a48d326ab48af8a08926749698b2466dccb28a25a1994b4ba96930e2d2b08ba98712a2acc696164c9cada314db98b2563242dd7b1a669ca494131252c9795f53d37)))
(br 123
(k 8 21 0x1122b49f2a21a49194f2824ec4d53912934c4ed4d13b1b44dccb07929a4e432d5916e48cb796629a26ab08d316e4a49189bab296848cad16a3144494d06f11a9486912a5e814ab091eb097f3065dc970970a4b384790a48c4cd312be12925cd588d4dc2c24cc9b93b0b24a48f0a5125b508f0ca2444d49b2b448c6b0c79352824dc9195923d890cb26a2bd392a4a284f854a660c65e8b31534c44c53724629e3d55f1371ac27d3b2e42242bcbd162254628b713558432c568a54a42b48f1551964e49a89514a314a9172648568234932bc4d48317614a628d30fe26c1269496e1365c84a9961261a43a89b25a17a9197d16e2e45296612223c1945d08f2945c8b70b7112aa8c52a4e9)
(br 155
(k 9 25 0x648931669d95f2f62c4cc939054aa64ec5ed752bc7a8528a18a94b43349312d3a448caf123344af86cc9318a48caf9434ec234a1afa14a0d65784d95a18c638433242863c89b15a7aade17529ec3873187344a597b3324e45eab26246284d8c1ab25493915e3a4ce8548f6604584579925ec4ed5f0de296be857a460e62bcbd0648ca49ade2de7a8aa14a2b4b91611626997f52cbd8b317659cc599b2823a4614628922c22f86b2fa62469474a762d233ab697b1925f49e9592aa2aa74ade0f62ee3a4aaa5a5ed930f50f56cd5f0b12ee3259913b25a57cd304fa5a54c5a8cb0e6282294be92634c5bd3b0fe57d431811ea9ca521a24b45d8d32f616e498acaaa5f450caf34e4f49c82a8d30f55dd4105852d17a5d5770b734c9e9552722bc64c7a8b915e31559192a783d59952c314b39961264a45d42dd55372504ac8d114ada96918115ae3856b964f4a7abe998ba896ab2554b497d19657c9d9352a634d31)
(br 167
(k 9 30 0x5498eb797b16e1452a4ac8af17aa898f1ea32c31ce9029324b3b124cc2f43143f0d1294439b50a52d46495911e31c54a52129345530772c42dcb902a4934a47a9750734cc24ca50a8a5a3d5590b118a5445c8f50fec68276c3ace64ca887733e5ed7912a2529e8684732b25ec7aade09b5dca987f5844a45cb4e2a647894a8a10a5641cc3b9262dc5dd5166c2662dca5a5a1d474896912638564478f60ee9993b2f631a244c7126c184f9350c22145b85b84331c338af1610e227c6399d26a5443c8bd3443a8931223348317b1ea2ee4f9a627a4a459d3b32c9716f13d2f2664a094d31c36a96a520ceb6a584a92721c48f1b516e4486392211e74819a479524988515118e648a918e3353b2be3149189511224cac97b2ea69c18e23ca91061eca69392b2b7873122252748b79926649eb120294a91629688333e4cc4994d2725ed291d2324ba93d63c11e549530ea48c468691062cc688c91d23123a4a512a5bc4885733e2dc6397a0870a53445e8bd93e15233a522542b95e0c95443a52d12d4a5450578874a4a98a2aa24f42b88f32c2a69a95910632c4ecd13662dc2a4c728a25a448911d22142a4930a911e2c4688c71065e92e1594a44a85a98e2142c49119634c499ea2a82ccaaa522d44a8b899d30e2443f8951e49a857a6660c2f48f13d5d4a285b53b5bc112ba8bb31c48cbf93b2ee224ac8b50a2b5257c4894115e59cb495916e625755442dcd309316e504c18950ea29454cb11293a4a2863ade2b25c9230954d42dcd31770a9584b4aa2968548b915e2344889d9a611e4994527a3246701b5412e4488951661dc699ea1714a40e6a2aa24f4cb0b0aa228a2e47aa520c224d830935bc54c9106129413e5c91218e748b78ea4f434cb125cad)
(k 7 19 0x262585512869da764394b16163cd794316e2bce394d4f4584a1a8a0a94f4ba97f29a564e394569c27ac795165c2dc9d94d2f25a452cc9a824d4a29832f65d56714d2ce18f2bcb7172998a19552c24c45c8a5827d294ec4aace276478ce0e799959c7a88729a948a28e91623d44a96e23c5b5871a24c4c19756043d45453b5bc504a193b2f260c9a94d2f664cba819cb38e6c3833a6623ccb)))))))))))
(br 154
(br 128
(br 100
(k 6 18 0x11f47cc70e614e9d9892ea1e424d37454a18bda26226344cb156074a8a0f46297515628a4ca2a2c43c8492f65787d14a52cb092f)
(br 120
(k 9 33 0x2941b5570951533dc9d94f13b544a193d0a1ae2978a8a62aa97710e58ca995f2ca53cb99472864bca893112232c5782e93d4ed4b2822ae5d4659621753021c5572a2b0895a8a16ecc82e91a5482a24ad4b0fa1e49e92f25a5144bcab92b25ab8952234b08510ea6882cd571a21a854c9d8af2c606e4a891332504589528f8624a18830e62e87108a6c4a29410a21d4345611240ca2e9752c22ea1c4dc96109259cd891f2764b47916a046b1254aa2454a28721376642cc4aaae53c5b9472b231c558a50d347c6585792628a1b53b0a515e1fcb503bab20d69b8e623e418548af1a620d430a509b2a4a19452a29782dd5909231c4bd1f2764dc4b9473440e65784796a16a218f71062ac2ad2d1a6156254b896628663b124c8ab92d23e50c1352f36221c5652b0b56e42d4210f21242d4658b71746893b16407355c1c5450925d8630b24ec2d86d0a92ac4dc1e53b2cc5ec8b0c228a504b71571524bc9d86d2ea488750564a09a51dc59aae2e29d9621522c44887931215eba93e0ee2bd150389595144787d11a2c448a3e28a2443a87128647ccb0a90fe24c294911622ea6591f14b0a52cc9789f16c369152640fa2649789555ca2a5a31ce9)
(k 9 32 0x1591266a4cc9b12ca50cc49571a2584658af15623e15758455c4916a9b999524be8c7089a3e07355c770b524c3e8cb0b52bc134911371262bd611632ae32c7f0af16e6884a8d12ac99054c2557944c6388fab255c9594909f1345585696622c478d1264a3a8a07d4dc568cb16e26c5794327626e898b8a565f455d610913141b5451561226382b55715624c579491842c49f3a415a29447845302544628951e42b432aea4eca394f14e21da938a67416869ca5624042168fa2da15a67571114514ab1a752428a1089228ada8639d2544525530a282ed6731c5d15a0ba9d8a28922daa98a2aa21c8af2a40b53447909222cda89518a194a89890da514558a2664a0815e34c628b71941b513514598a50a51131cc5496a152748294a19525452f0d31fc28a5a8a515c1fcb89560b31132a54518a3786885aa268a85a8731e4226d38b323c106379a70b344c44c9b0b66393209ba924c8e93222b43a5412e24ecbc8ab2c425e4c93b0992924785a84f9629b847847a6e7485a956054932bc977332524d09410c61444bc9f16622c9d92b11311e74a8a1321bcab98eb082945a8aba6e4c8479d211f3a4a39630621b4a58772825445a98931c31cab05a9322c8ea9683284b5452ae294e914552ca393b073584454398f22969784caa22ae2bc96a5613e1e4b531228a17639a9256454c5a848a8a264658ae13e2d49d91e16255826c399454dc5452f1372d44b4ab28e0ae9596625609355c48959166515372a22ac8b1772ea0a54b53715e2342d4ab2a4f7)))
(br 120
(br 156
(k 5 14 0x2cd752ce2e44d94b2c210e9289f11b13e47cb110f36a688af9d24bca78f7)
(k 9 26 0x132254c48552ea15e328511691960da4c8e21363f859a660bd2a4b50b31164cc3f8e62a62647d1332342aa52c979525284d8b311e3084a8ea2d216a4c8a512a6243a9221a92a4a39a216a196245250fe664b28490da2344a85d14a1522f4438a88fa17a9589b26451ca1b22588a89330b1166b29a52e41b458424d332a41b85e972124c48a39221523f8f21634ccbba5a0a965c5dd3328e4ac4d8a3a7a122578af94726628e2daca19659499a5e25e4cd7325a7484c8344792dc0f2ac89326cbd13226c5294528e58c9d93e29c6584d93b31c276688611762e8ba8990e42641e55127a514b304cab22c8ac8872d42765b8c497a248544b18972361e49930a104b109917a5142647312e31c5d8915a49284ed3309913629c928cb17a2349308762432d6309b50c4f45896629412a4988b08e2c45389718e2949d8bd23e50c3185991f0f23e8ca125194590771591f4528a62ae4ec988b31574f4c49433440ba38931244a9065ac64bcc494512e2dc2c4b50e622c3a85893e126528659a2166cf84994733e3584990e4ec638f55845548f92f06d3d45887f15224ac29611364ec5a9728794f05b8af1a64c99108216a2c8630fe1542d42d4af1762ac638290fe3985988a0e42dc32845176144490bd2b231c5d8a71564883c88f28a14c20873092644c491a1610790e234c9909229c298b52f45d8c71563e85e8ea26c2561e4ab90f5648d93733a47c9d8ab2e40fa4c8710aa1944d84c8b21fc2e4750991721e4910993dc0d4b3859161264c496d2a26447b91a4f455aea23e1724b42e4992cc16c9f0b94ec244af08f32c208458b250c14c1083711e1332e4632820c6b483eb3a2d42a83d1765e856459254b1059095264c488713e31c5d0b88f709b2eab185b1a65fc4cd2d17b22c8d84fac250c16ca188b2bcb10b11965984d18e18e4ec8d0e209509a479321663c83aa6224ce904a89b0fe4c93d34515))
(br 116
(k 9 26 0x5142c29692f2b29988f92257c4b4c509152c276999872c654cb0a72266388628b91452a447cc75c42dcb126e2a64e49d97124653c254912c6276a295f2f652c23c65a6625a5e9ee11e26eb08732e24e45a54532225a3c8c7594584929711472c43a97327a4ac1b56560d4931e57cb99535a42aa65a660aa8ee234538872c5a50a08da4989eac21ee2a8504f726eba8a4a8a196524388b151ca904f5692a45dd371415142d89c8da5cc8b18e2d231458858a4a2942c5412f40cc9c9491e4504b08791371fc29d3307551c1e43f91631d2d0a193d34252caa92f2bc5856529226651d2d18e66a3655c1a64e4a90e62e4126548bd46c3dd7b28a64451c4dd571415152d0b15c42f56511b2c2668c714912616c578c70f746c9116916946d3d0a90a95044889c98e1e46695347d0707f18f196334a49612562443a97327647ca39575a53115f2b216631c468912260f2498bb196b08568ba17664824d9127c4ac838770aa0843a91b1c42266392b15a2cc5c863a3e32c3ea620b318e2bc9111a628988648ee24c3c8b30c22bcd08970fa4b4658498ad1d44c8c511a4a815e5692224c2647119626e9d8c7aae5241f48d8f215a4782bc912ec2446388d1557107708f9372264eca39735a4ac93908b1ee488999391542a62a89b2ac4c92a1224dc9f09b93e32c55ac20fe14cb906989b2542d8ab18444c5c9372cc2924dca195e4cc658458ee2cd1b13b12a44c839370a246c1dc7d23e12a9689717227c8f2c515)
(br 104
(k 9 26 0x12d0b12ae59d4714741c3896112d5d4a5854aca25a9984cd7944c3a93d0910c497525ebb85496e2c6a38a9a0e8d82d4a4a36b09570b715e25e4b9651ea4ec8f94f10e2c2839872aed882445c8b11f47305791f2a44d93b17a21c7a8570fe55c398174a9192488aa20e51cab08792247c91887b064aca095731c2a4a39530c746c2e4b53521723c83f8548a62ac58ac255d3307904ba3652ca39222aa838f51361cc478872ae49812243d7944cd488716a51cab8d49792ae64c4992f47c22687b124aca49075144cc5a90743cab8b715e24d1f1623d49e9892be4bc9194b25653c478ab152ac82a4992a648ca094b25e51c8f94f2562f42646399d0de084549715242fe89ab22468385c4ac8faa2a5aa885d4ac97d41c24d6729e58c54d4334e4bc4b49d8b52c22ce979432da614a094b2c648ca7a262c250c8f0af16e32c4983b0ee15c3992311331ca9a6616a31cab95147c4b45a863a3e558998b182d5132ce524ab9075951f514246a491325e61ca1a3620e17d5d49516252c97a8e9c84bc2a44897f1922e44994912e31d1b5449b94729e2ea8f9652ae98847c7910e1329e92d1662dc514bd08712a5780e4911f45148d93d5c41fcb901e5392542496111e164598ab1723082ac9115e2dc2449928a5845c88719216e5ea921d14e410951372164b08108ea2724f4a2b122e4b5059cc915a9c91b25a12a2897118e4dcb08b317a2a83883a91b27a2f4b089715e2cc328ad2444981c456a7a1945e9320d62c9490a22e496a820b0813932a494307a2b4648f20c2559330aa5f42e49d93321e29e2d883a3612e5585aa3e9c8579574dc46c9b82c95615446d515c42f457a825884a82d891264878c709216415443c79324308b51626a43e9491729885e95f057d671dc4b8af0972e498898b6ea986707f2dc584c73121268f84b45caa6d38a7ae2179545450b90555146392d50450d371451634dd1b44d15)
(br 100
(k 9 24 0x12f21e308a2859d4534aa8922254694f7161122668b08da19a2a292962145605151510af06b58ccb136554514af2a491a361dd5118a26c588ad31e4f463a261ee2f4550a95cc2a45e5454cc1792a4911b446c5799a2f2335490a955c8f88992313e17a17a4a8590f71fc67456a8a2ac4792631ca4856b0a0a49224f8bd0932549909519144db109918e29c4d87f1563083991f1161345c8af2361dccd1628a88d88d95711658c2b4bd2a65251518e20e3f94b50d410b08c7544184cd1e444c28aa08a7aae2825451f15341c8792b454928baa664dcb087908b12a144cd5640af25e43c3f94946ca90f732ca794723e11e3b8ba9bd2f45c92b10f27c4ec5e91f2866395713718e44c329730a992a4d91b0912ac0ee4d96e1364c84895e286588b907923631cad04792a0e6498ab1721224591b1622bccd4553107b91315e26c2bd0746c44c951151cc2555708d3343c83dc4950746cb381c4ad1cc46c8b083a363156105387b1365141c95222c398a215a309260792bc539490731b44884928e2a46593e20e2b85449313e41c3c8cd12222c8f1072e445454d692ae514a590f2260f21cc954ec1e454a3e14e23c4a8ad16e31445457a8a0af27c6d0c23341cc8b1523b84d8ad28e594998a4aa25d41dca9a760eeb084889a302b191b31d39)
(k 9 28 0x4c87b84589107f3dc4b89907723c4d8578ca4f51b29e51c8f9572a4a188d99a19aac85a53723e5f4b993b2a62a68d8ac8b250c3f83fb3a12495a2a22a26445956a794726652caa89120e4dc9284d8a92625782114a15e4c85790721e5882989b95e59857aae2362a2a99652ae968559673222c4a292f47c47c97a5623e4b43796728a29e4894b0fe6383c9ea0b710e25d1327641ca388da6212266896aae25a6384bc913d49585292d2a561027d2f14341c9295f15343d392ae226598a9a3e4ac2a29c90f2be52ca192b2665845298e3d49bab20a62a4bd0a59431510af4cca193b2c2a792f2be19a52cb296155c2bcb11892cc0fd0f0a8aca96a7215126657a363d45eae25c88a8a8a3650c2ce8784552d1392bcaa8a52c44ad1f0af46c5cc57a5e1624ac5488d25a668a89ea5c88a97a11eac8958b313e7b93d5243dc23e839132961523f859a8a1ac9989699a4dc8d9492e452cf511532c498ce8ee13347c9698e4ac5ea8205ab3a5d48f9572a4455432b22b495))))))
(br 149
(br 132
(br 105
(k 8 27 0x5d8528851374ec379661aca9ae667c19c9b9664bc438910ba1acb903f972a383b07f14a5b82cc5b9722ec4f1710fe1e4348911642dc9714925a3c44b8c60b316e4c8790ba25c6d09914a3c51f04729c28210e4894a1c44c9650da2149493e09727c3795e15e3b8264329660da488450762e4ad05b8570c6214539165645299a29229c9b86f15e8d84884c825c832e4870a20a521cf10b0932244a09375642446f09128a41cab8b715a594289414f40ca458530ee0f24f85f10e07d184b70de2ec2e4ad3dc2bc5b86f10e15e565b317622c318d65e82e647cd3a8abe8af99b5ec1750709163c41c6f1ee15154c5283c8b92022598f302ab81c4b90ca3684b92f18d1349493d1362ec598c6a6e29cf10f11d26747b8bd2361ee3490713733412e748f719a5c92f0711e243a8e0f221c2085b19a11a748f705a4f48096e1554f45e929564a9)
(br 89
(k 8 22 0x2469b83285494a0b2488ad13e0ca244c887526c5648d05a1e212c3faa21e23442714726e3789ba463c8328d151428e19d2f14a26cb912f10614ca29411a21fc548ad1325b84291f2ac2b42de1448d2e4cd0ab12313e2ac788a50a42de3b9322a2a784687f2523343c465d4526e91855c7f0ae528b187f3664bc558af5cc3f00994a4d84295725a4042a4f12a24a4a28a797aa382645285c9362a4610e2404b709117b1165489b15419419551156569ee0a896951ca493b1474f48d8f2638548418b92942e5371715142c9810f2234651a4ac855d8d3c426e9d98f2b23c4551562b48d8264c531c4eca4a8e08d1a4668a52dc2e49f0f714951c5b8772a646c624b932e2ae788af26c584808910da5047506d152524558ad13e968328b92f4e9)
(br 145
(k 8 21 0x489d22ac528f10b91b422c851925442e45e8a510a2dcf709f1e43b82e23887b91a4586d17a1165b95e1723dc16e12956172a88a8ab2122578771573c43a4870f2548ad08729c10d2f06b116688528bd17218a21c9915a29c5498e17223e41cb19371513dc349812a42a4c925a1125e8a48bd1242a4ad0ab2dc594a888931c2de9687490a324568fe19f514b19152aa4b4839a25d8314a50e22ac579730d629c3185c9522b4cd0ad2822445c92d18a4bc538630da2ec194af0912942bc7109118131c7b95615a3b8578f71723a49693e14a2dcd10b93c483)
(k 9 26 0x26c839572b2a288515a1e4494c765cb09751471165c5510b09411526399a12e7b868a5e17a2ae549b35b42da4b8da08b26c4f8648da4682dc8b57c57c2e56d0c746c969570c7544545451ec4bc3c8e92ec0926295f24a5d4b096d2a2184294648ad0f657ccd09f3dc9783097a13678ad20464b44d82e49b2143d8fe2a62a62c6a898947c5b4af8da2a65683d85695f30a455630da164628a72446749f09123ebd8c794f16c5ed8105156347c4297b2c2b281848096e1ec4884594e3344285e93e2b5690fe2c61632ed1b2a25cc668b70bd2e42ed4511b5ed491611470de56457ca516ea48c915a3c49b05728251478a5a23e1a45b8bd0872b45289b3446303dc9f0529164b89114951c3244f8da0ca3b8969a22ae5685c85b90e3a4bd0ad15c4a4550bd3c5533125ec4a55f03454512d1fc4f892a9219a5386697211a25c9e97a32e74aa62a6d983d8966384f8a71762b45445d15e15a4b49b0c51726485685e98a2b85c9a21712e4b392f27ab685e9e21e25446292510a2bd590a298a2bc248ad2942ec5cabec190629204617c8b25e0dca88a902dc35846428119064bc2f8a715a318a493e292688545491532a46885f18e28e8f87e15f26eb189615f10a65d531a255497aae2da2c65ba5a33e58d730c925a2dcab8ad2e625c668d113d31c9b0a916e9d85499f0925a44195f31227c0b75cc7499f54caf8913123342f9161ac8d97b2bcab))))
(br 128
(k 9 31 0xb1a6ea99892e62645794315720c515472b22be214579510af3448f9561612acb30b726e47d750690bb3244c8a486e332268c1a3e23e6898e29258c7904da865b48f8e92a229c292a983a4550e914d4715358c3a4c50961762ac6f31c315a705593669c6286f20c2d4631474dc053ce95bc8a8c51a2544c716a2144c94754cd999310e2bc589372dc60c5bac228655c9b8ae1894dd3b0e2ace28eab8a39d2584ba94b15350d4531e9685154725a2a4ab81a49511a2644585389915c578872dc4b46f2a252c4898f2b2698cf851d5326cc59630a92dca282a56508551d4f0a92ec9b8a3854a922ec524b734c1bca48b60c60bb16e3190a29c215430fe1dc4891614f2142a242abe1dca58b726e6385b9a21a6578b29530b1a92af98b14766c2b8af31e598116a394d292588cd0a18439a6a79452dc51ce9029a8e6385bb262bc634c48e9322b18a3a961365984da6e2d24dc5d8af60d2d0a496eb9855826d6534ea994730697a362ca60422d5f28e9483d84883d834ac64a8c62a65d85b0d606518c7709526c58cc190612d2543b0b715c544548a89561dc2589b22c13631ae62c6ab82593e0c69b8558a90f22445299f25a17c2d8772ae5981563143c89720d832bc9d84a84aa8e1bc458a916663cac9a62924ed293dc2d44687f35a50c288a704a9663499930a27c418d303954c2589f2a4248831a61143f9430a2092468352c23a4c29155f43a8c28b52642d43f88511a1d48d91530ac782e9620ee1a68fab223e1382651f344234344b52bc0f23445daae2bc9b0b3162968579451ee4dca39590ca4543f89b1321a6588578ea1a2488589452ec6384490a3782bca90a955c63c9b25e4ec5d463a862d42cc97a8a2863448f84528a2549daa628a2bcab8a62da16ac48c6116af91b294f1)
(br 131
(k 8 25 0x22c50c50d2946c4c85497259c698830f716105e96750cb11ee2a269a525c44a8c727a8a8a50a18b1a928a9372d2ac89eaae22a6684d8a91564dc6393b15e294912ea14a5454b0632a250c639752b252cc68831a6a08b8a8a4b4544664454a2aa2306a4a861ec1c48daa616722c548a54a459c38957132294a487f20c4b54b083564469a212d2ad2311b46caf54cac87f1162e4d317a12c3d93730627c26c968c612d63c9b9472ae5d85725231c558969064ec51c51d1b50c3355f16106d0de1fcb10b151c2549109f20c2364a99231d150548c719a968c548ce9)
(br 141
(k 9 31 0x2a48a8f74c45a99928a61436818a7492228a2448a90a34c2147b8b34c43a57114554412231c9b99225c5386118a2dc950c91d258834a822d41a4a38b70693dc698b916a2c4669520f70de53cb18a516e9893718e16e698eea48f10694f71a52dd4f0de29c748b4874aa65b4a4a8e28e3c5830f14dc3a4c74b45449780a2429521668a8e918e3254914a28ea29691e2948a083194328aa495f12228e9e97325e544d103dcb31e221c4b95f5f454c54cc52944dd3313712c6ed4301757d0962d4a095f65c529a6162294a71721974a4b70b33444dcc92bc21c22ca29151664c49e8b525e1dcb72fe10e53ca190e68cc19c72de09c1f97b3664bca282f1663197f0dea3845a6e31c18c9714e1662943706314e5cc57c8762c2cc7b8c928e29d3305494e144388951a225c638431d23c44c8910de22c5885b9663d8af89614a2547b9510724bc3888d1a22d4588ad0d6324378649762cc530f72662cc9b95e12d51c5494b2ca5bcba9a70af4bca49312be1dc598bb0b910e5b93734cbd)
(k 9 22 0x31c5683fa6250ca48714c44c4f73262926cc1a45e84ca921c5315fcb914958452498b0219ac185e8f715626ca893b5d428a5eace1eec293d0bd13226c5b8a495626650c3785d2762a21725e93b51c2657d16e948a4aae156648a4a6e5885a4116578a197a2869d9621695846388321c649454a46d04d95933260cb39331ee2c43697519a648790c2514951372764f4a4951326254919752ae2ad710cd0cd0c93dc9e8b109b162ce98f524255330c72ccba9712c24881f5510b6a893326e1f421cad3064b4b109b5243a8a4932192ab9891225d42924886d0e29e860d372a23c8a4943254122648633324a4a483c972989a22d21692e4bd89526647c55816d49184b11695144282548511647c9d8af2444cc1c4651dc5fca1a520692ac9b92d06916e514b90b14a4b30ab15750c459990b64cc2c655af627c4b42e48b1fc2cd291571641fcd30ee9882c52d18f5243b8bb1495c451c99a521224f8598ab162514af262b0855c911b32a69885ba7647c2152d18a639d22ea156255430ee29c8f93b15e2c247c0da4b9722bca29a60f734d710ab975564a185c9322bca29612764a4c491a2fe5d42487110a624b0aa226209f1f4488a727a1a65ca8e28eaf97124650c2e49993d14e2bcab89109550c254710ab92aa88698522c250d451550951e4990995c5590b10e29497a07227c598c72763dc9b9362462cc489471472e4d104c9621e4235290e23a4a185a5752ec2c4af10e21463989174286ac8990fe132588b09ee2a2918b92d4f1)))))
(br 164
(br 104
(k 9 26 0x4dc6542dcb126250caa9071661cd512d4c28d294a8d83590e23e638625a54f407a9c84aa7a194b191f2aa488b387955c4e40f49527a5949486532a3d4aaa961534e4b292914f4f4c192f2a2a2831abd91b34aa98670951392d46957305d3d4648bd2aaa8993043a72a18b0ac60a5a86438a1a5e296b1859a7a64d8903d31a4c85493d0bd2944a84a96a2cd4543c1362bc41c8da8a20e5aa725542a46510f272b089e8b72467a8b794b1624f4a095523ec08a290725251cb289c96a162c7961116554328f5282bd8da0a9a5ea2947404265590ceada5540e9c517a2e4229a509c8c72ce48c8f8212024a8490952654312632c2d8b310e27c8084ca1e31c918694b14e4a50328c7674578b926e7149494b34aca95205d654b998d15e2e4949a5544d884a89b0e64e49188734a2e4588f2246a28978793d421c948918da5456111b2de3d43f8a1a0e4a4809552d42d483a9a2f2aca5a0ab8ba4dc5cc5717a51d2f2b218e2f451cb725a4383f12e136194548d6145085510a91e45355506d5b50914721e4eca08c90af2dc1dc124691390e44f8790cf91b2dc992461366492a2c62548486d0fa2dc2ac991fc1a4a196a05d25418ea393e26c4c87915e48c4790e25a264b90a8a7a50cbd04a96e1ea2e8af0e6272a889919148c1a44b8990874e49d84595e2f54305d0ee5844b82e96e2549b2c515)
(br 99
(k 9 28 0x25a2525445150f23e244b952c3785ca8e50447d1520e20eac9832463344a93d0615443e86d3022645e8a51761e4539692528d9590fe4f44a9390a88c623666834a7227a565232441564296e21e46c544910912944a89ca4614ca91060a207a24650c8b2448da2a1813341cc91a2a5b4a5a820cd46c87a62648a389bac25649693b0a389f27643a7a5c446c9734a0fc2e8489552ca294968411e451c66aa22b24b4510832e2504a89932ae1cc668b923e4ec6b42429c418870fa4e49489b04588f0f21dccd12e1fc2889b0730c548c469321362e86f244314950a187929e4ec4d877244c906918a4f83496e2362ac3c97612248c4f8972aa2dc949252722348497218a8f81e9520ee212548b90d2b8866909504212a092512a50ca590f2f49685484da3648d313a414f46c4c8c958c4b48aaa61373a5472ae5444b4b1a3e2a23a54516364c04326d3750c52c59a52112b39590ac8d21dcb695110e47d0909ba9a2d44c9610d65dcb38668a92c22d5472de514a595731257ca8a7a2123984b4c520d01)
(br 94
(k 8 18 0x31a30ac25c4979722248786d454468a929655c918f524a254b10e92963d5310b10b634ca3898a1e41cd29155a44bc5852927a48c4a8515444ca2a61c8793d26e50c979312c20dc2886d12a6483248d86496e43d511d241cb88952b22954509491b2a48a9231a6514b508f18a2e420caf2861ee448f512541c528b51622cc699220a26141e4c529a4945b849a8a2941128d8a3a6e13239852a82308a893b0b34dc9294534c5cda515123c34c9b92314a1a51cc970a551c8d89e9370a546c3994d11a4557b244504a28b734a2949e9d228e244a09a50a55ec46892aa25c8604c52ca18c2dce911a0f2ec8bb15210a5c88f5b509)
(br 84
(br 141
(k 9 28 0x16328621257c9e92919a122a894512e2a25b94354c2248b1690da122929452cc1f4488c0a8a0de6683fb522523694f5ec0f44896a0f73244f57b0da4e459824d072543b92d2523a411aa394b12e29ca793710e1b5090913342ed4511227a2243b99634a58863d252d48f023496a024c465961122504348c61f4578a292d14c2dca39a6252978cd2720c62dc32d470de5882884a962748748cd0da2243e84510a51465a462484a5013142cc3a48387d1122d42d459a025587710e1665890f1451241369ba6219a5a49790f28a21cc90e90b521c58d0726234ea78970922de578790ee43d5316e16d4b5292943487f40448923131504cc88d28643c368b4885324405450c21445a8c0b1205d14a809694b441cb9aa20de07a748910da6045b89899a5445a9622824c45b8b49922623c92f24650c5155125a2d4514529514049910128a5ecb194120e604a593d2a2948c499d1221849194114a2c48915f0a54bc3c8cd0516049190f2a28485153d30a1e49192d2524bca783794a224588809952d4a08c558454454ca896250ca38e928a2a294909494651090994dc97880b3a122c48a989250c92824c4c9227481f5010f74bd510911d29c8848a2212a08b28cd1075a43a49116a5449296214f25e58897a0225e669554c454d290951221749287d14f32c6289789650cc90b720e2f62dd4f34a5b45a92d2024c44b8a7a6e52c51d5f09304b25c5ba5e28a9485ba8652819b2dd7324c52d430c941c48c4988f3264a4a19762a650da315f2965ccc79a721e68c24d4762c0c6348f643853d530892dc5385bd532964dc49a0e25e54da3286578761ee48ca392925a0b6a888d0da5142947b88d2a2b08cd2123a448854531214b9)
(k 8 26 0x9c85591f2462463dc4f4a5a0e5d852a5e28223d4719a0f725ebd897aa2122b69662dc194544b0a4a4bc51ca50a52dc6996d151604a08c228e5153718a848468920ee588b510916296896b1225e5ec52c54dcb4dc54d3b12d5cc3154512f2e626435a5e5fc5995123e554d0a8a4b4698c52ae176478499474dd0905287f4bca0a8663d010318ca28e0c64bc499565eca58d2a8a80896a8223c588b0a861569c92e19a52c5452f1093dcb08a525a50c268853123a4ac866a8216a349720f72965f5374c43a40b54c4612aa2448488911a5c96505d544097294e92c6124ac9a1272544b0a8a35258a1e10f10a0ec6296529660caa9232864e53711e2722543dc3d282294aaa0e21e544218af246a29921535449288f95f43c5294328a2a250cb08f74bcac84b52f2a65ecaf93b16263ca88b3172a59412624f529))
(k 9 24 0x2761471474dc9925255cc5161294a08b4a5a5144a8cd15301dc91314214cd11b2c496a5e52c478afa8214746c9694516e58446cbeabe34c1f9572b252d372522e69d91f4040849323c98a878294994e45cc7b86f16e4044e51505ba2a4c85290a2e6878f52529888a8cd624264b50410ca25a294ac8f726ca888f11a2640b64c9a626c4c8d248cc49592a231446a2a0c257898a3e49414a9890a2a2a28968a214a1ee6996a10a234cd08d13621457922262a0836891132848879ea5c89884989b334a08308913024a45b94125e46925141254335690a2136588a50308ab234d285ca4a2553904d8cd2454513108a9365884894a404a0ada1729682945b8ab2725157b34a1a44883f4242e48d89da1210a9683696e1e4991530992722bc529724b44a8f704b514a785711e1229b94b13d4241bc9ba36212a086688512a809a607e25e43c919612b229c16a8a0ec29d1b16e0caa381956129e5c41f94707a5644aa6e08d11b294910f214a2985112a2b8aa9724a433496a82115244b1314e9)))))
(br 169
(br 104
(br 168
(k 8 24 0x20e21e9c85cd6f4f44b858864a7a5cc9caae4a443d670af17aac84e50751c4ed2f05d4b425ea18c925a56501007a3aaea1549c9811525653d42459ca3a9625e9193313b1592dc9688d2ae2a4a599320e424072848c913243caca7a212a68bca5e0fa244a097927680a3e27a51d1b10918e5dcb393928e2d48a8a1a1e2ac43d1b2664a4918b38b134242454923252838ba992b08af8bba369893b4ecad0fed19392c66dc2b41d2f62521b8878879590cada93e08759cb916728a5049e9432fe61c9d8b967c5641cd3927a504a5ae621e1f85b8ae2becb839a622b2b784ed0f25abb8bb88d12232c49a360ca1268d8732fe5dc37887ace4549710f13b5dc9692f1528f8a295923e4e4988a5a5a5048d92331d13)
(br 182
(k 7 29 0x42430a5226e5897b236584c19572ea4f44f5094545c92f17a202554751552344540da5ba5a5e4a588d19426e3aa9a1371d55909b92f2465c509244528b090916f0a544c658af2c65ed292f2604ba93d2a41b4f50979714b44045c999584c095927a2f2ba96a162998951152be55d3114f504161454ba8552ae5945a8abaf29e90909dae2b384a975564a092913b404f1)
(k 9 29 0x425992361722e85c8f225eab88d91f1944bcbd11b5044bd3113d25e9c897a4611b2d4b11094dc4e48d9232de2e494a2a08604aa9e57877126de98f17946c9897311b2ec46cc71152d4bb94b0af16a9b824d7f29a8f85c8f2604455a344c43c17611d671cd1527a60cb294718e30e9b82a93743d391395c4aa94d1570b78da5788a92231ca38a950497855caf5141e5591134c4162a79412aa5c4bb99127a3c4ac92f4a42723992928e43d0709c92e2de8390f28e2729b95529a21e7892307f4f4ac88aa5267c9891622a0af4559f64c4549da0217a60cbf8a792625ca390f46c46c12e2dd13162322458bab261e49d88990e48d4f16751459cb99553065d45c9470f15852f097a0244ca3a6e272ab8b28b09ea879314b54309b25e42422c2a8af11a4bca592914a2d455d091e29b89ba8e48c9988992f46c8f894a0e33e0ad55c6389726c9991b2522f50f1412c25348d95915e2d44bd31252404ab89793d42465cab9472fe404aa93129e674a6ade0993c54b1592e44bc80a8a0b9454b103ca2a46d1310922a9c96e0b115e60c97a362528391f2ca272ab8ac93d0aa4a49b8ad2c2554a2a1227a27a9790e16a6a5132660bb47d0f2a57b07321255c45414aab90f2e29e96520e22a809551520f25a95a15a27a5792a22ac988793958c4054b0951574254504a95aa084ed094a41e4ab85b95e604f110f22c4a49b89520e48c4ed2f30e58c2444a981286584a09290734dcaf2962d4130af15a588a2a2615e998cc9134c431e949392464c4c38f125e4048483b8f12124058119660c2c50729631d1b09da524c427687933236454f10f1252a280de2dcaf454c89310fe4f4468a92964bc5a94514a2768390f4e40e69c93321e3c4949ea23644ccb1451e29188d92f13b21e41c91aae84878846a125e84a41fcaba728a9010a932c5550929615a5e9310a5584c91555f)))
(br 94
(br 132
(k 9 27 0x26e5140f2a88bb26e65c94848c610246289bb860c22b84394a5652f15129a5649190729e7b8979250f423e439152da25e7b94d09319134c649470b33148d84391e9e8b094568434c4995211f4942ed2f0f2a8846c8720e3dd230770f23dcb68a2a9e2a43d12f4dc9113711248c548978b4a9e5c91b23e31c1e8932dc2ea2362dc63951172b08c5184ac93d14c1693ddb32a2c08979221bc5c8d347caf96d20e5bc8a91b2ca2a2535230913dca789ba966cc5b9810914ec4dc8a925236b088aa5215a96ae212d514918d311f41caf93b2364dcb693d2c2a080c6a3e919b551496a825e49e9253a44bc2dd4711664c9697f252504a584c8e912228e22ca947c4f50f29a29e1726992e12e9d84584296e34ca691514b5fcd485225e1dd6712d246b084bc7b9a61f81f43b9a65ed3703483c96e42ada24629d5f19f29e2dcb98548d316e9e8970695b455053a7a19697a361454f4c79232825b4b094722a2e494965544f1)
(k 9 29 0x24421d7523658cab96f23e59c2453d296123514f75042b4792da22a3dc9291f27a122989b330ea8853cafa8a31cab91b26e2549293d2344547b9255a4b09925c4978898b90da50cba94728a47c9d9373725e4b89572b2548a39372ae5888a9134b42b298a660a2aa254838a2a0b65882dd2f26e5448f93b5a420cc70b1152545330612262142c4a88932e22651528a31d2d0712942fe8d8f72da2a2b094f0da2a23c83127a104c905c87b8a8a268a8891471ee54991674b88899624dc8f9331454b49ea8225e98a5228a3dcb89752ae4f4a58951522c50714112d14128a8d84931431571037ad2589570ab9528384b46d50c5b896a62234e91591bb5449b8732ea4b4314a889f2c48a83e992144a189143c14a4487510a27c4b8878f62547a8990722bc398b310624c698912d42b2a785996e514ce83c94316e4c8a197260cb385ba5a3dc4c5372be25a699692521262dcb4a762be2c269a6619153c24c9492328e5c52f25a14e999312a258434c5c8ea26274874a861761ee2ca7a10a2944a9150ea5a49146c4ec3a4aca7a1594f55115963c5149da3e1ea9985b8b31bc4cca515725ea389795146c4bd690b6a7a47d290b927a3d53743cf1))
(br 89
(br 84
(k 8 29 0x16f252a795927a544c09252e6085091294a0a363345c8af25215e91874a5e14a9687b1e24f45a87f11e53d1b2722ac96929116544669262a2ac9ee4ec2624a51b0f73c49d96e15146cc707895e53898a3e59cab896a6e2c25045887d0594a4638b72a23345c853d6d4b54712926e24446cab96526e788cd0f169c4a49ea3e2c61e46696a1729c88d9394b50f0d988f2fa55c9331e51cac8f70932bc43c472720ec918c719a2dcad0f7096aee09b4f5470cb57d1b2ce28e4b53728a31644d2f12f136b9898aae2ea31c5592925e2451f0d32a29da0212218e62853c9b93b24456ac20cad08b08948c2468b8ada0e20bc2c88507a3c8584979ee4a46291b28a47c928c71a42b4cd0e925e46c658f7276808918a3a6e47c9da820a62aa2949b9d21a43f8f728a494f10c50b9214a292554509)
(br 184
(k 8 23 0x12a6685795a21e5887f07496e4046d0629d23dd09084931194559223c45a89c87ba5a4dc1e5090b21c49e8b519a062489130b14c418a9b812a7646cb69311a604a5b9d25285a89696e544948f70d346c0fcf526e244579722f642426c638910da4542c9d22025884b4a55b45a83dd73202514639293143a5312a2052254793c422ce9156544a28c71261c48a8c515a1b43e88099a3d4b70b9a1244c8f8b51222bc8d972d0846ccf9622bc4985894a2d4568cd0a78cd2a297a122123884557321e604ab9370af46c0c4cb0c72dc276529e274855d3b14f47cb90c515a2c45510f3d42c49c8b90913a5315f41967487b82aa6e404604e942447d311ea1629684dd0124a66874a661d28782c52d1d2948b51131d25c8a78bfa3e4dcf156457c62951049a9e5b88f98e212ab8f726e1323a4a895a1d28985b8e94c523)
(k 9 24 0x629010e94243c8849721622ac8f89315e2984257316a2dcab92d13d4052f2a23d42ac51c7f4a42c43d4912a23145a9321561ea3f8b515e14c928e91267887891b16928211a9c92945414e5b8b108a1444fa5a5142e4cd1ad24449823c6912256822a348b9665090b10de2342ad091220e44984995a3a84887f0f53c44985899a2b4978ba2da2b22b274a2a15a8482e9e24a4b29454042ac2ad1525a749c12d2114b28b0a523492f09b1568486514135a428f507716e11d3915509b2c4f11130b72b491abe0ca388488d35142c48d2641fcb51b43a41085c962504a293919a1e42b5090848de4e42c4b710a24c7a89f264514510d3244334489451725cc91abe1d22644f8933c45641cc6f1e24241bccd16d24c42a022724044e4f1196334498851fc4a44dc9c9e23a489837a0217234d090cb15e8d82b4e924d7b052a022122dc428af3a48a87a8852765c9a511557c4249793922a698748770f61544f89327a2bcf10fa132468788309722e64c8d31e41a49c8429726682d863a021548798a1fc451410aa5349c91b25a294568c519a0c56cc8d96924a57c949412ae74878a122764dc9e88d0795fcaba022124e45888096e57d2f07f2022024892f34c596142e49692f122214ab8931e23a45786914a4947a85890134d310a50d20d25d8c70692364887f15132c498ac8992264e4f515e2142022e8f515a1a4b519a136628348990f12c4290af1362dc428930af13648c968b73346584d98a7484c9392d213666863a621c44287495e3143f8019225445a8f51e495)))
(k 8 29 0x1929b89ba02334ac91324652c998989d23145a92a2e43694512326658ca2a824a44a46689126220274b321156145921448d711334e41728a9e21156150f0789012624dc4890a48c89941272154219072a4192489511392a2a088aa6221e998879e29d89d89d8832b4cf94f13b25c8d947424212808b8a824c45a874922252288529e216e4044502b5592dc6d02648496e44d411d2144489016141ec1ec8920e2b4a793132e294bd92309510921c809572ec9d9132a45c474929202494a790729a52c3a50f26662a3e08213212a5a82b4b72a41d4cd0b72d260cba8ba2ae3789b9d252d01129144404555431064cd4724656425480a2a1d22828a97214a1d25b8529522249c9232b20a25c98a22615252cb39612ae20c398b7a26809591722556d21e2e20a9335012768482a4316942a456513286584919315441725b90904da025494b2a278a5a25a30a788ab16a544b88899221549e8ac92a4c4f5))))
(br 104
(br 179
(br 120
(k 7 19 0x2be49849a6e51c544849662725dcb094d2be2555913727627659a962c61224dd0922a26cc199d14b534b095f18c116498431ac9ea7628a448633322944d8b92a24e4ac94b50c30e55c4257b514c495117a2e4658a896a2ac4052d0434ec9ca5e30650c9695527262c4d90627a26caf8a907aa86b09552ae1dca58a8a3e12a286aca6e23e5292909b4bd0f1391662a4528b719647c9d9932fe55c4996125e4b533)
(k 9 26 0x8a8af0969362ecad0712f425cb514525a594a912d0692d4458bb20c22c8a8b110626cc911310626ca508f96e8484984c89b5145687b1262642546d32426c6316a8a899ab22728792d14310ec789111a1e44ec4f49d936848898b525a808af89720241c489092ae3f864959212174c494d27241c4b54312947c3799b08763cabaa23984dc282548b70832947a8359134544913b42449a52b7850c4ca2a2dca88a095228a4494d25e126544b787522a25c5296d29e58c9d8830e61750916a1e41432bca929a63c3c9152da424a8a5a16ec490709792d544a185d14a5ecb68993128785a861112126a88c905a93e589451150bd4b46d11625a4c89694a1515844c9450e222c5998911f25a4dd0f15a54854a122a246a5232850c9525a28e1365887a941073264950731ac57c5b9730d64b4aa9a10d2b883fa5228e1ad6109541c8f83f8aba86a8a2a25a5483f8cba5a5450112d2663d5590b74bcab0c91392eea3889afa2dc94848a8a1142861064d8da12e458671132ae51c4e50f0c647ca095109c8da19c2f87317620c4921c4f8a09512442269c89bb0e3ca2a1224b44e47910683823e4dcab81e86d43c790624a4a08b73d55917d113194a909da265285483d5472b22bca293e2ac4b84194a454b5054ac62ccc19550fe4b4b689b2be55c5793721e0b72cd2f2761cd092e42262a43d8ab07b11659a3e4dcc988322a41c545771075b447c5451360c13689a7613d2cd5718f276398b691f2ae9985451f1572cd7b2be06926e29444d014b48390f27a564a8a8605cab22d4ab93b2e22443d9334e4be89725a4545b86f12d2cc235411332ac1752908d1a42d4a53d4c7))
(br 91
(k 8 23 0x14528a328328ee5d4d599d2aa2cc5ea361162460f22b8458ca3ea5a1d40f620caf0fe25c5693d2ae8a85495915a0ca498972d44b44594a2260ca8a9ea12d4a4988792f64389b05716684828a4cd2f12f46d7b16a4b447cb307e22c2a53d22a2a27a95605a92626cb1a362ea32846d1544c4f5611525545453b2de564968949552b287896a3e424abb1e27644c5992d12d2bc459591621363c9721751762ad430b653c5792d23e564978c797b40426c4a9262865c84d8ee14f515090930c64184191f27a918968b94cc584baa2a136599e213b5b45fd1f32e296bd896ade27647d15034a265144596353c419012be266ab887a862724552306b46c1dd0907713b50c5d8b796648cab9090fc3c4969412624a42c8b312e1a4468a522a7a84383a8b51e48d86b16cc7)
(k 9 22 0x12641c4cd2d16a5f47a85da1e32c0ea4ecaba723d4b290125208709325c912ae25e8490709156455cb10b92363c8acb42a889c8da15943c4dd3920e46c8a96a27255c5450748c21e5a887a8a528e210f3d48998e26e1167a95730e69c43c65b0621e438438f109f1624b8792362e4599374bc26e22c8791b30eaf89713363cc18ee1ea6389b90f126968584a1a726849694141c7f02a83caca9c9592122e458aea3a98509f2544246517d3d431a488b92ea52848a8a1ea2ca849755843d45591b17a51434a8616d2cc244ab1b44dca5a522724cd4120221e27a4f90114a2ccf123417b2ac3995e115174478ee0c64b8b90ac8ee6382e8aaab2b9965115172244899ea1375652d07308f2362ac57a6e264930c721e4ec5888f21c3c46394a4d8328d6a294f2824c49c9550aa23e9e8638de0aa438a284a15e3c81bd5563c266be96206524d130338972bc8388b0fe2fa3e87890e0de489a10b143c9983798e10e8992a13943c8d87925a2e48396a27246c979552be2369b977087a26969a1063a36809570b12d422c6589941c31c2e9e242426c3c49321ca506394f44c9b91b20e918918b30a54245792d17b24ca193311f44c294b9564a9)))
(k 8 20 0x226324528bd20e2149488f90712a3352d1133a42cd4713d2e21fc4392d20e4ed090c7a2655c9e9634cc2a25ec3c8952be9c90f03d0fe57c5ea120de7488aa8e2a29983f99231229489ae21920d25c8e950c511130b1a7625a514aca2641c514c928e4cc104f5156a090f5844245ece906744c55c7913b23e55d6318f5444e5072962ee17a5c5752961743c9514cc5447497143c4cc9518427cc514a2d45595f164369430672146488a90f23e4a84e46321e5488aa661d28981f8850f222c6289b0fe5c8495090f210643c9da7a52c998952865e8f524458ca695128220c8994f29650c14ac78ab28a69cd19b329660ca88e90b747c29e22c632862ac3f874906a38748de9689baae4f4afa0211f2a4544b18b508f95226cb317a878a38b32dc2345b9061fc60d150a50b926c4c8a71522665e87f2ee60c5b94f25a4dcaba860a522d3b15625a1528f965404f1)))))))))
(br 148
(br 122
(br 132
(br 105
(k 9 28 0x508da14d5ec112508835144782d895b1a3c8bd8872ecbd0ad18c2645096125a5c84384bcbd0870da4b89b4ac2b49310a1445145d05ea5616c2e8512e58509915a10e4f4a5857a0e958bdb5a6649c9551dc132214b325a21c498a716e19c29c7309925c8104c4a115e958a71662b4cc82f4f10e6b38568f10e44985090228a9d93e0c2584409510a24c4388f1166b885994a14a1254ac2d64b8a51e21ec4988f0e67b96731a56c2ed072c22569d94d2f43dcb323eb4812c21d254ac5c84d92b4bc7f1931266ac9696f33662cc783fa9e27ab195b0a9a8aa5824d075a4bb8959474ec63d7b09597a4f852d2b47c8b22630a29e978b5b3a64c3f93b0574ad4526e2d6a0895b0a604ad0ad1c4514bb18523e44db12b616d2f5072d252c11256ae2049296ce84088926e2e4128612b57d0a7a8a22c3c9530f624cbb9792264ec8f9372ce56c5794b2d2c485d97158415a40a5a31252850a7a11f2042e51320e27c578b355521)
(br 91
(k 8 29 0x56a2663921154810831b47f141144358890c212c4d88707a1f42e8bd17657c54ca693b1564f49c84f12e26c359472820dab392b13d57c4398e508408b318e5281643687d0ce12c9887b28e16640969176174a12be428af1230b331c5d8296508812de4dc3e8bb1fcbb93b0f61b55312e29c5788515c106106a998e2ac3187b24624c578bb10a294b88e214a24c8b04d827a5e508870c648c388bb2e2294458204b344c9d12108b0814944283097a958ad12131c2b51308b0aa54d39090a82494a68a717a5283d85290696972050a7a4ec5298e788978429232a69582cd9d51c5e858c5d10a2d258cbf94a24cb885997a5542acb962420c97ac2106a682347f0ce1749185597225c498af4e444c9083488d1743e80ec831243c49b10e22c388af10a5d9a207b9392cd2b1062f4568af0fe25c99)
(k 9 27 0x1cc899532e44989d0b394a31c458ab15f4841a49325e1722ed131fc544cb14e0e62e4b31322bc5e8514569262742753922a4ac638791b26044c8b92c60e9a6e29d7f15341c8a8c72ee63ca69632724f429aa998f44c54d6715351c4852f15929e1ac9c9634ad6f05ca0e3dca394d07ba5659d632b22464991305daee6392f19c22c2cc8987d04120c812fa6445783e9761665685387d13a2bc568724844843e8d10552e4428ba08344c670f70ce3798f13913e2143c85993a2b4838af1b2498a98b315e24c24d2114418e568bd2c6644d89250f228a4496522a534788d12725c5595444845d8a51266643645588992f514908853444c8908832bc284578da1a2a38a70932b43d82bc509765e85590224263abe468a982d86b14f2b44088514a29ca3820d2321c4853b0ad14a1b86893a25c5b45995e2da2b4d906b0bd24ca3abe12653c5e8872762bc4b8da2be20cc70b315f4f5632353f0b325e274258f10ba57c4199914a1ee21cd108728a5d84fad22bc21c9e98e29654c6d15327a14a56a421764982e452a42204598c744c3dc9e94b25e44c908d22644dc5fd2b25e2649f8d11535ac3dd63056ab251c968812aa534b08932cc57c6392f44d6d14a2ac469711021324f895a8e4e49085295a5343dd312c261caa96657c539531632429b8830aca56204c710e1764844c926172344418b396631c4ca2617231d075ec9b)))
(br 131
(br 144
(k 9 25 0x34c4d8ab196408bd2aa2565d8699e2364638d11622a6318958a613754cb78d10ce399390664c395554c578f73164ac9c92d2fa6acb5a6e4f8544499772c24e49a98754ca796b20c29e5e95b15954c688b113e26cb78a9a6ebd8604931a231c9c96f256126a9869906514c3abe2da0ad31d711561b48a8b50832f4788b11a6162458d104995914ab09350d957c2e8fe1e4a896f28a17ac685291a0ba249356241743dd9b67427ccd90a16266c4289314a18d6248d15167c4b5611a6bb8a895a5d82ac9f0b163427cbb0a7b364583c8c615a368c70b134442b8a25a0e2b8a823262ce68d9b18e1e4528acaf62dac793d2de0fe968d3083116585871a46242d45e86f1622ac3196f0da31cad27a5849aaa616215a5a8d9204294b083c95a174638d317a22415a5890210a78aaa1491955543f9455bcb48b78835ac5bd5f4ac3647b8b93661422e4449812de504aa95e11a688528b954c2acc70b91425684f96a9ca8619d19d2bd6d056b1aa18a1a5a3dc16abbaa22ee2a656a6a2de958bda722a6d385c8af0bb294294c72a22d44d4469620e22fe2a97a13e2bc968f70ee25a639511625685c92b1622d48163c3dca89351fc15a5e84097269a6616a11a0f2c489c8791556d05557c5386b10217a5683f91215eaa8538a516a6c8172b0a862b4b10b114a234568d912454cb78bb0be53ca105d97a2be4f9872564e42ec9cada9e8528a117a57c6588116215a5d858ae255455461061345350aaa6a17f4d54f4b523)
(k 8 22 0x9c87108514a78813eb3a2a11a5e89d2924ecd5868aa24d4344b38bb14a2d49a9393c4871234b44d44d4b94cc256aca3e27245525050c2488d2922044f84ac9f0e63face24a298a196a256c8a2a48c49468a661254cc969712865ecaa8794d44d4ad046a2a5e878a3e588aa8af17658c558a515a54450c2d43f96915e2f45285b3449f03da2a32c3988a9763c4b11b21531762b5432a29c88a88a834523102a2a562b46c8b12a246827d4326c18d2d266266928a99424e44d87914a274999e2554a38811965443f8ad2d22c53509b14a4cc568b52a64d4499a67b83642749f23e2f4a4a56294b094125a4d458a7a27a494c7))
(br 137
(k 9 32 0x15b4b44e850515266598b506b1661fc4989b2fe214469ee2dc4294128623c4b88712626c2c25996209b584730d31c425c49a6e568508b20aa15c671710cb0ae20c5986711a23d7f0732bc294588872ec5a88527c0ae4184908d2bc588b50ceb581cd9f0b32b42b4bb5552118d0498b11671365988712ebf8d30a112eb8856aaa908cb0ad4d42144e98d2dc25c8317a4089992d58c05753cb32ce21c2ed3712e2d53901a4830f225a99a9e11a4cc9f0794e4b386b136638468b326a2bc4b8810e624c5e89d1a655418e9089329a34cbb47c1b46396527a58caa9b10e2494a693910a25a3c89d2249783484b4c731257ca8a82174588a510230a428790f719413d3304f8ca9a89b8b31ec6985b8c71334dd150832f415125c469ab1ee4f84544693eb08590ce2945b8a88a516e234830c22825acd314313e1ec4543c8a116e5c5590e23dcb797a12327c2846d0ce5785041e86931e514a9a9e4b4c70f74e42c47b97608127cb303495a2ec8548431c13e3d8651764e429469484978d32d4b90f714109a976569152ce6649693716626cc70f625c2b49d16a2bc1212cc7f0b326c9794311a528639350a52345908f1ee58856cb3204d912d272204698b70b52cc428d92644b45144547f0b3214bb8c71672d431c9b27c5148d15318e5b85b8871269195b0969ee9a8468c74ec63c3dd3552c58cbb8bd29a28a454b494f2765856718e998a78b90da1b2468b54e454c1fd1525a31c5788d09d11a9c88a93661c9a8d94dc24d1f0b71725445a8b10d22f496a4211a22a0d6419451124d46c9892844f83896a11a428c4926312a693906f274bb02949d4e46c8b54bcd1)
(br 123
(k 8 21 0x2045ad3b0a116e5e9890b71962b4578934e45da4227454d4705797a7885eac617a27e4fa921392e49913b13726c3187f27219c5b9a20a1a6e5a85b09f1769087f16e588830a29762b49c93b16258c4594114951c558908d1143675550715c4928585212aa5ecc5890a72524b1a6e1632764f84388d1165e8d14fc22c7f48c494458b51631fcb68a12cc23462cb31212765b89b24a1622bd430b32642d45987f58c4946318f20c2b44f9a606d49456856a42514b28ad6045a87907a544908532c60fe4f84d956408d89892ca2424f8d213a264569620da24a54c8b2f4b917f16d2cc92897156624234af05917627cb10b326c4e84f96a7884684f9422dca88b29669c8ce89736222c6749f0b1274514991892c64ec9b1535c426cb318f1fc26d393452b)
(k 9 24 0x15a5842f4990b5095a8629cc8841ad62ecbd16e12b6145e9ad0bd13e50941322584b91261e251caf93925a91895b3213b59c499235c42b25c96152412b1765c88350cc721c2e4b30b325631c1e5233642c2349311323c53309f0b34cca189716e13f32221cac88b51c14c971515242b87709f29c5244096e95857ca893b27e2dc4d9665685454767c1c4469232665e9622d658c27d3f4dc28e9b9450d653c9f93b2d61364fcb08cb26e2dd4307364c5985da6624c0b34acb11474cc91b224e43388334416e4683888d0f65f43090231c5989188315a7145d90a0e44ac9f88a06928a5697a2a25544296b67434c6753f4cc30ea999b2eeb08a18568ab16e36e9d92310a62d4f1434cc2b55f15e0b71a4bb05d2a69c88515e598bb06250c498610da1ac918bd1162048d13f246b094219b4ac4196114e54c2e463a662ac2042044991ac389995e2cc50d230fe6c8a1b122a218e61d431434cc2e4d32462a65b8bd3125a81a49fa562343c9550b70a134c4697a7884ad4315a15e4b8771664cc27d6117648c2ecb72c4684b89532c211691885123284378b71535ac4cd2b0a134c50c5697a12e4982d49f3c450c569762862ec5a8851692b4498d32a2c48b694915a162aa84f88b0d25d8d98fe2d6959b2116116919331a61e4c48b54e5370b48e2544a495536219c498830712f44285d8bd0d219ca4ac21423693934521)))))
(br 132
(br 105
(br 134
(k 7 22 0x4ac6242a6b588d3dc2155912b674359512ce2f69c9254dc41c9c95e21ec78b390e0ae93931a1b490b02584a115e4549695b2aaa096510f534988628249392c2968bd0a153461caf13956c535650c515e20d5f2624951305094224ccd95b2b254cb884ab48b90da3145496f15b5749b85da5a2d24292529a2623150f1594e52f)
(br 144
(k 8 22 0x10209f21e2ecbd14e1525b9421525982e84b95a808348a92344b49b0a92bc398404ad25e20caf85114e1cc4394d0da124144af195452bc4988f0e6144c795911626c408549766143486514e2dc89015e8f907514a92022dc2348931e4f4c08e21e41022fa54856ad62cc458a112f2569d9555145154d09717a2843b12b1065b9853022aa9698f2e4b085093b09f4f4c283d2aa0c29694514d1162dcf70a11242e5b123e13d1e4579660b3102c294525a4ecaf8af0c644c4995a1612845691b0cc25a568ba2ba4b44688f13e548a68830f26d4a09912e21745693d2f44ec2b45995e15a8f8d297a1842a52d0a110e1e4812e2c494a1260f2468b903cac25548f83d25a5294515214ac485cb3a112234624bd2da1cc5c8ba404c5)
(k 9 28 0x2ca0a510a4693b21e1e23485293219451cc522a3c88792f59c0f297ad223e4081b47952c9688a8b4a5a7b89d8af5140614bc509311e2214a594128e58c564a68f2b481107a2ca5657b27a28e24ab8ab60f12ec419710568bb1744ba3e58c8393b5142364490715a4f50f0b910a58c5d82d8d21cc4b850a1e314578108da10215e569520f24485c961494284f1574bd0a693d28e5e8870bd10ea794b2ca2c21472f5694ec4f4a9a3e1675742f5152aa4949eb1a27a3dc3dd07272a291615a4b41dc969ee3f83024686d10250a764f4b889713b264448ae9765b48a86d172234790469ee2085c94513c1fc3490a2962e83f98a2ce97829c4f44c9552945c8691e4cc97113b2d6214c790725e7b84f8c5175650f70a11024d8ee1722846b062b0a4043487710218a5386712e2dc5d90e051c40b02508992ccad0b593d25e25c53ad22be4bd7b04facaa28b90de2dc8395e2760f29796328e25c5650747c13610a5793728e9784090e0d6cf95515f4f49289eb020dac7851d454ec554790651374bd0f1613024ec5693d16610a5792518aac83b9ee5489e89d842aba4c4a89654bc594b91b34545a4ce8ad30a5b4988d222a4f4455656345943687a27667498a1e1e25049894b25e294878ad5c4674684a1087504c89712a66249896f2b262ccf84395134662cb799151c21d0f2c60d21dc5b95311658c1dc871727b840a3633aa5898a7a1314bc4c8771161ad1f1671ee9d857a0ea283688716925c3097115e43c528979122a5252f52b)))
(br 137
(br 134
(k 8 29 0x97865cf731232cb29b32de5746299359cbd94d17a31c2941047ba8253461d2f2dc648b90aa574a68a534a624aa8c50b65bd9311a282624a688518f2bd7b12d31c31cbd53c25a2da5ecaa8c917aa0a9e61d630504c7314b3ab62ce634bd8b29ee2dc639252a4124b28399254bcb78bd57c4e46596524a5355112f2b60feafa6225a25aa78c54840ee6149c961534658a931e604629552a24b50f0c0a9e4b4bd96f48c2f4d909904f8c9362c098917f2bd1512d2f44b4a51532be658455536542f55909f2821c42650119221e2bd391966285e9815445c5551512aa6c85295553537)
(br 144
(k 8 23 0x1953d36a214cc92d10626c5b99115a33a2a4a88a8a3e2dc53d2313d4ec1969dabea28344ad17226c5789718e0d21942942ea8a548a0aa22822942b86d0ba5b8a084095264856d415dd8517f1415acaf9a50a54ec9b8a0a7a4b4294809416244f59915f53439046aa22bc6489f24654cc78a518b2a447cb711f46c63d5f0af534cc92d5541722a55506494d13eaf99d514c48548d23d816f5acb3953544968bca3e43c5bcd4a7657d4526e1529e97a11b2b425abf89b30e5bc28296b122e88d2f26659d2a67556b30e5c54f2fa11a5ad232bea29370469b22a4afaaa14f674c2b4a07bb3a59ca9985202a295f1366049e879534555955b416d5acc2a9e224e2887a7a136c4854aaa4b4194c4941294c506527a4b45b84f2a26543d96d11a55561)
(br 104
(k 8 27 0x528bd11a14d2be2b2205671ec20c47c4987d2345797a31c2f4a9af617ae285eb322a64bcd913b2954515129a29ac29312fa174bc9611943220e21366483d91ab38bd18e1265b8c8b12a29612021452dd310af4f411aa29524e44f58f065294c2aca1762cc8f93719631c4b8b709312e2744695a2845782dea291a25cbd0851b2274638af27224c5994a10a2bc9b02504b8ca215af15e6b4ac9512a42dc6250f10f544548af2024e47b57419423ea295a1eca899d0b72f4515392c21757109305797a52a5a17a204648cb2be544468c494d2a24f43699930a31c9698d2c2b297b12d5c44b55d036aca31c568bd32a614659b92f65752327246c43c2321e0f5672026348d8b38e25fc2e96112f5349c95b246694ac9772624b4ca9716749b842b5617b4f4ae93963d6d19d2ee154318b903d27c26c7112e1024e8a99230b74dc5453b5ac2b4408fe0d2c489bac246c2dd390972f515)
(k 9 25 0x9b8928b30d22a210a1c50f0bd6353754c5ec8712567c13d43d772c25b4a794126e6355f0ae19c1a45e9ee0cb43c97029e4399725a4e44190161c4faa65ec7b89b5144b47b8fe0a1059a1e2aab695211f302598a95446248754c9d8a2abe10abdace1421025443baa22b4af961312b397754caa83b93a26c528369452a42cd0f06121c2f67b8fe19c17abd9554dc4b91a13659c8f93b2ee494c78a55a42cc224a12aa4e43f827c38aa654867192404c514504c8ae204851522bc2847b08325c2b4508da0b920d6709718c1ec6b0a90dc12e2a48115e2246288d0f22149308d10121e20c8117a2e46289913b21e5948a8c51324e85e94a59825a144429010f6a987d10e2bc2986b18a5089912e3244489213a4d96e04da6e5b45e8a510ea995f36458cc98b68628a29890a22a8a51455052d1416049291554c28454b4a2821025acb08b73562a6b195b29a2952d07348c92b2e54427aa99b204da826c8a918a534b293d26248d7b14f14f36462a360a2a1ea99415c41422952d24654454c9697d2c26149e9411b22a4acb02535370598bb15a2e4552825945444513248c2cca916d5ac5284198a8f80a12dc832a22824689e9662e454a3e4dc20d8113726c514d915918a8a8629414b4314a55745bc1843696e1e4504730d616e3183c98a4c49b8a914a5e84549b4ecc7))))
(br 145
(k 8 19 0x3687f17b314314c70812ca4555d17b14a4f94d161102aa8529b216e3648504586297a2ec5698e2bc428ce95f2a626438a8a18a368a89b214a4347f1510961fc208429e254831d5316e5342a45514a2f48121c2345ed652a62a4d10ad16f0b915e9b9a532a61c8516e2f4a097a54c249710e2584c495f106628afb0215d6045e96118a63ca50b72d6504afa760c532aa0a5a17a17a628cb14f504a88d925a2ecb88ad4fc554bd9952a24fc5849f94aa689698d2e2324b68cea5631c5b862862a5a1c4a69532ba23429aa988d2dc6c97153caf93b5152114127e1a227ea8a8a4ec9b94713b57c4ac6d16d068ac64ec22caf5bc929472dc5945b98f2764946356126e5e84693b31e9085949b9312c62bc52af6534c29252bec08ae8a093b48492952092a6e514a130e2caa98a515a2dcc78732be3f92d07f12b2aa256469372624944994d5441fd4114a344cc8bd364f7)
(br 89
(k 9 26 0x14d1550e62848d1364b46c846aa24ec235891a2085234ad0a20b4284bd053a5e4ec2a84729a1dc3f9532a20d25b82b89d91a11a1b22352f21447c3508d1946388fa8e2654513b15e5e95513c26c1fc931140cac684cab22f5650a913b2dd2504c98b17222c398af1261bc4689e3c4c522a294b18288428284b710a4ecb88f129457a561c44f4c505b94a1726290d0b95543f8ad2342dc9589598a1c8214b727a1b4468c52641425b8c50c53c45743915d3643152d0a5534690b0aca2bc1426384293b43d2b0da27ac6834a4211a19c451650a743c36a5e1fca92148543ca688784a4b454ca695128e4e8392d2554c68d918e1fc368552422b41689e887aca46ada14e2341a4c52760855658f18e256a38428acaca5b8348aa2781e24295236410a409720825084d8c50ae6346c86d0e24c8f6062a42ae9310a9434a68958a54f4c788789b24c1e2594775dc0eeb28c55b42946ca8e15c2055114e32854cf111a114328af10f3145d98d0da2569089f1b22845697a15a2ca508d9454790364b28ab5ec2dd8f17b51d2b09b48463cb5a7e13ed1953086ad61364844ac3f8731066c8cb204498b75441fc969212a40f126d7b31e484a98cb25a2bc418570a99065b94a5dc14a594b70369b22dc9689593a2ecd09361cc0f62fa95941594369210c9a564349b9b21cc569022ca54854a4a16b26c4195e15265a5e14225ea28d90ca0d92148a89d12651ca29322a43649b8725556d0932f412b5445baca4944ac458550e63443cb1a264568b2ada51c4acc09252f4578c0a6e2a4494b29ab33a6c4a28730733447f05eac6c7921234f7)
(br 177
(k 9 25 0x970c0a7a5a46c94a2dc1e45948f8d916d5153d31c31c4acc96b541256364b69511922dc4295f276cf85b879234404810a54344f53f02ea7a6884955918a3d84d95927e47c529cd31657cad13d32c5c831547192294ac8812e2234a88b72f4194a28a52ac0fe958d907f5842148aa6e51c9f90729a7b829695a1e32c968a98a6ab25dd1f2b60a5912574b69891965ec96a3eb38afa7209c90e494c714a22c4f91551c4b4b29a210e869410aca5631c5e88f91a8385146c99119666c4f96521cafa9e031d1f314a590e2b2af96d4fc54c31d1f0b714518a63a8e18ebb8124c757c2f4a38c71923642f8bb1964b49c90729e47c5591612b18aa994129447c4ac638d29f89596b3453d02e55116e959ee4183453d2da172628f71965c436465a1a5ec13d294791a28786590e13e2ce9d96d4fc4f4408d10c75651f2361e22345697a398a68bd10d1674949c931282454aa88512b14c2490e11a59caa96d3641b29b95f0c553c9891b61c38a6c51f2724fca791b2565acaf98928227d450b91fc2ee439252aab2851cb68c51674fcb588faa643a5a27e21c8f8a91a246ccb12b26253c2e9252aa61c47ca396b2ee53cafa8a1fc344cb25a2566c937087aba3c8b4a7ea58ab12b1521a22ca9584b1a4558af94a10e6387f141364968cb02146914a5b95f24a41d5d1450fe234558d918e3445f0e61a224a41d6518e4d826d2b0f12f46498a0d12f46c92d23eb386c9610f13145e94d4fc30a34498aa657ca6842a0e50421468838a56b29391415856d4f441c6584689d3645289716e2f42f4a93dc63)
(br 169
(br 123
(k 7 20 0x544c09211a22f45d8a291a9793931241cbd96b12b2b2a8aca11a256a8a2a0ca5289ba960fe6582995563c2a26c98151c2353f09e915234ac985242294aa9614ec968594d109e1912d241a56504224bd0a62d2c0955169454514a0a420c6c785e9154ecb715512618f5eca393b2141594b19622c5d857caaa422dcc492b294a9)
(br 67
(br 49
(k 8 21 0xe232452a3e2b44184288314a5b85dabe10ac085498a2a23985d842b3e27c8b04947b47d8f11b22ac385388793e3444f8c967cd98970c23447b11e18a418ad15f14f27cbb0e60fa1925491a5e8568bd1a217ab28a714a1764e45692510743ca90650a64845293929a4558114f3249312f25641c9f90d18e59c9b0931fc61ccb90f12f3143997f11629a8f94b27e968d9820d212f60bacf931056a1e9ea3e2360d290b1e0c54853f0a3ad2ac8a2a9611629a87a5a15f24a5649697ac3aee23e2ec234b914a19427c7f21a29c5e9b20e21fccb)
(k 9 27 0xad1650f25e95f2f62745d8ac95e1545ad2d30e56c0aa5b92510f3144e85b976978455651651e262aa215e1a47103895e9f85792f23483816d4727e5b4d919609714a324b72ca41c5c8a71321b44e8af08a5544bcbf86d13a628a5a4a24232a3e174b70852b4658a28ee4e4b2889132294929150ca0668385e844a42628594a91c446c909363644bc7f04328e0ee9fa1a0a910d4b52f29625e9080daee41c8fa1e12d4bc408bd34418a5293f0a91e222c278610aa53c428cb0fa434328830ee23cbd1a20ee4085493622822ca913220c5090d19621a5b8c512f4e44e49ea1e1b29291510f41c6924c41c5650f22a494809552724fca5a7621e08d5b492a3e2da6884ed2157cbd8af95161c4ed0721a13e1c43150d4bc2351b0d113e32c7f10f1e2344bd1cc28a16e5e90d1875ec958cb4bc5a5ad0514bd25a9790d2f6c8865c62a5e9f8469b217abb8a292b4ec5a5070c925e25e5b90743c404c714519129e5dd1f0c54ec8695513b584a0852a9a2564ec9b04f98a9f8a8a0e908628bd1362351b05718a18ab292d1963f820cbd1a2434958cb0fe4845358157c18e508ad06294222cbd09f2242426299229eaf85e8ca2b2468958fe11a6c82b47f34460465a029e83d862a4226c2dc5111a1f4b90a516e4bc4d88797231c57849822b425688d1210c222cbd08b27c1fc484b71ec4f4429252724bcc907b1f424c434c524a1ed592a453))
(br 60
(k 8 21 0x9fa02958d926267c4dd6113f454404c71155b44dd2d0a518a5ecb6a1a2ca3155b0812963c480931554a68b294b26e41c4991b1962a47f09698a4345552b312544af96d2cac882989696522a4c49b1074ec5794f61c28eb69510ac98a9c93b29a57d671b318e56c604830be2a49691f19653c57842a7e27c29c9f9af61c9d82d92628e4acc68d90c623443c852625ea7a0854fc868a50c73145c8bd1cc25a2ca29d692728687b1691525e83f96916e2a436855634594b08bd43c434cb10f31a26c2f4a54ec594b690d4ac14a5ea3e10a294959b29789e93b2364bc26e4bcb890127e43c9d98ab089e9b2256c689eb722c2868978c56c463d5518f2b42b51f08798a968256418caa1e5297110227a5d8388ca5444688515f364b68ad624294468b915a284a88bd53521)
(k 9 32 0x4f44096b47c715913325c45453b01fd6d7152d19263cc09692b208f91aa2a022b2544b69692e232416845694215ad0856540e227cdc96b514968731a2364ca881202c488791b58425d0d10111aa684092d11aaa85e80e68fa365fcad3024ec96849b1263c4b54d0e25645b96105b9522ec1b2498b72bc4e8730e21524d87f09faca8689b8a94ac4ac5e97b1141453649b23ea3896a429789f92b0a74846146c98132437865aaa2aabb8a5b1e41c1ccc709b51c484b70732aa2dd3d15428456415d585212ce67ca28a7324af0c92e429c6918e10d4bcb7090ac21924292531231c879012721a45f28e6289e18a4fc4fc85101564a38ad0a75145b89f2561529d9324545282d242a5a1121ec4b4324852dcbd14557c4b47f0e614a4d88d0e2152568788ca4e45a4b794b0da1c45589f21e1fc47c5147b2a45149b27257d2b1651e24054d04d8929f85b92b17a43c4b53734425cb39962da6c89ba7616b5141454045310a24ca91b20b715ea28da10a78863aaa152528528b20a5284bd11f23626caf9ad2aa1649d94d4c42142950f28e4ac4ad5518e68a7a14d4f4af852ccd99111a1cd1f18956c6596f2d659c9e94d2be2be9da8a5a41ed5512f4346242dd454b42845b90f18e16e2a97b2aa63480a3e1525e873172a29371925bcac96927e28aa698f12d29a56438b4a364ca9815b52106ca5e23e2ca2ce4ad1f4bcaf93f0b74c4c397728e31cad9071964ed452b24e486aa21e215217a9e92115e27a65897b0a1b54510f4344858f08da7a214649852024bcb89592d2265c504ca7ac08c087b0fe404a897128a9c84bd3d2029d823521554c517116e25e2d98d17643c9c824aa246c20d4b11632c3f84089e95263439a3e364c78f107331c86a4a4545d))))
(k 8 23 0xc68a103b91a274a58a726e25c458f708d1b42029e8ada5e28a928f729654a7e12f5155112f1e2cf8a88bd15a6c9552e297acea295927a58421c5e89f21425d85167554839370bd174528f70711b421c64936454d10ad13b454aa899156274549012dc1c45089d1324043c859d3f0f25649e952554c50b70651c4b8899137454928a50723156909b16e2346295115913f2b2b294d2c22948a9512aabd9074344b41e2ae854902184bd43c26c5149697610e4b4b08ad2a4508af94a2c22a89714e27e5588788d2763449e90713e2944297a17a658234a510121c3998a1363d8569b306e19c438f726e184a08852ec9d96114e4343d95222420e549421b42a85291a3485046d10a5544b88b2dd21)))))))
(br 137
(br 116
(k 9 28 0x8f91511f13e5c85ba7611a6489d98a0814eca52aa14a65a4222ab28b10234648f29081d8d20f442834d81514ac92525e57890aa20438b913626a328cb18a2142dc552042047715e908b122a2652d0a121e6c85c8b714a32cb28d91623189d13328a0af4d4d92de2747b0f2214c68b11a65ec9d8c511557c4689da662a636809d875744eace0da8797709b28a1c44f8591064041b93910a15c6297b1a426c53c7317248c7f2b621e4d45296e0bb1dcbd91b1b24e52f1150c52749687f0a51326c9334dc14a284a999d28224ca695b2aa1b48d17614a4287f11b2e42052d2a20f2284cb1551764e4878712a26c8528b39b21c4204a114f3dc9b0a5314294b7484b306994a2b4648630ee5445b84f98a4484f8968598c94844090a16412e4490610a878a8ac212e568770ad21e5b8428ad14223c4f8a52c25d818a9694b2ce27c1e8d5ae24ccad93b554979852ca242878a10fa4c4790b706d194398792ca21416ea28e230824c628b95548d12d05794a498418ad25cac87d30a28a999634d418457c831665c43e88f062204589631321ec3889a8932ec2650f364bd0a2aa64944289f1455b48d977262544468349654cc2662dc9b31413e54dcd36e1422045ba2a0fec78791b22b24c8968b628a3188a96615aaa81549b1cc4295111a1366484d971266b284d98aa784852d0a11e411a568b93649c8c918a9a8c389d0de1ac4388f1420f4258b70b21dc908672864d4b393907309b154a195a32444a761761065697a1665445b8c54dc2dc9a8bb11a594928851323141a49d47cc7)
(br 128
(br 144
(k 9 25 0x13d0bb34c5995b0f76059b25a47c345875149b8c709db36c784b98a2dc5155319b1764dcc79bf192314810a90c2112348816b418a1a45b44d881235852fa1744498162460577064861c9b95f35a4689b2a4388d112e5781552d2042bd454d426c57c4d4af1a62cc6594d1543482d2c40da578c50af235550652d420c3d823ca92345d82ecc91450ae27c810f611a689955b408c5684d89e234418890a92846902b46d204578a110acc815e9a9526984d8d355415a2a96213e13c6389321e614b388d15e1025b98a23e102968a11261fc658510ba21434d4515e604b5145040a6a588390920e26286f0c228a428498a228a2e85d9922bc5b8d10b5224204410852342146921a3290e08a1364284705a2cc3d9550ca15a2a8a798a2766482344d9925784291208d2146904690a324d1040ada324639551a6308162969026ac8f98111e2bcb51cc15e968658c910251457d430853369d9772a608553caa9610c23dc1044fb6e2bc62a5a0ee2d44ec7918e8f8428a2abe684578c50694e4a95b4534b10cb0cb2a48f91b28a0f49683ba9a16d54c6118f6642c4ad194a5)
(k 9 25 0x1630d151459447cb314a1a154cbb0e61ec2ecd108724c4f58f46c5dccb14525eb393b08f15d31c7915e27c2ba1321765b89b11a574ac9951651362057b34a14d5158514a688a9a3616cc7981214f71a61022c434d4534e624a196115e9a87b90f0a53449e83ea6a6acc78b107b90231c68858a3eae850cf718a9d887b020d13dcaf2d45750d059ca953c5b854a5e5a454d0f12f302a293713547c5153b0a90452cc7b84c9a24dca0aca14214a3c98e1661665491b09b31cc50589a21325490d25e54c5984c98e46cb509f0872644b8890a115e549370d269a7218e1524d8de3dc658970fe4c8b7106154328b50ae087aa6638da02954f31c1d89354c379710ca6284c8c51261321ec328c52dd6705049b31c9b8f725e59c9f04f224315a517730e59c348b39524dcb884f50c5781d824da70de16a658bb16e2bca91371fce084d899106638638b08da2dc3d8ad1542dc528ae10f54c8f84f0f626cb34d40fa5a8691362941950f0ae2bca098d2d25885d8658b31762244b8932a429424c992e25b84c8b316e2bc9b1616942bc684c74d4194b10a50da5a83f8369360ae5b9352042da4293929a4d55d3442ee4f9371662c68786134c28420c8514326a5a8af10f16a4c80e4a526c25c408ba16a69826c793142954130210a3142bca11a42bc5a9410aa4e49a9a216a2944c8c216a2646d04097631c1b4b50d221421cc53025741b45506d2bca94352d))
(br 143
(k 0 0 0x0)
(br 134
(br 135
(k 8 28 0x2c2bb85731e4bd33172534908c91a25acac8979611a2545390b493916a2f49734e574b78dbb1e17c2b89a97626a3b95f2f60a6bb96325e535530b71b23245c9592aa25a9c96b19c16e9a97f2de5b4628d32f6594a88b310a2f4af95b2c65dd870bb4545a8691925ed6718a594bc8a516e664698bfada30ebb885139494af83fac611aae8a9ab62a6aa8c0a9a2a25e90e17f29abb8692c2638a88d14c4554bb92f2ba3244e9652c62846886c850a5a25a6892117a25a4483458759418a4d8b358d532620d130aa988512d2644e59b33a1dc4d89f544a6a6e1964b45e98131e4d4b195f2ca54597)
(br 123
(k 8 22 0x1555045a96526a36496939584ae97113e554484aa8cb25aa095116327226a8a8a8a82272b88a0abe1a5671155dc2e25d97a1924856d54c192b086964c4558b06c92d0b25949aa9e26c5aad62a2b78aa939534928b795f4c454c32caa8c3a2a9082e899192368bb8d22c65a8a996916a72cd189b0c66adb30c95ac3f8649b22d6584aa89b15553d3909f2c65c449abea1816a2e55f1425c4bb8bd25a4f8a19b253c64829b663369c83f92d55533050899454aa9651922a44e8a516a38a9985aa9a192d58c0a7213e3444c9331514e52d13536537)
(k 9 26 0x3b93e2d4ae92529a3643255315126a2dd5515534ccb833264acea196f2c616e43854c8316619cb09672425758719314c5b88d2c22bc2e452a821fc4b5872b65d95f19714318ec795f58c30ebbaa20e613eb1ad61532ecd91872fa58cc48992a22423f96755458c63c55454cbb61ca88a89815dd2d2f69a8388a185caaa90ae21b2484b59632b62a44e961163504c92ba0b2b36324d48632fe6341e9435dc1662b88d0c66383baaa16e3d9630d215b1a62e42eaee264cf93e2e218ec7ace14a5f4974cc19d28521192594b19351323454d05ed532fa544d90d92a44b4b91662dc6285b4be9635acc698526a2c2484c48b561c96b02141344a504192e6382342a4165212b2578439262a8991530ee1f86325a2cc6245a88d34433e54ca095e648235350994549985716a5ec599b22c6cb83493315250c4e8b927c364c70b51523641a45c89f2955d63d3953c1415acb79430e62bcc3a9e16320c8712630230ea197616ebf8b199265c9295d29a4c5231152de31c5a89d1a62a44544696f2b24d45e97630eb28a50a98ba96853d6f1a6b582491558c15e908a18c54b41084d87a2fe6746912d1645c8d92141fc4f9715545a499093242294b58c71522623c89d324604c381a4a111ab58cb0593645d86caaa2943259d4e45c450c6755f5fca88b517d214544bb2aa4e5331b30d14e54d4dc2a49c8c51062e45a8d330e2821022846295214a68868ae2968549392daaa899939364364365393244cc364bb2f52f)))
(br 104
(k 9 22 0x13b266b389996e28463d630c946c4e8578ae2664ed771512ee4f8b28b396550ca88ce1b232421cb705b90e4d4810992723e86588118c3644b43eb1a4d8b88b70fa30e4396213e13226da71a40a11a4830831c44b85090215e324850b11f42c49d09d514550851322845897716a584348bb0710d24f97a0332dc4b8871452ca2f4b193913a2641da86242a8842af657421c5b9620d9515352e54f0569b218d6dd2d23620c9c89926632c378fe0c90b927cc716a0ee578bd0bd25c25cb10d6b78a78b49530456345aa5a48c9894509f12626d3b1411714ed5f0bf85d1329690616eb182653b1426485d8c909b2845c85b0ba28614cb10b11fc1bc3f9322be50d7b13b2d458cb88d22be50d2315f2ced3aca0d22ec6486332c4d42b4711320fa5b8b92e21a4bd3dc58b0e1264e86f08515ed98a109b2640e649ae210a4b8770f615a30e968b71fc4b5a707b64c25ca98772e21ed6302b95a1a46595f2ba4b43d8a7a76b5826d2d16512336440858a6a5442b9952b49083f9961ed6105c97d1fd390b09026249d8851722f44b8991f42741a4af1ee5442a93b192a084cd2d0d22e44d93b3564fa6e13b0735ad510fe63cbd9632ce2da2c41069aaca26e4e4b0aa231ebd98904ca6a6c8c3a7626a5eaa62a6af8bfa6619d0f)
(k 9 24 0x7913a4ec6989715a1cc4d8b90552622d8c515e12e999620550b91fc4d9652765889313236858b4e5145148d0a11624c44d97729e58cb884daf64cc59d0f26e648a28cb0879623b8570ce4ec9885a4b13dc4b8c5564564a296a03ea9e588812664ec8d98926218aa882c4d913a27c4289316a0ad2be5894231436499106a981a43147d2be3653714220c9996f15c09b2c49aa6e1b23993327629eb3aba2bc1361a53727626ac389a902564b90f751424c3e96e189264672cc16753d53143584479331454c4b88568b724c3248102d9725c42487926434c5789713258827cb92845444cc6d16e5147716a26e2345ad5d25a6c811e569725c4514c90b32ec1dca196127c2eca10398872b44c8af13e588bf8b74cc5aa6a2aa54c628b72664942995128a32420cb943cbd1410365612822742e9029684b4b917a1843b8ad2849897b33216b53cbb9232a6a8820d5309d1064cd673242a2b39531b29b89b8d614f0825c9370c925a568772761724d8d91cc2f46cae20ad4b4364bd11a2764e925574544468c516a274569662ee5049c97111e4d45c4c90a61ac3b8468e669c5ad9b13e13e5d841a862869193b19c324364bb46cc708315f27620c7916e25c57816f604a12cc8d10f3024289331e15e2b48706d15a3982bc50a76628284af32c1a4b5071142624cb84130e073584c89550d25689321e544a28852f450c4087f04b95a23c4d90614226c9b8408f61fc8793e0ad2f48510f2cc106a1857b1eaa85fc812ec3dd392e42b45c8bb17a2c49c8284f72724ecb598726e2dc3d82992626caf06532c2844d8ee648578508b9204cb8c917a0551662144790f0c65e95a18926d7707925c9c8598ce6c811ac38bb272a796712e26c9b93331d21))))))
(br 92
(br 116
(br 131
(k 8 22 0x4592b5154f2a228aaf83fada47c46a461e46288daca21e96890aba2a651535050d4f27c95a2a28a242459a64cc2ec648459a6143484d18c527c999475dc57c918d32664d496ab222a09b57c3688782646c8f87b15e458610f2b18878a2a864d53b0a293e29c4846311e1064697a23e2469d93a08350c9a9511352341fc8509f31410ca293a10a6483da9e22a67c8d94d25a4c8b18732b4454a289d0fe50c8d94f2fa266274ac94d27264850a6a29e2052126c2b453d3502d902a289d2c62148f9512ecc7)
(k 9 26 0x4844cc48cc909b16627d4708712e9f863ad64e54f14914f4fcb19452662c29c8639365455915e29e2bc58aaa13e2423285326651c4e42cd470aa3243653f2a22c469858a665754f0d958caaa7628e28e9d89f4c4176a99631a64cc53cb3192484988a7ade0ca4ec234531f4c48a3a7250d3717f4ecbd87f0c24cca787b13b4858126a55454d452623264cca19352a65149197b52428a9db1226a156a99892bc2a64593713f31cd9098833902428bb2720f422cd90651e422c970d92f64e45b85126a184ae8692842155109718e468598c73125149d8af2464eaca13f13ab298f24228aa482991a0a69d8a295e2acc916515617b1b4a108b364cf9331924ecb1181276514a48d92ca2862049d8af1f49a88d17b2aca889d07f3149f4ac15e4aca4a7e4cc699232aa58c18e284c92c24ac6c8f757c50d6f25a4bc26cb31452f426d39059a56a38615455b4604a496503f8f7325450f7364c789d22a4b426cb30635ac3255124614a2f4364a49552669594327254c64a8e1361362ec3d897286d582a98a0f6a284d8b62464585d8811921ec59897132c78bd31d4f46c514a187f1b25444ecc717f4c44fd9711548cac84cc6c963454308ab2a24bc4e8c495325ea29412e2958bd26a9289592126a29ca9a3e2361024285926a48cbe92d27613a4f84095618e5b86c8b11b4484bb09b2bc5e8d323e568544b19394ac4ac564c729a554dd89f0a54848aa92256cb86288b4b45246511563c3144852b2f403d525451164e56d0bd2b43c831c8517a5c4cba621a64946286511a8f8ac84098e2b45e84b9632a69588d2426c8b188d16e34c256ac93914a52cad9532dac092d2e2574a88c5242b085244e4c726c8a89ba424b44b5450a8b6e4dd2b17a19427cad4ed0f))
(br 165
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 138
(br 123
(k 8 23 0xac90d1a69582da6e3445243f8d258c4ad1b15a594a1af61a63442d91b67c4dd2d15e29e54cbd0af0a097aa785eab250cb18455a43445954f2745dcb599d2a69f81165ea9e43454c408d31a20d2a19474ac2d2b2a6e0c2428b09391fc2f4ac87931a23492a92166564cfa5a3689c82dc4ac6d2a245ad21ac3449b12b27c34d631564fc429494ec014d3b4e48b50c4e4d30fe2145597f2c22ecaa89da92272276a194914941cb78ab4ac34c9da7e2cc4ed3748422c558bb1435844ecaf07f58c4e8651a29186052115d30a41c2b5210da5252b1216749894117d1232a695941344bb84295d19216e2a94953c29e95a36262a38578b311e2144b9070c91cc5689196e2926997a09b2d66e44fa56246a499d4fc0d359d2b09b34426c9f1532ac58d070d148d3b5142ca4088f13a264968af15a4ec286a28ab2a24b49d93e13e2bc51069344b5)
(br 152
(k 6 20 0x9596a1fc871b21b2568311661542b47921e27eb0817ab093f276524794cc55ab20e2ce856b12136155250ad46c68937)
(br 144
(k 8 21 0x2dc838bd14334caa8cdaa620e6c883a9221441c8b13961ca882352b1562f4a985330e9f84395f18e918999610bd6046c87f2b43650f0d31332bcc395126a18e9195508b32448c42a8219246a0e5bcbd88b1a62cc638b72825ac34a7215e61ca98d32a29b850833b7625ca89674fc54c1043f976314314b11a62dc64a922c22b44b93912336487072469584d88853661a6a98ad0c712e4fcd915631e1a4a489f2d65ea56a789184090e15348c69a9e59c544330958bb605070c390ea48c09234e448d4112b26a324a08bd27e27869aee2823590f5142d4399371565ac2bcad1b12cc4acd312b07953c8509b88d162a187b13e5ac9199204b8c70d21ecbc8b761c558d353ca28389a22cc91a7227299821d871a65dc325674fc322bfa1e15e6ac9995d27e544b696b5253b)
(k 9 22 0x25ac995d1b2524a3895af61a24ac9286f3124d4bb98158c3453b12b14f19f4ec6920e4b44f9021a610d870a2a56a88b09632869f82d54743c1a44c87913e1544686995a2ca9289284343cb8a4fc5988d214a108d1329c81fc348da2841ec850d914c27cb506914227e4f8a488d2cc5e8ad15e4e42f4712ee16641cbb85697a298f217a48c45932b082b52d276136508a22f607a5a8438a10fe2cc3890a2762a89da8aa8ab20731a69da822ac266a7a9e3654f11d073445095159cae8b3aaa494315492364dc0d910714cbd8c522c3fa864ccae9494ac46c9b9472669f82dd2d18c14c9588d15a4ccbd045a564949a93925a2b4999a60fe4ac5ba462c26441c421c4b8a64f81ccd92a648c30951292688b0b3e2ceb192d15a2565e98924a4085383496e5bc5592d0fe14e2c937176364b313304d9352ac348811b41b48d0692f44e43d1390d227c7908393ec38538b70b227cb32a228e25c4ad0736257492850a660f46043c92d5247f0b29ad4e432a95b625b4ae8aea4a54569069176524399870fe54c9983d05320e2f4318afa4a14e9992327c5988d3641fc5595aac8142598bd15a4b41fcd92760f55943cb1))))
(k 9 29 0x364364bc8b585ab1ea6895b027142d4692e227c16e5e8e22565a4a897131411a57a720aa64866ca69412ba142428a911a5dcd8b024bca50b51a6544c68a6976a48a08369924bc348bd1a63659d484484e289f33a1a2a39632726252d12b266071484af13a544b186145495e9c947040a426c82bd3355429a6297a28e4e4c49632d617a51d074b416e578a51214b45e8d92aa524615330d928e4ac6497127297896ac610aa88824fd67069a5eb284c88309094a6243888d0c2a564297729ac08c795351c234d91c5256aa8aa95e524364968671065049783b2e2b284ac672a6264399652f4294c93dc9a81e5430c94dcaa9650a748c2ec5090a26448d911121ac9289c96a5f4da99506a174559256045798d132574429654ac4b5b13420f21429c8e20792845e9230da2057113510a1a4188412e241caa9252721c4d90428832726c8a50a54b4368a88992924b4b52aa7b88392b0872724195b1394dc4dd9312b16a698a48d625a3984d96610244a1e0854b4c28af2ca53ca193f272978929511924fc2e8c52aa2944c8264a125a5a8408f2288968e2aaa48c9f99515e3625a93916d294214bd26a68820485042a864dce289f25e2cc3d9b254c2d4711a616a9c89c84690a5783648525e2e857581314314a699231e4bc9f9812f42f49c95d11a4bca50b5112315490c54b41c49c8bb21e29a64b3a90ab21022d4ac94926e2f44d85519225626c4c9892d65345e94a48c2852f07b4949a8c089b43d31)))))
(br 87
(br 152
(k 7 23 0x14546c2b4e916a20c1065143dcd6aa68a93f14e5652b0e952cbd14e4ac528d11425a45a9590a52b67893b2cc5647ba661773a4d30b149430e4ac7127e2566993334e256154b09ee4f85d8f72a42d4749334dc1523245a8b726a294958bb3dc8a8d312b4fd0d16f2561927ba7a10d14e9f92b15a3dca8955106574a59451662dc698e94bc1668d8930691326994d1e227c9793b26e294aa9354043c4bb90116e3445153517a8f923)
(br 157
(k 9 32 0x16a34c22c549524dc5591a52c568c50c51cc11a9ab0a224c689c85495aa28a290a2d429c4f8a92941a6b08ad4b44b410c54a8a1cc690c393eae8625671454bc9b89b13e5dc5a96614522c6053532450c9a89f16252cae87b34521073166b1a020b3827c8b0e64d43146d61cbb8e191a6dcd595d2961ec9fa4234c4ca0206516e3dc458d11922950116c5a89d24c52c74b262f45149ea46123544b38930f65b44d873364a99331370e90ee2d64fa421f45ac749232c41dcc90773444594518905353c87046a421aca286890e9c8a794914f26624c559452feb3b2216d1260d10ec238ad57d8732658c6593713655453c239624ac1ba861a62d6b38ab4fc4dc53ca9891ade13ea19452924e5212aa246c893f25634c998ae04393e3a4eb8472aa398bd25618721ca19e22cc55ab20ab25624c53d332c6b38ce07d1424f8bd2d65bc35877050a865acbf9b3312b393726658ca49550d32b41c4a19a226c50d2b25c2cc958ad29c26c2b4d10bd4ac6996e05397f0ee64a422f43384d5432fe1d2b193e2c69f86496327eb393309f286698b3aaabb84d46d0991e21f4a495513a2c4509630d14d427c649160e62b49b09f4ad4313913e5dc370731dc27468b1204f9a2a192b36e63c1bad613ec983454326a5c45892b0ee58c3d97a1af2de4598f0ee918688a12d62d85596a7b83c4469ee3145a86908b06d4d4b11350aa648589b21a2998ac88b1263c47912b3a424cbd41d150588e92561629b9430712f44acf715a41d151524d49e94b25e47d25)
(br 162
(k 8 31 0x2425e94f48cac8a10c4a46959671a661c5c5771d264cb193d0d15943d8b192347c4aca195113634c438d154c50d551231a29c9e24cc1265e89913a34c9c93546c3dcb30f729e54c53d8748c53c733262469e951121314aa8e93c45b4b1ab605ed533c52166c499a713665cb39770bd50c9993e13e48d2508b4fc22c1c4bd1a6264cb8a757c2ccad13513a6483c42b859a92234a10fa2143c4b509f2b49a84f97a2742cc9912332cb285e8990b2a465b84ca6a2742f45527226cd1056a426c85ac59a567485e95f1b25243d9932c6292b29971531eea78a705eaa6b387bab2504749252ee6482864394f4849596524a624b38e92825dd3f0d117a4ad1b2668a84d8971533dd2f05487b16e8d8932ce25e2dcd12ca27e3a45bb26126ae883193524a08a4ac615224259a3e2422cc508b729a5244296527a3a4b395916a504d326a2ce47d2b0a4a5e32c5998127d01)
(br 134
(k 9 26 0xcf99315361c3645d4bc5a57b28231e9c98106c90e8389795932e2acb48973262cd2b2de58c344344d945425e41cb197730e4396f62425a43aba1155655103890e9184bc794dc1e421ca195148d3f0b334c7931e48c558572821dc468c50ae9410f613e2a98a5244d99213e4bc4d8ab0f622c5999d1c41846525a0790e2528628ca548284535810f624c5992d25ec29c50f26d44b8598e22246290a0a9314bd029464a72574b892363c388bd2a2535550bd1568a8699432d421c2d49f0da22c46895a2a16ece89b1260da4486510a524968bd1a44b45281a47116e544ae89b63cd1046942194208692a22a42f4b536463c96a02908d68369391a262c398aa8ee5858f116624a085b4214a94cc5a95922a5049a94925aa989c965336838b088513225c4d99d0d24ac5e88b2925057b1531423443483d312266bd84b2a226d37064952284b28999a2634a481ed534dca096f0892f56309909b1a4b312b135364b196507d4543995125a12c4da8612b54c5ecc90aa344bb0d91354ccaaaee4044b44acbd1b2192999394bcf7)
(k 9 23 0x27ec294a6c8c529225c2d9390b34ac2146d20e272498c916e2f64ad0146c41c7b8850da6886ca6a0e2404568d320e3144996a0bd3dd332b227c614c9256628f1284d496708e4f8d115a4b441824cf72cc0d28d9361668f8299522aaac8839a62ce4acc28932924f48f9372ba6a4aaa021a65a850d071061ec498a19d256ca593f16634c8fa6a26a50c3c51b2dc41d3308dadaa8a4216b1769095f2864d44f5712a62dc8f8b327e4ad230d324616e09c0ee63d6713a9997717d41c7491b1162ce688364672cc4ad235c4104458974dc24626a4f9372c4344c915a2144184f8ee1b27489317a1e8419671a625c2f4b712646c748c396112650c9cab25dc8390e2da166908bd2d25643e93530e1065a9ee13533e21c4992311a4f9871071625e8788f21422b44d8e912e4e42f5070b74ac498d3266908498a113a2d4b185ea362b4f70e92cc530b51b212e5885e93215a508e90be1535648b1592d619cb30a1afa6888d8d124c12b5656d16a7b86c92126e918264651e22747496e3484584f8d10f63dca11262dc27c6496127e5744e90613e3e8138b712e3dc9b2ad15)))))
(br 82
(br 88
(k 7 22 0x4a4e9d22de8d9662d4969211e295a422b49c9662ec8d83d12e27c3f94f16a80878aba5549a8cb1ee9d856a5a5ec564d916a1fc5d86354c3a53309d92140496a3e1526882d52125a4fc318bb1b24cd4324a48c43c9687341c4ecd3)
(br 157
(k 8 32 0x13515f5dcac9551374f43c84292b2729789716a594b488720e5044f81452149696610e2dca919625c8f8908712d5012aa274b195d25636463b262fe4d4b496131652438a42314af9b530a292a29411453a50115a5949e95d27255495878ac6275530e91073c46c8b515225c484959361d21cc8726a32621c66d635643a4b0a961d251483a7a0d92cd2f0e90e63c467090ada968809961521527889b16652c9309308b3c4b18e912e21dab01bcb31e27493a8789a92d48c41c274e92c648c5596725a998136214b70ca3a42b4c918a908371454e418a96b5612425a9096a5046c8bd2565a44e8c72c6a18658ab16a242788b713658c998bd3dc1664e89f10a69925)
(k 9 29 0x4d44d9e25a4568d327a4bd0f10f16e9585d90f2a42ecf71921ee688ac8b331c46c53d4b2b25a88f94926a2c63a42b8ad25e8794327a8084d51b1d24f53f0e92963dca19251a22d4b4a661253dc3252f0b220c5b97102dd335955d0b71e44958f2922ba878548f72e24c84ad3360450854a0286878a460364a4b0e9192d1932ec69a425544852b28e1534851f21e4cc43c54d1f58ca593f05e8d94841fc1fc4287ba869092b1963241c4bd46c2462b5210e64f832a6a2966991f18a29228e9591f1924e8b7090a9651c8f8bd0854ad0f08b30e594a98f721e0c51a43991f142264a394f2823dc5d97a13e9a8a192123e51c3b8f70fe214478a7114558b712b2cc9f9e274861d211ee4ac698b71664cc9f811629d1b2829095d0ee4cc8f93f26a4ac64c9f18a43c698b712b16e4e8b33a443ca793352c570d321e3649194b2c63dc8d0d31392748d8550c21766c8f715610a5688d10f3149f8bd19232c5a9431a22a49691f4bc47c18d29a6c4b88c54bc56a4224259a5a22c6393525651caf82924aca9102978548438ae26ca596b0a757c1052d18a16ea48734844ac8fb4619718a90a8623e68843a8e8d83024b52150cad8628a947c5dc652824ac9a896ad651d3f12f02a485484ad93533e0cc4fa5a5049594729657c4bc8fa7eb38a489fa3e57d5911b29231c4f8b31215dc5ad2b29629cb785aa8e59c2153f2be9e85984291b4849c8c516e4d48f9d211b2a4958ab1961cc688830d22cc5253d58c54c5989089e93658ca69912beb681996e3149a9392b2a982e96a27cc70a4966978cb06319446c570871cc22c969061524984d9d214958cf143c2d425a9090a3c44694112b674215652ce4fcb189f26a7ba022922925984ace9262324cba1e50c5e8c749545)))
(br 157
(k 9 30 0xa6698c3ae224c25a2298a2a8c385a162568ab08d10418a9b9664bc234850b31a42dd450b711627c9594927a68ca29ee16e24c4dcc596e4d49695528a574408370b711d0113a2fe3a4bb85e4e411c9f1b25986286c96224c730932ee4389b92e0e63a45494e0e916e5995a02f1495fcaa96138e4e4569370f64acb315227c5398e0b596251456a6a28a5993913a152959a61d24e54743c09361d011622ac53854a7e1cca89372ce51c6c89d27231cc90f12c2161525774cc09e3a45b9421944986910a34c7b92b50c162998731922b429a0e18e9282dd212e24d4788691b222c2846888b2cc2cc990a125c364a713a0d328627c9f89924a4cca98a18e63485b8a60ee5693508b13a41c5b88f15a5085692e1694d52d10f15a1f44cc9d13e6883489720e23c2044f90f22c78ab20a634c788088f215a4b83d2662d86881b96621e4085993e0f4d909d0d922c3b9925884b95611a2e21a44c9a907a50c998971921dcb10c92144ac878c910a5089d3141cc21c8d13218a9f93325a274c707313e43c908870b61dc9a89995a1b4b185318a24c2642645698e5544f9252cc31c3992120431c648e21322343992d14e6c86c8f208d2ccd30a718e4581a49d0963243d9771265b86c8a3a1e589d226a484aa84fa5600c0a86f1392862596313a13e6887716e2aca28933dd15)
(k 8 24 0x2ca3a4a288726a4bd0f21e365771ee4dc638d12aa2149a97651c2a49f16526a508878e94944186c94e2ac43c428a125e50ca992b2dc17b3dc9785d2665988314e21e1fc999762dc9aa1a10a2a436497a1e648349433322dca88992e25684d5492c413a2f6a39772a6458a498e27c4c8831921e29a86495a0f74ac878b712e21c4193310a54c638f1284214574ad3644fca99261422cc6c83e9d23dc204b10d95c443d355648683f9a28a8b282646998d594a195210a2ccbe86f16e51c9bb0253452454a96564594f71495542cc550b2a1e788509261529a897a1a2c501))))))))
(br 151
(br 132
(br 100
(br 98
(k 8 21 0x4fc32d2529e27e5143f87b2a49b832a2623644d3d21e47c24c24c910a716e21ca0a364ac244b904195e3082449310420ca111b14e6597a14a24a578a907f24c6587913a28a9c84994f46c5cd132b28183289f0ae2a4dc9ad3421742488d8a60ee8182eae217a4195924a1252f4418cb13629c730a524a5ca423689314e2e4a38550d65cc3b8898f632c1b43f96e2f42ca4991305a5f424d392421744ac7b2a424c790b92642a43c88d0fe09251c832941dc51ca926c2945c97107a32c3a88728224c5e8a71321842a8791cc126579912ae2b6b49832f2294899592e221cb294749415e498a71061ec4d9710992a4899ad1ee1e45289f2750d)
(br 146
(k 8 20 0x3b86526c658af24c9e89110d44c5949f0b74ac2753f0a912255c9fa4632e1360ee24cbb0f6a989f1474fc2dd130ae1b82ad3f40c2ac830e62262a4558ab8710770ad3f3424f4a689b2b21474fcb39830f69586c9762562ac5708d0e62045c97a16954cab96e31227cab85e91a64465a42a885d8ab9522f4248d913e40c4891327e4843989a0fa244a50a89361364f84d90312255c4995e2263d8cb14e13e11a3ba1a09b4fc9590315e5589f9652425d8b713716e2844889f0bb1246c8a514e5e85d8aba7e4343d9231964ac635210562a248dab29613a0dc3d8ab40ca957c21ca894b14a26c52d5f04da1a10d104932a448c4da5620c4347315140c7f)
(br 162
(k 9 25 0x13ebe922504b28a113215a1261b8d12ca2644e827d512e4484a52e61568d8909760e6878fe11b344af0ab4345e85ac529471a24347b85720c4087f245012849e8f710e1c49f92b08120c9089d09d142244d10d147c1946b14a5d89902490a5c4308811a236424c7f10e15cad10317a4dc1ee4195e5c844c869212bc7b2342bc8693d13e2043587b13a294a716b27e44c2f49f07f32ca389f9ee196438a514e23829ea98bb48413ab28912b21544298515a4ec594d144c44d7314a2e44846c97317613a8990d21c54d4715610e8d8419731b21dd2b08321a5393604d90a48c284bb106688bd056902498508ee2423f84d8932ac54c9909b1010fe2aa1a21a10a6885590d24c1a85518d4846d14e0a1102228b913629ca6877274b70468afae6b39593122b49b8a3a464ac5b92112346c5386885399644c1691b0fe8181a89116e46c4c8850e21acb28bd06e2bc194a707721c1950d14a14a1144c8850fe4dc4891b32c9312104544c9b0499a22843b8ad0d626e4d8cb0d116f4346590327421a1dcb286524d232b22983e86b0498ca2098915a16e229211032262dc4683897648c4898917426c8717d2142142093a10aac9021030b71acbb93b1f42799b12124c4d8cb2aca9)
(k 8 21 0x29a908b7132274b995317a4ac2dd3d048a7a4843f95d1322ac40c5e8b90831724691327a4285583c8852dc5789f345750850a72dc89a622be2dc4508108127c2384095610a5789d13229c2bcbd2264f46510f13e3893f06d1762842648d0e25750d0868751a25448d1722ac389590558fe29c9f88d574534ae97a13e9e84349914229c24c9d10d1b45748d92b2a643c9d94b2a23444527a5baca0d113e4fd212265cc5cd3103b9132822ba29c328af2b2498a11a22e56513e4842aa1a2362ad3d26c44c2f49e92b21459cd115743459c4ac689712c2c28cd0fa22898a061542f5212a4344594b70e222686840d752ae47d6d0d121a9588da7a2364d84527e9c88687d14215c4184d95d17615c418ee5d45694d1721cc5385493e15626d3d03989f1b247c818575ec579a52344841e55d10f5941dd0d07621a2288d8e2083235030b2167574a914d614595412260ee2b4cd09d8ee2a4f712b4f55f0772f4a5))))
(br 94
(br 105
(k 9 26 0x631031e43d86b47d4729229e9093b2ce15a2982e8e64b83995e0e60e6358a78af1121cc909222145296503b3141d47d2764981d9761264845f07a91f244b31210a64384b8992b2504498b71420e62ec811e2594a390643414a908908f11525d9471325352d096a1a1cc9f0870e652cb28af2764dc2dcb94944b8bb51425d592ba2cc2bd3d0825acb094913e4dc928b395948425c3711f4ec1994103192e7b847c971ac4845150d34e59c2b8f10a2a42a886528e2649e90e15e14c21c548a529e0bc5c83b11a284b70b64dccf90d1762cd1b4ac0e625d5d2061ec43a2628e1cc1ec39a6e2765b8528a121c2dc4397628e434398b3106594338872ce4f85655d10e2bac8a268785d8af13e1323e9250a91843a85789b94a204548a8a4a15e2945711b2442047310f2641949f224294408b713e25d0d10d04ca8a574a09490ea8f9e20732241cc911521e4868f131422489852a4a122548810f22344956129a2642449285ba36a387508343c399720370f55ac5292e0611cc9313e1125489914d1e43d48108944c2951b0409123a95a1220732443910214c2783390651c5b87b2cd71)
(br 98
(k 7 23 0xce4388792e0ccac88d09321424c9f0d60be8987d0d240c5c83c4932442152309710c1b448851ca592e8788520c26425ca513e2e4730ae9252b24b8a721a9584841b49f14e419370ae2a42fab88912e42191b0e6124af0930b58ba4f86314e2d6578a38f2504898731322447b0a709721e418af0af1ac1984309714c24d232265b81f8b90911cc13c990ca09c868a72362145b8930b914ea3852a1e26e8985c8793a4b3)
(k 9 25 0x5d9710ce204244871422645390f12e13e122568a71e21ea408a1048a1e2fa9285a4985d8af4ac0e6428ce9e24345e54f27a594408409ea11292ab21263d8b889309329429d1b0b21128684f8370932bc224871425d82a8528f732c9109310e4c843d1b10256843852a1e3c4850f74ac28ab583c56b5945ac810af564498f617627a2e2bc8ca5648692b171544435654940c62057d2e4a90a289f2a45390f24a294cb97b2460f12445284694e11abd83e8aa08c25cf524c2048d92511a5444c8509e212418c7b0ad1022944fa06194494b908911c870bb20d4705dc9090f25c4c90646c538319521525ed1307719c91814f20c870bea387715249851c831ac284508f21f46893d24a3a40988d20c31852912242548a98a943c2846b0831e22348708721a4984986e11a249762267a83590d0da3d43a8850ae3c44187b12e264af04990e2ea33a2844c8815143492b14a8d8831ea56844c9709592e1543c8f524a2944285f22643c8314e2a6549725b8878428b70ca11a5c8735442457131a15e2282dcb931246c3192d21a24cc28811d4204f504895a5944dc3290d0be9581c8b7624c283b25a19c3d8a713e18c6c88e0ac8e63a4578a112611a408489eaa890d2f6365a51510b709227c5387b0ce2145c8e9514399851ea364368aa05da262dc398651d2264428b9544958d914e2b257b2e16f1a4a093d2b22042b4b70bb08d4ac6c92d6542dd710b71762b2398a70ce87895b0a11a7aada106528528a71421264889f51cb3)))
(br 82
(br 178
(br 108
(k 4 11 0x1323b91b12e29c5592526c818cb15e07327cbb)
(br 189
(k 8 28 0x25659889362684a996129a5242cd454344ad1b10e24c3985c89947c3144387315e818f10b35c44ac1b8ee18a4f82489f44c04a16624a8a1dc3087919a4fcc28f14e42bc4e9130ab234d10690ab0dc0949313627c7b8cd0f244c6591b2a415216e8992b13e344408f7514788cd0f204a8fa0221a26c2588730634ca995d2361494e44f54767c399b30b744c435670b313d3150313e2562ccd11ea11c7f11316716e55ca095210616e598f51a69594b2924f424cbba362a648c258872ba6ccbb8d314e59c7aa8e1124ac5c8f510259c898cb18c246959a215234ca092b2ce1a2899571e29c859880aa624c898cb0e6106698f51a28f8468d31ee21c448d11268188993e2d855c749661cc4f88730616e698b3a5624c2ccbb10d5642dc95a0219a448499e210a53895abe2e2434c51961024f4ae93125655cac94b2725c4524f12a459d1310d3450f)
(k 9 24 0x1e269a1a0c527d2b1962e4558694928cd2264342b8959ee698a489c94e26cc28a79ee4fcae892132b8966262172a288d1962ac30a061261026985b26232c34cf12a45141fd0d4040f26987f03ca56868899525b8598a90b31d2808712724f45098a2142b9590b7205a510d1e43a47316127460cd09e20be0bcbb196879412ae12b1fc43403c2596625cb710d2023284acb712451495a1e18a2a44f8bb10654c9b12b10e3348109f1665385b9d22569f83992b0af54c9193f55c5641c4a2ae2818434bb09f19d434ba9254acd899f059a06a38818b34e4ab8a28a28b62dc9295221a878f134d970f70748fe2146696e04cb393f09915e32cb39251e2548a286e1021a6228922264f8a287f1e26288f859a56ab82e4a906352b514669661425d9592ce57451d2d14716e788958a728e59c9f12b3143c57112d30644c8da022021253f147534535254344342e85490e2e24f99910214274859a62176808b8aba18a78834c548f2284788599d2174b70b71528983b90d10221c4b94d26221a5b9750ae264cd1968788693d071514988ab0a918a5c84940d8909187712e5c45490123e5b893196274598f71364b46250f226194d106310648ca090114144c10d730b91cc5584350f0fe52c558d124c9888792b1724e4d30a91722dd1b06896e20c5593f2461cc4f90215e4043f8b940c2accb0b3843a1e548cb06e534a085712b2dc898491ee5a42a53f2ed5f)))
(br 166
(k 8 26 0x2cd1b1561747b8bb2ce4fc5397710e20d7b2264ec9691f24a48c15a408bb2464b49d91f1262cd211960b31ee1957b14e2345d89312e2ac65a1a2bc20c20cd112306354d0d13a46cb993b0cd1a255868a2613644c9e91f0ce434428749424ec44c990992743d4879132e4564d12cc1124b4812265ccbb2dc4dc2625d8831ee3d49babe44ca38ad14e3448684d9724b49d8cb27c2dc4c4bb0c244c6689123e13e2444390f2e63d4898c65e49c93d15e21e13d1e5492f25748f94525a5046cd250792ae9089c99a3dc898a4a1a5994734c21a5991b0b215e3b8970c624c5589d1a232d03)
(k 9 26 0x1fcc52ce16c5997d12246c9093b1b247c7491357c9b94f2ae60c5994b2763649192110d51c8fa8a2b64855d2ea5242cd2b139196818569390874aca490309b51cd3069b2e55c4dc95a422dc919473dc65c95a7a2424acf50870a9334629952ae24246c9c94712b67c4d843a06ae859887206a285785bb3e918485033dc2cc819ea2ba48c8193e2629f88193d23e89826c69a5616e2cd1b2ae2ae9185d90344d0d5ec4acb988f9a648c4acf70a940c2cd470a79ee7a862ab633451d3f25a404314a2a261ee27ce18bb20221cd58cb3165ecc998307ba568191b2462aead88195751c2ec6592d44c2a5214342568da7ac48434990472ba166869131323d49eaf617616889892152ba83dc9b3c4418970ae29c204898224812ec2842481e47b902429664f426c438a71d2318429a217923ea99e210247c9b9490d13c4971211025483a48093d23e4ecb3152344ab2dc142224b70b320c2dcbb13e264ad2f68688526e25cc48a10ea4f42485714e244788559a22cc6c8ad20220caf09927a4e4559960ee664731492562bc5b90127a4ec4d868ae62a42a42a4af24c2accb29615681abe04485a25c3c8474344d8990e63a41fcb30808e64881090310d4041304b89f434f110327232ca912152cc50909021cc4c8409125242244ca5a226a288998a0e681853c9593e2dc599792b6868868af16e25c4d9450bb5e45989123e5483ca8e0e6166c8a7a2724acf134d59)))
(br 76
(k 9 34 0xa390f6cccd93f3264ec5584b30a174434812be60c13a598ab15a4989f10629e91886ae25443f92d23e1392dc9b8ad44c4049e94725a5948f95159c40413a5b9662442025b85b966244658cd15a2ac8113948c1fc9693e24644d3f54c2b45c8ca1662dcf510f2de3349c98d25a5a4ba87f2f67654908d40c6b43c8b7226334499a614220410133225c6290a1eca113e6349c85994e0d46587315e8687f13f2acb88711492445349693d29229c469b20a12cc658710f22bcf50813343d4ad0753c5590d312226c226429b21c47887f0598931a62b44b9425b8cb19a40c6d0508d927628a24a565349696722627a15e3b8699668182cc8d19444c9f8d32ce2a29593e2e2628258af20648c49836891ad65b8578b7404b885ba260daaf85c8fe11a9c8a393e1942dcc54344ac628ad29a2064f57516446c3150d52428e4987312d2cc69859a06206898cb0b329c434ab09b19444d3f15a48c8108115b44cf50578a710e1cc4e8ab0ca3d50318a0da89a3ea081046514f27e4ac5950d27659d451234b4698919475642153d1492724049597147c4b432d1b6b46444286544c24c1949111b4e4d687d08a174505653225448084da264b4b889593a628790b343ca9)
(br 160
(k 9 26 0x9307b1944186d0b92845149d20629c2e4448d929a1249d89d2f6558a2834aca0a91047b9364ecb312b15220ccd0b909f214d30bb28a40c498cd15629c32abe05d89b2ae22a8a534418429a64ec20cb92be202669032b42064ac599132ee1cd4535a574534428d335a30acaa421664e859a0224266aa210d2844e8ad1b22e28993b2ae47c9195f15d5442e503242244750b895225a4350114e15a1a8a131a2e2082808e91123643a8ca6586b420a1a47c5749da5648c8985910610e5d85495a054445514ad4846696e0428ad1665652b484484a11212440dc9f0cd134b094d25a5942cd4713a5244ad2309b4fc5ad133d451c44c5dc8990a28e9f8af042a1a809711131fca595129abd93915163451cd308557c092bd94d2a25b880aae36444c36427c4f2ee47c9324655c4b9371234ad0d2e24fcbe92b2463649d95712e29c5590215eb582fa8e1762a4899722ee26e4096712e27c9d89b22624c6b04d8af2268696e1062ae9191f2260822bc89a06438ab895ae62b2819eea28214d30f62ac4981545497216456a062da5749f08528a334818f72cc195130b75357514723e544388893221847898d2ca334b889d034901214aea1a364488ab95a1669e8ea0b7903246958b699d13e4dc9f95f29a4ed8d2e255d450a13642aea292b1450c62ecab93b27ea89592de1769b89590a364ad0892465c4a8875123644d4aba524868cd2b690849859a4609f24c59aca21aab93b23e166a481c9234842cc9596e28a8093d31415a9094929a5949185c9ee2465088709713a5b891a7217140d130af5642cc53d212c224ca69133349e866cac89340c5996f27e545473d48d)
(k 8 22 0x1654e4d11655744e4672924fc1942cd0f1b21a2ba93934a86886947175344850b32a22ae689490cacd8244751f41b23c475564434b88aa2a2365210cd14281809166508772b21a4b898d2a2484284891212e4156689b21a27882e63289d3449116515944c6c93e13b44d3f0a796644d035143450d274bb1e2a2883276194ab8590d12445688fb1a050aca2150d2e687890a7e40c2b24344dd6f0e61f4a395b1043c8f72cc6682150f2be5c4c693f24647c41a924082a621cb743ca594715e5243189131a2b49f88fa4216547d5115127c434a39a62be818cb99a92824c911b25649190f28e2845b844c688a115a07972166669ea1592424fc579031665c5450a11542b4d92b60aa2150d0ea33501))))))
(br 128
(br 137
(br 134
(k 8 26 0x59442a5a4c46cd3f0b214a1fcaf8a10ba4483f86e25a2489914113222427ea0952a2827eb2902368b08991e42cc62a0630eac85a52d1d42623142652d2950f2ea14a4b4669031762cc2a4cb26e9c857885016952284c490f294ac91a16e4e4b5046a72be8bc8a0ad2b8824c9b8b52bcd90a90a10832948196a13f0f620d672bc2d4510b51364fcd90b52ec2e8b30572dc0f6578d113e2943c99333e40cc384d98a2cc5b8ea206364810a29535d48196543c1d57726e2722bc2a4990991fcba8a798a14a688bca7e1a22a89c8af28a3e84c84c96a368264b51d45b4a10995c42642cc751362bcd91455052d09709f95eb397716e4dc6290f235350a90671652ec398832aa634b49772622cac39892b254d3f0f209b09895243a7e2bca784fc9319c6596f2d21cc3d9b24dc878a0a3621e5b8b498a6482648da8a272d289caea3254d)
(k 9 35 0x2da33e52a5a564988ba8515530aa32cc1aa22d46c8a90f22843a8b114f204204e931226ecc94309ec99552ee2eab08b3060cb8af2a28b8aaa0fa15c3996d2d62cea1ac2c394d0b51522655116b187585ab2b61322a2b0aa60e66acb895b2d664ce38a2b6e5dc2dcb334ecfa5a2c2bd8364555f45ec914d4b784b836454a6a334a68a11121a4294294a926a285c516a1242a44d9320439261cccd88959c5093b29a26c418cd3244d5590992cd452ee0b2b2e6ac658372eebd95532656c9d8950a94b4504af9771622d47730e54c0932a44d8b351413e4bb3225a32c6c90e30ea98b392a9a832ea2ace20c6cb1609754d3116712eb790213e26c1364390220c398a296f2cc10220c6c89711a31464ace3388e1665dc574fc5442cc54c990d215e468b114f2ce4f9371cc5b8a94e44f4504658cb93f594b32fa3251b14312d16e564a890a1e42a2969b243c43ca90d95ec488b50a5081514468751621b24c87d05715e4884c8b20f22be6ca1e15e1f4589522a24fd5913f6243657d13f325350cb977504a6a3605497b1365443a9455c51b27e9e85351b4e4d10244772cc5284096a4c4648cb27a4e4b784fc3355119219a3288725a32d4127250c5aa8a15a1b83988e15a21ca68c946c53cc51352c41546292d1b21e4348910f654458448952234508a289515256896ace5dc8d865a9a5041e4b125c2c4598ae0a51021e4971920f6588671665f4b793e0c9332a29390f22a41b8910a92864c49e837122534628ca2d4ac8b10654d459c8d9395f42b96f2bd03))
(br 102
(k 9 25 0x14d06927647c629530e6578599561fc4d8552349d8ad2ae65c55d934fc18a47c5bb0e3184fcab6ac585535342bd030375445480935ed9330652c21903514a984d8e6152579922d62bca18550d94fca88398ae52cad95355521098a8ab282aa64a429b8a88b718a4dcaa9495040b7484525432948195115296822496a422bc958690f23249c8a928259425a90a6e5893d1210408af16a1e56d5249f84d9922ca5049f95210252454cc94c42a45248d12e12e908ab0b32dc4385995312a25c54d213064b4b984b26ca5054b261ec589a329a28e504a693716e17c5896647c969835dc5ec484c918a2bcb08b12ea5cc9e9552965449c97d25a594a0a9e1471ec294294409660ee589362a2cf84dc9b2be2985286e12c3663190e53c579831929581c4c9262346554a929a4f45a92d093166528468559922244388e0e22da468aa152318989623150346c4e4204a69371391529d8572945894305296d4b50313b1622a45a8952aa234a29994841492cd1b4c40b719d453242049b9455643141dc9b2862dc2b8c9145195750a696626ea2a5687820696a822be2ae43c71236988350921746c97513f2ae43cc699255446cb2853a1e564aaa92157565390b52062cc6288133a3649c92d15290846c95038952152348a12940e2509571ee484969025241755916a16e2a4648b52246c84a8c50d40d24a8891242948511b4e425487aeaa2852992959990b25e4c48791895242a51b1614b46c9212aa1922a838941332555590a90d4324490a14e4204752ea1f42ca52869214204b55b50d)
(br 87
(k 9 31 0x8d122325454d4b68a90bd8c511a70c5b88512260d412722c51b0574ac1cd3f0a891a2b46598953c5ed391455945397314f584959491455b4152b68b3aa24e4b59590e68fa821e45894d06d4b45149698a2d42e6a2a6a8184fc64926126548732562cd3d0a90b6a068d8b127255c6c87516a1cc214a6aa24dc1922cd1b126d195f1362dd310731564183449c96b2b652c628b992a564aa94f0ee4aca88b147c9f8733c49d89f2862862be50d4f1491352e22a4bc8a12722250310356414d370568da2d4294d91cc50c52832967324a589b16e4982957d34440c3a5350ee55c5ba9aa28818ea14e3dc5bd4d46c2d626a26ab58bb3240e23294a14a41a8a0c913d3709aa06aa89a8a52da20c659ab50c2ac7560c1dc0ee9a94a2a43986929a7883a4730ea46cb3052a8a3c43064692a2a43b8790a93443a8b327e9d8ca87894d13550c9d94a9684dd2d26258a4228a0a1234388b71452a45a94a23636453c5288197528aa686d484c910312614a429432aea083dc9087916a154b894a2ce5ba5a2e640d7d0528d91322a4295451361dd2d3565ecab8b311a29e7b896a061732653f1929a840d2111a2642ccd92aa524a09350d92429c84fd2b3c4adab209b2a4485430ee2cc685354c50d)
(br 82
(br 152
(k 8 18 0x931351e419d751b247c4e4ab0730ce0ce8f9ab26e26ca490d10d26a40c792769081cc9f16a20c26d213c4534aa90d2765955327a0835d4558b31354349d8812a695ab2514ab96f1733c4b48b12824e448481a9a2fa6593b2ca5549e94b3dc26c5b9b2524d192116a2445396615326c933561668f8cb0b2aa654853992504162318869660fc8789712652453886a9e21a398a2aeeb984b87b96681a362560588ee5089726caa93d2062a69a8731524ed3f)
(k 9 35 0x1532cc1674fc54cf72966ac3152d12636478a9a4dc5a8a9192908b6aaa57c9e94102048515217d651925f4628b512232e2be599833425b45b8f715254c5257d183296a691b4842b5430a94e42cc908a9352654b894b2762d46c9492a696846d0d504cbae2584bd8972862ac6588d0fa1cca987136a5e448896902564419410a9952d08c933a51c4c939292595350a1a5a5dcc594912d5ac9d85492d2924ec5b8ce1534b49b9472cc4d54b032952244b89211928da1ea2843cb388d8a915318a2d4b4a5a8688696627e748598b52b25f44f9ee1669e93b51416a8da9e12e46c46cb72ee534a092d2b21e4ab93f29e51d495cc1594848686527e2425a469112364364ad14d2428d8a90a93241c4ab0ab21e4aa8a174589a224211a24c2cc850fe244565552862249e89094d53c4f86305d1cc4b87b99615253d7d12a21a4d4870992b421424ca93244d44c8c918a5f43290631623653d7d0be55831454a369f818a2a4c95d43894111a4fd672762924e4338a90ba87a8a1e458a0610a3dc488d909621ca7827cb309653d971e2314a49570ce23690846cb340c1927b96520c4844da864d42424d9572068793b04ecb326c8193d2729f8794ac26a0ce1669a8be2b43645483a152658c90672423244b98a272144408851061a4a986ca9a5e41a46cab2224648aa18a3c4a112d0ce2cc331b34ec25a5d8969065b86491a10e174908b72a68d825c9328274a8a1e51f))
(k 8 23 0x5343257527a654aa9365943e9730a71768d89096e32c5a8649592fa5e4a19651322d46587d2925cd3514315a244418672364f44c92b43c55486a820734d420410f4344993f3648d8a6a8a4c9390ab4842827b9521325b936598498833242286515a3c49b2b22dc398cb16a05d1324da6a13687850c4189f29a4d8ad1761cc658d21d45cd4121c13554caaa424ac5597327a29a8d8a12c427e1e4549430a93245896526e4c41e55527a3dc9b2829d8a8858a425143889927e818599211563c49fa5a1030f2155350792c51f)))))
(br 134
(br 137
(k 8 26 0x4b459d730205031415cc53d352fa5343598933a2f44395959c2825b97527ecb9922ce584b8ade2f62dccf98d06e5556505848794d286648b51665bc9f89f27240d974c4504564b095526653cb8ad25d4a68852ba43c5a92d5dc0a54b43aa7207556c878c92745a8852825ec3c95f27e2145a9a12fa5d48795b2ba5b4a1ace998a096f10a1d4598b50ae5744394d2a650cac99621e2dd310a0ae2bb8b797a266818968a093f0f264aca688878669920b721e4e5312da494c295d2c25e4b39593064b54526a50ca795561c09f594aea62614aa9411124b4a78b94dc43c469331722eca295f28649413a234b086d12a6841d5710ba0ce4ca7243c53d332ca2e25e8811612724cd554d45989a89ca1e6344e9832369b85856d102594af84e967514a18669331675653517a6485d85f20625c9c95d2865bcad90f0bd2369ba62131324aa96731a3442ed2d30656c5c50f2ba46c9988d5dcd9)
(br 102
(k 8 24 0x10f29e1b29c8a54d49585ca6220c2e22ae879234d4428992ba554968ea224349210a51322aa3a8b712d4e4418c50992e49583652b3dc5545caca1b2a386c8d2ac8594a495725a5548113325a524a55044e95612aa48891b24ac818990b6184908af27e284504578a10b2494988e22664949093f1423b84c4b729c17c248611424fc5793616e43c4c5391e44944c92321e484448e613209a558fe13652828e43936254408790ee2820dc878a7ad63dc9c9332421e47b09914a2dc5b05859943c4fd212663368d94f24c365232a4204578b72e4c9)
(br 152
(k 9 23 0xbb13e21c2e86912e494538a10990c950ca90772cc428648853447b83249514e344508f71322363c89710a3a842a821922a48108793a4e4b70991654d4f11a64842f49c94516a17a7889524232c8195726a1794fc87a8e16a26a688909524e4c68610933c4f703258d1349589fa8a152879230f146c3aaca32a634da8852ca264a390f27240c658c91662d49a8f20f117a43cb893916a5942c8851025d9a614513248c418a7324ae8ab1393c45a8d316e4e94a24a1521a42393708a29c4189f0ee7889597a5345944e8752dc2425b9a2142b88438a93644d82ae7ba5640c9fa6a28a12423640d651561cc499791364e8498b62aeb789f9b214a9082a89f2861e4ae8d92427b89a9066484986896648c4f90326420c3dd1b1665f4699592069c95e2d22752b0f227c2c8a92945e8a2a8e5c42a50f0a95d42a5350a117a43cf10919e23a84e8a3a6a28e958ac9ee1a4295490a114a178af2d4292529252865f4ce8aca0690881a7207f1369591b13e43c2f4f127e4e4990514a516a2744ca5646cb885ea1e27c5d93915e2049a9a2135274c909b13e29c3e89713a214348a9364b9)
(br 162
(k 9 26 0x13e5244497a684b894d0a197a2a4d905d9e2b28549422b21e24f9321762844c9ee14917a5d96e12c3c4830d92429c8b28f12f29a89c8bd4cc4d4959231762847b8931591a4419210aa2725b9a22860d90fa20c4c9696244d9490615c4369595bc3dc3695560c55cb70895049a84853f2ae48ca09932a65cc5e91b2724d4c198a246998a0af22464ac5d88308a1f4449710a95245baca10e2726c8e22ca6888d9411a226c6294315227c9f9231411a325659d6132eb28d924a5bc9d324a397316e284cc9693dc548b317a15e4c83dcbb1846590f1592b2c490f0bb55cf11965c4508a097a5a43c54d04ab1ace8339321cd6f0a128e282b991b4e42a5031a92c2a49351411210feb78891ee648209211424d4a396a15e324585472e25a48190f2566646991b1eeb289694124643ccc8d32c24e48d8af16a9984196507b96e4486132646cb990317a2a4498cb165324484b30892f25a9331566882484387b8be43cd11524e94a1032f290820d2110a51ca50ba5342944f9e25249a8a687ba7255481a6628eb28a4846936224d90419123c45997a1032ae364789ee32ea687b16f2f427cac95e21c6654726a5952b09d206204a492d17a224990832561124f8819494845e8813242bc6c8bd1412423259d0d948c4849590608717d031576bca18a388e4dc2de9095f26a5cd6709d43c3dd3312b2d23c5650bd2422ecaa959102969a226a282b2881a8e2429c8b2a560bda42a09391e25c4958909426cc5793328654c6c96517a524f714127230ed499313a28eb38c52be4cca193e1ee484c953cb9)
(k 9 24 0x5341ed3954c998bd2f62cc4196713e236818d12b24d4ab89c9591392ae50cf12669689c8e20a940c52464ab632eac92d0549925e89f1575542f4b68a563448cd49b21762945e8b72ae2a5331712b22c2aa8d96545b5670abab2365794842cc9199325a50cdb9032ca34c428969e25544f9675044e43dd4d2f65f4a08a51e250c418b72be4d4ab9231a659d2b05d9552ba90975312264be93310304ea06a09472fa9c8485575342f4f10a9a72534bd8852ae4cc78ae65944e4534caa42a4816e43a823443e8550da2723a885246524998812421e42e9752aa968339572d44845e9492d24e4968b316a6c8a09032665c4d09932f6524958c94d45e8d12928793509a9b2968b8af21b2ae887b4225a62869b1a25a9f887912326a086c93529e5049caae286365030d92ae4d4388811125a4a497b20624668aca0d35545a99518a6a4c28cea9a4e44da4225a365250b29b295842896a821d45a84293925a90852aca494344bb1995c4234a1081a826cc811552bc3449929a1665e9491b27b81b41fd5b484c9121141242da85998a242d992534268c2f55329224264829ccfaa67883152d1925058d1495942f4d909b2f64482bd211b21cd03057a422d44c8731b23c5230a534d6f564b9)))))
(br 100
(k 5 17 0x4ec5c9732ca4cc5d95904fa8a8984aa3653c24a90a622763689d99a17a9a93d0999534851f0a1a1e9589d)
(br 120
(k 9 36 0xd91431221fc122ac8d92a25143fa6a1b29085293646c4ea1e236548398f52a229c439961ea21e5293f13e122548890aca629e98d2a25a8659563142943a95e17a2b250ca289d2ea9a8b9a6246c9f8ab0d118cb28a91a65c85b97a17c399511a22a69a95929a27edb97b07327c54d210ce26a7b8832ae51ca19374c4a29672ec5141fc4d8552a27a94927a5949f8e95c41534c4bd53c4fc2a68d8f51362bcb895126634d3517253c99025cbd1368d95910655c2629e9372ce294a294f3069a94716f4852b0a19512a665499a6a92826aa992b4c469ca726e5dcb297b2e24ccc594747c12e27c4c8a514e32c4a98b18a2ec54a1e2ba514929831ea4d47b8d32669093f12117a9589aa7a2bca791f2342421322745c890ab29a9ea50c4a91b1562a4298d323e4fcb1095a625446898328e4cc5ed3f26aa084d499ab2314a289aae660c5789993234c8f94f1625049fa7226e2dcd585e9262a46289d2665453b0a69391224d53148c54d2d)
(br 143
(k 8 25 0x29e908ad17a534e92b259c418b309140c484ac8b395366cc69133622429285129a4c419d1b0fa5c8e39321ea58828252a422f4a90f551c2a212251d351354e4579ea46cd9292166688234ac8b12721e45b4a530a1729a8d13d49e87a9354c43649d0d151c628a916e54c9da562a2ac97a29449a42345030f269ca997927a4e44e937312594a68991622dc1c72e5032622f44c95730a24c3e9a726e2c468a6aaa85f4a2ace55ccd98b31a5dca98d324a314548b72e246d3308195531a564f523626e9ca5a25a4c4bb)
(br 160
(k 8 37 0x2b459c4d55114e60c999a913344cb91392642e55b2920a88f716659c6c89d2ca818b394e2a25e95734e534b91322dd5509f0bdace598b717ab096732657513342564574a52ea56ca89992fa1b44294928614aaa8bd1022dcd10b91022b4528a12924ccd393966c1b24cca8a2696823452aaac58599490feb786883385526a14aba9724b45794919a284ab1430d944cb13d49b98d14f26a51496a3629e5d93d13513a3645696126e5245ba4a08105148153c25d8b33e2a45daa2634b785895e26ca487ba761ea5e85bcf53065249d8bb16226c628a919a634a294a10e4eca714f4dc5ba429594707bb4253c8d87b94525656ca78b926e46d3527a544929471134b45b8a798a50c68a462ae46d31)
(br 141
(k 5 19 0x54b725797d1361d4699230da68499b3a3143488d29e294488cb19a5242052d)
(br 154
(k 9 32 0x1552a252ca294326609692e9c8d3136899772e47b8772ae02aa2621e5249c8ee5144c8572066c9571ee5982c2a49b24f45655128a284a7059d392743e8711422b44195710e25c538993342cc4f95e13a54c951510389721b2b0aaa50c4a93914a2aa999451ee56d211390b9545471212dc28a43cb92f45544f82f2aa91312e60c99851206254909433642a2a9aca2869e8a8afa2dd0f12d51cb100aa59aa2264bba26162a48b0ab22265280f68798329655c4993f2b651caaaa2564a790204e962878b312215cab93f1ee32c49aa60ae544529a72b22c4329532bc544bd1492ba55ca6899352514b896715e3dc9f9475f45552116e688172a8a26484b997d2922f49f9714942e426cd94ac55c2c26cae22449589d1331ee9c9491a22dd230b907f364cb85f0e6264cf8cd15e5cc5394327a274a492d256494a395617274af2544928832b25244c94527a2845e8d114551c5b8879622ec2752b15634c579752d22d4565212b63dca993f1522e489a6225a44c5a8cd15e2d6344bd9752d255ca597116a2e46696d26251c559453645e93d1764ac598a92425e4ad94f1ee48d37)
(k 9 27 0x5c5494b4b2a1e2a216298933092214c48830b15243889134450d2b17a3dca293f0295694fca89452665840f55245e92d1122a48992b5944ac8987497a25a529451512a55943c524a891328a4ac9d8af1452fa9f8b51ee4b571494131292564b12a65145c95f14a24c5396d43c69a062ac0e21035f4408a534c3c96f2e42e4b73121721122ea5eab626ca292b0a58fe24d6f03c89343c31aa233426ab221e2f5491031366c82442950f2e4d103994954c5641fca9961544538a540c27cbd2861369b8b72c409f2c4d916757cab13b3a450d33176908b792522614a9f89526e5149590329e0b32927492b1ee40c4e88196298889a5a1254b4b08af16a214488d32064dcbd1a22ad4d0295312a252443d250ea7a8bd15251455a7a0a9a9a4c4cf98b206344ba9513128791325a0b92622c4688af27e3dca52064cca395118a4f496ab25944e8a92fa51455a721b2acaa627c578d11030812f44f97212ea285109b4dc3389316e2b63dc9f8af2f2524a53d4ae89d95b534364ab1594cc5da42274275131495943d53927a468668989b208143cbd95f28a2dc5c871156ac8bd2562349908184e45eab25ec4e8992ca4693728e5349e92d2862dc988d13d523))))))))))
(br 132
(br 70
(br 160
(k 9 31 0xb727641c9b95b2ae57417a5ba2621c3587a955484484c70149210e2528751ea4545eab215344d6115540c51452a7e1264fc90991312264a69030ca2427a8d922a66889a1a16e51c328d90e627c4893f5241843dc9d15d3245688118e0c2685210b2972274cd16f2643255905ca8a54ada07b97aa292119a574574750a20993642446488f102154310c2604b2aaa2a62aa7ba2a5646250d5440944ac9d8830893359b05e1128989310e19a90844c912562f44492119214c3f90d564c5049aaa748548959ee17a62895b3e1ea9d88192620627c5b8d6434554868f5342342c595b0d616ecf8d9484315970b704596e5344f88f0ee18d2153c484730b72ec4dc4e51f18e3dd130cd0c51322846c88915a40c47ab219a548ada4244c871551b218ab28bd3a42ea9b88229c358af142604b198d1024356f2fe5749f9952aa28ada8b798a0754855913a59424d4723e2ca31c909750c228462959132668668868a15648714513a434ae9522ea1ea7b9652ba315131553a56d70c19a4182848722c2a4e90cd24c1ea5556f10e908549214ec6346344936a65c8a8891b256c31b822762ccf708b0c621cb79b512619acb98a2f620d1306305e398484a92265d8579130af3dc3dc898551443dd6f10e1165485382f3346442a555604644208cea422489b8aa9ee8a8b9a9a2424ad0d12127e53cab8aba1a4549cab22ca74aa21ea04141c5b8f524c26e184af3dc32513132172548b7aca19f3dc670d603919c5499a04a1529090e292484e908987324cc507518a4dc3150d2ca3d4248815656d16c0a8ada1b4b92b2294a48911121ea4e9ee0a2564c514924c408c716e4342eca90a53a4f1)
(br 100
(k 8 27 0xab85856f2bd2118e21c428711322740d631559272508579ee10e5b8a78ce3442c253442ade2de0ca5782f3dcb90811a21a2508fa2725492154cf71946c8a52b2214838750a28caba83b98a5541ad0d16e51c9c8538f20e61f42087921a4087ba2a0f22727baca14e8d8294a923c2bc9d24c5849c83f98e23c3e8a910240ccd0a914e2844791318a1dc3990715a9282b4c7057ab2818d107d4ac204b70874943dd4714e2724fc2051529a53c498a520e6684392b2f4256439250d61fc49881434514174208cd0d61d4c68d92ba44ca68735bc339812b624d2120c19d4fcb891f08b26e47cbdb6e20c5ba8a1429c9070f714253d5d2ea2bc3dc43a5613744d0d15528a9084194a1655145295227e0e24386b494bb)
(k 9 26 0x7b868a8a31292949062a921b48a8ad18a8a8f51121543c8d911e205711520f2ae90d0e9494a282f88a9d22a45795d21a508ae8f72da1d48a9453c42dcd156426e14a6388f56431893152494284611022cc3a99a1163582bc5b8789765286b0a51cc116ac86d0ea628509d25b42b51519a4385b8bb2be1ac3988312654c92892a1a53c3651544c4ac9c8c5152a883dcd10688d9312544f709d4953f2a6063ada418b296627e9289faf663cad95f14a28a4f95544c3458313f334ba8639373a424a6396e0c75150317116e2269f89fab22beae97b15d40c74868aa252466a7227e3a46688514a3d4ba9ad2aa68c9298f0b728aae9494ec5445b9572925d4a38aba6e86a9a13718a40cadab229a9d8e9352644ce89ba1a3d42be9baaa2b6a48acaf626e20c3a8c52925b8554a52ae5242b5791ea9f96d13f5447246c86533a63c819a11ea4ecbc8610ea624a896d18ab8a422f24ec19d4dd4518a6547a8410bb41c56d4f10e0412a6b78d94ac5c53b0ad1062ec958752da53c204f55652116145418a544ce9472dab88f228a1d48a9714344349092b28a56cdf9532e22649b8248851e4215515241e48a9455944ec90a9a142928a288322a5342ec4f8e63149281b48331cad8530c611e3585d96e09f15ea295b24a314b30875942ec479262a29da260772bc2f8488af26e2849294717222c398811372b4b316e23c27c6b0a6a8a0eaba8851514544855b16e2a4515252ec17c5795715256c2bcb90ea3c439925594214928811421dc4c93f0ce2a45ba7632e49422459879142244408d91470b5370a95b4478b89e240c933dc13e4ad253a4bd)))
(br 160
(br 98
(k 8 20 0x4889316e748b71265282648b1d414d5d0a51cc669130bd93e244830a932c368a284987f65cb68912f65741fd9b226334b309909919617a9219a4ac4896f1ee1fc9694918c1665245b8a514e2448b1066384c89308b3343348316632cb691343427c32c57aaa4aca483548422c3a49f0d62a43a47515e2c689874ae218e44cb692228a5745086b12229c8688315e958bd8a112b244ae848ada2a4f717116f214514e9484bd09109f2f45b87ba8e03f2f4b5a562b6ae8b8aaa10a578638cd25618c908af114264aa9264e421a4fc489323a85e996a882844c8a9122ac8830a92b21dc578a720e53c9b93b21a4f91319613e2f45495521a29cc48a5484c9)
(k 9 23 0xc905595a15aa690d3345d8908bb11e22c4e8f121a31c8709110e7b84849f9161925946c93e13a2148f07121c3dcbb2e40e2668f729a2647897506613cb303f95a32c7889f05c9924894d21a2cc4489d18c538ae92121a5789c87f192898bd29e2bd1313a264558691ea5fc2ccb594f47c47c4c91b1e22bc4589314e2ad750a155c5ec6b0284872f45549916644c9b8ab5640cca50b32925444f093142634578458d629c52ade226524b196d2de36ea7aca21a31c4599d256a3843431cab14a524bd9210d64589314e102568b33342922743f92b17c648ab176224438af0874845fc8b276116484abaa244c4ad973dcb707b9571572e6b793b1452568f8a6ada099515512dc2f440a5a0a5515650ca2142dca9aaa5249f9d222615e5e8c720e55c2152117251c1d24845d88a4384386931244d5915d3dc6682b52110a264b28439d22caac8f719a40840822a8a1164c859196244668692721a80dac68ab166115450c22244e8b90d23345508f12215a2cc5d98b1512443dc3f147334318cb29240aaa1d25947b89136a55c838c716e1ee3085c8b306e4e8c4a421764381287b94510ebd89f20e5248692d2764485244997527e3dc578ce2644395724223ccd16f32ca5056aaa0b4428bb0c25d46388f09d19429d6508f2ac484cb12119a2bc7b88a20e32ca5324a9))
(br 178
(k 9 23 0x1a4a2ab24e4c293b2620eab88a910d1142dd492064fc25824ca1314af855ca2841a8e9594d12b54cc38730454fc838a70791522042e8d91a227278ab20458932a4670b720c838a71120fe0ce549021123a4751b2284cd0e90ca4fd1305b8959d2229751ea1cc3a8570b7564658a721c22c5482dc4587315eab85b2cc2ae958651fc55d5f07f40c5d8d927e7b81dca119624c399451662740fc3a8c216329e4189d1422242e88718e789031526294a27614a2a4f729e28e3387714e41c3c8d10a51061ac248d12621d45d90e0e91fd5f0a944c2e4811b21b4a68ac98e4f89590d11e58c4f95f28a4fc628712aa604b8889a62b688a88aa1a4c5510690852a452a8e54852976204428a75143287515353456d250e67490708355c3684286514a4fc7a93b2ba534989a50c657c5757b1e420c7487886114e2644086d2a4398b311c16ea28434b74c4b793f0c64ed1308b12628a5d87313e7b8a393f2be544bd87327640c20caca56524b995d2360f22f678951226868ae88a18e9298a364bd0730458ae956a88a90a91a41fca515e29c1a4578852dc2dc930a14eccd0a796e89839a8a2266289c9710a91a48389cabe5349f8d10e619aa886ca260fe4fc5711f0b71524accd4c423d3b039ab26290e17215344cb71512642f4930af11c3c86311e2564e8a50529561947f0cd18e54881a0e27244d8318a228a894724a364cf9752de41cc187929e454a69312be4f840c7f0b91995148a93e0fa4987711e1734acaf17618a4aca90a93444aca296e0fea68bd3dcc9)
(br 169
(k 9 31 0x7102c96653ca50b329c9125a2245784119624c3690d0cb94a509510894845cca49e22aa2645753924a54475314558d129a2b25688117611422c4ac969490c64c45389d156224dd99a0f25984f0830b2748a690e26e51c9c92b262544228871d415c8113914a8984188b10e7b844cb324c3a4bb1573445bd212dc23c16631c558f7294912a22ec4088915a54831c8b0ee20c538af26e6048a89b9962ecb68ab15a1c4599511b23d4a693e15b29486921226af855d310bb3a42c97524a4ac8692d0bb51c2262ecbd9932d646d4530e5bcaf9571255d45247aa422429b8b89214ac8a892a8e5b8a492d15d25a9093e096a8acb87927e51c44cb30b74845449f2925ed590b326e7b8731452ba4dc9f89faa253c8691308749424a4f9d21423a44fd614b45c495a4246cc50a78e9314bd96f17b48447c56a2657c6c85ba2a5344ac9b94d2be2944b4a93dc0912ccc52be2b45b8a72621e2328f52365356d1592564dc495470c230eb09032362369f93129aa88c65e80cc7b8fe18e344a78e20a2a564c49c9370f2198f72dc15c5b8930da4848693f13f1c4cd08757c31438aa296e23d13113116314669311ee57c9093f1a411ea882aa72314a90acaa22f25b94510a2b20a84e51524a2145d0ca2f4528c526257c210438fe3dc8a86529e5b49883fa42314c793e1142ae959372c228a989912ea4fc6394d21a2b25e8a8a424942727b9252624850310326253c9093e22a242a899617324c5490333432c4c4f718e4dc4fa260fe15a909b222a7149294d47d71024a2a5874fcb69552ea47c9590e0fe44c5498e29c83889a7218a9b83a8c551c484545136b45643a86ca423c89095b22646cba94f18e2269290726e51c9c89292120c315551551e4315151562e8a293922a3144e503151344989ee272a689c9250c744c688959ee29c9096e137494ac9752da364ab94d22a22a5b8b7a424e4cd624c9)
(k 9 25 0xb09811962b45d92115623d592f60a73148992119a64831ca12dc4acf10a12cc314851d22e2083aba32c3888529e58559314910853445644346387f44c46c8708a334be864a424b4a90688c90612a57920451cd90d90c92567b8f525a3a49d12d1e22bea68a92e24c8688814543dcca91324a17430e61d513252125a494528529ee18e8987b8554c9484d10f72922bc3c86d08a2e539021d21215a113a548224a519266c12892aa2312a292d0aaaa22a2898790da4347a93124238848a2a2746cae208193f324a90a9514a485159b14a6fcbd1ea4557b0f72421e4438bd25a5ec5088b0a51346905148a9ee484c91661528990228a28aa49312424acd08832722749695522a624348813a43a94d021cbb30eac8196a8a421214dcd91373dc2a2908f714a2a52b13a2a29c8aca2a18e9290d324564e92262cc7f15528a214454aa8a9564a6949113434514bd25a3d4990a9081ab2515510995f45e5891452744854d07f1d47aada151564aa94925a1ac659252fa0d67493920e2b210690ab645421c48a8e1071ac528af6fc21d8905e9d24c8528990e620c5c4b90ca6244e8773dc15e81921051206ac9390f763c9d8295372764e4cb24a274c908a8ca3dd1305d24a5249c947107194524e913a4981ee4897a2641cce9226274b33149f)))))
(br 134
(br 102
(k 7 17 0x2564d420c958954d45782b956b28438aa18c539b2256a0893292172a39211521b234846d310ea4549f8ab0a92044c53515313230853898a6a0e24ccb722a1a49f88a0c620440d310a70e26c93f15c094228548d22928a8988aa26236457112508254929892a455d3526e28e4494315313246c818a927ea782d892a082258933a2552132426a1fc1745389518ca984795222422caf3245a8b316e314a5)
(br 137
(k 7 19 0x27e62992a094315213ab28909129b973121584ad85eaa20bd27c498af0ee14d4dcc92b66882f52120c20c87057a42c382ed21137324549731665b8aa93f30e96832d211813255f0bb0498ee9b88318e1fc4e8b30c72649292d1150872a24dc598ac95e9f8acabe9a9b20a54dd31)
(br 62
(k 7 21 0x2f4d911a5ca2a2543494d16a7889911213c3584fa6229e3a85e9354b43c4a5098972818815643c4364cb907564265653225243187f16e05daa2aca6a4c440a8a2ba2d4d10a91710429724d4f135a29ec495b2ca1444489a9a21e23654d564408990f129417220ca1a5a1727895f13a1472f4d928a46d3121c292364a90ea254c9)
(br 144
(k 9 24 0x36a33ead82eaf22aecc8cb08b21c818c48c4a8221d2d0c92068d8adaba5242dc4b4a92ed412862d46284593e17aa888304494a5095f0895c42ed4d0bd5248a84ad3f1762a4d90b79512a5550a893e6882e889092344b094d0c491aab95327e11a8a9413242e2b78625571b26cd59286454a884f97a57cdb8ad96f25ad384187128613e238b7504325331575344dc648d931663cb09b717157ca6887286a98b88c919b4dc59b0e112284b787108b3146c9432a283a9e578a091b27e1a4810a919209f634a504f97abc8d9065545310c929e02e9b25e4ada8a468aa8f24545a8af8ea29ad6816aa68b71565454f67415e27c5d8d91743242e91a5742486292b2aa2dc649495345aab206287f1755922a1576d54d16ab68a914517a324810c517a52829408b50d592664dc9f2f47115512b234688a905d86b1a24687366c4484694a1a4851751925445452b4c42a261cd497f2aa60cbc9152de4c49bab2be84292b0851422a4a497922a468690a12f462841c710d65149f085294514c9504b9)
(k 9 25 0x1764ac2566ca6a4b4628b720e2245494d2aa28aa48a28952aa0eab08c52ba5bca69152e21441b226a8a90718a2dc5295e17c928bd0d250868a5a22aa488126240ca386ca9e4b49b93f29a41d352920f23692518a5745289f90a5144b440d312d429a3c9a21428a8ab1325c81724394a2344085e9b2254a915109f92d24a439521fcc08310921b49b96f22aa082cd2b05090e0f24d4831a22d4548992e4398cb15624c504d6973254408a3862a5625a3a87315624ca512b04398e5c4399450ea2ac6c8b52e4578a38d63382ea5b9511b29697b28615c9a8b526e57d3113729e5fc29457a8a26e9589b94935aaf83cade0f22bd150790792954712b15e358e386c91561c2e54712a1dc5384aa6e9f81e457aa29893e16e4c4a881d4b91312f5350955141e41e4364952bc2bc4a8a128e294550da1ac8d0bd1721b4638b528e1d5151025d9e2ac822a6c94132e31c5b90728e438310a2344408610f24c48d93313a2e4c9)))))
(br 138
(br 122
(k 8 19 0xa18a18af957564b11496543643f972286be97917a24418c3f957292a082f4a1ab2a1947316574bd89f122b099512b6244f47f0a1a8e4c8aca8258cf11570712f43dca08469410b1256ab8ab5645854913f19c52537081055aaea086732a6c8ce8ad61d4304aa865bc568aba824dd8914e9085249082cd7527e6c962594bc8d117ab886889e85ea92132aca8e3345788d0fe0d25d85ea422742b290962132485551412b42e44e8ab1065945ea565ba8250a4263cc387713e4dc2e91f28e57cb28a1a7e4aca49032e23453908d0a18f7484b88a702ca42468b0a922544c855d2114e4085545689f2c4a493328e4b4b91211665b846a06ac9651a24e56d)
(br 102
(k 9 27 0x22c438439024dcb10b0962664579b30d2484a2a569c93715753caa86528e2b4b912b2e2204c7206254276515392062424949691f27a51c81ab25c44a8815045ccaa93d62431c4d52b23e3dc9f9370ca4f4a79950ba1a4a39552e2505490a728a1fc478a10b31a418e9591a54c584832922b5650348ab4ac5886d22620c8d9473121cc5694126449846859962162458a18c611a4189303994e22c4084595e31ccf8930ce4ec89818eaba564b49993f0e6514b198727a24cbfa9e2e22c29c90e2569ba6a0ea4ad2109c91a58c3389b95a242aa86328ea09b215a53c2a64587f0d625440a5624c4e44ac25659972254d1aa629ec8856b12292b884ac8d1062dc498abac229c5844095a265654d424c17b3605e2e45b8b88e2348a9a4274811e5682847122c318a731c5885389d09931cb7046cb722c950951063983895e0a711e2044ea6a12a348911422bc9313514924229c4a8b723e29e9a98e183282a79160e29d8639354fcb18af12126a2743f88f0532845c899114588508a88a127e3dc8b1222c42bd2114e1ad2b2ac2822e4aa9530c718d4f2664ac9295f14f5245053b2c61424ac4aab21a4244b115148451c3f9162bc538a4ada8186382f85c8790be21c3294e27e21cc722ca787f0992dc2e4631621162985148192127a46c8b0ca358459021cc4785792608b29c95234c9)
(br 137
(k 9 23 0xb708117319258c9c91f0b29b24e4a89411423a5454d495087274b08b90af32e2d4b08d90b72645087d1224e42bcb11720aa4e9a22a22dc8f93f08316e1dd210af176a08cb0b123cbd2de27c11e5d8908bb2bc3f8630be2d4ae8d90c913e3985793215a3644c8a118a2d4579260c91cc6c97a06c926398c514223c81139171324629411a44d47d09f2e42da388b88aa58c325510714e427c9916f17c3487d06f2e4d103b9a25ba6e1721422e44d4d11353644d4e916e1f5370ce564b3053d6b1a2a8975286634aa95d0b8aea5852105da9e7492d2721764d4a08b98ad4e42b49916a1d259874a5a17262848a420e268a7e50cb89552e65ac8fb2610e2492517220412221c4c9065087d25a18c3f8b33642e42b2a093d2f65ccc79870c3a9ea19253248f89925a176484319b25e8b5a76051504a18e91922dc6293b0fa2645ea6e0e920c1ccc90fe4dd6f31c17a1a57911a0af5445089b97617641868aca2e25e9922d42f5610712643189c8832e4264594a893b2865ccc927218cc7a821fc628b71210b94e4b109ca7e27e4ed2156419263cbc8b90af2c5213121929d99d2e65944c96357c484599351214ec969733a4f7)
(br 92
(br 172
(k 9 30 0x20d470aaa9e51c50c389b24947482ccb14e431c4fa6a1224c88207ba7214e578a798e2648f9570c558c411cc5583e8a122caf9031021e4870e658caa86b24a55c5b93910a2d427caf16623c5249c9ee0b0a9e2f47b93e1ac3c8852de2dcab95548453ce91352ac2bcaa8d92ae1e4a38a38fe2dcb114c5d451d4f122116428990e226a7489095626a9c8b5a3e494c90410b511a438a710a23c2885e92213e3c89910226a7484c9ee2c4ad0a08f72422cc4115a15aa8856a6a5d820ca989093e5e84196e40cc487f06d4e41395148b17a57c2990313e53d3508b2042f4ab9b21354e56509915112265c358532fe3dc5fc9f22ce90a71ee53c2f9a716e3185b8f72ac2343c95315e5946c86313f4843789a95628e4f84f8fe5983c83ca72484a384f8af2ca4183c83c916a98908791d21b4628851a429c4c8a12dc27c7f05390e3dc630f715e1ac819566483f8690ea26a2bc8d2ec4ec439550c62f40bcbf85f3dc3588186929c29cd915a2be15cbb055aae578b72c52b)
(k 9 20 0x7b97a5cc5f52b2365b43454323e4943c4a0ac22fa6c84fa921ee9c8c887b973504dc86894121cca92523e1a2a499208a544be8ad2ba3c4545652c2c481049915a4849296123e364264bd204544509211221c46286d272614e90612a63c49086c93e504818af1432f446a6a28226a365552babaa42364c728e2dc4095a0b72b4d11413c432456aca10e4289aaf226aa489585692b594594f11494fc2dd53302484aa9d22aa2c4a093208754c10e639372de2c4598b728aa09492ca5e854c81962524af951306574628b29532ae504a186716e31d350912f4908835843c4b08a1985484a099b28e5959508d0f11160e26c962654569210b12ec288588d226a648831e4162584b318e5542c4d92063445e88328abea9e0ab91a51463aa24844e4ab9214d454453ca48ab26e2b453a6a2c4e90b126e2a2909572cc324ab84598e484c50c49393243a5351e25d45152157c1ee574638959d24dca48f114f484554c519d5048b50c4d43248b12b5f492845a822b4bd0458458a6958bd0f24cc2744294528e67c5e9661d2638ad2dd3b))
(k 9 23 0x5693d3641b43b89a845a42329392b22e63dc2f95714e3991b1352ac282389a21064e8b7324364f10ad1925944a8f718a2442be788929b2ac878a921ee8d8b72f41344f468a561a2a194912a3643394123e4fc1dc498cb21caa84d4712363246c9414dc16ca708b2dc9902fa6c849a426ec62b0e398909562748d89085d8c39963664190e0ea239e20d928a9a9492a2a082a64d4872ca565872825bc5591b3241c427c64d5f2922b53517a5f4a08288560772343888e29262828877324544459350fa398934dc196788d127a242648ce10e1dc3448b0c9154958a0ab22f44e96ea784f0565595512224c598bd15a3240795f0712a2484171484a4a6a6c94119250d3713d0774854508d1925384f85889915c234a70f152457c771944d4670331e210c2d8731264381669b8f14d4a18389564e4ac88711c2aa9b92b1420e2648468ae2b41dc650a126e558473dc0f734535266524818b32743c49b8b59921e2588f72aa1e24ac792721664e98a12b22c504ab2dd3b)))))
(br 120
(k 9 30 0x1ee244929910ea264688a08bb4d42ec7b9d2534535394c44c53d2e251c46867d452762721764a89f594bd87f1222d4f71520f25c92b13947c5749d18a4ec9e933236545351352ae5443c96d29a31c5e8952b2ba8e9067ca926a3144f987514639572b64cc5147312b5749e9431472ba31c999570a92ac7493d1969d8132a2a6a2d69daca2b24d4a19a22822669a9ea26a2f4a0a929687bb162b2256628911ee17a9e895a721c4399512f657c4195311a3d56314912d4d45259b1a25443b8c731a244b18991d2234b895353d0712509f19f4ac5789597658c62a5a16a40822d354ec3d4cb13547c5b853caf2a441d531072f4ae8b32c49f856cbc8a985d98b6244f85c95229a2865e95ea2933030a8ab68a295331e5fcd499d196524428bd32e534b6a820a550c549121b23a87b90231250d2d0b925a55c4998a4f415ea293327a18a52a6a1564b49a9620b15b44e5351712042fe154af10a24c9f19f18c1cc7f0b132c5a8579352f45bc2bc46a8215c234b10d22fe4f82f8fe2f4bb1351351625789615ec583888b26a6349e90e1761729a8bd0cb2c4c5abe7aa0e4fc27ab882824695e2e42147aa86326af8c50c3ab69aa0e13d2ec9a9062a650c8d98d33665caf8c516e3a85a90212d5bccb94318e4d49f8b72ae28655c9a8d12a665cc38b718ecf896bae6ec4385db062cc5bc830bb4cc50ca093f25a3d4bf9972664d4d929495a9e14d54c9aa624ed21)
(br 100
(k 6 14 0x15a2ac44ca5091172508cd20e312a4866aae1269d89f94718a2dc9b93514a55d250a117a1fcabaca2c4122898c71562ec389491161fc4e93e1228f92b)
(br 122
(k 9 31 0x2f42e48d162554344d08ad0b92f4588588d619ada95d5649e81ac8d5242f42b4b120419a408478ab22c4989516a3f8a0a720cf8812945e9722d422cb119a448ba92d28a4f4b8b1217a1722c48d27a6245297b2921c4af8792442c45e8af2721621eea18af564a10b90c4a6ea084685e9a2504588b51371fc2c5870ad55453d5b14f2dd5909b94a9c8584b117a4e49b858b125b4ac8cd5c513484a69650ad29e2cc5d8b726e67cb92ae32c248a9a660b2aa93f1ee0912045d889aaa1ee9b86511e30e5c8bca663ca424acb18990515211075655b2ae2dc478399ee4fd391075949e816244cf73449d13952422c9993d3353512d1133451f09fa6a2cc27e554c49832b64f44387f29e89a8257c5594714e55c9988b13e26a26a162279412ae398b302c44e54141cbe8ad2fea192d2aa4d4599720954d54509316a408a70b319455a42282564b2a561432569094527a4e54908747ca69b20b927c57d1317a9289c89c85b5592aa468afa924f4555414844e94505c9625e86caca256a680f221d5928223c8383c8ab9b2458ab15b244b91613dc9e89515909f364b192b0fa588484b951410e589961725e84e44998f484b895f2e6534b1925256554a085150753c9f91f2ca4f4af0599ee4e85992115e2b4588792566689c8f729ea4a6a27a13a588cd2644e42c5593442e42aa9094541d2d28e818a78ac92b15aab94511f29d31)
(k 8 35 0xbd505813124fc418294bd2ecb093903f97244d4d0872dc3a96d18a5443145bb3a2863158f0d923408f2946397a2ac364b90a51722049f13f3025056d266535550b929aab85299a32c5145046298f2951b063a9a9d831d1324417a1eea0a26226669332ae4ed2510728a9e88d94129a51cab87f27a9889913b1b258854a3e1b21fc9c91b2ae4f56505ec7b9b232c98973272544b2a2667c57d9513932a1f46d0d953c5fcad93d1ee594589730fa1969caea1eeb187b94f5b49989c91b514ab8544b941c2e6899331ee5b4a294f2ae41ccd065aea4fca28ab11655caa96327a4cc989512ca2c53b0c747d3509a8c513f30e5bd130bd5552119a29e8d9472c614526a9095529a314538b72c6544ab94754c58890a761f4b293926227e8f8994b44c4a796526a55c9f92d29a5b44189f23e4ec4854552421ccfa561394d559))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0xc02200c000000000000000000000000000, 0xd00b0000000000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x802600c000000000000000000000000000, 0x40d00b0000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x802300c000000000000000000000000000, 0x40d40b0000000000000000000000000000) := closedAll.2.2.1
theorem closed3 : ClosedState 0 238 (0x402200c000000000000000000000000000, 0x80d00b0040000000000000000000000000) := closedAll.2.2.2.1
theorem closed4 : ClosedState 0 238 (0x2000c400000000000000000000000000, 0x104d20b0000000000000000000000000000) := closedAll.2.2.2.2.1
theorem closed5 : ClosedState 0 238 (0x2000c080000000000000000000000000, 0x4d20b0400000000000000000000000000) := closedAll.2.2.2.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1.H4 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, true), (135, true), (134, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, true), (135, true), (134, false), (122, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, true), (135, true), (134, false), (122, false), (120, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, true), (135, false), (134, true), (102, false)]) closed3 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, false), (106, true), (136, false)]) closed4 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true)] ++ [(115, false), (121, false), (130, false), (106, false), (103, true)]) closed5 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H2_R1_H4.result
