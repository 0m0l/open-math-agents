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

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1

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
    ClosedState 0 238 (0x100000000041014000000000000000000000000000, 0x10100000b0028000101010000000000000000000) ∧
    ClosedState 0 238 (0x4000040014000000000000000000000000000, 0x10150b1028008000000000000000000000000) :=
  ⟨(br 52
(br 78
(br 109
(k 9 27 0x959314cc7a899a7a2ac9692115e087a224b490a6e6794311a9ea5e54c9098546c4489d9ea51c3e92d10a4dca1899a824ac5bc8794713e4bc9894f4d4499ae56c13343c9a96e5d461a1a27a4c4a58cb09e9766b8cf28627c5791121a56c8f12b26c13123c9b96b24e2d5471825944a8a10af2d659c5085098633c9693f24e2553d10a2ac304cb2b626c9991121e15e86a062362dceb01d50d40c8898527e4f47a93716a2dc6b86591116e9a8bb2565390d12a4d4a388b0f62d49f8974cc7a82dd330a616ab999e21c26e3991e53c28e5d88f2b6818c594710a1acb990d2b64987a84799ea18254cf24419c5b85329e2444787b28604b91e22cada8e1ec1f9330d65d8b530c1cc998c326c35c4d93f25e5dc4692710e59c3e90329e24c5088f28e4d4618bb43c2aa2144a9354dc6189134c2caa390d3042ec4d43d94e4ec4689321e17660a561ae2369b92b0cf50c23d0316a176618d32bd1713708f30c87843c7a91e29c4bd172ec4a84f4bb1a6508538d61864d898a5632c32c4b8851122545088b0f61dc9b90f05333d2710f3050b)
(br 67
(k 8 27 0xcb0c346c908959764c45a9ae196538a12624b4b394b0bb4846189311a4fc8385d91f12a234be93529659460a2e186938a09560c632c8f95e81841c8b9869785d96e19627c4992729645c5b94d11a694a996523626d0d0c329659c29c83a7a4bc20614e9ea3e5d89e96e7587591724e19650c7a89791f4ad470cb46c30d4f16e4dd110bb43c24e889072361f49892d26e47c9789b1112d45b898a1e6788b8cf18254c9890d2ca444958d70af46c45c6b8b72eca59a619e2049386f11650433cb512a28475861a2e28255833d6b34c4986086a8a12ac284b541c2ce53d030ee24c4a91743d0b)
(k 9 26 0x11119e818969a623e9a91b22e26c49d0711163c4cc9e8af28e30c678ab0da6b8678ee17634cb70bea4e33c3691b23e1ec3b8d711611e47c354d714733c5f48129a194bb0a70af33d0707d28e14e6796a10329cab0cf1a64986191710333c8f9332361947aa2221624c889960cf41c9993727a4449890d2dc1025381d4d719e5d86195e136699850ca1ae5a841cd723e194b70cf22430ceb0812140813ac9594e2dc14e8b9ae41c578ab16a1361f46312b07529cd306994e22e6b90715e2ac5b89e30a369aa1aa2ec958d7116194818f532c4148426a619071ae87832d411aa17c3794f1a62845388b0ea4bc8b8298299a607e45c938af19e29c659ae3d44ccd514713e9e8672dc9882dccb43c88a2212c9995313e14c6a86f0be53c6988f0ea43c4d88b2764bc498d722e818a385b9a64bc3e88f2562448f8ab3ac40c40cd71224ac7596a04fcd28a14cd7d1aa1bc698932ac8791711e1d475a164a827c458d303e95681853922658d515e20624242d0730c2bd1b0f516e8b88f8a72ec2ec69a5e1022ec6089f4ac266618c112647c5b8952362ec8891743c5a81569988f0f61bd0716a22c4d89090346c9892d21a4ac698c110330c30ca714b43c43cbb0c34bc30c484bb1331bc4983d96a5c424d4111a594b590d1334d44352f15e27c2d48f92a8b9ae16e4f42ec958752aa25c5788f0ee5052108132c4f49092f2564f8d30bb0fe2d45b91b3041824fa1a16a2425b91609f4cc953ac6b)))
(br 198
(k 9 41 0xa721cd285912a3a93d012233d7d2bc418a1254750fe2ec558c351c254931e64bc0a86f0ca236b89650724b4d52624442e8858bb19e06848a4a07a268128921842287d102534a08850858a70814bd3108a236958d5095a1623697a9a28e4acb1a666b446c3d52f5c446c0fa859b6a088d92b14e758f311b24e8387989ea068f96522e1b65047989b14e0b71ae6d8af13e09329c4b89f33c35cc30ba26d1711b4cc27ceb13341c3ad1f4942fc4ad27276256978db05fb4a58d330613d44888101c90247d651ad1e635c4bcdb2969e86b92f40d112d44f41aa248592848d02847527a484be9172825347a8450ca2344294e4489e829d892fa4f4a08db35a4a9331021fcd288b8db4945c5850ba53436d6508f97e5d4a795d24a4ec8d90722e3cc6d9221250ca5349092b0fa5384d1562bc0674842c8312763cc6590f34a2bd471d46393d23622cba88130c11729c752dc24a53942114222538bf25e50c798590fa59ca793b2ea41c5f51f2ca554a09252d411147cb517e1f4a18f3112614aa94102bc6513e8b94b27a4cc6588b1022445f8b723e3ac5aa4a11f2b66e4999a52fa2fcc2a2e44481a4227a22863caf2aa31ca6a1e5d88b88b8b74349e886a3613e5f84bd0347c2ec6da1e21e8899e6688894124a4c4998b702a5f420840d712aa494be96522e0f45910e5344688f07524a5d89e9362ac2ec3e9aa174048f510b114174228751840e845c9991f26222c6391a1942e8cd1062fca68f50fa164228b71349684985b9362ac5349f2ca4082d47a88725e8894f0f34c429e409112668589597e41c9694124a16a4cca092d09a8b8cd29c25e8b8929b643c35d3315624a8d86b9ea22e8394d1e611736c6595311a27c83a8215e22c4f8c71ea4cca6a5a29628e8f93b2b6594668db2828187a92529a1753d22409f3ac5797d20646c9686712e26c4992f0fa43c4ccf31ae31caa8db15617489434c1)
(br 178
(br 96
(k 8 24 0xf507f0670a720cb51ae3ccaea7a46c2d5170da27a234bb06d16a2684519a36c29c9304a5041b6578ab0da27c538b51754f52517e0eb0a747c7987997e18e858208bf24c8d82dcf325c29d2518613d2fcdb0a712e6b96a01429c4d06a32c478504312ec750ab14e8688796e13e8b94b4d451c4951f0a62ec751032bc8d81d51733427c8713326c4d48111b20e9e82ec9f13613e1ac4091b21e4cd1f44413e5d8da1761b42ed3d2828583098e0a70a72dc9f0f320c3394521e40c578c71ae5550d0a722e2684f88b95e32c6b892a661349390d0c222c4d9b635427c5791a0b241c9b91f27a0244090d2165744d80d0de4443085d91a17e369451aa4982ec8f88b266368f3106354aa8db2ac89)
(k 9 31 0x12512741c209432b646c23c5d8a11ae2dc41c4996a52c35c8145c17e5a99e42c2fc4084881296a1ac16a6686b15e3a93e20e2090b2065151f0a110a4fc9391b08a2bc558b70669223b8812224480da5099a2fc268650cd17e2446585a92e284750928b51a646c6599a1048504299a4489e2ee49c4cc5388f96a46c93a6a4fc27cc7a4a53485a5e0cb16a9b865a4a2a645c3350347c6788fa164381ae5a85aa3e23c429111d4368810cd284448818cd33c85816a538ea24c8784d23626c578ab17642c6b97e1848b05d89a17117652c508930cf1ec8d88d90227c29c874942987990a17675892a1e26c13692a665a90312242c2365dcb524e16a8586599a236978894442154128a6d851c558db19e30ca095b11f42c9396a1b4a29072ba224c704099e40ca08c318e7a813e8f92236cad8310921ed7535a4cc498411d451c850a75044d8811561840a83a84a31c29cb706a1146790b434175124a10bb1944fd1f1222ac3094119e42c818c726e5147a88513323e42c558c74348d08b8831364cc8d9352d48195d17e1b4458f5112234a29aa19a03d9b6b78670a23cc9f9ae2bc5f89b20e1b69aa3619a8f81eda931c19e8d90b222504998bf0f44bc36d1b6b44bc2511f194b528a14e2286d01dc7589b46ca393f2d447cc70b559c5b8cb11e1ae5089791f3cc2d5071d447c8590728223c488ab30e4cd271032245d52515d2824948d088ace0833ac9a848a0626e99a3e24e32cdb1ae26629e939e61424489385aa164bc9994541c2846d282234ae92527c09340c998bf12247cb53553d))
(k 9 32 0xba92750496a8e4ec979372da174d69a5266114428f530a5148f851ccd25e53ca294b08a3d49386090e36c126608f32dc18e60860a3e494af04b06999a14e8196751c59d731b62dc9d8539e652c9f0a71841a6669032964bc6d8bb0b635c308f54cd3524217628ea097d0ba46cad9221411e69290d23449c9591b25a504909071222154d0165351228b9aa1472d656c578f55d48694d0c15f4469612662451112f0c14cc2586111a214638af0ea2449b08b12a2bc4690318e27c908db1032ec6b8912ac3d46a92d122858be90d0cb494a694219a494cf13521635c838bf0888ea2ac5b90b02552b0a479981354a7042c2926a959a52ea1d4c31811764982850749c7055d0cb11430849a4a12247d21030d352849f84511649c9291f1963ac3090717e24d1b1351aa3f89099e0bb24a50818e50ae2484889265743f90b19e2443084520442d4d28207b4eca088346c9b9ae26e5083fa6a4fc4f86ba5e31c58c4589f4ac4d8b697e25e7588194e16e798b8a66282c09270bf07b1d46e46706b3541aa9092b23649c8130a25449ca142c40c578f31d646c5f8cf24c5c4c2a4a0c742c679211ae8384d4c72964ecbb92f16e54c9991b1ae2fc27cf30c71062542ecd740c0955d57142c1d48199e5b51f2d41ae36cc28d50db29c758c715e2fd3529a034ae8450c2504890a294233c558bb35a53436d251c1574a091a2e205395727cbba3e4bc2ed4f2669a88891a0ea678baa8226a9392124a2e22ea8f9472364ec9b9212ba5b4b1a0e1e641c4788930a23432a9a514cd0a701e883aea615351aa51492a3e4b431d0b29a10721640a4e2068d8a29b626a354999ad0816f4ae96d1ea8894109a91129e5049d92711621628e8f92f3ac8d8889e60bf47c8716e30c6d8819ae5a88f1763a8478d717e1d440cbb1b423624a8f85d39ac09a511a3d4a28d51a5714ae96d29a444858b4911614614495416a4893053d))))
(br 36
(br 103
(k 9 34 0xa51351dc1d43787b3d49ba2e0c28d89b1562bc2451136c0c26d87723e8783b89b094658244a714a2bc558cb40c14a328721352d44d09135c1845d0a683a2bc878a689a03ab28b288a0c44590a14e21e52aa217e8689285d94a114129512cc21ea385d93663831c5d8bf0612cc1881d2946587715e20c428a22ca41c6d90b1962140481d25a4949f0750b31222ec6506a1348d0bb16a564a090b0de25e558c30b52cc2ccbf1351446588529a27c2688d19a0c4228fa1b413e6390f13635c418bb1661662ec358fa10e40cc68438ea25e1164385212e2acc687536cb50120671d40523383113e22cb513c0c45a8771362086d0d70412d48509aaca0e83a94d03390e36ca506a1dc3907510a4b42cc5a81d1b632c3b89b594910478b510f2dc658ea23e4885b85a2ca4286d06a41c0eab212526e35c5451125c3596d26a22c489071662e820a4216a294599070528ea1ec9b0820ea1c99a01a4684d20407525ca89590db5940ea4b85d20e9a8539165a84093e32c5986d24221c1d48d0b52fc2d44d0972dc578b217e2361ae488c711e41c21693855a3647cc2a06206102859662061632050b08146ca08af16441c85875194b528a2349292d2421b53d03b91b4f4c694522242c8b8bf25a4c4429210da1f41284d11a544d509994a12f47c8b93f12223c6690724e4b445c1748b2bc888970ab29c6a94b40c23e5d8f525a2150b1414f4244bf1072dc15e6b845ca529c5f8911562dc4fd372165449e91136c15e6d91f1564942bd0727a1644d8810da1dc4b90b17e3551b02dccd26c2bcbb10622245a1e32c89)
(br 133
(k 9 38 0x1f45d8b6504968f521a5283f1e6544228772aa514418c30638c318d36ca720e176479021a6222638f307e1dc41945186328204c7186504850da23e2fcab0639761dc5590726c1763a93e30a4b4998c32aa75818e1ec4d88b63433883294878869763ac798ab2aa0fc3b89f186164970a88c245c568639ea49c4194517e3cc3b86d0b225c4f9551865989089a0c236c6395d0db544269850c7444ac94121a5148d052ad65749988d2fa36c8691211236ccb09094a4449694d13e49c838cb0ba1f4a08c32aa1d49102e88514aa894534a534a10a68b311b1ea4b4418d306c4894a41c8f96d21a6148888885290a1f48184529a18e4bcd199d2d28692d1ea0fc3b91214a50945052a22a88cb06130ca0b9211214e2a263891284e490322e4843a9aa0bb1371a61a69793322217e939510bf46c284b34348782fc428a1434f31ea354a515632c618ad5942ec6990724213e5f92b1562cc7a8c714d3553d040a223ac5596305540c4582ccbf2564fd2713d2a21ad1f0db46c5950f06b0c72ecd51861b60ee87a62098a3630c4288116650cdb22211136ca38911162fd2b1aa47d8d06d922a091712b41c186599e65a84384f26e256ae94b1062eca791b0c349c4f52d0a724e449330a718620c598bb25c3685d1361968790712b2fc224db1592ca36cad1891ea8b84497522e2cc6d98d2caa085a8c71a632c5f8db1761fce294d11f1d48792d0b5114a092b022094c288922e1549f13d0bb1948d13d51443c639a50fa15a7a88796a3544694124e98829c4d8ca2345986d06a6343e881434c1)
(br 93
(br 158
(k 7 22 0x1632d435d2f0ca2345788d99a6d85593e32c458a70db1ae47d331634ac7a9451aa31c13e1026089711a46c304af2b28f85aa5627636cd7066a3e3cca714f54400f204b511a19ca128a25e4ad5d0c9a3e99859a82818888638b32d453a3e5149989b112408a10a7304ae8af17e4dca68b72827582fc8f8cb594508b31d65646b95a15a90925)
(k 9 36 0x43c10e9aa2e5d466d1b09090d5045f9b908a694b698529a445470908f319a46a4a2ea6388b93e26a9b88b9aa15b236c2886aea494a093b28a9784cc4f88d1754bca528a3549b86508a40c6684bc439d64949d94f1162ae6998f28a4dc3349119646c6390f22235d3515a8f816f45d3b5f4b69852aa354a0828e5fcafac631c7a8b518261ca09821843e85d19a26c3d8b514a2cc409b935a62469a3615b4ec95ade8b94b1424cd25141236714dc9ad2ee52c529531a64ac488a110227cb793355c978cb15b43ca695915b266494658d32422ccac8c72829884c47508a54cac9431223d4c29412aa29e45c6695a55c979331822846a8b521e81835c52a2e43c438cb18e40cac852a422ee978f34443cc4953b0ee27c639691554cc6a8b52ae25e61463a2232c959310b746c878a788da5e114d196d1aa614449432564cd0347c15b5f46b86ba1e5a4888c71b923e8b941294625032b25d445d5510313460a1ac68928ada362fcb69592220db45c9d88b4cc4f94f25e32c444c713529e634ba96911631c9286997e46d1f09f13336ca596d27622cad94318e32c8fa1e08f14e4dcdb26630cac8bf2222ac6a8c11967a811e2bd632ee5646587b1aa9a8c12b62ac458c311a23e4393327650c36cf515a574b392f40c1a68fa8a28e4bcae9332064dd4104d9e625c5f89f0bf4cc284d311e1425b8509862b64cceb08b31c65899a061a640cb388f29602927ca38eb106134538af08a2844099a19a438b198e2dc3cd0f0da1a6468cb47c1364948d91a4445986a48d0da26c99a2e08a5b8bf14e5549a89289a334c1435650f30799823545a8b318e32c9590e10e759111a62628187994f0eb4acae93b1bb4c4a28b71770c13cd0f1ae4948da5e15d4dc44498a3613e9588d0c149453892a1a3d443c8693725e3cc5394a2224acc71113acdb0c112f18e36c658d31e68886d12f4946a97e23e06140d2f2b551))
(br 83
(k 9 30 0x3044899a2244588325e8b9271e632c32c7597e22e3cc838b51aa5acac93510d4bdc91ae3d46352b1031d69e88190e2b445d2d103544988698f322e57cc497d1ae928a698d2b257c2251730a5d4929891aa9085aceb4f4a594312e34c8684f26653c5786993f2fc908af99a13e638d74443cd03063a06978ad0c70c74bd070d32dc2cd2506b133182758b29662968186690e25e7983aca518d335210d32fd1707594f304658d317e1f42fca51aa23422e4899a0fa245071652b440c4bcf335d5947c1e63587997e56c578979ae31c4384cd032b6294438af17e57c5b99a8788b8b71962fc5788ba5e544638638c340c45c445030b24c49296a22e569b617e3d440d3d2aa3cc8681b64dc7a8d545c9ea665756524aa084ad510eb29e8f843a6225e9693319a14a2250d13549c3cd2529a0cb40d0f0b1a6a56c468f529e4dcae94d25a49c9289a92724a95a7a2a26d89e9aa222435212b227a30c9792141c8b8b6881a7aa081d65f8cd19634c6b91f1e621abb9126246a93118640c87afa0c322e758a511a2ac45c3ad0723e4dc9f0c6204a18ae98e4f4978439e61e6878698618671962bccd0750cb2046198223e56a0627e2c69393325e32c799511ea4f4db5942568b88d24a20445cc11162dc494959ae2d45f8ab103444658619ea4f4988d51031a65b45b93d21a83881a3e28450c869672222425588327a2d4839511824948f8d517e2dcc58d72b697865a1e30a44428497a3e2d4528b724a2568b8bf0b536c87860a1a354f363547)
(k 8 22 0x6508a2fc4684f95ab28c684a2dc4bd511163543347502288717e3a84d30426a928f34f41651113d0a132c638bf0ba1425b8252a21ec2044894a26a608520c15447d1d63ccc11562341bd031ae34c428839032b43e89298e0af1ac569161424885b9aa15e528b58c74840de51c5595321e25c9f24a31c4597e2421031bc9993e0ea6089aa4a3ac1bcbf18e6686087595e14a3ac6698e2443cc5297e35431ca10d32965ba2e448528ab0c72dc658c10b725c35c4888f0c725c2cd170bf0812dc3cccd21e40c40c6b98e528fe308b5)))))
(br 68
(br 133
(k 9 33 0xc728430410e328a727c2689311a1d4c108731d1f1ea5556510a26c488950d49824e85dafa2ac25a53cbc88f29c9d94d1b617e9394a12d5acbc8fa0c117e5f479a4e41c5d955504435332ba05d94a36c9792712e2750d46c04e9761e69795510a28e63aca174ad92d12a8697508faca2342e8db2ba5f4c130a2ca5e54509d14a2fc2e8f312a5d5411ea8b851d172aa1f43589b1422ac518cb2ba53c9793312a514be9652366a86981b48d9411d4969854f44a97d2b42d6968ad29e45cae9551b6254a297d3129590f043d3f29c4acbb2064ec2fd271564ccae899a364bc458d5093049a3e50c9d92f3ac65895aba284c705f94e574358cb15628c5689f2da3d4b188fa564ec9989d2366989792721e4ac7a85398e6d836cbb1822fc868fa888b582b57922e5f94f25a1a6aa9332ba504a684a8c741c6d8be94111f554cb0b5a3e49c9d09d2f245c6597612d35252a1a30a9ea420bb4849694d10a504838a326e36c2ed0d2ca23c5593d12e234aa8cb0bf27c23e5d92110e3d44a8850cb28c4844a92714636c4f96721a41855aaa4e85f8d529c2ec3787d20e4349e88d2aa184c70c743ccf)
(br 103
(k 9 35 0x2297623607e3d48792d1161bcbb0b61dc43c8b9372bc5049335c9284cd172068f836d1707f40c2b8931172bc8690624a2ec9f09f26c2ec5b9a623c2bc2bcdb29c47c5d95624246c69a0e0869ae26ca786536c7a92d1ae5b8332963d4909430be19c4186513623c46ca325a5d8479a64f48f8a715641c36ccb0a327c4348f8a50de48453c658ca14a8b88514e818504db06f40c4f91f19649c8790e09aa066b8228bb0a28b890a0e09a41886a1e14e3288713e28caf2740cb1153507e20c338a304a1ae5582d2fa0e49082dda93d46d02ac35cb70b747c4d5a51143380d0cb20419c2883a6b432d7d0ca2aa0282dc57a42c693a1642e8750db2221e93d0da4a85d91f0ba4cc9785da2e2ac9e86f11723c4285d8f6156659250bb1f4214a724423c9390323e23e6b90721e1f436ca70bb2ac504cb24a5142c87512a4681dc4a95e2dcbe94d1894341d53528a21429c8380cc8fa5e5b94114126645c4792f40c2b94a0572bc6daaa17636c9987d14e28c9f09f21e4899a0d329c4d8831764f42951f24a14a2ec47d0345c10351c8794e1ec9b92727e3088b96e4442bd070da2acc70518db1768d8cb11610a41c9684d2221dc5d89f34cbf02944f97e8390327613d40cbb1462068884a96e31cd5)
(br 143
(k 9 31 0x52cd328e5ac9f92129ea7a6a60cc59a657ca99ad1265e4ad94b10e13534d172d626a22e4d52f31d030819aea18a388ba5e234438b72a622ea593f24e59d650bb20648456a661a64357d06692f4d46396b1cd24c56a7a49416e6089315e2441b4bf15a484b192b2d621c4f86998e163165434d331e21c90a2e838638b721a5f4438bf13335cab1332425d51106994a5942e9a528a2844851110d3044a8d526a59c9e8cd24a9d8b28818b7a661f440c8b12621c5f84094e095163334a88451161ac4193e354a995b2864ec498b717e59d4712749535165624969212226582ad6b2763545697911a2ecc494f2224bd1b04f9632ec21c2049286b26620ca58ad27c4e84f94e41c168254a725e69843956174c101bd2f0c625c668c110a4a88710d2224f95f0ab22cbf0a79331265d85d1422544b9aa15634c8b89d1aabe817ea7976116494af117304494ab12e14a538538c102922c428970c24a827ca7334c70569112d62fc9f10e09f29cb5abe29e8191b1aa659d60cd2066594b11a59cc491143c2a64fca39272760bb2b49786d10249c9593b1166946bb12908baa0643cdc84dc494cd54c2952f147714b6857aea0eaaa8d72d272446a1a5441693349b8d714e1ec9794a49c468ad0bfa4a8baca10d2ca1d4879761f4bc9372562ac5388195714e8b8d710e2dca10bea2e4354506d28a234aa85517e1744a9821172fc6352f05a5ac50a5a206658d50a70bb21c6695311e24c2dc8194a49c558d715e1824b8cb092976508244cd43c1471dd0d28a3544f8972fc2fc54ccd25e8d88189f22c1ec32cd5255351651aa0d64f8ad28a254d69531354ccc793b27e4ac5b92117e4953d0b393e10d254a710a4ac4fc99a2e22c2f2aaa422ca4689116507b2444f87d1022346994a2662a227cbf2ec5d4645351224849ba7a1161f4a1444f3)
(br 93
(k 9 34 0x29e959632da274cd87d097a9e2dc6aa3650ca596719a2fca98818a791b484a695d1024444685d5213926349597d1574d4b6a2e22e9d86d87a96746c5193b2bab285fa5e27c4dc958d71425445f92f15628c5b98e2066aa8e236484458d51423345787b32ca289588b2ba5948ba1e15146c4bd2128a27cf309ba2e27c9094128652c95a5a27626e35c6094328229caa89f116a38b18a0a368b92d02744546ca79110f64bd3511725a63852a4251469a1a29e14136d471ea52ca19450f34bc4d8a3a5622e908b713522e6388ba7622eb783cc578b711e27d472a6698cb4944ac29c95a2e22e4189b11e22e798cb22228eb28d514652ca187b17e0d65452f3ac4bc8d89292f2364ec9695f15e4844b85d0d654c668a791e25e4ec9593625652cd70db24c1b69297e1634954345c2847592d1ae638cb1a6256818a292b25e4ec6590343c35c2824d4569ae46c96857a5631d1710328c878a1a4a304658d33d41bc979aaad89aa1e5dcb295b11a19caa94336c7a9572765045b88313634c4453729629c35c29c528ad14250c46846a5617e9b9b627d171aa11715a4ecdb11653cad94313e52cc88d53cc07717e8ba1a234a793b14650c46cf515a354a5ace26a968cb060a2e75886a062fe27ca790321e4ac4699a22e24c558eb1e61ec5b89f34a2229b88d17e5352107aa6a928514770ca154d295d2aa26c9286ba76544a188b9a653c53d1b25a444818eb4bd3301bca09ae8d8f5136282958d51963cc5f8999162065389f25a31c909451d64953d)
(k 9 25 0x14e36d1b24220caa9252dc969030a744486840c5194236cc709d45c1f49111111b29a6b48892d18e9e863a1a20e9284aa2e36c2e88d30449c5b8952864ac468d525e20c5589120e21ca508b92111a14735ccb24a5f44f50729ca993b23656808740c8b88320e538c151c3d93b15627c8d8b72bc4bc46c63d274f429c609b61b6928214c745c29c8d996b2845c7588b852852a0628c9e98ea088d16ea388b94220e658d524c2064685729e49c3793710e27c3189592a2428196d16e8b93d20e12b40d2f081a2e434c1196a399a25627a4bd115441824bc6593d25aa38a1a4a28e888d514749c41d5121a5f90f0bf10d3044851112251452965081a4265888aa2234938a3942354879e62ca16e9093d12132c1fd351214ac46d2f0cb49c1f45f8b727c9689392b1264dc869d62364d49e9213cc276838eb4942da5f8d74441829392122236d0311b3344e8db35c9795b1e61eca19210869a65f9450ad41c2749b0b717e8d9030db13e7584e9422342fccd12f3542952b1ea8b8868484b741c7a92d24a4449e8254b749c4d86688b97e6d8838db22e3d88395627a978a109335421a5b9ae28c0a33050d34a5345688ba223549393d242494f30cd2228188d13528216e6b883a424b4929965384d427ca312225cd28a136c5683da362948386d8a73161b4a69272360da6097e59c29495a0617e26a9299a0b736d2f43d33)))))
(br 96
(br 178
(k 8 26 0x14e3545a90721e45c14e40a4a2bc28c4dca717e2ec24a478bf36c2b49795e24a29d170b714e4447a90624a998ea51429c5aa6a21613714e4f4759028893b0cb4d4a285da4a0942169e9252d40886d27c23649c574bb24a2dc9a899a2e2167a89ea0e3a81128a4b85688596a45c928452a20ad1964f93f13d16a8190b0a72fc42cc71d44445d93533436a3e17e3a8f323645c6194d1665a8bb1a6034bc86d10717e5648795a0ea8588baba2f245d112da16a2b4f528a0638ea4cca284d4f48886d354930539331d49b8bb1272ea9ea820652045a84448fa7e1ec2191b0c30868b88304f23c5d85aa6a22c498bf1463a84096616a6d8fe43414e438a315a31c6d90d04522c8885b0ad32c268cd0a722232c29c6506525c8f0ad3d44f4978430b63cc5f8b51b625c3d8630fe31c4185d9861b65b89288122c50c5f8b513d40ca3282103204618f527a2fc6da6a3a86d0db0db22e568bf0da28ca290d24c61)
(k 9 26 0x3cc934cc8594129a3548f8859031332168d881a4e4945b824cb536c4f49298e25e4ad1f05aa3eac8aa91f2664f5110db2069a86d8a71f42b64bca5ae26045f95d2aa5f4819592663d4859111aa17466a2e3a829d0f2b24b4c295517635c8f8cd0ba3548b851a222563548b8f515947c888b70bb36c7517123643d2521a23636c2cc6da2231c9388fa16256838a6895863a3e8593510b49c5b8d712b41ca292529d3d0be8ea42c3f8b30ca4f4b891728a4b443c45392444ad0c74bd752624b4c89551ea10323e53a6a434554db18511436cb716a1342aac89755f4668638ba16e42c8d85d2cc256be8cd2225686b97524a4fc838c725a5c46e51125e42dad5448103cc932d47a87f22e2ecc29550c710e928b710b131564be87d16e534c29b651469511166435790438858d6539451ea0b49285382d87326e3d43d8970b523c6b17632c438af1d41545a8fe12e128858b524a2cc3b82507a354a310b36c47cbf0928564c716e8f84b1665a91121a4b48b92624a6683a92b1662bc698d71d640c8397124a504969171554445542297525a154329332622aaa898524a8f9452b49f08da6a28e539450c254cac93b2825e49790d31a1aa5653117e29c578b34d424d1b28a2dc32d0f0bf4c441d0d1071d6d682b8c22ee54c639ad196b882dc451d43ac32ca744429d2f17525e614a293116ebc83a8c8a6a4ccc395521e5149890d075114f318113d5e4819aa1664358d47c09ba3e8190f11f444a721a505270c2af20ea9b92b1ea574e49452824351701d4a727e5748d8db24ea38f31110ea95853a1e23e25c9f1114cc568450f55f414649ca997d5649991b2565b45454508a3553115127a5a8638932da574c6907256a09171514350b2540a8a3e185353aa714d28ad254ae97910b24e47caea8a1948b84d0ea5046184a88886993e9988716e30c8b9ea1ea5d89794149441c7d1aa0b46d))
(br 80
(k 9 26 0x16e3346a8d712a31c6d85b8334598af0e4468750752dd1f14c494c314b5741a631d1f4f41fc3a84d27a4ec9786b96e36cae8c318e28c6f0b30cd18e2151f22c26a45c931b65e46692f0cd3cc6b96a12f2064cd1f6343aa3e1344890d1863346a90724e0eab288d10a18e3ad2512f5745a8b2b9263447d790c31e68786189e9e621e97abe25e2d44954b10e49c4cd3512a4ac96a2e27a43c86a9a1114ac9a8d511134c32cf311618e6b8b50f32dc40cdb0d516e5949b9332624b49290d23e7582dc53cdb4948392b1aa4b44a8bca228ba8e53828cd50aa2549687f23e27cb589584f4d310a8f94512232c4ad3129e13d5e5270c741c30d0d25a53893a662b430c52cc743c8b88383552b24e1348b90f0db1d4c72d50b097a366d93314e34c758f313e2bd3d16e2068f90f0810ee2351711f5f41353125a4348881e65a94f0e42e836c5d16e4453d06a085350818ba42c9290f63412642c551b422e43d25222bc89284a26e1ae5a863a3e135544c68af1868789ba1a57427a97af22668889585ba224b41ad1f29c4d46d08d90d065250ba86f1545184685512e5388798623e5a8b617d51c2090b222574ab9330db4348f8a7a9624ae485d25a4ad171d4bb)
(br 106
(k 7 33 0x5941e97908f15e4d44848133c9989097631d031a62fc5b8b32561025184192b1d42a85a9212822fc698d724c27c489d612a5385d89514e7985385aa9e4ccbc95d24246c8388f8ea30c5f85542d3d02fd652d51704faf23e8310da2fa428638b717e8893125a0942688d)
(br 102
(k 8 29 0x1b63a881186478d32422449a88328632c3e90d2065d88525641c9985b92a23459847c4a8b50f63f97e21e6381c87584948145c979350aa20c4587d11a2d43cc3ccb52ed1f18623e638b71b60ea8790d17e41c3ac6988318e32c950cb0441293e1032d453c20647a0e5185da3e34c9f93709f43c43cdb21a44428c4798e1024a85196e1a65f88d93523e494b309f45ccf1791061d4428bf0913cc1225da3e12aa88cb1d641c1292e2bc11a81830d032444cc27d2f41c594929b651430c16a1a4c440c8892b24a9e827d1115a1d4eb08d1f41764896a12b4455105a9229a89788d1b64ccaa98d2e2564a2830a1a4c49a93d1072dc4f87b254a7)
(br 90
(k 9 23 0x11b24e3ac79853216146498a736c9090703a90f23e4b86b94633cb186f40c9f81dc9719c42c8391f2b41463a91e2dc2ca8d8550ce8b84b82d2cc35c4192a0db45c36d1711eb285d2666794723e1b69795120e3cc46c2ca6b9762cc2e92b1e63ad350679631d4879271e61148390329a2cc7a98642c46c42c8db2240cb6846d8d26a36d7510b2363a8bea3e565310cf0d747c24c58cbb14e14636ccf16518e3ccb34947a90b0e41549a92a48435c41ccf0ce27c5993f25649435d2130a1164bc4a9b62dc63833d0347c2eceb10329c47cf32b22e21d43b93729a5949d92f15953c30d271ea4ccae8c5a5630aa8867a3685a7a40819e8b90749433d1b0cf30c8f899a063cc33d4111b48433c58d211b6534b2a162425f90a0bb0be99e30d0321e5357911b20e40c7588199e30d6510f2566d88fa1622c4a85f87f1661849d88126a2bc538931e635c9286d9031274d440d1f0b342ca3822c7b27c46d2f11b30c40c2ea42494cf10b0598bf25d1b11629c36cad25e3ac2a9252ed3d05d9b633c8788f04f4b340c8b98d21e494959071d63cc6195e27a858a713491)
(k 9 32 0x7a88b89312e53cd72349698528229c444f528a6d8d30ca2dc8f8494db0db234a39672964b44987345c7516e47c9784d07a0943583508a4443b9550ca90836c45126194811031b4bb0db22240caa94523e22ceb18445c6b90a17643834c612544f824c5b89535cb308b0409e608d184d72ec1286d12125445ceb0d72cc4281e93e43c4b85d8b32a25948792621c7f02346107540c438f328a6b88b13e254368851d649c8394608f43ca087f1d64848f9270da2143589527a27c438f320e8588d90f18d40c4850717920e40c1c95947c50453b9210236c959372222ecaa84ba1e41ca2a1627c43828d0b30a36c40cf526e41c9692554424e8893b20e47cac8bb0da514a083096621d6532c5781b6309ea4f4ba8cb20e504aa9450858c2478b313e49c10a3094e21c22e23c6111a27c858bca0e4f427a41c6105a094d695b5d4aca42061634369452f221c5992113e13b46c1886d25e6b9594c4928af30c46c9391f25643c6b9172424b4c695510a4940e4f5016a424ac9699617624a1c861a7a42cb309287a97643d7d322594a292d09298636d3d1344a92212d1071173d52118498869a7a16e2281504a5441765d4758ea5040a8452aa6d83d10e07522c8393726236cce9752a24b49e8871545046530a1ea1111d46183d11616346c932aa2dc439b641c8faca5140974ccdb1164b4a087f20e5149890a17d4846d0a093125a47ca290a2223a86d10e4f52b18d1e60ea858850126b45b90f25e3ac24cdb09745c0a8510f621c9517d2ca3d445cbb1a63ac2296627cbf))))))))),
(br 109
(br 141
(br 148
(br 135
(k 9 24 0x2ec458cd6046089719e5e4604bf2a623d4b1570ab8f630d2b1ae37e35c618cd16ea9967054ac685a921ae54cb983ba92b28678b1aca1dc2252b2ae2c48599614655cd58cf2be0d6a992316262d0716320e4d57b09311e1dcbd97915eca8d798118659c659952be99859d492fe302302c78cf2ca342bfa6624c7b8b71630f642cb288110aab851abe296a9855c648cb296304891463dc5d85092695830c58b0283aa21731ec35cb9963196858998a92c42fcb3b122a2918b9abe2ce32cbd8659aeb0a620a91fc648ad2ae654528a333a4d4a88c107496732c839622cea998751c24c584cb2ce9f8ab82242ecc915a304bf54c54c933022a69598b0b71792fd890c9ace65c8b8f716e51caf0959a6324a10af0c1292a99ae1532fcb9a160d22fc568a31826584ac5d0da25c2bcbf20e2843b84795a58824cad1422c4c351435e2d4524b987d29456842952296b28350974fc58d5715748c55d312fcc58a308595a2fc1eca914928c5249328e246ab8c30932c45ccab91712e30c698a519228c54dd32bc8f07f04bace0dcab96b2ec438a508f162578d316a50823ca910a22c56847b2a25cae8a10ad33425ca32c60d2579960b12c63f94708f2ecb70f33561e6594b99572ec998971467b828ca117e324528a914954c595330a10dc289630bb55c58cf70bb2bc659ae28e2c4ab93f15d24c64450a8a0f67b8d741d4f)
(br 123
(k 8 28 0x8b95728e0cc976b296b17d62452ca114635eaba9e126578ab1654ac276a794a12e53c57b1e1652ecd58512ae24cb586f10a1dcc78af1ec918b2abe29e14629e4998212eaf85695e4ac7985794a62414ca10a135c559661665ccaf9652d64c4bb53c10aa7973182a18970ee28c24ca114a544a28c38c14ac286a49ae1765586bb1e5ed4106b841a862cd4f1561ae5796a21624c51cab41c1ea5d9652562ccb714316663c48c7b07757c6057f05d91e348ab14b2a22144493b0b32eca1a8211e2bc2ccb71422d423c6f2ce62455ac6286a385594741c2c6a094b4ac15a59a1666811ed7a9e504af85928e4d45154315e2ac15e3ba56286e08518b52c22dc558c12ba4aca908f41cb109316e182a38af0b219c958f51163cc4284b912294508fe0bb0ad24c8f1561c4578598ee15a3387d0ad35c2cc3e96a15aaf85690a16e4486b94a27635d0714151c2ccb10d74d4cf)
(br 131
(k 8 26 0x2a42a4b1953224c68b52ca2042fca518615232c4f4a8a6a5884487a17e8585894214f17ea386091e28c9315f0691512c4a991551c57d873223a851cbf1822d4618549624d4558b1a769186585b8b116aa393f1642c428d4133c5e57314935e549650ea32d631a625c498b514630c23d0b2a228218158d490f548c5053d12e4d49faf214529ea0a8e0f42fc5948f21630cc1047926558499632463d4ab8a318668c419735fc10e5148916e30c5594759c2245a8932844d44d4c12c4ad0a498210e6587b19a1266198706f1dc63d730a12c42245297e95828cad19a2945484798742c23ccf0c115233c530a914a32c7f0a9822aca9d9510ae5e45087f10e558498f52fcc907f07f2fc9f8398c3946678a10ea30cd7)
(br 107
(k 8 23 0x1312c6176a784791e2cc959521764b8ab16e30c408c93d459d4717f166c784d06916c53d3b14622e2fcae8a34543d53f0b333c146548ad16620c3c9673063043f8c332c53c2a42050b16e5d89994a216c489da2a2bc2b99514f33c2925d8cf2ba1ac579891eca38a38b717e6188a89daca51817e53d4b3d48a8cf16632c53caf25651c61a2e1861a53f5f40fa3085789e9652fa2bcb083eb02a494514615e5293b2a495854ccf4fc38a820c2899b4e54d4f2762ce3e8b70032a4558504c351c54d432ec28a282c083bac62a4bb0b661c648b70e61e465a2e28257854b1e4fca1)
(k 9 31 0xc92a421cd316a1a63a8eb0ad4c4338799622cea389d9570a0996a38b530e2ec334648bf14911e5d858a8e32d4f18b1852ec558b50ce1acbcaca2ca55d430a391e2aca59352e650d6313114930a34c5a96b27e25ca9a9e50c1dcca9812a6b28cb21c21c1625d8d31dcb333c51c29e568a918716a5f97f1432ecb19350ad06950ca78c951c32cb333cb387557c62c2cd4f05497e3cca294716662ca181a4ab8b51532b4bf2862c4a3afe3ac51a7e29e3b854d4758c5d95e11202cd8d53cad16a22c3e99e59c33cb115e30c2fc569962ec608a32dc1625285792651d2b14220c11232c8aa46594af8731620588ad23cc38791523049fa862be578549963ac39885ae64b8b9923192358918de14148c8a90b21c32c478c91845cc7f14f34c5ccf315d28a958b9ac6069a5644825cb99972bc358f30e6478b522a1fc858831dc16a408af1525fc9f8c30f62c47992b2c6294b30b28c34ac578b111619622c7995225c608448619765cc3591e1629f895a2a1425996e19657c2cc60afe15ad48a78de12e5d8f30ee12e3f92b11e58c930918499665d96b2e619c458850a2a826494712e28e658b533e34c398a195e6782c6a497611eb29768594119e23c398e912e1d4a5214498309662dc3c8cb18611258c3495e2166483a82b4972245b9821922bc310af4d415e1492ec3b8af214a567c52cd28b71660c43a8cf17655c49b2a08f10a22caf8772fe51cb09570d224c598af149324bb0626948a9450f27a810e224124852ec20c7d14325ca08e91412bca511e22c348b71862cd810930772ca304c4976214698af1862dcc08790fa368b18e90970ee28e4996357424c5da6a504a28cb1ea5886484397616e458cf0a51ea1eca491e25c33c8916216e25c1761e9163cc958d228e324cb08f10e598dd9432bca90270930933a47f15e50c24c6918225cb52fd17)))))
(br 164
(br 123
(k 8 26 0xb8a7a20e27a284668d163c25a5d9610fa2e24f48353cbe95f0a920ebc8578b324c51c6b8bb60c2cc57cc797d30641ae606ba7aa79e62bea18418b1a86448b18be9710af6058d0c250cb5a56a089e8c12861668b8ea0d74eda12a22864ecbf95f21e23c50c958d721e28667851a0e2865693358c5fceb13b15e7a8478799ae57c64cb32e64cc8293b2ce3ad4f0a39762bcbf90f0fe57c358931d650c9d90728415eb185059353c558b70de33c5048f34211e7598320e29e9d99ab282d44d504469752bac687515d5f44490f2e2166b590534254453cb9aca166678a0abe2829d97908f59cc189d8d141c58c679051e66bb1218233c5188f04987715a28c4b98b53c53d172ce2ca49ca196735c2cd6b0850eeaf9760bfa825f48f25a4ccaba8e1fc50c5cccf2d4305070a343d0b)
(br 103
(k 9 28 0xb189d89d9710b322e25d4128e166828e94f425d0b0fa2821fc5c4b312eb28b2a7e4c4a893353c3598123c349870d321c4b93128a52c60557141344b992d0f64cc858b52a22bc9f95350c8780fa2a459a9e5d8ad0ce55c3581ec4583758c478b31a64b4604872a26cd4314f5cc6050f1531cc3a4549430e64b93f1175149897e08291ea790f26a4ec5d8b32dc14150d635946bd5731268cc38b325a5f9a12ba54c669611462bc4495f3164d49d93d21693850ca926621c2c93b31254c2a42ad4712e56851cad2bc9f8a3a2e282b985493153c2a4b19a2152858af94f0a92824b493a8e0c4998a1a1655c5049a94b286bc9a108f4f44cd3f2e60dea7a55ca92168b89aaa2648a39331468799613d126549472a21dc668568a92dc5585ba760e65f88b19b2d442c5a8fa0ad5e4d328a43d070a513b1990c2428b722e1bc54c6915e30a1ec3992d21664c5786925cad0308972b47703995a5f85d8fa1472a24f43d94645c3990221e4fca393b4cc2ac5f94b12e3246593f1161965187d50c184b30a515a25cbc9430c25444787d17e42c990b1b3250c4b93339210e598858f613251859a7a21ea896a0c9ac652cae9853465acbf93f594a790716545c9d95316342c32c58c690ba4d49d8811469e83e8bf3a4286659660e614c30aae10a1c852a5a4cc54d0f2a4d7)
(k 9 35 0x415470959632fc58c54d2b08359c518c349c478f316e62ca293b13d14b23c749872e254c51cd79712ae5ac5ba82a7895a0a17f49c052ac621cb096515a25cbf504504b1a4e4b4b392b20aa38c488553ca28d2a7618658d170b197e178be94b29e594f51532bcd705fa4e53cb393b2c6af8a7a1e4c4b98a389895f28e8794529ea8837a58d1706bd63505271813d4d08c5a6a4149d92d2a2a38a08be14a2a47a8ab0ae57cbf1654ace399f2fe24e2984f3162ca6b86091e4ed470c634c96893184d686b9861eca98a30dea18cd8abad629eb89a134e59435c93a7654c9a8aea0a5cca89bf33e57cb314f2769997641c25c514286cf8b397634cb99ab1671fc87a2e2c63b85db6619c4b93d1865f8eb1734c457d8b1460d32ca2ccb187f45c7594528e28ca995117d4cc98a9e21e04f23c5f9630fe4f43995229e518771474cca999627a50c50c658a923ca9aae0ad1526a45056328e1ac324b31865f8891422621acc693d25a1d4398a11666598b1469381832ed272860609062254131e5948297326650d632d654cb8893992092d3893ace30249d471262862b8a791e43cbf14228cabafe15230428c4b9963442c6604832fc15f2fc28293b06418970c61cc49973142358a09a6282618284ad514414414bf2e25ccaf99d1d5070529521ea468691161eca18ad08b1412942fcad16614a4b8770e6152478a794b2042b4abb2217e8292d18b106879760a90ee5fc3e88b1fc479321022645f88f30c1523a44cc530be1cc1249714f1dc1787b15a21e4797606f53cb30bb4f4a185120e50825cb50ea30cb088f11a0871a4ad0a20ea838b330428e9395333e1dc568938a645c318730bf2cc8285fa1e3582142648f25a62cab8fe1ec458810e60fe53c4290f25c50943342634a88c315a1d4c908f29e50ca88c310e214528ad0ea659ae8593f)))
(br 176
(br 100
(k 9 30 0x1370f545cc58a122643ca792b1661172fd3d1274b448c87a6622e6093b2ec8389b8594a92f23acb895d2a23043a8891265f823ca912e54c938890fe65845ccb106c5832ca941c53ca10a912e408569860a932ca304508f2a4b30eb20e68a160b28fe4b421e3f99654881142544618750f52ccd70a096314745c9d8d7a9e49c4f49d97333e5e4af95329e594b310f4ccbb19635caf035caf14a2486b91aab9ae44c9387b15741cae93f26a9e83488b93f5cc4fd652164b46b0838d71cc4392d0d4289330d72fc594cc88726648c3d86b12642cb30d70d7a7a478b30f6664810c58ba1c8859372ca4b44394a1ae429522cad082b449085234408ea0a091a12b6215e23c5d9355442ec89023c598d71165488725a2956531a25c498751123e84eca915e214999352161f44dce090759444828aa266808551cb993727a4cd5722628248c2986b08613c9983588f1fc8b93506f24ccb10e54834aca17311723d3d22c32cad07311a5989705d28c13355cb293d22e2cca92ec1526b8b32bc3a8890e2bc99e21e16628a25c5dd6525a49ca919a11e5189ba0e8588915e4ac79)
(br 84
(br 212
(k 8 24 0x5e4282898c590b2b49b9962fcb989b9763dc83862d4720c226bcafe0cf51c7b93327a5fc20d0726e4b45db5e27e8786582c535266316594afa824dd471373d45054b10f4fc32d3b25a3e83e9e6106a78ab8661cc2bd4718243c43c534dc838632ca28c4f48306b2e62945688324c968568c49769d86793d2166583d54744c58d4f13f26e4ec969e61762dc51d1315e27e878f720ec591e2ba5044cc9d9155c49f9354c42bc49a560f323c528811061bc3dc8726a53c8593f0b110e5f89696e25a5187aa4e1ac9d93308f1266788a92e59842c3925a4f4568811822dc8793f1964ec214cf0de1a4578a09350da2043c8571823d43789a9764ec8b87d13514a2143e96520c2eca315e4781bc969572162bc5f99e4b8f310b2769984388514a28c5985daf22bc7a9ee0692162c667a7a2043e8a31ee3cc8b08f2624cc2e93d0de4dca08792ae2146589707f21c45c898b333c21d0b454d7)
(k 9 28 0xa3a825cc7995727e28c59a2a174798812e62847a92d5c4455530c7a8e918a504d4d419e146b287b25653c87ae248c2292d2ae284d68a526a1c851d412565cc9693126a54c9390f2ae4dd831154cc2cc45d1524c24e5d87a0d62fc9394f2c65fc49835a1e8586f56528255c919ee0f32fcb99350bf4cc8987d12e32c498419ee3926784291e454891350ad3dc2bccf144196b8a0e27a30e35d471175948a93f06930e35d570d7246559450a116610a6b9070d732c595ad2e627a4185f9e6a088a82fcbb0bb35c8783486f10e2d49981891a2947f0f242887ae619641931166176508214d73dc0b314c032bc2ce4283a2c41748392610a1261f5071ee4fc6b9ea22635cf308aa7e2ca6790b1ee4f441d6315d51c6b5c44c42fc579730be4c42d86927a21c7a91a20c598a311e25c1a4a10c13dc5a8cd1332dc4dc6b99e08d2cc6681d10a49800ccf08d2fc4b8af16e6595abc93b12722622a62d4b29e5eca9852cb14b451d3d0f34fc54db3051d1732c8387b14a53d4514520e2cc3d57f2e644cb395335a53c455311ee2ba9e83294a4b4b2ae21060f313cbd93f2a6d79454ec2e68ab320cb6d4b194b2f67347b97d37a6b49e93b1372ec96a8215f45c2bca09ee4549f89697e54c878f34ac44c959072162465f9650f73343cc5f966216268cb2621e85f8af27e4b43d49f87f454cc92b13d25aa08a3aca2567b8f335d89))
(k 9 33 0xaf0cb23c2393b1511f432ca15754524e598b142cca88519a2d45282fd0b0c49f836aa25942cd990cd28e55c898b34cc4dcf70b34146b9150a303a284891891822cc559631064145298d10a3dc678d719a0b11d46d11444c428369825146697614716e28489aba334939371ee2ec6b9e6505790b29761e8a5887aa23dc608d7106d683a8cb19e23481042d8b0cb23c8a92b5744087d15d2ac508920f71652fa5d8eb1860a6668b30843f8d70d24545a8c1102664b8b0a08f1b42bc6b10632c498a1052334168511a1574ad18b08922e0f726642c8a8d71e422517060a8e48c558cd35a2d46927a724d89510cb414ccaba6057918b1244cd7108f2b462c81256d4852855c4514a28c2984988514a238cb0fa448ae94706d5c4a08f315a2eca89621a6188f50f728424cb50e40af27e9b91249cb293308928e0f2a88a8a6e878b2a2e28e8381b4b11963025d8cd4f42c4f51ae3dc32ccf2829a82c45d9425f4ca85da0a1ee4986531616c2bccd1964542ed0b19e2fc22858d8d0a11e48f0a1234d1)))
(br 152
(k 8 24 0x10b2f23d4ab93316e4fc578ae9e633c7b8bb15a089af2a992321e35c6092d264409c11a21e64dc878cf24e24c8a93f6644dc53cf52ae4556b0a99322e2859271ee3d4658b8af233c544bb2ea5f5890e94ec3a42fd7926e49c678ad27e35ca98811a22ec59ca9aa21ae8aa8a153264578c333a2ec1dce928632c3497d2e23445e4f52769a8ab8b8885a8a54c9f8f35e428aa793727e3cca58f7624574a793f1ae4cd3b10b0f748cc494f27ecc8879d22f29a952047a9e15e152b89661dcf72d644c658d717e22a6793715a2c653d0b1d252c49d5327e4d541)
(br 160
(br 116
(k 7 19 0xbb0af17635228e8b97e17e8595228ea98a38bb4d4c68a392b5c46c4c910b07729e2bca19772764ad710bb4f4309ae0a12ec3094b2be114528891922c49aaa22a29f842c832962a4930c097624c4294551ca795325a54844c6715e588abae61620ce2ae9aa8e36835c9e94f5c44497363c51c8990b0ceaf85d93527a938ab8a94dc25c57a2e0bf2a53f09729649c214bb0af224c90b134ccf)
(br 100
(k 9 33 0xb290b13f0ab8aba7e67867a0e5ec8b8d706b1ad33c850bf0942b4af5e433c968832f6208a125654820e5cd0b10751c5092d2a42fd3f15e53c958fe15a1651ae5690b0fe19e839523ac618839820a933d4f2f62ae8b86595e4ac5905289315e5f85faca5d8ab88bb3254c8988312e28c838bb0d72fc55821424c55d6315e32d792fe19ea1883a6e51c55c5f9076a4b291e22e5d89f89f97e4dc8b9470cf594b58d60af0bf4dd732cc2bcd70bf0be62c8996524e51c438cd2762ec4b90610635c5f88254a2a2e653ccf0d61f4419130612fc8592d27632cd89c914621c5598912e3220c8d7142b885957124e724a59a917e56818a0e1762484c83a114164668bb3058d06795e4ac838ad22453ca385787d35c4492d1420b2305071792fc9b97b256a884b915177322654c49b510b54c968a129e58cb297b2a4958b89172eca88894f42fa4485f8ba87b0fe1146922622e35897106549511462345688a9662a645d3d0cf22e858a10448ba938114cf0e2234c68ad09a30ca38cb1121ac4ba0e6888b85cd3d0a50ca2bc3eaca1991ac89035926a886683a1472a50710749ccf12728535)
(br 84
(k 9 25 0x11254c8981097e35d1525641ca7854cbb2be5cc852ae32c96845d4724c2ee8b8b31264b48993522a5cd650a1973594bb6642bc4dd6522632ca594f25aa395f14754ccf06b02ecb1912cc92b1aea397b6041129b9421432e64dc598d720e63c96b320d71665ed992e6a78a3aae5ac225352962f6af9ee2c651453cab8392fe5aca295320e344968256642eca15c435c658c205958c58c9ba8e54c54ccf0bb2ccb11732ca2b4ab94f0c11961965f9072242ec9696224ea984559935d0b0651b15c42fc8320e32c5692b1372fea38b293729e2ec49a1629e4acbf92727e4d48386b664664a793f296d69992e2c590b17e61c9f94b0bb124958f72beca8de962256c892d14717e44c23d4f0bf60cb98f32564b47bb0209233a58b5e17f27eb2b822566d5890f718233cb89150ad41c1a4bf08f32cb592b5f4322b28832160fa414938832ec2bcd125659845ccf16322aa388ba6e2fe9a9072f64ac594f72166bb520cf2e25fc5f8af18b1ac55daf0d74ec35d4b312d4851b920359ae5fc8393732a625a90874acc88d1276dc8d4ad65cc20c6b8d153c2e224c578b22ae5c495b72234659662842ed7517f29ea99434f413f14b19eb28455135c4a29812e65f85c40fab2b325f9952fa5159711742c4990a19e2ec9a9452a60a997642aae42c668c122459842c28ccf12623c852b44b8b10b18f35ccf71131bd2ed3d0f72e663ca293f2165084486040f9765f86312625c5882fcbb19c5085d96606b2ec591372dc668598bf2b44f4cf1e61ee2ed732bc2464fcbf16e30449a0e13533c9b9752965142253f04224c32841a0e2b4859731475ec33d3d0cf54c514e4ae215333cb8867aae4fc129ae11735d1532d79)
(k 8 19 0x5795308f17e2bca785e5171825d9150ad33c1f45d94a2f2798249a2cc82bcbb4ac2b53f13b0af276249620741792a65d8cf27e4ac799156649d88a2a22bc2bc5f8933265d9530cd32c308f31ee9a8668d10abaf22cc7b84520c5c4689652a63dcf317150ce088b8418af1862dc9b94f51c598f71421ee79b322a21cc668b896a6784d0d219a448bf171604508af24ecc95a05924e25ca599e4f45f8c335c1266792644c59aa230c5f8d105799e449730cf4f4348a11063cc58a6a22e15a34c5f9262149693b0cd3cc624d71840cacc8d73043dc304598698ee5789310e5945f8d74ac99))))
(k 9 23 0x21e858bf20a21e7b94b22a35c2a6b99e61ae41c878f3182168ca9ea26e52c4988320a43c5882bd0f1232ec5ed451064f463d0562427e8390f54c5dc2ed8915a54d7312315e54cf30f73d4216bd93f21e54d5710b5ac2baceaca1ee959122fe1629b8588fe3d4838530f53dc1fccf35a11326e41c891ee3d45daee2eeb88568f3196284ab18635d3525a2cd7921e82a6e2bca982bd9948c3dc8329620a28ca994f50c9f8b19714f45b82150b33c55cc08c120a6b835d8518b24c1643d9ee19e6057905799e2494b0f72849e8c34d443c9b8d729e9687ba5626e2fc6b9e61e630c85a2a24619aa29371634d4a5850b02588c29672e24fc8a89b9ee54c3ccb322621e8388599e28e9587b9ae21682b124c843db709357408543d0b1ea60cbb2a626e9a993173196918c1a7a1669f84c9ae1262bc2ca4d45732ca399310f29e5d92311a4b428d0b33c4dca39350bb33c4985da161447593f1aeab814c8510524ccd13527a2fc9f8972ae83849a5613f48c264cf20e8a83d5371664b4bb93d27e4ac6b896aa64ccf332433c3ac67a160bf42c5953728a55cc2a1e2165093d25a0b35c45c48f48c5745d88a0b543c43cb15ec4dc6795e17e28a87aa615e112a3a7e13733c4b8af16a4fc758a12269a8a29064ac2ca5d8bf0c2234284991924d4608af27e32c2bc5d99e4549592d35ce9))))))
(br 85
(br 131
(k 9 26 0x15aa589493e588ab99a2dc52ccb31e2fc9792b27c6593b3049716a276668d116e2fc54c870b14e44d82fd4744c4a4338fe52c28d2b27a9f8978b112669810a55d2b34c5689b10e5dc9d89f96a25c34c931962fc4f94e08f28c830ad1a67582829fa264bcbd85329617e2769f93e10c44c6312619a32ca32b629c4185f9d627655d2b0971ac554429a68a89f88a9d619cbd94b06723c3e82769491224c3292b2ee48c898992aa28ca598229c508948d6334c904b9132c48292f2a6564152a0aaa284538a988925644c5096132429cad2b65249ca4e07d544ba8a386a22c47856856a4e668a8aae4a411ec589b0ad44cd30ada4e6484ec8b2a40ce698d667809b3348512b1dcd32761124aca304a4ad34ccf1520a31dcb1051a764f89d97314a1144392725e2a4958a309d88d10a26c93b1e52c9a92f34a21c38959132668238ee418478a08a93041525899e4ac3f8852fe2dc97a4605891e9d833aaa1f49301ccd32dc9589f3d45249d99d0a0ace4c89f1a9204bb84a53510227cbc97162caa8919525a84a44c8b12b4a13dc20c7b8a0946324505510a351c33d1517e152658c18d64a4959131424fc32c930cb25cd7)
(br 164
(k 5 18 0x5d93e1425793327e34cb38cf106344a88c911e19e598cb28654c5f8d7)
(br 137
(k 8 31 0xde3d5272765485f95a154969512ec22ca116a3a4c781ae969872ec568b52a29785291226422cc597d2a223c2a992344598cb0a11272249c8429521d22c697a5a08f2ec9d8f522c4e4459a232cc789917e5b84d48b25e5882247722a0b74b43ba5e32cc108f25a2726b8b318224c658c91624b808a8fe22495ac2a393d28660c398572b64c4bf1ae2b4648c125a2849d8974fc1762d48a87f1122c460ac249d330bb3344bc4149797e1fc9c8d119a2645a8a930263cb98a112e4d44593f12675849c4fd4754c2b9330b15f49a8f514232c9d98b19a2d44b86b0fe4f8d303f8e61021631664f4a198711ea0996264ac92326a33819d610b69d81ad472c2698588ee162be82cd3b2d427639aa6196a8834c448c92a62d53f1542246692613b0d32ba4ecb0aca59c9aa8e54cbb1410d24e48a89724e3244c8b53d44eca9893aca978a994124e48c698bb25e968b08cb0d34ec969054cccf)
(k 9 31 0x5f819ca90894cc9b59cf30d64dcab95e11e4b85d93e2cc5ba5e22c3cd2710234c2bccd16a2ec6695358c3097b11628c4b9330fa52c919391062d4698b32c49d85799624e958a718224c56c0654a4c10a318263ce291e33423cd316a12e53a6e14e9c8f30bb20c27c9b0c15c42bd270cd15e26c62c4ec7d4bd2b1391ea24cb33dc2fc2a47f0d61f47b9e6594d78e951c2fc8713e25ca198b0b14c45b82a4bf2c299879a4e2cc408959261269b95727619a53a7e1622144b89327e26c4c89f15e3349388316a67859893a6611e0d225623c309126089b8932649c87d0af284528ad1061fc5b8d32b61529f84094e09c9421c44984089a0e5650fa1264787f27e684c684caa220cad8134695844ec610ad29ccd0bb1572b4cf099142599ee50c6585d97e17ea9a0a22a1472c661cbd8d34dcad93327e22c4188116a2b45086b11a2c467a466887b9331421ee578cf2865cc6595317e9a825e25e25e418932ed15166544799ee1969c8a128654c998b717e3a44c8a5256324d7))))
(br 155
(br 131
(k 9 22 0x25c3344bca719e429350cf24c28c759920e649c9a94721e1945b99619258c3c94721e1124f9151321943a8b716a608498cb1123dc21cc116a2dc6795213f4bc7a89358c338a3a166989f2562043045a9ee17e938cb19219654c608bf25e4d44392b09b3dc4f8b115324d0f0b748c05aaf225c408932156516e334379811521dceb1ac194698930bf1923985199609f1cd630608b15452b0a920425c304f74a454c2c49330233c8a9272ee51cb190525e878b50bf18217e2a4c92c6126658d314648c21ead92f27e304b18f7246146bf83dc8527c731631a648c518ce19624c755e433c7a887aae16e658eb2461d469894a5616a4989790f30433cc962c7d04f92b12b4a42a4c91f4569614ec1a6a9961075a8252c97a2a5749a84ec733dc3dd0b11551c45468a721a64e4a0aae256414665352ba51c9790b0923ad5105199e9186795322a27ea095921614f24d512ae48c514c08a5ab2698aeaa81886982c94e21c7b99a0972c4b70571d41cc9f0b70cd99a24d291125684b85a9a65444f89213e189272a88792c49902c96aa084688719a2142494716e6645390b09f2648b8eb3444a4519020f72d4a908595a2c4cb053ac6252569925083a86724652c5387721633ca88850a11521e43a90f2ae1a4b108525c758d30670612522c4264a72b48a83c93e162878949922ae1a4698c933c1a4a933414a518ad12e33c699ea2761d65391516233cb70949122c42c4590d226cab99912e264a087b8499574a4ad0369265483dd4b2c62c4a993e22a1464494b32454d0b16e6080732b57934caa8c921625c4f8b10d33042b4eb2fc8f)
(br 133
(br 148
(k 8 25 0x50d9b0a59ea1cc668a11652fe7baa22966b82ed672b635c648cf664a991714f33e958a88f20bb2a625c4792f2b635d510ce1e44d8bf19e2a466a1e15222e50cbf8a32f6b28b53045cc214959172f6c09a611752c5f9592a6758162204699eaa8840b023ac668c12fa5e4549614545fc679531591362b2b9a1e176cf85d89335c26c604f74ac3dd4f1d6ab8588c12a66582d416a7b90f17e52c699156b454923342c08b2b3233ebd843daf1aea78a8aa62e6988ab87aaa6ac8eb4cd8521e21ec386925e70cd98a722e2ca6b9532661265f8cf22a56c918cf8cdb1652c4d8c912643ce19b32b653ca9897266ab85f8f22b66682fcbb09343d3110f32c3dc659312e61265f95925e45c519821591a155c66a1e53c4b8a7262698a791725e63c698bf3ad5d)
(br 152
(k 6 17 0x664658aaaaa2cc5692d2a62c4cb20a504a90ca204554b595115aae8a8896ace182aeab229e7485750f1962cea38aeafe28ea9ae62b22a42fcb115d2ecf5087aa21a6bc9531ae2eca1)
(br 160
(k 7 18 0x896057f1d62fc6587ba4e1328a8c11552aea99a915351c748a88a717e18466897182648d70ab9ee2a6939521ee1eec094f0609125e4ab96519662c6b8609323a5510572a6938498e6bd84bcf74ac256b98eb0bb2846495538232cab895a4e33c60cd75143ad17)
(br 168
(k 8 21 0x25c89192214759152b626c5a8990f21ac2667b99a304126ac8a12cc6587b9765744d8992ce588d30972fc2ecc919614652ccf15b41433d5310f1963dc4b95725a6085f8aba5e7591e0f759427d894ac33c224811a63344c8e91963249594717e538304810812ec748f735c2cc56454ccf1ea299772aa0bb564d72b63045cd4515757c91891a5e1ea958508891265146b897a561767a8c13dc324a29815ec574eb1cc2562ec1d22497e2cc538ae942648d30da1792ed59061334758b50bf09334c791593dc5743c9ae196234c10304a31ae26d0f1962cc5a89714e352678cd1d63dc8102d19a32cad88f0853244d8668b397626cbd92b14e574208612aa24cad092284d101cd0f2b4678d319a15a7b82c94e3447a8a122457)
(k 9 22 0x45d7513e2fc9188f2fc938cd0e617e598d114a1d42d8b11e42c4770ad162518499d61265d85482ec14cbf19c75b0e3345190a0cd2b4528b11ae33c24cbb2b61dc93945157224f705e4f714a29c9398722e4485685997635ca29172a435ccb192508338938bb28a574c91ee2843a8b10a9664f50648b30d21e45f861d272ec24cd7594bb854a8a684588eb0ea968298548bc9266b9231460e65985497e1263e849a2e1815952d0a92c453cf70bf11e449820531a2449a624e0d761c10f224cb5149e95f1a69997f25e33c49cf710f13d4cc4f5271d6724cf8651a6152a2a5a2c45148f0cb1654b4730bb0c11cc60c47a1e21ca18eb24e35c99aae0bb1926b8bf19e43c399230b313335c7a8a73dc3a46583a9ae5fc9198205269867ae617e7585faee0c13dc8f0ab9335d42b429cbb3dc2fc7919651c1eed0a1e10e53c758a28e60a6bf92334c775742664b4248eb16555c588ee52c938b319621e548a18ccaea32cbf0bf943146c38cb1623c86791e24e61d5b093826a5a549ae10f19655c9310f35c3287319a6dc93858a5a60aa619251c2ccb99d635c24c69a1e2fec19431433d4a28cb45d59)))))
(br 139
(br 148
(k 8 27 0x10f1a6a58cd0ce5fc4fcb711e454598b115235c21423d4b2ec4fca5af61a64b8c39634e56516558414e19e498d315a23cb997b0f36bc3cc972725fd6524651d5d0674f40a0976b197b27ab284996334c7705d83727a5fc5a8972bab293f1a66082dcd317651c608c93ac09ea793d16e5fc2dd3f30e0bb2dd2f21e23c2ecd71925089c88791e043aca478a096e35d630654ac62467ad611e2b89304299ea18af96129e4d433c91aba50c7b0b1a8e53c9596217629e9c89f9629e8a09734bcaf012c67aca35d4b27a27a3b9470498af594df8a736643c758d727a1dd395645749f91524650cc0860a96658588cb16a35c0aaa59412ecf5)
(k 9 27 0x28e27e59caa97919630451d3513d1a232c9f8c16a44f4ad93f33c2ec2b4cf6645e5650b1454329122d4194478d72965fcbd93d1824b4588670e615e2c6a391506752c2bcc125a5944f48a9662cabc9762c69f84b4bb3cc2b47992e22a234304bb11532c258a125a5fc60ccf43ca904493d12e3aca93424543c875204574a599f28e1e46089d8a958c4f53f0cf43c759920b10248bf2ba2d44c8d133a67cbf879182e2acab18c1a1e0b1b06878514c1ac65d8b1aea6bd2d11e684ba94719a264448791822c4468f51365cc65a96ad85d83c9261dc9d99f1962bcc39431664b8968bb96b28a5d9636642c65d9770ee15e53d652fe296cf8cf29c58c25a67a96514879a60b31122a4919765e4a295d2fe24c51c5711a7585387b12334c6ba7aac83d42d5151154ecbb08f12e5882ec4494358c958a1a8e654248b105dac64795e0c90a92ed1533c4542bc9796516a2cc828ad14a284959592ec758cb1e625c730c0ac656cb28b512e35dad15934c5147a8eb1e658d3f0f54d49ea820d2a5ab1869a965ec9f92b1d6454e905d91e14763cd32fe27aa795f33e15e48d631962ee9f82a53d069a7a579d6163674c797f33e6cc4aca1b0e1843685f92625ca785fa96366758751a232c9f8ca296878a38af35c2bc15d6533c34c33d4b27e58c878eb1cc1261cc95ac65dc57d7328a4fc52c5ba1e1dc758498a194e0ee5a8c39762c49e8cf0e623c8789e8694fcaf45539))
(br 135
(br 121
(k 7 19 0x14a0699762344c9390bb2dc648ee093574a9849aa24e45b91e11e58961594129594a9aba2a251d770cd2ce674a39552c2b198f24e4c4344aeb020c958c98a5e2a6c1942042877594bb06997624d292622c4bf027d292a25899609304f2c49885a97e32a42a523dcbb9454fc1263dcad16a15123cb59761765f83b9962a2a385daa64bd35068856d392a2545993825849c8b2952ac9272ec998b50bb2fd531ee26c978cb26224d2d)
(br 150
(k 5 19 0x15754c678a136665caa8a930e63cd49891d268c699851ee5ecb1945)
(br 130
(k 7 20 0x12728e0d6998a92bc4988929e2ba7b88f0608a98998f629863146578678d7a6653c931673dc6bab21535447b9422e6595610b2a66b18a99472b22fc4ccc116ead8a98d70acb165d9a32e63dd571650a308f54cbb11263c5b84999e55c23d730a14cd4b0c1054ab26799617655cbda62047976b98cb4d424c6093f1965ccbb9572c654d2b)
(k 9 31 0x62cc289b5646982bc979125eca5aa22ce688a930651cb08a124e53d533522d662d890b0ab255d79085454564e914b24d651653dc2c21b311ea88c11522c4a59835655332a2a6978a8a9e3a4c48f72c65148aae61a6c78c48e92ae63d2b1532aead8ad869aae60c49a624cc9c85644daa6454e49a52a24e4ce94f2fa2a6ae8c182725795d5645e4790b11f4ca8c122a17ea8aa65ec9f8ad9af0aeaf2a9ac63522fc5fd4f102304e903b85329e6f48a95b54c7b8b1b0665c9a9a92f6c58748ad91e565571510bf58cad98b1ee65c51a5eb28b59790bb11e1a64e4c5ab65856528454c60c5fac6306348e9153674bf98b142182a784d849a9e9a9332f659d4b0aeab6988ac95d30a204c585934634c26c334988ee224b09830851f4a5ace0ee748a163c5745755311e4bcc497d2d6454ad97b16758c58c26caf11e9f847a7222aca8aeb1631660cb39ab27e5ecbf95126a654be96355c574b09572a610aaca960af2b6ac9d32f24cc74967142454bd93f32ab2856c3a5531ee55cd3aba2969a93f17b1ee26ca387762d4f5cc2b2a999b2961cc2d86916a126998a10a2266d19893164c41a4594af58c2a6c494609354d8f0cf4bcd70c186b29e29eb584db3625e3b8a7a6622a4e4b595704352c97aa659d652e663d2b4a44ac0b154595342694be9470b1a8eae98507b5ac51d3315d6fc19a50b3615e11e5093e185544be9991ae9c89caf22c69a8bc983336ab89985fae6142b18c152d2917315eac88d1515dc33c6f4266a5aa25fc7499930e5746156308553c4adaf16b1dc614af133564698b1aae1a6574c79393621f4409853364cc60d630c152cacab62ae575154a4bb94759581065458dc12a4654cd15e1dc66c37823cb1624a315d146304c18449522046ba661821dc2245687728c9f4a44684cc9fb1e65cba987316252a5894b4e66cc188d33cbb86fd3314b58c57851ab65dc4696551ccb))))
(k 9 30 0x194c08990d22a22a5052625acac83b1155042485391e51423cc126a56c0c148c8a9412fc698b32d656d570a3a0a4cc4094f2a65449aaca17e9484acaf12955d2f11525e9d8a125a25c498a88a18b32645a89897b27e5749595255c13d504a95e403d2bd412963acc78beb16514c2857a564c47aa721526b8d312f1ad15ea099a2a227aa09822622563d4b11022d4698cf0ea35c4f965182b0835d432724982aa5495b2bea095727a5142355d0ea204a392b302614d0a76176162578971266b4a18589a64fccc94114629c24cb50a71622c85a99e1763685a859204204a09ae1764c4a39612ba26c608a70bb4aca90cf25e4ac4ac758ee1e42c45498234cb30a88da2a4cd059cbb16654a72948c08574ac59d4128e5ecca98b2ba53c9ab0e4ec58cc0853584335510a94c426c5485ccbb33d5b1022562a4d10f20c495ac393b1465742ce568a92be5d823d5d72559027c532ba234cd9391394acad8568d26685694e1e4408d1146d9827c549392b6c38cf19a5283b8a70730d261ca18932bc990af0af2622ec1b4d1102548548f214e5282b8732844ac992b65985482a48f2243b98129e4acb28224bb2844e4a50a11d44086134226498b3a1434e4958812761e44c9ae04cc9f565bf0d25fcb994f2f6504b385689d93e246bc8ee4fc504a88a8aba1d4568892bc958bcac226a4ed3108f0990c23bb3660a0a7b84ccac8579765845b8ac9822b2688c90bb35caba0a16a678aca6a2665f8e916214358c5ad2b1422dc1763b9462c42b93527e60cab8bf50465815eb5a723a44156134e266af9771335645653516255c6593b2cc5649d95f3525dcbd92b1926247493f20498882aa6938f3)))))
(br 148
(br 131
(br 135
(k 8 21 0xb1ab6a39730cb06956c4795719b59caf8a3aa62e6bca8a28eb08adaf62a2b2aca56c4546931e62cb39a51ae1426696108b32c608b095228eb98ab8a110a3dc498c11ae30d454fc59c57d574d42f256d631671ae4fd892f625c64c22973574605511ee15c21c66aca55c58c9f186256a2a92332214548d717e33c3b9510c35152f1492ae57cbe97f1576bcc398b2ce5449c98119635cb595d26a5955905490a284608b70a314533ccb08f30c55c678c116e7ba4614524c23cc116e2d4b59392a230eb198116562c292a99ae2c462d5716359c54c5b8c348c2c4449963dd4f)
(br 117
(k 7 16 0x16e508508d328c449870fa32452866c932a46684086b3021f46093b30e5a89597e11e282324a12f258ca99515245f4618b530e2565f8cd6441925484496e2848a90b14e0c90f61c4a111e2dcc309f22a1465395b2165a8b59476545181f076b199f10625cc095930e1dc859175e428e4293f2fd73)
(k 9 21 0x186beb8613e57d573322fccd87f14545ca78b58a7a92a08abae617355d5321627a524b09912825f42d94510663c59c6f2b613d2b1451ae304a09652ba9783f88f19e11e7a8cb0751060ec609411eaa7a4625e42c5052b12b5cc32465a462fcce9af5444f427c528a70c13253b246276678679622dc8b8a9a5e2fd875ccad94127ca90ce1969c8d70c13242e6b1a560de61858c65ae635ca30528a114e3f8c3126d78c9b0e0fe5945388f2e65aca48b194256c2c6518a116e5acad9ae59d5f1731461fc6b8a72d408956cc91622dc2dccb08961c24c549ae1865a835ca92fcf505b10e1d43042d8fe2a6459670de29d4f0549922c4b98d728e2fc6095317315b5e54514f2d4514c1abe1ae1ea49ad64b854c348b115f32cc884738259d631452bec598729e668a98b708651c5184499a0d66585888f30c2c4519422fa35ebf9490c2514b286196a1bc930549923346596316a538518519926bc669b32c654c25cc170425c608a9abe2dc5a9ae9da7e29214eab82852f29245c3998b246b189188b8a8a5e48d631260da7a98d0c319e12e5f8b1182228b1a925682b5732be9f9350595e4df8f50fe504cf96751c418be88321c2b46687b2ca5cc9a95116254ccf33a2a25084fc8f53c5155f0c795a398a0a5ead824d5719e26a7a8b719a15a5086688a27e55cb12ca45d390498d61fc59c8731e14e2dca10a1604ce86f1634bc594bf4acd30f512328220c3049f14e0d2246669852d65949799d33c22a67ae61064b858cc128c2b46696a9d8609232ae29c7a8a32929581d44f98249859d2b34c3d49aaf233634c1dc668a924627d2b2842fa2fa4f941304398a135c1525a895a9225e668b10ad53c4bcd742cf7)))
(br 135
(br 101
(k 8 35 0xd2579523243d8349231365b8830cf0cf0d2b28d713f454ab844b3651c408962ce55c2788a53c9987b0de33c5b85926a5742a87312c114891064e4a883488322cb11350ca5682b6678e62949992e0a615e6793e15e2c4c10d5962324528ea2ba4542e8730ca15e5688310a15e6489992e1f4408ee0ae26c479472624e4a285503a1145e45d14a0ca2c852a922042dc890a795264820ca92b43a8b292e544428c20b12a4c484f99e49851458982224498a295a294398304d758c4f95d19e214a887742c2a4a11860f20ca2fc671824ac1ae3049326c2fc7f16e1d4304b12a22843b8c30d432a5b8588a78350ca548c31172bc8f04b284428ad14a1624f84492e0b1184930891822ae5887f22a2c6958ee2c612e60a16668a58a58891672964fa8e59459c7709e18227c4992e2ce63c9a99948c262a792342c57c7309709759c579d20e66784991535c1864990b4aca3)
(br 107
(k 8 24 0x28c8b15223c4b86b14616cbb10612642c408ee1fc3e98f0f215203397e478499462a44595a1ac4b8a487b18615ca893f26a0dc7d1a91fc329821528a82ca564bb2621e4a287d27e58cab9264ccf70ad0ee1743a87d17e4d85f99e0ee5b830ca999331e61c9f84d2c617e4d84b99e3dc3dca3524388792d41e415c9309223cb18a31525283286f1161142a85d0f64bc3a9491861c43e8bf0753044b9153242fec49333560dc24c77045976a986048129430d1727e1e4b18511361652564fc9a9871d2499492b663c4592f0fe2d47b9462a42943f9922dca10c919e1ec7b8608691521e49311e45c23d2f05499e53c368b71821e47b93622a24d2b0c9284af)
(br 95
(k 9 26 0x14f42d632a4609571a616c5d99d12e6a45b8348bb224618c90772c616ce08c32b452a920679572ba22469524699155e45244f8a525e3989a8348d312e26c9595716e1521d49f0a96741d4e908929461a924e4b2b0226a54d9506514a30459c448a5525451230bb2ba324ab8e916aa4ab203e89b2d4574114612721e41894a1162d43e92eb381143c9a6ce84b8ca0732248f0bb02b8fa4fcab99e292358bf88b23c42cb38a516e1fd530a99123c9520ce2ceb195111625c388309a6368a483f85d8a39a652aba0ec3286d11e25ce90a919e13e26c9588f29e2b4a8a9242c4b8c30ea3a44499242891842cab89f0fa2b4798c31a44b95117634c2ae3498215242c5b14aa4a6228e2ae2b82ba2e53c4394533a2242d4a50872b43cc28eadaae9885a92e0fe2148f19226a0fa5a9452c6454568890ea6092604d88f0d35e44528a11e1b4c12c41e85889a1791145d29211e2ce1e6448ba31abc88b2725484590a1942ec4588f2b455c58a2e059c4525e1dc149123a9920d31e648c9992b15753c2ed95114428b11ec1391b4b1182748302748749760c45887915219c176b388e079976a987f0f64385d92e2294a0971a41dc8b292295310a91572ec531531164983a423aa64bc568a50c66ac3b96a1260f22148f30caf)
(k 9 25 0x56c2bc6693910a24c4b8f32a20f669b021626085698627c5745084b52c1d25094626a35eadaca2c2a98a993f28e3ccad9922ae858294d31472dc4b8bf9653cc518b298227c2ed0b04bafe618a38bb1862bcb399234e59c85aa6a485885097634a608b195e14455c85079ac6698ae88514a51c710b115a284b19861ee45c69d312a6858a39670e94e49f89caae45cc95cc3dc5a8449821d421c9308f2c43884f87755c21c5a9420933050b0c114215e548ad324304508a51622d4699d22c61a4b70648cd0de59c9895201f55c3354722e5783a94619a1f477077294324a10a39923045895a292204e9093093324870449825b85b87716215e3d95714a2a64987d0b13a45188533c3045796a09319e578a118221c1fc508c110e3688f34d5b0a9926142589864d83b8c0889324a798127234c3783f99a0dc4d4b51760d654ace30caf0870bb2bc6194225e52c7d16769c284830c1176a4893167066b363a4448c91822bc54849aa64f8830fa2ce48c4388319c27cc307d2ed570a1292224b984d9a630c49a2e0c3102508850c11f48a8439121624d85d85e0d60b63e8ae5b83b8979424e4a894f09b674335670b20e621cbb07d27c1f45092f27e51820cbb51427c2c4a117628ca489334c26c9992312628caf0b5a921ec4f8a525e3045d93326a4e4174c4a8a59c5fd5107d6546b3dd2b))))
(br 153
(k 8 27 0x58c59c5f4a7afe0b352cd1b565443055f35c32d730a734c2ae6bb0e16359ca4a5e15f55d2b0ad166564a2859a9657cb1824cc135c3a8a71a617d5fd2b3dc33d4f224cf0cf29cd08eb146304304f732abe87ba8a2ce9787b9a62ae4bc4b98d61c35d2b0cf5459903dcdd95aa78bea5629e978c963c35cac8cb54c33460af625e1bb53d6714935c4995325632cbf42c578b727e13f25c5d8cd1922243d88b0fa24c519531024ac3b8a70a71266b9e651c2ce3dca297b14254c5fa164fd23)
(br 139
(br 165
(k 9 26 0x2eca913617ec393f2e625c648c31623349a8a28bf31e0a91ae3cc8b192684978b36ac58c670a91122ed870649162cc791ab176668538673ac2fca48cd1d69f859852b2a7b89613616e29c528ad26aca95f17e6986ba721366082a4a71ae2ec3cd4f28a4ac5f93524c2be548e08a70b12fc5b93f021cbf16e2cd8516a698cd182176548334a93cc24d571aeb285f87b97617e5a8552e651c28885192204f5079b56312b3897ad61aeb297315a0d717ee0ac617e2ec668830ea614428890bb17e5a8c91754916b2be55c7a8eb2e65e4a0895b1e17e798c915a51c9f8b2ac6302ca94f5f45246b8b2b8251ccaa6a3565f95b6045b84f3161169f8b30fe4bc10d4f0cd20448d5711e12653c9f8c914e2b4bc96b25e2c5af28e5ec4fceb2e6ae85d8bf1922b4a79574e42fc3564585d2ec648cd1ee2c424ca532a3ac60a8a308224548a70d72dc1523d8c916e21c1b8a525c6110a27e6699627e2ec604f708309314226c53b122fc6185113f36e59cd719268c5ad3953c4fc670b325650c298b717e698c084997e5ccc5b0e29e336b295757c162c38891422042a85d91e57c9f8f73d44fc39879a8a6043a99629228e0d2a78a49ae4ad812be594a293f1a6608a788f0c12ec649d69e85b820d6306935c5296a16a2b4850830611521c43e88523cad8479160865f8a19a65d8568568204bb294ad9731362a54f25c10a568a93345cd4714f2c611e498cd14a4d53905490a2e6564a7889106a48d714e2cc568cd1ea64826d8516a5889f87332ccf)
(br 145
(k 8 27 0x50cbf0508a797658c285610a134d810692fc6059d0f72b44e57319ec48ad9672ae4aca79430ae204528c935a4d49e9ea4fc2bccb05854f27a34c7b92b2f6579672722ec75981142514ce94318f56c59ca789cae63245682fc9f99f2febc9811422faa785fb1a3a5631d60af56d450ad136e082b4b995211e57877392304658d31d6b0aae1761b4658bf2c245464864a8a2b4f5504ac84d434ca1604ce9731ee58c1a9570d315e15e5f8c11ee17e53c50ae63b829ca15fc1b44789b33c1e49f8b50bb4d4f50cf0af2eca914f1392bccb2c44294e19c5693933e0d2af97f1962729f8eb0da1c43c87d0e620c4085096e07923c9f8a71a65882bcb122c608b308f45423c7f17e26cc3)
(k 9 35 0x184bf1ee4ac2fcb1aca2c6c48bf9894e42cabfa9e0b71a43d95e0af58c56d572b2d585f85ba56a3825cad8a519d3dc699870ee575652c25244e54519251cc499e2c656c1a4ad3163aca29471922cc79a7e1d64ac9a8bf14f6059514f1d61825d85bac60ee698ca9432bc53c3fa562fe5f9860a19766ac8f30e34c5244d8a712e34ccf0b311ea295d0c132c53cd717f4ac34cbf14f5ec758324eb56d0b05252b25eab9472ce1bd4f5431162ae6982a4aeafe6ad1513517f50d3917f3dc292b1a9e27abd8174be96350c658859ae2bc9c97b28ea295b1454fd5f0578bf08b10630d5b0e642d631657240a150c5797642cb18c314e0491b4ad1622d4a39613d4664f70beb7a584cea9214f64cdeb1a0419525d897196325150116ad97657c50d490bb63450d0b14959c6b46195f17e2a5630ca8cf3ae5d8772bd576042ce5845f836a9e4bc4928e15cd302ed570a720d5b3ac55c33c2fcaf56c2ec971ee34c53ceb1964bcafa8a35c50c5792f29e25c64961142524568cb3cc17ec08a18cf58cd58772c251479a7228651c34d4f2be6bcad8eb07758458cf51965252b1572c62cc2a4bf2be0bf58d651ea32c2a4d71864e4698594a90da798b1a929fa820bf2fe61450d5916e1dc5387f2ca28628657a5e58450d2b34a2845954958c9a8bfa9e19ead93d14f064aba51d633ac56c9714128e27aa794317d33c30d5916359465a72a19af17e6948a9a136e60c9a93d302584ac9a908b51c24cc30f722a3a8a78fe57c2c57f2ba15219e57a7266c186428cf25c9796b0531865fd0b0c91865fcb185fa8656c8315b1cc57c97a561eed18648c32567585e54331a58c6bd2b0af3acd355c1962f25f9e62d4608c314e1e6a18b199e29ebf85b83fb76598798ce32a649870b33ac58d471473a41fca7a7235633d8b4fd73)))
(k 9 32 0xae8b33dc51ae63d45d8af18632417e51c698772b625c5397b102b98958b2a8634cf70c91864fc589ea2563d54b4bc27651457a56608cb12b55c1ee4993b2ae2ec448851521ee51caf1963243d8c35f41767b8579822e65fccd10a282438812a630c64a4619229661cbf8a32827b9ae057a46a18a59ae24c4299e2ce27e6babe09753ccf2ba1cc458cd1822c4d32fe28c6480ed4f14e204c58c30e628cbb1a321c19e34d4b2f6304b191e14e5fcb1aae17e4d8a58d32cc5cc7712628465859d5748c58d5302ec58cf530213d59d8d2fea78a719619ca499ea180bb58c3095b0a611ea89431922cc568b19521e43d5870a497649a9ea58772a617661cc08c31592d412e4f95318657d4308b574b195125eab8cb09316609724cad1961165a8abb0e609ae3461a697a5616604929c2d5431661663b8a192666859b0a1425882b4b35243a858d4b08f4bcd314f28612e1a452d4914e21cc2906296298a1b0e106bd8a7883574398a7850a8a598b194311e59453d5d0e6978a1a4629e6cc438ee5d811e21cbb0f21cc4b89f136a588b0508a510e26c3c8813d43485d95275c2887a93ea18af8ee2ae499ae16a5ec16a1d43ea9634c052bfa862cd4908159cca9231466082ed2f1822aea186f12f34c58d8f2a235c59c609612925fd411af53c91a567ba164d4334978c115e23c6595b17e1466b95f2822761627a8af18656c65a461dca98cf2dc1632ec978c2a862bc699ee4d4799532724eca389789796a9595b0f72dc1fd231863243cca497e4fceb)))))
(br 162
(br 57
(k 9 29 0x25e3d43488509f1322b4ad8bb11249cf732e54cb190a20422ca10f227c4d89912d324358931493dc24c5092e192ad85698211a304c335c30427cbb19a584548c926649c619530de95a165fc5793f02cc991127b84ca5633c9c87baee21c5b93f1d232454a4625679895a760859524ac578c349cb994b2764cccb0859664aceb06b95e3d4bf0a58a5abe2b6918c317124c79a7a0a90d2ad82bd5b1a64fc9199e164aa8c325e5c57914b4e4a085d9551e6294508792e227abf9392c41771e6a496131e4fc4b89b27a5f91227a3047989332c52c5fd3d4ac2aa5985697624c659570b333cb18eb1a64ad0b15b14b4accd8a4ac61e4aa8608cf07f34c8915b3cc524959762b6166a599b0f2224b888323c1a695a727b8b385f88f2aaad9811232bc52d3b0af1642a4cb0cb19c32c5055b3cc32c5fa722ce32c9f95b08d30468ac20f52a4ce98127225e579ae1891925f97f25e95a2a8b8ab8abaf2674c0895a725f4acab630c56d8b1574fd2312652c55d6b15b59c0959625e5233dca11234b456d4918f54caf8a98cf4bc2565d89b30224ca48975442dc9f9632be62cb39512a652c9392f1064b47b9e62b6654b88959513dcb595f1592a2a994b12b1712a2ab95b32a57c98891ab252d1512e59ca48935cc54c2bc5d9230e9524bf24e3dc9593114224d3309314625cb385f10e34c4f83b97630c47a1625e24ca99330a942c308971464b47b9ae26649cb18569462fc5b88b2a24ac578f327e52ccb43c4ec2fc9789d99a8a8a122e48c32ca31265d455cd315a0f25645e523544a487a8cb126524a589ea7635c52d1713949c8799e16225c2c4d321e27c978d72926185f9d6159162a08ad1124bc95923292162a89820b14e46fd592f22ce7a93f1594bc276aca82162ab8eb1260a31dc4998212f304584b75246b9ee316304b892b12b33430d2f19e3d46b8cb42d07)
(br 71
(br 135
(k 8 24 0x548b624c5184630c4b89195e4fc1466597327e25c5fab634a9695315b13c0a95e5232b653c4baae4bc4e4e90f615aacab62aa258851d24e4b88932621844f85b1ae544a492d296162a797609b3ccb895f2a63044189f18628c1ab2bcbf0b24e4688c319a34c51a461e62d94b02c962574428d11821471fc234b12ae548a3ace27ccb1734bc838d71571822dc5189f1021a46694b2ec45c934542b42bd1514627c6195325a524c58d71422945454f20e438669812b245cb89491233044f92f1715cc5d88ba9e59c6b9ee15b12332c6885d13e2ec448e94545092d05d0bb0c262c2d8a3196468a15445254f1ae2b45299214f51cb398125e294588830c14b42eca114b29eab8a7a460a551cae88513e2843791732c68c770b13dc54c20ca7a8e518ac896a8e4c4a88870ee1526b85f95a152c49a11eead8658a9a9e2c49691725e55c5d8419ae25ac992e1822c453ca330c5245454f34d0b)
(k 9 28 0xa096732630c2ce9795f5cc5389694f14eb1897aaa1eec587bab62b69187ba8e859392fe24c53ca10a88afa92859592464e54319610b246294539ee292a78c912f29e56c75ace0f742d431962fcbf9392be51c61aae02a52f2ecc99061525246793950c318c30c32b4658ab92d304519ae15742caf97f2ce32c618b32b62c4a7aa61ee5782ce5995e32caf97d1a652c6b8932b650cf30f32dc34c7b8af4fc4bc7ba7611548cad8c914a4ec8595f0bb25c968bc88d52c55cbf85d95719a305150c34ec498c79964b451caf0af296ad82ecb3a2a42c5f94b2b629496ac60a52bca58598bf2ecb11570bb52d2f5642ec58ca18ce4b44b99e18456417696af652cba8cdb72246bc98112d5c53d0ad8c34f4baa7e15b2cca792d2464fceb0acace50cbf93f25e624a79ee19e32c578b09762647b8f50a71e65e47a8cf13632c338799ee42c891471a23342e8f50ee28e348f70bb1545090b14a2b4b11791632165493b5c42f24ecab9523085f8339123447a92d15e6483ccab9972a47a8d1197334152469621526b82bcc916e3444185518625c35cbb1d63dc854554109797633c548c127e53c58c9d8af27e60cba8f756c555590b8a16e48a5872112af9610cda969e8568a5152304aa9634b54907994322ca482c58714e9d8548621e452c7f08d1542ec9d95e6645e4688cd1792ec568a514252458ac62fe0baa19ee296a78c794f3ad3945c20c20ccd10a1124b93f13e14e758419a629410e548eb14a24cbf0a32763dca887717e0d25898214a284668a31ee29c9d885986a481b4c114a1622a4d11591862a4cd2922c8564a4a765cca89531ea34c3b8a11861869f8eb2dc1ac5389d949334688a312609713b524f730430541085216618264d333c224334992c4ad14b1413dc508b719e6b81fca312e684918589231467b8d319e296bc86129e2fc9e94914912e8b8eb4e507))
(br 88
(k 0 0 0x0)
(br 64
(k 9 35 0x42d8912b28e2946b99b2565fc6ba922944b93f45c668b713f48c48d071d6549952ce50c18849c999523ac5d8551174b47b973564564c48b212e33451861c9ea925d4968b31ae5c4bb6841259916130c1ae4bc7993b1615c49f92b4f47a88525a28434b62056952ac8931ee30c5d9990e417624a1e15f5c40a88716e35c1a8228a906aac8592fa6e4cc98217532a59cd09710cb48c33d5925650c978c30a90972b66b92b28659cae98529e5d42c6678d75c4d0a169e97d1e63acd899921e648166e08d72c6c496732a41c998f70720c4d89a1182664879556d43c80b330454859946468b71321322346d059b02224538b709a2646487905a1141e8ca15218ab21a429c850ba21ecc855c8b86b24650c838591ee264678c3564f51a28a842ca311233c5b8f70b33ac60833ccd2b29185650b25625ea482947719a339432e21124992d10f3247597613224c3c8eb112ca8648d108d42d151153cd510c49923420672cc498d745c6089eafe5d49f8eb1ee12b4f57120e58c9988588d54442d7310754c35ce285d43c684958a9196674a18b71ae4cca89533025c4f30879076442b4f730e56d7d13f4ed491896d4ca9151842a250c8aa5e32c96897a8e0f519685ac63424b46594352c525332ae4fc4bceb11549c2a5b512754c524f324698849c6bab22dc98860a1e6d4e9)
(br 138
(k 9 35 0x18212321ee08578c9164d8826b2217159c56d2310ca18b32a41528795f6d44481ae32d5915e50c21b0a0c4e097936a625b90c9684644bc8b31264ec7a89b11228e64973504c08b88850590c90c9235590d220e43cc4a7217eb982bc8d196a389c92e5484fca391a3680b20bb16547564048052a4c08c37041a4790658a7164838b717e604369122f21644b8f71a630c4482c9824cafa0d7166bc97e2644b93f28233ca90b64ec758f71a61471fc6786b1163dc4b95e30c3249b3020b24e4838c9614448870d21e4608520bb3244b93903489b10c4c8164358526448d12f2144984ed852fa1a44d90716e11a9caf63040a43f17115e3049c92e548c49bd36a664838870c2674c0899186304a0a8e0590ac9522bc9db0a152bd9d539a6d43089c9322aea08ac9ea6048d0a2085c1054057829564bcafa0c4590c20f49c86d0b42642646b27e43c3f869042166c48bb0c233c2ec5910f324c88c8912132a198134411a29cc90970bf2bc309812f2564609323b89d8c13a417d2a57312f3d43b8f72ae0b468a621a50d62662e2798832aeb395212435d8934228e48cc4ab21aee698b1236143cd311860abae254966144108895841521ad711925e429c43ccb13641d592862e2d0897a62504cd0578d212426c116a09611ac4b98f0cf24c5ccbf1660fe2dc790498f233d311394ec2b63f85395751cb989199e1a4a189710724c1bd3b0cf064a82658d62e22fc358cf21616531234a91233a42a467932152449a11740a9564269811821dc188890c21b92bcc9234304548317343c9d10d207ab08e92625041392bcc91ee3ac698c317e20c438772ae2dc5d9911123a41093b2c2de864b42152368f533a34445)
(k 9 29 0x1e615e304438990f226c1ac892fc1c8a4a5653c6b852885184968cb17924c584524f70ad1ee614a49892c232c3dccf045685790c4b421e4368a92f6344da8c22c29c852ae22ce04695e3d4224cf2a4bf9852e243cabaf2684348a09ee30d47014e548bf504892920f2d086ba7228eb88ba1520a7524ba89327e55cb897b57c6785995b48c524f7286286bc85795f2929c8b0859a9233c4c8c114a224b394352d3d45c30c15b2ce35ca58eb1a6305470f666d7930a5dc6186d0f72ec19655d5933cc0a2e4ac6885dcbb21e4ac7b8d330630d490cb4cc3cd53276246e4afa27a1ac2a4f50a50cd2b4f70a932c4ecc11ae196498a39868384c8668a92243c89b1961525f844b420cb2344388b2c22645d92d2fa608c30932cc2a4ad0d092d2ec2cca195216435d891d63a43c846982334368c2126292d0a622341888714e30c598ad12e584ac8e90b21a44c8c119a41c234f73321e42eaf26244f8d35c42b40d62244d88b1324bc6789397e17ea485d2622ec598b89ea13649952bc82b4451b46985699a0841e89a1122cc32c2fc2cccb2a47aa823a496931342da8658d739268464819c6095334213c6684d1163ac7b8bb564e4854ae21846985b13312e22c7b8d33427a87730225e9194b234152358d76242a46586b9261843b94a15232cb885497630c7b8d31742a4e94f50b))))))
(br 169
(br 57
(k 9 35 0x2ce9694b26666c4581133049f2c626c27c5499e262304969712c65dc49a66266bf84291e15f3043c99614b55cbb42c519ae4e442d511512dc44c60a2a1a25f867ab616a56c669274fc2b6678cd0feb985f86599e35d3513e17d0b2b64f4b89932ba664748890b65445f99b19a5ccc797f1624e45194122a52d2b03d4bf13e3246692b2ce8a8bb3cc578d315f13d27e898c49551463d493935564b98d329652495a5e067a264ad1529224eada7626617e1428587913226c528cd1a64ec998af55c9fa0a07f4fc698a326656c959051422bd2305ba6625a4549b0bb2ee79820a5d97ea49a726a2844195708aab64789316552c4cd3f115266b184e51525a594999491774d52b16715926630cbf97316e5f92b33e97858d2b62c2fc678b3a5e62c79a4e2c68581955b0adab25949699e4ac324aca1619e3f89a92d5dc9f89f9274142968593525e5084fd7724c4bc9a8a12561ac4cc9327eb19ae0ab89f1512dcb39769c8cf1ae49c958891261269a85b9272568a89719a4bd1343c272428979352722cca093d10e56c9d9764b4b994912642c9f8973ac1524f88f0c91fc3c8858cb22a6099926a4e449d5910b22a4e4c7aca56c2164d49195b12e519595444ecb988b13b52c35d2b0b6498588a5860a764f9631ae56d7f10b34c1fc6990524656c4997e14b454938d34bc13e0fe1364f86d08f164388995043e9512ba58444a2a284b287525e4d48293d1ae9f89a95b43c28c2a8b70d21dc15aa8923214498ad91624669848c7f2fc22d570549162fc698930fe28cb513b085276a599a2922ee9a9132468799e12742c5d53b3ad07)
(k 9 37 0x44d51246186838f525a56c598cb12f4f42ed4f27e50c22aa59572b653d3b13b2262ed61054a5e7489da6205a99e9d91325621ea3a4e12f41c9f867a1e1769886b28e1fcd710f0cb49c959074144548788794741c9313b20aa48979654cc28c304429511462d4688fe50c968a519a49c28c22cd713d52cb988396a12b5250f1494b4a193e19230453d0725c304659660fe9888792b29e49c9886ba8e44ca197325a5d8c689699635c9e8b1a9e22c919510d743c89851a0e50ccf42c27c8297325a4c4619431664ac9992f2464fc25a979767584b86092d2ec508e92c24e4458162ac913142575472fe22a09c962a397e21c2146696125a898899422e6cf8979516544557f31658c44cbfa7e918ad8bb142644aa9712fe5e56512f52d0f13f4c4a48a88748cd18256d134d415a56c1fc8aa8e224b196543c4f8971134d4518d329252c988b71ea4f56705497e598cb2861392ed4f05f91310e524ac9652968792615aa08a78a90a94b46699e22a19e588529a63046683faae1ea45897226186454aba1e2961a67aa4612f12ec294228e53d4941c25ca584fd074e45988399224c33d6329e3a45d9491a62bd3b0a927a2aea390f20e6b90f1522b46187114a2fc43879182898a395e64cb195f0af9766b95b14634cc794b29226c22d070bb50451ca5a7a2ae988b329e50c6593b27e8282bd1518634c59935286414a793f17e16e919d614b0bb20c1189914a32557136344b986b9961765f8932b62c4918a31a60ad28c6082b56334cab8972268382925f8b12ae62d4743c52d3106b976a194f1573ac59a164780acaaa5cc8f4bc5aa2a4b4658979624f425d5f2ee53c5b89f29221c09b4e4978ba9124fcb197f08aa728994b26a15144c459423062b256cc89671125d93f53c564bb91325a58ca5ac22a253d4923d0f0894ec999271ae4acf3))
(br 64
(k 9 27 0x16e2c643c3c8b393b5941e54730a5c5590f73cc42d150608cb225170d20c316e29c6592719e5689b11a0999272b4bb0a73ac4d87f16632d0b09b2164b8f310b1ae8786094610a32ca50b741c594cd5245246695127e4ec498cb131276608694143ac544bb11268842843c7ba1656c5991316e35c9d8a4a2e414969761b4518cb085334d88792843dc2ca2ccb18eb21e3d43487b142248605174f5491e64cca891322a5a820e43c9f8d119e44b1228cab8cb11a0e48a8c110a2cc618b50751e5230938a3aca09a96a162ae3d5311d625c304969664ec9f8938b34acf71ea14e96895b6a2949d93f17f26c654cb0a72344ba2e2766b84b429c4d0d730498a1625cad93f1d648c7ba6621e1351312d2d429c53c898a72c6268d713e2cc5193319648cb704533416626853d6532c3e88f0ad044a38b72262d425a599132ec3d8a70ce2624f8938b197629c3389f4ec6b99e03dcb342c55c469ae51c358a12ec528f504ba4e22ccb19a2ca608b516e4ec3dc6b9772262ccdc9592ba5c49692b0d749cbf89715f2ae16c9d95d11333c33d4b14a5da2e15742cae97110b4acd78a716e4f8b99d614e33d3f4f41768b865a1e79856823d0b3045d893142448608a719624c5aa0e2162e64ac8990724c5b93f13d3d4918f32ae8a95215b29c1e5471ae5cc4992315110b5952b12d33c415070cf4fc8984ac3e8bb1362850b14e2ccad8609ae44c9fa6619e9d8539e63ac0fe2ec3986725a25a858ad1aec6977186284d088b1d625c35cc145c35c4ccb29525cca38a314b41c2a4b1a7620e918a103d4d742c358a122c1fcb195909251cae92b0e64ec5189724641c3a87a19e668aba2614b45cbb02a52742cb89232c64cc9d91313e96891a7e22e759511e61d6285054f45442ecc1224c9)
(br 139
(k 9 24 0x469622b4649951574f46b89e8b12262fccc8458531ae2cc3f99e13d3246b8e6162bd8678b115a20c338d758c1922b46ba7a1f4428a14b432cb189727622cbd8d70f621451cb12bca907f1b42b4418753042bc6488514e4989d833ca91821529d8c929259d5703e11658d4b0b10b12a52d1132c69c89aaf623455c4b54f2f6578a38ce11355c44cc114e35cb38f32722bea589699e2969d89d97131665ca39871e657ca49392bd3d2ec13653c9fa8e4d50f167226304a7864afe758608f50f522cc98a110a19252caca5a25acc8b8aba30225a5c46b8932a4ae9472caa484b8bb3ac22c4ba9e11629eab94958c87a160af19652c6182a50f1672bca793b26a5fc419622142bc97216a387314722c258578ee4b4758f20b1124608499952f24f45992d15e17f53cc12ce3d4a90e21663c814cbb19e4485686529215a1c8a38ba1c41a4750a92bc15259a7a126449a20549a22b4b35cc2ca18c4b90b0ee26c68a9e2bc850a49392ece09732f24f4a10b316719b53c2fafe1353449fb2a0fe2cc4b0fa538a53dc43c4188b14b3444287712e15e658cf1ae30c2c4bb0933042c47527e29c339592ae1d46190f2722cc3495e33c4fcc112e42ca58bb0bb4f48d0ab93f2a56506960442cb29593126043c985332574388d10ea214a09ea3ad15)
(k 9 41 0x8a852c4b9830e6548cf166574a78678c148c6587b94624696a160f69c82ed4120a48d130f710b53c2251334c414a3b0a15b53cd09993165dcc08752ba58ca8855d472ca9ea920f752cb194f17e4e57b1150cf1a6899492dc29e5250b11351cc292327234d5f022ccb2a4688c112e1cc698b718653c5992d11517e53c6895f18634c5ba7219e5689f2b62844981fd15126294568a11166b8a30b2a26828c929652453a7e14613f44c588cb29255ccf4d41134fd151a22946495926a284a492d19a22c538d329653c7b9e61413dc5895e2ce32e9f8799131f4f3454ab84f0b62b43b97512e614388d2a725887510e16748d790c4a2a55c469125754702295e5d8d729e1ab48d4b0cb57c1e658aa21764284fd2328415e9ca0a2e64985e46baae2244f8932ce53cf71771e61a689aca29e6488281fd6748d81177176a48a88f74b42ec7b9470cb2a28997f1464fc6ba6a05f952b194b25a57cbf97b112324c29812ca35cab94f2ba5250b43c0b744d391523245194915e29c5fd3d1e69d848ca793527e7b8af1923cc9d91316e7586780d22a4a79553dc9f88d2ca56d3b14266875192126162214449525189aa1e27e898eb1ae1628582c4a927e33cbf0a117e698498a121e35c4587703c9465893d30c1163dca910f2c424ca30a332426a588ee6082a5411825ec6695d45507)))))))))
(br 104
(br 121
(br 133
(br 123
(k 8 24 0x1612362e452cb790f51cb595907aa78b594e574124b30532964b4ae8ceb320d2b798716f4bc8106913639850c535f40d2a4847ace8d89897d13e24c978a1ade5944f4a1276574968b35c41a4b8a265d8215672c25043989136656c3f8a110e24c958694dc2ec3a8892c4166204bb1652e44ec892b64ac96859a921fca312d1723c89b8a326424c5653b0d2284cd0348599725f4a38b38b34dd651371cc52581047ac2b884b48f50409a5d95d2664b5b51372248d9310932c4a9069143214468992362cc9e94105c91a2648f13313e504598ee132968968934dc2a2a48614c424454ac21265897e2fa2924c5332964dc24d5d1424b4b785f8a8a6227c5093d25a0995753723c26eb3856ab63985c8bf4ac4dd4107912615a5c8a31592c46695d584d3)
(k 9 30 0x9b08115a1525894b1222846489b9465d95b0a196265843c2ce97aa2162c393b2262a44d89ba5a25a1bd17040a2ea583395d5f4bb0bb226b18439161594dd33087a6e45ccb11f3ac4b4b30830de2b4518891624ac5656134c2044488b0fe5f4a99490de5586682ed532924f458a3e2b28b82a94623ec78b78ab30c0ca5d8ab5845642249e99a6592b49c23e9b9264f84995926ea081d65984face57c9594f5845197126254469896a1e1e421d1f1620ee2ad591674bc1a4b51615f44289915208725e2cc75a3e6045485da660e65893d2ca4ec525270b15f449c9eac224c958b1a2e08949c978851a6a597209e9764788115247ccb15d14613b574bb0d32c47593d15127a5d4a38d347c43d2f2824b415921c9e92f4b4588cb2828b859a569b94e10e06759cd2a5e5cc588cb25a52d4714761ca796b2be2cc8f8935bc6653312f2e63b93d25615227c25aa38d314652ca79332ce61d0f54c214a9a6217247d7d12d12d43ccf98709e6046697d1a68b8a9a8210f2e56104d8b11221e4358969522e44c85b0be30c698cd45c1ad330ce5442a51f10f4c51b08f953544b78a9a5a46ca593314655852c5893d2e42ed51282244b08a910f28c3f8eb0ce4b4ae94e2961ea26619cbb50c2a8ae8f2584a787f146152988eb0eb34c8d8930b2ab253c9895d554598c38649d624c4f8a92de8f85da2e2b247ca18aca625bc565812369687a9655044cd2b4dcbf))
(br 135
(k 9 28 0x8f35e5f8648990a92c44888f29ca88870862b45085b0b103d49b1625397216c3d85899654cd3054a663987aa36204284224a90e654c23cb513644c4296e0a751c9a9330a72e44091b2262d48b05b9624f8468ad0a12d4970b9162292a38a9a5a1cc8d8a111e204a309b16209b4bca388b14254c8d96511e5191319661814247a8e27c5b99a15926a4e4989510ea29cbf24611e152a989919a57c988b92c44086593e0b2975564aa8b929e58c9893926e5449f8a756c4f9352dc2fd27196724bbab2234be9893022e49f97131a544989392be1d4589235ac5154715328a458668bf0e64d49b9530b122c4f85c8f6698a9866a928d85accd30d1f049d8d1964b4979355d43124bd4734c112488a95641121b559152624b112f28e34d310a725a0da1245c88d15258a7231228e2b44b4b15642486908728657cb88732a49a847a923d464aca0b13d4cb9832de44cb9937147284c692d2628d89f1491a64b42fd532ca1554b5371374e44dc699721362fd1b07328aa18a4a62998438478c24b4ac87536a28e58847aca0bc51c7122c334565671725945f8ac9a64c44dd390d32c45152301748728aa9a5a04f22d1314946d1f1372265944dcbf08fa6e48c525532c22926988b25a1644d88d08920422ca492d11a584ad28a23e224699724384495d2e24e44696226a524a3923236508a39961462846591f09744c29d672862865f83a8488ee32c5084f26c47c519726485394b2ce082174dca7227cac84fa661226f5351954b4a18a396a4c413c5086116a589eaa897607732a4fd4f11a59c1dc8d97e4c4899430a125a9b85f8f627c23ca716157c23c4e55b2ce50c46a462de4dc969a61655253514315d4dd2f15111213e5f9b52722c54505b91e19aa297b2d646d1f1472ee1635451f0774bc34834c872fa4e45f8c22c45dcb72e4f7)
(br 139
(br 123
(k 8 27 0xbb89c8a72dd492e4a087525e1ec468ad8ee11e7587595b0f68f854a5a1722dd7d0b28851121d4a087b0e64b9320791125c88d27c26ca10a91fc2cd450b911e5889c858a8a6682a92209715257d410b35845c8851428d8498b73424f44f92f16213eac8691725a89c97d0975144f54117d2365484ca5a2b25a85a8b911b2a4a2ac25f826a584be98d23659a9227c5c9710f62143499909a3343c84b4b30f6ac88d36a2248111f12d1a4a288d33209f244891454e44e4b10892a4585650b128a2149795928e2e2b2923042acaa58a28d266456527081584b908f08f694a114925a2ccc49431424e4afa8208d282a487146cbb11f1620855944492f2b227258972194515991454fcbe8a2ac22ca356604b189127aa48a2a72a58514712be5ecba96f10e16c3f92f16a2b44f94927e2b92d142504d3)
(k 9 25 0x14912614ea289ea5a284a98b39551429b9a616e938a59522ce28447ac628e9f8968f546c4f4bf8b312d23ceb0a292d14e588b327e30c658969453ad5b0b73343392d10e4788111a162498ad15325c4b555171284a585099a2ce3594322612e15c328a096e658a198612d224509591371d4a716711b52c225612261d446c3168d8b9634cc93528ab18b119614552575089a5a29d710b10894b4d0ab218d5d4968810de334898d0ab22c4524b90864bab616e2fca595b12725c3426653715b54cb08692d6968b18e617269aca047a5a2055936a2c4b8941172978a49371965ec32446d4925c5246494e59418449c914b4699430c9102224a2ab2089604ac8812dc4b41fd374e43d4b94f4bb1611324e4698a5ace50c0e646a8a26a2dc9c91e2729f8b927c2449c89c85949e8b14dd590ad5c4be8ad8e2a5aa297625a0614b4eb27a4e4a197308644c5892e12d12e598f228a6181383d28a292539722e61769b89f0fe52429d630eb28a4b9a61762be34c54ab21763289909f5242ec972d62043c8b92dc4e44dcb111a3245d4a90a95c434d490d61452eca497226eb5869996264514972fc34c514b28a926eac84cb3e58c3a8969621e5530bba92292658eb4fd1f))
(k 8 29 0x1512449aaa62a4989991d661d1f09eab26652d18756c4b5432562a2a78a32ba24ea394b2fa1622fca9a7217e9193b0b924c2623343992347cbe85f9d628c47d274fc23e9c8a1a8e28e9898b13e4ecf705faa6a084f9590f72e4558c31961ee5995317eb0816e8f92d166a88c90648b951c969760af97e19a9892d47caeaa62a41429ba4616727e302a392b26a4b53758431a98a7615215625ca393d25a26c5497e4ecb98a3296a489fa821462349d89da9216e988a397e15218323d492564c4459510e2a08a49d612e24c2c8810fe1e45496628e194959511662769197247c505353dc2ec1d47b8a095f5245d96727e654b710229658caf9675dc6488d1563ac618a0a6a1ee8f95326293a3626212d27ca3a3e978a7))))
(br 117
(br 131
(k 8 26 0x14b4544e451cbf16a272538658932254110208129c44a2e11e5c85c87f4bc2844f91b0e62045d0aa4ec4084930a15cbd95625eb88971521845c88ba7224c6195d324a495912f18629ca59131372fc8d8ad102524ac8ea2aa9a8b391326e2ac14e66aaa2845f92f4cc09f2fc548ab25ea49510ee0b5594224ab09a53ca89464dc4bd3b2ae1564984794e0932ad8b08914e324a10ab1372fc5a89317269a160934dc4f93928a1cc5c9350af4bc9d8813dc1728b93316b5245c53b0d352c858a4a5e28e4bd511390932ac2fd4518625e3a861a2a0c9525710a2aee51d510b514c65aaa46d1f)
(br 139
(k 9 23 0x16644c4394713616619c418930852169693e25a5d4568310c2a282cd7511f2a65c4a091325ccb1520b947c5a88f1e452c5994958c58d150a991521c5a8b915213c3ca6e19a9f822656a3e27c859a646c324568cb17611aa28a2ac64fc2ec44cd30ba4fcb909ba2a3aa7207f2ec4998f15253c8d87917522a2923396329e1e44549327c1ac898ad42c454d327eb085c88121651c09723cb31a68f8a110a14547c5c97611e5698627227a25e2b97627c1664789e9394dc3a93f0fe438448f211e2ca4bca3a6e4f49c8a2b22122265810bb5c45a89e8f22ce4dd6145426e2b53d176194a39550d65149313913d5844f8791325242ed2f12416528e58c9cab24984f9762642ed4922a5c8498c946caf27a4888f15e55427a598d315e5c89905c8fe2c2ad9632aeac8aca3e0bada8a381ad4952c91869ace554d49595bc4b5990b0a965249f9355f41962bc7927e9b83cb3a27a29651cb592b1fc5645716f6741ea7211a5f4b18791124e54514b2c627a9c9a1322604b39751322bd1509d88597234cba9152465153d2de63cb19552fab8858c9185d91f216a587f15e489550ad4dc2ec890912342bca128a2922bc9908f2a420c8589f0f61a4b515934c871371234f4ac86525a49c9c94518f52c9fa8224e14534cccb1658c1e448a2a28aba869145264515a1139634308890b991ea499a538126b18b393e5c88704890211e4c93904092e1849585d2925c8a489f10e5a83888f89323c52c810b50eacc97d15e134a2ab213221ca92cc5c4a297333429eb09590a7ade514b391e1cc52ca2a3e115585712462e248c5151f4e41024f92f1522352b16308f24c2051f13e12627c469660ae919720a113c8fa265d843844a8a27cb39470b35cc9192b2261524ca820932925985054f264669471122e51b0b909925c1fcb309329c2724c8b32b45156113e1d4488a10f621ca08cd34cf7)
(br 159
(k 4 9 0x8f8ab23630c9d93729254c97933)
(br 164
(k 7 20 0x53a5e45a4e17e9697221c47d9128252c4bc6989395747d6f12d167324c78a131651d610598a72e44c8872e2bf89f31e4bcad859ade478598a734c5bc4f97e7b8d091f1862fc518a09a617752cbf88b0fe2aca3aca4cd7d0a311ea981222256f17d124348c923ca393d14e3a8518ab0ea5f4ab8d31863244791f15a8da165144b92b26a0933dcaf)
(k 9 33 0x57814e9c9432fa234989591023dc47cb95c4b08d6a6e9188993724c4f84dc2aa26e5cc7bb124f42e5c91834e45bd7148d510ab5f4999450f758489a2a22a9886911a27cacace2265c5650ab1234bd530a8a5e61815e97855a3e3dcbea462145a8a92662ce989392261bc47d7111325c468b09131ee1fc48c8d12e4b4b91022466189311327c59ca751c938a991314e1374bc3788d48c2bd710e630cac825e264af2ae4e5672265c4969592b6558935040af0af584648cb29e54d1548c3dcbf2ca02e52f4dc264654545a8ad14224c468a7544b887b8e62046189f24e5052b057ae24b49e9332b653cbb91f2d65849895d28e2b43f92b12e49c4995346c4dc9c95d28a46cb293d11232427d4124e4acb09532b29d85994b27a14749c49c855bcac9b919258c548832ea644a197d2a6454b093311f49c2a6429b52c64f43092731a644a18419590f2a894b4b410a9b9152fa58ca994f2965849eb1225a3491b59cbf14b55c5093b1260b93162fcb7a3eb88a793715262ca588b2fa46c52d2d10a284b089327654d3105c9992aa5652728e17e2a215d1f4dc2e49388231e418a10ab1a60e66693258cb8821d5910a2849994313e1acaa98f262264668b30f228cb0b1623ebe85695253854cbf352624508932a25c5411571424c4549531a658c8d8932e25446492f5742ecae81231dcb959c5744bcbb4dd591472ba27cd3092172348574bb58423d4105d9572662cc469612765f4989725bc508913121762e4a9282b882ccb90b323c52c81312284548f21022e45491214e1669b93211e8d8469412c25c44795d2fcf742c15649c8d96130e52ca092344c978af0ab2364bc538c32fd35)))))
(br 123
(br 105
(k 9 31 0x16e2820cd2b45b91e28c9908f2ba5d81dc8f0e423c3b1622d45bc650599323c9350990212344289127a2162dc5d91e1625682b48f16443c23c8290b2bab78f5544b28b55642642654116262cd4935124dc823e4790f30a4fcb58bb2ba4ac8995f5bc9d9171620b15148991a4d4b2a72058a8a9c98d091162448468b111e4c8b32ca2d57d04890723c4f8bf15a2d458ac22ae4ec9e9331ea51ca289b59cb194b28248d592862844997b256214a3a1655caa8a112621c7a94f29626c959412c6514ad923286a884c8b34548f82c49941c20e56495912b08a096b0fe53cb295921e27d3927e4d5370beab64fc43ca39412765f49191f10b4549fa6e4d44ed712c22465744997d282a28a0b1a185310a28b11414dc56891264308791a421c43c2fd0b16647c8f14245c45c73043a162b46695b27e28c5993325645d6120e11e5b8b55241994ac1855d20e47c85aca514c086649916e448b2b1a22e9e8c48aa2d42c64291a21616f42c6f3265744b94b12f1328a85996e57c8384ca262d48faa211711aa491522642c318b523e2cc1c93b0e20d24497604294629c59a163d48f8ba10a332ca8a3aae6e4c493f23e5752316509745c4ac5f93742c5d91f24c24c9696225e276ab92d0b747c234bb151525310b108b8b120c20d5d21e47c790b12ec4c81548d162c082258152420d71085931312224b292f21448c733262ec4b94b2ba47d5156421646842c6d1bc23e1648d09245c8504291aa48428d21c41bc4993225e43c8391325622cc0959162544b72b404291a57cce87f0c59362baca1743083b8569262644396210ebea2e27621caf92d2fa51c498570ba3d4b72664dca88499330ae23c518ad10a91855d2310a878aea0e9c84998b09b21caf84296e51c878b31464c447858a461625685887241c0d2128b141455d5127a1624484984ed550d6154a708f2b4379672622cd0b584b9)
(br 93
(br 92
(k 9 27 0x589ad32a5ecb28690b148c9c93d55c2158911a0a6b289c8ee2867a92d13914358c52d594ec33c579668b89da4e2c29b84ad572ca8282aeac83d3325f5170d28f82d53b2c24f848cc1a724acbe98d0ca1a4428812aa664d08392c259571082a46ae89584ad431664b44156345cac8cf2bea485855b14e57ca794329647c2c5591022464693729227d0f1892ca5c44787725a1c48f93b2c64dc8a8b14bc684b8915332564c688d2929889c8568712c44f49591a2be5f56508d0e22049f06b5840e26795f2cc55c691236645744f88d4c513050c5b15e23cb095d2e658c98858a3e45444d6711f18c5993748c44ccf13e524b2aa212626258849a9220435aa492b234a8a3615115950c59b0e27c4797b027c53aa2a187727a2cc5493b5c4256a8a5e04f8f5544a39b55c4c68a9112454a58a8aaa49cbd92d2cace8408cf2762a44491713e1e8690bfa862cc479025389f2b22a4468ad04aa198d0be53c9e8770810a659b0216697965059a9e178478b328e0f42989f12423c6788d2fc26c448a715a18c468b311d4909b08529c3b8a886930e678b508d2cc2481dc811662a43d03084e11a3483d2b42cca31512c44face15a4dc8992b0c629c518930aa1740948507a25a448b10ca204204b313eb08b08ad1020f4b886111a388a48ac8b15444989f11a2a4c69154c50b)
(k 9 35 0x49c2a4978499311a439a1656ca8851a1e2c60532cc2fc6942c24e859312b228c59a9e61c45d5b21eb085644145088915e43d5b0a91a41a50b0894bc8f48c2a227c40949112ac97347c20c2cd494ac14148ca930249c9892b4542c2a7853c8f0a391e3495725a5444493d13e858a4a56034aceb08e6216598b79512d658ca5ab24bcad91f62c2e21a49a9272b647cbd8b3525430878b13425845685748c409670c24ecda9712621429e95108ba5660c5995f2b247cb1a92455450878e62444693d17d12421e5152313e5248a91e2decc89db1627654822ab885323c43d5b5853904ed6728605931653d8705766ca395542cd088912f23c5887356414d611b750415959c9d8b2184d08751121cc3d1312cebd89dab616209f59ca925e8a854a56276089624aa9a1372859a92b6414978b0a5620469091ab28f8448a94d4a2842d872863d4b094b0d24c45794f28a56cbd93543c24ca0a729b85f92d27616323cad92d53c625370b21ac58d2b04b5172a4b313d3122dc9d9730d216658d490d61c49ba82117624d48f52ba2349db8210b09719e348b315f58d493365dc919151624f54323e14311a4dcbb8a62eead85961411a50c69336312408b114756c9697759c1a150d7d11718342c9d9a92e657cb58711664554108a2fa829852ba6544edad1414accd9771621491815f5636245052d246ce8a0a6a2465dca094721626aceaa204596a5497711a6e4ca9893426c45250b22a634a89994c42928ba8a17e2b46914253d0b2b64ac8f93d1661649199b2ee2c48a8312ba9520643288531a1d4ab9430af15248a826c49a92d2ba5144ed310ba95d2a496b72114d28918b73d4634390b123e24633d3119a03b2c4b510a2dcd89810c22b4409a10ead488fb321c4a8ae28d88d94110b2365049c8a962513))
(br 103
(k 8 25 0xde5688910a27cb926c48887843caf50c5753729e13656a364e415e2824c88d15a8d896a16122338b286122a4788d9594cc46c8b099514588b91174e44f9661665b88d85991e4ec2cc7722a1c4428b928e43c3496a0b346c2a426d0f11e1bd0b0b319c9c87311a2dc589470ea27c2a4b928a24cbf09f41c2e44d90b13e2c42a4b344c27c1dc498f5116599020b944c859063d48f2ca0ec3d93f12622c9686b26615a548af17e1168d85493612227d49106204414b328a21646c9908f26e9c88da265182263d4b94ec9390f117564a28bf11e69446d3328263c4393726a1368288b25e55497)
(k 9 37 0x8d84d91b2864ad412924c4879392bcac832a8a0cab58c4abe51c5046910a2566699b2ee49c992ca2344b8a707b11a554b19772b24e44983b256518514a3236224538af1523984987b20a20a9589714e4d4414a923e41c8794b2ca9b895ac22d42a445ca393650c9c96207328c8da661262c48797227c2ca4f44f8b32a42648b126224ac95115927a504449852f653ca88932ba9b82d08515127a1ac378ba1dc2288b0aa0f43688913e2344c8712e41721dc4993218c3d86124e2a4be8912aa2cc4791b0990b94acaa8671bc2a8b50b927c46c4791a5187a88da925445c87512424c4791b11a3285c8a358424ccd42c32a59ca49460a320e0e48a8a71522722c4f50a324cab91f48c3497213529e57c15d4728c4ac35a1e4c42c4bf0b10f61a4a09161064991f0832cc28cb946c0ae5c92f28252459842a8a1ec438519161a45513e14251c750b321e4785795a0932a49c889141264cd1452363284bc8a90723e919352925949984ca361ec3489f22e1d4569020b94ac978892fe23c459452b2554408850a92b43a90f13e51c9988ba72a58568b1312454518692ca41cac87b13e43c9c92f25c1412a51b2d4b7046c839062829c9464fca787515a27c8f88f09b63d3b012e8f92b26228c19c2c8ad27a47d232dc27cb32a2234b92362c29a8508b350448c4096a2442362ccb733450d6f0b542d13))))
(br 105
(br 131
(k 8 25 0x12b16348ca293512306f27e1dc4495653cb1a8e1234e5672262a231eb1aa6117514624a0a6e2ac8992f4541531cd1511520a5594f226cc848d8b26e54c545675642b22b4538f52560d4b08a12ac2c5394cc2bcb387319445c049285470d6c48b521e24456a3614252c538ad11a1a43c8610de4149a92323656454c8923c09708e5888f2bc23c8507e16c348f512629cb90a75242b45585191e21c658559125242acb50b52fc2fd1b05691e5ca1628a12f4cc29c49a4622ea295a266878a3ab25144d4930d21c4545b929253ca59b116a134248612b42c47922a225530a9a5e15a9a9493024cc751530712ac54c9994b22e525451ea48856458a463342356716751ca593f292594a79450b72468ba721ea414a7a3642d1f)
(br 133
(k 8 30 0x13754cc094f13d2e44c44dc98ab22ae9194f1721bc28ace2aea494b14b5f44dd6f1674ec2c4cc9652a61aca5a5a1721723f89f2e252441458aa645450a2e0b1564871370a71675648b93747c95a5e2b24dd412ba26e0a655c658b314253ac21845d88b0e6154a795d2625389f09f1d43c84f81d48729c9896a1ec508ad0912342b4cd0429724544587514227c990a72c414653cb930c2c51f11f0894dc224508cd2ecad8b15bc172a391f25e14ea48d611e21c17253a624bc4f87320c2b261d372b6a984bcb394e9589b87332d0f14908f2642642de4c84c90a878790961845a89b92d085664a71262ec8f9721461e444ac223e6682824493e5240fc4911a24c5a8610fe29c3589924423cb311f1765897e08f262879373165048b9570e64ed1b)
(k 9 34 0x969332e4658771352dc09b1dc2c4af0a722c3d853a664acb91ea32d231421d42bd5313e59428654c572662665c87327232d3708b1964785c9455242e458a0a1516251b044a861125c981162284544732c24b4a287716e1122bc3a87b2a62dc21c5eca723c508b148c21cad8b153c658b785c90526ac0a562b2b282e5231c48985ca660e28d89a8b93d44d425ea9ab29b976878972764f42e4a38aca6a16e9d85ca1e262565891476642762dcab4e446d4911b2bc2dc8f28a4dc4142c5592e2a98ad94e039932588a728a2444694b27632c618b315311e5d8ab26e9192f47ca0810a1dc3488910e4ba2614b0a64acb589b28655cb090f26e554b925a32c584af13e0d6a98a11235154729246ca0a2e11e45c9b87aaa62268f87a95323e4dc5a9652e4988ab1310f52e4598bb0ea2c44b88f0af5cc5a8a12462ac8f9912e245d2f2365049da2a1231724bc98885116438611512924d9392ecc69651814543187509b2d4998a305c94e28c99029d2f2e44796e22a23cb5897a66524ac9532ca244c313111e4f85c8914d40da4c96213e2a63d4adaa22a29a9811322dc999392629ba1e26a2c44f8c312e524af9371cc9e891a3628a05ca1e91af632c5d9152ca57ca493712354c6194b2364bd1f08788d2c647cbb13e4f4998c316e26447d1b14e21e58a0a0cb0b751d0f29655c5654331a21e21ea194b60c455650e646ca48b327a47d172825f893)))
(br 103
(br 131
(k 8 21 0x5f859cab11c58c9305d1520bf32459ca911cab8418b116e29c9bac659c471022444385494e16728c7f62c4499608e61aa619d6359d4b42c3489314b544264c322e1dc58d231471523f8d61464dca98c343c8d82fc588a942c3d9570ee46c2fc931861d48f0810e623c618549564584e4568911cc5448114e186478658730fe45c3d89123642d371722c82ca204a342c8d856a7624c17ea2855092204a88872366589f13211e264c30a329c28c8d96515a23c9796e2e48504915246cc587a8ab48c5c96a2464d458d3320a21c2a95114b42c8791b25e30d1f0ad8cb15b21c7320a4bc48c4889311608c9d8c306a27cab91f1234145a9562a632d370cb0a947d1b11f2e4af0a5956664b888521e58c49c8116a1dcb791708789f1922dc5a8850ab2b44c8310cb10ca31062a2618690ee4ed6717216721e4d4a393332c9d95246d13)
(br 135
(k 9 29 0x52c8da6e2a246d4326228ca728cae99221c3b8ac97e0ec2491b2be5c48b94942c62c8b14b2364cd3525e0e61dc4591b2722dc57aa606b46c98a460bf21648c4f9968f8a18829674dc9a92f2a64b84d4a319689829254a361965192f51414e918cb20c0c92b5510cb1ea604b88c20e4aa89922a2449890222e13644ca32161368d9611231a4c30828af17e52440996544988871062a66192f2263288a91b15e44c1c9a11065445897209aaa642ca326e46cb51432621922241646584da862c48f93561c4cd5b0924bc545312c21a5371162bc61871533514192408ad48c1620ca999614dca912d2864d46586916a1c498a260655443d91f24e28c544a4a0a2dc3b8cb29629645cbaa8a4cc244518a91965c53514322e32d0b0814c416459d5117e47cad8648a9414218af15950c9893528a9b8e62ce22c9b8a8a6a51d390871120d6458b112e2a447caf09b2865753722e17e42c9f09f136618a8a2632a0c22245d4b4b91491922a48990b2c226e9887146cbb)
(k 9 23 0x23e1962262ba5f905324b5a4e50c27a648bf46c9883248b27c46cad1620ca22c8da66089a92324cb54c524a0b1615a3388b0cb46ca78aa97e939510810f52ac204b30b346c98ac212d192938c9102939552a24c44f99648ca193b1273d42991e09688990a3d4c949c6188917e2acbf8ae089204a728c2ce2054f26655d710558f523eac8a70ee52cab8b104694b28c1dd333249189390a5ad2f17218b166648d4927564625532622fe5494108aa4e162594a8a5a0a34b54b0cb5743a941554565570c946d3709f13322c16658cab49c2fd7115a15a8d89b87128cb5026c24eb09928d88aafa5644f95230d1716712d2768b9a108da9e3795105727aab88714f48c5752f0a949c146a48518ab1bc899231cc5f48d9432d647c9795110e258cc989055504a8a6e0b314321c559270ab4bc51a9240815c9b068c8f1dd2310e49c21c9689b2d656898afa25a598a891627649ca912d45c27ab188925e4b44588f3422ac93a920ca2049f2e459c9686713e6144d8caa88ae15a478b5162614ba8672c62c88b0915840ceb393d1625489bafa1562769b98713752c9996f24ea989b84191e8b858917072684b08ab16a0ab224910b12a55502c88d28c10cad22e19c459611362ac810a99124b5490588a1aa2b393315758c4388b29615159d4f13d49c4f5491670f650c43937604d485685545caa9722a266447d532de684b09175c55909c4283487618c3b88b13611e4689b8ea0aa248a896322622c338ab1cc58d170ce93618c2786711649c51a360911564790210a23623c1d8712443d8ab0ab49c338468ee1a8398b22368f88992f11222c651272ae45c3388b25a47c388770ea598225370bf5448984290211a4785f8920945593e28222ab391723e57423c8da921531753d08b27aac88da6e25e3095208d544a494329e13c898770aa22c8f87b24e1943895916627cb9324bb)))
(k 9 30 0x2866487359c5758728623c4b55b2aeac97b0a94c423cb12362ccaf93d4dc19343cb98b1564ab93b27a62ca3a4e22ea092b0c35c414651d0f2c611e989412264ec9e95903fa6e1acb190f0a34145884093e20c63caf97b28e45c3489f23d2712721e48c49913166ab89b8358771422b50f0d244c588a94cc51d1b5842a423cba8ad31e4acaca1e27c8b9055240b098759d372f645c95a1e58cb893b0b14c450d1b051a36a4913282be8b39232365251f0a905499226c9f0d646c28cad16630c5643d93725645cad873126504b1047946489135bc1629b8a32ba1e4a89632de43840aa61525581524f8ce4ccb18790e65c4a8840aa62ac8d99a05048d28c958771220f24f83b22e124c90ca0d28f83294e28655850c939331469b91b3349882923391e2861ad1b08f47c23c790448ce1e4a993d5642347b05d4b426c4785f22649c3286b2c64f84d88aaaa48c959132862268f95626e9895212711e548549a946c878550c22663c8872a224c3a8a725627cb12fc2469985385096e45c7328e1521cc5f94942c2dd670920ba95127e4544397e152488ce10e2a8930862844f8b714e558468ab47c51d0f05098b11a5494912247c58d0b46c1528d8c315a2844f88714e4584ec8d2ce21c20a30846912548450aa2143a84594e4b8114ab0559125082e95211247c8512e27c22a5592222a47c7515a28a5395e1530891264d4ac8d6549a12ca5441565787f24447cad0931643a81acbf42c5388a88d5149b8ca0c958417551156408a891f1472469983695623e328611351fc266398ad0fe244959990caa9854d3b4542b29ba161591fc810b12168d8448a713b5154933507))))))
(br 139
(br 148
(br 59
(br 117
(k 9 22 0x8f992be8cb2ae14547d232a623eb994f173196514738bb17248c5aa72166ae89c89ca469a8a9a921962bd3704399251c8f8bb17429464864ae62d42ec13cc914ed78574bb13e60864b0e26e19629c3faba95891a3615b32c60aae9e8658c9182a08608ab99247c9ba5e13f14ca291f29e5943f91b073a8a4d479ab23025092f16ac881e69e8235852ba9c9492e44285098632c3a8b507f15e9589e90e27ec889f0b958c609a608b30c11a30ca716e2bc8f89f2e4858751960f25292f11f0c32bcc90d316e184248810da20c890d98d22dcc38af2d42d44986d0fa2344491b15e609d229e2cc6087b1022a44386096a10a4f8af25e23c272b9a3e1025acbb0c4a3e9184f9ce294f70b31a614a2a434c592dc29d9b1e6324ab8f714927c2a4970f713e41c5b99b1b43cda5050a6ec3853a3e6842ec799ce2821425497916a47c839a1192164409352d6565910c130c2cc2cc409822dc5286907a2842dca92b60b31421c8650f647c8a8d31867983392b0d361c5996a1260f28f8e72ba32c698851420f4348c316a10483a723162dcc95cccd)
(br 121
(k 9 27 0x2365f9261ec4d92b16642c4ba9219a5084490a0cd7351f03f99a4584599619a8a8669620b71962c4cd62c5cc65b422b25c85f94e39c0cd08ec591f2fab193d0892fc2dd1b24615d46da10bf2c6a485751b14e27c5702fd4546c979372f64e50f1965d8830931521665088b10e142588a51ce2e44ac9f11526c4bda113f25c524a71067b88d9862ce6b8a784b97e4fc5145d90b2728f85f846a9222485035a8a6584b86a12e2c44709711f2c4cd16726c47c2c8b127c4dc43c2e4f753c8d93f12e1474e51f2842e4d734c5141965d8509366687510630c32c618831a6438698f223630c7f0a14ac2ec21cd32b230ca70bb4bc19a479870cd43c4b8831a615211869a561a6368a717230cb10659121cc3187f0a6026588c28bda1e46cbb1865f89c9532e62722465f8cd292b193f25e8f84547f15d31226c4b95927a54c9797627c1d4a10f229c29cb92cc11a5f97b10a1cc448a71062c45c91f2b24bc4589b13e59ca38919767b84acbf35caf)
(br 133
(k 8 28 0x58c5a9a64f9664ac508a53dc618cb1922a423657d4521e5f85f8d361c1eea48d647cad8958bf11b59c618c96b45fc87ab21ee3c832cab9a65886988797246c5285096626c6788118632c649d21763dc97043c748bf524d725641c588c912e33cb09152ae5ecc395d196a988d8f739c17e879791ee5646491f10f66cb18b31866692f05a92625cbb95b10219e568a51421e44d8679522c4618c920e39c658cd23e61ca9ae618155c8d8599ce2be698ab8cb5146ba7a0972a4658f71a61143dc54ce925e2fd490d30cf2ec958da12e64a822ba54d37)
(k 9 40 0x2922ec589152f64e4ae95f0a79ee172b589315a2dca2a9230427c74a9e31e588bf2f62ba53d7d0f759c52474abe2ca9c8a4aa62cca388a93928a2fcd727a69866a0e0b2525412ee1425f44386b10f524bb95f2a63046487d1452cc0e634c4997e6b887a2a2be9786ba8e28a9c93d0d7504bb4ac35cf523e26a51ca087b29e5647498f16647d3715321e35c19cb332c43c608b339c53cc0895aba21eb18c92ee39d730d302fc2e96614c348a49d21a66ccb99367b824c529733dc548c122c3dcaf1631ec648cb5f4095ad64d4a498f59c498ae9d21ec659a62fcac97f0d35ccbc87d11e204a3a1e13558c5f8b357c4acb72ee4bca0aae11a27c4d99e1ae12635d2b1635cc3f85b19e2fc658e730c1ce43c578a0aa658cbb56c43c4594133221c9e9872f658c2bc8396316eab8f714547c5c87b86d12622c3a8790fe304b995b2565ecd08832fc33cc916a3a45086053d2b220e29d6715a0af2846d1364dc2384399626e2bc2bc8719e358bf1d22ae7b8b397b1ee53c5da3e2b253c9b93d15941d3534cbb8574c116a3dc3c9ce095a8219ea28811822aeae8f51455642c53515d2be9e98b1ce7b95b1922dc6596615e2dc1e95b10a574498a718223c738cb1021fc748bf30d2309e99f54c5950f14e2fc7493519e204598459ce2a44e4699ee4bca495b4fc5145ad5925c2a433d3d1722845a841cb11474f4678ad34c19e8799b12e23c9a97f18614256887a8e4f4a099a16741c95aee30233c4d50f196c8833cb12b65d8c08beace6b86b84b9a65f86b9d21627a83f8cb11e0fe5d8514cb43c54c4799e28a9f8e91672fc59cf50bb35ce707a97626c87ac60cf2825d9530f219e9e93f2cc26a4f4a094531a684c996f22a3342c8b90ce25cb31872be1265f96717d68c2fc730c120c8785fa4627a27a919ea5d8e73dd1b))))
(br 89
(br 33
(k 9 22 0x6b91613e0f2499822dc47cd305b916548698d7126514cf08b1a66586083289b19e698e75bc1ce19647caf96b2e65654b22cc912f58c39cc30d71962165fa361a633ccd05491535cd48c30d72d4609572c63347f0649ce23e698bf2364b8698a19572ec6597312e30c66a721763244bcd71a65786b8d3186514588cd2c69f8d325e63cb98831822fc2fc4f9ce9584f88712b39d9b02fc9353d8d12b0be4bc9f9a931a30447b1617639caf2b20c22fd6319e2dc4ac5d88f0bf33c4b99b46c16e8d9ea47cf7163142141334bb2362721526690b47c195872a60b7152284cd5cc5784f90619aad850a6e15e47cd313939c3042bd3932c14a748cd13e15e2b86107f1ac4dcbb15939c27ca2a1664827c6709321c5f4af09332c2bd3706715e2c6ab94e15e32d7312f1fc8da567582364b87a97635d8b34217e30d730d720c4584f92f3ac2fd1f0c59a1081284cd172514f70b51763dc369ce0f2658b08cd4fc2ec47ccd23622c24c971ae4bc3f88d87a97e19c9592f42c22ca709314239cf752425e21c5cccd234ac8930e208d58cbf1ee1d411ab292f0ba1d49e9532945a8b92bcf3)
(br 46
(k 8 25 0xa28f714214c1872eccf42c3dd730bf58c2a87916a1ee3f82ece72bc2848599a05a97e2dc408a11722a43d47f3dd2b0cd4fc2ec9710b4bc53c164a13166a4a99592c263495836ac626c2853515e16cd309327a5bca28b919e284648d346c46c39c699592de4fc5794b514cb08f9762dc3985d99e1fc55caf27e58c54ab614e2ec32caf0bb3249f85db0e0ae8f85da5e033ae65789b0ea54ca488119a3f864a1610e23e669ee2dc1fc5d9261921ee5d9ce75846822d611765791a64857a3612e2a87b0cb27e1ec6b0e223629ca50591d4498830790872a4a126a097324324e72047b8b70572c4368a091f14924cac864a8a2dc564a50a92c42dc812724d4cd0a129239c5385f9265a85d972798a5819c29254916a59990bb2d47492f2046985db6a1422a4af0f20813cd3f03a88d2ec5a8459522c6678698fe05552c9322a16a9f89f8a916a57b120fe0fe5d8cf15e14a5f8b946cd7)
(br 202
(k 9 25 0xf55bc578a594f26a68452cb19a135263c8f9992a6b797f27aac852ceb0e72bcdb8aca46296be90b55c52c584af46c0d70ad3d0af39c5f8b125e3dc799994fc4dc55d3d60425659c3ac54af2152585732eea5873a7e196ab9a10ea27e27e9e8f51430d752d591ee408b7b322965e4b093f4d44ac759732864d4a793f46c1e42a5591a66648d9352de4fd7d1572c2c08529812fa3342c94f2a62c24dc8d3324545bd5930a578ae22a1ee79a964ac8d85d94a50c3a86f2e6634c095715cb19d71375ac9f88a8931ce56446d632ae5787a96e0ad3046691f14233c658e731e2366b93f2056513518d4f4bc95315950c585632ca12e42c798c29ee5f43cd5905934c5647aa6aa58a59350f52ae53d3d46c1146655925e4d49e95a41846824c6b1ee26c5f8cd0352845695215e2a8958e239c7a8c08ea12b17e2c4568cb2a4835042849583ac59032d4b164a515a2e4164568e22eec384b9260592ec569ce1065085683c96725e2c95ec282b4e766414b4ad8518226cac82a95a0c47b8bf5f42b24099a11aa085c825c2b98b1643986b17e2e48d19e20c508ad10254a8a27a334b08752362a4284609a62465784f9862c45acbfa161a916e1f48d8a13ac2b9261422bcad0f70b1176469350fa30c5497e1267a88f85d9231a62c4f733c2e44f8a10f24fc618af12e3ace70f726a2fc498810c2604668619d617e738a91ea9585692b08d2a45c89f27e34c509ae05d95a234bf0c22c45088111f28a142b299a1526b8b93cc6d)
(br 176
(k 8 23 0x55c8a8a91961fc39d3f1ae58c3595e29e48c478cb1ce1e69fa960e732c9709314b35d1b079043982a586b26e858858a134c27aad93926e4fca792b1a632c0c11e4932c6574a495322a34c6586b27ea58298b198229e958f329ceb13d30454aae53cc891529627cac8532721823acc91873cc21d630f31fc256438af1966b835ccb46c6997608b1762e4419ce1fc8d9632721b47996215e35c48cbb13f30e4f49594b3cc4b83d4a922a25c60a361e658839cbb42c52cc31a65f85a852d1b35c369570fe2c42a50b2c634ccf0bb27e52c8d8f32724ac27c5790e2a45885b14a1fc5b87585ca561825d8f32722949309315e53ca093f2be1b4a497e2362b4f514234cf7)
(k 9 27 0xf32ec5f92f0c3a4657cbe9412927b90b11b32c574d30d31ee8a94309e9763dc2852f28232ceb0eb1ee35c6990b2b650d5923e1730d350c3cd5361c3ccd71d69c8234d30f72e4ad8c123623cc58c317e42c6488f8bb35ca982ecd732c3dc979e633d4b05251b52c6792f1ce2967b9ea1623dd3f08115215e678408793242ecc117d29c15abe85a0f26685c9621ae4aca48f31d65fc5c94a54c33ccb0658d719a324a52720ad125490790c48a82509a3d44b8a90da50825d390d33dc164af8f71d639c1ed590323d4be8711525d87b8b91943ccc90f733c324bf18206f124408228e63245495a46a8a19216a458eb11f34c478ad0bb3341ad1b0d733c25c35cd31ce5f847a5e14225c294753a42725f8ae9923ac748cf2bc22c8d8d314a3a42fcaf23e20461ccd1ead888591b1ae4e4d695d1e49f81ce5f91a21c478b91023ac39c7d246608c58f314542cb126a12e2845287391a23c5f85f95e15e678408a12e42ecf503c942699ee312ae95753c678611895146082be469422463689b1822fd8136209ad485284d564285a10a116c4adc102943f0f23ac648c1614268b911428a458971d617e7b93f097304e70609ce2d42b4cf14a2e41d09b0613dc2ecb119e2953510b0d713e5d93f1822c40e93519e23c3e92b32c286184a29764fc3c8b53d41e4388a527e1fc3684547f0f72d69c8918979e63ac6991b2ec1e44d0c91d48d0529ee6795e142a08284bb23e33c1b4ad27e52c7b8eb07262c3044b0a11f45a87516e3d4024a50a519aa2959525c90a449963)))))
(br 69
(br 117
(k 7 19 0x9184d9a61821d26985e05e5093d0b947c54ccb24c4688323e34c428971422945b0bf94e5a84fc4f9a62a44504f982738a98c12c612c798930f30fe2848d1722d4af0b51c434d0b0af1823a48597d18b34c870a916e3a43a44f88d0ea584a4844a7a23e498872bc85854a8215e738cd32414e5e43589f34c8f8af1527b827cc11721264b8cd093284c3)
(br 121
(k 8 30 0x47c1957329615a648a122a15e2ec3587f15a6188f8569864f85d8a199a1ee5b8878d23d45493618647c7b0bb13e11e5790b23652ce709b1869585d90f2964f4a714b21e4188f8a716e2a47b8b12e4296ac8a11a4ca95327a134308470ea224588cd15a1fc4f8bb1862dc4e46523ea796330e316358588aea9ea289b09b4fc0a153d6743cd306749f34c5490f11e21ed591f0be976578a2a7e6581ac3247f16aa59670ea1a62e46488f16a5391f1ce2bcd7)
(br 105
(k 8 23 0x35c2c26baca16e2b448d0f26a658a9ae615d4aca7aae2961e4748b917e6842344547c286c5b320d228495943196418958b090f28e26c5687f35cab9730d727c9f91f15316c4b8cf15c35c1e4a119a126588cf12e3682344d4a114a2b4bc9ae5ccab93f18121eb185b12b2aea394319aa482b4cca46b18a112e21c5f9612ca57448d994e448c750cf1b45653529220c6b93f123504b58acae610e35d2b41c5742ed6521e51c64d2b2e61acbc8a5a3e29ea49231790a70d6292a190e5cc1647126a11a30a5288a0922d8539262be17c570a148c62c5d99f47d811ad246ac9ee2ba564073575810ad47d452e635e184348b085209250963126a483789321e454b192b6b4302a28ba0b25248f8cf16a54c669592ca574b9b320da2c6a492b5050b)
(k 9 31 0x15e1d45f82fd731ea7b94f28641c39cd710f09196235c48cad12e15a4189f39c14a33d452ee604ac8cd10aa488d8af58c508739632b248c589ea23652c6692364c1720dd1b50c8f8bb89b15e584b59932ba39c564ab9472ba584af8cd17959c548588cd1a473a4629c2a51f31653c26c8703e97e50d2b0cd14c509ee15315e4e4af89f153136509ce53c3391f1062dc5388f2c650cc92ec21c5f8e71ee2248f8a124c15a2c443ca112609b4d4ac8931025a87b39c2b48f17227c5b85a97e58c16a8d8cf35c8f8958cf41c33c478bf10e1ac7491f2bc2ed431392564d4b188128e25c6489f16e2e4a191f1e4c300e9ae17e4993f16a1442b4418b91366181ae8d93d2f655c879591125d88716247c918c32bc4b88f93e09f30d0709f2dcc10b51aea58bb28235c4395f0f24ac9e8832a433cf514a0e6569571620652fc5c8830a93d4c90ada964f45a84f9ae2b51f0792842a49305aa960ea8f94113615a5d91b30452c878e927ab98292a58871822b5632ba5ccab93d1d22c45f94e161204ab8a110a324498bb30c29ccd0b9b024ac7a8aeaee296ab849a9e176a08a98509aea286790f20ce711b14b29c87af61622945a95b2e620c3a89f30e284498ad049324548791824b85d8be94b2e657c588a497e284498afa8a29d430832b45cd0f0e74acf70c31ce15267a0e85833c15a2954b21c5085b0de20c0ba498832362ec175434f4304a3ab26b82a54b5044fc43afa015c932a4d710e284791d230c588bf2e60a735c748bf0a72a4b99394ac51d2311b55c46ccd12319e5acc19a50cf28e27d733225f47493f17e23caf8bb286578a392e0578d65dc46c7312635ccf1d230c2a48db064ac508c143c256b9af605d95a9184d99a57c184468d724c4785b1921765086093e24624c4694e14b2ec970c11392b53f022962878cf39ccb))))
(br 79
(br 121
(k 8 21 0x16a69a96ca9452fe4189f8a152430c8f09ea925d89f9020c32d4524bf15c26c1fc570b552452485102668890d32b42ca528b512f284525631ea39c8f93f54c34c2b4408c30f22fc5b99a3682b8830da16a5f8f51ce5885749f9ee1762189b1ea1bc408a112613f214a288131624d950ce3aca90b2b3267434ca2aa6524cb09715a0690fe668eb1962b56b11e1e42b8658cd2a4418659024bc6191a1762e69e8b516e196a991f1865788f9390692a4408791372dc7a8a10bb39c2a8671633ac579720de2bc29cb725e4fc8a88f0fa5fc568bf11a24c5c8810d62a4d7)
(k 9 30 0x932fa09595a21ca4a8606686a614528ad50c8d0f613947c9a893176a5847cc13a45a8369621762c85d8b5284d315e2562fc3e86b2be67c5789b2dc1ec4dc9c8b3a8a5742b54919f29e499832ee58c20d534ac2fd790fa1acc117e32c9b96316b54cac9471524d4538698de5e43587d16e4d94b43c4097f0224cb16a2c4389592ec5f9ce23c304b908519664850d4b14e1a65d8931622e4648810fe2a4579531ce6782fcbb14b2e659c5cc4f4cd50c10aa199e284514f53dc3f8970524bf106305670b514958ce916214e6543c95310e2243685f0832c4569422969b8b986795a63449a3e698428b1a3e2ec509372862a4ae8930ae23c334478e626c5a97f17225c6f07b8a72ec5687912e20c810c10bfab2504f70ce25c2ec5f97312ebe84d99e73823cbb32450c698a5106284588a91572b43c9591922b217ea488326e8785d93665a160ad16a858cb2822049e97f2722165d869a562bca39352a62dc648b927e50cc3064a16838448498be9862dcac86f12e186748d353c5783e835aca1a6508af4ac2e452cc10b929c8302dd4f604b0846acaa08a58c91862ec95996296594abaa60204c12e454a96a48d79612f6594ac90b2d654c4798133647c4bafe09ca9e3dd4b19634cbc92f16547c47d6b2165fc57a7a28e5050714b2a632c859ce1a60742d45c8a591e2a51f1632dc3244691254c02e60a5619a2d48a90b0ae1d43f93639c34c6095e0c11e50719518265852d471924549c8a5a7e29e6992b724126669c91ac28e8f93f2d62a4648b72fe41c47b0e16f34c5791f2825649c87306660c8596b060a56669eeb99d601c50b2d43689b15e454498bf14911a6084995a698cb1022a4d7))
(br 105
(k 0 0 0x0)
(br 64
(k 9 27 0x13d42c9f8e925e58c4392b16e18221e659ae3d48f83050b20c3248511b41c41d2309319e3f85b88525e508a50cb2166682a65b9351965487508a2944690b14e1ec979e60cf42cb90cb0a743c9187b33254cbf92b1ae1acd585b0ce2144191b15a61c6789b39c0fe35cad0b91e43991f0e725c29c8d20e1ac23ccf1e62145b8a130c0e711f3cca191e1426b86b30c35d071522945396a16e3cc358f51422d4918e723e50c858a73dc1e44b8b73021843f88911a26c284cb1ee33428e5388f19632495982196528a983f9923045a8b925e3dca93ac2b25389788590e664ae8439866b9150d718242c8f92616eab88504132426e758d625c47c619e643c3041825687d0d62d44b89b21ce716333c30439c6733411a6b93d18648c15aa297d2ca5849a9491861f4c09431822d4e714a0fe5089e84799a52cf310f24caf8548a120d1b14f2ca10b27a60a922d45287592347c508970cd39c2c63349b16e2a4359933766944985b21e2949199e0ea4f4a708799a959ee13729629c8724610e738cd0d63ac7990f32cbb)
(br 121
(k 8 27 0x8f94f334b70af0a64dc893342698b0ae1ac3e8611532dccb069196a592b0af20c47cb513610f32d672160cb2dcbb0a98571e41747b296184c387d0d62d4b186d23621c3f88312e106399620f22bca725e23e7b826cf70a597d21e6bcbb09a17956c9584329e3f89711250c538429ee564bba920891068d9431622d86bd49112b98a2a3e17752456d1f22a46ca78b14fc2248f8f22c6296296b39352fe5ccbd92346c1fd3f3d44fccb0ad087ba61e48f27e25c2c49b09a20c08aad96b10647c23cbb136214892561122ed1b11f10626cb592b06e3f823c8d2367b81198929caf2fc23657826cbf1964bd3f2166b86b88f1ea4687d0721e43693f25e4dc9588f9125f86111f15e4189b8831a43388d94b0892bc3393721e4385792e2363dc4491f42c256578f726e19c4789729c3dcb70f51064d8eb14224cb9)
(k 9 28 0x2fd1b25e1e4378a711e2d450cad10e216648671060cf46cd71621ae7a87ba4621e499391234ac509361ae6087b99a2dc690fe1064984d8fa1940da499ee04a24c7b9571ea4687b14a29e294b71624bc304a70f703d1ea8d8c10f555c1bc7b162294bf0f54dc3047ba1e02ca56469432a643c538b71621ac4d8930f723caf0419824484d8d71794f42b8af16242ccf052c692866b8f528e43c5795716254c358b617e10b0f6a192b14e11a4196b2b24bc9c9ee54c4993721e2dc4390a049a7a2e94216310c5397b2de294ab8c147c28655c428bf3dc3051f25616c7a93729e56ca28a148c42c47893324bb08d9ae4bc418cd16257cb98a716e4fc4b92341c29e5cc9b94127a1cd0b10f634a38b71074ac6b93911b52c54d3f10b0c0a36b990733259cac99e06b41c1e4d719a5788d8bf079126564d750c08d27a4e44d8de578318f61f4428c90f215c5b8bf1262ce8793f11e9199613932c2bc832561960af24c4195d4f4958a129642c3e99219639895a5e13d3249b05b99232cb990b41c19924ccb25c21c9f94e2d44accd0af2e4eb))))))))
(br 160
(br 141
(br 59
(k 9 29 0x34ccf0f325c2fc9599a4c84ca4e2f2438bf9372ec2645da0a1ee0cd2fc5a8591662949942c2fc859992f221cb1858cd729e16642cbf1e639cbb0cf2642d4eb12b1ae938618cc97650858cbb33435c5097d20e55c858991d6c086b9821365e46784d4c1176334b30c11761a4448731e60de5797e7ba920892845a85d90b332099634b533a27a3a89e8cd184be8890915e45ba921158902d1791222fcc09a9182b89271764d4b08492c410762c418a11822fc598f70f319abc9c11712449917635d150af179216658830ba21c668f70fa2d5732462c45787b26a1746685b2be4dc3795312e21c41966196758419820b33dd2b16319e48ca99372ec5b842c5d92b28e1bcf710654cbf0ad91e1763598b11620c4b89b0922cc969371262dcf314213d2cc2ccbb22a1e641887153124d705d90b3cc2585b0c61ac2fc7b0f756c418b511222c9b89b0b330442c4d4bb33cc58a112632c7590713b27e56cc794713d54cd715c48c608ad21619e5d8599d62dc304bf0f73cc508439ae399522c657cab88f19a25c5794713654c2cceb18632c2c4d30af2a651ccf15f39ce9)
(br 69
(k 8 26 0x19e3ccaf0af33c5b86225a5d82846b0a41ce1890b16a284a18d232c608609ae21c3245927641433ce9059a167589ea0eb88739074d433c85962049a6a488968a151c2c961176132959ee0eb1845d8b51423a4488496243a48a97926a2b42dcf719e304658bb1b44d4608ad14226a738858f72ec798e90cb3acc49120b507f1a4d716e6043085d94219e739790e732426cc10bb22433c970cf166214af0e7414304e915b3344985d8af29e55cc09961767985d90b0b52cc798a13dc56d3f0cf0d73050705b9ee75a9220e149324bf1822b45787f20a334438e91424ac418b71663599e378c911a2ec9a8a516e2cc2cc5b13d4ec2ecaf04297e8a86799615e2fc3f8631745083f91521c42c2e93515e749ae19e448859621969186792629e08597e2c57929ea18679665cc4986716e334958a110e7b8af85099a798498f73aca9)
(k 9 33 0x990931821143f85919e294669ee246578cb1a63ac10e3ac5fae2524c918f14a2fc498f71e632466a1611a24c9d8b515a284368c110632c7b8d31ae41415ea489248cbb0579323046586054935c698eb1929a8524679ae0994ac4b8cf15e7b9d213d35c969650ce4ac4191515a28442ccb027a6b8e66793528e20c5092b0c62344ba962d4608af16e21c3d8468cb5d450d272b61fca28732fc3184290b33c4f52d2ae4ec35c35d4752c21d350d7196528a11532bc3d854d3d2dcbb24617e4549d90b30e2841bc9b1062164c8b70f622a4388f12e5985f84d87d0cb2fcb988d33c318c110e2d43d8b741c32c51c67a164489e8cf24c52451c4d8cca922bc9aaca216b98594af5d4308890bf4b4508930b9af2649e60cb18151c83a161ec4c88715e2dd050b32162fc679492566685789b12610a5f9d20f32563a45997e2145e42fd0b0ce17c7497325625c3e8a7966594c791a1e69a8a78de4b42cca50992d41765fa4e0fa438bc96e5dc2dc5999a1769d85b8bc976498828a187b29e5d8a50c61fc668b512e4d450c932e663c5b84c9662bccf1427b8648b731e5fc448ad1064ac2b46928e214838328492bc324cb27e7595204985f95e4ecf719a19e65867a8a17e4ad072a42bc26ccf26456842ca3952798c31a639cb1)))
(br 154
(k 6 18 0x15720a7b8cf20e35c33ccb14b51c95ade52c7997f1ae478f72f26e4d49712b26d4d88af4f43cd271a622c4fc898bb18b49c20a7b9d60f749d3d1a64ad61)
(br 71
(br 84
(k 8 29 0x28e454b297906ba5a10d531925d8659772c6338658a9a162643d8a51122c418c3995b1ae6791615335c3f93621617641889136454b98635bc53c41aae2262925f8a50bf5f45854f16e29c668a13dc2de6b88999654c4c8b519a324539260c11962dc56ac254cb305fa1622a658b325c5e48a8b112ea283dd6128a54c588bf14e4553f15e19e4eca38af1472ec35a4624ea185d859a169b8658c495ead9432264bc5988b0d652c56cc0ac625a56976196b989f09697e85897147196938589260873249794e2166b89786745445465a7e16616a5b85f97658d650598bf4542c4499966688589325a7b85da6e799070438bb3242ed2f0c926c8990512e6e46682ecaf22663ccb13d22c5a8e917319a7b89ba164fceb)
(k 9 27 0x16616a7588aa6e294a18a29370b356c838579ce35c87050a2a42c6b89354c3045da0a10e27d47226176678598eb27250c898f31452ecf705b9ee4547993917e15e27c7b913246668608cd2a630ca1a8e13e6584c9661427390719b2b29e81263dd990921cc619762cc2e87f10a3ccc487712e858448971361ec838c313e2649c95a0f7334cf1b43dc24515089a8e4f93d21609f2ec6592320e39c859422cc67baa13e74842c6d06d2ec1a4cd16a294334f7192704748cf14e2c48b0cb2ec458ba864916a392f14e7986d17b56cb294327628e8993d19e14e85867aae1ae8386b9d239c5149f9661764f88589ca467b8978b988b4549e95b27e5947b8e93ac27a759630e742c5d8cf27e19e7b875a721d61667ba4612f2cc9e90b0d23dc334993cc6b8608d719e48d075bc1968a8cf2164f4284f73122d460ac2b882c2759765d49d92719a304539810c25e42ec324f32b224cad95716641c324598933acc0a7a5f4a1849cf351c5d460864861982a5860ac624e3b89914b28433d5714a2965a85d8a729e7598142c9f85a86725a21629c7398261cb186699e13e6b87595e41c1573acc78b730e664b3312564be9550c142c368892f241c6b8cf2c64ed5b27e51d6f0b7966166859471e622ca18bf3dd49))
(k 9 23 0x9c8bb17e5ec3a8b51393acba8c90d32243ac599071e642c5f9521cead93d0d31d641c738cf27a2fc4f45f8cf1ce50caf1628a8ac8aa19a0da4548717e4149e8e9162608a783ad152bcb095911534c2a8f36b44553f0b310b2ec0c158ca90b27585d9e616f3ad5b19e4fc454ac8608971522f67997e25a678eb06baf25c4738f32569782a4eb2b648c7985499e4486b92d276a5842ca92762bc7999a06732c618af1ae2ae6789f1ce3d42fa6d455cbf2a4388679326642299d455c151417e21cd7246224798c31ce10e8585c4c12962c8eb0da1d65d43699a4582c9392b2334f731a0a92bd3d194a486b8ac8bb0bb24c33cd30aaab2598cb0eb1132ec448cb32435d5f42c4f8cf2864ac7392d19a2c46595f42ca517e2dc9185d8eb15ead854865a165c42a48397e296598be90b1b45fc5f90727ed98b19a61965b9230d33ad1510b11524c5d8d715922a4f8bf0a1a2a4fc448d333c3ad5b0e72163ccb108599e528b88f32dc14227257a2a57c9f8e919e36842c7510b33d490c59ce9191625e2a42e2858e71153acdc95959c79867907296658a99612ae63c9f89f9d619a679236642a4bf1070d33ac798548eb2ed7f10b2a652cd72561521152a4f320e1d685848ca933c26c679920b24c8bc8c2ad8b785db322566650b0668d68a8579423241dcd3225452ca2b6216454591452a427caf1622de679391991e6b189d93911558cb795b1e6d693f4dc12d09f1ae5da922925f85d4548b75fd570a933c588d320e3a47589737a2b4a5b5a5e4548f3336368678d345439c6991548c3265bc5fa5a34d7154c454968969525798124e9e89c92b12b5c45f9593dc73))))
(br 156
(br 92
(br 138
(k 8 19 0x14534c3dd871e632461852d653423487baae1a68385786f192758578bb35c2eca727e50c234b329e57c48c53ca747c24d0f14b27a839a60d329cd708d1ae3cc498bb27a21c7b8b10d72ccaf0c30f734ccf0509a62ec5787b99e166748acb3228a5887115416623e539a633c2ccd70932ec2ecb11f4590498f23a4b504516a2bc648bb19e3dc5f8f327c2bc3cc6793b16330c23cd713e5d9071d636857858cf32ecb793f2464f4b98179ee55c9d89199e25c4d90f20e3aca9)
(br 158
(k 9 27 0xd323e5ac4789f16e48cbb9531621ec3489b24e2fc648cf07111f234338b111e27c308ad0d25d8649ce142368c320e09f2ecf30b59ae1aca992316e4fcbd89b0d72ec678c79a62b4368b120e3dc5f95e23e29c568b51765246186d3ac34c414bb27e55c9686d16e2fc11a699ee17e9185f8d21a6a98c305f97653d1320e05534c569621ae6785396a14e758b98eb1591669193f2ae1e6605ad2ca4b462d4b15944c5aa3e4582d6b89e627c3d8b8a0e13734cbb2ae0f636869a562943ccb70f354c5985799217e7388f9ae1a65a8a986d33c41c7992b2ae4fcc31650d355c9595329e1b51315ab992b1265149187135a4dc9695716a1a4bb8e72a61ec4f8a516e1b45ccc31767582b2b994f2a644ca281d0c20f4b284684a6984519233c4ac83858a2654c67aae1ee528d70f726e5d8959ce14a5aaba16f28a55c83a563cc4acb289f15e2ccf71d630c8f8cf524770cf1132be2bc4788331e51c5b8a719e50c9f83292b52c4f95935ca9)
(k 9 25 0x7f04695a1423b9270b5264d726e23c4b85b9e626c35c9d87f16e30c4c89b26e53869a0e1a626c5d99e19e3cc9f1131b41366796627e35c5693b2a430ce725607f25c959432be0ae5f8e711e21c5b8a70da17e5d85f8bb33c4f85d9520a92fc4f9e6256599ee2964141dc24c9f86516a4c88d0f60ee6193734c5d8e71661ee5b8a93ac11f3dc6d03a62ca99372de1163a453a8e1642287f26a41c47c229652763dc9588310e26c24c5b8a712e1ec7489b14519c8b13205e1e4a992d136528a391f0d25681dd1f2561ec9b8710fa2942bc6b2ec14708d09c590ba5849a92d614aa8a5124d304d91f16f4acd313e2ec9d89326a1b4799661ee73843c5f8ee1a68993728629e5789f23e1a6838599ce20e39c87986679623242c424c60d1329e3a48f99e29c599370f654c5a844cbb19e4fc5f8a721e53c4c9ae4ec7714e2fc3f8872462ec498a50b318b1a49a92d09e294a489326c0ee1a5655f4a194b05f51359452d1f16566c9193b19e53c1265696243c8b06baca2ccb784b8ee3d937058a8ea99a60348aa9623b8bf34cbb9451669582c49323e2d42157b11e52433c9b27625c3692b41c51c2eccf9131dc4b96f24e4fc3694b15214f34cf711f35c2fcb516679847c2b4692e2b287b2a67587b8cf39c3ac4fd1f32461)))
(br 71
(k 9 28 0x1761e649c3ad3d3349686530e176554f714a0b65689699239c1966697e2766785ba0e1ee8787596a1621e6668c920e39c531ae22645432ca70c92ec5a84d97e27644cd711314b3dc8f95727e264939052fa51444ccb0fe25cb992333ca183ac918ae25c528bf54c31689962196878968b10cb2bc4b49b18125a28e5897628eb284ba261132ed1f065962668649d615e6b9271ee7988aa0e54847c658eb14e4fc57952454454c92ba28e6b9850758cb2a53d20e39c67a6e1d653c2ed530f30ea27d37058d7b2ecbf07528a61c9187932c11f2ec5344c1862fcbb16a4fc9327639c2f62ed470bb54d0f0b141c678a28cd3dc59d633cc15847cbb14c2ed1320a3a419879a4618cb98798af24e5ccb78971cc3ac7b0759763a49f91324c26e6493639c3cd0f0e741c6789a92319a7b85d8eb16e41c739454ec4545d8eb19e658d216258c3acaf136414898bf19e43c839571ce3dc7f14729e514a98e72be1cc3c89b27e43c578f32f6454d71dc2fca78a71ae49cb18971522ec524a994b13558432c5d91519a2a6a19620f2be89eaca35c1629e94e16e2ed1f3cc41466a760bb30ccf02eccd5142c4bf2e629cf70cf41c2d48f8a71ee7587b87b976899162a648c4c88b28658cab8b727e52c5a88a8bb12e668e920a2b42bc569864ec234548ad14a21cb28b511f0fe24ccd0c22de3a85496e414234b197614e2eccb3ac18947ca59765f825d1f44c1631165d93f24e798992764d4b10a5949126594b99133343b8b72fa4b4739ee1ce44c9d8bb33cb3)
(br 154
(k 0 0 0x0)
(br 57
(k 9 24 0x5bce71574acc5873a9617689a7a27e83859a7666467c738c32b2b289fac62ca9381dd6334c878ac8bb226798eb0bb0bb1965794b1234fc3f9431713ccb18ac9a62565650f09f3ad150ad0568e20da3b8310b21ee599892a628458c598f32a6a589f143574aa9622a415e2968f90748cbb8b5ace5bc625552a6bc82ccb117e524b08a957c58434c5c58f57c64cbda3e694bc9c130a604ab84591f52c47cb893e16152c57cd31e6a48bb1ce41d231e6324c79613125bc659272ae3acd29532baac8a59529e8564b385297e4acf70bf1846b8cb15287834c838eb1ce35c658c324e54c1c87b99ebc8411925657d0f30f708a1b458ccd286918b88f71a657d0f1236643dd612aa08aa583359f302214aa9d91865855903699ac481d0f721e624ac8b22963dcac8bf5f448c8791f2ae41c9d8b309f3aca90678d3246388590aa27c658c30698595c4a1152624b14554501b4bb27a29cae8d709eaca698c93cc54d2b22a286658c0a1e13e2a4cf0a29a6838284d315e9185d8af39c2ba6995923e58ca18cd2461ae9f8cf16225cb30d30fe19aac97728a1263388f8f22ca9f9531925745d86d3ad37)
(k 9 28 0x5f8bb8a59d6564af869aa61b4615152fe5983ad5366426d4328e2c451d0f20e1260fe598bb3cc34ccf2460c92bc6993f0d32c48a8a9a1e27e8389f9ce1d68f85799e3b8b99812b251c8f92325a19c5f8759531766594321e3323349f9e62c43ad0719e5486b82b42944d88d15e24ccd1fc335151321262eca917e21e17e5d9ae1ae1dc196549e64ac6989f1660cd0b352cac905165850f3584a70f311f35c38887115234488991b41e6a394b14b4549593f61d651530d352c4f8af2ce3a45f94313f1d659cf31ce32c1fd811151533ac79aee30e82af21d60da28e5289930222b420cd1fcac8cb14e53c4c8970578b247c4f9a61a435c930da15e32ca90a72ca9f85dac21a63249f8bf1962444989916a29c34c593065ecb095f0b32a439c65a460da95875a9e0fea9b5a0d32ed871871a68aa7a19a14b29c294739ee53ca98248590d25d88a58cb08738918da8450b2afa7a11a1290f06497630ae20b2be8798d08d323e25cc48ad20e9e8991d62bcb188f99a0c27ba921792b46d0669eecc82485d0f21844d06baf259ca496114a43c5f97d13d41c51cf32a40e2af8918d31d654c5f89f26ec29890eb585590a90cb24635c598f72ae47c9d8e72beb89d132c3d89f37a4ecac85919a614ce9992be34d8908d6e45b846854ae24286248d16e30c698f7114164790cd1b4d0852cabaf241c738c31d634c438411ee5657d09f08a1b47106b58432499455450991d465)))))
(br 164
(br 141
(br 123
(k 8 30 0x1472d65ccc793b5949e89923444841b120e42e813251cbf2a4a1a161d49a85bc9e952438548c6152498f305d9432a44586d1824d4498a792e1765792b1361644395a0ad1e65f97d11a624b30a91272fc578bb2dc53cb18af0ee2cc798632762dcb50878c897657ca1aca3a481173166758609ce2842fc4d85dac660c3d9730c650c164749662242fce70af26426a7995213658c2ecf32e657c5490211e7584ed652565b99a15257c4c8378569262a41f56b0e62be7984596e5f85d90e2cc2dceb0e92041dce72e425a594939664d4a2963276216216be9652c62cd430c39764b4b990b0ce1d42cc8f18c11a53cbb12e2b49314339c58d4717d26a216b194543ccf)
(k 9 35 0x2a62cebe84397d6249a8a993d68449d7932228e324bc96726a644cd9e632c0d72fcd198b2b64ad3d3424d46597d52c2962fcd70d72bc7156330e4ecc8aca17e4b84398616652d5f0c3ab66682fc37ace1af54caba7a4acd499f14552c9a92714b5942d62eb1617eaf826cbf33435caf27650ce7052d3d28e50ca99650af58cd719a3025f88919257c54a0a19a0bc90e33444993102294baaa6b395f0cd32cc899f29e55c9594b2de4d4b2905186878598cb0b34f45c8b73321ec3b86f13d2fc53cad9a10d2968c0a1e296c18594a90f62cd431435cc54d070e917e4f49314341443ca596527651c8286b8a92a65149d8b53762cd431921ae4156f12d4f44997609a9ae5f90730c41c4150f2bc5143a92e27662ca1861926224b994f17e2ec9e8b33342ec6685297227a5684899218635c812860b65a9ce6786793b28a2dc508a50a520a5cd3d1122644986054743c4b8bca0e6986b82a6599ae50d4b0b61710b335ca915a0fe648a52fc508598ea1168288909117e35ccb2be0cf22ca58a120a8785988f20a21c2fcb521e2b4835f4b299114a4b4319730e62b6a5834a0a17ee598d0ea224508679961dc33cad17217e33cb310e614d09361ae24453d3d41c498a29670ce1ccc594f24e22c9e8b93cc24c2fcd709321cc313d12733ca19472ae5bcaf89da961968289ea9e2f2838871864b81cccf39c5fca792714a224594c088731657ca792d112548971ce1cc35c811424ec54d3d13b196828968cf143415630be8a7a1e6b85f99e23c398a120a3b85f92614b1745f4498392fc829661ae51c2b48730c53cb192d24e62cbf8c33ccbb0a19ae33c2fc739361ae5989712632c649d212d26c5989919241c684b29271521cebe9432fca3843986224498970bb15f2cccb30453c2cd052be4b4619472ae3045a8a11d221c1dccf13d41ca589694a69a160b34f4a389b28a5fc5a88f09730c968c111239ceb))
(br 92
(br 48
(k 8 28 0x10b58ca293d08361c3f85da4e16a8789ea5a2642fcf319226c4b88588b28e414749870ce35c4999e41c4b4e708710225c448933049f80ba8597643c3f88b0d65cc969362d4a78e92043e91f2562fc21667952102438991e629cf70a29525b85b8bb3ac10b52c4c93f35c938971d60bb39c3f8b72c64fc6b9923d44acf70c93a44bccf2cc14f51d5d2be2fc678f32866048797927e55c9790b27a54c2ca5e45990b2fa45a96216498b2ac610cb79a61574ac9e9532ba1d2968c125e176738cf0d34ec35d2727e2163a49686b0ba23c739532562ec979d614f2c64fcb391f166699a72b64ec4792f12f2ec2b4e71022166785d3dc3dc9f9e614a3dc67a8a1073acb190519e3a45b8d727e214c910b24e176b193f18222c5b84b49934c22cf50f3324514cf2fc77)
(k 9 25 0x93095b3224cf70932ec9793b07d52c30435c932a42a4a999e276858c589220a4ad4724e1866655912b1272b21386087d0f76649325ede87593b1e65bc6987723e51d35027d631a61a6514f716acc8858f723e5988290242ca391f14e27cd728a55c3d8b712643c4b9071663ac7b9521a62ee25e75b329f8979431a667872296166858550ce3246b9071862e92d3020569a620a5daae5c4a28cda9628a28a5bd814ac2567b9ce17e578679524fc2565984acc98e92cc8fb0e30e43979216077142c09a64fcd71d63242e26994520a24e2a986152264408f71612349f9710568992f2de93b23e42c498b511a4fd6528a6085f98108734cb791f24e4fcf30e71a63ccc6860a96a987b9471ae4acc58c327e34c35d6f0bbb02a58619d654c608c915a96a7a16310650c4291f1267b83d95e52c3dd2b054976608b1a762e658ceb0c113e2bc799ce0d6a866087312e174528851ce4d85d9021ee5b842cbf22c42d0704d9522b4348968f72863d4bb14339c3389320e4fc5799e15728a4c8a5aca20a538b70bf54c6b46926a1ec5d89e95520a6643591a2161dc7b98219e4d8a508b26a4988715e4bcd30eb32489))
(br 71
(k 9 30 0x3042cc612ae4b47b95f29e43d0b17907baf2599752b2ad833d4b58c1842a4ad1363d4235632e24fcaf94f3cc5e47b8cd2b6e488591f27e24c838e719e32c608eb30c20c59a7630a2ee3aca51822a44689685d15261c49b120f352d79157276bf9752e29e8858a5857ab653c7b93f3cc3cd630c94bc58d3b20e192679121d625a55cbb27e35c1769e89e9e6a58bf21e41c738799832767b8b9a8e0f7196a595714a4148399e2e61822fccd99135a2cc5295f63475971332514634ab95b2e2968c4a964141744b4c92fa414529996841d50f07997e17e608cf22449c4393d5950b0f328eb1ac20a9342858a52c65c45b97d2b23a452d6520a33424e6ba8e5e4978b38858d749c5b8a52c64ec6192f1ce3354512610b52d1f0cf61c22d0710555c1366b82fd2d2ecab8e920a334b292f1ce30c49a1e19618255c6b9712fe564a3a1653c9d9874f443c6491f196304838e72ae4f44995e17615b4bc9394f1862e84f4bb24e21c608ea24c529792ca5f4829072c65cca58e73ad5307b96323e63c64a7630cb98b30cb39cbc9470a912d2ec5088713e18c5285da4e1ee739470e932c499630c130c32d1f0872f2414b19a135d0b0498cb4eca992d0fe47cab93f1662bc7b9714f410e6086716a61cb18b719a3dd0f20e31a17647cc105daf25cd6311f5945c452cc14f456c85b322ea56c2cccc8e93565fd1f61c2ec8f95e23e23ea5a7e0ee2cc3188324e4f439d7f17f42c579ee75810a40ab647c5b8592ce234c92c6284bb13224c528af16a5949f82cc552c64fc5799a1762cca59ee192b98668f727c6342ccf71d65494711f0bb2cd0b0451521542ccaf0ce4d44d49694e51c9397327e42ccb1ae79ade16323e17e7b8c127618217e7b8cb42c182859aea28668d718224c739862963dc738d730e3349385f5a14ecb193f1862d4cf0ea5ccc6893a8e59543)
(br 64
(k 9 26 0xb299e2b62ed4b61c4b8c313f3ac738f32162caba875aae5743ac624a94b53d06b1923a8174549354f4b28c3b421d44f0cf22420e678c38eb186358a10ea2958103022e8f34b53d276ac86bac666460851d670b5182594ba9874f49a83045bcd74f44487d20e43cb18f34ac5089e9524fc52cb595b16751c4596325a63c9f9d6438458cf0a14f5050a704ac7527c4b8650c12b4149630ba598390d22242cc8592b10a39c3a9364ec304b712b2d4798a10d67b82ec4905d2563ac858d70cf2b419e4599a308c11860cf0d7122564c4b0e5d8c31e6312e2896b7a0d722c9592d2ae41dab1872ce604eb16b5d44b435d4b14a5fc4b95720e3aca916f25ab886b8aa4fc35cc14f42965496325a30c608cd13410e5d8c15f42fa554c12c63cc428cd0cd174f7514554bf82cd0b324a7873a86334a388904ba1665865a0e216b18b70fe08fa7a1269da96414b792f28e50cd725624e798a1a1e16635c9d92f2965f4b289f12d12d32c1954b33250d1f28e1ce9395721e0cb1ae43d4b33c6849e88b19216635d4b14b33d0b12b28eb18878cf414bb0324972ec5b859a5622c2f9630669663a49f12d32c619073ad53)
(k 9 40 0x1e60b21244d92d2b249cbb1ce3acc0a7a094608799ee14a85842d3d33222822a860cb42c8397f1ce0e53d19a56c3b89306b324b890f2945b9891862b4208511d65bc4286904a50ccc8f7182d08624e714b3ccbc866a1e50c5b9071d609e94a648b710a264368c1684234f71844eca58a5a160c287830a863342dcf733c3368587588a1d67993f30e4ec7b95b2862b6bc9630c92ce5d44995952d1f06927a25a234af95226812e488cd1ce52c758f7372624348c14f41a425332114334c48eb0da3046107216847c611ee33c324bf2b21a40a4490c166415e799525d43054b302064a16bc8c11a648afa1073344b8c125e43c6490b17d6246244b9d619a3686588d14a5f95b05d9965482ed0b1a625c5796333c0ce5d8c121c304f72241962bc799123343b8c497127e2dc4ba7a196838e713d3ac4f4c30bca16268f71742ee33cb99054f4958b72fa564ab89720e5942965e457ab255d1f2861ce9d8659d62dead87994343cb18678d749c20ea5845a7a21c4ed630aa3cc758cb12b2b24ecd31056642d4e90e90fe24cc142c0439766b8cb0f32fc5f4eb2a4698be82ec4d1a6439751824bc6685d164134669ce06142c66a1e2b2214508cd0ba7b88593217e5c4c906110b2c624c599072a4cf13f2941824c8cf19233422ca51862eccc8af1a627c42830922285a1065c34d531dc838f55e4390d714b19259c979762fc938f71265fc244f32ae4fc618cd15e304ac8a516b2b214a969a62a6ad82e9d64ec12d625612a642c739b92b655cae9c54ac14a4c8610723ac648cd05d284348c16853d0698bf2ec58c9f94b0d341c2eceb47c41ca190b33c2fc678cd1821bc498b708d5f4f70a91963aca590b19e1ee19a799763044885f99211a95a7a44a8a39947)))))
(br 172
(br 92
(br 138
(k 8 23 0x16616135c7b8b509b166324588a72ed0b15e0b333d2316e6b92f1625549190f2963dc3688112e2ec4f51f2e62a4f3026c799526144b95d214a289924633c33d5713e1768f8932fc29c4f8b32164bc578d716a2645b98214e2cc798c123e25cc320e14b2fa48c53849614515993622c6c087baba30e2bcbb0851b45a8a93ac35c60858b0e47c3f8bea8a2cc1b52f15e698ab83cd4547c838ab90721ec78c0a7a35c2cd0b09f1e651d731231735bd4f0d749c30c498b320e3dc678c12c634cabaca2162babe9071ee304aa8a90c335c2b67b8c916230d234ec7709b19e25c4c92f0ce1e45789313e3cc5a8799522045b85d9861528f8b196608d2ecc906530442c64a7641cf5)
(br 88
(k 7 17 0x1246b34c770ba2943e85793b0fa264568da4b47251f0d324c124b326a039a1e28e4b9a649c598f22e647cb79272962ccf30972ba4d4618a525a2243c9ea0b32ece70bf1764d4d88af0624f85d82a8f50d32ecaa83b9862490725a0976b4b8a3e176498698493cc19e7b9ce1264d47393e0aa5744f8990fa23e3695b25a3d40106999e41c47cf32bd81)
(k 9 26 0x2166785d9ae1dca78e71822963389733229e1ae67a8e14e304d31472bc4ed6f1433dc19ec38eb29e1386994b2baab8758fe1a63dcb70b722629d2706089634caba5e1ce34c79a6a12f2764dd632de1a66b97f2aa3cc9a89347c0f742c758bb186cc91327652c60a5a0c116e7585a94e43c21c3048f1d60fe529a12ae1244f9763d44b8858d7085905304bb2ba2143ad9939c58c550d716e30c8989389715243ca719c3ac85a0e10a47c968e72fc19c5f9e617644c5386b25a4ec2ed0b0c124c42821cbc97624ca914348c5f4f33dc39c54854a166784b5990fa2b46793b2962d45d8a50993044b84934c3910b15251cae92311304f9827a92d10b22c5388597e47caa8af3dc3dc9308b5945b9071370470fa9d83ba3e4b48789315e554d30d34d426e5d89b23e52c5795539c06f23c52d1f30447c5b8991b420c6b0495549a9d61451dc93869a3e22ca59e60eb1ce5d8c099e2dc154771263cc811924482ec1555d304dc8970f22d4574a719e10e5fc8594715244c749ee1ee4598f1e6176b295f17f5cc41c0f3575370d74147708a4d4368b324657c249a616f5c4c489730261c9ba3e1822267b9ea1a623c538a916e2e67b8cf29e2fc42c5d96621674825ace514b594318147cdb812e3c9d6648c3a7619e7a8bf8b0a1630cdb9a539d570eb0bf514738f30b334c678c914755c3aca90d335c1aec38c902a2ba919571875942ecf52be5cc2ccf32b6b795e1731dca29432be324678459ae17e858af22615e79a4e0b8976679271d6304698e71715844c85290b27c6046d0bb132168d4b7a152c485295a176b29a51921761b4578529a6654d74b53d)))
(br 71
(br 183
(k 9 25 0x276759822769788aa7a0bb304f70859969382c4cb39c3dccf11f26e32d451ae1ce2dc25ccf11330427c6790f2e639c979ee334838af0c91121e45289113230c8f848a2a15e748b53322e29a95525e2ba9b90b3ac770cd27639c56ae21cc9695e22ab1913073ae2ab90b0eb1d4b28b11453dc938758859821fc1fcb50af24c569631633dc588cd574a580acc10e21f43387f12e20c738cb1223cc6d056cf72d4cf0f72464bca59532764dc468eb0b133c668b50e23cc3acc92ec4d442d4f664b30b318635c6788516a1825d843cd71ee29c4ec9b94b26a759071362dc1accf0753a444aca19e16e6092e2ca47c759961ae5283dca58f319e1c99a2fe1266b8e09ee4b479a7a12215d4f4c10759823dc679130832ed650f714e3c82b44f24e43c658bb20e3cc678891363a85690a15a9a89a21e22442c8385d9d6609633244f47389ea764b46b8f321658c87ae21d63345b83399222448cc10619828599945481026ccb2ec3f92f19a1ee598a716a32432cd70932bc5e4b70bc9966788592f26e2bc5b86b9963cc5383399e47c7baca1ae20c5b89314e64c579452e247cad8b31633dd3b13b19e9183d8608af5142bd3b29633c7b92345449c6789d9473dc32d0f15e304b111315f25e4544d95335c59a7a41c32c27cb192f1348a8a51223cc2bc498bb33a4dcc90cb12e5cc9b12f3a42dd6516a0f32c65b99a2e60d4bf8b9a7a49c4295b3dc3250b3aca9)
(br 155
(k 7 20 0x4bcaf96735a2cd2d1650c1296968bc9a151482a164ec9184bcbb3ac43d8727a1d643d5d0bf1963049e923065a1e24d0b51c5cc7990b28e2dc648bf47c51c8f88d13248c47ceb58c0ae5d8b50bb1961268793b246548c12c42b67590f0894b4af0a741c42ce707f1ae58ccf)
(br 169
(k 8 25 0x24e3050b16630c7391f147296659872e255cbf8f312758c498cb2b65e4918892a432cf30921d4598970592d4568cd1633243ccc30bca16678448c168432d572ec4b458d1f20a5ccab92312641c7393b2bc0f52fc5a92d3cca597316e30c668e925e55c918e71268785491f0cf15752c152aaa765fca794342c2ecaf0a59e65ec659610a949ca195d24644c6089f1d255d470b3a8e216a19611d255c9789329648c61a1e41cb10bd8489e65d9850fe334ae97324661c679071ce9e83245497632c919272c6554838968c312632ca79272fa414bcab65cc7394b3ac5cc83875996276a7865a7a2fca3857aae50c32c5fa162ae22cbb1551e6a58aa87599a2a8beac616650c658e733c55ca59821d6918ad83b95b514a78932ae304a592343d15)
(br 204
(k 7 25 0x2aa0593044682c99a132758850fa3cc0cb0454512316450cf52ca5cca916a8a889b526841925d9131e622c618b32861f41c9a10f52643057d1222d4528e255c968750859631eaa288f92f1dcae8932ae2343ad232e62aea19273d47595512e5cc2b95b132294538f315e2dc9692f1527b90710b33cb29131ce44887a9e29e9a8e9)
(k 9 23 0x47c1e42c8cd3dc5d8859961e6549070a933c20e4888595719615e17e79a3e21667885a0e548a511f20e33c33c658e742cb10e20bf2a4588af0f347c488cd0cb29c7914723e32d5b0a1aba55c678f53dc21e48d712ba3ac6681c8b1246234838e71d642c7b8588773045919ec28878bf30a2b4488a911f51c6b8618759828589199e294995e4408c905d847c5927651cf748c968a392d1623c8c916749c548798cd0fe2cc498b720e39cc38af24656d5f1875e432d574f4192c791f2ae5498b0eb41c9eaf205d6244b99a0c11e5850cd122388649ea06d2f2548970e261461872604186468911241e62fc6790b0773ac58d0728e548234a9124c28488da1c47b90a1ea3acc28930ee26c838e71863047b8490f20a48107a8e718633d792e23dc30da53020e2c28811824c854854a1624652caa9d619a24c5399619a4889907395e619070408ca29c388cb0872645484d20e6549e95d126608b20b315e244458551521ce658c1164ae89f2c5150618f71d632cc088a2144885785892e42c428eb174264a50920668f2214455745d838902d088592316e0a5162658294a92fc4c8b73cc32cc109799a758858eb5746148105f88aaa8608f3032204489921961b4cf20e44855c7903f8f240863da528e724579bd4f4c08276448d719ed68da0f32258512d53c56c6b8f322648d35147276b1896a1e27629ec28b50fe56c968cf52c1d693a2a04b962b88eb24e52cc0849122214678bb14a17e568114893254512d1654ec7593527a5ccaf88a95e14b3dcb312d43c2fe7b98948c4d4b114726a79856cf72d42bd070a2a2a42c9a8bb15f4f442d1310b2fc3cc469626587984b53d42cc918729641ccf2a561)))))
(br 155
(k 9 26 0x13e11a43c6b90b2a424c35d1f1d6a997f10733c738af0cb1dce0854849a1e2bc838a59d615e678e71345bc0f219ca915b47c54cc11a62a6c288590f60447db152cbf8cf20e2bc3baca28ecc8c08a28dad08b78ea0770da2d4b194b1821e6216878af2a56505d95233d7f0257052d09d89110b2a5450e748cd49531e69e8678e74d456c2ec8f8b99ce29c39d653ac1ed232aa50c089684bb3cc838738a99d6a586097535c5949e99e0b7aca858cf1e651433d2d43c51d632045894556caf99329e4f4a39651625fc5f8d714f1a632c5f8d72fe6b454a1657467896a7612351cc98b119e35c2cd5b2bc2eca396520e2c46785da162ba6982c5934b442cc992e24623e6b9552bc35c654f356d6f0d71a6c18758f314734d73083afe39c548c914f2ec578d723e555532861962fe35caa8f317626cc9861d471365bc79a7a19a264448751363689693b514588615452e68f93534c5786ba8641c6793e12f35c738839d63cc2ec670971e42fc4ecbb29c42c891621d68f8cf0b11963ac678e91ce35c44a5a2ca50c7590726a224588cf2aa4b4798cb34d4b051cd357464896885aa65e4bf15e216a18b11820d342ccf0cb286a28858588cb2a457ab61e6b78baa962ca50c579ae2ca182a1902878ae1d6324aa84f56f3cc5a89e96e0f32ed4b13b27c588bf0f25741dcd30549766b8798bf19652c970a5a7656c669431521fc9189733c17627c5a8c91ae26cb59812963d4b29e65749d8cf58c3050709e9a65782c4b29672ecbc9731ae50c4f8b50f258c5783d9a687864c5152d276698204d7152a58838f33ac39c759921d64b85bca90a952d550aa8ee2ec34c4f1532a4408969ae4150f42c73)
(br 64
(k 9 28 0x938b283c9ae9d945132286648939451523dcb895d25a50d4719a47c5fc859c136e48c968599ee19a3591f286342325850f55744b47b9e60538f2a28648b22647b8c15c45ec514eb1453dc829732ca49cab94351c748859431e6584d74f4116c89231e625ca913e152598792c22dc758711ee3341ee598b22242a49920e19a61a8a049c9e9aea29521e44b96f0b23a4449071ce30c4c8eb1ee539751451ce28a7b9651d22dc669230fa60a2a28a1922ec738cd2ba5d51524e195514cb14355c529052e64b432c7529e2aab296f26acc82a4c90329ce608cf2763a42cca18932e653c8f8f31327b8614b997b30e52d27594514a58f7352244748c129e51ceb0ea27652afa14b186599130ea3cc5d8cf0bb35cb509e8cb1ae858cf0c11d61f4568cd28e5541ce609962945a8c31520d65b8f319e35ca288592d6841ce608aa0aba5a8f94f22cbb05d8f328a8587f25e33d271272ae1045294710b32c618b71e424e9dac60b2a1635d551e651ca292f52c2ec2b6a1aca52d0f06789716e2fa619232963cc5d96619ea189798258c39ca58cf47c2dd0745553)
(br 154
(k 0 0 0x0)
(br 57
(k 9 26 0x2863cc838eb2c61fc6b8b297922a34c8392322632cdb9631621523f99e5bc15e8a95725a3ad2f16347c574ccae211342d270ee15733c8a84f9d652c938d316f2bc52d1f2c69d8bdab60bfb262ae5d9b915ad69052de2bc34c5f8791923a4d719a614322294668b715a2643c8b12763d45785aae8578eb5cc415a50eb45447cf34f43340d614a5e4451e41e4930fe35c67822966605710922ecf32162ec2a98912630c418cb065454428bc8ee35c7a8b2176079454af1d6648d88dcb0a568488991b40e25689a15325e798cf1a63ac8598912e264468ad122448648ad0be9222c846899114449820264713347585507b94a22ae21b4c08bb1821245684d045225a107915e30c34c970668cf43c8f9631dc43d4b0450a5164bb0cd27c1dcad0ad2cc5fcc103594a488698cd3222fc618f52c2094208c109a1543047105910725c8590f0974b4128dc8cd30c2943106b1347904c88a468cf09712236ae25889d8e70f750c4887b9a65bc58c79a163ac42ccb0ad21658d0704c8626783acc90bb3042ca2a182092164ad0992346d048a164ec3b9631e63ac3ad7f17e52c8393d27c3045689927a6baba0a50595f49191f224d29550af5c44f9c12c210a2359108d2cc2bc599610c4684668b31342943915b4b4264be8c11b59905f85faa65fc45a3e42c648cd182216324578931766788314b2dc2c53b08914a62ca19bf10654c4695d48c52d0709f16e75875a7a2e23acb30304b189abc92715e0e4af8bf21e4b4d710f064afa7a8979ae19613d0b10b55c3d51f14b41c42d3b2463ad152a545)
(k 9 30 0x42ccb0cb09f47c49d0b0bf55c4d14a2ec42d2f1d65485d9ea296c081c99a07260860b0a32442c2ec54ccb12333c838eb2a44c8c29822a66485dafe0b227c7b97f49c6146d22409a14a4488f93e4bca90a521e85832dc57047b8a5b0a228658bf1344c92320e2bca90aa094978970a93047597518634c528871ee08ac28cd0051b4064591924683049939c28e5c50b11a56ca192320e3ac618d31ee39c7982c9b90623345c4a18cf15e4eca92d656c758b898948c6c4e71431c444891af2322608a3b4ae29810799472fe35ce094a2ec568c16153d0b31120d291a5794b24e064c48eb176644249cd372224c910a2dc2bc6989739a2dc79059304de852ccb14343cab8af23e4ec9181bc5b992798a5a0e0b2758972a413b234919526147598110e1dc4f8e71ee34c6187b9821c43688a1ee1e426c9d9072a4678891ea19e368713024ca2a1922e234d3d3824b49394b09a3ac4c86d176214c0889182d082bc66847d231644b90f2c219633c7b9ea604738990448b22a4c14542bc4d07a4b4488ad38a29599)))))))
(br 100
(k 8 24 0x166ab84d9e64dc8294b08f2044f93f09e8969e6408c688a6c413e8990530427a758e74d439c39c8128e44c750e7157245792ec2769e8810f225c5f8b18969372ec9a93d13451c9f2a42bc2fca38c32566e49a95720a5da1e19683849cb30b33044189b14b3cc3a93f2c630c879ae0a913b35c9693513e22c9f94b24e5ccab8e74f4448970912ec41cbf1076642fd0f0d741435d1333c176332304810f2658c30fe3329388b2c643ca294b08135c14a82aba41c204cf12d3cc22415c4d2f2574838e73ac2443a9790b897657cd6a7a2e84f8d613e4ac538a50ca2e49e87710a1e4249712fd83236574a79472aa4dcbc97312e24c654bb2de55cb189686b44c8785f89b2b658c8996f29e43c4f82525aa5865afa09a4dcf313d13d5d4cf0d7226838eb2a50b)
(br 92
(br 188
(k 8 23 0x9f24c738738bf16e25c4d8a71124d47a8ad08a1f47b98215a368d30d30da55cb98e71d625c618f520e508b89552c662cb995b20a27c7b8b12bc34c35c578a11e45d82355d2cac086b8eb1869385cc57a8e56c759654d424d990369ee33cf50bb15e6086993d45408aca98927a3d54507d19e449161763dc758d32e21b4851ad1130cf3dc664bf1624143cd370645c4c0aba2ba9e8aa85086d0653513d057a7a04250b022164f57307a3d434d653321420f43910a27a8a8e70bb3322bcf70c40629e8f70da758618418ae9e643cb293534c7a89f1ae39c791471ae39c838439ee56c1f51322a608ee49cd721e58c9a93f28a20c5393d1653cc7b885926216508799ea19eab87b8c797e8a8b70af2163ccab8f72cc2bc67a4612642c5b9821ae8383b9133aca9)
(br 196
(k 8 31 0xf716743c4933caa97109b1e415b2bc773cc499071ce2d47585683c9622dc8a8af34c04a698bb332508468a119e114b30cf16a2fc9f35ed493b1ea41c758e712629c858f73aa454cc967089214288448421123e87ab1a26eb2836962554e0810aae88a2241903a2845ab020893ccb387d0ba4b49593b2264f48598b03698b33c428f510e7b88596624c5b9071423aca906d1ee5542a88506b4541759918621c798758f240854861cbb25a63c4b51b16a4fc3c8a113e176538c31e6116859154f42fd991ce34cd7)
(k 9 28 0x24614e2eceb1162dc2ec7997e1166781881f4312c44d58107212451cc10f3012aca7b95242c40aaa1d6554738f30fa704699861524f4368f520e1d6578b14543ac29d0b0810ba4d49697620a3e8618bb29e44ccf0af1ee2ec6b0e71ee588f316313b1dc21d3534c4d4548c099eaa854a2ac586787385799e27a7b9130724d4bb1860e714e2a47ba7a05a579351620952b0cf554b18898f7216699151e65982cc798930e244c6989fae2b295d1714d45c49d93f29e554a59ce694ca8c08af5f4182724b8a7ad08b291317e4b4739a12bac686b4698af4f49a9714145951535c2a627eb2a8e4b404a55d472764b50b2e2694ca844c85acad693f2fc5096729e58c598a71a660ccb9713622ca9d9a52ba724408b8a5a7b9450c092d0fada935174362b29714142561f4de9122ba54c6190b37a64cd2a8e0c4e09711574d5a103c86241ca385d8971b4694d49ad32a59449073b0a28eaeb021ee34caf2c439c23673ace1767989f9d61d63c86795212b574a28f31264ec9f98b2ae44cf708313e4dc4b95f27e3cc759661ce33caf0a728454c9d96530e2764fc7934a65451d811654d41b44934c26a9b9050a949ca292d32a4fcd74f405f95254c9198319e34c618eb51c2a53f166be99528a2ae9e8a3b421eec283d1022c5156e42469f841489acaa39ad05fa8e34cf716553c13ea383dd8f1262264155729eb28e71669582152723658c878a142c0b9aca4fcae96351cf745449c9f95d2e25fc919730725ecbb9631ea39cd689fa9ea986794760c17ecf9634dc2ba2ca9ba8eb38b89674b41a67b91551599)))
(br 84
(br 196
(k 8 26 0xb189590b4f42e8a10bb4b44f9ae63c4487b11b2c43dc398d721623c42c4b33c35c46a7615e27e4ecf748c46c2364ecbb04a1344491a42c42c7b2461e4650d710e1ac4b87927e48c5a8f723649812651c279ee47a2610b25a35ccf2fa48c879150f77342ed8d0452245955f10621c3c90211315e9e88914e48c4f91526e15e958b101ac652ec4b8892be24c3da3625a5f94521e5b851c5897e7a95b302a290b2565bca99272965ccd69132ca4fc968a59ee204508933cc26e6790b41c75822c52d1b0ad4b4d19534f4a785d96227a2dc5394749c46cbf09f25cb988d93b26e53ca289f1425546ba0e216cc88394b4fc29d2303289b61c5f9e617b54cb99231e61e65895e09649cc89231264b49f94b09333c9588105f99e8d8a11ae8782bca722a758858bb14b35c398eb44ccb)
(k 9 27 0x31a479231e6234a987ba4e46c83879a1617e42c93a1e2266b88591b1ea48d151471ee95840ace4b423c43d675140af594bf27e4553710b0418a38ca6ba36196b9849a0e2c487867a46236b182fd1b3cc46c35c651372c4a5a8a14228a7990e0d72169393d12755cc596354c46c6049390f2be294b197d52c32d3f1373ccb88bb97117146d450cf48c9a8e62962c42fd273dc1621769ea1628ea58af1774dca289327e27e8793509f16e29c679ee1eeb1846cf72cc3dc9ea461962b62fcb3865acaa38859ae22aa289fae215e4385fa6a3dcf310b41c8f07b94726a122aa90b1274f4af87b12760c56d5723c23d4b44d7906093523c1e5370a551452c6b2362e6cc85ccc144c2ed0b1654549d8b53ac604ca9652161f4aa86b9352fa4dd3d26a55c6099925ab288713d4fc4b86ba1e41c29c5d9d63cc2ae594c69663d4f70a589aaa8305651f4810790942aa4085d91333c891632ee8a8598f32c44f4c0af21e62f248ccb1ea5f87994b28e4ac498c0a1e5bca785f92d42cd7821cb366c52d8b2760fa6083da0e166758cb09d8c9966b288a9e658cd71791ae4fc9b95d1d63ccaf8c129ebb86597913b3dc43c2ed7915e51ccf16a58a362161ee9e9770b34fc51d5f26e27e1829e9d643c2c44fc7f1271a411a65aca6b429865ab6226498f73cc0f35d49e91b1d644d3f18242d711651273dd2d10b1621965d8f74ec3d46591b2769a83b90b26e22cad8abb0e24c658bc90b1a4cf0bf2168387990b0932ec5f89689144c2ec79a362966788a90b58cd723da9))
(k 8 23 0x18b30a0f359c6998b1ce5687d14e284758c58d31ce1f4758a732c32c6041d5542ba6786d196284758d322c34c2ec8f27c32810a3b97617e1965d86d23c214458e615c46866455cb11e62147725c3cc1ccbb294294eb14211b51caa9572964fca98ad1d65143dc5fb3244c529a61573325d82b9e641c418eb0724545388a0ee3dc23c6d1d60fa6583e94e26c32caf3046046539d0b3acb18f711620c4b8f30fa176508851a62bc678ad14a19e2987f0455149f0f30cb24e3b8e710b3040c49310b27c3043048b29c4286989f2942c473a6a2262ba859631e65989a9d61a62bc2ccc13dc46c0ea1fc499352969e8eb0b34dc478b70c47b9421a61962b8b315e5fc899631d62dc126479ee35c6d04516624c508910da142142b8a7a8a8a3945135216528528af3dc6189322a214651e579199032408b5)))))))))
(br 89
(br 133
(br 149
(k 9 29 0x5242a4a48e905c9d22869e874a6e2be9689da262828297627c5585d97e2aeb88508f22be2fd330b91565a84f4c892d2ec2ed37282a885f83125097632c648730f2304cd89b31e2fc468658c14dc559413a49e89f4a4d712910217e568a50dca093b2e2276a49550749022949f137252c485f86715c4ccab8c1164969762ac514a98e9149505271291e424ea49321823a4b906b02e56b4f4b3840a0a0eac78a11624f88b0ba48c528e61293042a250836982244468ab3a45858f0f24b4cb0612662843e957050a524592d24e1d2408b90e927c3987914e1163599273864857c499826b92930c798cd032ca494a1741f89914e2ac14aafa7a2b45acbf2261ac829ae48cd3079abe5180ea294a134c648cd1521512ec51ade61c6087f1863cd2f09494f334518ab0f22644bca79052aa3a4a086d1515c43e9372c20be3b9a62a434c7a96f0ee27ca197252445466848afa2e65c9371522044b16b304545230d31ea304bf9231fc6cc999432e2414b988b282264919491062d4668ab24c26448cb94b42ee53d292925f4a09271325145192d3cc2a25c94909953c49ce92ee09353c999452ce5cc3995d4a4c78a197f1722584f28248ce71290b2a52748a28e2584b88305295241dca90e712d2a4ab2fcf7)
(br 164
(br 123
(k 8 27 0xac96528212c458a35fcb89432d65142aca28ad26413ea5a5226c12c770c111a2b43084d2e22449394328a23c8d97614b12cbf07508a968b78ad55412cf307519e0c2b88ba05d4f4252ac8ee3cc6095210233c518ab25a5545489902ec6d2045387f1462d43e92d27cb905c8ab92757c13ccf0b94b4a09550b52fc8284095a3b9431826b85685c8966980b26349e973304ea9a115a234949022a45c8bf1a608130433c6ba5234c5c89609635c4f05c8d709e2597619e2e44c84c97e2e9ea13e13c5384da864cc7a8d70fe17635c338650da0e5a102c9824888b1d62645a8b995a0b91327a8d70ee2d4831e65542645dcb52525f90524c12634c3988731620c4f9670ee949450fe5c4489332362ac7995b09ea964c4a29712de46c9995b29e27a9784b93e4b48297250caa97315a26ca1)
(br 115
(k 9 22 0x99a9e1cc54c47d6f29e4a45cd332ba23cb089496113d3245dc9e97654d4b13355d5115949c4f4ab08b0e649c478ab1262a63a8a72ae4a4eb06494319d52d5124e124368ab16a4b8438529d21ac4c8a32663ac5cd5513d234b90d711625c2e44887313d1453a48101ea8a338ad2ec575051d63361513254f16a276759271322ec398b92861543e9460eb23c6497e1463ac6d5d4324a88c088faa20ca488488a13a4164ad2ec9488f156658146afa8a2d457d713324cc62ca59330c92ec52d3d1673ac5c4bf14b55c1024c8ca2ceccaa6286a09591713425456109999e2489e9562e21022653d2861f4b94b428ca282fab38bb2e6cf84792e376a7854c8f28c0a26489ea5813c4fa96a185d88f04c8ea13ceb5bc0a2949451565acbf0c92b229cb58732be22c4b8d62ce5144c8d734623c5c9772b64f4b99930d65fca18de1348112e4a42b86129e22c27cbb0ce17cbb8118651bcc78ab14e29e74a660be13c478bb17e49821c4f9730de53c9e97610e3a89e9d622c9988f55c1bc54cc91ae2ac2fe9e8c92041d4e92f29385f84b8871c52ec4896f0e65aca9a961ae938d0a5a0874b5710ab28a2e4eb47cc1)
(br 107
(k 9 29 0xb292934210e34c4f002a582854f10eaba962b47a8cb0eecd89484697f0ee4397b2624f59104f504678a5a5a1bcaa855c3557c24cab0970c322ca79751743d41b05d2864185497e2969d8748bf4cc3585d84b862d3d4cc568a50ea9693129e504aa94b17e14e55d290bb1349d8969ea1ea6085153d16b2e4b78ad17e20cd34bc2fe2e4b089f12634caca9625c4b5332aa4ec358bf54c29e30ab29532763a4a50ba8c0aae9e96f2965e4b2a824b4605a10e925a6484390229e122748ab0f52fc53ccf1290d453c832f210ed085954f2a6a593b0699d250afa1ad1b019e549569e8a298252c5d97d29e3a453d530771894b4aa8c12e42ae9e89e9d23d49d96546c5687a8ab12e5fa4e2ae25a2ae5145d15f52cc08afa764bcb2864a529e84b45595ab7857c872de608498d613d1ad270ab2fc09aa58772e22d655ca993b4f4baa3617e09e979a616f2d655cac95f3065ecba92752ca994527610e57d3115756c698a5a5e1dcbba9e05d0de1ccac86b14e2448d06a1ec3385f88b1b43a89d96a34c52843902324498cb1422e57d06b17eaaa3e27a27650d1b2b262cbb8bf2be59c4d9612ba53d05)
(k 9 31 0x2a69384589a5ac4f9432524ec79875ade57ca995b0ce0ea2683f29e5f96f2ba57c9d929286b39510a29731dc9698b252978969ea2843ac9496a2a227c2fd2f14a11a2b4338a50e6a292910211a538a11ea4ec4597624e5c88f9820872ec2a44f464a4e2ac8294e50c748a332c3cc5bcbf69c0ab13e758b91429396b2be50c9788faa24a43cd450bf2a2ae8568e612e458cb30c4b47a9532b6204ac896a3e5bcaf92934e5444b52f52c4bc968a14cc1d61acf346c2ec0bb47ccb27c288ad2aa2e4648e925eab82ce979052de54c8d8b90ee8f96b2ae6985bd330d32d61551dc5c52d2523a4be9054ccd599f59c134278979712aa9997f1d2ab8c994e29e5195b2a625e504aaa762ee55c8291614ea18b78bf8419767aa961a62ecb39572a650c9d88b57c3242444f8c914a4a45c9512ec698698ee8f847cbb2e28d853c47c672eccb0294a309ac688d8912b45d49690e234538969325145585d4c69792ca6495231a4f85f94513e1ad1f0cb5541348b17212d1345c96a9399e1773cc93))))
(br 115
(k 8 21 0x4799247c5f94b1726495916a2b4949510aa95128d4b1726784899d5fc24e5199909e5146588361422d5707905322cd70cb08f3249717f2c43689312d09d92e27c4ccafa96c693729e5fc25d1f08f2fc3244f14b2c43243593728c939822de4f4ab8bf12648cbd95d11e5ccad97f1312b22e4d3a9e5048f8b7a86b885a8bf3cc2e4294468439462445a8ad33ca782f982122204438b927c2e45ad3d47c3044908712e634498610a626c648a11e62d461c79946948948c92ae3cc8b0b90b917f4a5592c4204304b916222c368a12822442e4494144dcae86d16249c5a9551225c4bf0cc94a2c4325510da2e263445982116508298bf2442e4488c2122aa85f96a7497613211e624b88a1199504c906497e554be9315e4b08324bf12eac86493e2861f45f9332aa4dc948d61825c84794f24ceb)
(k 9 25 0x16249caa9710d62e4b58871024a40ee6997615525a15a2685d91653c32a4e5fc9483f1a623e3b8ac9991357f1871dc7497922a574658b0a4e50494a6e29e21c939ea13d2760fc54ab22b2b08f52525dcc68cb26649d5711f262296b094128a8d808b1dcbb53c47cd319a64c5492d14f46cabae22364dc64ccf98b23621cd326652c659152de57451aa26789991f1a62fe5c48d94b1527a95d12d1ea9397e24c1a649cbe8b116a5dc5ca3e2846495d1521744993725c25a5948a94f2ce46cbb1021644c8b9276284564cb2ba1e42452730e22c5194b3cc25a53c5d15a3d49b83911b324a888f9271dc49cb90f514f19e3ba6608f9521b44d95d0e21ec7f26e49c1528f9510da574a193733cbf0cf1d44f4ac91b15f2964a49b97113e8f8aca5a2522587aa766088d82e8fe44c2790517e3a4ac87e172508234c10794cc558e914227c5284f10e6580988f23f95232c5fa66498498ab9960fe2041f49330455c8f99223e3b89b29e23e8d854a4e0ee5f81fd1f2d42a449942065aae4cca194b17e6091b1263a92e2361427491f08fad6949a10afa52b0874ae24dc3a55102c94a25cb888f952ac8aca5a17e1960748720a46cad0a916f21c9489497e3a4c114b26e1c44b4871d241493860a3e0f6678438e920adb9722c250474aaa5d81642294a2642943a88729e4a49bab20fa658614a5184564b89552fe53d6b1591acd335c1dceb))))
(br 137
(k 9 24 0x23623e15225a102a5ab2264d70bf30a2b279a4e16ea7aa64cc3d48d8a12fa594f708d97e35c4f93319e6484c8b71ae3dcd30aa9272a21fc24c1a64ca3e3d49897d3dc35d2f1929a9560cf19634c5093b4d4e91432be54c69824c69a6a57cab25e455410568999ea5593b09d8bf17748d6f47ca987a9364f433c7ba9e9c81e453c931393d4f714f5648292312334c124cf1272a66592d2763256107a99e4bc2d8a11922a48a8c118624c4f82f24cc8a9a91524e51f2769e9611e66b86ba4e4b47b972296ac9ee664be9610f748caa8a9a862847487aa7230c3dcd70cf32c9890527645435c9aa5eae897aae0f71565f44093d2368f94120a2846592d3ac2e41a62ad3916146ccf2ae276498abaa61ae3f86b9d223ea8847a4649c33d2f13b1268285f8499ae4b47a8b15044149a91f19e4e4c30cf0932a48f9390d32ac504b711e2c4919960931ae204c793d2a65b8b526a4bc9d92d1552fa46c264b547cf30b2a8212e284584cd0b548cab0f335c4b4811822b63c8e912355cc584e5233d44e4b93dc2eab292d27a414a992f26675a7e0bf2c48a9230ab1410f32fd2d0b72464d4a10b226a3c8919353a44e55707f2e4504f53dc3d45d8bf4bd2b)
(br 130
(k 8 32 0xa092f3ac668e905f9ce9a8a116257c9d82a49c9ee57c5093b1d217e99a561262bd2305052b4dcb08a113748cbb07ba6a594b08cd1d24ac8105f8b79d6559615242a2564525333dd1f0eb30c039d3d4ac9a9712c62bc3c8710fe30cae893304bc8255849192f23e4c49c9491625c85d9920b93dc8f8ad192244668a311e1ee559612466785484787f19e47c53a4e2ac919964cce719e5d4af98712e23ca78b117e28c668e91922a49c95d0eb1623045092b23e3245494149c3c899099a3e50c4793b2ba2fc9c92658c39caf11f30c47d3f13f2a2978578fe48d5304ca3e2e4748bb29e5841520e4cf0ab47c3a87b9322945c8579764accda9254c938c927e48c5093b18632d1b0a9a965043f8cf2c228c579632725749f839ca09594f4bc87528625cb395323e32c6489927e27c5b8cf0fe29d271862ac8d9ae097a3e7b8cf13548c6b93b2a646cd3)
(br 105
(k 5 22 0x12b4bc4acf52529595f1769193716b5ccf727632c5f8cf2662bc8f86f2368a95314a564a4935)
(br 169
(k 9 36 0x5da3e4a4958e930e2aca592328255c9982ecf32fc67833c91132ac8c10b123c5591f1591765a8a10f215e6187539c2ec9994b1424acad93f4e49b8972622b24c53b0eb49cb089197115625c9e86d27e52c9da821314ec7593e2e41d259d2329621c3e8792c64fc9d8c30f62ac588b918223c4f8974a41d6aa9291ea26cb089393e614369632720ea958b919e5b94319a02ec9b16e53c4c88f296918a31564dc949ce1d62c4368cd16e5044c8cf1145a91f2622b22c55d12f49cbf15207599225e5786d1d4be96b1162a4938a1057a5e08110e649ce15e939392ec2bd2b16a0eb4bc8f87b136284b592b1165c435945102618ab172142668588bf27c162938b92dcf3064887142798810f32dcb392b26655c918cf0a14dc7f0c917d47c668b11024ec5c8e92523046195724633d1b45415748c9f8b11824ccaf891a6e0fc4787b13e2dc5c8cd0fe50c4b8a927646c8fa2a4981220fe549e64fc508e92ae4ac3993727224c9992924633c3040ae518bb0ca919271e67391b4544094926a6583d4bf15e49cd7)
(br 172
(k 0 0 0x0)
(br 157
(k 6 27 0x162504c2975196554a29711523345ca7e24cf32464dc938bb26633c9888da3e4f43cd490a73a4b08668eb4e42ed35)
(br 101
(k 4 10 0x9193f4547988da4e1e68f88126a57c67949)
(br 103
(k 7 39 0xaf965524389510a0ae20b5a922bd412e6b19224c55736664c4085b3164cca194b26e6b8a895a2345898929e152bb83b858a822be5797329e74858aba2e44d44d4bb2960bf234931ae2bec49412ee9499b0b1aae918b746c4189f2aa4e4739ee4b4a28f513549cb38c325e0649391326552326258c548919562e44f9652368a8cd24e52ca18c31ae5249695b26a9f91f)
(k 9 32 0x1ee28a25255cb28993242fc97a9e1523dc5d8eb5f452d632aa28ac482dc7b9894bd370eb58439cf53021e6b886695625e5c8b98e7172625391813044a439d515ad2b28227e04d9ceb788f2b62562049353c398b106d15e59cbb0a7aaec08499422a44ad2f0fe2e4668312a896125e959393162dcca87499a2e4508a93dc1574acbf0f61cca588b146204478a11762e46494f0772dc97ac60e71623dd3f1822ecae9891562e4979ea9183d529052cb94ac28c508ab1726489112e2d45b9553cc9894135c48c5592b2862e4609311765046babe2821d45887326e614408b91822fc5d95d1d6938a2857ac68f8948bf4cc26a3ac9b95d2561269f8d725a5f86b95e55c2ed272820d715e9f92717655c9b91f4544fd5f2662c44548f98b2c655c939372d650447cb12663043d96e23e2bd770b748c5245791f22a54ad6524a927a5149b91f3cc388a1162294bb8ad182614409672ba29248cbb8f315e3048fa6a4c4a8853c298548ee2845296716247cf305715e4ccab8fe50ca285b94b0cd16a2a45897e9588f9452ec2c52308315e608a09730fe47c3a923176bba520a0a9258565342454588752ce544ae8bb2466245245b8bb4a55f14b2464ac3f98928224c4acb71645c45045054927a544504b12869a82dd5f15e654c594526650c5256b4a43cc578b216e6085f9765dc2c45ba46bc85b87a87715e24c245230e25f8a49353cc282bc875312528a11652b43ccb507b0f3504a78af312235312ee4c82455f2461d4bb8870932ec5094f15e7489497226a3cc2951f12953c5787f0ea2923d85f96a204318872ee2ec609ae7ba3609f89f94f4a43996f1567396517250c3f91b454c197712e334af9270bf3cc1d52f0e72c49a9672922924a51f30c12b2ce3a54529623cb2aa25841e664a5258c5c93706b8e74ac9c8f33dc2bc7ba8625c324bb0c957c5cd4112330c2dccd08b4cc9891f24e3aca7))))))))))
(br 84
(br 149
(br 107
(k 9 28 0x898b29ee3069e9532be8999519253cbe8b749ca185597e28c9f94b25e4d417642ca593f07e32cab504578658f741ca2893a6e1272ba858859ee4d4a293727a7481462c2b1a825dcae9572962e46087f3dca194f27e8d8292858bf594a99b52be4bc9f8b728232c579e62ca3a497a1e1532ae3248787328a4dcbf0f224caf8cb1952a65953d14652c57c9aa2621e5b8859d246c0bf42d653cd3309a9ee2ec87a7207ba9e3ccafac251c5793f2de2dca593525e514a09391465383596129e2fc32c2bc7b972798a390b5c444d9f2864f4ae9912962164090f0e64dca291b1d24bd1505591b0bf51c3f8a75f49795f2a621e4ed3728227c24c17619c1f8a52ba7b8bf43cad94314f61ca9843a8a2ac9d849a6e57c9794142ca585f45f9ee46ca59e62ca4e4af9530ee55ca09612924ec55893216648a591b29254c378ab15e4dc54d0f2822fcb70a332c50452cf74f442c58c998af24c2fc5793f25e7b90f41d29)
(br 117
(k 7 17 0xa789f2044984f96e1143d8a3aca252a992f30491860a0a2d4949052dc9e88d9ee20c919151362524f88aa5e284cd0b71ee46ca99471e6455270f722a8989b85b9965d851d1b25e1e6a092327225ea98979234dca285ca0e32c17348c7f1d24bd1511b20e584a297d27e4dcb19234a4bf10714728a644b892725e8a87d12f414c9)
(k 9 34 0x9193b13e2044384fcb10408a7304bb1f49798b0d62e45a858ccb2ca0ab5049493526e1ee5059d2462ce878b91472a65c49c96327e52c9a957282b28fa2163582825150b59d2d055a0e578c887ba522ed4910e4bcbf13d2460b12526594917262c608ab41c5d96e2822665749e97129254cc588b10e858399464e45a8b9164498525651625c4a089bace033a92b78733325f460a162e4c587ba4643c498812a68288583989b97e2bd611152164b4b189316e5590529620429d4927e4e4216b29715249c85fad62c4578ab8ba4d4c596116a558871334dc9693b25e48c4989195727624c85a0e2ae24c9793b2e28a8813dc42c5d8b92a64bd0f5542be949370c24545388113b3dc9790b08a99613332ca58a34a47d2822de32d05107252a48948bf246524ce93520a1ac9795343c5958b334146a384dcb197e14b1ea9494f2c6414b892d59cf716757c5248aaa621c58d0f0b762c49a360f72ae5f85f13257c1824fcc7ac227d070c159cd788733a2828d92f21e156a98658bb2042fcb90cd62d13006a94a0e2dc8a93924e28c5d9963d4438878bb0ae5392f16a2e4a10a724e4bc8291516a3349c88592925e5f93f21e54ca28ab50c2c263c45226204a9851ccb49c334898b65044985790e1672fd1b1432e42fd491ea17e9b8a71154bc32ca492d25e5049396142c455393cc28e0a346d4114927c439452fc4995f2a64fc9d92f24644c5b93922a414879d225259c799150c109b97641c8797e4548989319a4149e86b2864bc45a160a141c9d905316514a790f29249cb288b2264b45da7226e4388293d2bcc9)))
(br 159
(br 117
(k 7 20 0x133414439352fc41c478ab26e5b8a11262bc29ccb1394f4a18a0a2654c28d2f1052c2918334b73cc6488385fa465d45793728a2249e9652928f88fa360cb06b3045e4bf32261d071922bc9e855a6e3cc988a389f47c9794329648d29)
(br 130
(k 3 4 0x13128241c55949)
(br 121
(k 9 27 0x4ec4a51f11f09b524438770b648ca089489b46c2928f95628251ca29310d69684a4894547a97e29247c4094b1424ec438a32d42928781ccf723e44ca089892946c4c89b11326e5588f86f2468a88f82591f2dca39ea5f89f1423f828e4bca28b723e48cf504fa66949132fcc48ab1314e44cd2d2824ecb111b22a458a39651ea6cc3997d454a794311b4cc9a92308d9568f8ad12e5dc26d0f0c65f848c51d1b0b10ad8fe8a8b926c3187314a4d42ad1f06e5f94f23c9d92708722caf14915e25c9a84a4bf224489612be1412ce224af12e21e5b89f14149c48d7508219aa993b1532468fa2a1124a42c50f10f1fcd49494cc49c4550f52c4a481011aa39230d6baac2104b78b12762949a95f23e205131294dccb11f14123615e949332fc9b961292648588a591b2923dc2b83248f2620b51a4ad06132c4399a2529b96e1eea086593e1125186491a26c578b924c17e99971282554af9271564e4b39351724ec2fd1305fa2a7b95325e2bc9687b91347c44ccb26e524d7)
(k 9 33 0x47ccd27c47d4b26e2fc518177524cf0c6948b0abe14c518679352ee4dcc590227c6086d20e8793d059d291266fcc18cd2922850f2aa5c42053b135194b789da8e4dc6b96512954c8f93d1d29984d91f1463a49c84b15e9182c428c974ec4d8b719a2bc5f93d32a1fcab15349c4799626aa184a4b294723e60c6599e644af94b12659c748b10b119a2fca593d26a5d4b88a793b2d657c58a821622dc648bf2d6b088741ca192346c978b28a09792ce58caa8e916a304b08450fe2fc4095d26257cb28b9454ad96f0932762ca51893316664ba86d0222448aac2204a996f1721614ec8786d4e424c094cb4d4585ab10f614664bf11b3a44ed311414b4cf11627662ca9a3e6b86b86b97920e234c69264543091f17e3a53327a033a2a4eccb2242ac51cbf10e16c3b9b92ae3d4b292d27647c749312c435d2f16725a47d2344c08f33456a262825945052d21e5f4c588b2ae6789c9ae5ac5382caa0ac24d4b782e59b26257c5b94b3d4b597d2fc28d3713556c2fc89a3e1ae8385c52350c3349a8b11361715bcb08d724e22c9a89333cb297d2c629c83a7609da262e5614cc2fd292924bcf7))))
(br 138
(k 0 0 0x0)
(br 164
(br 133
(br 107
(br 148
(k 7 21 0x1162828d8a7126664be84d9e650c9d89e8c197e3cc6589f47c6ac2ad1b25c5dd330bb0c92fc4d8a119624c1c8a743c22c3245fa963589d88d95b2fd070a795752c4b8cb0ee4ec3596f21e29cb3abe14e1ac0946919624cc11165f98314e21cb18731722ac58cbb1062c6c789f034a8643c8f0ab56460c4f95f2867a8a09262962fcf315a13e13ca088d304f70b91822ed2f)
(br 158
(k 7 22 0x11b05f983634c8ac229c18c5d504584c597647d6302228eb8852b12594564b90c19064082ad6357c46c5656351441c5d8838a5192a594f14723e27d57196594afaa613b5041cd4b24e29c9708b2a60ba4b8ab0d6498af92d1411068d9ee25e5c533)
(k 9 29 0xd208723cc789315717ebe9711022e8f514114e20c399912ae4bc9994b3161f4b885f9162b44517d2345f4c114708d182be88117d3d45f4ab147102044451843a44b4678bb2ac498731023045684b3dc11e7b8ad2a60c4dc971196324219ad08a4b44087216a5c82b86b16a06f2fc5d89908a47c4d11641c4982ac8b54c50cb1ade324658349825d424ebe94b392694ae9753021151b00d24284a24c5387b91a644488cb182be95f3125d4979ea0e916b2fd5338a63c338c114e1bcba852d630e615c6097556410aa996b2ea678cb19218297a8a2c6286be8559631321f422a36d681b40fe4291b08d12c4d2fc234c917d624608a714232c1a4b50f56b43e8224d95326625c5388331e3ccba9632d624c338be9823246782e93224422c6085b19e15c398f30b22ec419ad2824681295a32c126468252ea29c608cb07a4bc229ea1f40d22e8a72ea58c7988315a6b41e87d1325a8c22b220e1dc3f8930fa19e1dc8515a7b91b14e664ba8c111662446972bc8a0830afa32ca28b9102564a52c20bb2fc4085ecb7afa1f4a085fa9663c54d5f1532642fd1f16a5585593e25c2365d8fe176398b094e2b41727b92617e6483b9962362fa9994b19e24c8f88f8d611b1ad270e611628e5587316a28e5c8be9760de678990690d451d8f14f5ac63d9112652caf9ee128a095929e57c5dd4b2a64383594f1433dc53927102878998f3106978574f715352c9989797e5042ec5f96f37a21ca195315958ca58931020ce649560d209ea38c909624c250678c9102264c59565bc3f8c10e624c4392f28220850431b3243c9995d16329e4394b46c5382b2be91b2fc46d4f0bf2d43e9d226846cbb126264528cf14e3a45a81119232c5d43b9721d2c689d8e954c3d48709b4bc5f4ab0beaee28e938e925e504bf18565)))
(br 103
(k 9 28 0x11f50c4cc8fad611f134408b9196ac8be8721769480d27ba86c685d94a2863dd8f0ee1ee0469995a29649caaaa623647c9399205fa1e53c83955096236488ad17632c9685d94a1641a8568bb2368293b10f2aa4c42c98b15a2ec6595725aa9853a961ee978ac9d2998660cb3a483a7a143112a28839434a41dc5f9072e4968a181f58c9e84f89b62c22c87a3627a0cebb9961364cc5596320e49c968f709f2b49eb1e5846349d9710bb58ca796b0fe5fc49d1b2b650c99843a0e2665549b0bb2b42ec93a1e12e49d2d11f24e41ccb54c5305da3e25c458a71922c68790511f50c3a450d052ac2aa55a0e11f49c5590721ea588791b0613a4969360ee16c4b90f21c26c5da5e25e41c2692d0ac976a19ee39815349c9490522c58c53a3e6488720e1164d94325e17e1163292743c414730bf11e29cb51071d22244389746c26cf70692e446cad09b1dc2e650c3383b2fc49c531273dc8d8879670692fc2d8c926cbb0358b197e9390f286658c620e11e54d271364ec271d24c4c583ea9e66c1f57f10e8d8bb10727ca184295559c41c3718f15cbb86592e29c16c5f85fa364cca594309a4146708519245859d3d31e9680d52d4bc204a98b1a5246d0f18f0bf2d64292725e50c9d846cbf11ebe9593dca3)
(k 9 30 0x25a53c458831d221c53c499ee1e63b88793641452976027c9b08910c559762346492d1261ee5186728a22cc125247c5398f2a63cd432b61928389716a29651c59c9986313e2ac518b92b25541ac8f28a2248f94b41c3257729e23e28e35a4e20e2b8a71760c95f4228a713221c9e99129656454c4b35a504449822e64cc989452aa4a4b19050c95f47714b4bc57c37841afe56d272c259d470b94c4c79050a31741a52d21e09f2e49887d1d29985649888911626c3495663496a9628e0fa5ca8653c146558518ba2242f91a15611aa385d1842ac27c8f4f415658d592864cc7b03493e27a37ad62ca296b087b12c12c998998de1743b899a1e9482e61852725a57c839712b65594b21e5ac9903b8cc946a092d2be5f4a59933065cc9890f0ba4cc26635ad615620c8916350c50d2918f2c63da367b8282558bea362ee998998ee5acf70c62364c88d8de11aa187589657ca283dc3b91a51444a9e29643c3791b28a1eeb5ac62c6a98ac8ab1ec0de7b86927c6648711b3d414f4a57d2ca58cc19592be8f828c3da1e64853d41262514aa8a3b1a52c47c5d1923d57511f0c943d2d0a793319d2f3cc3cc25c758f546c1885b3325d43f887aee4f42150706751c97830a5a49ca52fc21e2ca8d8244ab0ab1fc18c3691e236298bb49c1152d16126654d3d19f1362b899927514bf2ae24c20ca984cc8d16543caba3627aa28731567485cd3d2fa51c5f94e0418ca1dc46d272aa18c2b83191e24e5584d9e629cbf22429422459c4c45746ca292d08f6350f16529c2fd3d08794e398a38911925594611b2ee2ce4b8c134e47d0f27a60c9d9432a655c59d5f28294887847d632ba1dc9998127655d1b2ea82828cc120a29e4f444a3631a938a12aa1052aa9987314649d630670c14a4a741ccb)))
(br 131
(k 9 25 0xa335c9e8a110624c4689389b26a53c7a93b09b13c4b9330c219e9497b32449c568519ae26c3d96a0fa4486797259c26c569731ae578c10518ab1635044a50f15a2a62354724e4d4cf1065ecb397e2a64f40e45649caa643ca7a6a1634151b10f57c266bc9592fa624bba8e16746d3b13b17146dc915f26ab089ea8a1ae27aa98cf2ee27ac48c211f58ca7028e3297d2b26792715e4f4b8af25844f9671421569d9555041825594115e5e4a38bf19a1fccc96f14ec685b85799e46c6088daa619eaf899956163334bea761774cc518cf29c5e48d9261266b85851b4f52932c2bc558a0a523347a93b2662346088718f24c448b73dc978bf27c51939276284b39552ea414a087b1561464988729649c9784d4c147c4153d08f28221cb595320a554a591f58c304c90978bf4a458d1f20a29caf0930af4148fa3609f13d2fd3309f28c9d8504c120c28da50bf172b189499a24c2ac66832282438a096b62428d2f3dceb)
(k 9 35 0x4a46094b28e29c1461ad292be06307b1ae458a32661dcbd95729e94851a8e2bd6319a3a4c388f1826592d1ee17e1670b621d2916ea78439760654ccc4ab615b58c99a3e49caf8224bb2b25954707738224c6689996b2bc939732bec882245d97ea984a4a728e16e6686228c2fd4b0cb10e4592d02dd4b2b2554988772724b44d45ba66264bf2be56ca388b13647c438813dcf311f2a659c9988111652c7b87b9762b26489328a304518d719ea181169999e82a1e4f4a08ab2760a333c9a8bb2f659caf8176b3858d0f594c185d983296d6a5228e6b95f0d74d4939e61129d8e9163414a093d1051560d728e2c6b5a7a22c5199d2fa2d69494306316321cd997119a2fc3da9e2c6c185d926112af92726231e9d85f96ea08c78873cc1bca09bf2c25d4b897d26a415d118f19e28ce28ad1025acb89056941bc3ccb1971050cbf6054719935c4d5312faa098b05fa6a938930212dcb3894a3ebc8bc8b9a7617651c4389b27624ccc85fa1e33c52cd72e633aa0a5219e5e46b93b0d26a4488935f482b1218916e2b5293d45cc64d4f0bf3cc6652908f95b2f69a97514329e57cb98cf94f56c53c9315b2dd410c7b3250d291290f6ae93358c2fc2fcbc99e59c50d8b41453ca39ea2c61e66ba76b29ee0cf29e878b726620c5592727655ca18949ae51c8294127acd8b39473cca596519a1ec48a1e60cb885d8b74ccba88f88fa8abe85dae62acaf8b394b4d4ab99f17f1ae56c8f99e3a48292d2624eca092712650c9eaa608d2ca2446b945262679572f659c1c8644cf4a4cb46c15e15e15e11e949310a719cbf19a798b70af35ca58f743c9d97518253c9e8ab23e97828215b504f32661ecab88728a5f94329e2d43ccb71721e6b992716315a6085ba7632465a3623e4997713e54c9798d17629ceb)))
(br 131
(k 8 20 0x9f14615e44c63c2b55746c44ca99552469d85795713e4ed2913347ccf0cf29c21e15eaaa462dc4397725e49ca98c915a27c898a72965f89493d2b252c8f94135c3dc10e58a46146948a11ae9c83b9270ad0b143d2923e252678498ca2e235c569474f44a44a5612045e47d0f25d48f8a524e588a71264f49f0b14dc4ed9b0ab272a58678b127243c4b88b44c55ca5a8213322c20a244b12bc409372ea4f4cd8aaa8e5048989ea963044cd1f54c59ca98c92822266b89ea522822c89706f24c22ca10cf2a65046b8971423e91f46c564948a713e56c584a9a8e2aa51c2c95b12258828e9993b2a6949750dace851cb113ea08579052b443cac88d9271dd9b27a04a508bca3e3d48932c2b49e84fa523242ad1f09f4ec2dc659052aa52c5f9271729c89c8c2156d68bc8658c14a55305554727c8f8832b24492f157504eb)
(k 9 31 0x9381829e8a328652d593322b2bc8611627b9410f30db9ea20c4d8a18ad10e5794711657cb283995e5f8832ca2aeaf9770a097ea38264af26c3d4672ac17e559ae17e5189196a2de5086ba7617e798b29573342acb73dc6487992626254d1f46c17e8d89329e2e4648bb23e35d3312732c3ad2f27214b16f564cc94310228ec59ea46c998b51d2334759312e654c5c851c7997e2c42ac9c9ee4c4a991b47c6654114223649cc91271d657ccb25e27654c2ca5da8e2fc5551f1652be554e911f184979310bb2a6a091b35d130eb27a5c4a093925e47c9987b97948c5894e08a1761562ecaf28628c5f9132727b89f1161ae46c5395b2522acb98af2ae32c4592628eb390501dcbb2c45f8a328622c229672aa2b482a46226a792f2a623613ca98872ee1ec97861162224ab89f1164cc82a4e30e8f99e11246c4786114e16e29c3c8cd13e9492311b2fc2c26788911e1e45f8c10c23d44d88fa728988983054b29e594a197633c2ec67a360ae6b92f26e7b8bc94719e35d3109f14b594ac9570f653c9c9552860cf5dd370d223ccd92332c0bf32c8994b27cd58b50892e449865929594a984f95e28c52cbb11f46c2a65f9711464a5470b719625247cbf0bf52c22c30a2628c5289494723e1349332424c5789491f32ccd11f0f67b8a3a5e7989b8a314e1ec9194f28652caa91f13e56446c164cb4a49793909b54c4785f8cb15e16caa94f2864dc518f51374c41a48f0b28da60857a725d8932c50f))))))
(br 79
(br 159
(br 137
(k 8 18 0x26433c5aa7241c8f8679621fc0e6798810f31466b90754c759330a08a09d614c518d72f64798b25616e9d89db1257cf7141182454759073240d2c49351321826487f0cf4bc664698c925e33d412243ac7b8d73a451a8e3044ecf724e1125f8812a64bc798b5186182758d7036a72664bc9312a22767494125e4b46599e7997920e5849d8584d32c4758b09ee4f499889083af2608bca62162a08619429a89c99255816a6ba761866788f8f34d41fd2f19225e609050f73acb9)
(k 9 31 0xe723e5b8cb29250c5586f1261933dc799334ec2ad4714a4d41ee8a9023242aceb055a923a46593928230ca88731d695875882a5622c4b8b515e4cca993523e3cc589512e412b334619b73cc658af4a41a6414f74bc32d3713719647ccf1332d62b4cd16216c4889715e2d45c84daa67984d99e1572c58b2be252a38a70d347c2ce21cd31e6618a3057869a662c52911e3245199604999a22c438c31222c48a9e63244cd352be3045798b2f629ca38d626aa18e9034d431922d4409361a6a998b11e5ec3b89715e2dc5c8a31e697897897a52a589986993528a7992f18251cf705ba523a44c98b2fa0eeaf9332aa5c41a6a2aa25849c9832ee2049b8b94ac4a4519432a651c588b519e1cc5c8af39c2a669a0a878276799470949e62d52b2823251524e54c9b9490b52ac9a861a3e1ee538cf1966b828ca987f26e4ac1f53332c29cc314a24c2b8126998a72aa49ca59966245091f22a408998c32dc2c42493323e2dc4995e2522f2a29351ea24c2b97e2643988f1722d47b85584ca6628a5f8668d61fc9e8a392f27649c3b899956a48a11572aa5f4a59472c68f82b44516e2fc5a8608b618c388872964e4e70732665c8af08111a2144397d2824144893d30c5cc5f8ea54c23c7b94627a182828f70f214ea593924c0fe2fd2914659caa92727a52c8f9967582bc4394b32c102659462643e8cd0c5a525d4438ab276284b395527252c9e85c89347c8292f28249ceb0cb0ce539920658b911e214528b724ca3061abe9e89b13b2d4b391f10e4bc828f70b92ac5794b35d07))
(br 154
(br 137
(k 8 23 0x1ea1862d49383997634ccf27611e4e4f71391a434c1769c8b73dca10f517e3c87b8f52641467a8879266486985699e65827241d4725e54c6791e5885d8a899e4ec659a93025c46b8cd2723dc7597d1271d69887b9a62a664a3e1ee47c759d219a2ec75a661824bc4ec5651f1464bc9e88734c2ecf30d332ca587597e32433c65a0e1926b9a662c6796519a2ecae8b7a765f42d92b24e584349473325541f53915f2845f54109ca765654b3dcab02fd512ec5aca599e49cb188b0fe2dc4ccd71821e424c978f30fe5f4b0953146414a58b73ac30467a0e1ae9d8619ea2c4b9)
(k 9 32 0xad13708f1333acaaa4e5c42252b2626087d071294268a11593349c899af21634dca78ad1062bc4c95317e4cc9589b1423a8bc89d9ee2e4b105ca6654c9e97928e2c4439632ae8f85f99233c24ea39330b12ac2c52b2c62bccb1535444ad2f0a730c2bd1f4cd29102304a08caaa24f43299b2e20b14cc9eac2146a385858f4acaf996196a582b4ab2526782c4579969b89b96e1cc478b90cb1465f8b50a312f0a3334578cb33c28c971361ac5399b2565ecc313d26614e33c9e97517e264459562d45b8999861cc478b949c4ac892aa1723c8912565848294b27a0bc1147d12923c33447c732ba49c4896111e33ea5af2538af0af0b530c9313b28c16c6694b08f2fc8f8d62d64a44786b1ce2bca590e12b304751870c124d530619825044389914a2d45f8e215628e8f9291fc4a4cb12917228c528bf15e2ac4c9924bceb0304ab4cca58732722b4528a111e25c518b109994b2acbf2be4dc4984796e7ba0e0529021f45b8bf0e623c7b899172838ab9861865a9372c650c5385191f39cd70449ee23c8f92f34c79832ccf106099982324cb30655c3252b1424c4bc87110e9484093115e49867a6e266a986797e1371272c22d5332ec988ca08133c4c8bb1826185452b1cc8f840ac60cb26267a8626e7b8a191e2b253c8f99b30630caf94711e03fa3e228ac9792a29b92f0ac912438a79161767a83d92933c12433c7311e47cbdac61622ed2b54c4a4a305b2a626c228b71ee684679791a128c498bf0591953317919e989a603d976998b10fe29ca58e71464a4a787926e41c50d2b2e44cc19a9487f25e52c9b8491a65288111623e4c86995a26e5185f9ea0771a62644399a2dcca94207734ca71ce2a6578a99860f20ee6699614f07f47d532d426e5a84dd512ec2ec891162dc738af25e5c83351f11e32d273cd0f))
(br 133
(k 9 26 0x51a1e3a4cb20e146568b11561144586499a2d4978514e93dc3344392f1622d47b87329c32c7902ed51304b90cd16a4c82246d2c224cd48369d2324aa8544ab5c45a8544f725e43c2791520e5c97e0b92a62fc65aa249c3a899312454429ae11524e6b90f30c3342d4b93cc0592be748c09325acb0aa2554b897d0de14a0ca30ce911a5f5450e92acd31371ce26e6b8a284c956164b09ee1329387ba0e176648cc8ad6f5411071ce3dc978d71e62d46181654dd511eaa392f2c649c9d95614643c458bb1ce3a4c90d31512fc668bb0bf684c195f186324264c08b52ac9793b15c828448ab5f454455899276b884c8c926e5f49393b1cc14a64a8aae85f92706ba4e4cc3dcbf304428939864149783e8409ee49ca98a114a4bcbb16f25e8782ece7324414cb09397e41ca30cb0f72249e92f1aea28939e60c135c514c30ea2245290510632c5d839a1e28c5f9a6a48324568b916a2c5510f22fc4388b05fa66538d32de58c32c738c12be2d458c32d674cc34d531452fc28549172878558d60bb4dcb189daae3e8398bf2bea18508cb30c6545fa5e03ba1eb393728c1f4b3a0e11679829cb509e2ac3e8ad0d32945c8c91026b826cc10de34c2b98f2fa12c5286b20e4cc418b10419a65a85095a0a7304e70e72ac1a636b2a15a7986994611a6b829cbb2e428a5cd6f0964cc24d0f27a4dc6b96716739cbf3dd29)
(k 9 36 0x1dc9797325a4ec749391825846593d13339c4bcbf2ae51c5d9370bb4a4ab94b1021e44893d2ca368b70b7172d082c5513345a8c1049a8e5f81b49339c448398cd1822fc5788117239c830cd0cd4ec5c9632ae60cbb96b09dae628cbe8811a65d8bf16e17e7395527ac082c89d8da2dd391772962dcd28872aa204979e6272b881ae94b02554cc9711e64f49c86d28a5dd611512644e42c29d972899ee1e6af844ca28f527658cab96f1262eca396e35d531920cd0cd3dc5f8990af54c9e9550c30b5165392c215c1ee949028a894a5e15e5c8538979eeb89d65241564dd1514e5f44a4b11264ec4a4a316730c4cd3d1292fc0c94a4eb2922c4b18fa0bf3acb189b15e5f4518932722c46593761c51d552be52c62c509ee2a29785a94b1822bc6587f13b24cd713b44d070afa0e4552703692f1ae2fcc38ab24e52c9ea0e2527b866ae22c45d8d30eb39c49d491e64dd4109b1862fc28a2dea997b26e594a5a5218230d511ea62d2f0d31dcbe8a99261292c61dc3e9811ea53c329a630c3d89b2dcc1894aee3241f459d8539c2a67387d33663cc18a72d61e44192f204938979461ce324cb0e7146838284978930a14cc9c9a6324a58811ce554a197157c39cb9226878698124b92ec5385916e24c2bc3136a1ae4098d2be4dc525531474cc176102668b929ea487126e19a449b1302b28af8f73042e4790a4ac23a8a3a820d71a6a487514929c9907927a575711073242ce5c8992c42c4e91871563244cc758a741c698d71ee57ca093b4e505))))
(br 148
(k 9 29 0x17e3a42c56710a2045b85b87d0bb1dd7728a3d45dcb546c57423a4615326c5f9af1d220c998c1186296918d6052224648932b459d4f04716a2c4798cd29c1f4eb39c528a30e90fa1d216746d8f29231ece85cb4a2d6358eb11b2dc3a45b2fc7a93b0e92cea78498a7156c5866a7e294f705799214e588ad14a2e4518b71642ec5793f0f227e6184fce72d430cf30c33ac538cb1462e4a11471454ecb299917e3aca98c334c16a30c3cc5786f0fe30c8d9728a8ad14a2ecab99f28239c46cbf1826b8ab8be8cd4cc524748ab3dc26c7b96a17e698a79e658c61858c29cd30e94cd4f2821ccd70bf28d0b141044a9242c9a91530e2e5812722ee1ce859474ccb18a52761ce5049a94927651c57a9e11a658c0a96266538a993d34c24d3f1462dc91abe1a6053cd7524bb0932ba15c4394914a29cd30b519c24cc142c5257f19246c35c509861652926b8f728c4e43996b0d61a45a8d32361dcbb90b10b2ecc5967162af83b82c4a324c7b8a52dc146698bf12630c8504994211cce8c91763a45b8c118652c3ea461d235ccb0b72bc35c4393309b30c5685daae66c3d86711224c3b88314e2dc3c8cb0249865885b0bb42c2ec35c931d2608f739d0f06b18257c8787a8af90f15a5085092642c609a62ac5c86f0cd32c4ec7b8a133e42c4d893246294a08b921e3e8758c12bc334bf0cd0a31a655d2310215e558c794527e1fc919bb39c2ac2f0872dc9d85794133228c8d86596e205630b51627a873a16b383998b22a0672d4468d328451849996214668b70cb0e23e8b397e2be858eb30c14224c7b9a632c618c10931ee2dc27849b0e504a30d31ee859ae8385150b06d17d57c518af2a252cd728246c6987ba8e30a6594926a3ad43)
(br 176
(k 9 23 0x28a3cc698eb16a29c8aace0c359c790d36244eccd18220421e2fd0b3243251b2921ee9aa1e499a656d2316742c41836a761a65d8c1123454b90f73346189a9e6204648cb08139c4544e4e7176176899050e742c64869a1ea9851d05524524618bf1928d8fa0f72fc30d2700c4b934d0f14141c738114b9224574369652c644c9d8eb54c2e5351020f73ad4914114939d1b0bb10e48c518c316e4148990f3242769f9490e757cf31ac20e27a20e3dc528624d438972698128bb6243792707f39c39caf0e732443c810af14e658648af0872ac859863122e4758871ee4551b01fcab34c4086f1963694227a3042ec9e85c97e3050b10b1e42fc110559ee9c8c789aabe0ad2fcaf8791229e8c144c17685aa2216648f305c84a8784f50b5142be12689a7a4084d4b9186172518cb16e304358b541c4f47b8c91461e479a360cb124468f31862dc4989b17e28c568998a3236648d30739765a8f70ca3a85095710243caf8cb1225c4738c1454d7)
(br 156
(k 8 34 0x1ae44c969a6ab90520e30cb995d1ea58cada466349987baca60cbb94f10557c16269a7a1865a8c924e2bc1269a8f71422944687b16a2ecd718b16e3d4b197f0f63246192720e57d3b0af2768a835d0713316a2bc91a1ea99722462fc9a93b39c29617e7b8a514622a6990748c5dd3d04f5231cd5310f1ee3294f24e4cc6ba8a1a65148992332c2765c8829151ce32c6196348c9a88aaa6758a89455041727b93b16256c618e72a61ee8385f9765fca29410d75444fd3d1452b654c69955454648334f717e91873abe5587b94f266296a994126a49cf3)
(k 9 27 0x858e70e70e742c5d8e954c3a50f0c495310f55cad98728e2aca790714721641ca790f6642dc39ae6a291310758d230e76a42a6cca6a14b39c9a8bb0a342c5f8cb1d66489f94518920e4cd530b228ab88739d21452ed0f1452e235d0b0bb4d44fda91944d4cc8e928a58c8990729e0e7454f321e26a7ba3605fad6698c121630cbf9735ac28a7b9431566988797e2e6a3b3228aa995f3162dca58a3a2613d29654cd328a83843d811ee5cd230859a621ea99132ca2dc5154729e52c40a5a3242ce2845b94334cf515e4fc41ceb0c4a2a35c378af3cc8d97228a0e65c50b2ca4f4c594b0ab1122d4b106d2ec5384c8ca216649a90994d42ac9f9d21568285c4f7192192cc8a317732c8994f2863ac9f90713215f24e3dce728e2dc358cd2c650cb11e61766ba36a084f5471ae284e71965945189a93343c5cd5f2828d93f2a620abb83dd1b26aa79630c58e915635caa933286284b1976938d31551ee2843dcd719a49d070bb92641c224699ee46c9397215e236324439630e6504932a67583dd0520e538c08eb20e9d9451e61d23046488937a4b4a88b51270e943cb90bb0d72e461b4a64c35d811e641c39d3d0b29ae554969272867b8698ca2a253d4504984c8933dc9695f24e41c3e9723247397e5743243dcbf1d2544b19430a9abe6b9452ac0e943c7b9ae63cbf8f314a41c7386996a324c18c11564f47342d49))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x100000000041014000000000000000000000000000, 0x10100000b0028000101010000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x4000040014000000000000000000000000000, 0x10150b1028008000000000000000000000000) := closedAll.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, true), (148, false), (92, false), (84, false), (156, false), (76, false), (164, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, true), (125, false)] ++ [(120, false), (132, false), (134, false), (136, false), (144, false), (146, true), (99, false)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1.result
