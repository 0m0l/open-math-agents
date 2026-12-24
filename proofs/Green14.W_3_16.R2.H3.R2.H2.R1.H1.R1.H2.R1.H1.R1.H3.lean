import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 1, false)
on 3 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3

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
theorem closed0 : ClosedState 0 238 (0x62004800000000000000000000000000, 0x840908b8000000000000000000000000000) :=
(br 109
(br 136
(k 9 30 0x14f24227ccb9150d633c3f9532862fe4ac378ad126224ad8c90c53045189c87f0a11325a894aba23c24caf0af21426e9599a0e62c69c95912252442912a7827d2909096a9b88f2fe504cf1490cf53c9092b26a3348a9e22a6202272214c519e2449f342504539772b62348aace2ac3045584986e4e4448672ba3c45b8cf14e54c4e4c516a61c5791557d330b28c534e234bb95f4cca89692ea5f4aa9492ba2724998b1333c44ac4ad5119a564aa8f15844eccf2824f418aa9a5a4c59314926e2b2ac926a78af0fe58d651294e4ad89ba9a5d4b893d2ee2b29088d28254d330ab146af8408a327a50ca88408c92729598a13319e94aba0578892a24dc7a8c918aa7a5258caf9214ec13e99a0229e4852d0b518a539155bc1332d45b87926e4b4448993c4468ab13125a2dc4595a4ac508999920de60833c558f14ccbb93b0c11925792612e2bca7202182a986088b2ee33cc555c2b4585315ec89824ccd13e13312127c569e22529b92d17732c5dd651365a8cc92d0be214d789311e244a093111a15a334af2642bc668fe122559530bb965112999612522644695326e64845456992958499420c94549692b1bf4a43f88713e204558b513251811239a6622c265291464e416a949613125055927616a66915192628628ad44c324454cd226808998a493e8a87d1922552913224446878a5612b3c42d03e0ec248328d620c4a48a8912aa3984f9020934a4a11332525a84f91528c11299a7a2524aca784f2c64c466a6e2524c50106a54f2e64f4ad96b31e948b5a623344888d282564af8fe048a664ed6f256454a08cd3144044a4c554c4dd133053f)
(br 167
(k 0 0 0x0)
(br 138
(br 147
(k 8 21 0x4eca484fa766285699629c448f50ee112578a30812ca5ba52077304d5069102558609224d44ec6a8524af19a2a43f8c113f112a285ec6f27632cb293f27455c5498aa08a08c115a2ad470ad33e51c408f52961dc9a95d0ab4fd293244ec484b08cb044ac2a49692ba26c7a991102948cd26a3a80c9225451351524e9495046a8ab2341a41d44089d304558d52429882bc13694a92608ab15a2441a4a91291824e8a4a8e29c1822a49489b0de27ca0a926a85b8b616e2248501bc891525a5412ca5643a93b55c136bf89d25667c9893f4d429250c9891a1c42c89516a4ecb48d49121e4c29590b530a5ac4e9434a49e82f87b35456996788348c911a5943c9592620c950c5687718a2dd2914e182408d510a2ad05)
(k 9 43 0x15a08d4cc5058915a594c594519a2d44d4b70ba304af15125cb09490324892bcab1333c43d45b96d1fc2bd590f12c2304a49211d44cc3c54931e5acaf9693124085244e5612ce33c1fcf10a0ab2aa86792e1d5332b64f5470908ab8c95053352c5241494cd410eaaba621ec2763c53308f2741fcc116a2665193131e6a9251392422344087312e584988f11aa958a494124233c47897414504a59512c628cb986599e63c3d847a7694898a2627c4ec6244f95d2da60a7652ccd9910a92d435565173584b1a5250c559790d50b6a52609772c6a495f28210e3f84fab255c428f51965542f224d2911e254c889d2ee5f45184ea7657caa8ad949504ab8349562147a85a89da526584ad292b53327a4e432cb08ab28a5dc7a9511464e52512b0831469d9572f651c6584d9aa23c4a47f1ea98866c95865b122ad2948426632ca92e62149e8f5136494958ad146468948948948999121fc9e93e5dcaf899a8a6093913a2d4478ab2bc13aa08999e24883369495251c3c8b51221d42b4b98751224c462a7623ccf1213341552bc7aa664a43289484695ead9431414946293d1292de56846a56133252568c12723145708f15e4ec6915b2564f4479aa10a2aea09561332a45793d242544354a0a524e47f324504dd89f2ce65cad899912354a1857ac25ccc493d2ca4e498a021262b65793924227c348f12c22b6668b51964c49ea6a2822da5942bc6928e21d292b2334468d513b314429492722ac6793541409519657a6a0af324ab0f12b4ac92113b2043a8c516a192304d510a1e29290544d3f))
(k 9 41 0x608a513628cae8814bcb18d5282b782dab995620d2111e5a4a887b0d62052f5bcae95326a594b3945282809924b45392915a32c5b8b5096a264a4cf30e2664580cd404469491025056f26a354538ad1464a52f25c3f8c5033d13066a26242678a1294405310f1504af1634a432d3310209319652429533404969292ac4c8a31390bb8b795e8093d2662b49a85693354ca0a42126be9450a54a43f9923541425298a2d44046a8a315e524b29412524ccc1096a02525374fc0c94cc4c87b2ee354b29592a2524a69452725045389725e4b5012620cd14a614b0a26594969510cb4d4242979332ca1d4ac9350fe0fcae9492726486494e1354bccf13254caf08d1aa504c11562b45a8274a092f44c2749716a594968d514e27e9b93514d4cc67a7a3155713f202a38264274d514a324c4a7a564b395d26a2a45754749c4d45295552c0ad304578b71565c4ba94126a574a69812a614254c9d146544ad93f2e6524b689d92624e539552ee57caba42244988c51325942b4a0a7a8289fa5615207f4a451949282484668a90899410ae3144188710223ca288b4fc9b94b33cc91274bc9884c9e24cd25))))
(br 144
(br 64
(br 147
(k 8 25 0xc113f0de66c558a087757c5243b8b92c24f45693e2fa1d44f8c31722d4a10c913ec786189ea8219cb713b13a2848513b4144c5350f112b30cb796155d1529a14b13f5051544c44c609961415249d89513a2d47893514a534658a16249784f96a5c8952de1cc509410aa116648670ee0fe4d9991560fa282b788b2be4c4a68a52522d44f93a276c38559220fe524a693d14a4a45588f16a658cc92e0cb274c30b785252927c489572be3246925e22a4e9311721d41fc95304136648ab3350b09d276554ab88512219caf86588912aac88b0b50fe214b70c328c0d25b95f2a49f832d552fa5b4ac885186454c913b10a9788599a808f5)
(k 9 32 0x10154c24429cc91722365489eaa6152a58bb9262368099e34655458d5357c1dc57d4b34c11533d3356457c10a4585493a679b71865eca98ab1e2a18bb96d2862a4acb1e19e7a8a693d4c44549885caa634c829432b69d85c88591114313a4194908b13a998730f630c22d1b2d433c6f12617c3b9052823045592e29232454d3322a414a1899a1619e9d95f5bc5dc2d469a16414a89311ea4ec618972369584a8998c1256498cf14a284558cb1e213327cb517d6246489d1521722b42e42e5112522544445ca922147a93e1264389993a2849a83499232aa08a092b16f4eccd0cd1726781d4445492e663ca897d27cb889d2b64942e52b14621caa935112276c496a172558f1454454528cf26a3253d0a91a64cd01032c6996a2b45c94a33c6495527a4155313b142584558b91924444e87f30c22254ccf2525cca49011ea4d498a369f88592b252498b513e50caa89b2f66985098612647885ade1dc429531563c45486993a1566685ca7e33c1526797346c6482849311b324788a91862d4ac94616f2ae555853764d4cb8ad2b64945189d32a5b434d3b4cc2964fcaba0a2753114d26a186948ac9924cc66a022527aa5e0c4a2a4eca08a52029f8730c31fc4049aa3627ac08cf01fd5f2829f8573062acb79961868890b44c4fcac95312216e808888809426989b0b728c4985b93a27e5492f19a46c445411592520a325c9313f57cae8cd29655c9d95325e2a44e9821a6304488a31262946695a19a46cab04a4cf0d224d112aa4949a9533421849797215f33c80a26111304668971562d43d860aa614a679572962824e8a932c1ecbb85d0ea5043f92f0ae5249991b113554928cb3240895244a89b0e65b4528ab19e605290c1444538a11962144895719a0da4b91b41537))
(br 79
(k 9 35 0xb54a4808cb13a4d4444971525bc34c48849897252608509961e2528a913a9984899e2ac2d45197216aa58a5a26182224568932a633ca687d2024c47a8910a193725622ac7a523483c5132522d45694a0a4a522b23492d2d257ca6975122608851462949c9531e223c2663a96a1e26795525644c558c344432a8a8256caa2a12e52a6644ca89729f88880931cd3722a57c5b9554ccae94b152274c1226a08988a48c14dccb8ab2c259caa96937a26ccf87332a5b49889526e2144549d0ba2ac52a7e9585296e13a618d30fe1374a4a13065e44dd51196172488cf14e8290b1051054ec4292526e55455977262564294b514e3c4969510ea15e8094126a30c4ac2bd05304252609a63d41dc809469783884ec3b98216e5089d15a2922850b0a14d5290a11950ba609122023048aafa2442844894a26a216528c12aa57c9793f2a44289aa9a0a5156285292e47a84d4528a4a2a3d4454af4a49b99603aa528aa822962868a8be860a2a294c5ae62844a47516e63c4a58112230c284cb08b29c4a47f1252aa5650b10a828ac8af44d27)
(k 9 26 0x6694234c54c5395e33c0b719a8095e4487887524419646d2925e2449d11b02899e42c2e8ab05d15e23ca99228892f2025a89485b88099e578a316a2443d8f21261224a4892b44a50513f09f8d324e25c65a6ea092f22640455c93a1626e3d9532366088093f15e54c67a0224e5b8890fe24c9997719a2e4ac83f89742c33d2f1364aca50e628c4a467a3630456485a2a26ea085789aa664bc428aaafa33c2c6a9a3625ebb880a765645f49aa5226aa088da4a0aea76b78731562b4959352528a8405272ae4ac4cc9d935274c39292a652c60a161264a48d8a72be1fc8a9466495213b1a6808abb365e44dd512861a63d8a5a52202b395f15e454958a309d05b96d2f24dc55a02afa660c955d131332ae4549497b29a54c5589d2a219e2b88892b1ec34d6729627a89aee1262ac5b89d15213a11e5599254c789295040b7152528b9182544a08bf8808b92c24dc5499e54c9a9133255715623c55c2945c99e1fcc78ab0ae4acb9953444b392946c2dc888679112e4508c11264ac568b18fe172698ab42c42c42d4b11e28c8d8a099e8280ea8a85d26a5b84f4a59492fa495890a1a525f5150af1ecc90af4cc5c82829b9925f4b08b92f21ac99abe08096e5f4508809924a58919a2e49994a534252c4a0a0d62246085f20a1d43d8852ae16e0c49d16a11e5c8cd12e0a93244b90526a5345c85f19a55a16938678989011962842a4c915a30553172202439ab1012ac49819e4a5772bc9c8cb1722d47a9631562943fa221821828a819e88aee4ec9392b22a3044995e1961d4b50a921c2228a92914a2d49c972266444ab1a4126998cb13545494a8213a2a4608498ab4045c91144c1d4678a50cf1a41a4b915654d054fc8b12f11b4140f260aae1424a4828ad4d44145d10b29456456a7e2d442d1111133cc3)))
(br 149
(br 133
(k 8 37 0x4a52f20a61c9a91531e444968408b730e5ecc10ba1e4528992d6534a993510a55499949302454b095110e4f44cd1134c9f1295dc276b7aae1b24149791557c27a608b7a22a384f8ee0c1444a48c52825ec5a8c795f27c8b15f4c42929994513a504988ad13119a584b29572a25042dd0509e2d4a48d53042546c9862ae9788753c15a28e5397d5046a8cd26a2944b4ab16e1653054916a9381acd325221c4cc5f12e5bc979272e44c46c92910e4bca9045a664f4c9)
(br 138
(k 9 29 0x2ca46c6989714e2d45b991524c194b13b53c55c4c53f15a3145b94f0b913d050a2a7e13cb09521523f84583f86f324558b51869a86482e5314143b95e0c9334518a79052be4d43788295e1729d91630cd92ce2be468d52ca8287b10e34c3798327a59c668772e220a57cc91052dcb58b515628a3544b8a71562d4699891574ed351869c8558c125422c5596b23663c5688709e988c513d3249d8f54fc698b514e2dc1f85b8c794714e4595f55c55c6f08b1fc13628d1b0f64fc4987f1b22d4236244c905d2343d95e126398770b72042bc8d87b2d22845aac2a78a79868889f94f0d54ec0954fc5598a304ab8b52ce53d1118678834c1fd4b1725dcb38a59921162b83f9361a6a38b29262bc2dc4a87d1262041f87f1ea6bcd28c516a67cc38d31521a65845ca962963481fb361bd3313b3554f09328e1262e47aa961aa5496b16a2fa4456715d0ab444548c11264e46a9490c552cb5851aa21724099230d3f4a41469a8d50de4fcb393d0afa929d822cc93344a87895e1926c8c30a1415270a49865f45a8af152182888468a9102498829a63342a4ab96728a604cd95f3122524142295f13a52c349553049396e29eb283f93f15e648b90a35845d49e8d317230c4e94b2ce53c468813c46a9515bc4e42cabe85c878a962ee5956f12a5a4b3b1e68529129062a0a63d3f1523c53b13f5ac24d7b0c120a2dcba9a61825245a8ad16e6444b9311225ec61975028d055bc3988b0311aca896b1055d44b97b31e5c859d3f3c4558829a68884994f2ea2bc9d14b0364b927282a7e2544e8ab57c1822a4b7a7e1d44495113a3c4c18b52ca1ac24ca5a526a84e8d34d4538a79112aa594444792be35e2d5351111ac6a8b293a5d5330c10519aa78a4e1527a82e44ed112962747a8a92ca5245dc6b1aa5ad3f21c29249cb69451aa9f9314f49f)
(br 136
(k 9 33 0x364a38609494dc9c9570c16242ae2b4d923426d5313911a9489f8ad204488a10692943d81fca30c12bc378f515a8d8870ad25c11a6c9561324a4b509b8ae2349e98f2be55ca98379565b85f43053f25a574559462dc7a88715a2841fcb512e6182987f15e2ac4093b35660c3c49c926594a18b52724c4a98992e4559471ea15627829eb29412a646c2785d0f25787f324294628ab1ea5dd3714f64453d671771721e4894cc3586f11b21c1463c4ae8872d21bc62a9e94851cc541431467caf4f41471823d4a49294cc9317c4b8172499652ce2b84984c98a1261266295ebb8949ea1fc9d9311569f828c9f8952b43f9830be02ba361ccc935660caf1e23144089f94a0e653c9307895eaf82b89a8f12bc349572a61ec8d84f10259cb913f25c0de2bc9fabe559b21464a4398f10de2bca982dcc52ce3c49487f0f64f457a3628e4689715660caf9ab63c334528499822d44384d98a54c51c6f16e699160b92829995116d1825dc5a8c531e4ed6f0952bc4394e182544558851ea1052e413cc50b94e456862a7a266988850c53c4558f54fc4384fcc11ea25c988ad13f4145592a0c510a9b8812525745dcf11563a89689e9292721f45ca7e5a849975644254314789292864e4a896f4fc7aace1535b4988fe1822944b9811370a8a76b79723d45587f2245bcb70579724cc9b86281cd0529a2045695d4fccc8a692a3c44fd910af1e4574c1266948851052dc968294c51332e575042a0a57499aca0bbace9990522c13cba8ad16f4e4788fe16b5bd5114912a5a86290ea78629a51ea4c45bd291e22ac3f98607898a26427a6e2bc5685d0f53049899120a30c204b507f21cd30a8a7a5dc568cf9494cc5ac7f29c9f)
(k 8 27 0x9da5249c27cd926a25ea486d0ee172408578d34f44fcc908651c3f9410ab1860a3a52294c32fa4cc6a82e947314304f128c568870d92bc9a8529353344b8b50c52dc2e69492d27a63c8293553c3f8648fa4b4ab8a110e146528b916a3542f89395625278a8e136378a392e19a5dc5b92931e414af04a5051fc2bd2525a4d49e8b90862baa388512e3c42dc6f2ae49d970c51acc19160af334a787f2662ac968c1172988619350c33045a87f16e04f3244b85f06f3c45b93516a4585ba621425c8af2742ac285411165d4a589494f28e5195519a2d45b897182142448b687a9b253d4915e29e1469286916a2bc5b8fe28252c66889302244b089716e1fc6094f15ea28a59671125d4b09712aa2d46a9e21463144e9414cc3052d1291b298898a6a54a3624e0a392a4a56f14716d524aa89114a55c8288527a1527a8ab9e22e52f12f59498a3657c4144f95722c9995129c27c93))))
(br 154
(br 79
(k 8 28 0x3f8938d90fe1dc618b72824e4af93d52c96845a024bc494939011562525a92e1b2518a58a127624c679512c64c5131012bc4b4658c32822bc829294fc5fc97a661721729387f1962dc80a9e0b74049f9a6048a96404a0a6e32cbd96312725a898af0cf4fc9994f25e28ca91e22ea06b4fc449511424042e8654b922c5ba962d45785b9464ccb3861ac21466a85787889d9723645a80b15e5187f0a36bc2e87b11a3544cccb19ea780af2d44e9e26252719e2b499a7a05ca9e33cb58a12026ad3f1864f45396312e4382729f9272e5050d950c1894c5732e4a199b4fccf94b1aa60cb588913959cc096516e30ca087714b32c5097b2c6898548d91311264ea1616e2bc5690b34d1509da9e044a2a1ecb928c9e828d33524aa894a861163987f12e266698f50b74dc5389da5a26e9890b13f44d11)
(br 84
(k 9 28 0xa32dc5aa4e1b2649251565ec5c8932b650c9d8cf0c795e1225c9991125649c8b52ca26252880a4e26433cc94fc51d4b02e481624b28af020d1315e4ccaba8a53ca18872920e236862c4d334949921022e844cb9113122524a79271964049d95e2265b85584496e789290d78fea588990e28c2dc5c95a15f29e4fd4519a2bcc913f22624c5593315e4e91a05c9494eca788719a514b089daca4694113f08d2bd1333d15067a622dcb38679723255304987f16a156358cb19e55c2e86f14f1612e4874544a9aa27e2b4649474dc4fc6649319e146569830a351c5aa5e2c632c678d54b42746c8ab05c8929783c4cf52c245672c228c16e5ca262344a8f514a10c358892c221cc48a31366049996514251c48869364cd0d927e2743f8f10b933c8104d8a712e18c5b91533c948a32b42ae25e234cd3766c94b1462849b94710e2045ba8214b127334ab86f364b38a115b0fe52c8a8f52aa9f82695e1a449c7a8a127e33cad95326e9784dcd915a8983486b141514c08a52964e9921421fcd50a12d51b0a10d63646483648b33449c2842dc99a964aa520fe52467a4a2ae33c871292ae19c9704d90149d2f1014b40e6354648672ce2ad2725e11e458cf44d0b)
(k 8 34 0x4f51b11314254c47926559832b61cc93b461323594b2aa55ca793b4c44c5370ab5244e80ae338cf11659c4898130a57a36066ab6274af3c4968813642746594e1122366796e12729478ab21964547a89b29e29c4ea720992bcac89112e52c9f92f0b729501080a2a24c6c9a623666c5695926e94857a0a35449c8d84f2ae574a594117b13146c4c89d1ea5243f93b322518cb0e60fe5385299e2b28294f0c2a368a8529452be264678a729e26c39a7234c4552916e35456986131202618d50ad33c458a999a29c5ba1610b0fa24496a0219a3496a27215e15e9f95f32c55cc496a196858cf26e414234a309fa6e4cccd13b30c4dca38cf2722c680a2627e3126f4619471365cc9686b364aa96925215e2dcbc8a3226c0897112574224f114219e9b84594e27eb38f546d11)))
(br 159
(br 79
(br 136
(k 9 26 0x9886c83989731a968ccaba26e8097d564b28c52a212e126398cf18634c478a51029e85c8cf12d3046183998a2d4a887a04f4dc9888328c2d4628c3214404baa7618a30c579553c416a2ad3715e2e53909b8c532e968c31562e4872ce27a2fa1d4519610812664e4c51962bc568678c1255590a9a7a2a8c317227a9885c94a1851595f4654eced84993d09eab2628c3262698b58518c51332d46195d5644e499ace0ca13c7d0792e565014669aee54c96a664e4c793d2e65ad9f05bcd9202284789311729993964421c5193d3d529032845a9e59c48ab2404a09552ea1465d42d4f11562e4b3851aca4ec988584b89935644697f1426fc9da522b227abc8b957c1291e45aab22e45597561c11259ca35f4305414cc3c44885183c96a608d92aa5d4508c31743c4b390e4e5150a31822442bd010ee14a4488f1e230c498ad2aa584988cf2822e4a8a26564989514a4359530b9524aa96110a25c9b96527a364528ab035a7650c4f0a798a6187f33234ca089119e44d05)
(k 8 31 0x12f06aa5e33d592a61fca894526e2022654129a17246898afa4943050544c6c8808b924e3d4a48d9182408aca5a0ca949332d603f96f1260d55653313a5d45686915e52cc15043c9511422e45bc53c2e43286c8791eaa7ab22845bd8f3129d8c795167452d6115950c52c518b518a15c579272c250c3f8cf37eb58cbb3e2fa5ac9dace5c4519d735a67cb1a9e4c46a8cb14f2ee6ec930b964453dc514f4ecdf86093150ca08a133a5fd334a44ec4a85788b13b19e274790cf63c53d7d0fe296498c8a6694975159354aa8b92c27884094f28a354ba8508ba554698a311a4384ecb918f2621614a49894149ccc845927204b8982262698c319e828948949529c851860a768086ca7a15d4c42a5412b232cb29012a24e49ea262522766154b0fe5d49e9134951505ca2649c0f125e9cae6494a29592ce50c9b9270ee26ca796131432d3d262524998d925234ca5))
(k 9 28 0x4b9671452ca314ae8f133244d2f0a49314bccf0ab2b633d6b12f51d1b2be262a98932aa2e228444cf1262928912ae0b0992b2a722723253b0285294bca989510a2d449957272262a399531a2344a55d129514af93b2ea55448a0219e19e56cab9732961552b664a5e2e640a362549c8ad27623610ab28690ba20448992514d92766e4a484d98a4e5250ab12e28cb69275ac5849792619299866a620af364cb1315f46ccf1145192948c15042c22b4a28811924bcd9564224c29410d933cb08cb15a3052d0a49311825f44094746c648f510a32c9d89325a4e4d5087019e4c4794a44a8d2ac84384192ea589daea28c1024999a0cc1cd1b0b50b94cc9c975196558578c144c63d270a39330d92bc608730fe49c51c9da0266849a9611b26649c558999264a54106529e4a48d08d3d4b69462de495130cd4e4ac8a084da364944cd3b1a4c9060a525044ed5914b56c52cf128624e8993113b12e49825d3b33c4c5390a09461269493119655d3335515))
(k 9 35 0x1a531ea78d52d2514ba8f50679790c24594720229c448951ea594668674cc52c4f9a92aa5b47a9612fe2bcb295b2ea3347f0d621c13313c3ba9e27cc794625c3557b31255ca08b794f31e19c4387315627cbf8af2aeb187a93150c1832b24093b0f259cba96528c325290a319259c3791a2ac16a28c34a524046c8a727c1aa2044b88d0f24f83b96e1bc559471ac4a4af05bd4123cb0945334334c786928a4a8949ea938355270a655ca589896353cb08f5286af89da722661ea93a4a11a19e174368730d68a9925c45c8c12d60c29888926e2545a8c53343c8a090221c6a82dc1fd4f0eea094663ca5898aa6202979450c50ab3552d14118a6a4c29612ca2247a945266be8a503f855ab62781fd271724589b15e4cc358a708a91667899b4625eb7897a8e1425146304b8af1935bd2f28ea9a5206296537aa791514e1ac254891ea5844395b28e52d2926eb38a387f14e33c5c8f12524c4a589394692a3614f25e0a7305330725049289b9594b460dab4a41dd7b122172ba9472be0628f25847a8a52fa2d45b94b0d69489119618aa08a0a4a2e60e6a59694b45d45a92926227c5c95617f1e46a90113e59ca79bf2822848b49c0ba24e4088d24a5ac679ab2ea57c7915636453cc912e50c3554745450466460a5216e3c860a5e4b4658b52b218a6c92a0ce09695d52d291565148b14a24e649712ee24eb296b13157ca99430b74cca384c48a9471aa5ec6c8c9156938912ee22aaf96713e33ca194113152ca9ab224e92ac60d549c4dd4155c0cf4a48b21d0b))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x60006000000000000000000000000000, 0x920b8000000000000000000000000000) :=
(br 130
(br 116
(br 103
(k 7 21 0x1093bc495370914dcab97329232d311a62dca389b192564b290b18a8a84ea9e27e4c45489148c09d4255731c83848a2e15e266a089baca2a64ccaf8ef29e534a3ae214a145450cb184b09150c748c214648c722e494a68b714a408639a6266488659334d42de578b30fe48ca195b26657c5b97710234c4d8ef28e2a4b9a6226e5bc2a49724d13)
(br 119
(k 7 30 0x13e519122de3d9330de30caa9710b220441827c9d22a5698221c3a95b13213a2bcd30af29c2b440aae09130c8516329415a6192924c5c4408c122664869915192a488984e95e45c5190928444c8b925246424ad9491662145193b1261929495613a19c4993114a28c84a8e15e29c4e96e13a54815253a76304499570a5226698499662dc558c309328cc5)
(k 9 28 0x3e887292284ac93b26218ca58b32564a42952524628d231462dc728a90f632c46839481294428972262bc38865913284928729034c444d4149c0a92bcab8579290f64cc819122843088d0ea5a4ad9472822046289d49cc109e96e4d49c8ad1224c4958c927ea7813330a30441996b786f2564fca38b089da7a629252fa56c9d0ca235090304af1fc5390314256c6298634c28429c9ea7e16e32c50860a1255d2706910eaf862afe246b788f12753ca2893a2624ead8b093d14149c478ad14e3044fc4254f2264d93a2264ed5112524e94894894a4e32ca491324a988898a4a12398899254dc4a44252715a5784f8429023144fca704f90e5684e89924e27c3f83d0aa2145195e15e2344d8e22562749d93724629c938c510a5485384126e1a4958a324e1fc578712e26481dc9b0af1fcc10b795a514518c10d649c3e8c51522d6578e68a89f826a3a8c92a29d85395e40c429490fa8a90924a1c424e9e94253cc331c0a932c9483f9ca22c4d8911664ac1428988316621c4d89111628c9f1922b42dcc309b3043484e90a1cd272ca5cca48d327e858930a70af94f4f426cc51961f52713b4543144d91514e1fcb71151cc274a50975bc13a9392b2c6284549350e65c4a495929e304910c72ac4985853b18209ca064e86b2b21fcc197d0a22dc488c12869395e2764548f064941584508650e624c958712c653cbe8c50c7304c30af4dc0b32752742c4e426e85a824d51345c27c5142a28aa76524c31ca2a44fc9d11253c4fd0b13524453c8b12b25c4994b14a1fc27e4f44695f1865145484d8c531c50c6287e13e29c890e517c3251509118a30cc14ec3f854a1613ab7854a9e22a274438a918a2955749c23c454c312e53d170a51822dca791734d07)))
(br 132
(br 123
(br 147
(k 8 25 0x2a4a95fcc10ee559232861644a9822343e85f28c484870a922c264972842d8891224f4c92622a4489552de534b392b0c12ac305431434ccbe95e294284a70c09424085784387514610e578972842848114e274488672cc2a451c9e8752c2614909232ac488a513225cc50af2dc27e102b0aca4cca197d262668614ab1422a41dd5f0be59c778c9ade1de57c51ad62c2a182acc529450c5194e1924ccaf0c12dc2ac5396f334286b184f99294a761222dcd10a71521bc3f95b29a2ac948c910253c9884d96e344d507f13d12957cc914d5f43044eaaa2aa6a8ae9ae29eb78574c92bc2bcb08a92be1aaae9314e466c858579ae5dc6a9331a2c282cca193b274948c9266908ad8832accb)
(br 145
(k 8 27 0x2de152262608532862241a4c508f13a21c449852722545288b18a27e6484793e13a4884795255831ca716c29c6087728c1cc244a71353b1a22dc26d312564f8ab24a59ca885846d1920e63a8954a42a5391532766287d0be21c3047714a29c5b83a88f3442a4949161524083789b14e2dc9d0a7156294a38af8ea2dc1cc9f0a326c55c7716f23c23d5b13f324c72843242da5e4aa9925489511229c4d9210a33449290a2c229c284ab28626c988d129a2242acc110a2dccd0628c716eab891152678668a29512a627c6887b26656ca111e33c4ad6f29a554988772cc2ae3a89f34e2dc5188f2b25fc4492129a272aa891166262678479a2262998a9a5224aa885dd2b0c75bd4509128aa186383aa72668ab894a86256a295512913a908269a21a24a43baa2272a6933324af)
(br 144
(k 8 28 0x3020ee284ae9811661ec5486910a5ccab8cb2b6b189d8693245854f14f13e2a6afaaa1734ed412e24a45bc549532aa4fd431ae03154154c4e92530a5f4ae9612622cca11a234c2a4c110a24c5ad731922e6a18a0a7e18e16e5dd6117753cc498d14354ccb92927e16f575414ec54ca496118e4cd574aca79531521843e8a7142294bea7652454cc53365fcc08959a2544ac94d13b4fcad895a66554314b319e5c46592e1522cc284c5182534648932865cc55d3314132c2e6a1a522521fca788111e57c698cf29a35c688c96044a4a08cb2dd0b)
(br 146
(k 8 27 0x9986989da8e608c71422ba5544795b30a4193d09352c31d3113b4fc2be9d93f2ee1ed6333209f2ca0d2a398231cc89490cf18420ca113b2c69f85dc9f4c57d2ce51c478ab1de5a427d3f13f634528a74ec598c719e5cc578cb4a45858917d2624f59b165292bf82c8a913e624449593364fc4c8a4a629c857857982b88d70c518e19a31c6b83d93e2bc9989316650850a5234c16355c578c75945953f2ee234bf9330a9126a38578a5aca94831ea3942cd982147305714aca883049f1ae33c528a3b0255c538b72a2334a48c518e32d0b1651964ed43)
(k 9 39 0x2da145284c08cd18a31c648a91a26145fd5d594344274638a312e344a11ae1dc498bb94ea485ad3f2ee9e84f55328a9897306bb1e514509392c25743047b093604af060adeb9850a8e15c4084190e958284d7274af854a7e23c266508332c24f423d4302295e2b94b28e20c9f9921420934acc11412bc44946058d6f6044d98727e6accea562044ac932622245bd8f0a915e26d832be18ea38449464f8548a129410625cc13544aca70c91452ba0a6b788f28e508970531925783a9aa22ca895609f14a21c57a565b858d6f2662ac5394b1aa3b8648649264ccb19a70b1a569f84996f15e29c6498934eb9860b0a15c28c9f0c154c3248f0958c95bcc398913625c538c72d628d3d09f57c30633ace0a30c69596e0894ac538ab09e4e4c095f11e5445b8c935415eb495127258d432620a35749e9732fa53d474ec0af2ba514d09511165089f28e24c518a511e0fab094b3242844ea7626c448410c210e4089588150c9f89514e25ca090a1822dcd30c912603f5943d88728a5cc4ea9e4f44ac572962a69f9410578a327e2752b27c698b72cc5cc4499e2a614f54c255434ec4e5892f62cab899b1aa2bea089c97116450c6726235ccb09fa5652c9897329e2cc1e94509a16c349512e2584a189511226c4b8594a909619c2d99d12e63c648509465cc4489508f31cc109329431ca70c12dc2a485131354214d30b31dc678a199613631cbf88f29e32c4b94319e1dc459ae85a520d22c2428a7926aa83454927e4883f97f16e35c3b8a729eab95b)))))
(br 119
(k 9 35 0x256284479331271464cc9f27e22c0ea5092e21449a5227e2dcc89792b2584b3a222a4a492515656c14660a8e55c9c963224a88ab8af3244cca512244c4a421c0ee514a6a665795327a6246086095664849ca9156a397711a25c304558af27c2ac2846088d49cd70c956c0da5792954428a509461ae5b93a09d24e2dd3b2cc15e998549061dcb989310a224488631332cc55897146538244a324e23c9d8c9053a5630a939210a50f4ab8958962728997109d5544f84ed31244af07f3042ae9388711e284498a3226ad889aa2618539a6152688a99131124ac618b7182504ad927242668b289f82a4c2aca22c51a4e25cab12b50c27d332b653c9e8912e209d4e49e94130ab0838926133285492a22b64cd2104e8b72ee53d2b12e244b78732ce55cbc88b2b65451114b0932a4398d709d49c27439a5624e0e6959474fc4ec4d0a713a2ac690a11dc13e6b8992762cc1a4ab16e5c4c109930c28c608732b25446495b2ce22cb697b44529092892a764e91144c0734ccb193e444ab8ab1664fc9d913186a9839957242304d331409d55ca48399573243b89496e9991114e2accf)
(br 107
(k 9 30 0xa129c608a331c3d8b18ee235272e630c31d4910a2dc488a190218a6a85391254c478508608a18c318a28c7f16756c9f8182cc8509569e81cca131431ce516e0c2284c35943ba4e16ea78b78619821dc5b97f13e56ca79531bcb9850a9223c9d0325432744888f0e65cc609532bca284f92b0ee56c4797129e4fcb994915e98921040a4e2ce14e6182bd3f4aca984e895a7e6394213a2bc6586310622cb71aa16732cb489910227cbe93116e4aca988f30430c57ae61270a759cae8970694fc49c7504b9824fc618a7156b784398e5089f8f214253cc92a65cc3e84a932628658c195e0c12bc9f0cb2ac3052b0a329c594b71aa5cca99121461465095315e5cc558c31dc31d474a427225cc50d65dcb396f19a2344289110260c5b84495e54c304c716f55d11032c9d1223242c8810fe614728892ba18e60a7a30c314b744c4aca79210be19b30cb696b31e494a495728a44cbe8811aa03058f4a42f8674acaf97b2d64e442957081495652a639466814662a565584bade56ca3a7e22c4783044b88519a55d2b14e5792618a2bd510b7186143106458631271cc339132562526185b196608619ca17f2de4c52728e1dca492b31c0c11bcc788f18e21c618b793e18ea387d1025087710a5249742c44ccf)
(br 103
(k 7 29 0x494a887911a21424a99902224495812da5bc2bd610a93344949729a5148885792227e688aaa42504244a3a9227ead8aa95b31c9e8658d116e31d3104ba6621c4997328e4f44fd252c64c43b85798e2dc65a261126994b14942c192484af1124e421d2912e58ca590b1333144788116e18a668d109f1225482253334ca3857d3329a65cbb94716e204c288f2ba266548cd27a34cb09412a68983252331d4f)
(br 73
(k 0 0 0x0)
(br 147
(k 9 31 0x1652cebf8a52fa5749f94b2761644187b2c64f4728d5054a9e5354d2d2104b08610f26143a98113907b4f4a12620ea40883041a7a638554891424eca596b2f25a4a7925262584c4a426583988313e294b327e4ac2724ac39a7a618a093224429e31ca124a4fc438b2a5252cb495513327c2425bcaf5845286107d244408c33244ccd506587b2562dc5198e30c398912666093a14f5949f84ea76a3832c4f2424fc3287b14a51d5b0c703d9521dc9f031d7f27ca10c125c14263a5609e16e294398a327c599650cb2a46aa9e10e30cad8b30c08a65487703498e608de0c10f613d2854108360c9198e2824e8c31aa1dc48c4d89728630c598a314ab08fe2765049191309a9f853c9f266908c912262827a6593a16f2fe4e89f2844585095b12a1423f92b18226cc70a10a14f4908d21523293f04fa7a142a794b12e4fcad8c94a419a2746396e22caf8c912225c770a919230c3b89524656ca69591ca554731aa85831d413161cc9582ce614cb1362f6c58872c653cad93a304ae88110634457c418ab1362a41f9590e61525798e9e97d0324af2ee659311221bc608d119a9983387510657406958ca39252849190b0ea2943d89931c9083b8a128651c6586712e608c912262830d39355570308ca0c30f6648a115225413e3498a186598628564e8ab0c91742a48112331c4f4488af2765182d9aa142142518ee19a2445090a224314668a92dc16756c7f07f50c9289eaaa156a0840a620af5852115f61422c638a91124f99603f98e9e83795652c8594326635412a1fd3d2964844d8378b38fe66ca593b2be2c24c4af8d2139284408c71aa22498a56484430a18de2545b98b1aa64c458c70cc5ed5b1064e895a8e18a4852355ca7)
(k 8 21 0xa1252b19230a728c61a562e6a79552622829088f09598a3f8b28c314623ca994d1ca63c90a1618a29d49060ac220c5188f0ca53d5b066a76a8842c619532a24c4a49572853d10b44c314304948d52ba21c39a56252a88c326232429d3d0f244c4088d44419c888ab32625cad94f2d6194299492a228cab889a7a07f4ac7295114629ca1054a763043394913620c308a13149d12b24628c989211232a48987319a304af069a5655c479632724ec14a509392b2276548a71a60fe3ba4a142bd94f1311522ae628a71613024c53b29e91842ca12821a442d3130409f48cb19732d623cdf84c9a69d9534a547)))))))
(br 104
(br 97
(k 6 22 0x99514a995124222e5693b2262de9184c9822428194b11734c4d85792e27c5184796e1462b50710742c4ad3107349c454d5)
(br 123
(k 9 24 0x8f2844b8732d21f41064d9460932765f49ba62594a888511625cb79532b4454939661826984c4d5242254468890ca5bca98850fa2dca90b3524a493728a6042e93d2cc2c8691322b4918ac8ad4ec3089d9122a44295724412e5b92115a34c59a2e33c27cc914332c28a265232ba5ac448c90a1a8a9a898a925a448c13e64a6a9d8b8aca0a4a2a2254516e958b195a2a5232e259c448c92aa50ca48aaa765a4454325452766541683b092958b4ac25755309da62225410752461922c66d4b0931282724608931a53b1375541381cd534ac3fa423262a658d3b2e2584692fe594a6885132224ae93d2f659cb89412923256f2aa5155918d137224bc89ba5650d4f054a42604a89353265749e93b28a594a0a662822464ec54a4232cc09452ca938286a2a6a0e6958ad2fa49c5852145caf0a795a8a9310ca5844495e2dc5989aad25c415d791475244dd3f0a91532649194f27e5249b8854ac48d650b32343481714c4a295a57ab2122a08a99372b232c5ba1613748d33065216938a8a0e16e284c49790b21d45495915a4fc9392345ccd)
(k 9 29 0x19a023c39a624c9612d25790328e2149d8a91962cc4dc4c96924e3549d96510a2a4b70ad48403a99a579dea48b294941c3bc3bd3724c26a3a9928a864ab22bcef146214659471662dc9a92115a40c2bc77953122334598ad27e485332c256ca494f2764dc839512b24ad41115196284438ab0e626c2a86927e24424e2dd4129a50ca484fb2a1266682ba8a5842dd512a62a249cb093319a1cc1f4752a69188f12724422a5844896f2a648c9f93e8995e53c4ed0704eca994f484a89132bcc92b24480d29392b1271ccaf2a240c9d93715a5c42dd471263242bd4929e0ef4553f0cb48caca7a04ccb7276214698590d23a88927e5a464893455111270b724e9b89ba62484a988f1265250b02bc21cc91662dc6a8a92829d9612168a893922292a285796f27e498455271fc15e9d9712d21acb087f40c58c55527484ad9470af34c0ab286514af4ac2c94d27e56ca082bc9d92b504698610f2568a092249c9185593729a5252111526ea399a53cac91345c32c8193111513128299899aee55c8b8a8a4627e8882b4695594c448c89992122428b29122b2a08449232ce324be95212a27d491491495149196527a4d4ac8895542a29196b292a78a087b45c0f259cad149454448c94453717716f093224d098d22a54454a6e504a187f2062ad212bc2bcb711e204cf)))
(br 100
(br 136
(k 9 33 0x26e29e0e608a349332723694d44ca493516f62426e42a42242ab8b7a2e0a6bb95d33ca995e26e458909231134cd031322ee5094b0cf22e2649092b0fe544508ab2521132749b2da63815e9b84798e4fc8b8578ae15a5588b0fa6799a2da1228ba2a22e5382de4f4af9432c655c499390e2604a98cb454a795e18e2bd3f0fa3344dd5125214e6a89f22656c99a7622a2de2646387f2da1f44897d14e14e66a2e35445d0313d5944995b2a254c949861560a487a6795e54c6a92929630c9d89914e59863844a2a44c488cd2665b4c11292a62ca9f8c30fe61c4dd7b2da256ab9632b6116a591319e778778cf31413e9d94f28c2d230462a7e5542ac608c50f654c913021045696d0d21f46795711514615ca196d2f655cb0849302112558a199e2de5389492630658ca1a9e2c64789b8ef29e4e4b095127e4a53b07d54caf09aa2a194ad96f0fe59cb295729e584a98cf40c50c27e6049c9692f6575152c653c2bd6f2c23487f17723c4c8a12b6314618d545c4a40ea56a2a6382b42bd514dc958c71563043e899142594a999a44cd7)
(br 144
(br 107
(k 9 26 0xa718613a938491021cca98a995631e186b187b302524b98b1a5615e9f8224a31169d89d94e0fa2bc3092627ea9830ca318230a529590faa5a5214e488a9aae2140f6458b792928654caf33c55c2255111e2044890730256ca594933409d29c6195319e62a0613e0fa509591821ec5798e13f2ac419432ee26e81839840c892764ad3709d5bc37893093136569591772ac1cc7709d32c50c3991e5785784795a6382aa4ea0631cb89392b22ac3f88f2be4ac9f92710624ca70afa6e304408ab2e223cac93f19649c9d946044a6ea895d18e26ea49692e64e4c09551434ac4d5272b25c48393e0a593a5249f1825b4c08ad2b694849cad12240cc345456c58c564af1eca497b0ae22c2bd4331e5dcb993f29a20c21d2b0af4ec6284e9352525346788f20e4fcab256b78cb10e22caf95b26a15aa784e8b6a52545371815fc2ac9128626e6089d8ab23c8389da7e1265289d9063155314e3122ee95946073274aa85718229ca18a349c2bc2240aa9d93a5187d2aa54cbf8579534dc4e4a11371cc0ad3f02b41c50cef0c124c538a19061fc28c20ca6a769385198a4f9ee18e29c658a1181256568cd1433050b)
(k 9 30 0xef16631c0f66784e8ae2845315709c3f8872a630481a9e2ac4786718e11e29228c2859b177302998a9a6e26e26ea9b122a29a8bba76a784cc4550c4dc154a327c50d233dc33c99a7e19e8b95e2661332749f94b4dc3384f9262945190310e41c8b9362665384f98a56c2243dca493327ea995b22e8a8584c718221c31d1508b0959ee1f4d49ab14a286cb89f4ec50c4e54f45c5856d19b22a5dc639535644dd7b054d154ecab98328631c7789b16f294ac88b32e1fd6311740c9f89193933c3dca715926a554b68a7156454bea6657863ab63487b8072429150aa2a454cab3dc3dd59054aa624c4e89b1464cc81a6e2a6a88548f64fc2a4bb9de2665381dcf727caf2b61666783398a41c912162b232c4a42753f0a74ec2b5150ee638568c72bc29283aa224c564948fe21631c4ed3f53c4ecef0a33144550330c5dc04e304558750fe29d331250894a49f2d6579571a92d25649592926a4fca5a2a15e4a4509862aead85483d946628bb8604ad66c52907256116a79ad2b64fca19ee07b53ca58acaaec484f877ab61615dcb6a8629ac883a89d2c26185198a2ee574ab8c318e57ca6a5649499a761612850b11520e1ccc48f72662cc29ca31822a429e4f8cea5255ca696d2763dc28d891560d2b08a714f30c9295e22a2f90b32c57cb695d2b2314609572b653cc488718e2ac61a06938578c11b52b234834a9222ab186088a6845b58d1461123d867aa618e83883848a46a88349372c6ad8a99730ee56c4088f2961fc2b8a325629c9309342c31ca10cf1372bd0308b95e2049594311e4fc81949122284838a31523054f1174ec15e63a4e1570d256c818a312729c598a12929b8c10fe4fc478679532ac85a6604795a8a89b29e524b087d1662945084894e24cc30cf3bccd))
(br 148
(k 9 30 0x1820fa1ae6086095a2a4a48a707d21c49a0e1822a82a9420cb49c4107f2b2a986093b5b45954f054a0e3d8a19aa0a312626456a0e4fc609862b2578ae8b1b2a958928a10b23dc4e8e51531845499b29458d7126651429e584ae9b1342939332c62c2839590a128a6844295931c24e4f4a39531275149d14f4cc35b0239431d7114a2e23884e8c33042ca5094737e6b4b99451aa54cb88c13dc6786583053b29e21c659370ef1ac9f0ea4fc3822096119964565038ab2c08b08afaca4e893b5a30e2dea7aa61eeb889398e24e618a294e2da4cccf2bd2309fa7656453c9d9de24ab189da6614eb68cf1ee52ca484e53735ca2aa20c125631c3099128e41c2bc871aa56c53a7618e2bcae9350f652c575372924acb69ae1463044dcaf266c08a2ae20ad182838d72e22cc9194b14e1fc5792b30c2642bca916629c67949322208154c115633c3f95310a4cc35cc718a1ec538871662a4810c10a932cc8a4e8a89388f32a5084510253c209273027b89d2b2264628771864fc5393309328c5989393621426c9f88f14629c6187bae6564c70c71f4728a90509ee49c658a9146394a50d70a50ee5649b98e3dc54a9233d0b)
(k 9 36 0xab8568e666aa65bc478c7123585511ca2cc519651aa27c6185515629c6288993a06693333c838f754c4f8b31ca30c5191511e29c558d50aa3144eb222a2b88c28d226a528918824ac5485755113758cb887712619e0a933caf44c33d3d0b79535c49ba6622a838c50b09156fd3b09aa4a6b83dd614ac618e21aa8b813e91a765849e899a261ec2bcc3044cc348d17045a266a8899174dc30d030c30c345cd711722a29c6295d1864f4998a94ac9102449d44cc49532c23546192b53c30c2e25849aa46264ae86122e30c9115259422420a2a26abc84f4a395958444935152454511caa289a8d51812062144d4af06d3dc2bd1313b41c91196594184e549c20609b9ee57a46a294d2964d449d3b27e51c23c4e90327635455a862c2ad809f03354c3a98d30a7b9352bc9da46528c08a541c0af45cf753c2a4c517f22e54c6a8750d64fc478ef1122944f94526c48cad8c093549c7798618126a2bd271ee6b89daa216524e4ecc098d29a112aea466b49a951312256c88a9b0a2a4bc8c322e668930cd49416f4f492a4628a244ad88f2a25fd372865cc669852764aca7a660c5604919532fa534a297127e51c4787511254477857a664d45989f126494528cd44ca113d0579ee54c2fa2acaf2be1ec7289d2a6354a7a56256a587ba7e0f630ca311740c2ac8ba8e22e3550715356c910c714618e6b88929e4088a98a11715e27c7b95307d18a35d2b2b253c838cd2f2c096514a9b8294628cd1664e457a2e41ccf04e8c715e30c35ca55849d8a9494514a78d524a2da514f70f627ca99432ca51c51866a7e40c9b8c528409115e26463a2a604a287d14253c61a6a41c9f9435440914549b99a2bc288d51424ec958ef4cc1252844ac5094a394c318a2cc5489129e3dca895910245499a16a48c1))))
(br 136
(br 153
(k 6 24 0x9d2264c4a492220444895139275372ca23433cab1464ac19c9f1a627e538cb0ab31427cc12522721f4a109b354a993b)
(k 9 33 0x1591172cc9593109d15a6193d13e22e698598d318a7784b9ae18651830c8aa724c43a84906715a15ab785d2c2678ab1ae26eac95e12929e5784e82569fa529d95909753cb189496e246a89862ac31c9b09d29e9b8cd1390a1a5648d172a65049e935252214aa89f12b053a728b9232522469ba7609f8ced889f95312255c21ade66c3e9434c44fc1d4568952bc4f9532524c46b1171224c55b13f2465b47f0a70ea45cc087d0fe58c3595b28654cb69a616e2b4ef13b19a55ca49315651508b9292b24c44b95a2ac9b92626248d130ad1866b8274d32cc26e63835cab14e5dc3787b4ac5053b07b4a435d5305b9ae4f8911a630c4e85b923156778b3077a462cd133149911514e5649b92322e6a844c8195e4d44992110223c2bcd72a6594ad93b2564a4a591514e354658b71a64484589b27a2729491329e2144e4539861464b87f2f627a545032ae52c4f89e92b15e1ac3989098615e8b88b8fe21c6685313658c2ae6299515e4c46687f2ac8994f31c5981fcd718e27c579392dc56858cc71314a4408ab1aa27a9d88913944c628b316e56ca887d27414e146629ae26c8987f29627c568b324c13a3152b10627c208ad2ce2149d91712256c9b9131361fc4495711625c558b30d72965b9de5084845b8a135c9e9230f215e0f64f9534fc418d52465a4a895d0d718a2dc9f2e25ecb1943564a58d30d731c95835caf26e25ca58d318e348a8b0209eb6851ab62752904c9ae4882bcc095d2962452b16e3f89199a1de6184f53f44c53435d3d15a4846192b15e1e4b4a2e27e27c9489b2ae574578d4a56604b68d32963348992618e4f4a096d2ea534af9792ae1d4aa89115e2566b8cd2061e4aca621792ba112caa422dc409812da66435d5927a3345653113a354a98c713b2644c42249f9732e2574d74a412231d1748c282bc989262264ac92313a7785b8ef126618aa96d12230c9d9172ae3352b454c1))
(br 96
(br 144
(k 9 26 0x14627ca98b7179284224812564cc5598a2b4468a926230c57869065a864fc8193b126156585171364ac8385689393e1c43a9b933255432a578cd5e44996d4dc2c81a5271e43bc93a623122aa2aaa0a6e11ebe96d2564c457c9592712e28c4fac21246287f16e15f2b21dc6593b2b42a85d18a1fc5b8f26b82bcad0ad1e4be94120e618ca89b94b27e56cb996d6249885937233aa082924455c9d90326e4095309f95e35c2bc7f31d1513f2964ac4d89f16e2a4b98479424cc9892718e8586b84489b1a44994d1864c49d12721618a6bad211524c2865495916e24c3ba76142282aa92b15250c5642249f16632d3711e03aa6e3c83a8d2224b492525645c2a246a764cc625272b42b25bc54d793124483495a4c4b68a1394af0a315a0f2578ab0692245089d052112a092224e2c8568a315e42c9592709712615c58c5793e276575534dc2b5690399124e85098e12632c2a6aca76274454690aa409ae7b8a08bc9612de5ac5096d50c18a9bb0a6b4ce8ad3525b43a88f16e5793f0696244e88316d4ac50d534ec28657ae641cad8578ef15a23c698832565043996d18e1d4838f713a1ee4090b53c3d89d98615f2669d95b0af4dcbd8d32964fc93027d592a61fca78c32da578a129615e4b8a918a23c4988113a56c4190718e6583984fd4f2de0e67b93e2166389dac649c454b192712b1ccaf1412b20842896d0720643c95b2561d4a315910450cb992b1ec24cc313b2dc4ec65851ada408958aca76104ad8052b693ea194b13b13e52d8909354c6194114b42c33a20b1a568ca98528654ca796931a5449d35d29)
(br 152
(k 8 26 0xc713f35c2b26b9712564fc27e4a9592a69d8958fe15a348959370771e4931528a94f1153bc54461a4a12635ca10730a135c6687f13652cb88b31462dc5c5731224ac698459264fd0b0a125632c77a4615928e6ba061de4ecb990319642c66a6612b24e27e638949ae2522b8932761a41fca92068a937094a4e25c5b8ab2ee4dc5693f4cca79250da3949195e07348d533022a69489912363c9b82baf604aa2856a8625caf29e2ae246ac8ee52c4953b0a14fc2a24d857a6e57c9309b4ac48cac93b3344ecd70b195b2de63ca9a761364995f13b55c2a59913b3346b97b0a94dc2c8959372a655c811575c458c57ab2332bca2a29a22ac092549c49c9d841aa6658ab8990b3664959ad12a284349272444a44ed3f5a419622ac09ae2a49b93312b26ca897b17b49426d2324e2b24893f42cf7)
(br 148
(k 9 33 0x4c93e5084f54f26cb096f1aa2ac4c8952849f937266b18772b619c3a9450b287b0ee25c579426194349c959732b21ee15e18315e4f99916ebf89528a1ec2843db023123ba4e6345152b1022deb888398624e33893906918a5a4a51c0a926e19c5b95e328a10ba2642a4c516161408a448621524185087b95e31c628611aa4ac418b71252646d12508f20e4f95b1cc3dc9517f1062bc27d4749c224750511a9314810a29021843a89512b224a09532b43bca78b72741d4c29869d80f615949c61a86579450fe2044e89d95a4f8a293b1122052b15d1d4b083488941c2545b8c32c249ca095120e52cac8811de3b95b09b20cb8947454256514b48633365ec338832964fca393320e7b97121653c264c324c14f27a50d2312e5ed271863dcb888320e24c4094732c28613d2f250d272e2624998bfa8a4aca79512a631caf216918c312e2765b9852c224ce5159081089514575592f20c51504fa4e50c9b99622a3484ecac95a4ad2502912b224495411aa14522493071604495790ea1ec5507b126208a789326c4ec990a592685820e9eace4dc354658c2a6eae83135a2cea19471de2c2958a29812549d8a31454fc2b41b5814941b4478c318e32c1ccaea9e25683897146254a393f5c4a10a284f9414ecb69792c628a6a87b2161a5151322560e6a794328441cc70a130c42ccb5cc216509152565cc459252dc195114ae9122b4c096d0955149e8b7132284a79532bcd7)
(k 8 26 0x56455834a2e354154c72de0e6778f70f722e35cb799a4545bcaf1225b4a294f31208a8b735d171521324e85928e27cb68912b241c51d131473dc858778cd4cc72a6e1426187b8af2965b42166689924c53d3f0af4945143dd6f4ec99a560693dcb29ad27615eae8ae90217f1227bab209b3dca296f19a5495715a1452bd551792aea387ba660c7aba244ac9120c4bc9812ca20457599189132348ad35a2cc1124f88309f5e4a928e42d1504f8d25e4548669370aa264b695d2844a8349ae2cc6a513122628a28912162cc2b84d1864ccac95715e728508508d2394d68a922a2c85083f93b1dc136509521224f93a26e8a95e5845086d10612a5694713a45c638b32da6b4b48448f609f22435d59164564810515152bca909715e35ccd0af2ac514c30c3394cb06f40d27))))
(br 137
(k 0 0 0x0)
(br 76
(k 5 11 0xc248c9290b14a51c7b8c25bca789f15e9d89194e2821a4c512624e6a8b3)
(br 144
(br 84
(k 9 29 0x3988a842a7e1ac4688714f1fc4ed170ad56c3988198a6385794a2244989d9de14283821429cad07a1643388320e18c5194122e4fcc709889d18a638a71422b427caf1129d8638af27250c518870f65fcaa857a622354912649cf70a508f2bcb709f894a4e3143397331d0b26624e2869c8ab1291ee0a63dcb69490de2dd3714a1fd292925b4ab98b2823dd4f15623ca983398e15a5395e56cb887b94f5542bc39a621ee418a7a2e15645d73163272839960a515e4e84f8fe29c998a107202149c892b642c2c857889252284b70c213e40c2d95531427c6290e1150831a53b0664947790716e28c2d90b0c749c4493314295898ae23e85b89b0672bcb30448be92527e29e9988d2825b4ac95a4544dd2922e2acaf09b95eab857a060f43385920e6784dcc524419c4e4c50c558c8189f8d22dc678126ac92729e4ed872c65682189354c1269f9061269583392b15324c4aca704b084248a111e5789b81cc504652b4af4cc2dc5689308d29c3488319e4584192711e22cc595320e4dc6289119e558284c742ccd)
(k 9 30 0x1ae3947310aa48971024e9b514a7b85909620c3098d16608915f35c8b97316654caf1531648389314e12cad883156bc9711494cc4cc9f0529313027b8ab2665b4288812b42b46b89f20e42d5132c4d85788d0ba1a43a96d0b2106a787bab62943dc4f95314e52c81883246bc92731c4889999a0529ae26c35cb75244dd790822443985299a16e4e8b0a4e5c41244e956628938c08918234af11e6598512e4e95d1466340d22a657c9d5f43b94f2ae4ac519230722353110729424e558c227c1a4528ea2464cca194e2625983485295d30a584a995e4481c89f097294b70b71311a49b3dc4989f8390a55c44e98a24414a628893353903155b14e294b68692f227ca8a924c49d92719a40c579392a6618578578939331eca196d1364fca895a4ac5bc9f87b20e50d532821561fc9f0f72cc4e44189f29c31d0b1261362943d98a15a4e456d3b28c0a08d26392b1464e89393e3145c4a712614677853c9595a1d4b695e0d24b829cc7294c3022c4f8d225c4994b28229c629961445586d2da28c9f8550578731026586595624cc39392964fc5d0ea29e276b696324e42c5398629415a1d8ab09d6141ccc509d1442747d07528c274af0af1fc5398e0fa23c4188111229c3f8a513e42cb735d29))
(k 7 20 0x2945093913b4543d87f1cc454cf28609b27d331ca4e4af0852dc285451de18ea78c08a149c1369da0e262284a29710a54ac418e529e8584dcaf05087ba7649c538cf1464d85b14a0e65794f31cb6a8227e498394af24e53c275231261124085799e1ee838638e542c48c57ae2112174559426587b85799e4ac5096613126cd505084ed4141d27050b0229c9b1de5244995919e5c4c5))))))))))
(br 136
(br 119
(br 138
(k 8 28 0xa485796e5a49a86709955c6a5390a721c2de8787f60d2b28256c272ab9a226ebb93f09543c3889b91e244af12e354a58b484c9623542d4d307f4e4355771460ee1fc338971e44089126c43c264871626184c94e1162c43388d13a43c29c992dc244b310f2be1d42564e99727a5f4bc88f28256c9927e1361d5371626084899e9882dc9f9324e52313910e908538972be55ca58618a712e5884b9aa2b6789412422acb394956443c4acc326e59c678c52722b52913712225c438488c35dc419873263149489494e48cac8ad2a222cb3a8622458c16a30d490f126e2ba4487f304306a4aca25456a5609f305991216545b579044982a0862a720c14ad81060a6e5842452b4c40a32d4f112e4c46793f15e2b461a6a16a3556915127e2bd290d5564d70b0a56554ae9410c34849e895a722722649eada2729181a695a9250cad9412422dc6787f2467889193927a43d591aa2ac35d290a752c2dd3711625d17)
(br 103
(k 7 28 0x26e5a85f0ea2545584c92e9896525248c4486984092e4344789b0ee8988b03a92113b45c9193126c26a6993b1124889c96a5884dcb08532a2434b296a4385688734406925e27c972261fcb51a623c94a1216a0b54fc918b144c27cab14e6285bcd33c42ad1329e4342185326220cc18871164dc538bba8658c8b96a0cc2ac572821ec9488f12626c4f9ae2125b8c9)
(br 98
(k 9 31 0x8b959132204ab93b0d24887f22659459986584a982722564cac645c9798622ea5853a765843b93a22c5bd0f12e0a72743596e4dc558be85b8a32a62a6698c289544c992421dc44d0d2c22ac9b87d2d434c51a522c221a9c895a921cc9485b43495b16e1dcc31569d87f11625ca10b72240991fc4593b12e698699222d4b119213e1124b9820b70870fe5641e9461dcc310f2042587510f27c13a518fa4ec2dc9716618330cad86921e2cc91116224588c91824dd4f01fc97a7acb8b715628c879ab055aa20ce24c2893b32e1b49d2822a265ca09992b2c6afa2ca2aca7087aa62ad8307312b274aa9715842e2a8af213a54d5b0c30972dcab83fa7e34c55ade0b754c2dc4b92f0452d4c28950ba4c8ab116186518910ab1d53909d15627c5b88b44c28c558d325e9085b8ad946286618439662ac1326994e1563882dcc12242cc538691162ac508c14fd2913f3250913701cd2d2d5530973544f8a71264345589589588910e6a89903626e1ecbd9612861fc9f88624c5590914e5648695b28c27e958c114e324408972ae908ad93f22c4dc95a7613e8981acb52b62ee51a5e16a8b825e399461824b8b72723244089f4a4d7)
(br 148
(k 8 25 0x13b14f1125944a8930ee2c45bd1713529c5ed372bc24c59429cc92424ec408ab27444a122b64fc848732cc43ca7a960b329643c3b88926e9d9170ea594d3053caf0ee24c598ad2da61453986788699aa29e29e9596f15656c9192f12a1dc5893714e5185885395a1cca79370ea22484ab21aa98830c354429172a64ec438af0790c3654f110263cad89943c9d14e5644c5090ea224b70112a988f13e4242a93b16560c278a1324519432bc3c8950c2204284c313f354789ae1932bca189d2f634c9890922c4246a8a71122546b92e1951623549f8ad1425c49507b35c369a30d65ec869512ba3244e8a12245b8b313e52ca483515a5b458aca0d529235d0f0ce1dcc30519ae5749d96d0e64b4bd8c915a1fc4a9951562cc4f93116252c7509594650c919bd3025b49d8a1a12154bd931095654878b3186578224d534cc1)
(k 9 28 0xc30448c91553b29a2641862a87d2723244c88a102ac8242648a732a578a32b22d44c86129625c9c8ea15d4ec2d52b34c4e5650af1864ac9513b29e224478ab26e0aa6493f12e9a8ab9aa26a8989d8a716e53c5584acc125c51869986324afa5e09114e60c8b8d7226534569862044b824ab22dc29cd30ee24ca493a53c3488f12a1d49b8ab2b226c6b9321a628c8913919530cd107309930cc104c93a598a48a732a214c285384e92256cca9132d44a8d1166292499551562b4ac8d74ec26a87992324c90ecba9132ae4fcc68a30e22244b93a2d44ecd31e22544d4428a71665841e8771e21c45bcb512a082689862722a829c7515a4d430cb510a25c1e89515648847ab22dc6b8c12bc1e2898a329e124a98524c334430cc115658443c539aa13a44853c9d324ac8d71fc534ac89192f0af4dc5692b18643ca5881181274519a21e22ac9909dac643c958a329622e619822ea4ac164c334c30cbca6a26a07a579921392964d9aa58a7a1822d49a8d50950349366a9350ab26452c9c9a2159354b709d30cb10692962dc5188f15e2745994e16ab08409ae9882d46193a2de8984ea7221ecc8619a22ac51861ac227643c93060aaa908d709d324698618a71a257c6b8c91562dc2d45389512e35c5b8c12bc518d34ac3048913f4bd09)))))
(br 135
(br 132
(br 148
(k 9 30 0x594629421f43986392e154b38d70b332c678930b728c3084b8e218a4f4c304b932ad854c9d2bc28425c9533a1f49586b4a112a25cc50af11418a1f45d11e275a90c26080b230c99594da8951944ac790a11864286953d29a604329592e25f4b289e9824acb52c20314b727e59c638da2bdad16a0a2a69120d32d4638c31662dc5081ecc11264a832c8918e2dc598c34e416e4a8c25c42c8850304b7126b789510a1cc5a8450ba56c59897314214508f233d850952de24d5d0b19532664bc518930972dc1ccd708933c31d2b1a65a84498227a2644d89f194194c305a8932843286a5c4ae84c8a12cc2ce9e8d71125c4aeab61812c26a5a532a28ccc87511e1f44d8b3186574450aa3125848515d1124a84482d48918256c478935bc5984a854c89276544639592e2584b525c4f4cf089184ae86990ac282549d1a60fe6086519eb690210a61cb98d729e2cc458551421666295d0d71d4608c73242e2ca97b18e58caf97931a5a4b096d0b7296a695d4c412b1a61cc9f8c727224c6488710a2cc6d5944a95d0f21c4968b51864c4d5)
(k 9 30 0x5b89e82aea696a9885f5315c49d30a564ae8628931ae23cac9692965c4aeaa613a4f53f0c993ab3854c33cb309e9662dc678d35942dc552ba5d442c4e91e28d2f15325454d850618731364e9592622a65f4b195127e0f4428d719ac5862b0a21c9d97529a5aa921492745b8d712655c9e95d53c0b7aee25d4b29e2bc9f93a3055505549d0d74f4619752d56100892de978915dcc39572ea6157d15754d490b31532d433a7a35cae95916f534408a310e11ab08ca0b5035d7153c3b93b2aa6084e9a26853130a574648872ae59ca99652b2224629aa1670d754cab95b524a88a9a7a6d44a95d262554c28d54e45bc8598e27a13aa996e6288119630c9796b2765a4ac97129a13a98955031244ad85a9712aa61463ac234c114930264811162dcc298127225c2296a31ccf0b289d93f2ae4e85d1a662c978852722dc4d90b2d42d55314230cd109d97129a29a998912744395b3166042750b08134c2744899e16e9c9661422448f0c716a10a4e9461612746387519e5789989135434413a5aade5d45bc9513d62c54d812aa216638859aa1aa274c53052d08318621c4f86310a1cc1490d72656f10e65cc18398c72541896a2c612ec18992e630cb71926284f45728c4e4a89aa0a33144d96134a254ca85f122614ba86504b8a32c21ecb70be5a8730ae16e304d509f3446b8d319a325330214970c52dd3325e1dcab93b10e598b381a4b796e1cc21c970c130c30d61063344648712746b8fe18a1711ccc70994cc2746392f27cbe843ac232a4885b9a21a2244c32ba18e6a83f1922cc2dc54c9f34c54ccd0c50852749e84498e5185a86698e1cc31c9704093e59995146274244d51923a86a89d18c11263abe04f54c639813725f4da9850c659ca79752ae4fc6a9831814b49e8cd2be60a160b50813043049d14255c6695325c649871ae4984f49c8c909925c9d2bd2b))
(br 107
(br 90
(k 9 31 0x6a8810144894a43d8392721743a8791544bc618f152450818932302b793f10e20c3587f1a9594890fe54c41ac6574568c30e2585290f22044b8a488128435295aee12a9692f0c32444f4aa83c49993625549186664408712f22b44b8792728a86a8ea3483049b12e28c398710f2244638d5272204618c51324b49789ca9e18127228d2b25a4d46a92f0f2cc855104186948d52ca584aa92d2ba4d43c8628991a5950811e226a8a88a9822bc3589484910e048311861124d860b321c44a824897314224911151e47d13716e28c4b91525e2bc9a8793340278972256f0e61829995d1e2584618d54a4488b7a5e5d4ab95129a4e4aa92d5644a41a4751029884ad530671322043f9530b722c4b92f4cc638348a999a12b264c70fe398564c71364384ad5324425ccb1532c64d4aa931196454ab89125a418b184c8fe244ab9862621e4aa9372b2614228ac9026aa161594cc9c87925a2649891727664cc18cb26e27a2187f2c21ec2656315a12a3c497983122578998a621c4a48316140ccf)
(br 87
(k 7 19 0x12926632c5b8934ac3f95917515c9994d2624b49788a88a9262b44b86d4a42483d98e2524c9821313344a4930ad4ccc1857206224c496133c4d4679224dd5519a2628a8aca6626e4c9653165749692f2724d4428732c24a50113b081a6e808b68399394d52912205745c4dc7311e2069d9330fe8a88082a869224c70931154a49999e6482069b8ea5749c92f2661fc4d44aa52214a1)
(k 9 33 0x24c4043248911a2ca50812a608ae1dc3a87d2aa224489264d44a4c528d29404c10e23249984f0ea0ea448aca0642c8a8bc8b698242c2287125c348a887f1124dc6f07f32c1e44491a6a82b86521c4a561050a5265c278910fe3984b8920ea0c32844687122a244438c928c1866a92e12a8596123c314851371154a428d2d09225cab86b22e23c8b01128a99129a4c44a8488ea5243f8391151e41f4c33045084a996554a32022148596118a40816440895194ba88d2626549a83a9371464e49a881284aa88526425c6aaa6044846a2a324c12724d44888712a26450946584428c50ea1ac3990b2a624c9b09514245c2044a93f4a43488093213128c9b25a54c0f26a986214468818c311a6485198a42c3598e1aa07d2da534a4955304265950fe302a7894ab22526592f2724d41f4a118e51885122788129224a33243289b2622041822b8730d2204969312b223cb09531364982051525e4b49c91730c4b88a92a22a4289a9422564b49884b9154a4398852ba21c31ca129e4d50b2aa22a42c91044a524c8448ac89fa528a955122252619e25684c8518c926a584b488d4544d90b272192c388598e5d43c9010c12846287f3344a46a935094828c65224c10c51025088d2aa2544a4284893541466a906b7851916252149224aa93126a234a34544b462a720d54a55d0d52142043c935334b085bcc111a4d44a8d510a1fc50aa622a1122de4c8a11028089526a354ae93910a16c8f09908f1361fc5082d92a3146a98222c4a5152ba2150b04aa2a788ad2dc2644c49a8e63c4cf)))
(br 102
(k 9 30 0xae2564b8a12765644789e93b1955b415ab29950ae958b2afa57453ca9a9a0b754d330ad2a635856ac22925357512f4e50112b2d453c2653729a040a665e4c12dc9c961314788358af11a2845682996a638ac8a116a5342dd4f2c628c9c8af169584788fe29a53c15954c789772ea3252f4f4b116326e5a4b795b296574a797926616eac9892c23250b0c7276216a7a6a1692d66a46499915a2c4c097927e624ca98311e56d372e257cab8cc9922443f96734e55c4ec7316a2669b85babe37e4395b524c08b115a30abc9890995a49faa6157594589534e416254c8f12eac89bafa0a31a2a4ac22762c6a982c58512647847b1608c2b9712721c4d499110b5e4b99b50578e6958a9b3259c54d7d08f585350670955b44098e8a861c4a9372ea5f4648c50f1524564b32da2b434cb70f162d2f1495845856329a31c4ed3533c52c30cc70c715e19e599a33062029c8ac96a1594f45a8aca72588b78cf2dab1a6e0b715e2c69d8973065ac568b127a9ba2a29658c508ad16e59c9f94d13d31ca7a6a2ca788599592d2574a49932e658d5b069166132978a11862c42b98a8b88a88a96912a264518ad5bc9a86790135a2546896d1ad1a2858bd8688b55251517509b15cb703aa9a2649d92f23c15c6ed0329e584a68cf25e9aa6e16126ec689712a304cc92b27e53c9e94d2fa5742e62cd155248113727e9c84556f0af33c8094f31d31)
(br 97
(br 152
(k 8 20 0x5653b08f2768a93a4d4344d50608a352cb1a525b99b094a96b584e93b2062524ac58469cb12aa5649cb0666cb753c304418a111e254c70aaade524b599b2b23589d97b18e9f82de4b93565d2f0608b48c74549c87926a1c46884ba5e4e89119c13ab192d272574ac8572f652cb59b71a22449f90e0c14a45a9262965643c92f29e5342de8a93231c6a9495dc18e274b512920452d152aa584ac8911a211e31c9908f095ade23d292c429eb89612ba554468811a2244ac86310e6a8b09291aa49815d4b13258ca48cb31e5649a8fe16e52cb59550c62524ca5e858b089316a26a488489aa53c589491420fca684e932ab81024a96e19c275150608d26a84e94929a204c595d3322655705b9aa6989589521c554af16313a284a6955169354ac98e0be93a4ca6a29e2bcae963132142a58a794b4d42dc8725e26a329494a501)
(br 177
(k 8 30 0x1acb38c70fe4d48b88baca52c85885a7e4f4cc88bab21646494909a83d1322144f18a254419a72dc2141e8fe1cc1eca303d10a578478e22162bc3f88ea789f0ce52429210c9d18342cc706f59cac80ceb38d342d3f0c715e5fcb396d37a564a493f54c4fc9e8d606287a9e9490e29d8218c516a1ac3f89d95e2a2a48a593a0d67890e94894854c914f4b797322e654c09612da63cac955454252c0894ade254ae8b797529a52cae8f1101604284bab2a16a418ad31c48842d7527c1825ba2a22e142404428950e63595e08a96e52c9d1025744688312a1cc788910865881ac4a9291622cc3396e628ab852c9d1325bc2f89b0244297d2a65743985b9023f84e8d11322448b857a0221cab8c51623883089eade5dc4294b12a1cc789672ae16e4384302b50b1acc71015b42525ba2a10a6483595e2164c8398811fc2dcc509f2443d0b710e16e409811e265c6a96f63d2b)
(br 157
(k 9 26 0x2daa792b18e5d4c79772aa534ab9170b120213ac3a9e544b99692d652cbf9b71a70b113a2b88565d2904390153c8f05896eaa8aaaee3524f4acaae1920869ea2e2d24e4b68d545428c2449d0a31225acb116620d2b12913255cba8b12d228c1b4871221a4418c91a66289c8b696929a54c4331d8329222e2560b60b214c4d8ad274a6a9e5b895aae45436e94afe29e6385cd292ba40cc79571925348bb2e12e2c4959871a62f86a84a4d530a45ca68ae3243897512a4784a495a9e23c4893eb7828c9717f2dc47a5e32e23c2dcaf19211e8b9150af4ac4189f18e18e948958c72aa27c5a87321c4a4809550b793a8aa9213627cc51ac045354628952ea564aa94d26a3259737e2524fda712b454a483c9970ce32cab8ad1424fc488c1192bb84d48f27a8b84790e206c38ab84b895aae2384ea9e23c4a59722e5784c97530a5cc95961122304508b118a354b785722e25d2d09d1924549488526c21cd306527c93)
(k 9 35 0x579292ea2c4b488718e2a6ab8d515a544a692d1390ad15e489912e25a46495d0c924ccb82452d2c43e96d2b25245742b22d69a8d29c9692ca1424d49ca9a2d6de822aa61855bcc495337a5a4b895d1e23e81aa5c539274499652a6b68c105aaa61466297b2d6a4a520d7acea4a160b12da2bacaa522cea49692ee1c4acaa215d4d57553c4a42e612a3446495560cd393a1fca49711225d48183552954ccb95d2a2a78ac9a90c240c43897aa6244c596d19229a9c9752ba8084782f64059537a2bc594b14a44295d53c2debdb1635e308ac9222e6b69032ea8b8978d60479871aa2457b53c3389f20666c7895324c25e54d595dc45c2652f55c162948c92a26284a52f42c9aa7a2ae5cc5941955909e34cae95745cb589496b59ca4858a5e31c2c44992f2ba1fca78a7ad6858a990b292bb8969220b14b5550cca9ea8858849a5a62a7e18710a324ae9691a6949952ee292b68912aa55c4fd0b2a24f42f6a794945d61161454305952f25aca894913e5a4be95d2b208cd38c738626a3893f2ce9486522a5d4ab9012ee5349c85942d634ac19b36bc525930c12de69c639492a25adbd4a4594851c55f4b489eaea202ab8c1a7232aac89f53c8a94d6a4404912aa29245d2f1495b4b0a960b715e23c6a971030a52608f114657419d4b457a523c44f8912eebd8b2894aba9a88ba065aca582c4971e228cb589f1aab38404af21c405750c131d4f09693930a4f4bba9e31d510148694b4b09751aa6286b02aa9e8595722ac083558315e584a99ab1e2046638cb89710c4e56f18342c2a2c18b118a52ccb8a596e306428931855bc1854e4b0946e996b1bf1cc52439a1654c2bac184345c4fa5255d2b))))
(br 152
(k 9 25 0x2ee274c134e1743993516a09f2d45d5491495548a9354dc9c859aae1fc2d56104f8979663b9490fe20c1f44dcb355c4585713725ccf13708f0cf27429af25cc53d4927a2b24dc810ad4e4cb09d08f08116224982344274752e24f42745899e27613e8a8b512a4d43f8511331d423cd3095122574b885d13e5646899e3485b9374e426e5b8d1216162678a30fe1d45a9320cf1662d47914242c9eac21822d49f87f080ae21b4971260fe4f8731371943a8ad0c11494549d11e574508d326a9484a48a93a1461cc4e8a142c2b42dd6f21613260a021326798e4d86790330656cab8d31a21fc4988a9611424a4688a318e5a8b721c2c45644b89f96a5acd14549a92f1429b87f0ad24c26656ca7af25a44cd492742d44dccf21c4dc4dccf55c5b8585150994dc5089129a55cd318214922a0ee2dc9513a9b8ad0da5c43993509733c5992b1968093d11532e4dc9788719e9485b8d132e16e6986890e24c25cc12aec989485a8aba6a454aa9894dc25d71256c08bc92957458c6984ca022065095d31c2aa4553725631c5093d2ae9c95e2725dcd5)
(k 9 26 0xb5224182588b51ac1acc50b534c28cb188f1a6948c910e1821ac274ad31c0d115c8a89d0f268d9719731c431932ee18c2189d22a162b19572dca9ac6a99061cc4c839aee55c378a992e12e5886294618e4682dc4345c31454c2f4bc25cd112d40c648569a61294548f13e13e16a6389d2e60c631cb715325c6b18f18e1066089d09d1a44f8710c734ca693706940c3048f10126e274d115d6f08f0c8a2abb862b2e6dc524c91a65853308326634cb089d0ad324a48b733c23c13e2d503256274a797f132324a9a6e55c455170e221c6792626e52469d291334bc19c93192598ac89b8cb2924e5512fa182498be99e2a27889e89ea6e8b8ac95d2c24b4b48c9081a6e325512924e58513d2725249589e93a3c5351832c634cab9350854ac6593f060ad29695d272808a992d4cc33cc70d30cf1822dc69192192a992f1370973052b0cf1a6428c198e142b68d695319e4049595b25e4a869962948958c934e23c9e94912b31c1a2a48b314640c5252b09aac65255127a08d54468992162aba6e306324c095512b5a4a4aa627aad8d48c198e9c861d494ccac8589530c12dc2d4a49a621c6789b9922a6638c3ab294a2a13e12e4a5330d14b4468658544949969b894982344ae8972c412e948c9132244998c11a29e84a49d1fcab88715d272344b712931c252518c91a231c2989d0c91822c49b97527e544d98ae25c2c442842b7a274ac8c14cc1fc998d113a56c788970864f460aa655c489032242c49488d2ee5944ed5b45c26e60cb10a655c438850c389d162949373244a4b713545c60845cc11393442187f10e5f464a0609c90315c4cb0663a021290d22baa99922c464d171220e64e8429662529c90312a5544b847a5a2d49353caf))))))
(br 139
(br 103
(br 122
(k 7 26 0x448b525c479652de58cf155494825cb11224e8788b52c64c8419260972c4a708b0a725c671550952457104e92265855c972dc558789661322c4ab8ab2b41215549d0a093ab18ab0ba0f126e4d4c29610b2aa89d12a5889f9572ba19c4aab2524524b196a12f2657125257815e1964b8ea2dc55aaa2d4d1078ae21e422d6315e6683c43fa7e24c5b85799a6b8aa858a7e55c489712ba5249d866a6a6244fd2f2ee1a44794b3244d4569292ca274c7)
(br 107
(k 7 27 0x3385b0de14c3988b3061dca78831365cc26e57ac65948687b0b51224f44d8833064d4b194f2865cc53937264948489020ce122579e216a3f8b18b52023248a95d2422044899a27a1325a8912544dcc50484f12d49f9152de5044a85327a3246293925a32d0311e0e61945382b8de4ec3a8671361dc42863126334408ab11e568b7)
(br 148
(k 3 3 0x5bd592da568c9)
(br 102
(k 8 18 0x9b826a4ca6e4bc9195d1234f45948aab226e31c591371e4ad137524868589e21372b4558b70f148c534951661325a8b282c8f13224547529e5e4b11150754f4910990d315cc50af43427a2bca49890d655c5694b2bab298e2763c5354e44ecb12822d5393225e4ad88aab21a6a49a50ad204ca84bd373146393548415a579031161a41fc23c8b2c41d47d0ca18e23c8503291640c9121a6484885588aa6e1023a9622542c4ad0ac962314da9692ee5253b07f0ad40ca795715e9784a8915f4564c705892e26e539231662bcb98b2272868a68ad32501)
(k 9 25 0x14131c5bcc912e1a68a89b96121a3249d1a21a6488b7a7e22a7889ba020d3454a19612b6224a695d2064fc4c95911548c2aa40557132454a18b712634c819491965a49fa821922b4525632b210aa08f11636349a8b74842b459d414e42865596f157434554f1139484455371965886253d0b156d2d1611632441d44889355440cc716f3c45345bd634b4a185552d5945049a8c74044b53909693a18e9c9011662444ba7a07b58c499234dd4f2bc1922756f2b64042bd3f2962045bd3713d53c478a79e21fcb2a5e11e56430a0f6aa89d15a5656f2862aa4fcaca5e2aaad856ae229e4fcc905e15b1ed630c9504af08f0c1aaa1ecbb85895a23c564495bc5356712f5c45b92e16a1fc658c51921924dc9530a60d552b250ca08aaab65c41795d15512217cb382f286504ab07b2b6b184b4b195d5bca0a1a578b71a44bc2dd3727e4d46495d4042d44e44e94f2b6534b89551392acb090d2bc4182b4994046295d09b13a5fcbd8812c65745588f1062b4a0962272c093559427e448990b2344628c91062044785793a3e89c8b7aaa534b295d2c25ec9a9412462de08e55a7e3145988111e2dc670990b10d24e4ab1392822c4c910631427a488932b65a89c90127a4b8a192f20447a0609518510a2046932a4ecaa95a4d42a84d8af282648c50992dc1ccb50a0977324968792b25946293b12e2b98e13913a1629694d4dcb889105689d4dc3a971554ba9610b14d41645998a26e5a9212ba0554e44e4c52d21f4428b52ba8688096e06f2bcc734d13)))))
(br 128
(br 107
(k 7 23 0x156604af13f27e6096b22a67c225b514330658cc9135284454c72bc19a15e8a992538819321264fcbf87b2b2234668911ac18ec49561aa40a6e29e50c4693f3325e4509955744fc6a8ab053aba63a5218e225390af0af4a4cb0ab0a712a639610ee4eca787f3140d6b7a5e14e618b7)
(br 137
(k 8 19 0x9a94329a0615044b8a0a6e2b230465091ab2cc89a8b799248c7d16f4bc12a579222de4d4d30c93353f1370d15356916e3c8d5192334628c111650cac94d1a64fc534c712660cb0881aaaab84b842897855aca6895e1566584298e18e628978895545b4488952742dcd51830cd186578d5196112638b315c504489814d411e9f92609d4d460cc726e3146aa06165564a19550de1fcd58b31aa314618b727655cdf9a69c88696110a194398ab1592726384492e0894f4c132e56c284b6af216e668d31265a55d)
(k 9 30 0x4345bcd125c598c902c44f4c948ca4ade58448d8516f2c65accfa6e246868b327e4bc435390c090d36258cc927e0c43c9b92922449ca6a0b14dcd32bc2cc5bcc135440c458c1166284c50e1a46658ad96326e2746593518a63cb98b313734cbf8d525e20c5396e20605507b4dca19622c2ae89b90a11e4689514224456858cb59834dcab9433044dd7d081992524b489510a4e825d574349592f15d12a50c4292f0f694847891a7e6586596f4e42463496314123c3d9032725b4ac9650862b44e8950de264c71412dcaf296a7823c86864aba55d814ec568b68f2524b4855a564e44fd372522544c82b98331c1fc7b063a06b295e5642bcb71372cc2b4658b312a2ac428b729c4ec972963146a8d312243816e3057d2de244a191525c4eca713948c53c819aa434ae92b2b217c948b184e57d17d58c5243c89927a26a9c8cb0faa7864a464e89aa521295bc9caba26ab084d5394344e56d13b63455486ab20ca434948c1594264648b7a725a4b29492561ccaca2a5784bc5994d0e661cba93d3022443f8c12564e9612b226a948872c62b54b02bc4093a5544193913269c4a85b8bea789191e11e358419952723f83247f29c2b55931c55c9c89595e13c58c5f0a752cbb9af12e4f4c789aa76699860af5649d97f30a5e4b493927e25cb18a72b652ca4812a59453a46b78b78a194e9f95631418a97965182324a193b2f6654588d32c6614ae941434314ba8c929a156ae95727a9588693f246408539491231a46497531c5c4bd9732fe604ba9412da59c6996b2ae5e4b49652c620622d5b286272be8972965243ca2a1a61594e4af1391ccbb9031922c6ad98129e1423446094f5245645653f4f440c9c98e2925648108153450c9701cd152bc9793d30253ca69594ec31c699630ad29c9d91552c454b74dccd)))
(br 138
(br 122
(k 7 25 0x16f1fd2b2822b44896327e3349b89b9961e29184599257c91a6e67c9e95d0c950429855b265644dccb1555f4c38ad92630c5994316f26e9f8beaae1a2b0858a4229278864937155274912bc2445045253f324d7064a7e2dc3a9672be2249b88b19635d29033a865d4578b712a29c2b4c319a274c7)
(k 9 37 0x13f28623cb092912a56c5885f1e2b186884893a56423cc92520be9593d1292b4af0af2723045a8ad40c15e3f96e13f24640c9d0e617c608b5256bf8a193925c63848c95848ca713263846b5a33e4e541103166c58930ab15c31dbf04eafad795e2c43e85b81955b3722d4688b748d3d2b25c46392b2ce2743c99d1325a49c9491265794b12e34d6f01ac4e8731264e4af5bc1ccc72aa20ca592b16e25c6988130c171524aa895ad2504ac95e48cf11aa0a1ac65545b8c711e32ce796d2d64f4ad881b1e28232c5bade2aa9595e52d3703444dcc92ba6bd7d2b211e344ab1a66fc30cf11960d66395e26c2f8d521c292ad8d39369f824cab2c652cb989b0c767ca19490c73c430c7d17d2449e8a492b2d62c4ada6e355351432aa5249f92b2b6bfa7657c09fa6e9c81d53731632c3e8b527e55c908c12825dcb8a925785f56356c4882ac3b8af18627248c5987b1862d4b28af19458ac634c2b94e14b4e4970499372bd2b102292296b7975192638524525370ab4e44e5432bcbf88116f25c6986498e2c64e4be95726a9f847a969d8639711a652c18e3a89b2e22ac598b714e1fc628c32922c4489b51022656d1372be664a1a564d49fa7a0c70715bc819572fe58d232fa24224256ab659ca4ab266840d2128609122469cb599215ea18a08c1654438ab27a0c127e67cb585e4e43997b2ca2ac9312a1123ea6e1432e64ed7710624c55996204628818c113d1432bc4dc8d324cd186354b08354408ab2ca9f8af1865a4b5032ca195d16a819612bd811211aa3f89b8afa8615d5bc9f8cd1029d9392ca5843f98e206242569610fe5946a88118631c62ada16a1ccb18930f2304618a195e788608ab1e211263ab219218a60860ab294824d6f37669c9d8a70c630ca1a562dcd7))
(br 98
(k 7 21 0xa11669c8b118213a6187d1bf2444bd7f44c5b8a72be16e5b48990329655cbf8c10672ac9088121a6688687f4ac1aa97a761aa4dcb289119a276264a497f2e26392b53c19a488a756c33403f4e4539430f64c9493121ac5098e484958539a64ec4fc9158c53c9f8509a69484dc9e89129c869610a14a49595b19653c284d510e07b081264c70ae206b795b0c729c194538950692453f2d43349313f30c2646386f2ac978b735c30cc9)
(k 9 34 0xe62b24888b1962dcda8344974e44386582f2b79622f24c95955413a554753445544b2bc1223449187f2ba2dc1d5395bc8194b69c2de09126e3a88f16e58a26615990b52de9c95b29e21c599031323455513624cbb96d2b252c69b1619c136b7906112b08d50a793a5844c9862722bc6192126a2042a98d31c55ca58c325a26463a76272b883a8579227a85bd392b653c1222bc408d36a445aaa654b098d27611325d592b40d12bc9f8d3296154a7a72484d299530a244ba9351ea204cd1395245949d8891491662acdf99730621c4895f19a24cae8c73d496a561361623d4498cd2766141d44eaea4d4a18c70ca2b46195e52c31cc118127252c8710a26a6a8b332452c6684dd3f242648a5a762863355710615e4fc618f531c2646493b4ac4ecd325a2aa2d55909140c2ae9d92b09130c44861242324ad09bade2ac4e85098e324d295516a3553929c0ae1fc9d12e0d48c11a49584298e1fc65a9e5792f0b198130c558b31964bcb2a720f669829e6193f31c6992f0ea264499360aa256499061063e853c959211a64eada56458cad92f10d2643f89729c12e0461ec2d54b4e45396d30c6988b2c4654ae8b31822c4a592f14e648b19390a7324979aa0c72964bcb38b311629c14e639e256830d3f32458c5696206b2b4b706498e6a89f92e18e1425a89315a2cc274639863252b0c932cf54a450c06932a4b44a90d29a585632e6574c096d27a53c27e53981306a192b31c29c788fe2c63984847b102608654d496a604388951961e46092d3542ac609922c66192f4a432d030d52444fccd0595292bc932f62dcd7)))))
(br 107
(br 159
(br 128
(k 7 18 0x9498a14e50cc72a6266244aa86532e1e44ca6240c265130629469794f4bc9a93113131c8189727225e429550894543289519a5644895e15631431caf4b42249b91525a4c44788133d552ca224b19af1710a4a5e509aa2aa355131311aa314489b91946549ea6e2629d94d1374b4c58278af0af24c3143289b11251a5212a2bd5713154c2643f88931c18e98937454c1)
(br 103
(k 8 33 0x2ae22a6584889912644c65866b7e3364f8e66cc5395f31e132b584ba8616a1361f4af0af19a5a8951361f4a69310ea524449350ba2bc972442b49f0ad32c4188b03989325e50c4595e5744f51515a4ecc92ac0ea558731061d8244b528215e6482643c8f52d4a08c94dc4488312458cb9891132c584582449f2ba4c45395e454338970b55dc6684b8af27656856a8259455c4558408b2d5212620c4ae86d282554554c94244cc568930aa5cc438830b52549a86109325c2d4892ba16a8498922a94822c2d4732ee9986499a44c1cd370a65ac4388315c0899124b88b22a14e4ec458d215cb513b32c810991fc4bc5244a97725e2928489124225e409152d44996114e26c3f8c93144cd031330c614c3586712261c438571561c44087f21240c8f044818ca712a17469189114359630408d26593914312a438330ae14c4c8979561631c49f08b4ec4196a12a3f89b12f2bc9694112640cf1)
(br 98
(k 8 27 0x20c399132b64cc2b937206509590e21943e8850c12822124f9890ae4e4368710aa2145094614648851a5e54c29ccd2c226e4385090212e28c204348952ae244539772be9b84ba264542041fc694ac4a4284876242049984202b2cc95f4a4732862149e91322a99899899a869585094e1325193e25213e958ae0752842850927222431844902908408518e625232a5e5a86089f2764ac9493922a214b08651464989484394627c2e9610d229c2647f30c284428733240c12524b9a507a1442c96f07f13c20d1528c8193913930c3089b0a721c4cc3a95f2141cc3f87526e4cc949921a4388609492844088a98e6a85185a8b199a54d730da62c2a9210518ae5bc9989936a4548905725e26e2f8a713e5080fd0931c5cc51a762420ce99a260e6ac8654550fa56484b1216a31c6b0519aa27c970a099a1f497869204ab)
(k 9 32 0xad0fe1f4479350ca234264978ab5944294f2762acad20618c2d8909160fcb995d1ea4ac4887f324156c394615e2b45709b95e4f85792a26a1949706695a5083f99612e4086d49797d2544896525628c9d98710212a479820c132cf10c118728c428c93543d4304d78950a3354308722ac458449960d524c970c11fc9d86a8c11ea5bc8496a0fe24c3047a893276578870d22046a8ab15d2d498a560d54acc305a92b2ca62c498af2a650c56d6315a3d48933230cac9e204b96a1744991235e4c86094621c3a9611563549a8849920934e43097310225c6a8953d44cc7a92f0fe4ac6a9593c4cc8ad26230c654a45aca189c946638c889999221c3348f0ad48428c459424ec408d503f9aa57c3594d2764844381f4d528c4596a08b4f4ab05dcb513c2044f88f1329e8af4c44cd2d13b27a1fc578c91125449099612e418788d510e584c312b0ad30c9098e126057335332c663c418649331325192d13332c6188756c26430cc92124c44087d0ab15e5085504c94697857b120f52ca648ca1964ec2e8573264bc519432665a89792a18e4f8999630c922cc487f13e20c284a312a24c619aa948ac89c89f4c50329c2ac0c4675490894d44183aa066a86b1025044a88d11e24c08357c891634a428d490ad09f4a531051a66122818ad56415c5198e0934c46107516a1f43188319626c4689318e3598211a504408c118e2b4cd04d8974cc5192b12a29c7a89311a334478c71fc1d413e3a9124ac329490fe2542e82913b234489392c22d4638ab2bc24c60986165224dc87f2e24ec5948f10e15e7a92905595e4f8b197325640c3f92962c2bca093b3346544883aa6e608578ae252618286af92b2d628d375dc4ec6691a0ab2765c4208830e2488852ee30c3f8a72926a85193b1862343f8cd26a4dcc73244ec304b5060a665692126a1823f8a71222ac2d4948792921822455911e3363f88d10624cd513b31c2b4c33c515))))
(br 171
(br 99
(k 7 19 0x834545090140c2989b043304398538d60ad50cc98432c629d0b08f30c4c47f15f2d4454ab04ed434dcae9313125dc0d99311a1ac3f95e08f4b457a2631e85a5a40c4189b1865249c8ab15e4ecbf94326a4c55311515e5cc54d5f0b658c2be54c4306626cbb8870a6a1a56206a78908b529e60c4190321644c54c4193b20644c859155bcc5)
(br 129
(k 5 12 0x5388f2a6224608569e22843c4971aa30c3050115314262913)
(k 9 29 0x2642dc9894f2044888d11e4045087504b49b2dc4c9161365685b85b8664dc2796f2ee5040982311a23c4c8a115a314a70969166785a95611642d1305699a3c49325e0c52ac19e4c95a1363388b1aa16a6088d22a1822646f0434b526c6b062956448979e2404314609260992d47f1cc2a2304ad0a122c2ac9120222423ca70ad58495913086116868670fe354629920a7284648cf16c1952e2614a78e65d48a9831364ec454f12aa6085693221c678491863543c4a71020d53049b97f29e44c438cf2b24e4448652c230cc505349a99e9b9771822ea7893b14f354b9829c4da66978979062fe1593147354c2a69797f44c314c32d425e4e49a9372ca5043d9323549d87f2a621c4c513019c992d4cd1363c44988d2021bd0d04c8c31365548a982354678a723c04c8e6224a98d54bcb5282314469564b82344ca260ec255330aa2149a8999822241aa1a19a478808aa4a8552924c44b99754c1443b051276c29391952145755526a498499222ca568898b29754044dd212a625e9a92b2aa2447a9920a9926989211534aca187b11263c7f15f024c13ade9988d12a15b4ecc498f18f4dc3f9653048f15f1ecc5899a560a21da2a04590d0cc4486f25608c4da6619a4994e1922029996326a2144a8f50c1334a192b00da5e449531244ec24c0a29ba2a126868b2a262deae9922546683c8911325649693112e254454c11d42ca4d44c8c130a9b95a19a3247f04792210c3d8b295a2144a8369325389a96554c6501cc324850764994911a25c989592123d5330f64542b4a758409d8911a5152a64bcc9132254969312ac12a609372ca44c8492b272214b08ab15a54cb706489b15a4ac3f94f306b7897282234c9985286594b18f510a4d49c8b72c2334a994222a5a8609e213b2824bc8914e26e3e8499322eeb084c93312f224b51432540ab64ca1932668a192122a224979332b4484f133caf)))
(br 155
(br 129
(k 7 22 0xcb0a125a63850a620ea57c1d4a113618a9d94d0652544c94112d0af4cd1311a2042b2998aa92654d31075594c112d3544ccad0852ca4e4a994144ca78a11365787b19628cc48c714e354aa8c53240c54cc8993d27c448792622bcb512d4d40c914924c40a765b4bc8a0ad21ed212ce4e4aa96109e9822b4468d518eaf8871694c42d56509109f089276579bb122649314d515)
(br 99
(k 7 22 0x2d6b79492b223c9a8f52be485292024c543116276d593d044abe27c96a5618a3986b12914e15e1bc968861cc35896a02272988788a118b305210a30a32053d1413120ab1bca088d544bb83d0e64e48093110a2de968c6b189e92144ca981ad2d10e26c4595f14e4ad0b15512d18ab786b1925249c94129e57cc1861112bd8b78648c127229ccc96d19a2524d4af89f1d445a8613e958c50e64c4809872161ad15)
(br 153
(k 9 25 0x9504d9825689684a92b136194c29824b839aea2148a8baa0212a2f8a49aa0cd2b4c912931457cab0ab13c2b44c8c92624b46289f33c2de27c970a613e4d95f2865a8668b529c5b84f88520224c1848f22a1bc4b85a99629c5582fabe2be1a42b88d2a642c628932b226428890a9e6686095f0dc264988cb12e324cf11509f33c5384f92e23c32c9119a13e499e24581bc90982524a692b0be26c5b9751ea3541f84f10a314558b519c07e6489692122a29a6495913208917ccda526083a85f2ac11e4999a2ee53c3049f40411a5689e0894a4525152dc454b5006e4f87ecf8973363242dc4f16a25225c66941192b298a08a23c4688113232c568c916e539460a4a2a60901252244534a789f484a894929e27ca68a614f5446d1390ca2868aa5256c33490aa625645577115404c908d19a4a88a96e2ea24c8aa620c110a4546689524c558969322dc1ad012b25253d0ad33ed288094204f4a44a51534a254508852b24c4a708f2fe2843389b1561ac5392e22a060acac1a522dccb0a71821828a96a1121261ccad07e59c868951964f44894916a1324b8b733caf)
(k 8 27 0xfa00a4752726158918a22a4a4218aa4f40dabe4c56f15a404ad92d0c189ea78ad95f0fc454628911324c49f0b718a4f4278ad25a2046594e07b12613d8316350c4a99b1891264f84e450d21324a71891cc9792d34628611a3c4948ab28c4f8b714330450d6f0fa2acaf946086538a18d22be5a84696e4483e8a62422b83284a4c90ad0aa3d8c496e1bc1d4468b6b793519f56d8305699231260851a56498a18ab0e656c3f4542ca16d4372c3468a8608a715a4bcc487548486b6a1464e467d1525a8088aa622424ac2ad150de15c3d89f16e4bc538532763589483993272cda845a422c6988f11224bcc189333c12696898a021269088d0cf4bc58d3d5ecaf12107b0d25fc6a89f04789f28d6f2029492d14f314bd8908c615e459150d62564990b19ec3833c6597b182a189f0e64b89685686791224cdc88d2ea60c9d890ab2584af9552c65341cc809592c65ac509214b42250d5bc4853526289953))))
(br 99
(k 6 13 0xa61ec458831962565189593e6bc50c4e4205432d41824fa7609e5198a23c28c2987aade5943995d212564af20215e988c3)
(br 151
(k 9 25 0x14624c4ed2915a564809310ab0ab50ccd11e0ca404ae9212aa60849a1a0ab324508ad18223da308919a30486a261122122645685b14e6796a2b2595530cf2025b86a84895627c2642846088118a318204892ac35599018cd5244a706333427a2b46333c224314538ad4a4908cd19e0c64d84627c33c86a265a8559260c15e4d292119e182669e208933c3789f11a184858750d608c4994f0f23c45088f1aa7a86790d2ea2b414e25475354969412021bc4689f0c124c5b0a89093245bcca9212ea6089710a2049a8d09aa10927664a7213c30466a0216d5e4d39b5252114d29210ab194264c929e244c50cd3c418a6088511a2043ea1a13d3148694e1120ca434c51025a9460ab21a4e49e8a493d5bca989b0993149484894228cb520223c498c90beaa21548499a2adb733e19cae9392922a294862ade354545992264343257529e1e4968975b4226ba90925a6646a90d50478829e0747509b314a10a31045b47705b1364a86296a1ac1ac9e8ca126568489120aa28caf86b2b22decc8974043249090d504c11cc4049e84c99a4849a9a504786b24c9a8893242523994172c2b6524b695967c4aa720c924c909cb32a2348690a126404970c95743047a93b12a3343c93516d264a095a1ea2781b4c921a488b28668ea0ea9489515a4d44b88529c073264b793b0fa2245394329213d2921a2da2b49a95919a2559f12e574489772126783a8f526a2544b9531825084f491212544a78a118254c33d292d4af0850a70a3404551323046685b2ba54c564f13761ac214809022b46790b2dd33)
(k 9 35 0x1aa07f15d2bc62457a722b49d85718695a520e69a92d27a272498cd2624044ec972b642c54c5ccd513e1d43b9af0a109f30454c86977264c50c516c4884349f3049c8692de13c2195b3143045509f35428c972ee15cae8cb1cc16a25c2dd534a44889b09f28c6a9021532d4609e24c446818261c4310a57c1986314325c7f18a858398970ca13cb090d10a3546f0c109f42c4283725a16c2784b8fe478448a32b41825199208d0ae0bc3b92b13e50c298d516523c4b42bacd8d54a4be9212ea08c5b50d122518990d526c254ad3049c88524c0d51cc869590d528cc134a614628892721822f22dcd509e2644092d18a948969964d4648854040de568b52862345b8a311e4047899a0aea52448970c154c4a8a12424b49889115a214bb81ccad045304c38690a650c9d89112b2622543293b10a1e8972724988096e12a0890892b4a199225498a522441ccc115c2a623c32926484cd094939224398cd25a5dc988971226584991a12e5a95e9982bc0e6568cd2641944a96a16a488f14cccf06486495a32c4a89926208954cc11532dc5a848553314434cf0c12341024347330e13c47a160754c45b9aa998f15ec0a6124578891266bc6798309f19e304810b54341241fc812dc51837b4e2164044989519e3045710b23c4683788913e2046488f35425c27a620af4a44086110b304304c51aa2dc8085a92a234305310b52142721ccb516e28c4293213130456a5a192668ca1aa4c427cb50c92bc6792213e2a6948ad1825b4969e29991608d15325a999632ca2243d8434c5484c12824e49a96119615e6489996a0732d4cf13350c304810a9a02618629aa286788678c92b503))))))
(br 103
(br 155
(br 122
(k 8 23 0x4c8499231314fcb186d26aaa88110a2545393313932ca587885312a1c57f2861ecaf1294bc1165a8d226621c99099a264b81cc9513a23c78a7212e1124e88b10224c3483aa726583883996223c4c86d10a25cab14e4f8a49330a695e9c8a70b51e42d499296296554b11491434e49724448cb704b8b711e2542a93a58c1f9890d617434881296029b0e1cc9f09756c25c952ae52cb10b12445909911227c5a88109929c4d9a60ab4e41d4b716a668c18d32965b4ab9612821629a8ab1021a69795122648491823c4989510a4c465a525041ecaf0f2224668a884cafaaca6655448857b120b719a0e6c28b2b32554990ea4c44a9512429c95a1854cc10a2246149912656827d236241d84c892132328ab17b3444894926a57858caf29c48c4789b1324bc559572d24549a8c4a7229c48b6a52cc904d543324c7)
(br 102
(k 8 24 0xda2147316a2b69a90d073164439490fa10a15a99966292558950ad10d15934c992ea5242a8791561744d92e15a2d4a7039933244c50d32dc8084d8a722c0ee4d41dd2f2621f4730922acaf2265649729650c4c88f0f24fcb19231154cc989750974044044e47526258c8b0912d458d35053a025789c93316a8696215e2c4979e213126a4c98e0ee115264999891621623c9210d25683ca02202a48b491618e4b90209915a214455351611162aca4a425786141b4850854843a95a9994b0ad10a484c7189244c9)
(br 137
(k 9 19 0x1631314e4564ad0ad2720694e49d2ea1e44cd2d25e4b935091554808c903f1cd3925a4f44fc9696b5ec868b1a42272344488b527e10a32a661652be99899b4a48db526a302988bd85b4b2b365ad3925c484b59516dc978988ac9221a2244345851392d49f2ea0f60f64e8735544fc615392aa5fca1ac61222243a8d11644b4988854044e41a56530a224a88be922554ad07d09ca5e5ecb58ee4c84c85715a2748694d0b5a42aa84f955654588c48ca27eb28b2a6664ade5782824795a192a189692a112c4850d2126a578971552045bd7f26209c95a6493a202628bf96a1325b98e2661a212e448732026749787d13b24c488aa8b50751949a95a5784b90a1310d25556f2661f49a857ac62149d11e314262484ad13b23c5a98e0e6598b61653914d2d2c21c43c8969222244e57f31a312b185aa624d457ca8a4216e1325a826c6926a588790b23149e8b19121e84b899a72c384c4b130e2dc9089f26613825d7b2d66345ed394bc25a5887510a61c9a8ad404d3)
(k 9 25 0xb79bd21a254a788b2ae2ac5b9230b507926c4985a99613a598588b629ccb8459562b42d49a84fa2a69859933292254558b52642cc8709f96a50c970ad2b629ca48870fa808b74c427c8091216e4ec4e92331c2c4d10c70aa962699e211618e399923125043243990125a5256f1290b14849689158c4849325e282598ab9511265549697725e5684fa6a02e93e9088a9922644a9012aa4a4a690d2a2162968aba6ac084855725c15a2452d135454a492134c1cc918d69326387548cc292912a0f44d9555bc1e8952ca56858c734fc1cd0d0ad72ca49350568e6324bd9352aa2458909fa4680893133312598116918d2c18998b31962c45b9894b415a484d11632c44e899122d289695f2fa25aaa94d0b54a4a0a722664a49725ea7858c1cc955bc345390d10f22c4b51392442c448b020d28a88ab5a15a948aa89c9432c634c9f25e1322dc489364a54917507729eaa91515a2c8244c1ac65ecaa92f2529a89c8caafe8682c448ade5a42c9812524e44d515292195014c4224a79152462cccc891af250c27549091afe9484b9322c64849494d2aeac9393c4af))))
(br 151
(br 120
(k 6 14 0x1391cd5140c4994f27a9d9592ae48c265712bc5384fc970b548c6729e5785a92615e3b94b1394cc2c4a719534c34c833d415e56469a724349d8b128615ea79773342bc3353313934cb7)
(k 9 27 0x4c8b116e1543c99a2724888092a5d4429091123446495513e2ae09d95a4b92623c5985716259c538b70af27225c2b55b12155452c9119c16a3985b8d229c5787a95a2c425136089b26cd9b10ce2884c8c91224ecd296750c3d49d89b1262442885714e698b393b2ee544992249992e5541d49128648c298932bc25d7f11e13b1ea4b9552425884ec9752c1ea9989309742441aae0ad594c90893141fcb70b71062c44789134c1367a90929d6f01dc732bc5989329253cb994b17d55d8b0b2aaa1132bcc493518a4e551296524a793d0c924c4795714e8182bd5b2064e45b8bb8a595565c8489daae23c5549c96215a5bade9893a02e03b25c27533106b38b39362ce5244ec9755c2b699b3e23c2f98b04da665385049093562c9c955292564628d133e2245a8a71974c44ba060c5962524688c92f6b383baae2449f8470349095bc504892ae24455cc907714c5704350c0d64bb0e24c2261f56f13e05f3453d26213ecb95509950c8089119c4f46256f19a48498a0657816a689490c6b793119a2b4b98b3106204898972dc244aa93f13b266b3825d5b2da2b69995f1555bc5b5510ad3351316f16f25c9b31616f61cb39490974cc504909515e459ab21260ee2b4a89234ccf513942415b1dc7310626657903246555570ad2aa98899866a065382bd330ad44c598831025b81c481a7280afa5587a8998b31672b42da9ca9e4ec1cc952ba0a65895e31413253caf2d4162578fe52c3d44ec2b4672ba579a612e9885cc6292e2cc56cd3262575090971a65244096e4052912d2722764b47d10620653c9daaa314624b789d0af44c4d9730fe314ae9920aa9925bc8995e3144088516e25c551952264ecb50bcade55d591390992bc2a9212ba564628811392c4cd1034c44d4aa89b2621942a9750ce20668866aae1325388110a2de5b8ab2d2324598c540444c4d89f34d0d))
(br 159
(k 9 28 0x388ad2742bc998b328642c629224042bc669920ba458999020e607aaaa9199726650c1d95e62d2d28669cab95f2d64d4c597d16513a1fc9d93d0913d45693348c286578832724d459a2a0919ea579013129484e88142434e4f9e21223c4cd59c0fe59a1613b2bc8996f19abb855848d575fc98933196458ce0c48cd25a559771163394f12627c9a8b52623c50309d15a4c4409a60912cc338cb95e2ac274c90dc0ca504bb9150d1584ae95e2147888b102332bf8b29ea9196b28669ccb8832ee3124993112d262818bba261e28596a13a24d5712934c264cd1360f12449c92921226468966050c9f4a4af32416a9498a4389d9332ee34c8094f19a3247a8ad1692743d4f12c41622664d88b12662c819012c6ab97722613a698990e627c568558f1166338471965bc9491e03397d28632c9d27c4d83989b15c204691121332652909d34c8089113309b2bcf119a2de4785fc9115a15a2feb289b34466c4492959c2bcf111e0d26695616b2ac4d92d2ae2ce9c90115a5844888f133335410f1252858228813142c24a57f13a3d4226a1aaa1ea788aa91e1155dccb93655c13623c8993a154a88892b22ac4895a08f2b4998f13342bc948811a6809624b8282558b09621564599a1e4438d309916a4e92907913b264af080a52448588af2061364e9921292c45a82b4b512e42ca69852ca2144a8b32024a462ab2484918991124084e4b508325c478b3136334274af4242b2919e204092206922cf119cc996b1a61e24285d1320ac478cd12912e588cb192162579ea53823c1946915d276a099914e4e49a9924a47a890a122464a8c5101204194b51a645496931056523194ab8b9a1234c53889a76226d69770a7b26555410c225ca589d9774c48a82d54f1a694834cad192314ab94330e2745388510e52c8a88b42c5949e9ad29244c8597733444d3526442c4e4cd3c4c7)
(k 9 29 0x19a4b4848b726266cb89012e62ae24250c4f8732024b8b71e2a582d49724c8996316648c2d42749112a5a93d26a59c899515c4b282747727c44d0d2521664c85a98a22413e9c97930e4b4479591364a4ad07f2ca314b393921a668668f53c415a4b89aa7213925c5a8f24b4b113916a1223b91619a44c9886918a5248495f252214b28b50f622c4fac60913340fe4e8ee648908ad0b244c4492925a4243e96e9984994315a4046489f16644cb192321c484ae97f0b30b3a664f8588b22ae9a859b12504274f54e421a4eaaa0b744d630b72ae4cc6698748c0a44388689955cc903aa1a44ca198709f25c5b88509992e4eac2066932999212624b4aa9892823245bd5707748c55d8b08e2aeb1896aee252438648852ba3344b875584274b72b42644f94912e4e49a9310b61ec9484ba2624ca884a8b7286b185b95a5ed011212440eeb79e25782ce5a8bf83b8f625a9995e3150d12d2b459d7d16748c5dc99a622624358b044ac2324588730ae22c629222c64c481057ae2554a08c5162404b19235bcab84999a0b14c48f1672d650c2c52d2fe23c4195726678a060919572eea19410af4f4669920aaba89712a52cac9492724d42bd2925a4c412a48caca264ecba9352524c4668852647a844a1231426448d2d08350c9092910919a4a4812d42466689d0ea246c492912e5249a880a5a2aa9d9211414e44d47917b5dca596e2623347b0833c4c7))))
(br 99
(br 159
(br 133
(k 8 21 0x14e50a56324c309b1868485089b0d26083052b26e1c4aa9610ca32c4489b1cc58c5352b3344384ac4d9570a61cc289372844a4d310e454989433d4a983f2621026093e2c67884d9325dc0fe4f9232868484d99a1844e8848a1a623a898aaa142538891965a826426cc12124f9611ea55c6588f11a28c6a8cd112ac8608849322245186710a204c504297f0ce5a8972ae1e2aa8cd44c44c4da021921424acf50752142998707a992c589712a0d66083ca624045c51307921c4c4810899824a43aab20cd2a63d55925623c6184086a788899292241d4372ac8c928230d132a261c26234b2a57c3783a99a2244389d264ad)
(k 9 28 0x4d82b49b1cc4b8a32120ea6288d1062aa2464c495a025583493a146618ac83aa521e4648890893d425662a124f861830d154ecb50ab28630c8488d27a304668619925eca98aea265784f48092e58c428c92ba64c9c89ca4254466855943202958c31ea15f2f666cb58f111254490b56578cd8618c93d4b59532b24c480a522a29d86549da564c480a2a3580ce55855a12574789d326a30490a2618a958aea5209744c4295d296d586284ad3942469aa23242748995e0e62d4f50a14c42accd14f057942348c51752566092d26a1844b895a6226a9c94b13119266a0215e618ac8d518a27455901262325151fc48c50c5accd9232be6293b1a628c568f515d04b8d29d84482bc8927cf513b3546293d0690c21cc7a8d512a57457a1294a5615e1ea4ea6e27a9886989e93929625d2b29a6189599a0264ab13a4b43f9611ea1cb325fc4d88f192554578ad1714c4a893b1128988489088512a204ab109264568c918623c5188495e2ea988f126e3d46693b194424a8a821a915a6553b26250c2a69d9860754eccd1535644e428d3b48c3d5374545dc26e9895e112099304af13a324af8811944c52b057a26534551311314aca995918a1aa4c4c129a4d857a8212a1d42b48106544ca697518a668989a619a8a827c918ab192578d54a5015bc30c648d5156555230c9584bf8cb2ae225632125aca59492863d43d455c3b2762ac4d8949aa19c9684ec57424a19414ac2649dab226a16a5d52b4c42ac3d43ca565dcac9b52c2554408893c44a57903d42fa9da522b9432be26430da92821fd2b1235643d5571564d4bb8cd5440d33d44fa524b491a6e05d52b324a0864a929d9310ad564274d32864dc428811aa2d478a2a0ea0ce3f88311635420c9f1026286a86319657c254cd404a7))
(k 9 24 0x10116a5943990353c4695e2046a89707e2ac3553b0578ad102555014c416e2aabb95e8a86a9012260d28a89d2621423989727c11e4d8c21852421cc3a999102949492ee3241a6cea2a4c4f50f50f52b46f0228ea668204cd03693e4d98a0d208d53c1829da2a578731313343344d87e13a2684e8c212a2f9590508a793a578cd131185010c49412ae40caa9632a60d2a781ecad2744a50114f564af10225c890cd2566289c856539196a785084e9034b5011013344056f0af4c45357f44c3c457c3c54f22a5fd290de0d5192449411292756f2627a8862062862de3c49e8c913eb19ea2761aa3c5291850af50c5b8b510234c95a2aca83d4c912a2d409d50c819926acb193d1a6578b76041533d45790322a34c9d5b42b52d064ade898d493d1874a4aa8b1a564b4c11154c4ac815e4d8c14c4c0959192224a99352564549495f4042628099a10326cc1939202334af98a358334a19234ec08b4ecaf11e18c0af4ed1528ca59923541a49f11559448d6309522a2acf525a30e284578d30d2265290cd5644ad011391422046a9611ea4553109b314a702b52916a5548094d31657c14d2b2eea8837aae29c3489907348ca595918f4b42b53118211e10d52c519234c45fd131824d8569353350b))
(br 91
(br 155
(k 9 26 0x988948898ea1e4a68ab2747886a8a32464a53b26c4ba262cc919a52c628c9091509b4ec2d86725e3c4a598212e2c851a562b412144d57296438cb2be14f202182988b3ab299845abe15722c28d391e216c40ac61634544cd312461a45395a15a9093513952c1bc6710121629c2ae5995a9784b8b78be4bd2b33429c262809150a72b48f0ad2269789da5608f21d5525269814ecf84c5333049b27c2b49c85456f3624c4bf95b0fa35434d392425089509f26415a4ca2a1a644d5709f2562b491a16089354670a71aa44c9186f10228cab91625e5a8518d30992b4cd0a3296588cb07513e42c4bcd3344f50d316a26431a568690fa4c51533613b2b53d04c9a627ccd87d2625088aaaa2424ed2b2ae13b1a63d4753442568a98213a0993051529e4b4ac93128c284a78d110a565330989a6604cf9572c64b4349230f253c9983d47526628cd12b29c84d4d32668984b49e8ea0d648c9f0fa2c648d6f07556c5551509f4a44d53113104f272b791525a44d3306b0ae4e4b193316f4a52b14d057344f52c414633825096124c283b0a2524609591e211e2c99a1233345ed132aa2845693913d0ae434a094d2aa25c9792b25a524d10cd1ac5251506089925291a760cd3045344e4753448a9555bc9a89d8cd0b1344a304a94930486a62274544b187b1321ac4b92d1870d2899592524c4d3404af)
(k 9 21 0x4246194b10115c58861a522123584e86b26c264a5a161865543188093a4c455ade252186b78b61aa5bcad8431a2224898831294e4f51393c4959712ba8498d162186989592be4ecad8a495b3d43d49893955429d0b28c2a68093d32a1444c95f1e229c858ab086aae2aea9a566684e46a9532de3d461aae5fc289292be2ad7b0c321618a224a314e2c46889b27c4d43a92b07d274688c121a2ac4ec988cd171276b78a31564d50107a89f0ee6189ca0226d291130d1404892bc334314b116a6649497525a27429cf114222412a808b7aea2acb28b53442bc9f0c519c19a19abaa0226c25caf2822d4b295d1e252cc104d9492722d44f85b4ecd50c506a98a4a53915e1e44084d982345094cc30c4e8b1266204558f11ea52c2c49a95f0ce2ac308a7334ad0f52161293d4bba5656c264ad26644c2649eaaa15a23c9d99a226554b11132124a5391710fa1ac3f84f48313e4acbe94b29c86829cf509d2145a8d51821fc20cb14a44f4214ad15d4ac5a8b8a1a2c44ad5526a3550b30c0f54e4a4867256564848d14f4998274f509f2d44c4ad4a42b43592b5fc4f5552bcd3))
(k 9 34 0x448772566089a99a57415d3912219a4781d53b3244ed4f0c93d457c9d0aaa763249a9860b22544e88d2ca3d49a87513b334699e213b59c9d3361c4248951132b4db931142b783baa62764b8570c33442750309d2d4ac8468a734c0a7274c31a63f853cc924c14e55450939274849592ba2446496611e6685395f2762b2669e213a324891822f2272668dc9863441d49d1574dc818789a64ec1d4c92c42b43a9372762d46895d12b334508688c32c4448ab9822562b4b88a762484b2a9e90d09599a2244989103e921286434b126a19442909324272588c9096688588c940c25c672ac14e66825c3b9325684e49d344448b10cd2ac5f4868ce16209d2649d8ab2b24b87327c4882064c93a29c44c5393d27213a568b6aba1fc448539263a853b0a2c444d350ab1267a84ec7754c0d64e90a6484b8ad0ca1dc339829984249d0c92de0d25943e88f2866195d15a538f10c35649d93104e8f530c970a725425cb10d315a1d4b529e0498ab4ac971621fc649822de5b4ac853a124ec9888512a2ce5a8b313a3b85a96f2629ba5226a4cc2ae8693727a648a49413344883aad221a4cd392622aa618899562fa25c428cd13b4dc44aa20854352d03a8cd0d648c3f93314964d5715613cc29653042b227a58975254538cd2da324278918b8aa24b5650b14e42343a89912a56426513214544969395541824f55715730c9d8ab4c56f09913729263c57cc95443f8a893527a505331414ec4dc911352c42923a99a292688b39862a2538614c12ea29c589410e2214aa90d1a230d590869869c93140c09d44c564d12763256f06692e29c5992b15a5dd672ae9f8654c14a501))))))))
(br 148
(br 132
(br 100
(br 122
(k 9 26 0x4994214a6395324620e4c94725e52ca79270f222c9981ac4c97342c0fa35d612864aca994f0e221c8125e2c2838938a212b5f4c988b2164bc54d0724c29c3e8931465f4a107f18e529520932847509f8932943e88125e2a4e50a72ac5985092708a164b894f0f21c4398a512f2a4af061a0e4283884e4af2665149f9510ab15ec28552be20eb094b29e0fa5994709e9564089328423c4514129428d7105657117c4287d30a5e45949f92b1025081428399d0fa2953f08553ca3ac20cb5c45086b4ec4fcb28870d627c5392b0b22657d2a41ec2cca312b2a648c9395e15e1025193b28ea78548ce10263907196b38658d715e29c918550d627ca390b15615e939162c2204959521942b87524e184518852a6b6850a820a5584508752e2c69692a20aec294b0658a52f6354a90f21d414a2bc4786d142548478659ae28461584a09515942bc9907f51c1b4419692825444587531c2a84389f15e3e8a8a8a535433dc10acc9850c2264cf)
(br 101
(k 9 28 0x52aa666d0d2bab297114e21cad95e23ca587ba7e286a29250ab3545cc9da9e48c1cd0b0af13a1ee3da1e04e94e2152730c28c5393e17313a5799e15e13a998710c252c559272164f4ae92135c24c558850f61f4b787f2a648c938cf29e29d0704f94620c938a10428a524651943296438528ee106a785049093a4341e9012720c4ae875126294a716633cc51070cf0fe27ca28d724a55849c3e8cf1ee4e94e53c878b30f61948100ae7b9425444f92327e29c67875272578d724e2048b09f13b13e20c99ace2cc518ab09fa1e0e61fc6b27a284a588790b08e0989f94612c27e878a10fa318832861744cc9f1566b84cc6b23c274559530f653c4795e1ae538a081ad712ba35c4187d0fe1bc558a1594108b28f614cca83590a0fe8389fa1e27e27e8393b14e6a90b05320e52cb388b1421ec8786f13b2bc539431ae9e9ee13e42c1fcf714e9381fcd701c4d75ccc98e61bc928b30d717c418a702bc651c43e92127a5145286714e2ac4992527c33c8b0499ae27c238af0fa33c9289f94e5144f4a5242478a10fc2c2679430e253c0a34fca790f4cc3885f35c35c928e613e938a9a0e28424c85204a90a9047881116b294d0ba15c3b875194204a31652ac5bd070aa28443c8396724650c9d8b31569285198609d3dd270650d72749f0a12bcc10af03f93329c9d21e614b994f28a13eb895112623ce5)
(br 157
(k 9 25 0x53cf728e54c839251534844f8812e22c2a99524bca29211ca21c3dcaf1941264f9aa14a618c396610f6bc4389d24e6283087518a3549e92713a484a32a231c27424c558c318e08759c6390d2bc4355d24e41d6502ea0eca8839272ce53c3bcaf1863b8a18ae8a941cc50ce94f2863547121431c56ca94f4655211610ca40886871394a2a82352354264a31527041952503a9ee578e2a8a1c4599820e62bcae8266d791e549670578a99eeb28771af3047d12f2cc4d8c50ab3546184f4b08c3194ad8b343c2a5474042caa089b1662ca2baa095e43c7789f126494a38c712129424cc528410e1f4c508730c418879423dc5581f49f24a394458de30428caf1362cc30c610579863a86189f166504a38c118a7788385794f3dc438d51062cc4d92607d2bc5098ec18639070850752d659c528c992628aa195e0af0ee21c4fb26559ee15631c879aa1ee2a4578931aa51824ca330c2bc4989f26c1eeb296328657ca78a32820731267b96729e57cbf8751464fcaf28e3546189b40418228424c1945292154c4e9430ea5797d2e20fa549ee30c518831ca26cb3a5e2cc35428c3593e6284c8a91652bcd385093a0b64192527e3144d8c33bd2b02a4af404b08ab06a22c1f49d2425443088132a152438578ea284274550a12949282a8a527c574579ca0fa23c4f89b31c264494811362944189318125e4782d9de13aa590130c16115230aca5748687506222ca8901354a7)
(br 87
(k 9 29 0x1ee25e60ca507f1bc43cef0a52464cca8b6a33c3287b27e0ee2567ba0235c59c5092b2ba5c4919530855441ecc151450cb39012b633c9993f1aeca8514a988a638a28af9ee53c97a821010e2304a892b35e7b9612826542ac9b0f619c930f715d4bc750c725e928919860622ba5292529c194272549ee4942b92f1861d4cc95d0750f70575cc4f94f12b0fc9789b0ee3bc9f8c3214868a52ba5089c93f2ce4ccb99430da04a3e8ef1861ac3aae216626c2a4d724c584a706d039ace1c4778312ba29c1c4a9194428a110e48c2a29594f2c225699899a1a4f4ae8b9a467b8c700d8e252a8215d3dc5098214512f4fc1ad0f116b98a2b3e21eae8b9a9e256c18b9842aba29ca314525ea18979860d65752340565016f26541352b3a5e27c4588f2ba1d4b08a533a24c908850e221c879ca05227a08567ca9a9e58428d2b13a694a52ca60cd795f12f504a89612ce43c959535cc5059512b48cf727e052a5eb98a32ba5388790e50c5bc4f897aba274d714f27e4f4cf067a7e4bc53a4a14129ce513f28653cc713316f35cb383b8a51265ec438d753c504a711e2cea195d3bd8f0710ef28458461a1a574289211ca305270a98518959deb29513dc678a71ae2ca10a50a72272b995d0b99392c28795b2f6484b794d4f44aca7a820a99514acb59ee5748090d13633c638a71ae564a695b654614214a536a63c4d8b38851464f52b16f54cb9845b4a10aca8c750c2ce7b95d2be4cd2304289d3bc294a749c21e3bd2b0ce31c4d8d72b257c498cf20253493832a1a20291852a861dea78528ae90a33c4989b1ae28d9f27c49cc312739581)
(k 9 35 0x11e1fc59c9f1561ac43c9b06b11e1f44d9de274a909b22c628572a230c8386112b09f41c41c194f757441d7310226ca308794650c8592b2961f4628558a95947789f0a912f2862ac9586f2a615c8587b314a894d1aa21e28c25e4fca914b0fc652a2274838ef0d6b28550ea27e2ac810a327c4187d35c2742ca28c43da728e0ce43d2f2866b867b0e21e6a8850d7136929522c2528570fa63d330999210d62ac308810f66b93d21621c8b0549ae11e41c6d0aa1f4c11335949e8153022141b8430bda9ebe94732a326838519aa5492b082154a29a90fa326558870ab10e3a8b094f28e52ca99b321a1ac2094525621c67a1e544459ee08093a184428ca94a51ca313e2046086b1365ecb78831de6181b8872cc2423dca909e0f43685f1161543a87d18641c4d94e498264d720e26c4388f03994622c92947136604c11de27c8794b0d7314b18b3966296618a71dc3dc4e87718a102519071860a95055d49c638518628574c527c3089d14e13e409525343e89782a86d3143587d1450f72149d0838e65cc3e85f1323f88f0c52ca4f84f9de29cab07d14e14e55907494154c706286ba4a549470ae1dc2a5070c55149085521a24a6397326c15410e1b4538372425184f3141e86111e214b789f1de49cc301eeb29730ee3f8491565347790a5982a52530418629649cb79331ee4e8779821ee4f55d0fab28518189823f85590a2ca665250519071ee2ccae96f594a79534342ac4acc321e49ca394f08f5bc59453947654d582bb1e0da6098e18631c5188518a2cd0b2423a8558839ee29ca528412659c2092f2e250463881594e5)))))
(br 76
(br 122
(k 7 24 0x4e89f3dcad90714e13aa38c32562545082dcf725e4e43a8528610d2254490ea1b4b70a72cca10de2c64e4cf0f727c2cd7134c30c5b89d28c2947103dca12e2978cf13a1ee9884b8e2578529561310c252ca38a7156204cf09730c2dca335c2bc2dcd730253c459331a6224e5131085284a586788520c34c7312e1129c88398619e0ee19e40aa650c9598527e12e4493913630c5089535c5c5910af394b516749c274a90d30c3504d5)
(br 157
(br 105
(k 7 18 0x224978399ee0c71eea885baa625ea18a8ad61695954f4ac6281ccf7404404cf0deb9a1e9593116623c998cf18a30c9295b58c604958b1b0a4e453abe0b74ac8082caa787e878c314f5cc25d5b25a50c98836a4a10e53ae216e294e506aae229e4f8c31ca4f5471470b733c33d2f0a12bc808678de30d670c31413145290f1823dcef)
(k 9 31 0x16a609ee1bc9992512e1f4478ef08333c548b315e4e42bd0110a15e72827d852e23945489314a21e3dd010c335430c6110e15e9385a8e213e62860a0e1564085a8af21e12e8093128e67825d0f26649c578c12cd651563dc9e87baa6182288a98c21645288709733c2e2678e231a6a9430d54c461cc30c318a838e510212e3146796610219e988c118641cb510d49dc51944e41f50f1ee49c7296e29e28661aa2182508c70a78c71464ccaf95324e50cc531a08553c5fd4324e4cca5aca1b51657316765450d6313956c2b6b1a8a2ce9e8999ca4c427e678971ca2745186796e30c6aa02a0851c87ae23dc5a8b30b3544938812620b62623498224e644850971822944d852a1e7787790713d43cc30a998a2cc5184f0ea30c878ef28441c1eea0a5a3049885b3541b43050d2721c4a888714131c4094512a18e2d8a51aa28c354851472d4729122a63bc7290f13a578619070c13dc7792629e59cad93114a2acb18871664f4194c51865050160c27caf850834a82204988771064f43789893e394c71074bc1869c95e1aa5487290e3bc31ccf1270ee354b30c32dc27241ca3875104c50f713f33d0129c18a13e3048309d30d0f0861ccb38ab07327e30caf10728c3142bd452a650ca796f13657c41c870971dc7792613f30c988ab13e2a47794e2a206d25d0f3542d5470a9ade50cb493d12a21c5283e9521cca093f24a0b75bd4514f51c53885272544f705bade514529412ce29c9f86195e5989f8af13628c4b844b4e2dc395410773544fc0fc433144fd5f0831633dca70f721c50c988832743554704aade1461cc7502f3145393e14a274c331d2b))
(br 150
(k 9 32 0x51ab621a6b89f98e0b51dd670872c6a194b0d7194294d30771a650c4fb3a2bc5ccb35c4a693d09d18a20e8690b29a4f4c314318624c5788598e2cc9e936388d541cce88303a2043b862a1a26cd88b31a618a618af27a29c429450b2208cf16e6145b428eb89022bc9c94529ad481c412ab685298a2cc678b72a4b798121a52d7136a6149c94529a288418cf21ea786990b1ee35c548ab102309a13b20548822ac348c709228c088514cf2bcd71a6146618a516602a4c55b4b885d1045790d35a534da99d4e430c698a51563dc778d718440827ab394e2a4a196919e53c528ab116a384f4c515e434d48a727c41c6b89b29e3bcb38f70b198a4e4978a533a52ca99651de23c41831c1349f1eec8a9e1949e89b32a548369860746987b9662bc71052b2a594ec94d2dd41062aca634579d525e4fc6044fb0a199684629655b40b23144ab02535391ad2b6665410590c518e59c952824fcd70a567434c7b82c96a0f66b88509f29c4986647514a6b4c50adada9cb222c65042da62a8e2cc5794b27286942095171274410951d45c4c290d16e20c348113144f86d1022a4c115326652c428a519e3dcc094d0691334bc7b8cf53cb18c306ba5e2bca28c3302534bd96330e2cc4394356c534a193f13f4f4c096329653c7bace34c638628a52ca2bca69852664fc7ba4625e27e9ea1614a3144e8ad8e4a8a314998644c516e214bda9e51c515a12a44f46994f16531c8114f34a6a4c188b272d698d1652d663cca9476045950d12a2cab894d43d01)
(br 87
(k 9 29 0x29ab29120827b8c08222ca8087f1a529aa2875304428a714a12e0fa5499e082294b309721c28814a678b35c4710b592b2868098634c0b2b896a07733c638c32744e44cc511ae2dc25ccf54456ca793d13f4ac2cd2706535cc48528c331c698369821827789550443c69847886a026199d12a2567b8b51121ee608389ae5085bcb52465443692715224e5292536a4053109793f13359cd712f4c45157124a50c67ace35ca689530e29c5b8a31264cc7b860a1a266a189d4045b553060aa657c9f93914e59ca889d4ac4fcb785331c404b792b07f4fc5395b0d64cc598cf48c4044b95121414e959a61a65048096f2d25446393f246a784e8b598e214498b328648c699ca069a8a979331ec29c959012a625c5b9af0ee544919860d7304ef01c83b96d152978b39664cccf30260c958b72a65444bc7b1422a24044993134c4ccc10a9214404c343d7309f9824cc3056f16729e50cc713149c21e1cc8924a2949c9de0e635c9710a25e6984ac8088f112609872825ecc085921e50c9989714a274728712a24e4428ef08e21c930a929c1cc9c8a72a248c9f8a910e274938b52cc26c49487a621ee27d5114e2fe6b8b2a824f44e449a021aeb58b733d8f)
(br 178
(k 9 33 0x43440814a6996e0892d43684f58142c3a8a328a294c715629c29c0785387630a1294510b294c301d951614528d733a43c188ab0ea665d105b9a635cc285a98e29c3a8638859863685a8a71567bb224341862953f21e224458d31de2149384194ac8b3226c2086396e1740e9510698c70c71cc1ccd70a522c590b5215850f22ac2d4a1946628528fa508e50a716e21e35c3c885314228c31ca4bc678d540415680b6220254862828cc324e16e4aca793f394408890b71866993913e428698e52b63b85ba1a0654acef0a12ac41cd520233c214f70b72a416e5298e35d41025ca114318a5a8d3092194928d519e1a66181d6045589d33a6c4ec82ca020c430863a1a114368809ca3485390118a33c33ca913a18a29d810a11846186192e27a284ef24e097214938ef0a62acad8cf152a08711aa5989290724e25ca298916a66418941304b886b81ae8098a2024b88b2864f49289d30e54835c713bc4cca098b1361fc4595641c29d511a61843bca111e3dc4084b88930e23c7b8c0a0218a548b5141284c109728634c284ef20e184478811ee438538a10c226c29ca510227e43c9d20221e728c10a12d4c309ea1e284809391522d45285f1361dc4793330e3dcb303386ba1e5488720e29c698b533c93)
(k 9 24 0x8390b2242242d12649c7b86b03a1021887b92a5a81fcb512623c458ab1663042509a29a3e8808c32142da6b927073254c481d0621eca08c32a2664c50b595f174838c32a2b381eb6a16353443d5b14154cb38c52a25a595087ad210b34d4d2945442d48114a9285299120217492afa14a3145587f1160943e8c1077254ef077b0a4f44a9412da4046d03e98243c348a51ca1c4354a913a0e614a8389896a1f4cf0732ac4a87b9660b30652d4f726c2a4558b240467879262184368810ea4349d2a20a33143789b2de33c21e4d952c7853d0139408b2ad3f25652c878e521a5a47114542c514f729a6b8558d71a6478a89410ab35c7b861102778a08d319e53825c6b98a20e4789b12b29c13a6b88530e54c8597b52c28ce50d7304598b530c1642d4434b75049590f0e216e2789731c1d4a33143e88111e12e1465a92618e21e9595329650c3e89330a858ef0c721e25cf706194610222c998730fa4b94513624c5b9ae1232dc8783c98a614978d70c328c4293f40434c42c5198e52c428698f725c7787b96e5381fc348a331c538b72ac4ac808a71511d42dd0f1ae1c41f4971162ac6d0d30ea598254d718e13c778f709543c5588f05a1341297d24a18a1847516a25cc128573))))))
(br 96
(br 106
(k 8 32 0x6384f9261344e84130a514ae92b2621845195225a28c6d0ea31c4b4950f66b82ca5486d12a27cd722412e498511dc698594f726c274b7026952258448aa0752dc418891a4274478830ca1a43898613a2547d0932664044f8f72ac59821a349265a84b84196e23cbf94b26634c458b307758c9380da4e8d228c4b8b343c20ca793f11e5046998e18e23c12c971cc146ae86d0e62d44a8ea15d13a5b87b95634c156ae8d252c2ac7310f2cd010710930b6514a916a1d43b93e12a1dc5a89330d3b)
(br 52
(k 9 29 0x2a50105486b86b89742c9f594a384b9012ac83827ca92760749090d3dc2ca558ae1dc6512615e3689597112621e808d705a0849093a6b422434d016543dca286a0d891258c80b5a664328d30f65b46586129625cb88ea1546185796e0b6b08ea202bc9bd372274ce989262684a0809382664c089721a1744ed8524e6945492128400a548558f71ae32c578ca1d44986d2426b4508b71f407a5484530a6544e88916e4085f49304b9651de9f897a7a50ca995f0a14cca2a560f716e24c83a566986b4509652e67b87b2a642c6187b8eeb18cb04f8b70ea24d4b2b6142a29531a630d0f14b1562a44795d12e1ee1a84510230c3397113b27c43c750721957f0d68c34ec4eca910d2ba2a4a10ca1563aa8e1960c31ee368752844086535c24c3dc892e243c618652bd2508b08b18e4ac4d92f20e1fc20d0f0825cca90fa18e4482caae90d2249596e10622c7b0779563b82a50f4042744499613e3a8d312609b1165485f0ca20c1e88907143c6387d0ee1d43d9ae12b35c8789d08793e4985599621eb392f09f1bc3b90d06d1521520a648c8390b1b49f16f4348798e0e699827c3898e41cbf93f0de10620e458771ae1792f2164cc20d0f13a1d43fa4e07331cd306d1ec106178430c6274998d33bc18c4190f26652c3d96e5098a08a24c4e88598f25e2ac9394725a1fc5b81f9ae1acb181aeb087324a4c5711124e89d93e408050931d45084e8930ce22cad8832f2614b889f27e5ec699332b217b3dcaf2fa27e968beafe18e1cd630969aea5896a0e1ae9384588315e65a420228931433dcda8a592f65424d476b43887a05ab88b8a4a25ebe8b8a5a7145f531434b5)
(k 9 23 0x35ccb1264a8b709a49427c8909d186b28ab0104972d26b427927654b280ecd7126ae8aea7614631cc51561544041b4931cca109524a25c7d0a113d30c5a49f32e1cc598b70956b43284ea0e2daa787d1565842da4eaca9683989709a43c3d9271de34c638cb13e30c1b52d0952cc4514b0c527cb501ca0218f2864b43db2a6b8c309393e574b68650f622c7b98d12eb287ba1e2de958ae8fa12a3f97101c92a2cca194f13e5c45587f25a4ec8787d12e4949316a578448c532a6acdc90b2c65c43f8831862169688b0284c51de9692b27c478508b524c27c3993a2fa5747792f4ec80a4210f12e484988fa14725c35c1c47507a22c2b8fa20c930c717c6983993e12523cc30611941065589f26c1364ac44a4a548594a08fa09f494a284b0be3bca38d34ec618b609343c26cf72cc13a3a96e09886711251a762dc9510707d6b49382921a20e4a8ab15226c2758509d51427c7307151d2d09510718e3dc87861b4a1549284faca4e85f0a32243f90b13105f3dc930638b639887a4e35cb507d04492e41c4fcc70ee8787f0be1cc2898622c9884c44a9464e94f2821eca994310f25c1f93308342c2f88f35c1cc6f08903f82f9126b9c120e51465045274389520de25cb31561ae19459d0f15641c9f32c81)))
(br 84
(br 106
(k 8 26 0xb28cb21622c31d3b0f50b714a6589b14327e246388a7a766381c4cb2ba43c7f0ca13a958a1a1628653ac21ae20ca389d98e43c9587b10e62843c970d226c43a7e52c4f8872860be558b78ce684c8862b021fc27c8790b13f4ccc486b22c5193928e6b88f14e3dc930c52142da17cd72964ecbd9673061ec09325d071073dca5ae22f25ecc193b6d43dd810c262412622c3f9812ce31c7129eb986590730658cc097b2ce54c978c713e6287b0d65647143c3154727229c53cb74b443c294712cca289584b47141c978639121ae4cc930c227e574b9855a0e1ae3986ba7229c7b9960d71c44d1271ee42820ead94f33a224c69232865ecb294b09f49c7128e1644d8a71ee1848b08308553c958d72dc59a820da16627ccb11613a5b42ba349ee29c9592f28e3d4b703f8f53dcab126988224224cb1ae388b713e4ac2d885272084c28b314e24cb5)
(br 52
(br 99
(k 8 20 0x314a71362185594a12c1646b09b5cc05d284c50da2944b8e62764a84a86612a4184a96e13a3146302e965285450a794a4f48f0f621e05d504409212025287b96a35c2d48313928426c9508129c08aa283a12a20819ca7a02082388a520e284c54b4181174a1314870fa114b987b11e204285450c5294404cf2fa20c308a612a0a60e6178d641c4e92309a2d43f8a709f13a62820d2750c2ac5b881106209961022dc4387b05b0e62bea18614ac1cc9f0f74ec41c630950da4184183d8e618c5b8fe2a6a384fa4e18320c4f94e7a83c81ad0f24e26c950fe5149182299e29caf)
(k 9 32 0x35cb086b8ab2764f896a0e458a512a13e4188509f1bc27c871c40e24f8fe1ec19c939b11ae24c2ad412e6779a10d724e5048592b12641c1c47f16543cb9b021de10e3bc8387f0f64f89d2841ec51c6727621432936067104a70a12dc494af08798a25455887936294315470c54bc3d88f14e2149d8af404495310a1184908810d715613e9d94706543c5287b10a26c4993114e204b509d3d47b897085842a4e20c929532dc2dc859530c650cd70af59c49d3d0e64fc1fcb995615e35c6504a96e1fc5292727e30820c99a1e52c55a0210254ca186714a2144a96a24c21e49c4045f0de494a183f35c4a8a115619c5741f88324e3996714a1ecc514f1264fcf505b9ae1649898934e60ccd90b27648c3788f20224c4f94e12649c2ac1fd53314538a7a4620d0702dc8f0ce2544e8a72e2b188114314e274d70a1aca54ca0a661065285b8b21cc1ecaf0a50e2505390af16e50c99a0212e23c6b9267b9960ca14c4fccb0c52ac3147b92f21e21d3b0429411f4b7029996988388ab4f42023ea5a16e4781269998a51c52985242204989452023dc4b88f53c4c42c66589716e8794729e4e44ccd70214b4289212d44ec658c541c48c25d3318a5bc1d88f20e5383f90f26c0e64cc9b0a9a4a53cad93d242654c286d0f26b8388d62020ca6b8fa1364280e89729435c6709b2ce9183e96e21c494a72bccf))
(br 64
(k 9 25 0xb307a9ae20c7295313e404a08852dc58c7b0b312c1953b0e626c42ca50cf2ac1ecb743c6b93f27623c4b94314648ca994106b1124187295613a2942d85f0ca1c44b8a30fe33c9f0a713a27ca28850fe5084cd4f2824f4919530fe33cad8a30ca4fca594314e0669da0229e43c9d94314654c9f8f720e49443c3319e1944288213e2660ccd712c25ca08e614a33c398f52a629c295012cccb01e99e2746785f0f65041e94524a4ec3790721e2745290132c3e92e21c4789b1de27c12e1122f8a511e2743f88099e659251664bc428e525651c7788b2ac4508784059929e28c2e96d4fc938f71061fccb1834ec294a094f20e33287971262a292b08788a6b89b14e216508a993f28e4ac439212624b44f90b15307f27ca110b29cb68658f65c46796a2e24849688927a514ad9592c20d750c1c52b13c35c9594560c2166ba4e2a64b4be93f2764aca288a13eb68a71312be49c7b13f276a39ea638af93b34e61c419070f642ca18ef29e4bc9589f28e29c5088b29643c4d8870a12d493)
(k 9 31 0x10708909f4842983984f8712248795e15e9890b09ea56584318a32727a84486314123c7b8a31361883989692b16d0131c9781cc389530ba274af20e18c9688b18a26c3c99e03c95e16c890ce4c44b89506e26c4187d1162747b08b0972bc318831461ec4a89b11e3d4988ca11e11243c909011144d90b18431c144678b61847a8a306395e4493b1065b831c7d11226c4388b11e2dc519632663bc8392728e394418c52a655841c25d012a614c1e8311011fc859070ec1c83d29611c2993330e51c9f14722c3d819d713bc4483f941144c509d92e22c2897d48443c830cf26c19e2290e25433cab11e4c4308f724c13ea090721643ca389c91e42826ccf15e1949587b1de49cb310b25e4b431c9f1ca4e4878b711220c4296a13e16766429843c8592e2ac448ca1121949984650c0f4559ee8080e4b3a1e54c60cf706248c33d0b10f31d6114f2dc584328a2166254c18c213e839270f51990e53110b20e27d210b39334fc27a229ee42c1c5270b720c20d0724232a288b28f711641c611caa0819caf16e18459d0b18e12a938579ca266a984fa4648443d071eccb))))
(br 68
(br 98
(k 7 28 0xda2ac4183d0623486731c998952dc6a9510e608a504cb0f208693a27c6908a26c7f13b1c42ac3b94128c2d85949d2140e25044a8cb1a46a9161569083a92634c67413e9d8c7504028750b20e61e9850a327631d2109259410e3c87b25e3bc4f9272843f85743d8ab0e64fc418ef0ee5087f16e458a38cb274a50d30c71c44e92e0ea7283d8c28b219c3985b1a632c4589b27e0c4228a3362214d092f1266444b8ab17d24aa892112a33cb5)
(br 90
(k 8 25 0x54c25649c9fa7a9098d24a142be95912b1331813949daa65f4929475840cb49c87b364ec4b93f6141fc529250a2564a68751260d22e63aa9e43c388f542c54c3950b54421ea993b07f3dc538c712e49ca38d74346154330a4fc9381d136358ccb5a5cc498870ea2ac6b82104f0c41495107513f294e512eb2852c592a21cc9389715611434d214bc4841092f2ca1ae189472a24e4cf12a16f34c3388b19e29451c9594e2541ec7315614e4849310f3942569d87aa861cc3b8a10fa4cc4986725c5185b8a10ce28c2d8732860e2639610d2434d707b0999ae5b89549c6b44fc286c0aca66d8520e1ae41d6109393f14a66d8543c59c9384f27e9e89514f4840f47b0b712ea985588b14624c4b8e612e928878652d2604a99633464ec288f72422554b32c81055a1a1c4d5)
(k 9 30 0x4049d0b094a484809512822827b9532bc3024089f8ea49c22a864ac9295b12e59c9f88f15e1ccf512b4042049f9ca0a13d4938450b2434ae8e50ce4ed470af1ec18c50a16156274a307343c404b293b4fca18a10ee3d4909534acc095d086a8243c809ee0e559487a4e0f70e25790f1ec1c42843d1ca4844e8190622568085510243c9f07b276a3880a16528908a113b5cd4f31c0a54e44195d28a25c4e88f08319c3989096332c5bc7b29e6386394651c87a0e3bc19c2ac5194223c514cb09b2bc0ab0da639ea348452964cc1a4e521e1ec2ac652166b89e95d10222c72806c294af156a09011061412bc4531c505911de43c204d70f642ca8875254978254274cb2aca79012c218e274a50a32141d47a8da59432c5909f434879aa142498272a0947294204ab12606731d630cb20c6b85394133e20ca99630aa184409471968090f0af21e3294b06325c21a578f6174cf05388312e254c71aa286a08712b614cb289da1e5ac23d07126214a987b21652c99863a9e4bc518ef34c25ca08658a11549e90d0a20aa9282a99e4840f74ac9d28e32c1e84e49d27c4b8833d4274354f525428c27445a8a014128d50f220c4a9ae0a21a4be9612422845190a09f09a4e4428390961a4f5242144439a605156f31c2587910a3689511653443ca31de434908508f521c3e8d719e32c5d16524a5785095d2964f4bc9c12b219c208513626846446d10222c285512c2494908ea1160d61ec308858f522c439a649c3b92312732c58c4312321e2849d92714c0c6508591e43dd2109510f25e3389f1163543b9231fc4e50105914b204c89612424e84853b10f2841f8879961dc4d8951de49d3316120251c7a99e0852847a88120c12a144d50f642c6656510228e638ef28c4cc2149c92f2846786793340493895a423bcaf294b7)))
(br 106
(k 0 0 0x0)
(br 103
(k 2 1 0x5b93b)
(br 46
(k 9 33 0x2a88721e1a4d327216c4587d14a4fc39887a4e5a84bcd30931cd070de25e49c8792e102518ef1361de5fd210b535c36825e12e4f9ee41c2583aa9e1dc2769794e10a8789690e698511361f4518519ae5b8428288ea1e48f0538b72c64b44d88f08729e7b9a614a459471de20493a1a06935c4b89314a5042d4a721a1bc53cb711e27ccb069a1e53c9089b14a1ee6594b0da22c978d70e64fd010cb12f314ab06b8a53dc6995e03d0952de6294a07a559010a54841881ccc51e412a628aa1ee368a30872425a84190d2dc0f2348b50e69385a8952de1bca186d1462dc47a160a51cc2190124e1b44786f10628c5b92e0b520249c319431a623c5b8d64084184587a2543b87d0c62046588f1a611e4b84b8de0ac518af29c14e2ac5b9024349292712e3144f12121a26820d6f12e51c25cc50b52162548114f4341562794e09f29d270c540453c9195127e4ac21c3b09750c3e886a0249d6508693e255391d41ae29c690ea43c2550b09e1467a9252ca24a3690d184c7284b88e5)
(br 105
(k 9 29 0x532147a87b27c9c8c30e653c3dd2f11621a4d8c712e1ee47823c752c6bd85b0c6664c788b30a1fca08c70d225cae92125653a0e21e12b17c3d9210970954b48794506e58c909250f22d46930a7b8348978fe5382f840a764e48510f20e2582052f18e4b48798614e1d4872dc25407943ca396e4ecc094b28627c8714730c368510e626d0116f29e0ea8795b14f4bc9993b12f29c25e43ca794516a7b9365987b92608743c12a388d225cc50a9a1e30c3b9de0871d40ae439ee50c4984e48f0ae63c3f90f10e53d0703b98677842cc331c1d4438a21de43cc506190a4e4b50c516a4d94607543cc28c728a4947a9532de50c5a94f0753bcaf017a1e27ca588b0e62d4439212be30a27c4bd6f0c225e3983092e16e0bc5714b2de5a82b8b541c4585bd631ac4bc5a9361362de598e21660e23f88b0d651c8389b66cf718516a1ccb789731c6148799f0a61acb194710e27c8f13b0f7614cd859a5e22c4b8c729c14727c6396aa187a88f0ae5ac1f8250a266cb194316f2be8389b0a61c43d8b50e643cc309724c53cef12f2bc1c428e2c88325c8794b10f4e44586386661441c3d13629cc5294a1)
(br 80
(br 82
(k 7 24 0x879270bc32d3d2bc9785311626c3b90712620c3dcb509795e3dca713e58ca3853a5612e858ef0c21fc628958af27628e1367ba4650c0f485887a0222c4084f9ee50d8309530c2d4628e213f4ac3095b2761fc918a0a0e13e7b8e61021cc3e8ea20247823c7119641c318b50cb08c9708f06913e9c8c329c2dc29ccb49cc7)
(br 52
(k 9 28 0x32c43c6583f9ae48c808af2dc458712744189308108109993a5b89f94e6b89b13e24c22cc509204f1968788b1ee484988af43422c952d42c853314a29011ae124778791361c43d9ad10d12621a6296a16e368af1ea1963a84d9ee255391235743084a8879963984984ea0e504539430820744d87728e4ac7a92d0432bc2550125c274658398ea4784a8af27e604a09212ba0d47a8552c652c9384350f12a25cb296a5f41e825caf1cc308a593f24e5383998a24c0e6314b2a1e52d0130c3141d4be96532cab0d71230c520c3e86112a2563689724e3d49089189b0fe18c4b93a5b82d44f2861cc1e8351ea4084f8e214f2dc2dcae8950a62048313616a3193f2861c4458733dc50c9f8cb2c24050b09512e1cc4087710612a809451ea6184f8c30a996e5a95e16e2dabe95d10e66c8094309d30c869210fa35c4a93f05a1c5410752162547a91e0da202b28490821dc959270fa254628b529c20c368610e622c6b8af13e1f4388298ea4844a8a72acc7)
(k 9 30 0x16a0a30c62787910626654c3e8832be21c3790721e23c4f94127e29c5199651428cf52ba6b84d88314325c1ad5d0d749c4783188329c254a331c18e5a89b2c629c5189d0b21585cc9598e1dc838d71464bc731261061961b43c92528a50c3d88f28e574268d602f2dc6b96512a26ca28f50711064ac9733a12e2586f09729c35c9786f20e2dc6389528c778518564e85a89f1de16a1e44789b43c9330c14e2dc9540418e1989302798e4e89f2ac0b4946958b70ee6185f1ea51c4d88b07a27c5a90a24e25e254b09872ce53cad83f0fa14c2f87b14627c7787f1ee0ac3b88743cb304e8fe28c478952ba21ab692129649cb2893342544b09072565a81dae61652d49b0da5747789505729cc50b298a558c18b54ec2547d0a33d47b8af16608f43ca38d72b6314434484b54b49585aac613aa585a8a221a1281c4d750c27c7312640435ca709d09d34a57539202484af09e92b20e4eca8b2a4a86b849a1e928578b720e7a8868b510710e0eead85303d8ae6b98a2dc4788392110a254154410ee4ac968c529c2dc6bac62bc254b292f12543c2d4d708724c4fd212748588794b18a8089789fa0e7a9466184350718616a6b86b9ee09eae8951632cc434a711e2f66647b96e2ac0b21ae5b8c31562787b12a29c4793a1ae2ba87843a9e494af050cf75945393f2a62741890d4044f9960a70a73d4c315e2d4a790f03898656d391390845587f1ee3145bc5a85aaa62bab28308f225628c9715c14c4785ba724f85955d12b25d0b09f32c15c7314749c15b2745a98627c49d0b14e16a42d210b52163dc368f554c2ca619014344055d0592869286b95e16e6284f90b08129c7f07f2ac4f31c75)))
(k 7 24 0x998a54ec659861b44786198e1cc4ed4b0c759432c770fe878659ee2664587b94e12e9f82750f4bc29623ca097b2c6528732464aca195b28e4cca793f1ee29ca309f93332cab12627643c850b714513b294539965986590f1866b95d)))))))))))
(br 122
(br 131
(br 100
(k 9 27 0x7b87509913e53a4e29c5884b0ee21ca385d0ea154830f71464785192613e6b849c408d536a2849186b2a4a99471264d87b8a33364bc9389b14e9c8b99120932165b43d98110e5bca92462245094114e49ca509f1eea884089390e29e4949d9472a650c2888123c23d231ae26414648cf724e4f853ca324c48c939365683f84392728c4fc3996212621cf732c4fc498770f62644389f13f49458d3930c3dc4493d132524438532b61fc52810c20cf72b63f87d14a2b4a386b24a5494d2146784f9272b650c9589395224c678a724a5586ba2e2d2524588a4a7e1149c82e8ce8369671121d4f72b4308588862862b45508133227c4504d95a23cc306d264a48524812e6549460c41d44489b9ee49ca485694e2a43f94719c4e587040946174a48993423c85490a152524a99590ce494b595b28e4e454471062144a19872ad1513f2b61ecc18630f728c2a54310633c5041cc368532b6408851121fca4a2a2da2a539151306b18454ad13e9d94f11549c1414946d52758c2842f9465384785394226c29c9f10a14e184a529e618b689fa2a10ca692b2b653c678790c32c66049a94d27a4dca745c1ee594a08cf2e219c288ad4543e8a714a2848b9272acc7)
(k 9 34 0x186419512a62d42c92f1952c61ec2e99b14a54c3ea5613a9a858cb53dc4fc30c8118e54c9a9391161444b8b509218e3485d14a6b86b93e1ae4e44f87f1166047b8a724c13a638f72ac42c09d48cc19712e654c5396e25c3993f12628c484ab32c5092b1530958e64e4f725a0f6a184da2a0f64e8970d710c1ec6306108a4181cc7f07f3dc29897286136218214f720c54c6109b19c102a989f2746914610627ca731c9795210b07327c5198e454438931a61d424cc30a129c2e85b49694d28a6a42c87531c81075544958f209f9ee65a8e03d98e2ac229471c49792a26a54c548a15f49a8512da0e4ac834ae25149290b08a2a63a98e135485b135210265850b2228a5b46989d6045f4c32ca2faa08148815443524e8ab10e0812a4f724a594711594544844b4c324c1d4618811e426a7b94a10e5395a035d2728e54cac90258d8112727e2acbe82a54f2fa654a084e4c495b2d64aca12d24fc4fa7a0a14f58d31c4f41eca55242dd590d713e6591548431c710c75444a91204a9632a624ca38a90d24f89fae217c378491562c67b8612de30ccb0a31dc2749383f1425682b4f71465b87b87f15629cb507f1cc9788a87923c29d2b12b25cb109f07b2b420c50c8b0e68a87f33c1629393f18e0e26b87512e54c32d470cb224959450c725635ca109d504a88931a630cd504f88b14e1d49589527e2564b8a924e588ab16e35499))
(br 133
(br 120
(k 8 29 0x2a622a3a95a9f9a916a0812b46b03aa7ea587f09f29cb98931462a25a4a5b1a2744dcd324626430d2f0c353c598b12661335fc63a4e05aae229c428b70f608c4a88931c698a31962749193315a2c44fd5b28653cc3ac624e418d513318e1dc4188714a32c4789b08329c1fcb329650c5b8d312e4bccf09f95a5cc9796729253c4e8b10b533c3f8931663551704fcc31512b430d4931c10d4513f57c4fca91323543b8831261a65387b13a28c31d372a64cc588b329e4bd2b)
(br 105
(k 0 0 0x0)
(br 100
(k 8 30 0x4585485190222c2a865bae2cc56a4e1ac4f94e4cc4796f2a253c39885027d3f2a4a285d0ae1d4a59270de4990a5094507a1e42e9410c219c2b87509923c7305225e358411165444482e84f8e6588b994a2a25c4508411024ac5495a06d2a44094115a26e5894e2c214e50899112294b9893116684589412a25147d09f14e2b4553dc1022b458c9f19629c4c8b32a64f4a494b3dc2084b1361f45285291e1464286b22e3b83984ac7526c3b87d07d15a4787b06b27c26c7f08f2240e6568754dc0a65694a2c6938a293f1461ac4489f1365398e0434ccad98f29e6642a8732d264c3dd632de4bc14e7b8ad25ea5856a2a1333dcad88925e5b4b89692963885485689f204790a929427c458a529e9381029386586d11e7b86b08f284529523f89b943296a88a88a7504d70204ad4fc7288b90a20c4989929e4bc1ca4d4a52e24545995125e3f8b130c2b43dc7313e294cf)
(k 9 30 0xa30465049b9ee5c42793312645c5385288105a90e25a11e409ae11e398971175cc9396315f1ec4fca70392945198e22c32c6b96e2642625ba4eb18790e24fc3987b1362744995f10e25c7b8ad20c23cb12a497841812ea087b0f24549692526a568492ce16ca884f2743f8b714e2d44599e13f286638d724a514a888b08a9ee67c2f89b27a1e4a18c589b14ccf09d2649794f24e25c3dc6b89716a9986788b24a2b44c94910e53c978d720c5386b9532dc498a327c07b95228c832dc639aa12e0999ae524cd94525e4fc49c9f2fe40952354a88992242c26b92712e4fc26e63897a964fc4b9270e63488b2da5043d8a724628c418519aa24ca89330ba264529420ad32c4f8971d418eb195f22e25ca295326e1464f981282534a792f2a24cc4c8b74ac0be93533cb12b4438a710a1fc4b8d516a284958a32cc49c7b88b16225c3c8a31325c4a593f1124bca095116631ce514f027a7e604b49672de4b4bda2e08cb686f2be5fc8a8ad2c629cc3))))
(br 105
(k 5 15 0x31d3709f4acad13258c2286928e33c4a8c30f2174998b3)
(br 139
(br 120
(k 7 22 0x6b86b90616e4fcaf96f10e4bc4d87324e5a87512613a50c428b130c598ad05395a0454fc750fe2242943999e19e2e86b96a2cc549271625786192e15e958568a906d152b1a9e57c478533562b4294790fe19c9f89f94b22ab982acd71cc58d2b0d5106c385295e4484943387b58c219732561fc5794e0c627e29c8333c2b6538af28e4aca48730e250ca78b530cc7)
(k 9 31 0xc7286116679231262cc2d4cb053cad28e48ca18ab14a22c5a99e1fc9e949096214639ee0bf8e6588a70be21c259271562dc598c71024b820ccf1ae21420ca793d31c890ad2bc338568c39ae1432c6b09a10b223c5389b2ce494be902b888b12e48c558931a42854709314e0931a45395a19c5089b1ec10e23c7b2fe5bc9393f14235c458ab126288918d712e0fe2c6639065b86b94a2bc588b325e54814a1a56533629ccb0f20f6449232c6504908c725e72825c10651c970461ecb19250f226c3f8254974fc539ca1f4b115a2146b82044793a6386730c16a588ab24e214448af1ca14e3dcc70ce2cc658ba16215b31c57986454428f712604f2bce50eb88f0f6588490f266cbf85d0e66343f8f724e4544988925c5988b196186a38ea0b71ee524832865cc398389ae22414351cb193f0e65cc5398e5094116630c3a9aa14210653c3c93d2046a8b11ae24ca08b314f30c186284a28f725d2f2be2bd2b02c9ee29c428870ce2dc7292b0e50ea19c958b709629c4487d14a21c558f71662b49707127e5b4c08f72c669cb587b28612c338b310a2dc8a8ad2bc5094510249c6b8d5264644b88939450449bb64cc083510649c590af24e7b94950424d610b794e6a87908f1aa1d46108752c14a6387d11632c4d8ad1ae5145785094e548508ab0ea35c4c89b1262b4598af19e2882829f839a6a14cb899f2862a49595e588568850af1b4b6985296564a48a90ea8a824caf162454a486110a6184486192f166114a712633c2b8791624085389f92334250c4998110a578a098e282a28a9394c9))
(k 9 35 0x1734eca192b30628c3087f24e2243d8614af09599d2bcd68610aa514c28811b43286d1b4f731a494378e21542489b11e29c3c8518478da308510891653dc594ce9ae1243c84b20460464551092164449410ac8f72041c5710a21e82c8f2ca89b87b2a627635d711d4ad02bcbe94b10ec29990624eca08a3544408712141027b92335a1eea995214e13e548659eea3828656a82938408204c72a23dc27c512b2256c89122a42a57108951c53956648958d72dc31c971452ca1ec5b93a25423c57810650c5d10224cac8ad2967b9922745b8b8a8e1271f4a912e5883dc589922dcb303aa8e04312e25435c9d31c2625b9962f21c457d7126622ca49560855f5610c75942ca5b8c20835c48104196e538931712c4a9050c9b9ee61ca297b19624ca90c752cb192326649c04eb2a29cc71260b454d3136e494a94fc4a92110a1d4ad0a91e4a08891a404f9ee3895b24e29cc726658c664cb0f22740e6549271ae19420c8116628c49a7e0fe2e95115e5a82bc3a89b28e388428a92049902753f08312510652c4d8ca9652b49d1661e4f712e324b10fe09d4dd3309d48428e4ccb112e58c3f8ab27219c6b88750c42805927d3712e5896126219c6b8ad0ad1b49089fae25789b98e524cf0674c728e2d44f9792625843e8854fcbd94912a1e4b19212462744b8b715e618564c70d71fc9999f2de57c61c670548d2658551952ca2be5a87f54413e50ca398e0754ed5328229c999232c69f89309f8d20f627cd7274164790b72c44844e8b11ae57831c9396315e5a8ba2cc25419c1fc4593e5aca18972044dcb10f22cc558b71372bc638919631562cc3f90667863856a8e618988b515e15e9b841a8628c5495b0ea2b495927264f1)))))
(br 107
(br 128
(br 135
(br 61
(k 7 17 0x6089aa5a6a9aa6185ba6a0da6083b92a5083290226a25c691bd1464986a89526a1ee9c8731e2288304a13244b46b0519827289684c93a22c3b85b8a32046a8c91425286098e33c1125289d18228a6489319e0dcae86b2bc3240bc358931921fcc318e304cb)
(br 50
(k 8 25 0x62826c4ccb19162f2b28870a91fc6921616c276349065b84e8c525a5186086914a4b8629aa0b6932608a509d9824a8c50e2204770e60c13c44c98616e67827e4d4a594513a59d632164cc398a307325c9e99b2a46a8891826581632a565314728cf0ae4bc4a89d0772dc788d5112305990a921630cc797313a21c4c8c5039996458cf13654cc909908aada5e1b4c511618a298a31af42c479312a428857051932618618ea18a348619aa0d2264811ee2b272859426662ada514a921628cc092d1ee3946a95932c788951124985481cd6515266c8b98326e53c9313a28c1cc54a5e4e44a82b96e2b699834996304af)
(k 9 28 0x1aa2e65948b94b2be61845216564418410d254c0824a8cb2dc3c48109716e3c4508c729416e40ac216e1aa519120b72ca3490b26631c4b84baa628ca90c5196152639330aa15c8592f1aa1165b87512f25c10ce198619614cc109b0b20e61c4608a622c418a928c3044089319e3144ccf119231c3995d12e3b85a4609e23b96e24c1e92d27e25c2293904b8ee629611921ccae8cf052946354c30c30a53149c98e0c614a2295219220454ca92ba14a509310a95842a44508b33c2a8c70a30a52743995d30c354c114c2945489718e154368c107409d2dca10b726428cc908a13a31c14cc31924e4a55140d0408c308c2a8f111e1dc5086d18212e3a95d19351428c549630b7034591329eada1261921d44b854a66574154735b4af05ba9e4f4b19372664fc314a52a64b47b8519ca146638c109518a2943152d112548c4897ab225e529312c657816c50893294348518ea324ae8968e61b43f8f705304094a478a78fa284a90c525c5cc998a285e578498b73541a40c4a13041962bc4194a1b46083a2ba354628369821cc775b410208f1a44995242ca50da1023a8d5182b084985194218a528a90d208128c438b095254c4c96e126448ae8519866482a460a9e224c70e519222e63851986304448b732c4ecaf60c390609461826186727e3dc968690b721c285350e61e419628c9d88f2dca492d0a33244093a1823543988728a274990c926c22830daf10e1cc4199909d32ce50990284992b6584409835bc6595d2dcc504c8c111232cb722c6786092e03f22e6bcb692d3043788110e32cc70810cb1142da1c435afe4c49e92d19625c478b730634829a7628c978314693041a53506a14632cc92a418acc8510ba132508519824ec4386912e20c4ec609aa32cd78c919e31ca58731dc4f)))
(br 133
(k 7 25 0x1fc18a499522c617f58c692da27ca99872ce514c70a792672853a5e14f2a4ce92f1aa22533050a9609728424d7330618c28483284b688f30262cad8652d620c278e6142b295314361c1a49d53c2855f18658c8b89b98e608638ee16d4cd2d039a661fccb17314f22cb7)
(br 152
(k 4 10 0x61a96518cf16e2bc7b9812d258c6395d)
(br 134
(k 7 25 0x1954b09e408c928c9c96d0f2224ae95f0fe22cb1937099126274c10c93dc3042f86f2be27c4596d2d21269b8730fe1a49c9aa1865387b9961ee32cab12f33c25e13e4e94a574ca8690a329cb68ab0fe6284c96e0a51410995b44993a1ccae98a4d453c5599210265865ac613ac08728a5196578978a992f12a52c3989353cae8971ca448649aa16d24c4f8af305330af18229c528a313e09953d2d31c112608448c152d17)
(k 9 40 0x1961fcc28f10ea354578c71860659021fc5393912e28c3298a1a4648a122e9f87b0ea5745b8c1186b68e526a31d210ee604a58891a30894fcdd9971a35944fd730c15fcc88a48e60e65956d2724ec3292d0ee28ca993358c45cb994d2a6bc8a5a8a0c528219e23c728cb59433d7d25a548294cf192578508ae25c5186292d29a4d42a4cb27c2055304fc9c98a23d6d09e1d49a95d15e1a454ccf1ca52d3b1aa1ec1fcc309b15e32c1a4a91491ec23cc312e24c4f8a32a65b4999821332bc0e51a4ae8c50b61dd3315e21c8b22e18cb28d510630cd787b28233cb716351d4f02a4648cf1aa5144e8b7996204438e6314354ab14a11ec1863a8e11e418578578c13021ed9324c5ba2e4ec29472aa61426189f86925c45c77146ad80a531d4f272534b094752c30c732d62bc152398cf182324c098718627e5294728ab98c492e2dc27ca32a658d3d0af59c22c324658a728a53c6094233c5854913f156274609262ca504af08f2b6c3847b4629666d2114f292604658af2e62964fcb19534855f14f30c4b92d1465bc9d94750c1c52da5755335e29d3b30a28c3a89f18266c6387b3dc0e611e2ca9f8c0a424f4a134e33c13a8b95eb18c4a5a25ca585316354c5fd3b13506345c298ce2c6b5845d6150c5b8a196328c99a6e18e28c538af186304305ad0af66c3247b28a0ab4e42795d1021cc618529e22dd651492643946098a3544aab214a4e4204b70c92a4a98892be1125784b99e27eac9951863042b2a48813945654b14b4dc314b68b715e3954f0af14a7b91712a4f46a9651435152f)))))
(br 120
(br 135
(k 9 29 0x2a4408c10fa2e98508e1cc9c9652a620c2a93524a0971742a94226c328218c112a569260f62845a8fe18625c56815ca131ca5093524126608d6112304569960c1354b293524a26c638b5052294750a5146304d796e14918225c388990c12844ecd508132c2d435a5ab5e4f44c916674478265331062943f8871965b893224ca84b9862a426c54b921746905298e254508a925e1832dd5332a07b264c10931a40863dac613b14c6096a0863983499657815c56caf25e1f4a28951264486b11e26c4b85787b31c2bcad2664ec2d4cb14908313c998950ea654ac93124a514c10a8a8a59ca785714a31ca98b7ac626c99a562563325b8578723f8650d55b4770c12da2941426a850aca4949e87b2a616d0f63b9170a24c43a8519426bc4aa925b88309d9464386a86725c0a65b91e0a50fa144a3022c432dc989731424fc4b87d3366bc958754cc419361cc2de4ec5716f0a14ec218811321785a88714616c4186516eb29250418972d54908f1065284d8fe16e26c6b30c142ca95213b4c4ad08114d3541a54913427651850ada294594ad15249824a988ea1941dd6d0811ec5945a8d211e2885ab1e0f6146619aa0a123c9d82e2b686511e1d5654ccb70b72a4569962622943495e4e85a8a4982276354b70e60b7224cb0891ec32cc313318230c4ec8126c274224a924c1d4950cb2ca1312561cc369864995a1822dc4995e8a8998a90811654cc20452ac654c4cc978973129d8a99062a64396a1532a25a9630fc1525b89a13a294549321024d85b1260e614526a4c497ae64c9ab0b60935cca5022565194524a50892d4a292564c54c4309b1122543b8cb58c1181dc9d1ec1ed152bccf)
(k 9 24 0x638a316e4dc9394310623c6784084f9821024e87912a2b4771735041372b48124c1e44c4ad32c304a085522424c448ad2a41262d4810a316a4f8a91741c43e94311213e4995e16a26e578a716e26e498c319e11e658f613e2ac32cb50b24c450caf1020ee388c299e24c548398cb5cc2dc9b0a91126392b12730c1124b8449732564dca187327e1149d07127c1c4a907b32c224af0a924cc11a411232cb52be28c7786f11e08a0be5a98219621c5a95224e3f81a4c10ee164449262c65b43a94526228c499590da4ac328830fa104a70931e41a4658a712661813a4487709d49c5aa924c45496e6a8264a716e20cb558cac96d29e23c2c66a8b711e4b4a715214c95a9214f0a6564c995d25a5bc4a94b525730891cc2d4cf1861c44c8d20d20d229c959730e22d4569864e8b99430ea0d2618c72b2264a289515a6086a8a709b22cd50ea5ac218ab0fe14c2b8484895cc4d8349062b49587325a5b4c716e30c979421163b819e4c88f0ea50c508ad15629e6386b14eb198314a14c978b58a115a1f43f88f2824bca187514e3053f30e5bc5b95e2da50c3a8a12be51c928ad26e25eac9813064aca58c324d17))
(br 100
(br 87
(k 8 26 0x26a05d06d4843789315d2429d912564574958829b93f286484b69332b25042742d12b104ad1491d42924484128a3c820aca13e2b44ec75304304389592a4224558a70ea484a189b13a434a4a4e8a89a8fa2824c95313f282928ae92127249cb6a5e24e286a29612421d49aa2e2a649c9289f2c250ca08930932a41e8512ca528909352842a69a84e9455441ec388aa1d44e52524e31e9789794a3044dd1518f25e4e499850ae64d4529462c2544508c14ec1526081ea725740c8a50cf5c4305150e65445089d5950f)
(br 101
(k 8 28 0x9d10f1864544494110f13e21e409612e221c9d051a2a3c8a2a4a22a909532b41c4c52b220c3e90d0a30f221c458a090d0e2628cf14252814a4e9632a28790d09227cac9210fa2043c87723c11656a2e14a17c378752ba1c44787309f13a1d4378cf0ce514aca2a09f28caca0e2848b95609f2b493a16146204868a50f6284378cf13e42c3c8f729c0ca618fe2660811165294932a4d42895924d6143c2940a553c229370f714a1aa9f84158456a1e498e22c29292722e116a18a12421175cc93a8210224ca7032a1eb189393f20c1aa49941454504408a70be1444185d14a284909462ac0508e68792642d0709ba16a989b90724a2043e89d13342c5293e5481dd4532a5044f96d0a913a524378930f68a9530554848b85489f42c5088a8ba15a3a80c62788a5b44195305a51c909171652041fd0b0ad30c3d83f93eac8548fa434c1)
(br 80
(k 7 26 0x3a8870d54d44094143d354eca98619aa1fc4594124c9398f1355241868792718e23c4c8810f654d810ba0ea354890519827b86a8a2882b287d12f2ac13a6a94e09d21e6a95216f30c4d89913a2244087f1161568b98a18e9289f0c70ad0833543e8811544d48b1352a4928c50c329c52443cc318e2045143db02186538c50ad1025493a85856a4216310f28c43d3b1aa2a87f1521f424c6188f13e28cc11954943542d41c42ca5)
(k 9 31 0x21a314c292b2964cc2ac7526a544a283f84d4a327c628cf18e22ca59732668a95324a25e90833d0d146528514c12b26043e8cf0e621c4795343c314c308309910221e6a8ad95a21c305470274a48ee8a89914a4f85598a504a309d2a42b49394118a2ac54a5e33c43ca48a52c23dc28d4f0fa35454a6628259428d0725e1f5250a31524ad2118f2de10c3a9250fa23c7794f25e2954310f54c27c9294128c6a8990fa19cac8750d610c3dc4e8ef29421cc50f21564590f1dc16ccf06294a304304790fa1d43590f19e1f89b058c9f36a3b8490fa418102609464bc8788f0ea1e4628990fa268628c10fa21c418c62ca27cc72a6868568c713e4bca70c508a9432b48711e1c43e88314e264c34ec31405e9f8d50ae0d55b4c11731595253319b30c2087b2828a8154c118614655a1a1f44345493329222c4e94a0ad564a88a559413e2b45388f0fe082ac8c32b68a8294609ee30c5395943454b0214a15a30c9aa42a78294869532d21f53b4944ec9787d24a30452a962ca2acbc9432921fc5494115b1474aca4ae660466cf751423c544b689d1452b2c885514a56847ae21e43f88b05f15a224a989b3042943885844e97932221c8aaca4d8b0aa622ca28c12a41c4514ad33c0f630c9595a1547b9711821cc6a8990fe2da5495319e26d8109d08b2954902a946544409151aa6287d43c931411412a4c199b14e514c09271aa31cb18c31493051709b1590b619ca90ea1ec24d0f0710da3dc7f02a926458831121f44cc8794a14124cc518633c5396324e31d0b))))
(br 96
(br 106
(k 9 28 0x21e21eb69872964fc25ca90894545255913a4996308922a93827ca92b21943688a8f21f4224750f62548696316c6382550f30c4cc4e8291121244593621a4acb71152d4314a48c32ca2924f8b741c1129390d0b654ca59370ca1b4988611524ccb28510e2064a184910d43d8108a8b71164bc6185b93a4f44988352416e25d4941c3883f8f223c41c990da2a4878d204f8652a43e8c70ee13e1d49d04f18c24c311360fa20c4d96a1a428cb74542741f45b30c3684484dc8927cb69310e230c49a1a21a4c49503ea1a4c84ac28d6f08a3b851a2a4cc2d9270932a4478550d63bc3895303889d24c97054a66348c70312d46185b49514b1b4938711d50f4ec26c5b87312e0ea2286d15909892e0e4932a42dcc312a85826c978632d44c8a90771cca193f45c25e8590f12e0a42dd6135230c3a85ba2e1c42741a4450ea5a87712a5045054513e13a5184105a8d28689f8a921649a5a0631d4b7a5e2248385cc278eaa79653021bc9694525c58d1727e5044988589330c3b8618620c342d270c722c0e64c93612607431d6d136116189330524fc42cc3282b8869c9722e0b6478930ee2964585f1de57c7b12b2a44ccb705527c518548498a95b45b89909952c6153d0498462658114f4b4a68c08498bab28499861ee3d8259122d45343d04e952544c08550fa2d4a6b3207d1521ec1588928c22cc71861541e99929a189270a91163dc4b8830ea2644f43ca1)
(br 52
(br 138
(k 8 23 0x5d18a0c72a42e86a0d63c81d09a2749f09f23c4999d1120a6274a584d9062a48392b16543cb709b115490ea21e5683e8b51122b4970b7126c085b89b12e5cc3e86f11e2b47790f1ec2ca16a2c64d8fa20c8684193e11449a9250cc09410e623c328ad30c2963dc9f0e231c4589713a504568ee08327c3588916e4cc09f595333121049d0831d413f1f49d30c2044f95a1ee43c934ec1524987b0ee152878890fa30c274b50de23ccb13b09f1594cc2b91215a498498f20f6478498fa126548a089f2dcaf)
(br 133
(k 8 28 0x1741333149f08b31c908b728424e62a5a16e3e931073154618450b70b71fc3a81fc730ea30c9f0b713e6287b90618e4481f549262188a6224959991ee43c2693127a0ec5b9711062840c4c726438aa4a1a5a80f4b52041ec0fe6187b2863dcb52662044c85b9160fa3a85b8de18a4f93a24e43c6517d0ba5e4208711591062056532a2847b8612621fc5b95214250ca795906a2042294906b2a48f030d212ba20428462c7d52435889106434b50de23c5492e0a94cc4b92608f59424d2d30a56858c58d272662e88f2d2564ce95d04d87d08f265491521329e92b14b605650c55f43141f52d1d45e5950b7104568710ad24c4084f83a98e449ca14b2d4c993728625c5c4a930e2c6c08b1b16504988ad18120e524a10a15a458d954941ee224810a61cc4e8550f615a4949314230c594228e51d420c8796a314cb)
(k 9 29 0x4b41fc4b49f25e5a8868e612d435652861541365a85b9164ac9789f2a611699a9212d13b24e5b873434ae88119445c8f09b30c30c7511749426d3f08b2840a113c9b08a4dc9d8752be22c4793f28254c3789f102638a492d25c2d431c4b87511e27c9d127314929592ba2dd0708308327c6386d08a5cc4e8650c650c9986f0f613e3a88f0e67b830d17102434cb03198a20c26c3f88b1968b8972662dca909713e568ae85bd171cc29e2d50d282938a925a4fca195e0f22644ccaf099654989590fa23c9e92510250c9f8cb12e2a46b52d0ea30c569ca05794f3949286119661cc08c345c7b90d2665b49894b24c25613c9b1961363284192e154594e511e136568a11272bc112b285b25a24e4e8a10aa3945bc4f1522bcb71832569281ac4ca663a84c84d8af4cd9b09715e16c40a5e0fe09e4c8b724e16a4b8b29422b4630b714f2961fc2b93660c50816cb720c5688f12e2c6658419ee18e26c4b89d5cc57b1211254c4187f15a2925092d15e3d81d56524a4b4ac96d13222c628314cb2a45792607f5954927e1c49885527616c498968ca1bc9d0da204478972b21e44c98110632c1d4a115a1265949e9532b2928e530d0f05758525e30cb89412c2d492d27a174112ae97d0fe274a993f286286838bca5a20e9e941654ac84e985142b684e93b292714da8ea07b96aa98c30ead28a90ad24d21)))
(br 58
(k 9 29 0x578cb0891f4264b51422dc15a1688312a1dc2283b82f8e22dc5785d26e15ecda6215a3c82b4b287215a57ac215a1e45a9960cb5849d8ae0811e58909f5242b455096a494b28e20c9f85b22e2543b8731021024995126e4ac9d98933a448658ad12466c9889d0aa2081ec8916e24c7d4541269f9632c231c8b88aa4e0f2a4849a4208224c770fa2dc9684e942264c30934bca981b40f2b0902256a482e9321dc24cc525ab684912a14652c508b732e53c3092718a3944a9952c21c43291516a3e8b294d15a5849e8952920e4410810f63949596925e4484b85a8e296d28c3f8ad1dc49caf149454254cb18622a2049e9264b5590f70af454929490992d4454928a49962849d12f09272a628782a87d0f24f4369212f228624c8916d52428c3693a2da4c89507d089352a496e16a9684984caca25c3152f12a28e58c928c71ee1fc4587327ca9ab225e54c388c313a208b289d8e25e49092d2b413c3e89d2850709f0a10f25848aae61944e86591e204ce819112196568b72ca16aac8509315242b44911616a1fcda9a52ca23c569950f622c4e8a10b50b52d0891f41b45a82312b4c4459590a12dc4489d26427c6187903e2044e8370b661c0c86716d1849687d0fe264ac90f12e52c4591524d0b)
(k 9 29 0x53cf70fe4ccb685f2d46389511e0fe5ba1e4bc4cc4b18627ca083f8518aa8a8beb3a13a9282aa420fa28d0d0a316e4942dd154c41942d85944b87728c1dcf716a31c358572a630c454b71f4274710418e50ce448b50518530be31c368ef27a5148788f2245b8b626c1c87915428c45489054aca54c7d13e48461ab21ee1545489a0aa5156d06b13a13627c7715a2dc8787915298a762424f41ac569590fa7b85a13a15227c9290d0aa2549392f2a650c064b520e9d89b31430d172161452560e21cc3393b26e25c458ad02a2242290b45408a8aa0e3949288f22e22a5b50f05d0da7b9520ce6183690d0ba0728a86195a13e23ca9112394a30478f222a448aa22a3e9260f613b20c9720e50c25cc312602250f1f5650ae484a30a945c24cad1212c64c43d94b2664dc4584f08945c4e8a31cc12c9f1bb2a630c858a092627cb194d0e2484d496d09343c988be0ce28c3887b18624c8b89f0920e45505193a1fc4f88f0f28699616e1461020ca4e83198a17c2589b0fe4c4358f743c398afa6607b1f46299507d5b50d0a48fa2247294d2f24c54114b54c771270b196d2760f658d2712e1347d0762ca3392d43498844a8a50caf08793b28c999530f6262868af49432a5b4628614344e88f2964984994313a2c662a2e21e18a8b84a9ee224a109289512e26c50946094729630d61949391716e618514a32de52c998e515e4c49293e0f21ec4189b16e30c989250da23c3e8128fe22449886a5a25c7284513a1950b05d0a2a9228c932da4ec2088795e15e3e89290b4c4a907714631cb289f24a2bcac83b9121fc618730af45c8592d13a0ee629072d499))))
(br 134
(k 0 0 0x0)
(br 84
(br 131
(k 8 28 0x4b4b98970a245ca786aa1e2ac93039a7e1e4a10a15bcc187d09750c4d9592c62da45ca39452b258c4d9411569692115360458c2995d2429398a5240d2859472e64ec4496e0932944c9461421c4529ee0e205d3149d89d24a5248a8452044a8830832c69682e8a123c5cc6709f0de6a859d412924ec9910b0b625c449ab15627ca9993294504a331c26431c812b449c5b8ab12e16a2b455a7e3dc49da30b7126ad8330a622a484098672de3dc55ae62c6a389281fd3f22ccc95b28e5bcb186f0c524d530315634fca79a307e13c3796f1ee49c63850434ac65b8ab18c2e66a95328213cd396304f53c378e628ec184f8812e65191712742ccb15313924ccc89f216454b796322e51c969410f72a66594f24250ccf)
(br 135
(k 9 30 0x24c7111e274498fa659732c654ca4831594528b52b20c524c3f28a19e2688f0cb31c4d86394640840b421444516e14a26c3e94925a514ac8b54bc24caf07d28416e23ccb18e1cc4949b0cb1c445851481116498cf32a4b50b08596e31c4589b10e216508af1469889982664087f5c45d0c620c568510a50c74ec67925063454288650b732c5683096a25c21c7309b20c32c419332da4accda62b089d8b0ac621c418b0aa61fc2c9790a242d9513b11e54c638e216e9683895e05d3dc9288113a32ca101e996498338b883947f0ce4989518e658830cf0fe0cc2848307e4cd632a607f204678a50a24d98a14231498a5e348378a100de349964bc9e88725619c4484128a498b8853294b1814ca131c254a331405a5091512e5146589d184284348b09965a8a98a514425c9597303190e1cc4198e988358950c64b4a9830a164ac5188909d1125096e6a84b8cf16a26c1cc2d45d29e4ac4786314620d3116524aa98a290218a6a84e98e4b499)
(k 9 27 0x5685684e53713f4ccaf2966795910e0cb0ad26c478831023493e196102a489b2d49394511224e2869d87f1121cc578a313e5ccc70714ac49c26eb295f12a9988925628c5796e29232c1749d8712b6b88caa82282208a331412b5c4c52621066383496a2625b818a925141c44489b292a09aa0d22bc628cb26a4ecb195d296292ac8a1b2a37e9583e8ad31a5c4a58a32725a4ae93532ac483e8820faa0a421420d258c51481284928790a390e6aa862944c98e0e23549086f14a2641591607e3382854314e4ac5b0c72863545596a0c6678ad04544ea929396e24222831d4324e65890862ac664c4c8cf1962dcac94b5cc2d4508e62c65ac5b8c70a632d2d12128632c6395e02643fada53c8b31428a32cc98af4fc568b6b0e17c9299e27eac857ade49a2e15e24d2f2a629628659cf725627ca983492d4dca783149f49c9784fa6620c2864f9160b518c458f72964bc9994e18e4b84d93129e2643888f28a6785095a2864cc31c7325a266218ad0f716a6785310627ccb03f8d231c9684d93a142628508c21162d8a71966a84084584cd4f14e9393d2a6194568d224e508658a10691429995319e2b44388624e96853d7f4dc9592f2dc18a50533142266458ac8be1426a88f22e4c43f8f724d0b)))
(k 7 21 0x18e18621cb513e0d41544f2743e8ad14d224810692ac5b8658b71fc31ca712614d1f4a3049a2e2e852d3516e314c589724e6f431c5ba5a3a85b8ad1861cc45ada11629c4f83c98a4b4a58c312e24c9794a16a2c6639ee4cc1969386f11e24e8b95113a11e5686398a54c9589725e18e49d4b0c314b186294972a624ca8a9e11625c4993515a2953307f0b531cf7029a665ba1618e5793b)))))))
(br 97
(br 135
(br 120
(br 33
(k 8 21 0xc104289d1e43f86d0b714a214813024d83e96a2bc6a8639322c43884b83543b2744c43d8ea32660d9d0b71ac13ac195e29e588a787d6041acb387d0da09e638570be21c42dab26c5248b92f28a29280a5613a5244d9de12e4f493284274638750992bc5895a0a9afe4b84995e302304b72cc4387609e4d85f0d61c42dcb30ca10e8a8730b316c428af0971f451c9306d2b4274a39de27a938c709734654c778b115a2ccb18870af126c3a569d80f62bc3e867296348530af1fc5993a28c5145b9310ce544b195f27e8591513d24c454929622b4cb)
(br 202
(k 8 20 0x1452849f89d29624e5c4a595d34e6592f15115eb387f28e30452d3d15a65860ccb42c9f89a93d27eb994553c6640da2746ab269e8a528a2649d0f2634369592a22b452ada2a68092f5946049e92f28a4d8c992619d60c4f56d27e9d89a853d3565c2d69a8ef15a605471734bc608a7a7e29e638cea4e9886054f2625143f94b2c60fe4383990b31c4984ea2e9584ed3119627e609631732bc589272ca8a8b89512fe5a451d3f25e4ac4b8872ce31c544af2a65952508104d9022b8b5059354ac875302674a287f1261b41b4990e249485)
(k 9 27 0x9d12e4fc2dc509824bc359c72ce0d64f94930e12e9391705321c274ef06b1625784b8b72563f85b98e13a348d515c658348ca4d44aca513b1e42947524a26a989590528ae1629aa024fca298122a0b22c4af0c1127274588d605285e49c9d0f261c49ca792b2962b93524a604a295127e2bc8aa9216a2bc5889916e2945cc32c60a9e478b31365147f1512920d22854f15a1964785094a29263858ab251452465b028585880f22b96ea589f0974040f62bb2658c3983e827cc115c5b09711e578c38af2624943992b27e59c938b122e35832c9716e19c9793124e3f8a482b8ea49cc716f2d2182a58a7ac62c69f96704d96a328ad16d2629e82a9152a2c0898a5e2d695865ab285b5e14811e5b8812844185096a564a289718e13a2d4659821424c82853b14631ca50cb0b63f8178b51a94f4b1131145404ad1490b632c58a2a0fe2d4304b12a2c0a8e09d204528c73025e4388b504d0ce14a3a87f07a5e42c8a110b2d44947115a0b26a8522641fc6d21425c11e19c778b503fa6251ae62b44389eada28ac283293d5254725645c4d9260b532c20c6590a45420c5b8450da1e4c10c126c42cb306392f2dd010cb33a304ad132202182988348b70ea4943788710216eb193a2025ccc705993a61c568a49822952702db56c1808cb6a7ab29421965244c53f12f49caf14926245c5252f24c24c5a90b60423c3a89915a4943c87d14a564498af2c57b)))
(br 128
(br 99
(k 7 18 0x58c2549d204294995949e94f18228a594654755bca50ea5ecb39355245edab0a551c1d49716f0975cc9d2843044c89d0b657c8bb3a095515390bd8bd93a28cb18732d60ea9ca9e9684c8ae869ade25c9e84a982274a14c409f60c5fd2b284b28e52c21ed4b0086518970e66a8ad132294a10f64b5812b210e2544789d3021ccaf)
(k 9 28 0x22e1969c93b2d65fc585631ab4bcaf2a651c086578508a5102478b125e5180c93a28ca10f234cbd90b2e64acaf87b0fe54c658b125e5fc5991713c15e8b92f043a9e5cd5d2d654c85b260a3162aeb2e0b1574e50339af08616c2fa8e0f4378b332e28d6f03da8e2729d96352c1a4508b316214f5947512a0f645cd51171fc51c1852d1422cc2b0de2bcc10a10438d58d69c9972bc609490c2b38254478a12fe32c238670d65ac45d2f2bca58a32a64ec731732f60f63054b14f10d394a996118220c4e97b13b23c4f81d51c2c451c7b26c53c608e52f6c98a594d4ac2d2989592ca4ed2f14f1835ccc095d332bf8a78a145c3042749594b276528b328aa487289d166104609961ca4ac4e80bc7d304338528d2146209590c132c53cb159c53c5ec95b064ecaf0c508f2947289b22e1a4264af1949714f2760628571aa4ea9e4342754d0ce4c4255990fe594ac84a89daca614a4982b78a3821ade524e504e9420fe3154911e0d6158218b2942644328ad25630830932a28588996040c2524529356a4a997b2cab18184a10c158c568c51621e4cc86089e0b67287f0f411c25c0b61349d1063956f09d1620bc628ad106c184b8f21ca254c104f12e51cc094212e3fa9e0fe53c0ac972165ec8f1454bd2d13b0b615c1186b05e2b40f66a93510e1fc3a856932308b134c5144345197310d5b44d49712a5144198153c3f9594e42dac196112e4acb19972bc1422b43595f0f65acb18528c223c9d1061fcc086532c0f26a87d13e2cc4799d07d594254b10751241d4e53025241e4c513619c2bc970fe0f2568cb574b7))
(br 100
(k 8 21 0x15151cc12ca5244d87d14a394408388e50c2429272ce41c29423c4395a2bc4d9272ce264a318e0a315e498b316c21c30545284304508a532c524b184ac1842d2844089b0322a256a8a12f2844d8cb0ca2a8508af22a2082856d43445409545115184b184121a60831d9115e194a38cb13e1fcd0a4e1aa1fc4f8af0ca21460ac215e15e938fa1965293a08f2da1469589f284979590a153c1f44d16119c3044fa4e2e64985b3021fc27ccb0932cd0b09b1422145287d1020aa5998a1071822bc8f0461ec959671de49cb1)
(br 67
(k 0 0 0x0)
(br 98
(k 4 10 0x4a8e50924b8aa1a416c7f1de4546987d)
(br 66
(k 0 0 0x0)
(br 88
(k 9 31 0x28d2d1ec2c93127e58c25c4d90212e238ad12a2cc2045f0d609e4186d0971e4284730b60552844192615a4946f0a123c25c7f01a57352c409071655bc4186f25e2ca4b83d92a4e49384b8a524e4bd2d05512f4b45b09a89e3f82dd6524a254b388327241c358574ac52c2cc9724c9d09693d11e26c970e62b23d8a325658c5693114f274e51590690a3a9e4f4e52c25343e84107b2552d262664959820952ca5b9de07912e5b84716625441c8301784f25c5b1631ac51c9325e2c652c6091e12e95860d0717c166c186b15a1f44993924e20c478de09325c730b725623ca30c13bd3b1472762dcb19270b713b25d314542dc859632de4ec3593f2b249ca38930fa2548a849c9293f27251c9d22a11c7f14a1cc5a9070f22b4119670be1bc5199608f0fe24c5747d53c658950950fa118370d64fc8a89e92d58c9784ba6216e9d86596149caf03c8572849d85b93a3048a8711321fc5189b2ce17c3989307f2bcd3)
(k 9 27 0xe28692e3496a0ea3689508f1260a44d87128c22e499661265681268b96627624c5b29a58c1481e8e259c778c716e49c8102647d08a499870f21b42848f12a2cc7796722e31c5b9273541962d49682521a23c508455b449c2041f43124e4344f96a2b427c451a40ea594a4b5a8a805b1f4b71423486d08a208b8822a9243436871035204a68a216a5245500e23d96a41c0286b18e16a26c4b86d08a3e84d8fe0846915a3bc4f88f29a1489b11ea494725a184148710a21149e8b314606227cb529a0d22d84d0da3284c4752541d44c43a84a2541a5150aa22a434418b3196254ca882284490a490d52c4b8814942f25953d12e4c4a48452fa5343092d12a14228915012a284b9711666b43086d0d623c1289f1024f43a8b528a20c969320521064a8690da27ccc89db0a1fc0c84508f24c2549692e30a8a9aa4e80b892e4fcb38791a43189f16628d492d44a827ca29662744a84d09728c978532562dc4d9021963588b8a323c2545b0970be14c3586d0de26c3f98712a23c3e8791464985a98e1965685a8a4879062254498ea0e42898128449c0d293a7a5845ed3f4b42849e89ea5a49453d7325624c9902691e24cd542c31c498b32c649c9e94d0e2284af))))))))
(br 131
(br 105
(k 8 21 0x13f4b447ac625d6f2be56ca99650a14fd391323026085bc85a9e1635bd2d2a6242a18b18de2caaf8d225a9781790b1dc2e64b88f2a24b49312d0a7a5a29cb15b42ca4984b4ad3043bab212d53cac91524aa38454691022dd4505692633849858ca120c9789d14a29d490a10b12dc4b88728e24d2b10a25e142214cd96d31a45cb195b10e859150b1947294ce95118228cc592b28a2928a8ad1629f89ca9e11e25c8a8c525e4e5210a7a7222e569492ce60c2f96b30256ca186f11e514564834b4e9)
(k 9 30 0x5091527c528b116e9d94f2161044d87d05261ca289d2f66045889916e27e969390a38ee748629452846583049f49c0ea5089321ca30c118a10c3e87b0c221c4e88aa721d25686b12620c5b0e918a4bc3e94512a24c4c89d2143043043394625a438d513229414927c5693949c1dc5252718a4b47514a2dce91261365896a1d224c428cb121284a4858a5620c4f94e0750479622843388a98316e13c8158c1264794a12129d2b0935144e4588c149c29e5b8b124e4c9461471d4b5106b7825a588a128a27c348854e4c08cb2923044e48b8a709624a4f89cab22167483a53949ca2a7e09f3046709fa721d4ac8b14842c52b25c21ca08b11424bc10a29cad90e15a29c2190b0be53c2b9470f21bc3899661c21cb292524cb78b18ee2769789f83898a0b4a48772c64f8b107723c1264848f1321ec3c85b24e3146594a29e49ca116309d0ad24c508710f6278790791021c4a487b1bc4d84eb020f23b89fb0e14c4ed2f14a209461f4126519826485a8348a10fa5bc2848304e8d25683a87e2fe2d89da2a1dcc116329413a42c8b91e1465082b49d20c4d89f3242549686092125a3a8b517c27c284c90be4c85241d4a1304de896ada24e2d97312e22a3253b14a25a5cd2110b564294519211aa204c386912a2d49690a0d613a34a8a276284994fc20c4788127227c5285b0ce25c3d87915a264b6813a649425b44fa925644a9450d24b44ac8529c2765682284a8750c2214b08451a448c81081324525152425389d9822dc4ecb53a410a354b287b0fa26c5299216f0bc3d89b58c4f8971454e42b44353cc7))
(br 139
(br 147
(k 8 24 0x1492dc284ad1923bc588c90fe4e8690f21d4b18b725e1c43d86b1661dc4a96522a0f65395e0539922958115a1d47489516a06495e509623153917b27e4bc97031d6322a29ca0a925eca58ad18a2c49fa8e1d23246092f1021a4ce89b39451c274a49631821dc639e24bc5785395a58425ce91ca16e6350b0b53144e429e4b90629c1e8af0ac95e2944b96113615c399ca1ca9f8578a113a584409472961f459883136298ad2c52d0908a114a0ee5399220c4a89c8e518a748b516e15e5884b98251ccb)
(br 167
(k 9 34 0x304959451362546a96f2fe2dc9c8991e24b83f83945f12d4bc970b208325d6528666cbf97125658825d4b524a38ad020d2d13924c788ad52c4f0789a64283f94958c4e44191e16f2945ba020b734c418204d317c2995b09c95b25d2f2fe14b34d2b0ae1824794715a58c04f2dc5f10a4bcad88f12615c7728409d4052f0d34e43048f1ca5fc7305b9a6404871391820831d52d2929f8528508814048589513a2cc6a8b728e658c9014ce50f21d4b115a21c0e6c992650c1ca4ac6496216d574b0a0250d63049a7ebd84e58328a7883f88f25a4ac608c92ba65ca1b0207315a4fca094916ab19a50ae0fe9c8e5126908a192e1423a47890a0a49421946489914a808e51012b64e99d2c21ca524ac97133a908a2a8219264c65a7e16258c909411ec25d2d0951e22944c95a2020535cc7702bae6bd971163604275452c230221858b3a2e6568c91731d43a4788ad4b53908f15b0535ec398ae25c4e5a70ea49878a56b783948097b0ea65c3c88510e4a89730624ca293f087274a19211e20ec3d84c85e126569a6578528a10b75cca588f1062042ba4ad6f29658cb0a922b428a808aa5092b15a584d397f27e254158a50f2264a38478875242bd3904f25c408608fe20c9d0508be11843857420ca14044396e2b45b0af0d5304568a56746542184ea8a4fc74aca121274578f615e1fc3d8ae2963065950150c304304754b42848531c0932bc9d2b65146492b2fe4bc5b94b03d97f296b78fe304ef0e90b134c34c990d232c3c9653365c4bf92b29212b34ccc99b2e23542b97f0da508a1a7e14325c8710a51c4e8698a5404649630b13bcc5)
(k 9 32 0xe911e264c08cb2e225e29c2f4fc3689c93245423d731661943b87d10e2542595e1e43385890231c4297f15a15e1262c4579ca2dcbf98216531a604a5a86788c384e44a95eb794b40429652a9211e25a63a8e2be50c1792f2965fc4189710a4fc4fd470b51e23045b87295e31d2d1fc0ce9787710e604af8b516e2bc4b49910a2b49089f9e2304a3901147524d302429795eb7872a7e27e4294b324394584b293915a3c42752d2be324c707f07f256a493f1622b4d30c712d4fc568b616a3980d2569490822d45b9810fa2945bd0133e57cc713f17c538478e64ac3d9420951fca387b1dc0b14e5612ba5bc958991435944fcb2ab62c2ac856c4a8c133ea195d162bd8b0a9a11eaf8a08860865bc9a9bf2b623d81121202a489581ed2b404a48732424544795b1dc39456a5a57ac62ca25657c97a0252c1891521651c9f8c10c127a9685718a2021326097f14e498609012be354568c22144e4608c528e2b4c084bcaf2c627259463a9615e6997f4043c53f12f4b4a10a512b0c0932288d30b25792d27e1944d8d507729c428b31fc16e29263a022b49f9471ca304c09021823c4af89595e1824052f2fe4fc9c9471ca1829685385292f404ce8e524a274ad1e42ce5789eb026484b996a281e43f949256284d31921024288a98225ea58a58e6274ef)))
(k 9 36 0xc90578a7274989351aa1c44b8b512a264c292d0d226d270a51dc428d304fc4e83b89d4c453a76604c721a276a18972c2246578638fe1d25b8a3a9258c65828c648ad8754ec4c95a1fc2149b0f15244d4b512a15a2924d8cb30418ea398d2da324324af1dc6150d1470cb2b5310614b5524ad85753b2b4e902c63aa922149896a5f4c68a7102354568569965956149d150438c113b324a99614544fce9296594545210a715e779672c653d2b0578b594e9394726227ca892d1a6304a10c11924ac4aca712753c274d32b24c52f11524c0c949d0d0d2264728d33143244187313623c498d312e4ac2b2324af2a223c608479ca5cc4d872a961ca2bc3e88f2a2538931273bc25c8308f48c28c9394129e54449a8e0af1dd6309895e9589c8ef12f2844992d2865844d9630ee6984e99686877a7e5889582da761dcbd8a12ca564b398114a58c4ed2f18a24c4fcef49451435a863aa7e28cc397f1aa5bcb38571661045387d13620c3252b10e25ca13161e2ac9611d22c634cc38a70c11e2b88b11461fc4b8e514b25e50c9f4b498821414a788a298228c9f08214c3c52b12b4c4324e54fd4930205327c4a93d10e16c19ce916220c3044e93d1e22c49f8a31fc5087319213e0fe29c519360e627cc912a638ad856cc710e18e96a7e19cad06915b3c42dc7f1421cc64a5e042ace5b8b114e5949749c4b4514a108559d730b883396b32e2b5630e65956f10e25c2b6e194e54449d4b2e634c9588f1dc27c5187f16a25ccb149050a4e16328493a7a4c4305811ca638648b132c07c6528606758d2b0c70de3b97325eaf818293963142a48cb2e65c45692b08534d4f12685829c0b74bc90ae623ca98a743414e90b2e26c569435bcb093d25653cc093128a34cb190b24657501))))
(br 87
(br 135
(br 152
(k 8 32 0x13715d0f729e3da6611e5188a9d22842c4519960f73042b137133304508ee0f7304518a51426844eb2e2023385881f46524c9701d447a2a6085499e5989b9e209db2e5149738e25e9f86f36e32cd385f33c599510eab98b12c61ec498a31424ac1ed4f0cf4cc5ac65a6e13733cb51cc454a495d2f60e64cc60ac660c97a4e26e4381ec4fa024544fccf24e274c70b10b12a427c58a2a25c6792f1e25b822a638a53a4a78b30e2574624b51424bc1ecb116e66cd3)
(br 147
(k 7 29 0x6931231c13e60851b0e56c3d9a10d24ec3e982214748514cc535630921de39850aba14663897086982c482b89cab625c3f9e22a4890a512f4ccb2915095304b10a315a574b504c98225cb70c11155243d96d1d22fe1ecb58b715ac09912c260c508f114a4f46b07514a2645a8b71623c49d09b93b0464d48a9620f63a94928a4f43283a4999351331ecb12925148912e2b425c4a9821625483a86914c574b18652da454154c132458cf132c274b3)
(br 157
(k 9 24 0x4e95109d0e61f4439e2584274a10ea22a58851a6622a1949592f3062c4b193316e54851858a2a6086093510a1a6b28870d6294978a90e616e67a0213e14ccb17314654cc906788a5985fccf24c27e1e25b52f13e5fc2ca38ac2434a499e544509a709330424d8303a982599152a62c49592e19e56cb09a716e61c60860b0653c4f8ac87899e3255312e2a6073324e1aa24981a49e89f32c808c9126ae858ccf14253cdb89f35667cc798725a5a43a92b3063044e91531c2b6588710925a43392d306214a488f2a216e1a5012a631cd305acb1574788c14bc404b1875196274699669b84c93713715d404a9099304a792b306329971de6bc4392b26e60ca785724cd38752a20ee4789d2662944590d5cc9c8a89264dc4794f2c625ea9813e298e2b0847a2a5c45143e9826485452f13226c4a88711221a2749b93e15cd698928c14cb71512d4214528b513910a2a45a8b727ca10528e6174c794f13a1d4448a31923045b9960890fa648cb2b2304b10a92a66b4c48c131cf7)
(k 9 26 0x18e534518e621cc18ad1424ac0e628c9e8a931c893c44e857cc7256808b29012a6284adac61e2498509ee2565b863a2e2b6a88499822b654c9295113a4ac50a6607b404d302b8a618e39867a021fc15c931153dc3c48713a0f133c4391530e3047bac61824accd96745c1ee405332dc19e8089796e698d21e25cc9793325654ca88a112e3dc609662023c45b87b30627c8b8a31666585943dd5325e9595f2c6684b889d166256a48a918715d59c5cc4294d4bcb1a020ae1fd3f19e24c8a813eb584d8a154c4e8b304324c9fa5632caf9632ca4bd511a12a292880ab60f64e44e5671934bc2852522a2a5330188651528a8933048b9920a898e202518b126e09d22e639d72feb198712ead86241cc7558cbd89c9455cc218532a22c4f70b11fc3dd330f70b14cc15cc712e2643d87f1521a58303a51718e254c389756c4cd831321fc7b8872d432c31cf12f617474869132284548971624dc5a9630534cc9f0a31626083c4ae89928c9c87f12e2a43489d1961394cc199621820cc54ac645cb70b61ccb29e2524388f72b24b44796115227cb88449821fc4e89b16207525c2889f4cc19aa611e254930cb2cc28c15315c850ea06239855152508509662745949303710a0fe548cb1142ba2a43996106eb29372666ec4ea0212660869c7b0cc24c1b9622a24043dae61421cc8084056527206c7284528c1981d1822a4c70b106089b9629589c95d1ec294a907b194b6b021d461c9a9a75cc1ec851535240f6508a5362114548932a240545173394510b592610e13a3f9460a31dd330a35cc4dca90e605d28c6098e13a2c43d88b0fa5ecc182b152658b327c58d17324574a2839a6a174328e512a2945a9510574b509b155390e6588a88b72142722dc1928a5444293a136498b334d4f))))
(br 134
(br 147
(k 7 24 0x192559211622ca3947512aae864a8632c29a588d64d4242124438713247286b294294b310a1625a8908b54e44e84e472b96b08154c92841620cd330f6528b097f4d456d3729229ea18cd8ce304c92722ccc288522a254519de13e4b8608b1624224ac9392dcc48fa292b18b70f25a45389d26a2144a8b50ea0891a49f1662844b9393221c4ac8a52642ca2caae864a2a564890f24d45a8850c92944a8a713a264395892726385256319639531)
(br 101
(k 5 12 0x3243e8c14ec1829da02041192b0a8619272829ab25fc5980ee7ba762dc9c8a14dc63917)
(br 139
(k 6 20 0x5b53912a2d42dce52b64acb129259410e5b94248c5987b98227263864ac616a4ac6096f052a72c09492ca3d81ed395a46054109916a1ec598b71a631c508594b428485)
(k 9 28 0xa11a64056f10a25c3989319250c5995325a3942a63b97f30e24c5a84f9b71264856f28634c2b80e2649952b223c4a89316a34d6f19c5989c96e21411224cc125c27d2d1411212b6998d333c2426792d404202908c94dd2f0d30c9304c70a199e3256313e298a3142404305250691943e85526a164574224b114e4b4e510e1829088f10a5649c87513a29422413e448321042e89913a0e6064a512b4bc6085295d08f5956d0a52841044e471182274508aa30a182264e526a59ca18fa648608690ea2427296a0c128cb704a962494a49672864dc4e89316a58c90844992679ee0e613957cf72a22cc4a8d312e21c9b92d2422145b9de0ad8279825ba6e50cac8552ce1f45288709699b34c3a9432de4d4a11322ccb18224a131c398638979825b4ac93930a1944e85514a1fc9aa0224c4042d44a8992da1942a8b725e54c12a39a661ec1a44c896609431014e4599ee05a8b11462844a96d0ba504a19513dcb18c7151264c113334c599235cc4bc3dca52140fa4cc2e9650ca154599820965087b2de2669b82f10e2742c8750c127c5b95914a4e49701e84f8e634a9c9850735942d9350f612a4d962202195210892142949d166678609de0b13944bcb68ef2b648c6789d0f70a55b4909232b65053b1336f44389f0bfa42b197b12111eb78b698e25e575671cc404b0b0e2ba1ee2e2ae887594b497b15d58c168c70aa25e9089e2b225e50c2e9592941c4650e5154615632b65ec4ed6f1591d44987ba6e2ba638d299e0aab68ef4e46bc679370a31dc8097b4d4c953c1460fe4a83fa867b9230b219c2552f20223c3e84544c87b91526cc10fa4ccafa562cc4e93510e2945384ec919432664949a962454438a70ce2dccf0f7162778808809625086098e1d531))))
(br 139
(br 147
(k 7 21 0x28619ca92be5ad39142152c498316a2dc4c8f103c4534e44c8e51d25689e84c9411a4a18ad2c26086094356c3943d94f28625cb10608a63986095b2862dd630cb2cc9785893533a304b797d10a4549f95928a4f42b5412c22b6214c192f574598ef32457549)
(k 9 30 0x9096f2829fae65881cd6f26a4f4ac96110ac98a94fce50e56d47789094325c1ca2792110a2543f96d2c61a40eab2982ae815232c692d66f4748554fd890992865a84596e1ca274c709d242698b30b126a5744c86533c08b11ec99a71929f8b79960691655b53f16b33c4e858992604574cb1cc2c4b71630c919e5acb148457465b0616216d4fd932c25ad7b1650a623c4389d19231cc098328225d430cf07318e4a843942264a09a60b14fc6095d30249a021954fc5a8b31266c438851322202b08550cf504658348ea5644fca51653c4608c48754846495a16e2cd2b0224509351528095b302b28d32da61434d2110a1744c8a50c12d4294591660b9abab795a50c2ba568b10fa5249a89d33c659411ec394349630c10e6588a118e132678f14b41ca3fa5e1691626546589d3025bca4935324a087b3060b6a18279650ca2643d941304304b515d2ca67833c7358c958c48b1aba63858a5a2dcf702e6808f66383f96e50c658d4ade12a2d4cf0ae5641eca183988932c3dc224c499e25c778b20e627983025c89164d31832de23c4a8ea0950a61ec5512e5b80fc7f4acb10588a9604529593942c4930752cc04b34c80b2662c7297b0936dcce92b31e2cd2f09d2d623cb68508e54bcc1847a860e6658b33242dc808c919658449a829c8504a91e21ac4f42565493d022aca4487931ca4851294728a1072a46608404609321749312b2cc33cb703394a6989590115c2868099620262449867833d4329c95880b0621c918a113ab28594c11521444a88713a7286392b4e424c91a82142594c49a62725b85492313f394cb1a4304a4869a869781dcf10a911232c4388b256132638a796e29e264498b32563d8f125e808499822ca508512b464cc195d0d66d4778ad2c666c659920d2304728a54b545))
(br 119
(k 6 27 0xa49312b21dc5987b2e6544af953304b89230a95143395b15624c438a70b224e3a8b727e4dc2644c4b74ac4e939)
(k 9 29 0x37e16e608589962ccbf95b27e34c0a348ca198e56c458930ee2b660d370a52dc4ace52763029982753734c26a6496225c3dcc109a9621fc4392312e66ccb53c4dc2942d87353c4ecf72d65ec0b129589192b18971261ec598d333c1274fc4d8d319e98815aada4e31e594608b126234d6326aa1898abe2dcb992504ca6658c648cf52456d232a254c5746494313225c892be162b0a4e544a9848cafa4e584a89432a62465b8ea56c24650cd38cd9965ac398c927ca88b72b654c6b0c91875fc9d03d29c50cc91123a4c09411e22a4b38990c71a527066494a89531512dcad1262c6698b18ca95a67a6e5c457d2b0c71464f8c129269cada7e1dc4b8a709f2dc27d8113f18e50d8719613a6986089f932c693306916eb181a47109a9d2908f11825689b8b798e648649632565885955d16750c1d54908915a3487d49c5cc9598316650c4995b2d21dc539330cb58c4dcad4c53b019244a4e608cb12e292684af8cb1a4438a713a644b889daa2494144a199e182958d308924e4ac6595b1a678899ac62dc49d3151428c1d42b4c92c22c44b8bfa62938cf060a4e998d309f2625449195328ab1898ae249427cb75640ee9b85495a564b484d99e5cc29263d632a6b78b72e219e182524568b526214c9f12516b2b57116369c1f45909928c4784f96e15a638568ea1a515148cc133e15ac786910e2742b9692a618290821b0e24c304a4a6e95a7626e2c2a194949c1529d9961512a62c4659654ec3d9411262cc9188f049a765ac47a6e30e274cd9630c73043f95111ea183a9435645244eafe648224c3a9248caf95d11e24c2926488f144538b32e25049287d12a256988cb19e26a5689d514f7022490a561eeaf86912e32c598b518e5642c525095504d49454ec748d316e56c9b9332c29ca2a1822c464875064a9e528a72722dd2f)))))
(br 82
(br 147
(k 8 30 0x26207244999524f10ca878971de3dc56c5954945c918788d54b4538ab0a725a56887a660a621e6a9421aa21e858ef26443c539620a360cb6a760ad31d430919522d45090f15629c4b8631462b4338751324e5071060a92745389f2cc1625045594716621c779521524b8790b122451965132152859172920aa3b8810ea284c50539424ec628b125e4cc518b307f42d210c50a318712a1dc3493e3bc188b321e20c3a86113a58a1a10f27225c7720e748e50508fe4fc4594f0f627c568c51664bc51859a1e394394b107718e4fc598ad0b6908569ee1428b8a907f107584509211ca45c748b32142cc638f71422a431cad1622750b0773bcc90f70c516e4fc8584fac612e728c92a427d3102f96a27ca10871d46749d0c713a5384e8a33a40d22f96213e3250d020c2d9625b80e4891624f4a908364c628388a613a2184f9661625187307331c56840a0e25c508c943ccb)
(br 157
(br 135
(k 9 30 0x1622dc4186712a23c438850359966a8850ce14c8086593a1189320e3bc4388f023324a915a09728c3bca931418a2ca5b9522145686292e40808ca9153152808ad0952c47788f22458cc784526e2cc648872a62c4e505884617c9998708a15c4e95316621c4f8930d214cb50d506a9525188b0a927ca998e1524c8a78b119231ca10b189d2dc28cc73c41c410254d711472662dc9f04f88b584d5153564428a30b309b1c49313d1b7584b1aca2a622c3489316ec095219e31cf10648c75c4868ad3dc26cb093d0b61d4498290f21dca48ad4c45083249f0e618a5b8ad2a61927b8c29423c50107896e2d4570c90298309aa658808d20d2c495218a3b8ad1422d424cf10731654cc418992022cc5699e12e33c33cf718ea982a49f1aa204b28ad41c404498c515c0d0a900d2dc4285692e3dc9b8a14bc18e6489706109732c4a88312628c4f8809923142881995913d27c519024c43252f06915d4c4d5081196315072a4314710cf3c43c4a1107196594978d529e1c4518c70ea2747b96a1cada0c53240e2315071374044054703249f1c4d50b89967b8b31071a4a911219256827ca92dc1c4b50b716a25c4c87716628c569021264053102cd7333c3a9831464044d89312f4c4a78ad3c4650c50b124c3b96f05e0530d66a931102264b70b115c778430773dc1526289b25c2025b90a1625685896a18a508e50a30d2284c70a91622b4f10b72cd2b09c89b8e66782d96e13d20c8b14724c4e4a30a3184779a608b1465885b8793144789c966284a58850ee28e6584f9ca11e648598ef1922dc9d09d41c32c428a1087224b50b13c4e9)
(k 8 30 0x12e4f9890232c425d833dc9b89d15a39451851a0e2643dd651834941ee4fd074ac5086796a2cc15233d2331c2c4519262b4c9494c18571424b4ae831d2525a514ae9ee8388392528a26456883925324cf063a0e4b82c6548c919633d075fca7937166394b7a820c948450823d072622853f1ca2d459a5e07931c5a8e529c25a639aa0838469196731e5fca78e528e64c478672de25c2183490720c9b92f0c718c518b32dc29c65a6652c778d30a705b14f25c918a30ce21c459372dc2dc8f28e01596e22c0c27b92e4dc3996223cd51562cc4bcc51321390698f74e45a8d20973dc7708f58c308cb14e4dc8096219c4988528e264cf12d12e8382ccd33bc1626792126e51c1711dcac94364c2f86704e21c2d907136154629463bc3bd4b1422ccc902ad2b324699ca10a6249190713a33c4b87318a264558952b6156228570a7354a396514663a1a20e748f1))
(br 144
(k 0 0 0x0)
(br 131
(k 5 16 0x33c812e2638ab27e041204c510642c4e92b0c524ca9065a8231c87949164d488594218e9c8ad)
(br 162
(k 9 30 0x2b4678a925620c32a02274d8842a8215ac893107928458c4e8c929c27c539960a72626392b1fd3f1664bc9984196e3944984289d3dc0cea493d65d6329e52ca489d5944059d50c18aa4a5651c14232d012b452ca496e12b61d810c519e2847890615a3987893f48c3b8628558ad13660c47a02498638a94b429c5b9232c61fc979ca2cc284548cf0c7604c909f8c9256639832de33c8594110624c7294f25e25c5b9231664b4f745c31c628b30ee24c3f8f129e2dc9794613a778638678ad27e3bc3f98112651d171664e4d30a489f1de4cca91e25cd251011927487b8891064cc969493826c43f9a119e2cc518449523944e832ca92924bc32cb30c21942b87f0ee394a78a32563dc64ae224c6a82cc8599625c6386532e3dc9789b2562b44c8a12929889c8b328e6981961523492d204698550a2b88a31260f49c9a11926284f8970a988711e27cc08972a43b99914629e58c4d89729a28d2d31c4981f44e952524c90274972a44a89b16545cb18871ee23c6508525a3d8b292d2b43246796615a44842ca307754c4ac6928e27c9c92f1062cc998c52dc6a88b858d6529e314c72ce3dc5ccb70f722e648c588ba9e858a7a66146a389a8b3354cb09919212e6584b96e2b4679d20ca8d60f24b4659630624e4a588b314429831122c63083196e6387f19220c9787b1d24cc498b3285010890c251c458ad117202508970fe14918ca986b28e1fc418b32664bc4b96e24c58cd53c50f)
(k 9 34 0xf709f08f27a1dc5a9962088327a1e42a50113e25c2d4a10a61dc438a32dc354390ca26c568308730fe21c5a8f72cc1cc5198e1aa95a1e04e98e27c458830ca4aca916a1fc4389b1562b4538b14fc106c186b1662545188f1ab27c2987713d404b9873072202b693f43c2c650ca9a02638879422b44399640887a5e3bc16e27ca9162504568a718e678be83489a887a0218951c9b90b32cc1865256548ef0ee29c4dc936946a8a15241665b93327e4bc959493941ee6a843cb113e42c9b9963bc558b70184a12c46592e394a48c743427e8585b8b327a4ac518ad14287969266654da8d516a4c832c728b515a879d21060cf2a50f29226443ce926e1ee3988732e2846389b15a928a78859ee23c928ad0e621c598e52d258c27d3326e51c9f82cc730b71850f1de2926783493231cd305389b95260cc48a310654ca392f0ea3a44e8d531a1524994d1562cc3c8b1a6aa48878b728620ca78ef25e51c558b3202508d30c72b424d253c43dd23))))))
(br 77
(br 157
(br 134
(k 9 30 0x27cf725658c4bca72020fa1dcb712d2cc37962162448589ca2042c50f11e3bc3dc3485d0ce1bc4389711e224628ef34c1352105396a4982d4d32741ee4049990f2a622c6994b0d63147716a1324f8b30d52dc4b98113a978b72c615c7288b07925cd39872ce51c1f9811634dc4784b8b0a628785b93e1ee16816a0e5885b94b09743c25c830b524c13c6f0f719c19c9f0b720247821ac60974cc8b11521e838174f70a622c4089d0ce23c7309f2ac50c9788b11e19cd31a42645b4691261ccc19412c634c4794b4b427c2a9a714625c6a92d0b71bc5252f49c20c4f9de10627c99834a025944585ba9634c9398d0f758c2c4e512b2c65444c96a0b14546995113a2d50f1de28c8930449418a50c9696221c5992134c5b87d15623c12c9d126264cf07311624e518b30a343c4489f2b2394679921ee2dc224d511e1f41a4ab0b5484678a713a21c3a89531c2d4494c11aa52c3988b1a608927c1a52511643c4e9391024d43a8970de1aa2dcb13dc13d2709f24e3550705a8d327d63027cd53dc878ab1c40d26091e21e43860966182264a39de182648a397119258c5a9390d343c308570e22ac4389d11e4949a87531c1d427cb709f31c2488111e3bc64941484a10594b7404678b50b335485)
(br 131
(k 8 29 0x454c73dca8863a5a51c4596513a3543b8b52a618e928b196e3140695742b93e4544592d13a54cc10de04fa825a4628c758c96a7e0e64989f85518e31427cd50b16bca116327e7481cc5093727c3a89d35e4e4c38632462dcc182b98e67ca198d09f2b527058ccf14e638b128e24cc912e0851ee9f9460a620c1bca719228c0a6928a3284df8b1b5633cc192328e24d7f1274bca784a94510e19c324790932a66081d5631066384c8c9214304b70c122c182b194f1521cca996a15224cc509314c18e348c625c594a785728d0f)
(k 9 30 0xc503b8d29b96264c479a66788909a2cc428f10972a4338751aa2d4608c9098a8e5046a9a931a54450cc92421529b8449e20ab27c5698228e3b83c4690832a4649255c451d3931c58c9f8b313a2925b87314625c4dc6f0c7354525471929382b4d32fe48c5994314629ca98b12c695a2a19e4fd4f1374b44549309f9621520a61e44486712612c24cad12e28e58d4314709d2b48f14320cc127211e5aca199e1aa51827c338d2152478cf1466389090a8a8304318975bc638d524e5cc998a310e4b4b731e1a6a79ee1ee978ef0f703ea5e26e6792651c458a30c10d34548f09f19c27c7504ea6e6485a8c521c54cef0c519e2c49724e0ca5b82044dd2f0e23bcc113a1cc4588712e3a45984098a1026783e8cf3242cc9f0b72d44542dce516e1b4b08b527a60a561e44f8990c11243985198a1464b8a5a5e25eae89799e3bc33d3511e324b109509d594b192b13e5749a9e225e3a825537266a98ee0f72a615a1acc11dcc70b3095a025494724e2747b8970b31d463863864966a88570cf2dc5a82a4cf3c427d612142a46789893a34c4986398a2241d2628398ce808b18cf3c426e698ef12e3a4b08f127a13c9589d2c42748f0f116a1ee699274bc2dc588990ce262b192f3124f40e2479262c6958ef06727c23c498a6132638c985a8ce419370b513e2c46294534c25c99aa6608d28787b831c750de1742888910a264499011522cc9784c98216a304c50c52c43725a88b10a514639730fa4cc2c5630c723c5b8b327c27c6399212b3253543c919411aa494a1)))
(br 103
(k 3 2 0x409d22a549)
(br 147
(k 9 33 0x3250f22e50d6530a1549a8e51463dc4b8a712a0c92146398a1dc2a4f106b2c60b4728770aa4d4558950a2324ad0ab1d4314b316a2dc7486296230415227ca1354325210f145442c58a620c10551aa1f4304c90552b487b0218a3d8a1a8a182749425b4aca0e2ca2b445c9786724227ca928e4cc42c5a89f304314770c5182878a29d22c6594a28a913219c3a90f2b21dc538e941c2a515162354728d207d0b69822058128458858a1e0c1285432620b53045b92f26a2646a8670ea349210b71aa9c8e52b251d0d0ab0a31633dc3dd33304638608992dc4c48796a21e728908ea1666a86a9e2121314648d522e25c1aa609de13a598354c13dc1324f8c90c93547487531ca114713e41d430750b198e21cc925e43c458a309f3143b9331de3dc728970a929c394e91661aa5b8b52142a422a51c8696f1421743e8550f21843591713a5b8086999892dcc9a1e0ce7b93f25e1063787b8fe16a8387292e20e39543083ac639843d333bcc126a1d453c8389f22a28651c5056316341c7290f20c45c730548e63950b31c6a8d2a483487490243c2c412e8baca3a4d682d49f41c2c50f0839d25243ca9a16a28ca19792da3a98a18a51c9a88b0f26349c90d21e204510b11ca43c4098d35218a4e8ad26ab086110b1c43143a8b12842c4b088393e5148594135458c2050f0a33143986298e1422b84f88796d3146a9451ca5649fa8e142a184e8c216e4fc6b10d48c5643790b14743cd193f25e1cc59a2e0b343cad10b28643c7f02e90621e598a325c1a4629431462743b8d528a25c20cb741c354ef30414e569471ee2cc87872a161d45a8a11aa184868b72142dc1d4c73c52d)
(k 9 28 0x13e5a8a1a4a3549a88102d4f71aa25cd32c43a8f1087a6a354558a91664bd0103493f1067b88f14653c998b308f2dc5093524a4bc72826428d1514253440945304478274f72cc438c496e1ee63a1e11526a5f54731e4dca994125e494599521d4274f113729c5bc548c10b3354a993f25e515015241522dd730f717d0f72845494d52443d250f7454228953045f4998a312e2548aa7e18e575370692b42da6093712a2b48114e16e3b8788ea2cc5886390125e6aa162ba9184c8c128a3944084a9aa0c1152144a987b8ba4343dcb12d413a31d3735443d452841350a95250b0ca3a4b50f7354538951ca5157f14b26e34d2516f03493342ccda1e142868a78ba1ee408879a628a4e8b11aa494a98a75cc4cc7ba46152125524c11d22c54710f0d53dca195310b31c1fcf114e2fe4ea2ac082543987d13a2643a98f152394b52162b4478478a58979ee878d30558e55ccbf8fe0693dc7294524a0c2d39532d63b8b69474fc51c43ccd9412a64cd734543dc86a0221e9b8389153545743556f33e514b59432a604f23d3f0e64cc2bb2e24aa58f11526049585308e69c2f9970865fcb5a1e50c3dce511e3549f9370e6c785a84fa9210c4c8398fe20c5692532e404a28d542c4dc4346a8ad16f1b4309ee0f71a45d1252a423c9906e509821ee438a724c15d3dca794d14222a6a9822ac9a8b312a48c3a8a71262c4ef))))
(k 8 26 0x18a2dc3489545c98897286204628a329e27cc73a431ca90c526418331d1709698ea393b50445d6509f18e8584f8a92866345ba0e25a0d6859310ee4849d89a99641c598ef17d3dc538752b41ec42cc54342624f9aa1072c229c9d93b25a514418ef12e51cb0965314538895045b8b309ea866a95256431cad959282908a31211d486a7216a45c549492764c4869ca0a387b2a44199322a6389f0a928c2a4b50a905328c5b98a18e3a8549321425993143c1472dc98a1e42c65939102264558970e648c9693f24265c8b8ad28627e43c5193910b09543d630a91e44fd2d0fe638ef0a329c29cb33c41dc2ad410f61fc3e8594ad214628429521563888a8a4a764352107b14928ca70a195648c5690709d59431d0d2421ec4f94521e5084f8339ee598a284e93e1566a85f29e2cc8b9962ca1664f941394c9))))))))
(br 133
(br 100
(br 122
(k 9 25 0x6388f2e226ca39372de4fc1aa49ca926a23c9908112549cac9812faaf8891811373dc63a2a14e3a8a28b322aa88538b32de53c498f727e27a9793714f4d4bc87509145444a2e09a8c2548b313e528204c730c4ac31cd083f95925e4fc4597128a26d3d2a43a8c31125448a8a216118c2cd272de14f18d4512519a8b85193254c45cad16f30c30ca984f0ae4f49592708f1fc30c3587b1361bcc188b0bfa4a22d4724e4dc958c19465381a53524e9f96f31c0d6638e51662c4458911ee29c9f504125504494630e622457d2b26e54c204a931cb789113253c5853319a4bc31c5089f15a0fe998730ea9388a854a6a7b9ae18e23ca9142584c088551c498751465bc4898313252ca792f0aca4a998638518c729c6a89149c31d410a93dc54c928d52cc89823c549790a257c3a9ee91a122a64dc9a89927a48c5894f25e2cc31d3f14125e4942d8a74cc3f89b9223dc4954933c13e958588a8a2a2cca32121d48b89b18633cd1)
(br 101
(k 8 27 0x45cc30a0949326284568a913a4fc9983f0912c648c9b87b2662b4a71d21444f90f0a730c92abe45d27061a2ec180ea7ba7a50ca092314a2ccb78d52a25144789f24a09f4950f3068484548b96f212504a187714e618a92464847bae208f1cc3f8771124544189f1622b42cc6290d21e50c4193726a45c568b13dccf1350afa7e1fc689230fa53ca096f0e63dc8693549ca993730645c67a0e55d1526a61cc797728a59c1f8a72be1529289f20e53c455470ea3145688aa6e434528afa4e30c24d0f09ba1e8b9ae12623d13)
(br 80
(k 9 26 0x12748483937041d2123c9394f1273dc7517d5bc424938e510960ca793726a878a788f24e48d4508f34443ce90619ae29ca992511ea48998d71163dc598a294ea08638a711e4d53f25e27c30c5fc8798e0a96552510f4bc41c9127e24a4853306ba4243d4f05524a6683f90748c524909ee0a22429fa26b884d88094931ca089f02522c3e86d1493949a88494e1cac08b310a31456829c8498e0e66194a1862b46099a4c89380fa639ae49c55c6915724e43d45146928a48d72145f4910c31ae628618ea0e623c639ca0a321e5c4998b325e9e9aa07310930c3f92b21e6389f1662447b94a0fe43c398d71ee669130638f7484979711aa246a294121a21e4252512b282839135cc50431c49d951273952126e614a892321e44c6a8a0a8ac089297f20e6b8b31ca5149f8a32864dc478f725ea494f2a23a4668d120248cc4a4e53c8789310a14e6b84293e26435d412665f4b788f18a54ca892f1895147b8b793f48d090a498653c668f7282869135955f0cd14e23c22c2749b26e2243a8c514a2425684594e4bcd708f18226c9f85b0ee61803f87e63ac61dc7314e1623185349c28630cd720c282494c728a4d4c096f29e4bc4187744c30c43cd724c58c9293510624ca7a0e145294f707f1521dcb31a23a517)
(br 164
(k 8 27 0x4798645c208910fa4043588912627e12526a6198e2649585f0fa354b290a2248690126a1dc7f07a4dc9794f2662028794a24e5988b09316c404c515f0a545c7292b26649c638518ee2ca62863b065c54503b87f152599ee24e0e549ca192f11254424d0757c4588f13a60c9f9172663dc5494e22e6081bc294ac8aca6a49cc724a4bc4298613a39861a1e20c4595312618e26a5f42185d0ee225170c32054512731499863ae21067b861a9e18e2a49f0c7394608d213531c2152126e4bca792b0f649c9989390f45c1a46314a64c9995311724c53d832a44686398618e3a9361524184790f2e21fc2895f0b624c8b11202895224d5f27c26c628752be2149103198e18e938551222749989f25e538538638c521e318510b624c4489d3dc4044f8c724a30c992a213a1f4a28c730445c7735c5146044cc7b90729e4bc4e87d28a2668a93722e0f2879ae548a70ee22e639351062cccf)
(k 9 30 0x7b89b0b35048a85488135c8384f95a141424b09456044ad010b31d45cc1ae4949b2be879152a24dca08bba422127b8b10c1141334b303f22c4ac9094e2968b91309f30c4ac538c322a9f8a28cd14e454a314141c930f725e41c9b8335094944251316f454cf0918a514680845a4e4941f4990ea63849913087a7a849a218644ce909d09d2121d4d728e15c9b8910673348b84f16644c204868d726e13ca291713a10c338ee126728a5861a8e1449b93519e4acc70d716c4192157c2783f0b603a8987d1ca244848cd26a67c998692fe53c8b8cf21e4593f0d749c15a63a0e09d2b46688b17724cf708795233cc51211164ac97863abe19e9993f20e53c7b85f4a094f0fe349651024dc899ae35446ab21ec594a5202344a921e1524ad4514524431d270cf13f31c3799a20c4cc7b86f11e3549396613335d210d61c43e8771223dca290f24620ccf09d4bc6a91325649c3aa1206ba023449b20e2747b86f1062cc9911724c2cce5035ccf1063549f91324e41c7b9526281d45683f0fe1bcb2951256638991d24249789316643cc321443c2a48a95f0ea22cd71663dcc10485331dc459471aa3045489d27e11c839272263dcb103b9ee2be9399f2fe22c9f8c719e23c6b8a929d57)))))
(br 106
(br 120
(k 8 31 0xa7514c316e3461314fc7549c186938b224ec68a3a9e12729d631271bc5855f0a314e4d4588a91364fc3187316625d3d0b74cc30ca4a4e4c4448950e63444d9731d4499432665149a8b115234c608834bc4bc96a2614f44c93a6e28e2d45b96f29e34c4fd4b13658c898a327a4cd710519272dd2308b8918fe619131364dd1504ba2e4bd2b0972aa09745cb72c644c5193324647834cac92b25e4fd3527a4cc89a0222a1491274fc9a96a2844389914a4b4a188328a1325ecc312725c498a326e3d46988f29c6892216e2e628c5a83049922e214519425e44547930c588ac9312942947705098648825d2732d0f0545314fc57d371510a14c523060a7a29a9594549c9a86189aaca878618a722626d151012560eaa4a2e061a7e294378872264c8bca921c43c8590752dc4ac6b0a13041fca94b4c7)
(br 139
(k 6 22 0x53ca7a6a55c87853a564fc628b3137304a113543430c4d4a14bc34c898ee14e5148511332d011524b43dcf516a49c8a8b1)
(br 128
(k 6 18 0x98a1a4cd3510a1669e9312b230458a1e21ac7887a9e6044bd490914fc4c431d4721a4cca594e2569b8628c30c72dc2153344c25c4acc324c43c608c735c4c44b93321e21ccb)
(k 9 37 0x1470b34ac35c8a8c620ca593f2c651c969822dc2887d14904b942608ea25e878d310f0ea638348a91262c850abe28c26c5b8592be2544789d21e4385b9662aa65a621ee3c82a4af9aea28344ac84ac7522a4fd490ee24c598cb4c4438a49461821c87930c2462cca93d449c978c744c07f26cb514913a344c10c231491034491196292508b34c45188511306335ca92462627a8795e40f26890f5443d489827a93a924d90d11e43c5491202849729234c3e83e89e87324e5098e1ae498911493dc2444986b18e28c9b3044384b966989070ee214ab8f518a4c8a514e01d5490be21c5b9631a46287714e30c598d314614f3d45394749d2b18e0a71ee52c6989598e344a7a923044194557c2c2af96b30a59c978fe2c63d4619852ce31c608b35340ea29c33a922c63d461a561865195125e54ca68b34fc4787a92748c48c3452713216a6b98121407f2d45b8a55241a45b18a34c5393f19b4bca28a311e654af951166534918c08d11ae314854cc2d4698c324c32230c5987f302938d132c21463a260d74bca39632665549f9270958b311e28c659261dcaaa8a59c428890930ee244af9550ea574a89592a652ca398f196535612b6344c08575452a64fca593328e57cac8b53025cc6594d53d0f06f03893224458462a4e4c53f0b19234fd4713f20c4fcc11a20fe5b86391e28e97913059c478cb16e548c329a2d56f25e6b8b89650b898a1ec5a8811462cc314699631862d4429064c52b29a604ac84b84b9ae58c5ba6649c9794713123c54ca68ca27e51d5b0b316a3b81dc8f25632cc1830d472dcd143d2d42425a3d449c5a854996256b49ee0953dc3e9321ee8a853ccb43c5652f03194d1327b94f25e2cc689261361362946928489a621266087911241cb1))))
(br 88
(br 122
(k 8 26 0x4dd3109d2e26888f0fe7b8b715a394488a712e2d449cf112a1e26246684549293a4d49fa623325689516a1e24dc9733c99125584be892aa22822a66694714e2d48b8b7066a2e27c998a32264b48a9e2395590b711526213e4e91725a2445691333c92897a6a1e4bc8e51a23484fc3f8970b241c7b99a23c3344b99e3945a9532b25bc929792a24548909987f2ae4fc9e8a71e291823d151e24dcab92f15a6790722e4b4898ac912494810afa4a49c4e84f99e11251cac9370e67889396e41c8b9961e20974fcc99873025ec968ad1ca5f4ae9632965653527a44c8a9232a22a21a4b724a4c4c30268419962cc9385b1164cc5188116a334106204f72dd3112e2b29b92f20e45ca9)
(k 9 27 0x34c294f700de53c52d2f24c3a9434c4f70d33c425ca7a1e21e628d15cc5645389d0a153c988771461bc3f96330c43d370c309d1ee2a4488c15cc8f27e0a91827b93e18a93853c484cd2850706992e3945a9071464346288926e4cc7b9271a21fcb703f91718a394909630b61cc6696f11650862a4e2a4ac88f27e898cf15909722a618698731529394f2da4f45b8a52a243ca193327e4b8cf0ac9272c621e678ee4fc809412a248c34c5a55524e9099a454609e21a616e9994319e9b85446997f4d47288b2f241c678a524a5345652128240460a1a19e43d5309e96e0e52852f0de57c9fa260ee4e86196d14e1f452853a5e41c9995326e26c899261e224453c9d18248c9b8a90b64cc458cf23c284538b73dd5706888b8a325e1245a8d3484c312743458ca50b24046795326e182548564b594d484918d116e51c2750f0975845390d1821369b85390f4941a643d5929434c67a8218243527047ade434c34c40750754bc9f98620c264ad27aac893ac62942c9371822545489f19e7886993f27a48c9a941152314a195326e25e8083049749cb193113e3449985689f9a64cc9799e89a5a074ac2938b504e8ee1bc9f8ac96127a29c8f0fe13a4f8cf0921a4b48538cf2d4274b70b730d310c313e4342396914e2dc838cf13aa88488ad5046888ba0211e27c53d0f22e6085e487922788789120419ee4887b91e4043789d13e29c5b9171e254843d2727e4048a92324228c7891710d29c8399a1520cd2dc7f44ccb))
(br 82
(br 116
(k 7 24 0x4240ea4b8479654d4909e249517051c973c4a708141cc30b70979132dcd351422e6995a24e5188b0b72c65a89d2a628a9b8a913722e5981dcb73145148992613d24a5649887a0a9404c516a8787285996134c5483996a3c48092121440498842a4248c8b91315a67819d270a689715257d272ca87847a2e24e5389398612e5a82052728ccb)
(br 120
(k 8 29 0x7f10d48ca089f26e54c9f9351460ea264a488727e96a8e16e8989388914655c4c8855fcc707f20c2ca93a5e27421a5b9a612727d211451ea4b49389d25e48466a2e29627c9099e28a2464c4a48832dc908a2a7e52c2145b99a106a792f26627451a0219e4889304c8d331c50c5f12628c4e94f25e9580989329698e25a3c8cd2ea5745a9431174fc4e9351a628ca7a8e28e53c5194b246bf85bd171a628d2f13524422e97a4218e27ec3863aae2752b0b2a7e2564fc4d87345cad98719a2d45b8831220ea5189d29eb1813a4fa920bc509792d21244c895a5a292b184eb0255d2730c5640f231d491424fc458b296a1264e9571121426688b8ee9a86699e2150f0c30f531c5089321e334449212b425a12d48c8b92b2628088919e5f43c92112d4d4c725e2d4a79271653d45955912220c4e89313543ca917f1353344990f12b20210a879862a4b3)
(br 128
(k 9 38 0x514c318a214548b73124242f8b319627c2dcb78c52b21cc598cb0be27d1307725a67a5a4fc4595b2861643b98515a6dcc9889132604b98c32924344b54128e624a9854a12334215592be6382c2a094731cbb96d2be29cc085499a4dc28263ab20e6598b718653c97a460aba2622c048ad2c232c0d9830c6424a487510e4bafa10951c8b9873025dcb68a719a24c61861aae2b49b8b329e4bc2a63f92f29e5ba5616f44c1964b53f28660c9ea8257ca483fa5627a6194f2b22dcbe8d722eb18978e519e214a48a91664fc6392d52c31c4f89913f4ac3f94f25e518a093f2be4bd330d712d10e6393f25e33ca5a622e628ca784998607718327e69c9e98e2b46187f0c7186caa5625631957161334af95b0c351c5151711e52c2e62a46689f5152f0598c74b4a499e19a52467a6e26e30d590cd53d6519626e6b9312662750f13f22e0cb4fc9898e4bca48a348421e4bc8b87730c9b93327e0be628a719e3024dc8b90f1534b49993f0cb2cc4582f92f314678c20b7424310c714f25e6194614531c9b90f16645c730908ee45d4b09908f43c930b725e18e8992321214c3886596628c9590a21216eb787312e48443cc50534fc9984791618e6594f25e18a6b8b312218e429422ca28e4fcc728a43c8b92f2564dcc099a1172dc678911ca4bc4f50f146524334d70c732c2d94b0e624c8953432c4c89592d35e50c9187f24244c6b99f2ae4fcc70ee16e1dc988d729e6795906129c5146ba96015a8a5e4da83d0460e90d0c228c2d92d346624c300f52d31cad1171964cc9f9372a6434548cf13a4886796609910e54d0f09d35c9b88b14e2a49307926e604958a715722c4b863a1e1fca792f1ae2dc488b328535)
(k 9 26 0x2d48993f25e19663832d4149c669310679ae968495410a234865a6a13e498186639ae27cc6893a925086392d2f23a8b18d716a4886b8508c32de52cc713a4fc3a8cf1224bd170cd1270c511e27cd727e4c4c709f34d4d12729e1a6a4849c9f98e4b4a990d534c386925e2452b06924e24e5b8d33940a74ac3149f13f33cc72be18a8988999655ca7821c9f14632c418910c63dd2709098e6989599a19e978c199519e598599ca14263c939953065f4b085718a20c4f92f12261823cf70c711e654c18c52ae44c9e97f29e4bc9919e27cb749c3f92d13d484a28448ce54ca59331274fc4194225c7a94329628ca39532465149693e24e9794f1ee242698a999a14731c4f93f29e4bca996a2c24885a8a733c5fc678a319a1849e9451322dcb30ae89d4c4b493f2a659c4c84c52f27e54c93a9255cc08a4b0a1424d8b0a9e24e44893a7a87a9a0b0a7a968b1a262dc929270244cf5849396f0891d45a92325e28aa09022c620472a4225a43c16443ca949cb995713229249496a8e2423a8449ca27e7a98eac828e639120a90f531c8729ab09b1063912b18b793213e4f4cf161394978349450408ce14331c7b8cd12653c41a562cc7f0c723c4ad2f13e28aa6844ca933c514639caa085b89913a3dc6788f22620c9289325a27c16c65952c88678a38194cf5844392b04d902428932a45854d13d26497a1e1023a84950f2de53ca094527e0a720443d5d29e18ea48668fe1329f863a8219a60d6108721eafa5609943d330b723ca691309f0b291863863a56938102638cb18a2cca594f584428699ee332878b5149164ae8691d41cc918d31664cc4792714e7284089291e97942b2a1211e4bcad))))
(br 154
(k 9 31 0x1ca15321a5a898ae655c479a24b4698cf07332c18e5a9861172748695318623cbc8e516e33c898971a65986394e2545182e234aa4942274cc9890921f4b72961c44885196629c67a0219e484a491218e5943b92d2ae24c4e953226568538b724e53c498cb15a4c4878cf0926b8ae94b24e7a84a8ad2426689b8cb2ae3d461895202454b087319a32a9084911e3944b8a714631d590488d325a1f46907233c458512b224c248710cd18e21e658a711627c4c4931492ca5084499e0a130c592d4224a30c716e7a8624b713e24c969491224a84d8809864b47a8cf1223c827c54cb75245093f1961643c88f1262547a8c31a66880d253834a9e20c498711494c4c31361dc2929399633c7a8d1274f108ba6e0ee1012a2619424dc988cb26628c4488b12627cf10e641c4a95315a33ce90f111e25c4f8cf2a24344d81ea988972ccb18590aa1a4448872743c4a10a124e58c4ea423941ea5b8910ea24ca30cf29c1a25495a0a93448ba2614633ce90f50b744cd30a95142441e2599a2668898a914e22667a0235c28e53c698690ee3a4aba9229c4b853a4e41c6b828a7887f1ca25ca08e91a2a496e4844a97919a07516e78ab21425698613e51c3188f21e534898cf0ee1d44d959186554bc8e51ae1c44e8ad31c8d1524fc3e97328e45c539492fe1dc958b714913633c5089743c4fcd31461425994b06b942988d12b28085baae1a244c910a793a18e0caa29594b45693103a98e5a4cc9810d6508808ee4fc8a98619e74843c6b9864989b96a13a43463a4e1664dcf510d3342aa7a88b92730cb193311734c4789f0c32749f8910a12d42849393f31c3d4b30274f530c8095118e9685b92716aac858d2722a4b44f89113a4fc5988f3442841f4c3262878b88f51a25448089d16627c8a93133c05ba9e50a2e49c5193119e7482dcf52a416a275170de1cc3f8a311652c999372fe26c5488f1a234c933c499)
(br 76
(br 172
(k 9 32 0xd355c9989b8f149c315090c74945249193728a5047490114e26c5699e3b82d50918e4dc2dd273044944cca49271dc868a735c3c4cd10908a1f4628c70a2254538cf16a5c48a8912a419a49c8996f24643477344153495092263442dcf10b543c8b96f22a05399a2d53d08214474881152244728f711235cb78c524a42439a4e2a6a48554a39a29b8334ab9e28688ba020898b5594869e2224a492531c851151155cc979a124e4dc8694d31a53c689014c443c9b95308f35c5690d22a29c4bd010c33c47486ba6222a2cc569173dc17c4593f166435131a241c930c535a6295327a282c19950da1fc4a89305b39451549304394c308110431c7112221e59971093544a6831d254c43046394628a538608c52ca544b515a0ca68844cd14dc868938c30d12141acc116624c679e218235a134c719e35cb8854d3d424428770c73149b89893641c7290d1d52d0b721228c979491ca23c6992d15244c4b4d11861e28b9071ae494f5)
(br 166
(k 8 34 0xfe4a86b11626c448970a131418a638b6114728810ca4347b89d1461428798219e4283a8ee26231428a4dc5083a8fa344c122633d2d10e2144dc63a7a1dc6696e1ae3dc3288518a21c8392629c136879575bcbf95f2da50ca093d1a653c978a29426190d0c34ac4ac9e92e1cc31c8718145c6783b85b0d30c131ca144c33c9113129c43c930a71452626089135c6246990a25648ca792f28a24c9b93f10a51a0207307f31ca113a0e64996a1261d4514852aa10a4e8651570a14c4b51223446782290f24e5148b8c116e5c467965282669e214b3c4329a92f24ccb494925a1a26986692e24caf86893e2845993f0e645c334a720e246344cf11730c479451ae7a89e869a62314e90504a131c214f712e3d4a58cd1ae22635d3327a2264b53112652414925a224b2ae6214aa9991ca5c56f1362de4bd97296262a2899aa63349e94f43c10f1dc4c4b513d24644c618a31651d4a131c7a88549d09)
(br 178
(k 8 24 0x49c6386086390d28a214c32dc678c515a29c31c618771663dc4b8a710223c5694218e45d010d121c304a29521043049e89d2da5547288526e2dc678c324a29c5690d35c3146b92721a31d130b715a31c5099a22a334619ea24e4ac2854912653c6b94b09f31ca90ee5b4aa8e50c72dc4bade332428639a63d431d1319a30c598378b710a20ca78ada8a27c49cc11263d431cd70c744c9d050a463dc8f0f733c2ae6b88b1a6334518a71ee998898b7a5635c9398b19a97a1221244ce912f26e49c638ad25a30444ca9145404334931d233cf1)
(k 9 25 0x548b70a93c4498a31660d25ccad0c72740cf3c4953445558109a2ae48d150f719e2543f90711625c6b93719a1cc568698cd13a5b9093d424e849ca49448cbc8932d25b4c093d18e49c9591524a134868a13142dc938a13a41ee498d70932542d83ea5a60818e4dc8692d1425398a26e7491312732a284809662b4929311e22ae8a8698c33d42b4650f7344344cd19529216c094729426086b43e89b2565e52d26e3c46886d09a1a4988ad19a454a495216849c6691314e2a51518a4046b8c125a29e4983e9ca42451c669ea2b42dc60ada2026383455724e131524c10930d26b86391740426ccf0c133416e689071ee3946b8cf3d4748a495f28a2a4678959454b4428cd1263d50971411534cb70f133c4d8d70b742435ca70b721a668e912620e35cc10e51ae152848f131c55c8696d22631cc56544507b90718652d7322a494938b322e2dc304549311a6214514b71ee494538b34b44ac92907166a48a2a021425242dc53a5a3dd0d1532926886891e1ae434989014dc5252b15244c91895aea62860a5a114305b505392aca86b9131093dc8bae65542a461913092328969ca26e4291524a334c70c318a7485b8c318e7884b4a298224c7b901122424669070d712d31c928b71663c4488cd2a422c7710929c45c5b9d2212434808b324a5083294524a454338e51223c45991e16e49c9b8931222cc438f73455703c4d32565b9170e623ca99071ee1844b8911ca35ca29490a1424599ea2e89e82dcc31664acc689119e7895528a43430ca71ca292809250d1284284e905999e848479522663dc509ae1574f49f96f22a4947b8cf2aa2446b95326e284848a93341dca48a131c24a34892a8a3345189d2ea4242286522a2a4598913048d))))
(br 70
(k 9 32 0xc135c63284388812f21dc428f52b224e65857c9789f304c30a14842c8cd0938109164bc3284f0de19cab88f18e6b8cd10a18e849520c64885492e212518b31711092b253c938a31225482924d942318489661dcab88512532c424d31ea0512a45099a196909ee0c72a44f8319421ae65945146164698509863d5070849422a4a70c0a9232c8496e12635c5384b0b227caa9210d72b47a8b7224292318319127885ba0216e2a4485073445bc839273a41a65b8f522649c23c4d89f344808639ae1a6538539861662245499a14e3b8728d132c186848d712e34c788e91a24045493a11631c449011d23d4ad21c292508a929e23c9793f2564f4394e91a22268089f96f4dc32c618c711e908a28658de1866395a29631c6192b26e164538ad1126b8639ea8b8488f10e9274698cd13e25c538d70a29965687898e678ac84a84999a274ab8551ea594728851e45087a8d11429e83c98e504262a48f10e2664bc8921421e4248e51314048987899a908244f719a16c878c71ae274a08b71424f4c1035c5150f284b727e29ca99210a148c388950f222c488409a20772ccf709b33c4b8508b09a2668408ae923514909821363047a89719a28c4e8650f263a1209b4c45389fa4218213a59a4e4248388b99e22e619d20d71a249c4848798e848f119619ea487304850904a5b93a3a4504c109543428c932254d)
(k 9 32 0x22a224549251d260c508619ca674668498e557449d2d0934242be9296d0d245496832ca938625c938a72da664b78a316e25a4390d48471457d133c41268b8c526c4948999e12f256e2865a2e808d10cb3a45144e89b30624d3107b92116e31cc18cf2a4cd15f096b8a678c1424450b318e114488ad3d413e628c122a514b68d30c13344553115528a448319e219a518f512a24480859096952848d109690e334428439423146096e0b726c24ca330c2427b966142748514c512a284599271225246b8f70a931c968549e2344454a28b7122608f50d11d2314c345c314548c70f51528486ba6e4344894e2e8404632d21dc428928e548493957125262438b89e2344c486192709d5c4698c119a848939073a432c5395508a144314b715a2548912b24a53c428a124e3146890152424d1507b8611ae2248393714e50d8324a4544a9892b22b4789ea29224c9f8f12da2844284e9ca564488cd29e254868d112b4044dc9298a51455c90a2a3d5170b31962dc628f122a3345685994924a564568b73d46899ebe8518c7149304a919624c3b90718c53891a020c135d1710a2cc4dd130c72dc0fe6390e34c1664987710a21c5199a1647a80fc318b7424a10a90d63342c9071a629c5b95513e214808b35640c135c498ca404aa87724a34c508cd16e18e7a91216627e8999e2c64b4458c13c42a4929d20c74247489299e35c9d08b982424438978833c4aa8d713e3946690130c27e8094525e274448d72d23a4a492b1ee34ca59330c1494274b321a4b427c59a4e29c6198a22a304d105498e1649790716e29c4b493a2e3c4508e911233c688f52b5650f11d2126899311ae2ca508950a330427460a8a1427292d032d4f186508c11a651431d3f1661967b85b9d25543049119e848cd1a216e284678a298e1cc4d8cd242344a48930b75546291212f4f4638a72624b4308f13d54d))))))))
(br 139
(br 128
(br 154
(br 137
(k 9 29 0x5cd3f4e48964c4fd5910e2cc4e4751371f4348a51452dc4e45713f5756513a1734fcc90734344795e22c508514cf32c6a8578a90af32cd71ca30c112132578e630c147224cb1630feb989f99e9c89d0a796e2acd5026469284e90cb2425dc509522d66498e0ea2943f8d111a33c33caf1552b631ca39431165593b0f64bc598b11372dc6192e08d2bc2b87f0ee2443d977186594509471325149d89312e16e6ab0203f95d19ea28b12e607f53cb98cf4e453d210cf4fc4dd3b2bc4ec33d371dc6a84f4a78732bca695f1731fc9f8b328457cb1a8e698568a915619619630c9d13667c13a649261acd79873162be564b29554bc9d8978cb4fcae83bac61966b8b08fe1965595e27e32c978912761fc478e615209e15e39a8a08d2bd610ea20c4799e15e6981ac690fa604ac87f08a274624a90cf1561acaf0a9132a28a08ae29e618a19925dc5dd210a1574c709d9864fcb18c901aac26798112a3946985514a588cb94f18e35c3d9a127a594ae88f12e34cc1863a8e9b8324c735503)
(br 107
(k 8 20 0x28a5054f13a43ccb13f09b58c8f1565485725e64889272394ac8f11220cb5cc9b92f276142a183f0d61d4b18a18861564995903f206206358cb1422922a94a0e651503306284458534dc8694f13250427453d7332c58c9d91e10319c478cb1454fd4310313c97992578a189d0ba1c4458892b227a43ca789d2ee2bc4594a07f40c389413241d4830a18d251ca788b2964e48794552414a578ae1432bcab0a708f156575412ee2a4a28648ae5082865295e3d8505392961cc438832b22a4cb31c19640ca78731632865098e6a821e4e94a21ea58cb0c70a513a554b09e232c64a0618e728879421ccc30a918620cb7)
(br 97
(br 172
(k 8 21 0xa52720ea2949915710d43cb114534cad8b092f40c748ab9922729082c647ac2515152ba57852852a9e56c165212bcaaa061621f50f17520c2950f2bcaa9652921d4418f216155cb306b2b6b183f95b2dc2764b93621c1222c55720653887a9629e26c3b88334c183264b295e25c3f85992626c1fcb729256ca59a27884849b0d62dc2bc348d316e5ec991d221c4189531c29c3595b2c21cc8a94b1611dc318af9962c45149325e56850cb091e31ce5)
(k 9 26 0x2561e29c99327a50cad8c92421e27494903995e8184e9aa12e43d7f0af34c8694b13939421a5ec9d1421cc489652ba56c3f95f1922ee346ab89da925e4af9432f656caf14325643cc70a4ab657c97a0614921e579792961742f87f28e354d32c213213b55cad89ca5626c818c7294a58d314934456d753c54513b2b6434aa949067d390e65948695e60cbf857a1e0ba5ba560a131c9b057a8a604a38d521a56cd104895e72887a9603b4aca387f2aa344589a615f4acbc9471ca56ca58ee14a2bc4d8b115a56d032c21572464ec6896716e594585430912bed590f2bc264c710626c292b08d12861dc8f12b21ecb8a48a72ce50c50a8e18ead9e2b185381e2cf97b14317c535232ca5785b0a728439859b2e0fe1221fca72f265c728ee4ec8190f28e26cadac62bad7831c4c88d1ca2748692327656c59873122b1afe52c4e49725eb984d81a4b72841fcb10ae92a578869a207331cad17532c3b89d0f25088f28e24c3f8952ba6044693914b43432cdd883121274c91a22c455015c56ae63489c96218e2c4a513b23db50ad94215a748a51322c59905798e1d25b88f1f4434b1957242574a58791d21cc40c8f15a4884c8a49a63442b8911926a80e8af16ea29611733942b6624972925949d9bd0c193a5d44ca1e51410c3f9a614743d6309b12e4394b09084f0be26cc09450da15ca10e21f4c702944355c389550ae65c58d0f14d5743f92115d4e4a283a939344af3c54f))
(br 87
(k 9 25 0x6bd2332e33e55c1ad3f21e29c11aaba1a6486596b1362b44999e1971cc32cb599e24dad0e915a2b8ab8b1992a184b83493a81886aee61cc094d2b221e9e955292648572866b42990323c274434c92cc0452a4cf16619e86aca2ba33eb185321a2c68788791e2ccd69654dc624549ad286534ac9491664e44dd6512a274d10b99392ba469651a21d45088f0d2788338cf34c34cb189199e43cb98698a665c7b96e06b434cf97330e1268796b122574908a908f2ac4e850d3926443d372062dc2dc299a611e748918f732c13226e4d8b733ccb90321e24c9588f3c432e6898b19e29c65a7e5886883c8ac95a224b5949143112c387b165342264a91614e41ec1ac7d344cf2be0ae14a3d95d206284c70c73422a468863932cd834d6132e4dc8192b5041ac2a94912e5744993b23c57c2753f1a243ccb032d612565744d8ad50ca083310e6fc58c958e643c498d31a2264690430d60fe4e96e0732cca19030d29788a85059324ca48bca862642185719626e50c9d8338ae265031432ba3929d91a1bd234289662f297992a2832d892ba2b4b989127e27e31ca29592424eca480ea638e6abab60eab192f103272a18294c70c72464e8862ba15cb107b1fc6989903d9a648cb19a208799314c2f87b34c4e47f27a1a6ae8ad08b56c659972f625cb714318e574f7035246244c195d1d22942992f0e91a2a19390f140c658d315a25e9b8c70f110d34c4b96e678274a29a24dc6988f24c62440c9098311e13cc708195aa293721a05311ec982b1035ac659b92b2294a483f5842a44e903282a189784988f28643593344524c09732ba50c7b997306b1831d5720633d233254f)
(k 8 28 0x2c6478d50a1afa2a5031422b41b94f27e2065250f31c3b88312614e2acf72764bc292559030aa2b4879920cb4e4549ca19658973065a1e31cb70f72cca50f734402f952638a11062dc2c8990e624c749212e6528b125e3445992e0c70c740c2eea29232825cca79964bc5994a345590b31622b49105599614a4587f2b21264b83ca060cc2b8770b3244c486595a0ee6892f1872766487b0ea1032a45693d1964344d9611ee2acb133c19e274749a71aa25c338ee40c4988714229cd3)))))
(br 144
(br 100
(k 9 29 0x5bc4ed634ec469152aa9188aa9214aa6827647a465889e8ae18948c4314f60c498b316350c22a39afa1262148aa6e0652fa348a52acaf022ac48a52fa5cc55a7622aa195e2cc40ab226e26ec48ab1826b4cd8b11025543fa06039ade0e69b97d0a62cc499432bc33c32a0627e409573342ac2bc8f08f2ae529752aa15c4089e93a584a71590935545348f1162045c5571562dac48abaea2aa4397744c28626e26e57a063494d1774fc1744fd152062848b1031fcd708f13733caf93f1661fd4b03994a5748180735bd3b2bd152aa1fca194b30c2b45dc29e47a465641f5132bc335490cd58c4185dd3f35c1a54b12350c44d4d2fa2862b29191322a63d3704f4b987d10658c449371d4a48d252ca18852fa5085789e91e14aa498626e8198e0a51866d4aaade156295032ae186478acaea19aa194b16f10a3f857a6e53d2f09d0a50ac91e9188aafa0e6a68b9a9260c218932ea5546389da864bc5995e7b86b8a91862c4c5)
(k 9 31 0xaf1121ec9783d16e5245689710a2064bc66922204b194b0cb4fc4bd8513b3dc728d212e234598c519658ca58f71ca4fc7914f1649c88b0e505090a669611820911021e48513a694ae98d2c25f4608c35243e9950ea6a4b88788668cb66c618590f1204b88194af11248c598a729633c9783c88910252c489e222c9f9d217130c3dcb71124e8c516d2ac334142288cf19ac28c296f44c6157d1393945252f32a604615712340e43148119a3dc448515dc30c46995296394b48c50f64f41c8711ee225612942cc25c4888130c658aa8b71162bc7899a34c23c729822aa9c8899a231559534092164c090a654748891861d4b089d182c48bb92f2069b8c282bc14a5793f1a21d46791e9c9611963dc819a925eb786cd132864f53b12f65c559752b603daaa4ecab8933c45548f1952045858d15a6149c98f2fe5e4ad8751ee5cc4094b206b795725e4ecc29371540478d2529e232c5b8618d10c319a3446585e578831ee34ce29855b433cab2ba15e4dcc98b72c620c5592f5d5591231591952949c9a9534c29372ba25eba93d68405aa689c89730c4e8931a6284e509f93d0c327e5b45595d1424f5751d49c98513a33589030cf116e32ccc94d2de1e44e94a2de3c55514d2aa2b2a79432da978b6847ab22b4da99d30a58cc695d5e45583c93f39430d3d312b88ac8591754dcc501f46299d6a4bc9032865d457ac2574aa8cd2a4186102acade3c43f97f2be664aa8ac93b4fc9c9612866549ba2a5889c838881564a4840a7a272be93719615e4f43d9122a4c7))
(br 145
(br 138
(k 8 25 0x334a195e15e09b435632c250cbfa8212a678a08ee4ac69d3728e0afab2b7a7a214156be8479595c4af3723a44893715d26cd88178c30ce274399671363354128e594ce9395bc2bcaa90d28626cb68cd30261c748c110d3242753955c2aacf9bf31e2faab90d05b95eb79a73262aa9cac65fd3b0d49852da4e42c5612bc3b8811324ac3353d28e3f97b13b1ee57cbe88118a2a4608f113a5842bd3d2fe5ec8b02a46896d4f4608cb2ae58c4d9472aab78b295d2aa9b8c513a584264335590f2618810af3244f4cf27281863d6f276214bc97f2e615e65865aca264ab89d26e3c4a19614fc28250cb089b19e55ca393f1964e55931c30cd5)
(br 156
(k 8 30 0xae8452864acc795e5b4ab8ad1a23dca38a10ab12b215412fa2a44a98130a0b9a7eb294314255c788951ee5285598a1ee18f5849f9ab1655bc5395e2747285598a2aa50ccd1e29d87b8a09375bc0b74dc7bacab189513a19ed28e56b432c5089531c15e5287534225442b360344755949d855aaa5889909b4ac63b120b14f4ac9630be95e5588b14255c4e92b1e231c9ba9a15e2ca534ab8430e61ed6f2f658c4189b1e222c598a11650b7aae528cb15a254215550ea11e294658b315a284b133450c9910e33e5b8a693a29a728264752c22444e83d0ae1544a9a23142141362b4214895941a4e5336274628952945958914128410ccb05f15c264752ba63a2609513a17c9d8529e2584395410a51dcaf0f128644c6593b63c3c4b128e2be32c50857aae50c8993b063826554bdb1e51c8f2fe61830d550c55849b8cb19e8185b8cb13f44cd5)
(k 9 30 0x2b216f5640559d320662caf5644098f2e62856f0cb31d3f1521af4fcb69731162ac539590ee27e428a13240c95656f4ec44c9d16e16e9b8b2b02354162b29752aa244449891aa534ac981206b08ba93b3dc74a7a13b624acaae1123256313d13d324c32f20a1b5e60c5495b31e0b61ec4d9630e61dc6595b53c30d612bc32c638de3540aa8e664c5559b2ca578398de0cd1fc648b6a78579ca51c418b314e19d6f14f2b65646483f2c263caa9572f632c538578a7106b78ab1aa395031570c72b2244818ab26e6698b22c15e4688b21a3442a4c91322c4b28ad106a78a78ccaceac8912c220481aae314c58cb33c1552bc5489d1ca22c6aaae9d8618cd0ced883dada31a15eac94f14f1fc5d4551650ceb18cf0cd0a92b2a796140c2949d0cd0af40c8b0af19a32485066a9e40cd88912b213261aaa18e6a8619ca19ab691e2de19abe8d51665d4cc8c73dc33c3887f1666d45b9991435944588514232c488811593dcb68b113b324ba8e518a192618d5066ab2324c7574264649591525842f9670c92ea2b8ada9e1523f8ab26e0a92642dcad94a2aa594810a51a423ccb1aa5ecc719e8997f0532ba3944e8578950af2947295531c588b31a2152628bb95640c338639962cab7862d931935bcab8f13342ca554628af584bb85848f5bd3b16f13b5857f1aa13a2c2578c729c5fd370c9ac25e4bf99918e284f74fd41)))
(br 149
(k 9 24 0x51569302a68ad2ba57ca196335a344c48b14e4ce97118118a648d506aa8a15e63a8229a4898f2e60294c525e21d391324d8ab15a5a44e49796e1a6598598b70ce4bca197114d14a50c992d2578a08b71413dca90b73a42bc2bd4132415e649829d83dc579411529d8d10ab282b28c72ae5d4a585f497514b888119251c60a921a2304304f72822ac648872722dc55c4ecc929a2dc699412725794b18e1fcafa7a0498bba8a28a5995e5fca39430fe57ca58c73246a8914545141456acb295e355391d2324a38b2a7a29a53c978c921ea48272579492ea3146a94f16531c39ac651497a8207b25e29ca12c66347897314331c298a08ce1424387728e73d4b15f14f21e50d4b24c534534bf869514ae8d51026542bd892de2c4b09692925dca79472e2325570af1628a8338af2ae2de05ee1a5e50c25cd31922ae538578ee2864384b96e58c43c64a2a272a78b1a829d9862962ca2949798f29e4ec21569504594a08a92c650c6985952f21e409a71e25354514d55c58815e349732ba2145cc891822543aad263c58957276868528f228a136548559452342ad5f0af684534c712a0fe6289b94d43c1eea295f18e152628ba29a288a29a614ada8750ab2c458cb293728a60d850f718e50cb198353d3909ea9a18e9c8878af1a63dc294c70c753453537182b2852afa282b88528ea10a6494f1e2a4887846a8a57c9c965454cd)
(br 155
(br 160
(k 8 25 0x25c9f8c71bb0c70cf4fd131621dc5786983595e27a508d729e5b8428971cc2dcb32b62c22c657a86b2858d6514f31c6b8972b673d6f1610c75fcd195918a2dc688b33062c6699bb27a53c4ba9227e4988a8b796e50c3399f1130e653c2995e23d3b16f1622948d1625a4adac651c6383f28a57c9c8524af08d4546394d27a5749cb9e5842c46f13a25c1a4ad10228a4c8668973442863443495e2f8d50c727635cc91632b69fa062de1ac4988f12e354728a719e3145b8b32b650d2f)
(k 9 31 0x9793f2f6c2a2660cb095f28e50c18e5794a30ace8e506995e498c529658c1622cc63ac625cae8531a62c6a194d0a528429427ea6959614ae8979622a4598c50a5284136588c51426982bcd31dd130a509931c6795a15e14331d5916634d610ab1326885891318a49aca29a1360af2a4afac22b4628b319e43ca694a332498952ba29a688b291a61545063963594699aa0bd95ec096b29658c6aa9e0478af0ae394a5594c48529aa1dc2bd4f25e34cae9611622b4354d111a8181ab53458a264ecb395f2ee56caf16e226a294b18f276598b59a314556c5751356424cc909322c6a8b58b5ab224c338acaca2b29d8c12ee29aa589da1e1eca28d534c3245ac61d3916e5dcaf94f2ba3045390f2b652d650f66382ca8986b19e2848f28a29ca78d50af34ca595b4fc304ae9691026646881d56529a2ac6a8532c44ed2f1d22a4528a70a52b4a29391a62ca132ac96131d034f45949c94b13b5644e4638af5acae827e52c993029eb122cabe8a59831a66a94301cc9f94ab295d58c2ccc95241ca44843ca5524525792ea2764c969063aea314c914d5542b24c8448af29a52c498c516e2ccbc8cb8ee2342cd2f2946ed9b0a194d294898d333652459b0218343c458c73245a54f514604b4869ab2c28a7863a266a8b294d3026885645bc878c7166c09452c6579494e50d057857a0631d492f260c5487b16e2c4b48b31a62dc538ab19e5bca587d0f29d8b31522044288d1d221cbc9bd3525746baca584a2864b2a058c895558113a51ccc89716b5746058916e1d44a8811525a43d9612cabe8578d5264568598d51ae9e86aa7224515))
(br 134
(k 8 25 0x13955c515870ac96930ce52ea304294598c119e2b261a9a354157192a699b17b3a626ccda8a33d1332e31a5943244b53c598a7195282ad89c9ae16f44ccb8a72b653cb99594ec53cb999311e498c28b2a8a6181a5571854e4688c15a4af0d111355c9d94b19a2046a8c92ea5a42bd455543054314b19a2ea53cad9412ca50caf52415e66aae5ecb2ae618ca18e51aa2444b8d130e5d4b7969182085126678cd4e4a28c516e052ae61d4689655b4a48c11322bcad94d2cc294833dc0ca2454928a4e4264648af3124e4b48d15b4b3955157272514264d1564274428931452bcd7064ae652c52d3b272314609553346a856d3b2c50f)
(k 9 27 0x4890313b524728811031590b32bc54ade51456cc794a35c554c90d7524a18b794d5cd3f14d28a56caa8e51822e25cd1316e35c6194f06ba7e335590a54ec103514a55956918b0a499aa29ee22635c6089729e2dc618f727640c5893a2ca13a1ee479970c35c4d1ade554cc95f2ce5d40ee66ab608198647af64fd0f06691308991e43caf847af6b7ab216f565031035ac28a30c4991333458902276c494d2b62a4226c589b5a4b989d55c27429cb6ae23dcca9aa1860b15645ec8985b21e40c4997927e57ca48d723c29433c6b8a11a29e97d11a2acaa979514af0d1244a58c50750752ac30c2254515a5f4b989112a5299a16e2cc628b12fa2b4689520af0af3456512a214af88f29629c9f95519e35c2c4cd3c42ccb99493dc4fc33c6695627e6895721e40ca5855b0e0cd3162dc629569d8528cd1a2788668f12ae31447a922767b8588ab3942da578c51a226cbf9655154d0c515e35c2264c8a494a514a58a130c30c529623dc9d14d19e5f4a293d18a2b4588a929666472a9e06193a4b93d2262c4688b721e35c525651ee6aa7228a05292e668b118a28440c9b15529d3f0a95f4554550294b1334f105292e3248993a28a4e4b295b2aa3145089514e162668b315a6189d8d119e664668852dc25c23c4eade197324498b32f25dcb7a8a53c112a78a72de8186f2b212ccd99d27ea2864afa5cc5593d5ec6dcb116f34612e89889a8a5cc5144b336ab80ceb3a264ecb68b32be29cb993f2de1622acb7aaa9c89c8a7a8a55c4e8ad2262ca294c314f66c6dcb10ba92a344a48b133440ca2ade789432bc2069d8c92265149f9aa0772aca595727653c6a94328a7b8186a7965142be96927a50c538f71524fccc95928a2ace506696f142274219592da5d47285b4fc528c928a59c4fd7b27a53c5b94335d41)))))))
(br 120
(br 103
(br 178
(k 9 28 0xa289da5e40ca59432c631c548b52c24fc292564c28d118e59caa84995d2e64fc4bd492aa57a1e34ca19034d45c5252464b4a082c5bb2e626c1dc2308a112a48699d2528b99669d90f1a2504a695930a2b2aa9374e40d243d3b22aca8a285b96653481b021321a45912d5b44b45889d96e2d4c2a8e26a2cc4d451ca1852a9240c4e55558cbc88122458d9732a604525770892768794d0a6aaa5e4429491024949b0712f216a2c555292ac8ad94726e14aa49232f21145590310a564ca8b1b02112bb94d6140956d08132ea280f6b4a1e28eac94943431c5e444a72a085389d9123299a16e1dc398b527e51c4490f11e24c818ab166514c28d118e418aa94d12f20c2bd2d28aa7813b50d350e640ca08a52c46388111a2d4495490d21e426a6689d0a72d41d5550f22bd632c214abc89fa5e19a2bc6388d14aac94d1475145a515031d35554a6a6e28e918b33d408926459d350861c43f94f0e662c50c5353914c2942911a11a2943faba1263349b13b29e3b95e52c58cb70b7204d7)
(k 9 26 0x1493344c97130215eac86530a3444096125a234a08a555d694ecc08d1106584a484585892e40c63824d3513b1dccd6b4cd8c6a8226a5044b0b0a761b89d8be4b4aca8e28eb682c6ad9252aa4dca48ab15244a8a13b1d54f0cd155224644af18e2345292109d16a31c8325a51420ca38b5163294670f2584274578b5166a498d0792b6524c68b316a5054d12d10651cab94516631c5a941564f50ac83c9ea2a5472424dcc493925e5dc399551a2106588a09031265349099a2bc59af21621523d42bd491323a55b0f54b42c57915531a51cae93f2f255d5912d51455c9f9660b1564524cd14e3a4548ab16615ec68d12f20599329a94716a48c909ea515710cd4e425cd32442e61269aa76494a28d143c4d8ac92521a4842642bc8925e56454a6a0fe1aca506961c40d7b10218c4185795652c4794716e21a879ae24207b5c49121e334aa8991b52aa58c918a4a9e9c84893918e2a4cd92f29229aaa8adae251d2d0af25e4dca590f16e6b8c48a69592c45c54918e234449ea21a564294295594b54510d12353414aa6a4253d7d02bc9158caa8971a619c6b86b9374345b94706731c4bc919374e5415bc2643127a90d15e1734ecacaaa4dcb118e1629a89ba1e16a6b82dcd728e43ca90810f65254513534515))
(k 9 32 0xd30d310f1ec4f0fe17c23c7707f19a30453c970b895d26e5044a88314aa79a60fe8985f2dc09e6991609692e4d4c33d430c699de12d21e4fcab97f22614c359230fa5045698649c4188b19a8185b4ac9de25c930b71ea44cd50cd2ac56cb992b1232b69383f8b62842f89f91e50c334478489ea5883d4ac9865149b87712649c6aaf61276ad9f07f34ea5849c1f21c3bd630c32b458cab08524e458a914324624cac8831ea5a8619ae18612730d3f31e4e449d492de50c919371522ac5aa0615a17c3352325626a10a528971aa11e4c8a130c4fc2305091e264958672d61ec830b0ac6a182a48f18620c9689bade69c60d7f0fe16a22ca18431063d92b2960feb582b050d5f18c3f35c24656c8f2925fd0302b03d55f17d632f650c81b3e27e48c9686315a3d4b590313f58ca1a4e638aa93725650cb588716225ab695934c1869393725a58c91861ade2b47796e538608af256274225631a62cc504c312243cb18ad30cb39372d22dc30d2b10a5b4928f52ca20ca394b04895e938b294725c30d5509343c4589d9a60fe5a89398e0ef20cc1057a4e3d4388d3276245592642829396314e24c305250b21c44e92b12230c3c9ae09d96314324e5793f1165a830da926455c9d89126e4fc90879654538950a48d22ac5b9952421dcb493a2c643d5905a94915e348950b26b830cb524c69a6a234608ad1ea3a822c4ed972e6164598a295a1dc30cf51a227e4b8539a629248a822d48105790f4eca385aa564d4488b1893aaa5a4a59471060ee9d90f10f26c568ac9260e625c93a566184b8af3d42aa58c1d4af159624564ad30ce08a91129096210a4ec22c3989593549c5985398624e3a8938fe4ed4914b18e4ec30c7731e43c5253f28621459ab60d749d410d7085276a1a6e5e45052335515))
(br 116
(br 137
(k 7 20 0xa393b27e534a78911de1262243b95f29e3bc56a824842c56f2d25843993726a23c2945888707e13c3789111e28e7787326e9c8af0911521621ccb118a5e53926a155534911929b855a822ca328578c956ca384e4af1fc2c26990225a479250ad25a4e43a8969325346496f31c5341d4b78b2ae29c83e8c751c5c49116f3244b55b12d5849d08d24a3145489709d294bb94125a4d4bc8d3484cf)
(k 9 27 0xb886798e564b289915909ca06588b2a829b8528b123c48561081a426494309c99e3943f88f1929a84e8cf24c34d2f16f5f49586793d0a7a6e5f4d315640c4dc58a8e0734fd5b13d2563bc648cb1521dc5593f24223d6f09b99e32c47a1e26a4b4498b31654e4a18b29a643c324ae8cf12f16287869aae25ac98499820e632c909552ac55cc7161256a185884498281a7a1634844e89112634ca19ad21e4acaa8b127259412156cc92ae2dc698ad2c64fcb2ade26e4ad490c92643a258ab2196564589828a95e08796320490ac240ca392f11a3944c9351922dc5797d16a2c260891864ade2cc5a8b721e24234cc513d69c24267afa27a81864982272a38a0a4a4e822ca493a8a81628a864a7a254af15a5945488a9822d44792320e51c438a718a2cc778b72ac1631a45793924a50cc909299e4b44a8c11522644f4af27ea094d28e14e81838a6a143181524919925642b8712d26b49c9651328a84fd412421d4a68cf3141d4a6942639369d85fcc70ad0569921925398e15a4c8a914d2dc31d590c932c59a7a2d4494c10b09990ea9e84d8b751c6487b25e6285ed2304198570cb694f60cd585b32658c2bc408c940c3147d2b6b785386293a4886389298a5dc918b31824bc5794d2de48446afa0c528e25c5b88516a2bc9d14132cac94a0a9103304349892f218aa08b70aa5a45a8a513b3253d1422bc928b09964e4b1031d4125e2b4288752429e8c918262448959161204be8ca1de2c2818e614e2bcac9630c95243d8b32d2585150a72be2bd3549c0a72ca9e9ca3049d88393b15e1ec4289712a26c5698e1a67792f06498e0b09624b93529631ca492556429d6312f15a31c9d95e18ebe91e4d4ad1964ac3b8569362cc428790fa2445b9651a625c4a8b516224eb08639322c2b1a2a12f2764792615e1622bd6116a21c1d4c71cc4f54f0b112e2dcc509a98e534a08a5194c3))
(br 144
(br 123
(k 9 26 0x1730c94f4a08a08a08cb324ac87b2ee5c56f0a52b25989cb062dc9694326a4bc13a2dd5b31616c1d49e94f31667d731735dc459570b7ab6505633247312310c5ac919572c62dc4e99714e3945698e60c5cc930c7086a18489590a11569c9692ee29e0ce504a1a7a282ad98515a6494a18e16e24624caf5f45a8cb1a2314a78d321c11a9c95929a6343a8d115c4945bcaf316978609491225345292f1a633c629591a22a49b0ad19214a728a492240a76272011e294c956cab92d28260c5a8e52bc4547289127260c9d126b788124a34d3b2aa50cb10ad23c5398e564428cb18a2dc5a8d30b12742b4bb98927a2244988516a3149b1825342948317739412e32c5a94a524910691f42c664949272634919560d24384d4b116e394658a783955b2aa32cb1286634b79ad27a29e9c88532448cc7292192be8b31732462cc8aab266c24c4d52310a4549293d2922cd892bc744c48a927a21cbe94915a284649021822c47b58413a2d6558b33243d89b16e192142558ad10a6048d16a2c258856a6a1366886494a13a48caf1432c265a4e0b792e22c65962067a6a3445783916e164b1274558b50cf244528ac9025242c5411710d14d452952156be8a10aa9521d4c7069394f5)
(br 138
(k 9 32 0x1630c749c8118611e4e937046922669350f21d424cd113b5c42f2469892e24f4a49373025b53904b9821e4aa9990cd30cb094313b4fc0d2559161864e8b0a6a1413353713b34c4ed272c419a49c4fcdc9032ba6b4d0995312b794327a504245352c4be94926e19c258c70cd26a244339520a96bc3b89d2c25684e53515a6895e0499032a4628ab2d22dc2c99915aa087b18632c3c89116a2bcd70ab09187f2742b4cd49c49866a062fa143505271491fc50c571962be819ae2cc468b109f94e6184e98216332a5545cd590a70eaad93f624ac95f2aa919395bc4599924a2c64fc4d96d24ebe856ad62fad189eb0624c6b8a097d40c234b30891272ac68a8613d282524ab95513b5f46a55923c9384795a50c2b92530c1561b55b49daae66c55dcf376b78ad24e494b5943334af09d2921ae5590227e8385253f09d1ae32caf14922c204aca862dea586594311acc99e0af2762b44d9232daa1858b4e32cb58838735bc5bd7b09b5fc0e6b191e0cd2c65791633c23d4b1491632bd3f4dc19ad495520e0e64fca90692744ec9189d90a4482154310e1cc234c316c4ecc113b2b40ad57cd70ae3045588d27630c67a06033a864fcab93629c4384e89b2b46d48f09b11e1bca906921466cc30c102f1d45582a0ad19a1793b11e46849c5308548c4389d0e62be819490ba276292ac91a13620846986c095e63992122564569431a25845a85490616f2c49d26e5e4a48d718e5f4f5)
(br 158
(k 9 28 0x8f2941165382054131c5a87328461831d412de4e9ae23423555135244174c114134415abc92518a2d43a89d1ad5a44198926a5889a8d128235c818588a924435d890a09ae6382bd4114e31c8195729419a9a86714e22c438c7142344b689114a35cad0489524695614aa685281935bc568832be6844493f1a4c48a10921645388b26a5356926e34cb118a7284e82ae619232e649c5ba9a22cae9432be314a58b79960d88b22454d334818d32c45b4d126e684548d718e9c8915c49d8b72ae52c938f509619c418c7142344698c5182664a68750b15a436e314b89426b8a6b1a2d2624e50d130c9cac21390c72a4a51824dcb08d15245ac2eeb085688983a9624ec2d91e2a4534ae94a21411e5893b2241ccd702c43491e4e9260ce554baa8214a66ade2cc3349d94e1966789dad65794317364c0a71a4d719a33c4694f22c2de2de42b126849aa6e08989d5bc29a3a94113a22cb59775cc5994327e578b099e29a559250ab4d4628b78cf10e5842de1d4af1262cc418ab24a5893518a29c9d90762c40aae08b5854b1491961ccd683f33662c448b08618811d5891662a442857a4a3042b4659623345282bc60975534ef15d684304349ae10a6286191330664c6288b10e1bc3f8b329650c77a820ef2bcaf95d1623349f84e95a53d3549c14f4ec690a729428249d23226578bb93b5b43984d4a59392aa348e524a604528c10e6618579271fc55c48d3b33ca48528e52140fe49ca7873294274c319e30440a9a26a26a508851ca064394af24a1cc898cf6245b49d9572921cc2995524e53c5688530e44ccd31cc9)
(k 9 26 0x274548cd0ea2c449ca09ae41c49cef16e1624b9370b140c35cc704bc4687f294a90af19a274911ea25c10254aaa2c2b885495a2d44187503a95e11e9d95725e504a58b320641c52c9ca6e1227a87a93b20c5696231c29a2769f8c4a72a79070c0a7615e204ab94b235490ad2eeaa8a78bf99a4ecb68b329264c3094b20e29e4ed755041d4529622769784eca493f5ac4790708d32c588d71264bc1cd412969b88198a648a18b192327e50c6b8a1af65784590215e4b84b91e29a23d130c952c27e5c4b13d42c657858a7e668324be8a91262045293a22d57035d85196578b10d72a42bcd112e2b4669070d73d458d372ac2457d10a48cc29750ea4e864a76282a68a525a4d4628b509d2c47a95919a8185781a4cd1412942685791a2745494914e11a8199220c6292d1ea638488af0a5162548832925342a50318e15e3129d852a4a4d42255913713a4884e9521032bcb118a6494b0b195e2768193f25a2d4a693535c564b89eab0ab634ccf08b16220e558c726e294a114119a244c1))))
(br 104
(br 156
(k 9 39 0x14d246244579452fa14510319a24563555410fe057adaaba562c20a1986578ef21e2c42c45d1562c63a93f2c28a94f2269a850caf2ae52481881a8a154968a48ea5b4a791329abc896ab20ea27e2de9d94721e40ca19620ae2ad372925844dd13141046a289ba9a25aacaca28627477a4e0c31372faa28ab13626a3f8ad2da4fc2b8b128e52d152b244c9390f3249786184b88193f4dc8794f2e249c7783a9232be578732d65c56528e52caa8b312655c6592d30220c8794f0b52742bc8f5bc2258516e2b24a8c3096aaa2a9620aa2e8911924542b258ac213aa2a7a0b726c488a087b1625848694f0aa2446492f26e28a0852744882d26e2ac368ad264ac8950ac93b44c750ba26e5888996a26ea7ade28a5bc9e96126e8a8515654d42c53f2bca58a2a1e13d3025b42b8732924fca195e324b085531a60c8a96328e53c96a0623ccf08f12e13a678b71a61566688723422a4b8a12c63245b8ab15244c25c5b9626a83349a95e15c6584c96e22a1942b9661321cd271412a428a5948793d2aa5991512a4d45482d1452b4698a10aa32c4d93a12225e0cc658cf23c7514f1742bc4e8cd22a588564bca6a28e939a5099614c08598820ea488a10aa2ae2769aa2a2144d52f07b51449c8d4340ea564b158410a55474c8f2bc53d2f30a284418ad1852cc24650c9e95ea2893996234c904e93632ca28a9354f7)
(k 9 39 0x264938c30aa56444a7a15a2a46185526e4acb110e3bc25cb709e93228a5697d2c24dc28a244994d42b29e8a219e348890ba57849c0b9ab69a93f2a42f93b2de214cf2bc819920e64ec338cb22621c508831662dc6194b122868c119a1374f4d309a93d2567a9552c232c4495905893a57893992256204b70b73542bc649522c62c464a7616e3250d1a60ca204938d53042442d286a56669ee1561328697933262c2f93d2bcc994315a0e69b9925fcb095f15b26e5fd451934fc326919431233d44999609955cb304d93b2bc4987d2c4838598579927b8c11de162668b715525c25c812961326987f28e0af264b297329625c698932fe2c49b94327a584a3a6a21a5f4409452c261859935152418619aa0fe15e3dca2897186aa9611aa50d274545f4c08d321e564b193d15727ab096f27e4ec0f71ed3509d2354517d0af514b096f27eb284c9020934f53715951c2742d53d2ca9589a9865343dcb092b2da564c59991565bc8193727e4ed410a0a7a0e650cc928e2d4559552c69389a82cd3529a584f70c251c9e82bc9a9993d5411869689f8324ab87328a9a8b1a4e7b8b30f7166968c33542ca9a99a1523dcb88c116a2ac21e58cb88c34ec32c338570f61f4af95b2aa59447ade55caf1895b49f9990618648d21bc2bc7b0aa15d3551421e9b9450c34ac9f96f0ca664b699a5844089b9aa0e626ab097f10a32ccc89727e5549d94b28609d58d6f0b51666a85596f1861fc57a561aaa290f0a095e64a4e1894dc4089713a2dcb294718620c9587516a5c4f545549))
(br 100
(br 160
(br 123
(k 8 29 0x67a7629c458b31420e54e4ad8a52f65a4ab9952ea58c50d352b2166a295e08f515230919352bd3d10d2fe33dd312f18a4d4598ce2c6a488117f0ef50c5584e95e4bd2709ea462869397f454ab95b2925cc9d94b2ba4bca2a1a304a38a9086a6a598810ca21465cab0a532ad0897ade5d4c68ab9494544bd3d14304358c4098e08f22ab79452ce64c5592b0af50d2316349ccd12728a658638579124fc4093b09948cb78a1a5e0c22acb33422c428a2bd234545bd2b13518e5857d067354f5)
(br 138
(k 8 25 0x21ab19371aa32ca295b35e41c514c713735e5cc838cf3266b98f1552ba514b188119e7a9471571eabd881a7613b2bd6f0af0b78b328657a6e478a2a965fc5ecab95d136554599772965cca48f527631c19a7a95758d3f16314326e57a7226e55d3d15b0af32c818c71bb14556cbc88b55c6a8578458f532d370f52c626c3f8cd59c2e623caf13b59ca39371575bc6195b19665cbda1a0574af73d6f4f44f59315750c1ea45afe91830430545162578d728e15f2a53702bd3b55c4798f11241cbf97358cbd86b8aa9452fe9d95b4fc2adad09917d164c31550c594526ca38ad2a4cd0c8a8a4dc4e8892042bcb89ea13a2054914552c4fc9d8cf28a3d4524891561524089d98215e4e8d680a9521646089d2b42ac3890a63858ca28b18b318e29d3b26e56caf11657ccb97f0ab8a716657b2630c838cb1ae5eca5a1a9282a42e94e30439855d632bc224c713f5ec2bcc98f548c48c5988714e2accb07f50d27)
(k 9 30 0x2865382a527302294668e515f13663844cc0aae4794f4f449d7d0c73549b94508b28a3954b1251ca32cc10c71ca9c81a4978a794927614e63857886294979470fe938b48af156c092b0af48d3d2722c427a92ab64dca293a04e9420be658851664ed2725e24e7293720e56cc50af14e4989c8ab92549cae9932fe41c9d8af296b1824614263a7a64ca714552c32c30d5733a5fc9788f28a1fc959492865ccc193913d52c9d065a4e39831d3d26ead85889394b29c918ef15e64c8b053abe23cad94f58c2ac934d448c6b8ab0e520c5888925e31455c49caf0fe4e830d271cc5989313d5a4ad9370184a51ca2043986d0b13342bc8d2aa2146aa7a1ca62855574609452c652d6f0b195710a304638ad1ea24c89a8e2e69a92f26e4ec588af2de41d3f08b049a8eab8af4341522acab13a2444989b32e60c8997915b32ca19812bc2bd3728e27a09d64caf31cdd8b188b20c514558c728e3fa6a3144293b0f513a514dd9072fe23c2d8690ee32c6298d10a4ecba99f27e64ca3a460e628e638b1a8a48c4e8919362926b99117332c9d98309d18e9e8b313f44c4f4b18adace65cbc88533e4dc32d3f2bd25055858a7e5794f2865d4a59454bc2c6a5a722ae2cc9b9393024ecca8c529e20cc18c70f518a918a7a8a58ca5ade0fa0aa14a6686d26a24c9c9452246580aa494c191328624c412bcb993a26c4188f14e2cc2ae38af2099196578a71ae2748b0c220462947434cf00fa4995711629c9d31a20cd08852f233420c3094731c15c910e211229c8133c4d8c32723045885ed4320e63cab24e3549b95f25e5bd03)))
(br 164
(k 9 34 0xbb892a7a28e27a33c8d14a3084d2ea1f4a28cf0ca3d44294f27217418435c67b1a2942949d2344f5a12a44f4275472065586b8a524e50c8193931428e3093d31a60c40cc52b253c7a93915d611aa20697831c9588690240ca721e1cc4988530c15226c4488f2fa53c8694d28e49c9b935274c88c727235440d2f144204b304e863a9a4dc9597158497903272b79790810a949cf713d12b204be8b312721e51535093a7a434c30c34e4294be9351322a49c8b31446a9716044f49288933418ac494526a1d44297713a234398298cd3dc5cd3d1261521525388f32c3dd2f05b4734f49b0a398e5286696610d274c32842e29e89ea6a2944489aa8613a8693724a40caf02a481a8a3dc7a8752de30c86ae22066392726e2ad1512725e50c81897a6a2e28a89b93d1065e450887234294658a111540cc311519e598939474344ec6b90d20658cbc92710e23cad9471863bc8aa1e1522ac979ee14e314558931422b82753d0b34ac4498d2f24fc2cd3721a2ac4ac5706252721e1acae8ab4f55b1355cc59c4e9374bc19461ac613a584659630b34dccf11622aa18d688aaee24c979ee1814d49ca06578558f7055b02156b88d226e4688908f26e5bc9f8853366784fd931715cca593511249c9b94320697850a1a24e6199a13629c9387327a32c7b8f50a730c869aa4889380b42e6c491a1742ac7512526e2b95e684a397113a2a4658830ab1dc2a45ccaf23c15e9b9668a849c63a2a2565987d13a23cf708ab124ac3f8b31ee6a84acb31426185547d1865652f0489791d54d18d5f4c1)
(k 9 28 0x27a0d611649d4721e40c9b9622cc3125791a1614944f5451472c22bd9b3426346aca52aa214a913d35a26e669131252bc8192613d6242942a5892aa9b8879035c429d352fa435830ab2e65152f0a50979894f5450ea2b2aaade1715bc9114548ca195e15e2d8578ce15e398489164946153b2c615e6693528e116a58b9a1e11643c6113540ccf09b9623342ad3510a5544690d2fa5bc488e21735842de469424ecc709ea8a08ac29892aa28a3697d1594942c483a6a18e868850e26182f26193b1ae5784899a144308a926e2ac4d461b122b44484fd71181624a189a90d5642bc5519627e4894715a11e6194b15943c818b79524dc4e96231d15053a8620c5287321e4fc4f57322630c274879964544288aa762cc29c9e90f2c4819aa0b798910e22ca19a12bc55a7a31c428cb29640c2c5632765145c49aac229eac84e92641ce504e8a287f24e5294e2b4294ab25e24c2a4cf16624e23c5bd3b07362450d8304653c4aca18a61574ad8f0a19626245704796229c4c89d15a514931452cc48ca188f06955dad1454bc5c4ac94f24650c4359b166b995e2b24bcb88224b14d421a9ab125f44284353528429545044a8a4685093531ccd09a93a2a4579967b85484f4939525c4879aa53429c3f9864bc679150a51967b8e52b2152388b30a92c4c5)))
(k 8 30 0x494618448b10b49623482c4d51024884e9371ae4c8729522de5849bab29e8898fa434114cd28a16e16e32cb789335c26c3f98e2ba32d130ef51426cb313d28451c6ba1a14b4344acab26e34ccd1132c41964b92224e097264b7069936284c72262c477a5a1361f49e891354c501fc9d49c9792331a564ab97f2e24dc2452b0b15544bd5b06a2bc494930ca58c9f95d08a254a28e521a2b48d1551ca5dc9599909e9362acb7a4e1f463866a8a13b4bd0d04c9ca0e64495e24a1564d90d12528472a8e2562c8a28892c65645092227a4ac9da9e27a49cd50cd041ac2929627b85594309b3348189328a4dc4e8c71664ec0ee939232443346996e28e6a85904d8cb20624c778b72a42c97335c29235c7f1662447798613b12667ca1a6e244458ef27e5ccac94535c3f90d32655c4c91a3dc1ae9bac611a918592e2494d08b72bc49c6184a922588558129121125889d2b515)))))))
(br 145
(br 131
(br 123
(k 9 27 0x2a42ac2ac51d3d2aa142c488929a29ca09ea274638584a093e9da722724ec9b9532c25dca88c72f65d5350c5a724f44e53b2a2354504c70a5314504a91020478ab3d4b69352ca9c93b18a54440ae22762e29c98129a5445057f26ab0aba0e2b898b26a5e4b28851123549b8a7102584589ea4ecafab218e4ec4e9c72ee57d5701cc833346388f1020871229c89d4d45889f0fa314334a933c57d21324a282dc6a8519627a94d2ca244ab8b799a514568cf16a26a515412a2689250f52429684898213b312609432f2594ac9470be5fc3f92f19e5349a8a510a4b4a89391ea334a293612d0a925a2ac4c9aa33c354a195f25e494a994528e25a3898a594a88a696a4f87a8990c7224494b5141294831590c72a6514b29552baa084ca9a545391510a918e4ed414ac14a4c8d51d40ee16c9089931cb295129a2826a91a059314a30629aa54c4088f156534910479aa688a085594669c5859925e14a4894317154c2756f1653543548129a13b29c5598e1ea68863aa2484c91391391a45384c90a344cd15533e24e3b9253041d45486498a1925587910a19231ca314122c324910c9274514c11a23345a92528509)
(k 9 27 0x4dcc929c57c8d0a74843f82048d2a42a4e916f50423cad33e192a788916a0fe5285092d16a3146587f26e3347a96213b4b4c10875fc2046096e0a92ba1fc649871624849c9373149f0c319253c3f9450c914e1bc3a88111a534478a54247a93a196304584811aa0d52c2b3a8221ca289d84ed3d1d24f8cb0d54243255b0c929c8698a2824e49694521a4256f1411563d4a78c5302908849630a33a45486298221abf84356539458c8315a5b82beb084f9aa53c9b9453565ed3d1414243556f0c929c9a90d14d19230c378b79421d52107a8a518653d3d25e4b4b293b2125f46a8c156c9d49c29c4356555c6782656f0ea5845088524e574a68cd1024f452829d0927c13a2942e9890ea56465a125841dd511022346a8cd1fc9a88f0a518a1d4ac9732ae9087495203f83f424528d531441ab624e4ecc90afac61361cca0aaeb39611a4a8a122a2c388489a5349a8538b64f53b15753cbd8a7ade0894ed450b190930e9d9d21021a4cd09ca122952d09da72324a90e90ad57496945152428748a92722b44fa426784e89d9d24b4af92130c30c2124f875314c131c3a41ca4941d4c33049387913a4d4b103c986908a90539866387f1212d429ccb12121c18674a7226a3a4a514710d4ec3f992186a2832d213d41625399a1364dc28cc321a4845bcb09652fa4352704f94aa286098e3346a98a282434334544c92c69099e818668679ea3549a8c9196514608912122d45b89f24e21cd1))
(br 129
(br 103
(k 8 23 0xab09799208d59d3f2bc4192d26a22c64a0232c6713e1dc6381dc639872bc668668a098e10e31c9795e43462a0207899657a5aa782bc9f992a284053b10e2044e8c70be2bcad8928f127a31cad881514a7064a82584ac84493a2d4558b3a5e7a821c649012bcd101a27a9e22a4c38c92bc809452b623c588c713f2953903354f55cb18cb15219c4388b13e2bc4046698e988588ac922588ad2a25553122a0d22ae334a915a4554114f2c6b294d0a794a17c4796522a3c82c4cd23440411cb115a9d82b4cd16219a8691213d295390ab13d2c4f506696219a434a892d2622a4488a53c42945f27225e5a8c526429c808a095a438528a95140a755c65a822448a9921322b4649a2a389d9011923445897f066aae488b19ea314658669162ac579390ce29d21)
(k 9 29 0x5644dd2140429d3116a26e3b86b0cd3442b4c32a64347a89893a272998619415143942c4af2c53d4e44f5590ab2a4aa8c132c2a48113d2642c5890e515f4e57d0b13a44e4aa93b1825847495930c27a4c4ac9e214a5a9832ba5549d8a951c1565898a26e0b514aa39372be2b4f11124cc908c52aa304cd065a7a5549f8e92729a856959344504484bb89da82539891a258caf9351d225e5893f3242b251cb098d2fe3442c49aa727884dcaf32451d0d18a305650324c31623f84cd391393c4568aaa6a132514c909e962ac95e14a6299f56d270cd1753c45489799225e6289caca4dc51d5b0de58c9daae054b1e1e29f8c929cad95f2ae67c6890e12713a344909452029e9832ee32419a939771a20ad49cb3899324659454cc2755107e4ec2a48727ea7858890951404a98f52661dc9c95f28a53c6889d23c6a91508f2aa14a17c17ca70ae08929c438fe2ac379351aa808809d229e6493913d15a2ac5a93527c4dd450a531460852a7629e13d27cf11d2324438c149c4055f04c49b51c6a86f2be0a51d29e9391aa5943e89f49c648c528a4e84e811e2deab92d29428c7914d28469cd51d24e42946093e21c504ad404648b52760fe13127a3f88f2c259caa8e91424ed6f14d28ca716327256c9393b2aa54486945146afa8e618ac9391825dc9b9451471d29da2a09ca02234a31562a4608a09925142829d8a09825e4b08a92725b5150a31ec63dbb08632c565270a715c2647f2bcc7))
(br 132
(br 123
(br 106
(k 8 22 0x2569d95655c388791361565384d0a71565484e8b653429423c7731c2ca4044ca723481a4269529685153b10a504810a7256584a89552c6574af9012769882a242a565349885b0429368092d2dc5549d92b31a1d4b29592b61e4a694528225e4489927e1c4a19ea1392826285192a14e968f511e2f20e262952204a69312442565b92d0fa2443792f2b650c449452a2534ab8750ee4fc4d9a211e0fe4bc7707f1ccb385193e2dc938a930413e3452d25e59c9f89fa760ea13d2b2fe58c1dd51112614b5)
(k 9 27 0x28a2824ec50c205415149381848d254554753042445b99e0ee6886890a61428e4e9ea12b11231d41262344608a095e29cb099a175234a90a298e2ac599011822441e9424b428a0cab092d19e5b4c89012aa0a9204855049c8791423d43a8d1594928b518a0a919aa093910a33c31c9d1661d4608b98a89432a62e625e3bab6a098a2d44ad4517f1715ccb3a4a28a9880ee60a622bc5d50127216a6788519a2254d0558af112204518b30f627c4896527e5b4a2967286a684a92b27e56451943166a09ea29a1529290125ac29322820fe5389b50cbe95b30a5743b851c69224c71651844b4811062dc2c60ea9693931d2b095912a2825541102286ae875106508aca4224413e548a312d264c295d09f2243b897aae5641dd5b07712a50896a4262831c990a1314a288949427c4e4428b74054d1010652a4508cd4c42dc508992cc334b5058d5710e26c9d276404459590c531c5b8b515213a428489ea2722445048916e578404a91325fc7a95f25e4cc9f95d2c6514a393959459454889494cf294143594aa8c15bc9f885266294a3927594b1854b2a2cc4896d182634a695d0a95d5610a51572864ad652aa57855013a55a562648518e508274a11225449d98a175157315952aa5c440aa62a6554f508513a4ac57468aca2ca7a8ae8a52826646094210abc95504894662868aa2a28284af06386d10ab98adaba2567a833956b28ae9616945842cc559422458508f062a68a88915542ba478b319e4fc9789f11a6885287a8adac225e9596f15b5e5650b2ac22445398d5542824293a09d2147a9595b4639522ba18e509612e234459a8a10a142548678b7a561dcaa8a72ac4898a9c8428a92821756d45492f30a5642bd0127e5046149d294628ba8c52842ea9993f2864ac6298118eb689f9732b249d55484c9))
(br 103
(k 9 24 0x14a0471964eca299254cbe88093229496952192ac84583f9525583fa9a2ca59843aa216621c548c533422c9109f14e2cc5596a05711e5445a89d956ab85a8ce3d4731475bc25e58cb31362ac2ae598fe28a2acc930e4c49c84e88951c2d4324a922c58ca799613a16aa38752b22a4c508f1525381164e833952a394f11a5b85593b21a1cc4e457335330a0a1a5842999319626ca795304bc35ade245672ba554b08531dc9894501ac4d9253252f1220774bd392fe5545cd6128a046a1a648371223443284293a2d4668a9132a78514c92024e48702f10d59d5355c4bca0897922404a70a52dc55c929310994fc4884713e404ab2bc16ea084da72069504458a69391dc928b50eaa39633126145a89ca5a514379252bab28969455655715719c58d5f11a27c312a381a54715216c585395942b85493e5053b08d20227c5489a13924a234a09cf2a627ca7a8e11e1cc908ab2a4299922724945944b5bb4ed3f0691591923bb4e14f5040c953d57234b295313e29c404b72bc31229cae98d2f25bc80a7e20429c5955718753c4fa7627eaf8b764cc7)
(br 99
(k 8 29 0x2ba13e4ac2953b51c0fe29c518a52425bca198a23440a7e5346480d29f98a3088f069182504c791227e3144f85310e26c27c538c90c51fca50a523ca686f2842641326a98a23c5094d1592244d05b8b994e28c9da8e3b8508b18509311dc9594e60c314691250d29f92157c0a716e3f89f2bea3862a761844789c8de4e86a8b09423a4ac921182142468ab992bc8b98750c1a8e9692153c14e2be2f89d0fe1425bc770f62d41594f16e23c438a689b29e66a8e1cd511392e21d4cb15e2565b41569c839a7e23c5b8651fd2d594b08b695e574aa89f8875445057d15725a3b81a54153c51c7517360cd3896852a72304aea9a081069504ab89b09a54993302554a695129e184578cd2bab885299614a2aca6a1a0894e4d50cb564504578753245344aca5102324a7abe4841535cc9583f9aab7872b026949c8cd4c50115f2c25ccc28c527632ca78af2de5455b)
(k 9 29 0xb78ab2bc2946488510d1cccb8cd2ca2ad4d2862046a953404a3850c2742752f16a18c6693b51ca70a70ce558b0b0a4843145954d1124ecb39211ca5550d0991bc398af49c07f274668b5146538730de67c5790e28e2dd63051d611a2614ac92f15e93886a025c4b392b2762ae90953286494a2abe1572268094323c49d4f0a394711253a5e394aa8f51a2614b392149c3793b33e63caf8732a6504479010c28c932e564a0886ae63447aa5e2e6468811aa554a99432624ed6f28a2deb194f56c5bc214c918aa88669390534d5282594a72724bc728538cb27651c608e51a24e89c92f56d2714d25a514b8959112a7866a0229a3547a93b2725ecc90809412b2494a89392a6979450c92e6494a78a91662dc9393a4c4af10d24a4c421a9794516a2ac4bcd50d517ca7173344a387296e1a2196539121a2808938de28e608ce1312ee4045294f16a4e8cd1823981dc809592bc448d110228ca38cd06529c928d523c141354528ab142242a786aa1a938629ca2bc468c10a7324518731a24049f4cc282a38af2a623ca29511674053f))))
(br 137
(br 99
(k 9 32 0x504b29350de1fc5492d28a5c49f8a3af20862429f97d2c227ea08554c927e3a4b2a4e5c427e748c951c3249d9652de3a4b093a28e6589ba6a35515064a7e51cbd9612e24d46a8a39210e24d4a089928a4dca887f2741b49a9d29c83252128a4b49d8cb1475e54f12507f1322dca198328ea093714a4e4728d53144e448423d3f32e49c749471562545b8b50de5844fa2a2043254d0fe0af324408a1264528c51aa3a93103f84393b16e2accf8ce1aa3aa8e2b4f107f13f51cbb8284ad1a4458a551c228cb1473049693529a2bc8f0a53544fcab01fca508151d3f1824d4648d50bce38d38b795a3b8b718627e0bc5708f11c3785bc4399650cab87716e4d56713f2ce27e658732f66acc092d08e0bc578b727c11550c9090a0a52869f9425ec4b5cf1436ec178558de69cc09630529025bc2b8d50de658294969a729a3048a8569923553f55c278b70eecb84c8d528227cb9b0615a5bca09bf2e62e658d5704ca86968c989f6ac65da70d532c5bc8f28e2dcc1a9e2ba11529aa3aca504398af2f655c55c26c2f83a89b1425b95e0cc3b8d52a61cca388665c5585796f11e22c558de4fc4fa6e80869cab88b0fe304298b51862ac938c551c49cb70ce50c1f9c32ce1bc5796f2f61cd5b0ad12d2940ab64c96a0273d411514d43b847ade27e61c8a92d2720fcad8672bc468a08e94843028098f2ded38a296f32e14c579392426043b9532b62acc913f25a2d45598134e61c218af50c50cbd85b2c61dcc097339e69c5bace242326b899727a60ca198736e56cb3a764c422a4348f28214c4054326a57498864a421922a4af4dc192b295313e4c4e79412de69ca184351ccf)
(br 171
(k 8 32 0x1410988d66acaa90d26e2cc534c119a1a9535b719232aa082645b8cd11aa694116f3257332680a5e58cbf86585e45459ca1a4e0a897128a5bc618c96ac6b0d58d697aca15114d2725046899f2625ec90a022ca534a50305012729b8d115c5689d2dc64b0614149ca2880adedf89c93125a22c399932a650ca28b728225e5889d11e5fc1796324232cdf9831fc1214dd012ba5c4a2a9e57828264a4e1cca688f29e4382e6344d4a5e25e5898330e6fccf98f35e29a4796510d24e64880a9e5fc1795e58c4588756c594c532e1165049c9772be58d471393544053f)
(k 9 33 0x19a30465875167564a79312de53452ac632497812a3c49a95d1a2514afa2a5799713d5bcad84495f26a274b794d14a674ada420af3bd3905049093e8a8832725b864caf4c419614ab29891ca574aca7a484a78891d43052d1d21d25948a98a0bd8e52749a95d1122644589f4f4a10d50f1454f549c19615e554af97f4849888aab61327a9651ca3c456a4e27a5b8e90c1a4e5343b95b1aa5c4bf9732a659d390938c91826acb288b32e2046a95326e5dcb9a7abd88f1590af07f15657cb28d51793d464a7a9389c95f5fc2d88f08f3bc39ac609c9a2578c319a22c6a94f2e220c568e511e50855a5a0f12bc9a93126e574bb95f2e25cc778f54bc4b4c52765888a8909391aa2943bcc92b21352bc1e25789f2ee3549a8f52be45464857a429e9622cacba4e15eb388f0f14bc26e57a823a449cc54fc2c49b8b710e2ce4dc6594f09d1962188d1921fcb992d2deb19972ee315510314748775948a8c116e778f515d2725449788f2de16c27c74942589632764dd471390bd8b79432a22f89d3244847714a57498810ccb2865885b065962379a71514bc1dc994dc4e46705b1212ac16cb109f274a2a7e13a33611ab197b2de4bc569674dc9895209d4fc4fcc399253c5995d1524c48709a8a53a4589932de15c4c87716a4c47f14124258c599a73264bc9888311e6682de1f4ae951162b2a6e67c5957b36e272c08911525cc4fc6739e0c94dc9287f2babf97127a56caf94f2422c4e78270ee11caf3d415d3113721cdd8b9b4e64c5cd632764b47488f32e3985596e6782ce598c51625bca99520194ac9e2b39510771ccc389d1924c49e9352829794327657cdf90d29e74c479ab3060d12645089d33a19c588a099a2cc4787b14a32429abfade29a9783db1e17f594a88ad3761cc1ac2d98b30e254558ae69d3f1824ed37021a33a5e58d67156274d58fe12d4bd5b06ac39a6e6790e578b9a8e5dd01)))
(br 116
(k 6 26 0x3244ec9a9861f49398e1714ecb293312a18e9f8aba8e1f44498e594809322a449cc513b3055909e94331ccf09da4e588679228a8619964b4508aba6e534a794125e4c4528ef)
(br 134
(k 9 33 0xcf26e26e1629584fac65ec968ef62433d7125e56c728a712257896a8e15e3456112f146988c513713229a2ca504969712a22d4618cb625470cf4c44e8a11aa314c7027d312bca291514a998a3831d474c5270cf14a282a78d2294cf0cf2c4ae8cb2bcaf84ca2a14d4ecc10c239431c9d0ce0c12bc4c9152f6458a70fe12a31ca325ac48ccada1e433c528d525a1e25ba6217531d470c49312652f12206131cc30af33499a0215328e4bd310305312668095e28a9691518a18a6188519624a2de98ac20994c5510a8a9a132988c33444dc978ef4d4304b09651a24d5270c326e2664d5311a4544b291218a2c4d50f11863bca29331623144c4c10b73442bc68883262678cb5057909d89da9e5cc998811de49c894842ae4b45889b25e334f10a3aae1629693b2b65cc97a6214690831cf1544404891213343a94d26a2343c9312a25744d4f116f2c42546b0cd56c978b3196394b194516a555371862449395e15126a56caa9452e249caf0e621c469631226885fcb187711e32c9692f27c2ea334398b314e4ec4c49526a584ca9850aa19432a22d4f30e5ecd49632c2614b2899294aa885099344345512bc65a022023384c90129a23547106678939214541868a93116e354679de1de404c556450410e29cb195d0714dcaf0ce2763b8a793a51423c5154f31ccf14615731c35227c8930a2c43895e4ac48a2a28a50831eda94e4dca193b29e5752704895ebc84ecc088f1223353325e50cb9867a8221cbc9de1414cc93ac230c29eab9672ee21cc397b15629c4589118649c518e528a58c9b8ef56455d470a331431c1d45592f3346093b29a22c2aaa78cd1621d453c58aba1a4908c533c2bca114f4d43089da2a51c18e5794630c99a020af49ca390130a6581322c4a186750413d2f22a578264cf13e2cc65867156808a310e24493947344c9)
(br 188
(k 8 35 0xb893f2be4d4b389c9663049b9812ee654a89612028a97d0a95944d8a116a314528b729e20229e9a9651ea1ea9f93316a678c31334bc22a284bd8e52aa4f47b889272325352ca5147898e0998cb27e28cc0a02908588ab9824fc658d11864949e95e224548851325947a945192ac9471353bc5152701ea788af18e4c8b884fcf73d459d273241ee7aa721a2514690678a32642c8ad0aa1a4488cb18e2887aa86192ac8638a72e22dc18ea29e2192678b29ee5cc9c9520af49cbd9713044dc325274d4594b89de24e32d210991825c4689864051514253c988b114aa08579314b46a94d)
(br 204
(k 9 38 0x78a4e3bc9c8f718a51c4f4929324dc6384dc7a92114631c4e8774e4618aca4e574a38cb3241d444858a6a4ac4e93926e3dca38c718ab087b9021ea3c4a90aa89f28e30d393442b6146688b119629cb08c716e9c8ef24a51cac95d10230d651272fa584789651524281c44492126e6489d1021dca382accd1122744094719e1dcd11593c442aa21212bcb9947302594789820cf102648c512a1a4be8f524e234549612b230545027d4f0af33c7b9924546197d26205453726a554a197b2bc33c8b157674a98812c6060a6e578c52a663857a7e30c518f715690890899aae58cb09475cc5cd3d5644c46698f10a4dc9fa72262658b895226e3dcbb95d2a22043b93510ab2899404055344608c72e23dc6788110a3c4c88c70aa67c4e9452fe674aaa4e5942fece9256a4b88caa7e33ccb858c3d88711e579a21592bc7710218e183344af19e4299227e41854caa94327e59c3e8771367bae60a199a648d12c21dc42a72067cc92bcf71431ee5593f0a19923586899e2542ce5993a29c19e649620a3162649962725b858a4226e49cf13d42bc609712e64e4669de16e32d470c10c7324688b130c4fc7ba028a94f262294509575041a249cc3354a692d)
(br 138
(br 119
(k 5 10 0x27213934444858d3924e194cd1412a41865cd2127eac85930c6892b26e186c4943125504f12bc2bd45)
(br 123
(k 9 26 0x59426c648418449a221c90851943325410cd34e62c6788f1aa2424dab20b5345510c9152314538a316e27c4e9210b69c82987716e50c518b88c12722dc3c8569525f44589126a28c8f1aa2144fc9d0b657d014ec2246686783a99a9b8625413044e56d0d108f16e5893a162908678b52be544669434d44056109915259466a4e202182a08b316a2b4a193527227667ab22722c55310131c26ac495d2c2565451350bab122025cca18cf5045d49d2aa9d8a0aca3029c880a82274369352ce4e4aa8a930a28c504b113e9d9652ac1569c9ad342654ae9555b4272ad95d25659c55ae22deac8a092b514272b7977182594a195754c604288559455bcb6901145564a199b13515ca996754429c2152115a282a1846b0a0e2a899b1521446090131c2b4505371415c458856aa615c2e2b791e2ac2be9ca6a514cd324af0b11021a43a8a28224388a250c264252bcae8b108f3345bc810a3122558a99652a427ab897b2ce4fc538b32862c4ae98534e51440ab26489595a2824e84096e5f43452116a584f5)
(k 9 29 0x1927a864a76344a38ab9252fa4d4b29472da5849e9435142bcac9e227680a7e059d57286554baa76a09510f23529a96113b5b42bd4515328a9c8a08953165153f0325390af335412c2484f504e4af1964fca90ea2045b4dc3d4668f12021dc7f06094513a5eca38d55049c8cd13f13f2e255d3913f10aa28618ee2ce4aca997730e5ec9f9511aa4f4ba9ad30a6549aa6e27e9089b9655b4c914715926a4dda93c455d0131c2bc3246893d2ce4e49090125619e9b86890a15ebb9974fc101334ac992b685792215e3c4c30ee1013565445fcb6a424fcb892b272ab9593762aec99a709b98e19ccb0aaa7e3046890123c6a8539869d89c9ea182324a304eca98c32bc47a7e2e64d98317f59c3b8a32ee3d45393e034a426389113e4fcbfa6e1fca997113732c4ed01324be863aca3d478961063a7a3344f9673364e49f9570fe5fcb08f52a65c54113d5646a89e986b7866af62761965fc7a823956156669452e649455c9d13f3c4af95e1fc3b8788ce19ab088f58c2b2ab8a31623449b9630d12029da8ec484d47a8b10a306886895aa09350f2614555510d14ac3a880941484af1ea9d8d54dc9987f080ab2618a2a7210215e588cf0fe264639212e24d4ac99a5b815b4f4b189b857ab6b79976242f99f10257c9f97f13a27a4f933286156aa99213b18265c4a96f0d6314408a91629b9590574c9624a189d28e9e89f8cb0ab2de5786315d6e55550410e9b8c703499d4eca1a82514a38d4aaa089504ab13d57c67479040a42ac97d29c51c7a93d2b61e42a56515a5b8a295b27657cc28c095f4f4aca6a16231c61881054956a08851ea21d6118f2ae4ec3497b10a2c45b8f512a4c83b93f10a6a86593b2be634408c324226a2c29eab2196564418870fe2445395213e1d4d518e1eaa39e22b62da275370be1bc9f9432aa1921126255527a50d410a95842248128e15e788d534527)))
(k 8 34 0xa712f03a9a254537033c750c12346686789f295372a250cbb8a710a53455c78a5e2aebdab204fa6e4b43397b28629cb795510a1a49799e5489d9591ca9c8558aca6e9f95e12f19a5794609b9751e2304728a318a674b993b1965bab24d49f9314cc1a26782bd371ca2aa33d310c1244a989d2c4276ac8d153440885142314314a525a0af25e0fcb69532722044299e314a93dc53433d4f018322454a6eaba9e9a93f1355ccce83db1e19a6592d31c19a53d5730c26a9bb125549e9932da2044799e4ac3f94337e6b43d8b12ee3044e8a70af15923c1a49d10a614a68bb91a2c4678c51827b84d4f7674042a76c495e1fd8f15b13b4dc558811621ec3f8a728c56c4dd3b284275730a34cc156528af18e5cc9b89daae2853f04695e15e1ecc71465dc50933334a985b4af29e978a698632cc9))))))))))
(br 157
(br 138
(br 100
(br 144
(br 123
(k 8 26 0x15a2b63b8c11961462f847814d0d11ea183bae611e4e8c71572acd396b14332cb19ab06f07727c3c8c10ea0ea4688f0552c42c56d04fae6ac85888d57423cad28c23c568c116229c932bc868664796b196578772be4fc6782d93e2b4248a71532ac54ca90868b6b98810568b64e9ab32626eb18c71a42b432c2bd8124c158a08864346084f85d0c2156628790ce17c6081dc9f2bc9f84399629c3a8ad28c28c2086931c60427caf1522b4348c10921ad6335c5043b8d1256434448a09462745043494e234608ad16254c830a31560de93823d6f30a4ac438c71a24dca911a2c46300d4a983f0ba3045505511a5189315226a56886ab223c23ca99635b4af1224fc0ee5793e1632b22a4a98bb896054435010ea13a58854da70bc958b9ad657854982244678a99164fc5ac9f0ce19654c1f92b10231cab9590ce33c5489f1222b4ab12620c6909164c73)
(k 9 29 0xad16613e4fc15a44a2627e5242f8c11563a95f19e638912744386911e26cbb95d182214678a90f205422ccb15a1123a881a6a2264893f2b24ccdf95e11316f1134dc4e5032e6348631064fc29c5797309f44cc718ac493315711e26aa19130c64ccb893f5dc30250c5488b19a5649fa6a23c4095a0c49125655708923c569430ce5246589f19a55815a49a6e518b784f55762c174ca99d24a525a91a927c31ad4afe5642864dafa06f2bd97103116678bea7e27aaf8a4ae62b54135c3122045194918eae9592722b62061366b8930ee3143689d4dcac8d12e62054119e2cd0d05cca7302638678c12a255d131661c311320624d8116658c33d8711e0e6298a91821e5370ad32cb99332bcac8a19224682de234ad0ee1ccc715e43418c65946618146578ad224249351962cc28c538c115a558730c20af0de1cc43a824d4468a92da2b49d0ab306868578ea15e21c9f8850ea26cdf94b2be638538a35dc2deb18b198310632caf8b3234a18d156c32cc50ad0ad29c598638ba21a3384e99621a6b8c50e6618518ad1522ac6285393a4f89e892afa99a4e15615b11d370b2314898c30d62445483986e2cc418ad27e29c608931021372b657caf27e4e89393e11647901206588808548cf2e22c455891106478b31863042bccb2b260c29845a8631a818932de4cd53))
(br 147
(k 8 25 0x1811ea30c408569371046394313e18a388ae95e18e2bcb799322459cb797f086c185499a28a4e82bd6f3445bcbea66a08328810e61911023147ba821565487320eb38c31aa18a2bc5493e43c2aaa0a7e15e6886893a4881aa5bc9e86928aae89d2b25fc2ca8256ca39c13049a92b21a0ee26c2442754109130463956234668435893049985119a2748910e3127b92b2862149a8912bc2ba5789d344504a9063abe3dc658b1a7e2349a90f1846182bd6320e64c6594710d2823544f87918e204c309b50c2bd3308162ca708128259830d4115262a920cb13a264c12fa1225586d26a43429c810e2156688b32d22b4750431ee286aa8b3186494999472b629c8792b21a4d4b1)
(br 146
(k 7 22 0xbb89f2d656cc488919669cb29071534e4ac96917f55c41d0d32a5f42bc678ad104b98c71ea9f8c8abe2142ac711456d45f5070b8a8a5a47a8c12042a460ab215241c628b315e305531120baa489c85798d35d0d286a08869392b2a383d5072c431c9f9d22ce35c8386ba0619a639a128a3d4c39852ba52d37)
(br 149
(k 8 27 0xa34dcc389d0d705787308524c66b02314f71062cca98c318141c6a9650c6a48b7afe1eea3967083946af81a211451126578a918131c248632d21c4628c31492cc568b143c1866b8a718e5f4248af2ce15283a7e26a3454309d55c578ab2da50c2bd0d126314418a33dc54cf50d15142c49d10e2cc4d8c32fe57c24c358c1a0e1572bc519873dcb7a1e1ee9f87b8af29c13abe84f9561c4869ae1223dc3a8690d620c598b10ee26c3995721e6a83883894310a2744497d1aa624539ee2ce9f98e9c85789f98e2c4b389120e60c5253728651c619d209d15a15e868b10e2314419ee204558d52a621e0af28c89166314539534dc2b4bb83f0be3145386f10624c5995313e3b95f0af4fc5bc9b18651d01)
(k 9 28 0x2aa6b913504a39750bfa8a23c2829f89f28c5987313f70d4921a1dcda93d16234411a6b94b2be654ae93d0869af18a5fd495dc1dcd1162564daa1e0af28aa48ad1a21dc899672aa4f4da90d16255851d0f3a419ea0afa2cad3851d0f21a9c81820a9096404af6a46695910221a4593915a6b873505570539ae096548ab2722cc588d12821ccd510154c6442e641d851661d4568c31266886b90756c51448a8610f645690c89223445cd0f19e2cc610679071ae56d391512445114521e41ca927a0c341ca588b21e3dc3443dc1acd127c229511ae1d4469731865784dd0f2cc344a952415444875654362a48d121e2a49f8ad1a415e41c2bcf7244354a95642a2488558d2122618ad1122bccd0ac8669124346aa724f4879372c4162564b2a7233aa993727a3882a8619531aa2b46122659ca186927a1045495931c514558578690612b4c73a42b42aca30d727aa295121a614e69c537a6d49e9c132a274bb9c93720d2c4a6e3021e4999675244dc155456c45595e16228d471672b69f828a57a1e50c5895314e21aabab228643c498b110629c5185887e35e50cb294b2a20a49e9376fc43c518de146459470af57c2249f19e3024c8c495a54c9f9ee1965c4a295280a6a13f504f5)))))
(br 106
(k 8 32 0x26c3452b12e28c699451564e4ac9332820c109d1061c49b8d111e7b8a9244b49392ae16a564ab9372d24e4689621264d81364795f21e7b8d221a312a49592ba808479a622643a622264dc5a996202628b30971462a49593321e5b8282518b12b27b90f49c09b3dd3129c093404ab82d98240c990f21dc1e48f0d22d41e4b71314fca49412726186883996a2c50707b90f4c41d5132063144492731ca92661a42a8653023143b8751121f4a28a31334044282c898952ac879101244274a70a931c6588098614693898a6e544b4899a722be1c5350892ac5a92b35c49c4ac9398e26c4993312214616e2d43049893716e2d4a309d5a49f08b1a45141e49f16a274a90c726a4789389b564ab9ae24e31cac863959524808d11662c53f0b50689862cc992ba4dc2cd691522024489fa2616e2ccc0a662c46052743cf1)
(br 88
(br 172
(k 8 22 0x15a349032fa2bcb596728e4b87733c4f85490d26a54cae9212e24049f88f2265cc569e212e868ee678d33229897f15a3047493f1121e29998517354c4c55b07755456d2743c51cf513d13649ca70f516a334c888f202224518cb1d23c4609560b7ada809252a6204568a9aae50c33cf521e51c9f8cd2aa2de27c4b8b715316e678b98409735c454848a4243cae91e07714caf05f4ab304678a316e4d9431630cf32c66a1a34d312ca59c40498a6a30a555273dc49507)
(k 9 31 0x2025bc9e880a1a62c698e91e2b88678cb189334618c4a265fd6f30a15e2a4d12e64acaa89593d3c4b2878aba16ea9ae22565d4c39532fa604aea1a2ae4c4ad9550af23d3943c2a621a5b9132e64f4ad8cf12e878811e250cbb8ab11ea88c2a4a59c054aa614c518cb15655d312b6495712ce19e808679e23d4449512569f84b901266a085490d29c4e498a4224a2e6ad857a863443a8ad12243ca38992ce3343452b2aa0d11ea5b4adae2a8895a022d20752742bc5bc9b23d711024342bd3934e2c6ab8ad189136608549560d28085189b2dc434b514e50c27eb887520243ccb0f51f432c9103e8d24845a8990532a4868b7a7250ccf09d34c4e426d6f0fa136674a908e29c569970b1aa67a93f25650ccd4c45449c901594f716331a1368090311a5945044c95a0c12022b5411640d3505015f44c4ae94b554a88484b72264487b9221e43a94721e0a65545395d24a2a460a5624a74a6e1ea3a447a0e16958c65d213163146197d1413c4504c115527e57ca196f26629cc295b5fca392b21a43c74a4e1371f41f4b88518af6050107d5a411326e688fa5a5510cb0cf43c9f9e220211e3c45196e4fc5a4809030e28797113a2cc558cf154404c30b8b02544344412424fcada721324849118515b4e4cd05499e57cab92b1662fa3dca389b12230c9d0c31645b87915b54c6a4548a719624c5a4af2be56ca183493e44c26c9115a405374c40912bccf27e44c9990314630ce905947d1396058929657cb395b32a30c66866a62272c290128624478a1a18b484688c321a3c52707141d35))
(br 154
(br 90
(k 7 27 0x27e3c42787724e5449b96319634c5790706935c24d0f1ee6044e8a709933c3a52119a0d70e22cc459071ee4dc678ea54c538cd13a544910af3444dc7903ab12244669593223448798122412615e43cd10b21e44c8ea11443cc314e31c244e903a98e2bc9989313a3dc878d11ae4f83a99e16e86a92242344668d721e9c8a9)
(k 9 30 0xf71122acac9323a43989314e2440e6898970458714045583455316e5f4ac9132860de7053707313e5c487a6212a9c84dc9f4043dc4591a4c8a9a425799e1126b8b88579561e4389512625242ac569ee49c749070e94dc4c48f21e1ae5189532c19ea88f72b66c44994720249c45971272868678f728e4fc308710f728e55c9fa6234c488a715719e5990724e1453024c4cb0c22cc9389b0e2264488d32349d0d70a916626c64c478832ae24486943264a58770a24cc4fcab33c2bc8925651c51815ec49672e25a4cf27a50cad93315651c519a21461526b96e242938679a67882dc878ad24e26c3e9122ac9893f1662547489c99e2445713d0be91a5148689b2b22545695326e808790e213a32ca189b2b224cf104e899404d32d20f22bc549a23a4690af0d127a5cc4b94906885450d40499274275690ae87849ab229c6b92120e3a4c309093d2a44482a5211ee59cc093d2925789b2a249c6192b21e19e788d731c2bc344892e24c4568cb1462442b8b315624c538c719e30cac99a15210e09627c9f9a23dcaf12e28c349070c20d224ccd24e16e448a70d140443c9b98510651c9c90116e4ac3b89b11241c938f71465448d0578d133c2b8a724e2244b8911d24a854a422026b84c9a619e43c7b8f11162dc194af0e21e42a48912a1dc8395132c19e7892131c344c3174186808831ae0c3274a31965a45384e95621e5987111207d07d2542bc678c316e4ca9250cb893d2ba6442443e9e2434be9950b89ee51c878c327e9885247d224274512021322ca58c1593d2ce5793252c9f99e34ca39271ee15e6188920e0991f4b70f113143571069132b48510f2c49a2484638e91692023a426cc710e2a66187491235c6695a0913445990f16e2b43490d1511ee808c74e43a430d0156475))
(k 9 40 0x5bc6b13e2bcb393f2fe554b28c315a3145390719e05d4fcac86912520e0ab2de514599031164d88913a4f85907b93e6384fa2624224cbf95e2aa3dd570891262742195f0f71a53118e1f4ce913286554a912113aa489fb1659c8396517d4942e94521a2dc579ae262569821eeb48409a908915a44cc0849a925143e8cd20e1124f4d49ae60866ad29b82de54d4921a1944a8b8a42334f71ea29c568c31663142cccf11241c9109f92521a59c6194935c9b854a4234cb4826caf26427427c991065645194b2dc494890929122b4c73c5410ac9ae15922467aae434629490d74845389908b2dca99474cc4c440c5aa8e2b4839d2262262678c720e3dc618cd2ca2250f056a829c827ccf166334618a318232c2e82dc990b72bc659553dc9984c95a224909072726882b2628cd1962bc598c312a5544c85bc5bcd728667cc7844afe57c50c7d06f334488d230c264a31962cc2862653718e3c4a28b3186579822de26e7b93f15e32c618b315268828cc10c135c304ab1661023c4a90815a430cd10c71ae5793a0b7ab212a54869286449691325685194ea09471813a487a4e09f1e22aca98e90c71cc3ea622444d96314e2e27b87116659c998d30f7334868cf20e4e4435271ea3a84d9451e24343896710e44c598c506786348d5c42e9552fa26c26549102514dc95219e5995114934c33d590b35a44c49d11219615e989510b25649b854a925a4d70af4e4688c55043dd4718615a879212ca8092b)))))
(br 137
(br 103
(br 100
(k 7 27 0x35caf28a204588d12ea67cc982a46b9452bcac909494869770d709face60466a122ce9ca6660c35d510af28235d0127a0e64344bd091a25dc749512c250caf93d11eb7840c5988359c92b0e1d29a92103717740d4f09d19a2a49e9591d240484a1e1667785294531e59c87a6e1d2a38569371524387496d2d650c9a98321a2a29b8c3a7a51460d09171594595670b0aca4e4a994f2b2534a8967504a3857a0643cc7)
(k 9 30 0x6393a2ce266408668872bc5b8d70564974fc9e897a66c9897a0631ca79375042350d09789fa12a0a722063a52d131174254750534cb4cc968b715e4c4d10a93144fc2a4975049c96927a16925d6f166978ef2ee12f11ea0a6621c6b98728e1365b82dc9d43c404d326e2aa5d53102143a98726659cc78b312a5789690e2dc4093728e688398a93a47a9091093144dc809a6ac8a88aca62638a68c7334990c72824fd2515b15a3449e95f2064cc5b9391ae61cb79370ea4052110d1914bc969312d42ca878ef29e51c9292116728a9f88f08d4cc15e4c8879524fcb30a91474cccb1371a62b8a2a06262484c70b321e4849d19a2d427243cd11a64841cce9206334754d42dc43c4883390f2748688116a20c558b327226c4785a89b11e334558af1dc2bc5709921c5c5871332dc43c5ba8e2c2122a29a6122504a995d1414bc90912849352064dc5843145ba7e5c4a19612bc2c9852a62044790d5945950335e28ac197d0995644889f9450f22449c99a0891662448188f2a65dc5b8c54bc40a9a206a79471954c443d3710f27e224aca6a12e4dd214042dc9a88f2a653c4092513e5bc9093121e2424c48710f1774cc488ef1dc5fd3713151c5bc9890f242809d22e22829094d2ce43c9893515a4dcc729443ca9880a6a57cc9887aba25ac390d0af3445fd6d27253c92839a4223c25ebba66074a72404c69554bc25d4f2d650c9a92559c7794716d0a925c1a24b95e57c8798311e51d0310f12e2d4548b31021dc479871065b859d2f1523354117121a4e45b90f1214d426a9b8b74c4b393324a1314dd2f03492e7782748351cd30971014bc5a9671a23d423d2d26a4949990f097a82578c3a422b22a45796713a4885309734c748cb4fcb1))
(br 128
(k 9 32 0x274b10fa2344284ca9a30c5288f2fe32c4592e63caf8c4860866ab60b9982a693959c55d5907324c28a609591672ac4b50d65c295870752cc4e89c8f109d1e25cc5088f25c5898613925ab38c140c40c3058521a9b8358c32dc3044f55914a4e5330952ca5149b9c5122688ab80e6abae23350d1d2624b495127a64a5e5788499a1ac9f9d337e4e42aaabab62065589112e15e588b30648b12bcd106896e9985b93e16e61a5e25e988a2a5a22c658c550443857a4225e15e2a4b72be5bc2dcab1961326085d30e18232c194c54fc4fc690995944fc75057932ac8c30cd159265031412b24f496a6e5a40cd4cc9684f96e4c42dd592bc4b89992d0af4bcab12f0be62857a6e2ae818ab9865284f9590912bd2103298a4bc9b8b72044cc4f43350d18911e9095e2a65048699627e6289098240c619926b86142bc81ae2324bb849a6e6b42bd872ce27c2e286a669788b10e574b09532de4fc90a9e1162dcd510328a5949c8d526e9a84fcc390319a459892ee16cdb99f2de2664b89998230c2dd572ca2b45893d0ce53d4712134c3345350d135274398812e24f4434f11352a44d5771d213e4f44348d27e8489a99228ea28284b70b7274d505b91a2a4648d535c5ccb48d52d635eb897d13a2d2a68b8957424bf8acab615e5a56d1522a6c493f14d54455cb49732c4aa8e915710d2dc2753f0b735481a722e256c9e98713e5ccc91332de5449f97d5dd2f10e0c320454c8f16914a4e9a915e2e25a5611872729a84c8a54344d44396b2aa56c6195329a544c086951426426571152848658a69a674a5a2b2206b48b72d6394868b791a6045a5452c216e548629d2324be8d50d34d4a395d4dc34c608cd1322a426c9514d1ca5c4b4ae60b13955d0a919a328b8aaa2e29e93f13d2d2424b995d27e6a86a93f4d42c4ad4c50f)
(br 98
(k 7 16 0x11253d3f0935544fa5a5bc27aa0a664944f5471aa778e510915b3549ea1e4dc2b22acc3a12354504b714131ca395124a9c84cc5293e908284549335049c90f35c1a6908779d22acb11512061523bcb794f1622cc4d92f4cc4bd0f0ef1ccc9)
(k 9 33 0x84860d09196a68c924a1929c866a624d44f55719750432cd52422de43c50497945242578cb12e394304f11394c42a29c9210ee51c87857142204484ab12e4c47899a19643cd535c196479d234410d2bc9f8ad2a22446681f08613c27d411166486ba8a484408732623a46a8f1166284978b50ae1dc688978af0ce4b9de2e254c54d2126e25eb28f10579ae57cad931132424d589f2aa5c4a792f504505030849963c44bc6596e2a4908aa98234434d4113f28a5f4b386f25e5bc7790f15e2d4a69ae12f0e49906e1d42288d37e69c3486f31e0c44f93f3a260caf152304a798719622c1512bc56a724f4779032426b90f06591643d773253313924235c9b9652a630cb492d18e4c5350459410f13bc398b54cc818570ee21c9b860a6234c43d6918e54c9a8879a24fc849aa1aa0f12dc354c11d2272648528b625c56868a6a34c55a66494294648b52de55cb49ae26a61864a0631c9ba8e4e84b86895e2a4b48911d23946a8196749574e50f2ee0ab8d33c44e96d1ca2a52f4f425c7893e1e221e9e982102171584b716a54c4f5032be4fc2c29eaae32e5585b9aa988c9057953122575511aa5dc999031390b72fa988c91314f4a98d50c12ee78a1e26240c2d9771aa5bc4bada3b857ace0988e9304aaaa25845496510f2aa968cd1653446a9852ce3253704f49995e3547a9314bd41064a662a298a1a12e15d03d6250f5449c96719256c9fa6a02548f4c44e8e919634cc78b730a574b29350a93545ac65a6e12286a1e16e25c7493f26a9c8c91563c5471334949081522dc499215dc4f46aaae3025bd471353a451d3915928e9fa62324b28a3a4a59c1645689f132344478f128e2746a86a9472a416eaca1e13155c3b967182204789a63a464a6604d93a4b8ab2a616c868b71aa3252f3bcb1))))
(br 135
(br 150
(k 9 31 0x26a202628a6ae24c8848ba18ab48691392b42d4b890327249c6b8cb186ac823d0113a31c748812a44d4849425845c480a6226e5146588498912b21256d7104ca12868c70a918e75d610f21021dc4290316a1d46b8d321c40539043a022bc7b8cb24c2a4b30a94dc2a5330b3206409353022c232a02102c48490ae41c8693716a4e4638d333c19ead90721a4f4958c71466c46193a26e28ab893527e26ea9973322152a784ca5634c204c4b0231c9c89d5a565071564288b08598cf424910cb0911862dd61302212a792b26e212b499118a09154d3918e5654d0314d30a2244b49890b284942171425312944c4275013042b27b8cb14234c518c116a4044f4a9101274488610ae30c988692c249c849a22aa4e42ea64c6095534a2a55913f40c1d49c8bab1234cc19333aa4f4295a511e5344f4810aa2724a857952554564e55c45c52b1715a419eaca6e988255394d42b29caca19e2a4152658cf2944ad811712bc2950315513c40d4d1a61ca4c8b8a6203492e51c47ad234c579861869a8989222c21a61cd5328e4c5390a513286a0249c2045b8a995e4dc12a5799e51c40d310af49c2548f1967496213e32cca94f29a5644784f8389ee21c3089513a23ca39522dc2dc8105b8488ee588d30e621d310c531c10e244aa94f12628c409314244c4d311e4c838966183424628790d234c152849222124ca66095424c116909d3053d14209f13a7b8910e6264b48b12722ccd1159544264629864d49384e8a935cd5)
(br 149
(br 123
(k 9 31 0x1533245789d2da58428d4f0d155ca8a7258c4189caaa34c6249c9362a248833460caf4e4418972c634c4d8b71aa20486a8a468cd2fa124d586518e1844489d3926844a88312e34c4889b18a5bcc688116a2dd490a28a928c3893f2ae58ca99511512bc409ae2a22c54d0c9152204489572de25cca8d3136314b28b516e5346a8a519a9e86698206b9aa4c8a90f221c5793515a2942a44c85a9221aa529623349c94918e9883990d2924f4978793241cc990991244f5510ae25c4e8a91375a42c69a9a25789b064a1a5886310621a5b89aa7209909d4e4a51366289c8b754c2c49113d30426c9a9a61829886496329e1451dc4085f29e21c9a93d09a224508850fa2dca30b754c499572a2574688d31826aa0220e2ca22446a8a2a65941c55d0c6648930a158c408214b795d35e6a96e2ba2a53f0c955c32462a7a16e6354f04c9aa69850aa2272688a8aaa1512dd3115d1925a49f94f21a5549899a2aa544448c51a2334b505bcd5514aa98252509)
(k 9 21 0x2622a2ae8d515258858aae54c41ce91536842c4b4a9a0d2528788d12253d0d55f42756529251407324c2c56f306224569511a23553d32e2ccc90a314a54caa95112e848544648cd24e1a4c0881514a688494d2944f4c08e92aa5a440952192508324a10c95444c94d0e23a53914d12630c5a8529022cc5b89718e6341f5092a2a481229e9d225c6a8a115c3a4a89622126098a1a229a988a5061424aa8c928a8684c46a9626e4a489e891344264790930fa3a8588cd224524c92ca4e463a6a2d24b93f2c6514b2aee314848c4a1a61c9c83144e94a438bb8d34d430c84aae043a7225c990972346685186689d1e24985f30e528ab9623069b8499a62ae5983290d304af0ab9261e4429451450a365cc69632ba624699514249c98709f21c9b86b35409d10c26e5199324cb593525e55c548498e6579920973548484b94a1bc514a98d32c6b28850975449c94930e4dc64ade18a262b79390973345686294a1469b96b30e1aa4f84f8ae58c27cd326a126648871dc274354b8a7a21227a6a8ae53c425310b795d2c255d092cabe8a29651e45150d061a7ad585bd09262a88a90b13a41461e4429895bc868d110e26c668a915e6853910926ea485153913916c698e9292a68c189c9aa9a8990668b63565786a90618c6b2dd01))
(br 151
(br 134
(k 8 23 0x26632412eb98d706518a609bb16e34c15e334c13dc83a9255c2bc4e8d30534f72ae2cca531234c4b98a2dc618b54e4424609aa192ac84e96235e2726499e554354b695534441d370d30931a62844a9ee3946a94909930433d094c4294579972ea4e4ab9312aa56c488d116230c609e24c8c312a3944289719a2dc0c4ac94a304c495509914d0c10deade3b861b0e5543dd4b165515735b4ac88d524264655594c43245b545182555851572246150904dada3c4508c54e429aab8aba7230c999621321dc2848d1392c4910b694a304849371864c4299aa1455c433c30ca315e56c3253352426c9117155c55c72ab218a9c867a62109294d504cada4e4d79572b24c46a96e3289c93734501)
(k 9 25 0xa98788a5525011520d7244c90912c4ab8d31571e2404e916f2b4e69511536ec14aa4b52316ac8c58a6adeb686a8cd3442666498d1d234469501316594a8afa2b21626a8ac9e2524aeaaa2e226625d652de2024e95729a355450b119214abea0e0d35c44e824c749425bc698325450d731ab798f35eb886199162c1662a4d798d5c4e488956433db15249b8710394c9524939952b2334aa89516a25c818c53042dc5a5372ae41c9396213213a6484d96225c61937544162ac85c4b11422bcba889264748b493a162548b2a927887b8b107513a648cd3443c46b9aa2b20920bcc92aa56c3245256d32ab78a29ca1ee4885c4609929985496d274304528cf19230c57a9a3c4589af0c916e28a609d22de9b8648b6ab2a88564c31e20cab48b11226a8b28b49caab8588971ca2ae618ad15e81a029e84a901149554328a496a18b3dca514d5442c4d10d12e2678ad02c4d31d29baba4fc14a808b51a2554f104eae2534a89a32aa2de81a7a29a728ac8609ee2c4788a91a24e4a8880a7e6aa6214d2645288f2ea312b29a932eb784caa249cbb95d0a562cb48d118a9e93f20e5f42d4c29751ca28c579c50e61824e8939862a65b8a9b160cf244a513333462833ca5182749511a21ee69a9213a55d310c116e30c598892b216aa68c52ca4cca990730a6a833c24549294564c32a2344608c513a5346aa8a0678c555c4ea7a28c9994d2ee394a89af20e4fcbe9711af4e46a99d13d404bf92732509))
(k 7 23 0x2721090c11e2a48a54f4588a6a724e884b2a28e6b57d1822a49eb5e848b12d24e8b6a722b4839972aa354c195736eb289c93d5641aa84b0a09eade4dc438af0faa69091e231c4dd592fa74872aba1392ca6b45b89732e4dc584c8a7ab78a92aa6143e99518e0a5292b2a123546098a0c3324524c52fa6146a9591e2292564c2982a28162b08c36a49c94518e1aa8697f15a41c9b9850d6a7aac8a3a929a81f5491e2424ae959159434d1))))
(br 134
(br 144
(k 9 27 0x34c60501394619392ba14292860b0a33c68850ae2468cd069912628a0ab22d40ea12d4bc659ee40509065a12334638c52c24dc778d756c405891093123c8698a098a31c6ba721a431461862a9250481081a02678778449390f21d44e8b533cb88cd1866a4349253c41023726286292230c5982ae3bb2a5787d09142501096a12ad86b90310628cae9391de2446294b24e34c7b8ab18e4483a96a1ae32c5a8b31a631c9385f26e72925564a505294158c0b2a892709b95e6782789b1a625c578e53dc13e2bc938cb3dcbf8c3166334ab84db0692ab20cd16e34c314f70d315e678d1091146448578e232ca5ab28085a8e52de25c938c54ac998ac89789d12f2e21a4c48629856d5872c225ebe94b12b57c488478cf184115590cf504a515d1d45bc9795b2b25a8629de17d55ca098d2669287b9ca18a33492a4e9c962049a5e5793729e204628a112239477840ccf11627c7796223ca58a30294af272524a689f1466b829c28c91294668b893a4243aa5e15e2daa698113e654af9712c253d750a714a27492a4e3a2778a68a532a53ca98b894662862a820ce29249cb994f2bce54cc6385188d162154678831162742bcab18aba83490e1623e828d2724428d932723a8628af35cd28628ce0ab35d850af31c24e4bc2d94629c2485d11a2842822e95e54c4784698e1a43144f9530d2284478a70912bda515d08914260c3f1de5894a13a3145194132c224318730ca2ac3b83998936a24c1e9460ee28c83139284584491611f42de4e996075294468a113a3588118a18a339ca7b88188b2ae53c5895919e1572bc4795929253c6187558518a978a4a0625e6794b29430a578f7142204da875296275372ba8087789d127126204f72063348095d304c9)
(br 146
(k 8 35 0xcf2662cc3c8c318a2bc51c6284cccf0a129c618c528a142c49553245a82cab899251c9914b22450cb1a92848b8ab219e1095c53318a28481095aca2858114724e52d351620b199233caba0e25c5a9872b634c6b46198e13e938b715e4cc564d70af16230cc495916a49c4b8d33bcc0a720ef2c499a622ae49c26a35c5f4ef4e53326e4bc069524cf32e654b09571422c4c0aca4c4959e22e260830897a065149c8e53024b4698f12922846094b5042946689b32e614c3967352b88490afa6251c790c127c4e49920e588ac849684ca89cafa20458ca117d624bb92f1ca524305412aa314439651ae4ac448ac8a12564bc44a124d4f7)
(br 147
(k 8 30 0x1621967b98d28657c122578b31892ee448b132e4ac6899230c19cc512f16f2924b45393e3bcd532a0c927c56d5f2fe4bcb78ef29230ccbab230240862aca2fea3813650a9265c525470afa72ad8b297d4cc96935684324a31666ac958b518e394d6b3e5dc6186b12e2041849d11a1925895d32a0d13dc77a6a266aa864862aca4acca9555144cd4d15f6242726496332a614ba9572ba2c69a94529a52caaa8e16296ac213a3547298228e25e6a93315e654649891335945854d14727495853aaa2b251d2d14d6c4142628c9604314c10c3a9a4bcaf8af2aa624ac85349f5845f5911592c29c89c94a4ac32d2d1427b82d4f71924ac9c9a28482c4b08c14ccf1)
(br 164
(k 0 0 0x0)
(br 120
(k 6 23 0x12f0a52b25793926a20c4089c962554658b30a534ccf2c651ca58a30990cf4d4a2965166304698794044d42c5594dd2d11231c77933)
(br 149
(k 9 38 0x28a808d327260cb18c70978613245bc2c452aba6e42bd0129ea089710a2444d8529aa2ba4bc790792dc9a8578851222dd5725a0a694a9782fa9e25e6884f3062023785190a55c13e55ca78b12946893a25e7284f9460b45885b0d61dc3995725e6484491a25c4e89510a1a24c8ab1362dc2947525a404c695e034992a78d514e2acb19a121c2a6b788735d390d134c4e49a955145504cd0d513934531050d412bcc716a7b8b783454f2a6594a093716a5bc559ee16e6a89d14e5145353112257c6b8b3186272628c7544197324f72be595070a288d0aaa08d32ae594638a09aa28215e28d452be53cab8b3106204488c31361846b89d16231c839924b49887b81aaa8a625546296525a5b4648a8a8ac489119a4c8112579923c8a094520e6898209a8a53dc64b1235ca18c319a55d47051427d395c44e46ab1228aab86aafa0994e54f30214a579ee57c325070578c714625c42a8a6bc6a97f2be55483aca1555c46695d2c2a384faa216a544a38c31663053106286394e1654bca30d52aa5b94f10e2cec7864d732c2554a998f272558a78c92bc594bbb0218e26457a5a2ca669ee1463355118657c59a8205193e7b8e52022ca6097f1a230c668ab16a2ccabac60b70b750422425e62861504a509e7b86388629ea883149f16e538932ae1bc5a8c31665fcaf8af34d09)
(k 8 34 0x578b53dc9b93656c309a132a2741ee2b2a38d5302588e50e5254309410cb244a88689426a44ea625941592726795e354529324cc6284e4588e5504ca87928e5950118604e4a5adaa09714052f1de41c638b8a8a56cc498d2ae41c9c84529e564b0981122a09a530a5d4ca85d1710ea3487912a09f04ea82809811362145b85b9967b8c31a631c122ac9814e4a504c8c7504a11411a626c578cf29e30cb29de20eb18122ac94aa38a79752d4aa82d4658629a64896528e29e5196311e31c988811862cc5b9aa345090910d2264528d52b29a8b686293913aa089a9226b83bc83a12404c1)))))))
(br 152
(k 7 27 0xcf0cf15253cae8ab404b08848528b52727b8809ca4044e95729634ca50f727cb18d12725d4cf0cf3a43a50353433c0f75f4a5404688728af55cb0ab22c25f5350b79392d252c6794a7885645b97718652466878a722a50116a2b44f49a942584609ae0cf2aca98d726a53c78961146af833d010cf5442956d1ae3c4b08f516a494ba97d4fc19e9a93f1ee6385b8ae96933c668c11962d44e8a11a22a42bce910231d3707494a77a4251c4c8d5)
(br 144
(br 128
(k 9 25 0xaf14234ce519e344122978549533145b93d2c41ee7294f4dc16e628cd5c4394c321235c33c1963c46913e28c4bcb727210a7b8559ca16435d531660d215e228b0943654658659ca2c29c8f15f43e8b09574255901953c4af3352f0811164f95316258c7b8c28ca9393dc3c9a50732c4cb0a1424748818ab95e58c5593f19616e2c4f7296678658579ee728b35342bc4f89b256122a495f0d753c849532c2394a596330c09f274810973dc488b126e2a4558e9212564c50a31ca1ee6586b99a2b4598c32be4dd3d06188499e31495a9a2a4789371ae9694a0d22ac1a4af21210e7b88d0b9a9a2a8b0ab218935d3705791e30c3b9030e611e13e4e83495e28c4695b16227ad28c2a9a564f704e9ae3dca98ca1894fca995615635c678ac9ee09d35d492866d4a79534bc4f45f5852b29b94a4e88b20624ca88a10a526cbb88110e55c42835d612a4598b116133cac90918608a28d5d26e6287b90309e33c2069b99a5744aca929c1566b8c30579565f48199d4bc4695304794a678811032746095d1d4c905294b2fa574559032a4998ad2b219e55c58d3f2064cc4795e30e9c8a71423945189d05b93e11e27c2bca33242b89709f33c2dd53053ac6559ae1372bcd109f11a74860c679031664e49f95e698659031ae1ae578d31661a433cab13a4886595f13e1524886599e25ca895d1a60aa6885096e0d14dcafab20479922456117d32c67864a6e62c4b989146578bb89f19e6b8b0a7216213f35cc915a3445b8d354cf70a330d35)
(k 9 27 0xb7a8224e5bca0aee54c9d12e564468cd4cc2b64098a3c43448715613d274a70a74dc2d4578f112e5886191e18aa88325512922d4a79254bc29c1bc468a527a998b51562c497aae127050c81504d74f4cf94f2a22b4275352fa27ab897f2725646498e05ad6f64ca98970972debf9570731a6274c18971066388f53c928a7864aea29c5596b2924cc7aa821925b45658515a53d2f0b6aae3c4be99d1562b4b08569ea494538cd2be588b78ab9ae58ca493950c52431d4f0b13355106b9529e8579a26782857d29e49ca49ea0c73dc8d25a574428d31862bc58ccd0e55d5411751d468959182614928a916a3142b64b94f5c4b18a730652c7488916634c53c25d872ae4953315b20ccf18628c30caf16e2c6938c70ef4f427e2d44f8c558cac94315e2dc698c724a13aa78a13dc54c5593f2e25f52b0b093a4cce52941dc778978ef2bcb194b1164fc294a70cf27a5652515b21c24a4ea4e11a30c5994f10e504e50cf16f4f5510cf62c2e24e98a2eea98579462de1066798e03094e5282948f2bc4288133a2742ac4f85293ac28a098a27a584244c513a11e429850c55642957d10231ca913d304f732509))
(br 128
(k 0 0 0x0)
(br 120
(k 0 0 0x0)
(br 168
(k 0 0 0x0)
(br 129
(k 6 27 0x292584c70a52acc91252a456ccd29a244508b51862c49f9a72a65149b89b8ab2ee5945097d28a13a9298a18a9694f11e4bc6a85886b93e4bc499a72a653c6294919a324c109d4d468947)
(br 132
(br 146
(k 9 23 0x999023021424fcc74acd09524ac81296615610c69021c87bad22c2ac834d610a62cc9793eb2831d2b54c4f5c10816c418eb2840ac2b18d082aca90a230caeac29c85093964430a0a94ad611a64e5656242ace901c431461584a920e30c9787506393e4ac83aa65f4538515c4a282acc534229c50832c8b1a149c9d1ca28c13a51a0e24e578c297113a638ae9550a95943bca38a124e0e2268b294e30d612d2142c883898ac6839059452d892a6548e5584c2a7a13a14ea383899e31475065a7e1de9987727a61ca594714627a839261020cd4fc1264cc693bc639531ca2a6838b316549c51ac216654da10478478c733c51952306418548821644d8711664682a47291a68434942266978c2648ac8cf14e03333c7b88d13e135710998c75c45593d312124228e5292684c50a38e228c8392718e4f4539920695c46493a0abae26492b306114369851124f4a486394e274c49591ee6059128a4c83dc3dd45183314564c726495961133274c1)
(k 9 22 0x292344aa8ef0779922d2a08952b6264a495f30e1321de608cb1a2256578659653256f1494bd3d0c95f44f452b0a30625e59b164fc52431cb0aae584468c9724418b315956cc38638cd16e2d4c295f2ac3252f4f4518a4a72161286604aa92d2b64fd65146a382549d156614bf9552b627a639631464e58906593a2ac668c728e5749fa9a0c74f43bd83326c585088115e4bca08c95f4a702d4ada66282af94e6a87289ca5e51ca192b0c71aa132b28264c73049f06a84c986b2853b222cd3f1550a9584c78b0b0a96858ca70c341d5b1470c71564fa7a143594638331361a44186387e58c3993334e56c488de0c3166728ad9aa64822cab09d294584c93bcc512b10651cad855a726145292d27a2722ba524aaa8227e5f54d1de25652ac6152a18525632aaac8d106f2acaaa822bc4f86493a16727ea08ab28eb28d130a56c594594a54e42dcc28c116a3454d0a54b4505331412562b8688ea5256117d2c61526494316f2dc8d05f0951563046355f05e29ca3068d5f14e2aca32961f85856b6ac57cc093f51c63c51b2e0be3058315f13c0ce4f8b75bcad84f8b74b420e298c150c2aa29c9f4cc4e52f35427e60cd7859d8363c538a3abe56c5252f15e5193d62cf7))
(k 7 27 0xa5a7a4fc2749fac231c468991924d89ea921ee3e98b2ba69c5593728a2821467bab654cb986bb062c66198233452852d412ba67819ccf4e44e5351830d104e99257d390a33046a9453dcbf8a4a5e14518e9c92f24a55c968c1306ad8e90a0ac6156584c2abe56c31ce90ab6bc15d8325e306c584f9aa5153d029a7a594978a2a72a1825e4f9871822c4a2a7a61a4e16256547))))))))))))
(br 154
(br 138
(br 129
(k 8 27 0x5786babe144558971aa32d411224e44a87913f28657c55864a262249e9612a44c8d316a09744cbc9692b24cc8694511335c4393918e6785595918ea489f98626233c478d52a621ca28d715e4e432559086a625846a95327a4dca4aa22a263a1e13f35ca49431431d4c095d27a6b9614dca59532ae51c514b095f27c4395f27e32cad19e1965785cca195ac086395f32a9b8548fa898578a1a6e23c5148999e15ec087d58c1d49b8c728c2bc9b94e09b2a655c994c415a6792218eac88984da8e558548aca62588589aa26e43c2bc9b34c51c8993d2b234c2e6564af932639492b655c538af30d010ab15e2b233c51c9b9492866b90f3244fc8f10f1a431c753344dc5fca18b19130ee234a094b1465cd5f1624cc55953186564c948450ca389131654c869812a23349e96126e264a29492728384dd7f2725c4b587f064afea394b11326252c5798632cab95f2662445895927e58ce9)
(br 101
(k 9 28 0x1310f105199230c5686494e438649d23543244f96220c1d2ca9662a52708733421d4319544c4782b4872026b855c1d527654b70748a96547898e1ae1a23b8a32bcc916627e3f8f12e620c5689714e13f2bc9f28654c638e916e126809391631eea388f2ac04f95eb194330224c898b730e9b9592ee10eab9473265ec3f864a9630d831012422acbd8c712e5ac3c8d10ea2c4748b75c40a92ac6493924249c569ae24ed39b307560c3e9812b2514668b1064aee4f45689f28a2dc9f9391623447495e54d330d107f49d070910b12262cc5686f2ce41c6307d1525b89718e32e39848a6e0c95c42dcf10a94dcd713155c9989899a266578404cd9471265647903ead2434b11593c46b8488d15245e4ac8b1164345391122fa28e899922e24e4cd1d43c4b4a4e8781ae48a825648793f0aa54443ca98b319221e1529b8550b22ac910a25443891a0b23249d0ea21c4a85795a15e8982a4f11e444c245312960eaa8824a921f4999a20af44c51d0f4e41665494714e2dc5596926644c5d0d10f25a825d374842b45b8b305591a2bd132865245154b2a680827e57a261d4a288f2962547893d3a42ac3b8732e623c3f94732655cbd8f72961924dd0f16a4cc868f1272564b114b41ccf)
(br 87
(br 100
(k 8 31 0x2d687844c594cf31260cb5aca574b19750ea274c495743d011625a4a989f963504594e9151244908cd4dc4353319b26ead859d5b2ba57c8698156420258c3c88f0a6144388a912208951551156166498a19465a4a98b12429b9ee2269e855c7b9832ca8086521a1d4558c715250c9993d2a621e9c8879225a43895f1d22c52b09f92b272a290d2d2484ae95928254c668b312b55c478ab14e4f4ad9435cc1ac21e359ee2ac3a8a299e26e28a8787e202638a2ae62ce998b8ab25054904488984591e5589b19a156549490ab274538625211d41548d19e24256a6e5cc4fc2eeaba864e4879491395149e8ad4cc60c3a9774acd70673022c447889a7e618bf9772b22922ad412d62baaf84495a30c588619332265643aa422927496521e4fd27)
(k 9 36 0x8913a484af86396307893211358cab9490e21442a854a62809210ad3a425459183226c384c9229b99e14e40469049856a021c4908a933ccd8a31121a428cc73dc05049d34d011653a4908a31a29b9572dc31d712721ee26e63a56336ac9331de1521372a5010e244cc086927254c9593312209faa20b59632e6b2957514868b32a28099e5a4af93903d13a5cc9c95f34c59d3309d11224c48a564f42a43eaa60cf2a66895f21a4f495a9213133cf126422559067a022247b8570d654cc743c4dc789612ba4fcad9572c6164488ad10f2cc7b95924229c74a4e080891282514a49271f4ad93d2263faa24e9492a6244328072825e41993f27a44cad97d272404d11662543b85f16e0652748095a29ca19324847484c98e6189b8344f10ae56cb887f16e4ac778a19ee3a53128231c538892724cc4fc9b85721a4ccb09452b650c478ef1122cc6396544c23cc303f9a29380fe49cd11565142093231c4a93714e3dc49871272244748d22266992117426e5491325649c518690e24cc6385393a6b87889ba1e49c8996a1222644cc29256c779863e9a224c289430e209d2644dc1a52b2b65f4b08f72a624cb895d27a16633c618932e2ab8aba7e50c2885934473cc74c418698a022620f2b495a093524ca9012864cd790f1202b286893324e50ccca261224488990f4e422478ab21ee4cc93a4212b0e67889135c7504e4988988f712644ca1a8a2629b9320e65a8a928211e568a28f7256348b98a22922b927156688c71ae66825ca1a264ccbb95916e3a4988a7098a1e2a44993328659c538571d22ad2b1633c49089899d1d234c5197713e4ac5ba6e27a334a0a4e262404488b71264e4519ee13e1ee2629b89110143c4acf12642ac8912b33458d392b24cc50527604b1))
(k 9 27 0x26e41c93abe2549989b0c927c5a89721e5849c8ef1a64c4354988751a62544794534431c49cef2661bc8789f07521e6888f12a514468791a678880853a4e60cc30255273447b8d52b229c6b8354d7224639412724044c49d0cd1aa5496e19a20c618d30c24e43990d14e3544e89116a186639321e23bc6988d12a23c9b8ab28a4c4e90d10d112b21d2719231c18e648f130c999710f116e6b89ba0216e1371d4b543c51ca30ea1745386712a234638b749c4b87f11e404a98992662cc4d9560992445b8c720235ccf10f24e224988d72a625c4d8952661325b8cf15f2ac5a8ef25666815cc33a44ac87833d6316b43cb992b18e5dc779474c46b8688c94cc8385a8c720eac8434be9452c24dc3e8d510e3c439887966af8669de3a463a4e0fe58cc355c7727e44c17d3245995121a56d571de51c7b92b26e256988aca1e2ae4b8a0a8a04e9926ba020ad3245895928c4dd131d2162514549372667882c51312b4c4d1061ab2698186878ad112ab9131312a4698cf266484839391d25a87b84da6e1e2878cd19211230cd708b56435d3309b41c74a92028c9d15a6b9612b2355331d23c4988971a23bc27e355132d444cb116634c6192b0c31921462b4d71de25c324cf0afaae598d304c96266a1e1463bca709721e565075cc93))))
(br 137
(br 128
(k 9 29 0x2bd5531225cbb96b2b250c3b9532a22cc528a10558b71a621ca196b2ba61ccbafe33cc71870fe0c931ca9a06a793f09f99312e22cb198e19c3d9a73062c4688d30ee2dcaf9035cc26e14a69ca18b731c2a2639791d258d770aa14a288611222accf0c71d23a8b102dccf2645899b0fe698d59ae18e05f31ca936e11e9c863aa619cc9a7e13f2bc9c8d33442dcb3186968bb84c94512e30681a6e354618d74c412e678c324c2ce316498d111e56cc99312bc0e62ad3f29e544868a52fa26c9b92e16712e34449a8a4b4ad953156569390fe10325cb12ee2cc5087713935c728d51862dd2f0484528b1584c59a728a65ca98d54fc54ccf0865ac35d5f0ae1ae4998316e65831d6b29a5e4ba95b5fcc099f11a1dcaf92f1629885499e3541fc61126594618d11a661c5b939192575470a38af2064b44f53f0a932c869ae1614fc970af2444d8ad0b712e6886496215ea78a29ca2cc32cd51a6998508d32ca27260416ea299e35c4cca92625744785b9a62ce2dcaf8753b64f4aa95159443869a6e57867889302544c49392b22844887f1ae2bc4388f1aa4c5031532ce13a4e54710e324a798612f30ce5040d33274578d707a13c5b83a92e5746a98909d4e4318cf28a2a4cb0399322a43495d0ae3546595931c4e4678a994a5c43e834b2a6a42c9453020a533c5b8b31965549794f2662b4a91a63444dc5695116235c6198b05ba5eb9867aa60fe698a894560c4fc5992618e26d5503296e30d4f0b14cc994b50f)
(k 9 32 0x61951049c77a72544c915622c3f89716a34c9f8cb1aa1de4994711e04e8a3952649271a62cc5a94d4e46a87f12e879774cc25d590998b52fa0fe658c349c479512ee54d211332dc2a44ca622b21524fca984bc5ba1ea895d0568b732d371376041ab2754749c284659aa9896509d4e4334a895d27a50ca68ad27e2a4ac8d525e9984885b9332ba15ca98d52064f9395043065aca196326e688cb05e24c489560af4e4a0857a4e6482a45b8af1963550f16130258c4f95d16e50c5594f30e4949ba7a59499845a724b48f1530d12dd5b0625371561569995b2b2938c32a234c969534843246881f95e5644c9531272ac3248f141354265313bcb105089393718148449d3911632c4cd3f10e4e89caa219687890a0626640d473244b8e505590d2f650c819815049094721e25c6588d334324750752dc324c30a51fc2a53125a2d4d70bb8c92a44c86a9426381924fd5126649c699623bce9058a6e12f28a54cb396507d51ca19935044bcb2a723d49e88f3024dc605633245dc9789793f12a244434cd0f253c47a06564b39870779ae9c8b305452f09ca5e435671625849099225ec394f2ba60caf16e9988196a2a611e9f92e040d41326435332a653cc90ea2d458d3712e658548fe192206c098e25e0e631c9f94759d0f14132d3f30e59c4c8652ba25ce295b11e2dcd3864a726bcb59590f660c9e94326651c7792f49420643c2dc4126e5444d87715a5a4196ceab258a6217726e58a5a1450c94bc5a8a3afa3bc2bda714743533033a8a62cb089b25a1ccd39534fc2bc8724227ebb8b713d4dc17116e53d411454e4af1964342748d25a4dc970af0cb25d3102bd532c657d51039a8a6045b96327a5644bd0d2be9995d2624fca38969314dc1d44f0ca879a22622bc969a615b1535945887716e11a9995e34c2bd3711e2a65842c4a94b43a84dca931c59463992162a38933a4cf))
(br 116
(k 5 20 0x63a0241d372924c4678e516a4fc698ab20e49d214bc4c9592664b49296528e2c4a292b)
(br 135
(br 128
(k 9 30 0xb1826425c5093a2a66547530cd3851ac215e0f625c4e4a30aa1bcc30ae1cc7b98131c30cd153c9b8a39520c31fca997132e24cd714514a67867867a8a9f9451ae2dcb58712bc9f9472a259ca588311e2745182bc4ba6226cb284d942614126b99ae28ab3986165152545492f651cc913155451c679552ce594b893f1469e881a6e1655249897927e5449c94b11e3dc72826cc328c5b95527a4dd5909716ea985cd45296324ad0b711e3244e8a315a4dca58a92a668a5e29e2726193f32c0ee35d490cb4b4b08d11a62453308f14240c448d12ae6a84c8a119e4fc9b8a911e152648b73064cc788d512f26e174468d5344658d32cc29e3069c8732ba604a59311e26193d1755644f8f70ee4dc5489b9a234c2a4cf2662246a8c92c432418e649865240c190e1d55d2be5349e9925441a9a10c352431c990c70ea9c95e0e630c7f0ad1862246394b27427463949112788578c32ba728619491ee234254af2662245192e2c62a6448992dc2ca518a296e6a8398c327258830caf95e2dcb3064a8a2cca9031d452a29c87334c524698339325dc4b8b11aa4dc7b9631122a4910c495d1e220ca993353ca28d329625c5b8999522440fe618f716e234489b934e54c9ba924e4d105788716e618ad0995f43c4b321a1ee638b11993545495d4c52b)
(k 9 26 0x2dcac87f12b16206b9774cd2b274b199229e35d3d0d5066d394ccc949c27224432cb111e998992a231c891512c24dc3c97924acb855c514ab8b10af524a8992959591967b899853d4928a9595924e1aa989950b119a54c9b8c710e3dd83132224a90b08668d54c44788198624c699621a54c4c0ae25a49b9531814ccb293d2a25146394951c5849b8c72a652452cd733c59c2bcb2a924dc588ad0c92a4938d52ae684cb8b51a62dc618275311aa3dc999672a64dcb2945292a3898a7a0c332559067a8a564588b55452f25a2a24dcb08a92f25a4bb9451222569895912f524438448468994c4a98c918151460d3913756428a9899a28aa497912b099604c195f2b2998524af1626044ad512b257d651aa7b88696130c4bc98a7a09995e7b8d31125ccab9973061629e8c31a42c47ba8e1ee2a258858ab251c348634b413a9e8a4a664352707313310654c4ea5e67893858a62659a205789ea4e668a399624c2dc4988f30cb886693d2b224cb893f4cc4e454a4a13d49cb998116624c9f8c3163494528a9116355692c43352b14f544a48d728a4c5734c4d70c34acdc94f24e67481893aca2a4c493929209b15e6192227a928b30a935265951055d3d30ca89696542a47d0c329414a939a929249495a664e8659a231c27235c712d5591654dc528d10f222415716a40c732f6979535dc0d14bcaf54426d93302132b189ea96112c19470af2dc26c3e95215e6389896625e5885ba662ce4c448947266a28cb33cf1))
(br 163
(k 7 22 0xc335d4b18e30c668b11ee5857729e1e430d0320e1e2958979032c64dca59794c444881979266234488969e232c9ca8a5a430c989a228253ca293932404496333428cc318e2926594e4aca78d110315b594993c47b832ccd1034c4bc96235409f27451a9266c669924b527434548f5)
(br 134
(k 8 38 0x49caf324498d729629e49d5712e3546981eeab9926246b99a2d4154cb16e3bcb98c1a922c2b28aa849a92929a132e0ef4cc4e4cb16224cb2af21ee3454313940c63895a0e2c234449d492e254ca18b156c19232ccb89949cad9532ca55ca19252eeb4856d3956424537057a9265cb99a12e24acb2a5e2c66249caa21512652d0af1ae514cf0b293329e3bcac97912e56c4bd572064b4af0a2a5a494b312d2dc5387b94215ea88668cf26658a8225627c344cb2e640c13295ad233ca48d74c461815749cb299a505332e20b70e22653335c4cd2d12640c6389c95e624b494326e1624dc1f52d54433d59067a5aa28c30994c44cd2b3c460cb98578649634ac46973514a994b266344af8b304c8c92bd2f09ca56294b11aa34c658528b716622c6396326e54c309811a62c4cf0af2441a46389135c4bcc326256501)
(k 9 40 0x316156a48c313a2d6a08c749c8197312654c4bd510c353c9f94319e1331ae1dc4394b1a62854f0d7324a885f4192a795a3c4c49793163d4a888716a6b9632624f4588d32745dca71862625f52f1392c25ac9798b1e229c618cd49c192bf97327a544ab057c9d2a624c69a7a9b819e549892e29e8f131c1ea286544cd19212e5c45590313e2dc3c92d1ca478d32c4638938c92749c8ccab21623d4558b513a31c5499e24c13a4fcc916e544979ae0ad14aa189310e534559270f524e65863a6e152968d30569ea2acbb95925a244938ea24e5886b96a33c5b869a5e7b8b097d12718e649868386cd3712e5cc9f9030c715e324ad9a70c953c4fa0652c4b9793020a1a0664abe2a4a988190e18e55a6e5cc968cb12213e55ca994f4cc32c31d374fcd71371373dcad0999592ee28c9c8832ba6b96e12e4b4d30648a54dc6994b27e678678b7206978b314f027d03294aba6e5cc9f92f0ba1665b8cb1a6988ad9310e62a4498c399e54ca18a31222ccd999d20652c33d2f1564ccb98cb2340892bc4e8ab4dc6494b27e4e499867a5e588294abab256cbc8c9296192294d710e34cb196118e61a029086052710333c991aa51409f3dcb1272324a68871221574dc9694b2fa54c9fa023bc678ab13749c484cd27a2be998579e25146a9313440289466496b2ae30d2725e5152b)))))))
(br 135
(br 106
(k 9 29 0x5b8548a2a12162789510c516a2cc589874e435d5713125c57d9d24c344324911e24048690a2ae2624049363c24c428b616230c1d4b71a44045454507527aca90d31e5089e8a114427aaf9011a68183045a4a12ba27a588774c4629332ca28e9c879050a721d4c90c334435c30d133c4a882b65194714a2d45988f26644c69ae641d090b36742024ac751eeab8649511624043b8a22e61863dd392aa5950d0a513927a89a06b884cca29590ea30caaae22845893d2a29689e828cc9097285392b249c225091092cc7b8d316a202296499031864ac9395928a544c10c92c430c808b12ca1f4274a515949c959453c44240ee84aae162ac95d1ee4ad3125aa684c461a123c4688c90a5404c31523c43393728e5449388908925c5a8c126227a595d91656743dd2d1a25184045492eab84ba0e0913046f11e0c325c5a96614230c7f27a404299370de1dc931923c4999070fe3dc899271221a46b8ab94a28c2052d10a344304a927441c5192740c23cd30c318a4043e8b32622249f1312c499)
(br 100
(br 103
(k 7 21 0x5145993907716622424903149194911d20b8a7aa29032f2564ad94d2fa525010ae126869370a9274568849a2226a884d96209b94a899012ee1593129e9712a23454504c8850aa3999a1394dc750898432f6808912ba328a8a4a08513d2a49295d1a2a287119a544295394240e29ca062cea2a0635c5989b1ee56c515571013349b8a287516656d092a64cc9295d1a227458939434af)
(k 9 32 0x1650938ea9e97d169266a288485a40c4e55103aa7a435490b68911cc4492b0e21943a953102274c516221a1d44789d3440fce914510d28aa489d05a54cbea022ae4cc8198d2f2524ad8479495bc4f92720e5442faa29eeac82b2808c53429e9752f220228a7b95b18a434ce89f1468497d24a2c42bd511013a43dcbea7221a818a230a12220257a12294d8999206574a48e914924e515a10a14e4628beb221491d4749912fa5445250128a52c819822725882aeb39372b65796f26620428cb318649c3054928e15e574838813224aca48773dc488e51013143143a89d4e4314b14354d07b95e2440af4348198910223d011d24e45e49129219ab7a9a51ca8835d4d13662840c6683f404c308f0cd2cc244af06c514a69ca0a285aa69821493dd530a51825bc478a9a9a9e8578f72a42724054d2c45148493a2ca35c9e86bade564be852b4a394434b2a121ae628ea0e91d5251490a3294294a12262a46695d162674435571015643a84e8cd33a63cac90d5d42a45899d31e55caf13d39452551173142928d11253a4524334548c351450a7227252441d2540c515c424c29a32aee624be880856d0121a524d704994935d331a23a4a8aca1ae2749f90915252832a7219a44d87081a8a5950127a244c49692722024495319a579512de28440475136b38549010a1294408c3214294524595090af43460a023a49c95155c1a2a495903b8af4f4ac81acaf14234459a1a4ad0115a544275575d41dce5059a662bd251450a21c45088f0e65645cd0115226c608c31023347f08f13d2bd371330398a329626c81a024247713d4dc618a127c40c528a91422cc3f87726e6284cca919a3944888520614a4e8a318aa383b8ad17d31444a4e0c32750705190a145142b88c10a9404af0a6a124dca2aae15ea88d10af15215e9ca9215a6685145295e14a548530af1d4498cd1ca4784e4ac95e2cc9f3dc99))
(br 88
(k 9 35 0x7499526c66a9a5749b87b83b9364e48f12e71c419470c144d5711316cbe8a313e21a5b8691572d25750310330c4fca110d34c4348199e1369b821a80a9a5f4af0868e5332554a59475ccb497d56c56a620b795d2fa98895b1ea6aa21d2a9840d7362c1324e8a926623ca99012a26886a4479014e434aca29a2b44f8c115e544f10b7ad229a5bd392a234c6784ea622a43c4b285baa62a6819392ee59c839515c43c537171344534e94f41512662cc528c50e633c69a26266beae21e26690d26e9289890d09ca7a2545490d266788c524a93854c9ea2614aa69391392443158b0c1544868d14b416615e8691355c435551024f42bd3710d34c7289e9d221a4dc9c9332a23a4a991324c4f4335393c4126ab9532fa2aa788578e52a23a498b1e608b987890d2bcc30c116a27a78861a62434af9072661326886893133c23c9899a2e615e27d0d19e5acc295326622483aea8188085783aaa628cb79854f4aa8a910224c23ce516a05915a204753c4699511d2435650cf1a2434534c14b44dca9a4a04aa067893349d59)
(br 82
(k 9 31 0x1390a4878945564af14d40c5cd131ae54c28a579ee1666688333c9589b0cd0cd1e44c9024b44ea024355733cae93134a494a286525a4089e95e49c838e513e25c9585249d24451a1229a292434cf11e574a989d1013c493925224a38274989e21849293d09b09d35c5783e86684e9ae3b89714d26c33c691e44e4848cd4f495866835d4d1dcba90933a1a46792b225011394b4b7040a0244c9992525a35c9c95a0cf4345242753133a5d4c286910a26d0925a41c95925098a9a4b48392b4e43093d26e5a81ac43455c8f2d627c6b92631e349691591e424d530995bc5644ba0629a614f10b99324ac1893d0d2b883594d2045252d404429860ea2665c55934c2bc424618f113251c5a99a5081492bc73262204cf2ba0911dd6f29612a4b88090a2627882bd5724c404ad31e2845a9272067484e4a28e94048688914249c9e98a12d4f4a91710d493f5c49594b29a2dc9e98911268419e9693d2042853942433430a925f44f4968a119aa285098627ab68d724e4dcac818a5999f0c5204328d729aa295b16b4dc2a42bcb899e1664e4cd1ca8984b495a8abb82bccf5642a4a98cd0cd204314651ca28c5ba120cd2bc1ed492da6642bcd71093dc0e267ab228a968e543426c634b71d22642dc8923c1026695a12e11e2cc3594715a7284c946284c340444c524cd19e564bb8869265d49f8a924a2742dd331392d4619273c565)
(k 9 27 0x101284145284b2a0225c789ae16e728650a32443f8519264cc3189516656428430850a125143c89c8f1224489712626688493116e7b835c285315244041dc931422bc938aca7a848a4a06544179435011e4514999e26087b9a616e2444489d1a627c5790d20613a25c3e89f106244f133c16f2ea7baa6608b524e35c3dd8f0e6544594714246689b89e8d72bcf120e15133c9b96e16e334890c134c5687b89691e688678b51824fc4797124a15e81a6219a3c4554d11792ccb2889434618514ca9a211e3c4c10af15a2cca587310233c86aca149305550ad24c3049c92a0c15bce50608cf3c4a293740c1d4a30b3215011272623344890313e2cc968852bc772e65a8b9aaa2e6d589f16e20c2ee7896d3525443e9915944c5492064b45c50711226c4a99e1ee5192b0f70f70fe56ca389d24c6b8b719a28c4ccaf2a24dc4ccf12064b4c10b716f2ccc30c12842dc54c78a7a21a2bc7883b8899032da578ca274519820772725b8a60a4982849552241f41f57324430c898af1ee24cb309511e11457873102554489361825252b10a33d0110919e69a9a4c88086ba8a2143e9032d24f4669270c144cc503299e0849526793227a6087883d5142624dc8d2ca2749e8730d22149c92d15a204a28a94045a8b998a49ce9)))))
(br 137
(br 103
(br 129
(k 8 29 0x671a22b44882b25a5bc3face558589411511410ab5443d8570fa53cc90ca5753930a4fca194f12e564ae95116299891152494b496f25ab395e14a1f5470c924c698998a93344f8649515dc6288f16a28e2b4a896f0ce1dc668af2ea2a4929452aa9886683983e83b889264b6833844a8264864b0a21a3d8b5a9e141194289693125449c8535452da5a4a89891142a8a092a25a348750ae2c4d10cd99256825d392a238ace578b4906316498504c951c192559022a2bb89f13931425d530cd23d01)
(k 9 29 0x2a2849710b61a4a692d16a23c7a9310c5404688265092023e89b12a555412864949895d16627216a515095f4514514c9534594751651412128093d29415535d412fac59b713d69c14a4b9ea0d75955317109d1395942a4ad9551ccb8ace1925c4a28649226b8aaaa20972ac4e93d3d4344345652025e4a19594dc0d1715450c94e50d18d13f35d315bc2743985f1362b4b68691524f4a19652aa54ca89410688a55949293d0a2564b5953122544a785d2aaa290d0a54dc594751d2968b72bc314989020a6a1a4fc1dc59497152688912bc2bc13712eb795e9c94f15a5c4e924a0ab5f54113732423d7716f3d44fd3116e51cb10b2a7255459d0118b4dca183a4328a2a5a274970528af5945997d11eb88b8b3619cc59434fc13d2bc25ca511e2d8b75cc14a849ea1512724b9092eebd85cd6f1ea64b0e0990808675bc5994a2042bd410772ac4d8970ab3d5670a095e66859cc38ab4248696a12662868a8e10d16623c4189126226cc387b112b793d1ea344a39622dc7f08699233459c0d70e2648a95cd4134e61c4899d1715649e95d2bc5b94716a2824b9250af2ca05baca564a6ae62bc4f8b309315e648bbab60cd4348927aa08274af24424c8116a5bc68a12212515510b9a72588a08a0ae22c4a89d215e35c29aa2a822dc569551623a52d04ea1228a648ac8b15bcf54cc4e45052d141594bb8b111e0ad4b5370974c42c50d28e3d4d3))
(br 119
(k 8 19 0xd12665a8ad1661e2608999923a4988abaa24e8999121092624e8d519a544ad8c31dcbb8999ae2dc132608b71663a498959282334970998a528a5050916e109282534991aa2952d192156348a0a4e14a5086b8a11d26098a0a52744c84e92e69854493186314568c1093284558b751c1dc4b8a10d5344868e91274c41fcc118a32413e998d321a30ca98ab11ea389399311e5ccbd95b1470ee304c393d2b219a498a6a4e9986313211c55b1e18634c4f8b62dcb1)
(br 107
(k 8 31 0x1520e2848244af0af224a88950ee2841cc509511225f4868a519a628ad1e2089282578ad142544c10c51926a825cc56745a8b74cc18249a8e0e62152731e4c42a2244af1935044088f142998ad0f620c244308811424989fa4e21220c469522ca2d8434508e6628b293e6481446b24e5b8b518230c2b45092e29a78860a8e0853249394a0a11e223c3b8c11ccd50974c42b4578c9674075324af63c9d0628c15044253d30a2b44ccf10f15442654d1094e42aa998b53552d099952032926b98690e25bc668811423244a88311a63c4895616c478c30ee22429a4b9822dc22425a1d40ee35ae663c3d93224c4348930442844942262349650532944dd411522ac4e8a095517314d2ca848932b20fc448a510a3265349ba82a2886b12093434550ea1122ad6914154421255cb987b1522ad6f07e9e8a0b1e2824f444a7e64811ead8214992e2998d61ec4684c8864c49e97b0ae65c3a9372dcaf0ab35501)
(br 98
(k 4 10 0x5294d1024dc3a9591aa2c45a85088119a608e9)
(br 106
(k 4 6 0x5c4f1085424a98698f52c441901)
(br 87
(k 9 33 0x32e544a297f30e4942f8ce36a1392ae4f4c94ccb4855d33206434a69695949393713925c4cd2514d30c9686494a1032ae25d3336e4dc93a824e82724241393d2aaa294f0be11cae88f4cc508912a62344493712e5482ce9ca8a74868a622ae788688fe1325a8789a60673c4b7097334504c10ab13e515590ac9413047a8a516a594548be891182a88db89127a284c304ca722acd1055931544698a13944f427a1d4b99712baa68ab4e4688f5152294499252826683955115249caf94113d494c91391275bc4b5d34cc2a2688e916e304b48f128265c9395b262bf8aba1a588ab85887f0d60d6338931552c45c47502659c72aae1321d56d30428aaba7e4cc265030b14e45584793a2723c49e99721a52a9a61c3042b5672624fc3a99d31e40c588989e243455ab206d2b44790d1622856510a2a45346186091e214468ab33a2628193925a254304a12ca26c548ad06191e2acb28932c44e92e093304428a913a5985ecb3a721a4ca95f21228acb8a90b12ac5950d165272c399a0ea2c4aa8e529e59ca18e92b25a45ed3925a29ab289c931295371592f20952646689b266224b38a29822c430d8b0f143455a9a4dcb70358cd514df93f2b63c430d0d0c32cc5489b9564cc334b103c4c313a4cd5715a26c2290d156224549372dd41032a72244c497528656c998594269324e466a9a5c45496927e424a88a2a5a4f42dc32a820d43c49513715c1861f4589324e8a094506b2dcab0cea8a4b43e96d0ea334848a21221fc588751a42a84e90a6889b90d01e50d0b3932af94d136818d5a7e137505971675bd450772ca8489b89b87e2b87511e09951419d6f033ade624b29ab1320cead8432b20d6a094f26624d0d1412a41f8a69412aa564a896b0ae9baae2ae2889993f2de434ab0b795b29e11c588930ae4dcc98a92666e5574f44f58732501)
(k 6 14 0x3049909d19a998ab96221a594d309d142938808d33c4479622d45488097126660899a1a54c558589a249d2d068a5a30c66899a4e34c670c321234cf5)))))))
(br 134
(br 144
(k 8 27 0x11a29a214282679272bc8192d294b8891166304ba8609ca49452cc3139334067912244af404ad94b24e34c7b97524a55426ab20cf3c4968611865a861941284256a085d142534678c119a2b26b8853140f12124acb8b2a578b32924b46989114d16e61880ab614a4e8852661ee5a8999425d49295518a3a8619553446895e2dc538831661cc3e8a313a5c44c557098ab25c4b50f734c728c10af494262679d5294628b7880ab26686294216f1ee40d5924a394608c5156448ada822be2b2818c128241c699862663dd270c34b4b109d1011331555b4d29851a5294d72722663344cc7553c35c66ab2266275092bc4cd4b15519e4dc5395720e245030a730c14935ca331419913a69484939342524328b114a5754d18a144668ab1de99a4e1ae608a592749455c525273942bc488244d72ee6dc46844aba2acc98ea29c588c1041d495552734a15e5286bb0a14a848ae8a52842125098a2b22bce53dcc9)
(k 9 35 0x6b8518a5a8664ccc98d166575090594f7424c496713e5345b87b992404334a119f5bc324c32beb98d11622bea7a82282579552ae066ae67b9a72ae51c2ca7b8648d72942a89513a142a385998a0cd325575c452c52d01534334ab8a314e2dca19931a2558594f72ae53589514354a38d12ba35c63cc68b315e274a68b114b2d2688a51ae334f74c4334528c314e2bc5895f0ea6985c4518d316e574aa8630ea2c56f1a24c46a9012be5353902cab686913624c9b95329656c428c1314d726435d994043dc910c1284aa9692926141e4811aa41c06298230d410925bcab8b7264598d315e2945a9790329823dc598b50f22044d8af1864e8830c329c2d4750b50e216c698a49ee2bc5989d0d5294c29452442aca11851672da5d4a48a130a2446098a80a1218a202a08c153c1aa1ee41c5b96730ab8a129c8594af1aa41caa8633442e61732454b5c4a296716e2bca79651a22122947294b50442539206ac804295e27499294629551aeb29492720732bc59939286a08424ad9492f2295414cc344aca062d46999e1412bc6096296826e5797116e4e4a19491032b624ca1a8251c3888112228d2d0af30c35d4b0d74cc468a79422b2688d3182334a693116a788648f73122922ca29a2bcaea123946a5550d27b90316b624ab8c5304266a494e294136534c96445947ba8a4b4534424a125a9c87b8c9344314a48af2caac8328a4a667887b95725a588a18b31865ac5095b20698a4e1420711420cd5c4b499252ca4aca84899af21924492d2aa13a609310668d720e4ac4b9552ca224f75045ccab89729634c9690315e57cb49953124c45a4f751432481ab213e51ca096224e5a42c5413c525))
(br 144
(k 9 30 0x1922440ea5595118218c4b8b12e22dca58d313640c24ca525a29ca78c31531565249c8a91a62d4488a113a1a6a09ea49d070aa8b529e5652718233533057992304408cd29e3dc478c32562e66b9315342aa648cd12630c6992756c5bc8198a0cd192818af0819624cc9f94925a61c7b8b712e2bc4daa6206548819a21ea4e94f0c935c7499e16a14f2fa574548851365b4539252625994911214a5799e284234c116e344668c31493147292b1ae1ee26664cd19911822a4539752d2ad95d2965c4acb0a15e728c5186ab89b20e15692895aa650ca7869cb899118a998535852827b9593321eea195329e494c5ae608a3dc2cccf674c94241922bd511ee33d370a69822a45090314e2dc26c2c48915a4e4cd10a16272850b0a2b26883046695e28c9986510a3145b8f714a55833caba62295530cd2063148113153c15a204a48971a226c9594318a5cc4f8a729640d6f30c9682de5b84098652851aea2a4688c118a8483dcaf2ae9b8578a319a53c7b8aba6e2a4b89ae08529481951052124558b3262284688c11d21862bcbe92d1562a4b10a54249b93a1ee35c2047b8b995e50c5492b2aa1fc6083f955334335872ac2bca7296136335530848a923d570b690a1464247332e61ca887f11e55c554a894314a5786b8852e62e6aa92b286bb8a714914a5346136e14a548a4a964e85799e15e818ab8a71ae618579034dc3dd4f32501040d4f11219a29e9c9791d25f43485795b2a650c1f5731362ac5694b27e28c52cd70af2dc1a4cd564968a92945655502b54f294854045a8f50cd4cca09271a234cf1)
(k 9 39 0x5189e9392b223ca096b296354a19712a2314c917d28a498a28f54ac689731a654c2b215e2dcab0a7194698d14ccc58c89aa4b450d4130a574324d536a56c929a72fa1d42866a98293864aa6192498910c9544b9835c504ab49c998a14b452464ae22e249cb78d52946998a0932ac3554119a34c689512a6234578a722416e55855aa6408644a48b729669ca78b524a56d271822842669eabe62ca98999aa01dd41524548c3286214389325cc649530c624c5098a17d286a08af2e63d49c9531260c92046088d166509560f5156a08a12a64cd2d0c96c4324d118954462c60ae24e81864cd415bcbe94f2b63549694b28e2d44ccc11a2a68608544c92ac69a5605c49310a4f5332a2648891a63344b90718627ec58b714e47850d4927a2bc28d41077304668b714a1aaa38b313d32432459a721562747a9952be284528c927a3bd330acafa50ca593f2ba624d8a4a544166acae214a35c8f25654cf7046992304be8a1515090388564cfaa65dc3dd8b25ab89490b713d2d4528a92044e8648a951509109224a099e24a5884254115a4e43a97112259428eb894a534958c9162748a096f2e24e4a98f519a23ca88cf12732503050cd53dc578b7a7a27a2ccb5aae34cb988f28a54cb89511264ac67a624dc78901)))))))))))))

set_option maxHeartbeats 0 in
theorem closed2 : ClosedState 0 238 (0x2060004000000000000000000000000000, 0x4920ba080000000000000000000000000) :=
(br 97
(br 99
(br 135
(br 102
(k 7 20 0xa1a5650ca399257c438bb1323443a8294a1a226c888ab249c5648faaa5148082ed111b2294c884c9425141353652b3c45a888a029887a9691b24fc6496d2aa2151704ca62365151314944f42646927610e298950995346c8752021366889ea4e5c4aa8ae94d202364a38d14c509)
(br 158
(br 81
(k 8 21 0x1490da254425831aa5454529a4c44a8319a21948d1e228e808134a28508f253932132438508bb109254468ea136254538730ca594425452025d47895a2020d6a28bb294234a49311494248888712a27c4c8d122a4e82a8d50a716c5142a91a2964e83aa622024a9471653445e58f09528aa4895a2a176ac811a959927a84689492a1d4408971328f92525ab882689912d26c1349d0c92b41f82d92a0b637823d6512a508649ea23e4c49592d4443c47111f22225468847a92284848568ea2642e91a60832468911132ac94d13a284284a293135461d4325a25485)
(k 9 27 0x10a94969212354a689928a2be808c1035a22c082d5113c44451509494a60c8a9692761754b0a713e64894a2e1929294725a26a45c5dd491494fc1874fd29444494f52be62c61427c4393a8fb2605332419d2929a0d6214a514d51c45c4f296514929310a63d48b8d56842e8c928e4b48f8f234226c9504eb422644690e2bec786f0a14d4404972b2445bb0852ec214574a58f24ec18288a122ceb487897951c5855f1694542d295a9a26aac85d95122264917165495430a10ba142888d51662b44e83553522280878ab22222b45a909101254404751115641848722a3c4990ad25a445750b30b34444c9a210a4949494314214e8f89d26a2a25d9922221e41e4991652846489b13e2b41d4b50e2274c11010c912d404ae96116a214949424449888113a5281b53f0ad5748b92d0a7524a8885262404564f10812544e88fa8e50c29264a6a26a2354d1352d4574d514907a888608c95d430471064839284349012942b4889a23591e09d0a58d64086d16a2649b2020d613252c971d41acad092917222cb92d24e3c858c4728e4f82ee3c82765c428ce2cc37852c3f21c5ec8892d3b64a4ae99314704aa924d5271713c4429451272756312960c8a8359a610a29a6aa962928b825abba4e45d010952948f0cbaba2149499f28a62cd398f30664c25235493ac663c515474ec598a8a968f84e87525a4a4958872ecb7))
(br 81
(k 9 24 0x7a8c092d424c584ca7e25aa495f08f992928f1088a124d5932522aa4948494949c4949593524e1cc4254d0ea10a948a4a021a24c8929350e64ad8b1293c469ca3927222524610329271bc9594eb185f4a695d252584b3a22262938399421744a565129142c28c2a3e2627a894a4a34423eb89675b45242b5352ba584a385d1925944d5452aa5b492860a4e3d51552c4b4b78c114a324ae8f129a58ca592918f13e5345083114a1ea9aa62594c28a1a023944ec52cd126a4b51f2ce262af815cbb09f14a2f88d0f24ec4c82f09d21c284670a11320c42e8c2129204889092ba4546485d14a2124692d10a5946b0c90ba5948482e8fa27c568ea031204468648ea2643394e1a211a649290fa0ce4c89711d2b16714b47c98880aba34484a4ec189291526a3046a896aa25344b5110d14c44c4f10ad073324608f14a49691123e57ca685d1821641722692e408951a221c5d9090c13544a4a50ea1ea64b220711026085f0ba4d464835a1211f2047a83f0f217cb912e21c3e878909222688850b9192528b08ea4f8214a722215c99056a4e585015641111324b49aae24a93b29a5945387501f8f22349392522a12a2c9090ea6096107905b2643a89b274344608d52b229c305090e623c4d15a0a2264b909929414a889e208d4ac9399222213a468a5192454969253d575)
(br 74
(k 8 21 0x4d4a54447a9b2a68b888257caa9490ca26c428d515a1435bc990a514e2d450ac61766894509711a4a4959822929388f829a522b4a39451313447296727e292938a71291f42b58522e185365350c12228a88a96d2aa514b78d52be5454352c4b44ad2912d4d4aa832a923646885316344414cbda6215d4449b18523c5ba0206b0ca6086910a354214a717608f2963948b9475cc5b8bb2125288face23e574b39352b42b46aaaa1aa7a89a8bb1b26888893550c5aab214a1364b46c85d3040e66c8a18a526c4f88716a4c8404c161426a2d95a2126a8889ea0d92642b5091aa2ec4e97122a4445a8d2176222b8862cbb4d44e8d534575)
(k 9 28 0x17524e364a28b923c13eaf84fa7e2143e9672d63584fc6b26c1bca505325c1cc6709b2dc524948ad2c24944b94545c182949353064b427e88a622ba8f83a9a616e4ba7629228a8f9354040ea5b97b0c61bc9f9170ce4b49294531657c6a86495a1364c8989e22944b85f2ce365471470d62dc570bf9e264c4252724a5ac8094723e538538d910a3045686ca625445a9011aa42488a8608d4ac478851ea26c812863445b97201a4b85d2ca06b2e4298672d22dc4b89b4442e45d88895a7885a8c21112e430a121672b4789491361f5010f22cc0850f48129249c1ac1cd3528e25c3c8671a45988d1ae50846aea1426a82565aace1a23c4ad1d426a4a55910a284469750ca1d4b286709b2ccd90689b24c85d93a438948409421e2344691b22528084e94a202648d502b29c7a85ba2e13e19c7305aa524284faaa1292046085107e60ca69a11e21c43997544444494a3e0c22621f89d09e19c19ca72aa2bec18a4a2e47c5ac73234171455311511b29a8808816bc4c4a71311947a9851113442b29fa3e13a4fd6d24e26226a9492714e0ba8a97b2be3d44a5615242eea49ca2768b826ac1a6213aa68d528a22ab6aaa47898868856a22338d91ae25c4c9010aa2c68b96705547c5d92716d0568ce9885aa023446c967274584809ca4381aa989a7654b78f1202324aa94904ea62149631115842e8552a2394608d7135515430c926a5841ac3a8c923e26413cd94a4528a88ba9284c4bd96135ea48baaba14e948d709d14e4c52729a35e7296728e22258419d294fc5354316145c0a6949431494c52503304f2924d8ad38645cb38d11ea194aa94324a9a859d491494a4aa93b1ea5b4b09432227882dd1f0a7524aa9431353d447c652c21324a5250b0a924c47a93a5b5451e54b)))))
(br 143
(br 100
(k 9 30 0x14613c3093d2224a4ac86d1dc2f9bd18227433251850b0655c6082eca34f4258470d22125b8644752748f0a3294234b90612cc5683b95611a27a2e9010922ac348b914a2b46089e90245c1755929c28c278a70ee3c82e8fa0b71e45582e92726a4a48082b182274a715a3f8a292526a6685249396f17449d5922652c668519b2344528d520229288851a522ce55d3503c85d2e2c882e96d52c5c9131911aa2e4568a31a2ac8a522227e9a89a99a189321516f46f49fa224289293527a0ad28c1d48f4a44a49d12929c13c7f19a2ba8085549925288a460b91fc3c87525630469c8108f14e28c18d072b24685647f1dc5584795a0ee1d428c5d14a3043487d2844ec8548408d28a2e83d0ae41cae8490ea2846a94e08f58ca50f2304214ab0472964e8184a110c0fc5b15a16f1a24f49f949256184288791722de409130ee2ac52b2203f1845d26a51c29ccd2ba15c2ac8528c284c889d0ae0f4ab88113523cae8cd0fa1fc5696e358ac94b0562941f8850a60821acac9011a24446083f0be11c328a28509ea4ac838d12344287114a10a1acb909d063214528472b4a31011f4284b716611a26428c850a71e4888518e52ec234a50810a71e5011dc184808539822be3587110226a6883c9720f25989d10a2ec2cccd1572ac2aca51fc60c2c6a4a7a604aa95113d444a385d27e494524a3ab255c4f4d12020a55750911144c55cac8c1b1e9a91eb284f4908d63649287d0a72ba27a1c4a320e27852cb91e42dcb58791fc919350a34ac1fc1ac5b8f244c1fd2120e1021348f1b22b2364a30f415d1ac6c87a44d3f0ad0591e4689590ba1c4508d92141fc5392b15614e2785d0538ba1e45189a2846ca4e2420fe2e8630a32143e9132ec9f)
(br 136
(k 9 31 0x19a0ae2043689d0d61cc298571022ad6f304528991422965388512e4f8295590f49e93509d25629c07aaa16f2e45285716e284598ab12e2b22c8a72264f46687726acd86105c9a213e958b72962c69e93511e3f828c4c84c83f29c25c4f9821288115d5640654fc6b344265556141cc19409e4a8b94ac6b10a2626687a8852743454b0c228814412a5612a2c97316629a528770ca4d4d9014e4f8974fc0fd631661dd6b09923c13110a4f9132aa9f9831a65cda727613e5b87613242428839876574a496f26a21c55aae30e4fcae8cd0bf88f2c6ae9350d94ad8504b67c3d557296a38345632d22045c9b12ba4249094b2b2296b79291091636152b2ec14a594a3972564ab890a7e2de508a38bb6145653d0ac9471fc358f53042de64d3f28e6049589f99a19a2544f94b22621c59ace1449926a5682853d27e5d4a388f14660c5588727655ca59550b2176a49790fe564d51132ce574a481dd4b4c452d2913148d01)
(br 106
(k 7 16 0x34480a9248ca283a9491464052b1491648994b044d09264a394b10eac88129244ca38b511e808f50b7344565234c451c6890128417325c26527087604cb89d1274ac564d1226575014d44c42652b4f40ae264772560eea492d2765449f8b39820eea58f520e0ea9ea5212a3443450916a2149e929069274bb)
(br 148
(k 9 25 0x42902518ad2e623ca490711a1a428c4aca88871025096b06d4b49fa121d4988a52eca725a5095b2a24ec615090fe1d44e89f92b654b88470a88b758c5d92d2b64249d96a2564fc5c87512a568a69ca908204ad17628c388a51425242c65094925a654d08e548498a9615a4ac4c53d172212278872964c85b4b2ad62d6d38b70972d45582d25b8d65bc4b4810294ac4ac9709513c5593e27e3944fcad2565185b8514ad27a4088d0821ca4c89e8b71d42b4d352cc105094641c90a6a27a4b4a894d0a32e28495b26a21c98a4625a2045fc27ca316624eb594917214652ace0ee102959732924d4e512367c48c870a552c5ac3b89603958c959766c8494a681e4ad1d4c126a3d4598771560b90ea4c47a92326a4f9461f44285c9b213e5285c92e1b243856a420469824f87525417257cad1ea1dc5296a127254a88972de4d45287110a1dcc08871b24c89f927302182ae8a524225d090b91312b4838b235e29cbb5644b40eead8b3a5657d4511e4c414c9895911ea58b512b2b2608a292d0f259c919352da4ac0664087528cad24210430a2947716e1e4a697f1825ac9895952501)
(k 9 26 0x27c604b78b78ad19acca124c427c83a9215a4f4989750ca6886ca8a45c5c8274264b3344558a72fa5645d8a112b2e425cd9099424425471311b22624c90948c24295b0a2627a82ed095944c49596a262265451090a34ad2d0951091949587d14e1462dc4787110929c4e96512e4c80ea4c92a5085513d2144254504a9a24252d0ab09928c5d9090aa214d913d3d43045096a13244cb90950ea9085c93d41c9f0909a22124c91716a364969caa682de4a83b9caa687516a1049196532e2b4689172568096b574b38e51456143891727e2044b5491631945acf51015a45a86c8bb56456895aca2625b86cb024f444cb794906b0816053d2ba25a6c8a4b2229230a80a8a5f49f9312b284826565494424205312e48381dc4292714b2be524a116a41d4d1316d48b83aa7e1469d89d2f234e9ea42528ac828e3c951574668ac93229c4e85092e2ed8b04c9a244c50b020ea4853b2fa0730d12ed5120e4ac518971425c83c9ea1a2285270b19a22aeac9073064f44b9271816654912125a334ae96927e4ec9e87736a3d48394a1725649e95529249c44ccc9752ba6d4348a54049d9210d14fcbea620d324e2f2509632565745d94913a8090719a23545051451acea884fab2276515d310113f565d1159276e1834c95aa2da9551595a45d4aca4612a28d991010d127d830a114abe85d8b914a15961501256284c1a9228e28ea895544c0eaa88509766689f86655919ab19472565153136535)))))
(br 159
(br 78
(k 9 23 0x8482c94e939290a33241d4710c92ac28c671ca2b41925192109619c8989e94e42825459ca12122b4455211ad6f12114a2045c91106229814d0d21c49d231660da2464294b2521caa4890abe4d40cc9920e11152c5c8d91ca324919215d4252648d1246484889512129e86083a8a14b426cd90a5524519070695d428cc913521a9d8918a14852712155c2969489097226452c9084b10ea48b0a223d44a8a38fa8a91e2ca1e44392b10d59c558951652cc2caa594e0958a623d2764459d231653d4ab8888d11723251508b91144c558a490a48444d152d62543cade22a5a8fe12a1922c690a96554989471671114352b09910d1851322e21a5d4bea6a28e96858c6492d52d6511148c554728a10a334455c959920fe5382c9722ae39521214514a492b252276909232268a8be13223c508c11094ac2c91103e12b2546f17221a8983c889a1a3f89da420fe4383f96a4b9114c49192b1112766896d20e62c9e9672c61824a49507963c4a5651112522152d0a53644b44b4989211214ac94a76242b184295a132cb8689151ac8393d02b59ca30855142151321212a21c529311754ec2e484ad63249089094b14aa48a30c9214254d90b907526a2e52d32e3645349c444f50b925c9f)
(br 104
(k 8 21 0x2a24a8b494216428ccd22a5541e84b10a0f52343e9722b41e45c8814d45d4a49ca2be5c43497910244c9e890a2a45c9a87d1566485693522a4c42889a884a564c4525432ac8b85ca4e099394aa8f127a3052d12d0994449508d2224349094d10245c2e91e0b22646490a26a7a8fe06d4ec1e4c919a21c3f909594668310fe25419cbd8ee63c8393b2860fe4f87115a1bcab13b1152847287f304324851ea3a84f82648514d1848a93513152c7292d09a93e938338870de669462223f87509189b3341f92d0d62548992b2221bc21ca313e19a44ca1182559b20ab1fc9a8d90ad3244f4ab935262554958ad25a4449919a2e40ba3a85f135484668872561e4a6911284b30a107f2ac9d90922a44c868a4a2e48c8893525a28cd5)
(br 52
(k 9 27 0xa516a3388495a1f43052104d8ba6485593e15a324b904f87e19c26cc91e22344b85691e3c8649651e24a57d0389721725690912e2342c8ab21c668608949ea55c96a7a5649397d22e4b44387d12a1745f52109f29442a92554a389084fa92989350a55d4256256509570821dc732aa51c4286107a2b4558cd4444445bc8993b222909790fa6485a8a52ae194208772e2554a389b0f21fc308cd15627a568c94242d48a88aa96296b28b2a261dc4288707f2ac27c47a8e134308508b50c22143ca7a554669e23584f52d10949c9892928e0cc3b95720e172324ad05d10a208672462524448395d0f5304508528ce3243250912e0671422649193e1ea608b93c4790990d6174648f14ac524b19552d255c9892d2121f4508f136a2e42b48aa522c64aca51555e40f25c90a90858d111425548485e45d2f66499a13e2e241ca11154ac42881254a712112b4a49e8990908fe848953942b20f2569352121425290d246182325130791b48f1212141923c936136214411211dc5587d07925c484469231824f89a90e10d3247f19a0da4a8948c12d4504948792643041e4a510a0f29588d0fa2ac51c411aa13e4384f92b2d429ccd04b554f11d413126c47a260f24f97112a21c609551ca13e13eb69570ca5c8cd0954acd9)
(br 182
(k 9 28 0x9d9492fa5e4a293d324b88f52ca49c9694d1653c42842152122a3d4968529e212d484b909b564284b50f51e216a428a12b5291294c44844a4f150416a408b9242525090a525416a3c49f21c132484a8a922ca2945c8a48a497225438a42428b28c95044a44a93d1727a87aa124c42645c5292c6554729612561e2a09310b94844a8b54b47f0a32624a4ab85d0fa2cc5c8b51294b44b89915623c5098216a294599aa2c6525294ac8a96528a5d4a897f2621295fd592e2262a3878a7a1e2a085c946554294990994242425092a0ce424cd1411747284a44d9072564c9822563c4d507d1210ba304568992045247f0a127c478319ea334c929c1824b48395d12e45448440a765652913252c8989689494284840860932295412ae19558c8514d1827a8cd1473542421ea429422942489b0635c44847f2260fe8b8e50f24343e88493229207e9da4e14a2644845d2ae424a487f0f22ae7291e1ea608aba46648a08d5212988ea2b22ce1462849f4a44299110e174788cd21a454aa94b2ea29a424ba99532e554789712b22b2a09150c913e94907264394aaa2645c5043d54b0f520e555591e29684c84ac990e53113125217428cdf965142958c92ae334898e529410e295292e4d9)
(br 195
(k 9 23 0x13507528c3c43c9421b43242e90a4443e83a982242a5915212222668888ee648334c92aa4c47d25a2141e4509e21364a8e509912a6094e0a72143e8992e429c4ac852cc1ac6495612b264949110c1394970f11724381ca3b946324598970d612a6084c8cd0da3c46491a12b4a4a109b146bf88720e2e4d909915a132948e512a2ac8896a1722b23592b27a1944f46ca2a17b1ac439e20a6698ac90a15a0d64eca10d91f47508726c4f4429311e2538aa82b529222989671311b2a18a1b0a4f54b107276908cc89711a4acbd8671464844ca124f85584b0b6554a58c11362e4319670a308d3344c9153244285192e27a3c44293e132304950c11020f14a4609422565c8cd15948419ae6a121e2aa8b78cd14b1f48a8853246b040a5223462cc91321dce509725252c8a9211553c466895a7612b4ed3112941c324788c13d407a908949e2428ea29a2569494b14b4547a88a92b4c427c5ca2228e898958c955456452a0e2968b84f9552564a52d1312862964f8f51ca555353645f0850990994b455cb514a2ca66842972788c108516c55d2112d42455cc92621595c45f57f2ea484868b8a26356969550be124a393513d4c42b4cd0e1886958909928884f852992554608e51572e410d2b0a519c234ab3644a478821a562b2a588a99a254609130a517236460a5a252365313d47f)
(k 9 26 0x1e251498833a964f4444c124e2141e4770728728988892a3348891e21caf94d28213ea485686d3325052920e26c558a313b2044a89494130444440a7a33464c4ed2122652c668429566483086495a192888ee358988770fa514a08c91ea0c952cc68c1256255291aa3351511506b192184409722cca293115615a788359823545a8cd13455c6492b0f5574668974245089e949226192468479822b44f8a513552cba84b4ba94a908909294c44383c9491ea304b89553c41aa6092a1923e8648a5334750c9097424308a489e99d26a519425d414650a960d63d43b89b11a5687f0a11f4304490c9294428428c12221f45288d1e4484484850f53245097514917448509182252988a1a225c81d43c83d0fe9589b0b65d4a587710a554728ad0b22041f53b25419290879334284a58889025546a8c1172484f129c4d4146a094d51c949111562cc194a091514144c8487d324aa86997207952c9f02ca82444919151823243c8ba2ea9589489594a4a8a5830aea29257ca10a344c5986d1133c4aa8ee12928d070518ab2344284292a25c2e90d334d9))))))
(br 79
(br 131
(k 8 26 0x28abf93b4b4a32b23245385197665ca18cfaba15959daf58cba9350bfa769284aa2e2525249a9832d69e8a0a461171e22e691ac6c987ab7e2462929293563c07d2bab1a5648d5f22a04aa8a948c92ea3449685193b4d4b0891a9a25aac9550c0aa24b42e86b29a5c4ae92350c28c9d95f6fcd789aafe63c0ba3e8a70d61a4648750d92350d13d1a28a850d2945d8716d030ea1ae650894b022743258f2b2256a4ac63268b9354841a46c98126a2e4564d103046b0a6292479b21b25c9350d934412a6c8b61b2429461466483492d5d428c9a92b2ce0a6514d93c4574b38afac69086098f33e2be2692129a4d44a8a510a24264a7a2521e45d92d28a3046c97f1922e45847d28527)
(br 139
(k 8 24 0x3256f29a9d8a4a8290892abe24a454868bb284789012ca296584b296d0d32c621cae8ab2da515494a4296949b23d4292908d95d45bd1307aa4a29294a7a2964b8a592137e6bc5b8a1a8a3d4aa96f276c38525292aa304688bb3164f48987f1412524949e9132aa535a739e9685b9430a29429482994b1ea6c98b0ce3c4969494d4454454aa9cb14e524a1987564bd90135e57c94afe07517c409350f255417d3b2be292d79452ba3248a961286296928a0a7a40489a8e11e5fc298d24e8a15243287915a4f4bd89eaca52ccf83a89513a1fcc1068ab26c8929ca2fe5b8b1aea242194a593d4ed9325a25c8994749c4f46c8f10ce4a52b)
(br 163
(k 9 34 0xac90130a5854b30270cd58a30b99514c43c98126ad78d71ea524cd8969155ec5590916d22a524b0a7625ac595d17b0795cd2517b14616c298ab14e1fc2713d50c2dd670ac8438954b4c2a1a3d4b090917b454425491312829295d1512aa664b09492f662ce18a5a4a9a85844d8be50d675fc5cca58bda62262869b729a50cc3abe18763cd593148c52cc795f2f66989e92324a52c989350d614b0c2a5a51b1e48c3f86710e1ad0d12557448cf12d6b186c91104e1fc3c8f110e2d29e9bf1a66bc9682face5152b0a589d9b2404558a6ab23243f84e29c3a89916e4f4afa4e0a328612a9e8be49ccb8d72ce4b85d44ec96951444a096b4ac4ad6731e58c4f4518854942e4bc8d92d23254b0951874f4a5a2a25a18f4957b2fe2ac88886b561b24553b28661d591112ce50c3c4ae9152beba89e8469189193b31e1d44c95f12e93b3e1592225457f2ca5149e9851ca5744ec5b22a1fc5d9251a667c4c48512e50c7a98b2ce48d1310d04454d4349191514b504ac97b4c45655d10d49c364e515902749d4902b222454d70a584e44ca28751323242f8899434553b14314d575671153d44c47a94b10a364a0a4a1a61ac5d8929452464549385328d2b0790a315552c2923cab25ac505a726428cab1552b25243c89b30a4ad7112b2b2b289884aa1a4aca4aea1753046b1231314454d10104a5286882146528c3c97315aa18f54b56f)
(k 9 32 0x5cc52c52da729a44c239bb32e49432eb78d708e04c4282b0b61cd3b1bb3644389e92d16e4956b37e15c3f8ab09c5384353b16150421c1e410e299022b42046d0cab1a52404de9ab0ae4544284d12a2ec4e8e529a053294d90a0902608a49a2a5878aea1a23045c8a115a15a3f89d234494c909c5f45092d24a5956b12d44d7f16b4ac2545b8bb0b752d67053a7604e4797b2c65943f9831411d4b585363c0f11b234443a765ac3657d0d92346482990a11a5b84e1b2b394621a5045584d2ba59c958729090fc51abe264172ac8b515a1bc2924687d1a24f4cf9150ca174a086d2dc2762847296e454399022fe2ac94a6a0f252857d4908716c368a622a26a5a899156212504a50f11944ecad1ca212284d109094259cc11d412a609095ac192424324c121a65cbf9611ca4848f08f2b4b594e27a5182392919235c538a51564849e8fe0552844a8a314e3247890a1824843e87f13221c898950b74044f5672d6344518908d11021c49889513221c85274296528b90f221c4c96b0d9a96179a707563c26cab2de28251852a7659c434a58a12ce688b98c1a9259d9914157c565153659313d2ba63c519632de4c45595f09b27a65d4d17d515230a13262123c4264a129ab58d927628c97))))
(br 175
(br 55
(k 8 27 0x29227a27a918bd96f1ea2552b2ce4ec28252a4a2466684ad3d04f334ac90d325470c948451c98945282a68a492527a5ed9325212a1922543c8a70cd2347717212a4e8948c90f2192689411673c44a8a099a4848509d304c190115a4ec9d2561dc28c3e982292b195d0e612ab98d7163292ab88485f591484358871a2c9890a1a192b385196927651c56afe212668908cd2120d64e88707c3043a9e248c3448493b2624946692129a294792845fcad815ae61fc918b35ac504a3929192404728b90a32ec3999310e0ec6b87f2ae2cc3045c8a113a6148f365270c11212b25bc3887d1a213aa086b19a648671412b45c9511e2514454b19712ba4846b8ab0ce6646995112a192608f14a44844845c9ae55d430509022ac4a49511a24242967064902294be8ba9633d49d946958a193d48c2949d8cd2ae19a9392336507)
(k 9 25 0x25208545c9e92b212514a88b35246686ba4a2541e4959291e2544849ea1ae2ae599b25ac29629daf0862b2bfa8e292989232ce29614c598ab2520fcc98ee07891a14e4c94b056ab8431822ecb3835afe1e40eeab92a2d66c8158ad182214b3053aae3649d05990a4384e96b0a51aeab8a693878878a823045c8d128e1e4a29650bb1ca6c90121243450d230d9454495311215c41ac908a0921214484a10f21dca89471b231280831a1243445c1acd728e36459981454454a194b27a604a310724251d3b0a148cc9092a8e3644a92326448cd5090ac621c9e8d596352c258d32f610c3b9234a4324608991ca14c438299721925d8d115a0d613c438b32760fe1d4991463442a8519e20924ec791dc1e4438e512a174868bb14ac1852a4a48c14aa48a48a3324ab84ea76254595411e22d4850c90a48c958c848ea13c484a096528a808d08d63444851714d3041dc9e961192a58a38bb0ba5386493a48c3250d0a599248c9e8d50ba51cc2946508528a58d62ecb98328f228a519290a332414a518992aa839b29391e12150c524ac828d7b504688f12021715ec80a7a256a1a8e282404ba8791722644a892ab23982da909012e260cbdaaea58484a1256c882752111c5cd0d12548c2f668d7b4aca2a8e28ea58470e65f44697121a454515231722ccd90a88ba1571755913a25443941159644238b30e69d82ae9e9510b7a56a094b2764348aa8e3c4a4945594256435412929884c52b1ea4f49094153448c6b9312b2424a49aa4a44f490890a922e6194b0a4a0a12c6a192b4a428434a8a292495591490c94a4958b91822744a8d13d4264508ab0ca254668aca52344d90ab2964f453a8e8b84eca49513244a84553d0a528c28cc90f20ee28d2108510d4844b19a958504a199227a958cd45c2765441a5573245289523c58c4a88f0a5484669592ec4f4aba46172a281e5431822e49292b08f4ecd741c5f))
(br 183
(br 55
(k 8 26 0xe54b42ce889592c244c4693129212a86888a2a2124c4d50954ec55c9899a32428ca08b899a44c5588694a92a8e0ab0c92ce5ec2ad2328c3fa8e2cc1f9914ac4c4bd891a5a3344b5672b64eca0a9a60ca493a9d9b2424869232ca344608ad17208e23cc90576542046d109334ba80fd490a11463a91a0c2a922ea9d9462923583f32a1422088d1491b46556b18c4b4958593c42ae3a8c91e412a559833545d4c18b91a239484a261761a2a48899ca594868cd12d5d4c28509e2a6a4e0770a3585490bb53491856a8a5ac585411834c47283b8c13062750d4a4644255111424a4ac8b09892fa50455894b0a4b44b52b1a2564b5911286a49311495344acf12469085040c95058358c8694623c28cab22a0ab25cd7129494ab82c8ad2ae1a46c8b285d324aa92d081254b58d549c524252519752aa55c90b063c86ba9a2a2534aaa461721e295a8a3064a4b894d2a25145cab233507)
(k 9 27 0x2620e4959a719a504234c91022945fc273ae3c59b1923ba922025d9832561a4668b916612abf82f12e2744296e2021326c8562d655d130a08ee0ee9492b2465ad2101dd4919a484b72ae5ad8f49ca894b28612a5ac918168344772222ce568298fa6149910a2e43588093a4acb71af0ea21a29a960be8985689b11144cbb05da2658c92a860532dc9707513205316c5686b1ae3647a8bb254648d10ac44c63156a38a083059534e9294d14d44444d150a54c44e95b29228e4c54b0b724669d2d0434ac1324d89d29656c558ae0fc948b32423385fc609554b49282f99a2e45fc938f215a51cf10cd4ac24e6c94b29a8083254b4a417d1319148464cd745c2127282851127622a25a51a1a394435251255244c88892d2544344a96a24a142b889929a2e84ed491e40feac8849ca9191129a5550d22a294a293b1924242e9572ca3d4569850bb4951313b282aea8e2769098307e4a42049d84c4c193b16116e9494d5242e50d1613c484ab214d16a4b4918bb21a505595d451cba92d44c16aa492d13a294a090d3942b6ac89d142504c194d5ec5d5970a3306c285d55d2b41323c9a22ae3c43266b9572aa404ad9595245a8728d71762b52905648c535314844245092122630451d012aa1329890d0bb2d49549c2521634a46b8bb29a2796d226a58d128e4ec29aaa9e249c2dc5a8949362b42e8a68d6294388a38ad3c444d0d176345591274048a84559116a908484294f152c808d918226541147159364608ad226404aa90d255170b72821ac5697522a282929512f655412a6ba5a4345057117d25a5046c8f531e554ae9572d21948a96513248d431412864b58322e17635d4541c8f))
(br 191
(k 9 27 0x12513505384cae686a6234ccf9851ea424ab8e52922928a95d0d94944b56551c28e4b54b316564c39b3306b39932c64a421c1e45b85d2822941589d28e55ca68ab09b0e5214870a62cd4909d44c2b4394991aa3045a8948808d115a4c87e1ca528b193a1a2b590d0870ac0ea52c5c8b6298a48f125242884a4a10e264b74b41a2404868c14b4950c11921365c8a51572641f82cd132acd949c24e425472822ceb19650f2644c18c91410fc9496b4ac2029384d915444a19310e610a868a6935574365250a0a4e4d5673343c413a928ac92d524608d51e25345aaae5748a82b4f1113504ba84a8f1524648cd49c344568b924a29c4c8793322d4609a713a2148689aa2aa1866a5612a2744d9130d9175254aea6a8085a5272ba61c43a528b8a58455310954b4ae9251311715647a9570d91594445689b14a4d47a9570756552d2ba2c24352510d5354b1250329468698b2ea56c219651a674ca4a76a399130626229692a8632a534ab93b22a2847a90152cae99f28269c429431ca3c4c596551d1315d64cb18a38264d92029a86c8730a5192b093b0e530a5dc80b4e51c5a8d515926a5357d2ca2023044a85917651ca6946a4869c6493b28e5954915a25a9a9990ac292ac9912ca2aea68a136a28cb0af61324d44d54744c4c48492526a6dc898b55741a71a44b5612fa325495d4274968ad2263948515518330aa49610853442c91315a78860d610a3292988648ca69c4c4d1099292a693b1612e678895435270a38bb2829685d9b22c2808808c992725464a9212744d0d1755741b2baa2a2c65d5430608b917689a4a8b826c35c564c9053394178875245d8b985607914c6d22a254b68a72822b49d814c3aa9251a4e14949cf12a250c7aa5247907)
(k 9 21 0x1010f23940d94c4a313250cab8518aba924f432509494344950994b54709884ba5a132a58c91e22ecaea8e4ed1107548c2624d5472224048498b1e264cbd92d24624672a261152ba25a9e8a4ab26145aa7648cb285093b4d41b5130793c41b4788a517234460949434504e510113d504294a084d13a3046ab4e9e8a0873254279775242923c8a71b2ac831a763721e5350a721a2946a9410b2304569e24ca4e27604d9aea48a71761fc808aa9e29394324662cad9112e290824ea4a763448693510d3c4a88baa2a50c4b4b8a422c691a0e13d079324524d90bb4c478901060a82354511732fa69c5088525436458d494ec254729611353250d49ca89550e544cad9430a4a764042d5592864b5212e2445830968b3043284568c116a4a8c92c2494274494ac98215a96a2624a364791492e41a4584d914768c44c5128655486a020fa66c8994114a7884e8c117220417439a924b4809713220ba509351e22d43948089d2ea3c4a548517))))))))
(br 135
(br 114
(br 148
(k 9 22 0x52d3528a4b4298b71365cc9d9492c2294b90b94ac13e4fc959724b4a48a72c2518a58518519025b87f2ee2942156722e49cc90408a552cd9052c9fa9e4ec35902ac86c92a24a2a2648d90d22949399725a5cd2f05190229ca687516613ab084e89f2946b88712e2b45a8950d29e8b79490a291f2dcbb84f92e18c5651752c45cd7096a5ebd8a5ad629252d6711f09329d5f13b14b09eaca7e29647c6c91758c13d13c6907f47c23e3fb3213e4a96113d32c1d4b592e17b4f4a70653652716727a5649f8564655244fd3b09916c47d4b0d21726c82e44f2c249a9e12e1a48b93d1b229cbd9631ae9584f8a32ce2ccbd91724e1a4af94f11f1fc4f52b1b2c098228a5244e8870b09029e89525e52c4c82c2a792f29249c9f16a2cd3b0409965389d9a612e9586094f04c94652c650a62cc958b747c296408a714a13ea293b2c25a4518c129247c59860a564989d893a9296a022761cc2dd1f0a718c5999105bd1f4ac69a9e27e4797b2ce45c4ed2704ba2e4fc93ab209323c5b96f2d64d49d95120296823d4f364b1)
(k 8 26 0x3645c824c3587f404a589523e244a68a2ade529511592c42c42c5592a2b08b78a8962594a294f0b147c8b8b52ba52d712fa23452cb092f2d22c42b414a6c84b858a4e479453021945693f5846995d5645257d15d544244584aa8b114a0fc5653b2922c28b8611ae6c94b28a264b904ba02518b54d42c4ac90124e344cc94b2fa2b2a298211f4d4a897d2ca584689171352c45c8852de4e85844d42b80baa2a7a9392228a5b8a315d62cbea9213a3052b10212f264b910a2c26c9172de6482e49e9b90d2a49061d4cc89110a304598a71465444393d0a48b93255f13560c5a8ad286ac8364c926a4c84bcc90d24e8d71515142442ccd9306be8a891a0e6b8a4a2de13a545452ca4fc9d92727a554c09011275840732449d3144a8ad16a5244b88716128aa68d912f12f27a8089793d49c4f565302528d11251ea344c093b1b221c9f95524e28a8f9492e4494245454ad09))
(br 104
(k 9 31 0x4ea7a12208d24e52cb913a19c959153643a93d12f2cc274cb1922846989515a08f90e408f507e51a6a146d388ab32292b784385da921721580ac871822b45089565461c3f09518c2e4439061063982e45d8a15c4ae83f0e647c95ade2ce21cae8bb13d454ac87315d11051a2a594aa92d10a45c4895126a4043a8d91a61726089527a5649904384c9729a8a30a332c4057d09919c1664c8bb13a2b56515945cf108896113f4b4872be1d44c84b05ca5e222989432769a8439aa25a2b8c905ca6a28c4453b2be2c464a2a0e628d1f17b68c28c630ab92f0ce4c46592d5ec9d82723e28c4713e31653d1537669c3a92f1a6bd82719666cb99b7296182319430ad1463243a8b11764549e89f87a1c5a30b89765245193f4b4304699322ae5644d8b129e50c518b9a5e2786aabe3469d91f1491434d44c5750ae4042653d06b176ac89aaca2b29695f0ea25e6485ca3e4fa8e12f2123242e95955c9691f1623c4b3019d3f15a57c5da6232458815d7b5dc13c5d8a307e9a89a966cb8a485c8ce8695844a8b08ea9a8599322c52704b4bb13a196598ad12a9a93d1822c46a8c945c8f02ec508f1122255475c4648b7b0624eaf84393d0f125e9a95f192354358950358c63544393f28c8f13d02b93e2c29392b28c598d918233478893aae9d85d93f13f28cb11bc2aa3057127a2b44a92d10a14b1465c9272a24f4990a31329d83fa6a2e25d89aa2e17b23d01088ac23082e4a30fe6484d5611d4264f109522e4245c87f0ea6a83f8959722ec28c9911e0ec4a962136264cd0992ccb7)
(br 89
(br 75
(k 9 27 0xc9a8a424a69572a21328898517226cdb8ac9b22c25b54b12d5542ce94a9e13164d3b17b45464d1f0c12de1bc4c4b7af62541d42b0791cc4bcd929e2024b4939621b74bdb313b60c5bca796e9584a4d92961ea3652f08f2544fd3d28a3546d16123e25e9490e1b23d4b28d52c2554c797509e174ab93b13d2ae958b13c41e40915647513a514808411724f4959320ea13a3043a92518a1b24c8f20f246a5224ebe814cd9174024bea221674f498927127534f104c9b21fc2e87511a438285290ea3146c8871224a827688972254b08f163d490b12022ce172a793f25e2345885392621d29081174264d51593c5170254b112f314d928a3544697557421c354c11e22441aa439722528b82e4811742c8978870c61cc8b86aa0209e9488f04f1d44e9325a8212408d924ab08959e2668b884993a6744884b4d90e24c427e8b94d11a24c7f0ea1324e9292c42754b1295f419c8705b8b13c42c49d2521d4939b3284564a59110ba6a84c92b26249c29e5893b096962ac8b3a226c878b3a2624e89f0532dc2754b2e411e5887a29621d4509d32c444a894509d4c4aca5e1013649488711a174ac83f122284a28d52543c44b4b913a12f70c931962543a9292d43c42b236481664be8b512a4bc2a94533535)
(k 9 28 0x1170e621c608c39e20e621d930751744a826a968874bc19c8527647d2709b36412a61c9f91764c2f99704e5ec338a613f4a4a28b924e1b2c98932c214c1b23052f17c59d972763c44d91f29e52c4f09504f07f19c7923e4eccb08096a1d48f92d08096a1265c8c914aab864b4e5143f99715a1294bc5a94b2ea9383652f5744289391525278878929292514468850fe55c568a519242496a7a24e10226c4f8931e43791106e6086c8c12022b4888d5254364b101e2938f21fd350de2542883711a4443c4d50d92c45293a0b913c588f114b1b24546732e3043fa7e0f52c45293f13225a6081e4d919c4289d0ad4040fe404568b92da2c4791b227e398a510a9485890e182244b50204468a50baa7a6a0c41f8b52da3049f94510a24c4d555292788948588a48a66c92a8b91e0ce1ea45c48ae670c1b84f30661c8f87f08e21ca78c10936ac2989524e95a224d45086f1722944087f1922ce5147924a49c2e4912b213ab0888819da724e3c8a11261292761fd2732c27a9392a0bd491a724e2e894850a968b8a4b023029585089d2c23549a8732222e51504f1ea5895d10e13a24c888f50813043d4b13c41e40ca3ca5e13c4987f2b21744390a5389492d04cade6a48a84693a17d52d1114d12f08d290793243258f27a6045289783c8952846491f49c3245d5244f497a562022faa5a6a142264851312964445297110a4d4f109a8fe3c42582b06e56441849a2e588872ba5b84448122e2c4262ac9e2364cd))
(br 79
(br 139
(k 8 29 0x3c40f224d2926aa584794921c275430912147a8cb13528419680ace0792e4659152525d44c9011766c852cd949409d4d4929291421745da966492b0cc925524a28524654a46c8ad2563d457d3f1a64ed2f04952f3643ca5a5394e8098b10e2ec4189b0e22b42a8c5149294a7865a524fc4c88512e534b28f53025645089796a34c96a7a0b38b2a929791524a2caa585315a4ac508aca9e14d1e4933022b26585bac65f5290f50911023c8bb3241e45246522a2b46591a02eca59154f4c9514418b514224c3a96525a3c45d099364c11490c14f4b694510a554a18ad0ad32c4bd2b276132968f50c14544a53512229495)
(br 154
(k 9 27 0x938a88a69464085525a294b91512d46989512f12b3649d0cc972508aeb1618c2e42e47313a5a46c8baa761724794b32e1725b8b39610fd1112b1d43645449d3025744894b404444939320931ea32cd09614c4b396514a5e41f9812a24543193b11f5646995d1422025da8a13b4f447c9590124e5192f15d60c6c8bb324a296b2c65194f2a227a6492b0c95748a880a96096b2693ab213a4c85b8812d42e4b3a22296d782d4992542f93f01cca32564549e94b0d2254811012d48890e2022966492d2562e44394e27a59ca113d167404d30872ec49cd94a421c978b385390e32c49d2f19424d552c23364bc7912924e59c6585b94260461c5525e2ba988488b65a4aca7a19616ea48b51263f84392726c21c2e97613659ca59473644bc4a4cb1262dca30b90a5364f50a125e10e7a94924e3644989b14e9584684e93213aa495914a2569d8cb14b27a8a92908736421ca117cf102d49f8a54bc19c5d3c4b08b91514a419c871012544c84a8b929e47c6593b25221c9d1b216e25659c7a9274bc4a94b27a28c790b7129194959114b497)
(k 9 25 0x4f4ac89114a5acf117252c9d82b4b947cae8c91b258410ab08b51a63046ca5a091424b08c12a2a2829d1119624c5295d05aa227885399231670d8716b2b258ccb8cb18223d1f16b34c52c9b1b24ec10e788d939215c9d97b11e5ac4a9b734a34ca5a9e29e29a5214f13a888b9182364528a5a8e25278a6229632e9785a9432aa2941fcb91963644f4f1122b39612762d64a54f17b4c49708886b27a988cb10e28ca38889ea364b28c92868a82952f15d12959ca892d404252b394342421d6107d15a2148a93a29e59c7a915222788978c11425b9751221811464a56714d4bc4c4f104f1a428c570d62ce3c84b94a5c85349292e6c8b38d0a5e1e228c3392922a888b38962222e89784a4c528c534f122ab88cbb1e23e2f64b96e4c859ca695f2c653c8a8a34a4950b3a2224cb28b70b1ace47c9d89317657c5ba5236658ca1a8a9e8b594f27a6489789787a2ecb19652221743564090e07ad984caea5f4a185731e1221aca5094a5e50c6098112f252789151761745cb2e1254bc98ad61824444892a16b09cb70bb324a74ac1e28492d1364f46589ea525844445759ca594f2569f88f2764549892516727a8f847d67062a524bc9588711e9e8889ea14cdb9312023c4a317611c12252c8a8989e24e8b39a650c2e89b129304479d709525e0888e6324c29310d64547893a2541945152925a534b09821e24d8989ea22269a7e22a2eb4e1363d5b713d2eca7095252534b75245143654d1e232527)))
(br 74
(k 9 26 0x970b734c544bb34a2148a8a34a4938d719a13d2ce25d290ea164669273044889484a4979452ce50c2989e5d8710a7a52554970f235c4289124e4e8d912926411e2dcb114b0b70712d4b10b712e478bb14a276699270a5364968a32ce948509ae5141ccbd94e28a4885eca794b4a4a89790ba1425a836976332588a79511764ecbc9572aac589114d17318c9e9673325d42d4995246ca029a834c538a34a434d0108f20250c668d6244de93b2aa63d590b70509468088311e252698d70fe12b284a70834fc5287117656421c911290626087aaf2264d514f07929e59c6ca025b4959432aa04ca523650114534c9f8cb322a485292216e63c529572f2244d513d4b425a1d52912924cc78b714962cb48991aa174a3894a0250cc10294d74a45384a53d404488949824ec2e8d50cb2025b98f28e29296b4e14b4a4a48d92aa35448afa29e69c4e97d33a4acb69752ae174a393b2865549e89126a8aa2e29e4bcb6894a2a274af94b12255ca393b1625541a4a494f146305291736649684ba92554669752dc4b56717155caf894a2e222528910a5364938889ae28a4ca560c14a54d0888790b3982948932aa95894b32264ba97912252cac9aa25a0ca9490115a5548f5bc1026a96d0ea57c244a2a622643556f16a1772ce57c6ca5e28c9fa521aaaa89494a0b73552d1112de2657524e3342dca2a7a52509)
(k 8 27 0x169296b096f2fa644b294d2b223c9fa921745688712e2e45bc92962292968bb1a62d44f4958b725e292b7847afa2b44b89d25a5345c8b52ca608d51250bb16a2925389d07924cc115a214208c91962966c85a8529b22b44c89b1ac2d46cb220b94bc6c9421ae57d2b07914e2b46586b26a5cc698c516a264428a12da2953d0b560434c968d916a2744d8ad27a16cb290e17353c305811814ac928d925a58a522c628a14a9a852a522d4568a496e14eb38529624e95905b90ec387f0692441494d49489329c27a9496e6985b89a1ae1e44985b11a1844b95d28a244d595912761c4799629223c979652ec6ca0201fc3c891292a79155c4298ad28a24c6096d2022ec8f1490c1564b70b71ac23cb1a86322286b297b1761cc56983162538938d50b513a164b11762b4429455542c69aace26a2c52b19926a52c5253f286514c38c11354ac5693b4bcf11591962849597d2de454928c91b25a4cd))))))
(br 107
(br 105
(k 9 28 0x9089f4a4be9a752d4f26218cbf95f28a5bc969070a117229e948beaae21427d5d0c64b4b79454bc9291328e234254d912904f9263d44b8a716a2843e92d3042e83491a0972ecd90a1594ab84a4a1294364911292e49aa560971b29593204852b2624093b0be63c4c91328e55cb794251477094a6a594a69412fe4b4b795f28e80827c8105316e1292852f2fe25e9d89e13eaf8bfb0e25e2dc2792d0c117c3712f0be33840497a926049292d122174a393b04549530456a821ac898a55bc4288093b2962143988d34e64c4989115a27c7709793e10617cc136417c538932e43045fc294b910c2046732658c2f95f2563fa2e0b286316a4b49295b27a59d294bcb094911e2e4899572b2534a5a1225e4ec61cb793e8885a83696e5049a8910ba5643188525a44413c5b93e0654bca70811d4444a594a1dc45c6092a13a6ca1a25225a4ed2112a1d44c82e4a5a5223c4f9262be405571ea2523b880922504428928a5a528489294151c4a44291a17653ca39572e21c44895120244c8490d24a4d4294b9364e5)
(br 93
(k 9 29 0x5589691e13508221c428b1a82909871b2408909011b4204911354c454511111226364a698204e9270fe234a2951524529023644386d2624d52b1aa15124225688a924d4388a51564b40492ad49149274a113151410c60ab226a485791010d207735496a221d4444a114a488b189a91e2143f959136444608a53649504ad112544bc8d2c225e6a94b42453c3b84aac63ba9e25cbe9930de4b4af823c4a96e6956f4845294261c4b52712d30445c9309518261d2b2ca3d43044b52f44410295a1215625e8b87f0de1a48895914a26cd904a92d52cc39274f449c12a14a6295f2fa2fa8aa42304a108e2623f8710a52228084a9b259441090a0243a5206f13c545110d23644988718244cc390914a5c825eb7a22172a39170ee15113a808c152c938838a52144d48892b1014bc498c113a48824cc12ce49c52885226b2888a5a094982584809592a22e42988530e49c2e9130ce408752221fcd94341b2948a52921794844d8c5174a082798225e4a85691a4f44b5132120d92945a89d252808388c11d4e5)
(br 147
(k 9 30 0x1014b46094112912f434d905aa428486594e1564d41320ee52a5e53c4f89b404c093d2c22d436465a5212b1d5090f22e4505251292829085a98220263ca739423c4d45588f0ab5044f0794ac9485585b2824f8d50b515635495275292de5fcc795f2aa53ca388d1aa534a08592ba4d45c93112a204909091920d23943c89f09f21a9684fa7a14e408955242744a4249250ea174a390d304a6856922242648d50c94d4cb0e50991923545cb1eab8d59634ac1494a42050d11735498894a425ac329152ae32c9596a214648ad1dc0af9491dc9a86323cb594a1ca4b96709e3044d89f21a4acd91fc5f48b84e9922d429c5086a93a4096b080a92174275210fe9a84e8c132c14e9090a0811560fcac88f1722d52155c4a49aa5a22e25e4f9b211e25e5c8a712a194b09592422e653cb08c1364428cb4342845394f172424485571b29582650111a10c64897a123b82b4a08d24d44a4a08ad24a5f4b08711dc428810b912f264d92421820fe408ad32c3645691a728e609926a55ca08c921248448a5e0ab13c8115a57c5d4204272be15c4292d0910f26c90923c368a704f4a72045b8a115a26cc10899b22183252141c0992d4a594f242205012123045387925c21a5a8b71923043f0d927a4d49089b15a22e5a8fe0ea3646f0b7097956304529a30661acb38cc9092c6208b714e1fc5686ca0e57c8111e4e82d44ea02204428809220c66087f0431675153d05aa02a58ad8bca028b88088d2522144e8c116e2784f50125a898274812124b4a48ad136214270790432ac2951336416a9484894a909ca16e2944c8d94ac67)
(k 8 21 0xa593127d292122843651322217b14c948528ab1dc88a42222484c14bc3643b8de1fc848d93943c8a5855a5e909651aa242888ac8a74344847f1571aa2ad4312527d8f18f1714348a92922213690b3e61c48436450a52504252a594a1211aaa5af624229627c772ba2656f040a4288a9e1022d45288d1aa4549889921a1822e5290762529a8aba860c1484949354ec4a44f9b2a4825e69cb489b1b2534b0a1aa586c8a098292860a2a424a494f222a38608d929a38690a5618c4b41cc5a8c104d2acd91824045a8ba0d93949d172354b2a5e67c4ac9da9e29e29e90a861fca590d14327ca3ace12a36507))))
(br 131
(br 105
(k 9 30 0x9591f15a2dc479350b727ea78aca5e2c6be8ac99a11e8a89694916a47ca788f5544acaa8cd1763a5610b194e28a958a3a3e2b448856955122908278572ec2d8588a105f4ac4890e0a717c6712b1762d45692f1475cc932c49e95524a5ccbb96d25a2144996f2b23345a91f2562b4a283a8be2446a8ee17647c538cd2561e2a289fac612e528ad0ce0bc1764090e3184fc539e214e948d512e1f8aa92b12d2c4538b90b1a9e555210812b4a396e8b84e88a89929c358671222b4588a316a2424ac488ad16a4982f8b63547a86f11e608908294a128a12147cb125a56caf93f12d21c2c4a713f23c47c4795a3d52908f9629a89105da5209718aa29734ac58d210e621c53c9a91e28a8a98f08f55ce9093354950294bb514498830ee564b595727e56cbf94712b454af86711553c2549113f58c479550de494d90564912ca5a4514b94bc9f8969b21154856317b4944fd2913f2de4bc9a92d28a3652b058aaa5b8ac845ca153c428589b229c3b8cd2c65d89095929e24c514bb1b21dc8f434284519472b216e3d52b0874b421c8b93208f4d51f13f4542dc868b92c4d1)
(br 93
(br 79
(k 8 23 0x8ba529794718250ca4ace564ba91525a4342754114134458c58cd10ee2d4628b928c514274f514528433a6a2c61e2a0b261b24a4a51632865048b851a6a648a68c7ac64b4a895922e32452a7a15f27a9585c5172e6544b58a326a9791f28653c688b3a1a455870959410b26092d0d25345280e260a5248c6891511e294d90d943455935254294ce8949355143a858d294541891f2a23244554f12664cb69593a453c6725657c3052931e28c438851722545255104f0ce4e87758c4b8a4a5e2c6ac93525a47c49a422c2514b594f2b24bc9e8a4a1a1563052112d21c61cb1a52182534c39232d65f4ba9552b22e497945282748689874d42946486490a29c3489527527)
(k 9 28 0x2c64f49a9430388d24e97b11f4b4674b7a562be558bda5e3345852712d12e608589912fe524c192b2422aa04f4a54f24a28e8f92b286515631574f410ccd0cd0a110d5f01dd6323c6715924225a6c8d5292324338a53264ad7512d2f60b891e57d8b514ae92b27a524c194329e9782784d89327a0dc5696e4e80d25ba9e3643991f1562b4338b13045644b52961c4844854f14930653d2f14747c28e278d91b33269791f2923b82dea2a5e9582854f1624bc9593a29ea192e8b84b89792d2560d925c668733a6214d19430ee8b94723e29eb190219caf84ba4e0fc6304d4182b1abe2ae8fa425144392725e408e930e5fca708f8f53048b9152f649ca6860aae5249689d15628225a6748f94924e948cd1ea11ea28ab1d250891095a520a123c8f894a5a0d2ab89703f49c48a4213a558e92c44b428447a526c8968d929428a749294d45b4d52545144a4bda9e4b4908872fe1624a46492114953c24cc14bc25d4325633423c4a52d26a4aca2a4e1272569794329c18217296a5e4a44e95164c2b29492d192584a19511292dd8712d11725aa18a72ce294a394524a48cbf92b58d0d1752a2364b295d33e584c996d1025c47a94723d4108f2ea9a97f19a11e438bda5e25e504a1a1a25ec38524b28f51b25c4bd94723d6308f12f2c46a9431ea968284671824555f15f4ac4d458c771aa5843192b49c5245f4c588f4d4978d947cd1))
(br 147
(k 9 28 0x7486c8958a513f58cf103c8ce6086092a2f6978b90f1256b289f89713c4f4c90504c13861dc428ce3244a95515a5145c8c51b2ac93e0dc9d196314aa94f2de334528771e22ac5a83149119627463529094ac66084e9924f853aae13e4b89517247d210b912a12e5588613e1aa559a20af8ad13d3245257d09f53c6731e5bcad8431629f8a48788a120429cc91622746891f4844a91e0e90c95ec9f1421e2958bdafe10c5c8b08f1344484cd162255350e91212c4a48a764c162ac94913e2d4bf8a11821622196331a2e41829799213a292b18cd1e2244439592aa2e458a421e2958950ab344086ac9652d2514bf9492c627c648b93650d0e916321a2749e9670c66343b84eaaa2b4f12de3344b8568aa96327cb7a423246891f1722545b1551a226423c5356313a3445aa1a1e25c8788a6a424d5490588a514240a821b321c47a5210e344ad1d225a13a5892a19634420d0d01d52129c8115659cc10528f12de2e486a423446a9351d29582c497a1a52423ca114a6c82829094e59c7493d1a2214c91211211729492d0749022845a49915a2344b42e94a2ce9489f963484f10b93444a41ac3394247c969452ca608454a48d247c5c92528a2545290d31a16c3b8850c1344629352aaac84e9921d210a869b20d5a56a683aa6a5649493b29e4b93e3984b47525627cb70454c927a4d49788f8c95546082444f32c2944e8ce16e2e4a1484b28d92764b4bf846925162162478489b24d49694d1e20ee5b89190e5144b89a8990b18ea788ac96248d5515514232d211552550d0991b211e649a226a27ea08e91b23c4af878a1a9583a4468574ec1883b9611e42a84293a4b4274cb0479d2488b198217d4fc3e89129a4349a8b52422681ac8d3443a4c51721a20e24e8c51824c819c9d3244a4b395528a454c184e92d0b2144688990993c4608b912a514534914345052b0c9256928b19153a4d927ca3)
(k 9 31 0x4a85642d496ae28b89d33e4786f1724ac2c42aa978b8a5a5245c9472e255cb58694b45053532e5946a8c114a2e55913b59c4b44e8a3a5e4f81d5553344bd2b3c4505511573a44ad3d1412543a4aca2a9f860a3e1471624ac869550a52e52d3640754353f11725650c6a94d2ae326b89831175552d19a3a45651f29eb7847cd94943645ac2e2a2afa4f93d31a18aa78789ea18ac986cb662d6499170754d45895921a948244588ea14f5545c9021725548d0e92548689f31a5242d52925660452a420672e29591524a4a44a51f29e0cb13ca4894a3e4b453c670ee25a19d2b48427c204d11722c44c98209e09e9096e25a25248c2052d19a67465a4225aa19475bc12d172958b8a52564658bfa464f94723e6ccad94f06e5bc47b3e27a1f468895a5a13e9094329e5bd8714318357ca712323ea28304524e9129275211b229a4c82dab23449504387518c23d2129a4a44c86725648c4a8a536e0d94b494925256276c192127c18d7b04293b1b21ac6593e69cb7ace12551c62c9f1dc23c4f85b25a09e6596731e2145c8a3ade2de3b84786e378a193b61c24251d5f252324608478ce4b4a743429a688870b8a9e19320563081284534d107914a2552d15929219cb78a519225ccb4844852b08f3d429c9a9590a217c4ca8a193364ae8a511e0b2908c90afa428a93502a82d324508411725bc3e8524a72cab18a510a25c4a94f2ce21d294345349a8608b08a501792664aba102295a50fa3d4324cb1612141d4c54a452442a4212a314990950fa314970e92525c89d95d344214908cb29a51c958429924e84c84094a25c4a4c1172344488b393a6c8948d114a364429214b42c69483a8bf92631448ab22529a92b0a8a525845c8c12424d4e91293d4a089488f172504d91a28a93e256484cd4fca3))))
(br 139
(br 75
(br 159
(k 9 26 0x25ab097933a63cbb9a321a44cc2a6a6ac7a87313532c2b62e4898d92445998d55c5c51f27a14f0cb564418952ca47cb494b4d4a098d2da5242d5213a43649f1cf49c48493896a26355a704ca5a15b3c5352ca33413d3b13521c20cb92fa2345654134e524484a49d227c5ed2708f52c584cb23e35555062cb7aaa514939772262849d8913c45c8d3296292748c131a5ec9e8a51b2978a7a521223646a94912a554204f1252a18c294d31e2d49d89916235450c9e89f4d45842046289316a3549114e5b4c797d23e3a8cd17b3d59302acd91932c453a764a41e4770fe2527491f09123c9e85c95727a47c6592913b5c45589498229ea085891a1824c94714330a4a4b6894a9e47ca09b212f3648f8aaa42434a0afa1654a48f8b0a261569093d3a45f0ab0559d207920c810da15c3988d18a19460ac22ca4d97d23e16a2945892117b2d25bc3e8772ee4d452a5a2b66c89b23e34d2909a9b27a89e93a2c21329a9295043650d1d4e5)
(br 105
(k 9 29 0x14b0acaae2044f967226b782b12b19c1f9c70936bc9e9492b227c5293d1723a41d89589627a948959422f8630e61423382f8852764d4bd87118a2e4ab93d1941e25b8c128a314a489f0bc1ca4acb710e55c931422c49d94b336634178590da5b85edd34acaa8911ca214338c51762987284f94224c9ea420b155cd908308110a4f55712a1c43e92b1fd4f02f82f252b7967296c982c5571dc5389a8a294b53c2e8cd226494589732aa29e90832a5a2024853b1451dc4a53d1014ac254d547c4d49688712a2743f8d51726bc5398f24a55c298808b747d470a793e5bca292d07f51c958631b21290caa78e51723143f9260ac2dca78850e22546c98f4ec1f89da3e20c5387713c2c4504d923e5bc42853ca09ca284539850a796e4f9775c45c53b014cb9252aca4a24a2dcb7a92276b68a79832421b2bd96f2ec21aa7aaa2ba4a52b13b21a6691306c929394a495517696894a7a182252b889585d1320f2529b24ec9292d1494343689492a56453d4127a554364e55152f)
(br 147
(k 9 26 0x584c99852e6534ad85328e2e62424e8d9aea2eaa593b0ce18527abda5a2e6254c28a11364f4c151c7489b16e284c690127a52ccd8b7a76d586cb060c1aae9283aa024349e9293942747290d24a2faab92d16674c5583b3364ecb7b261ca3984d93d0d9584bb0abac2554e392535ee789d99b56c4046ad4744c8f193306df8b09011ca5f41ca3a89d19b31a5348a9b2ab8cd0b514a338a38b330429472aea0753945a90a06718a264599421b47296e16e23c52cb512930423c731662e54907291e2e4608a113a19ca397610a514baaaa0e513c1065a8a51aa3157b3562cc39996a7810a728632ea10a3f89105244f4044296ea79af28e1ca5d8b327629cc9b3e17b0d929455996494508508b710e1792d34661c2025949a94d29e524652aa2ad670791564847704769c2dd8314f0ce5d93b0e605250128a44cc6985142535675bd930830eea58404d095914a94847326352b08a6b7e1dd3d27c5140baa49452825945249a9e2ba89f1762c4948b90508a513227d491726349d14561c404c393d4ec554851553a4254c10c114f274d915526a968162504d9564b29452aa2e68086ca5229e60975106252c2858a7a2769089490a72a5e09f2dcab8b29411fd2b)
(br 93
(k 8 22 0x9d040a5e2921dc58a9e102ac8d24944bcd901a5751547f034a5a49458982202564a391347c2c4304811ea2949e8b225a5c858860a42364968772ea51caa86c9494042746091f11a294588a2a5a2d46a90d2542826097516459cb952c4b46a8f12422749499f047942244789991726ac428d953c6d0c125225e9690128e1622ac8694708f4b4d924a0b955d1f3945242992d23e4f8c293d25a59c5553528651c7889b2c2c38788a7a5e9585852d12d1625b858a562b2ab88f8a391e9286721a1744795530aa28d525a5dcb68acb66534a582e46c9595151f0822c52f0b6b0652d211292b2c98ba9873344bc9294744d6f0d90529b2729810d955c608609ea27a44d2d1410954a47a9611351746683394a508234d924425a979721594f43185b28e4ac4a4f50479eaa781f05e24c23c771132844a4b90c1404b112913e1dc6152d48455c4b48f25e204958c13c57b)
(k 9 32 0x50496844d4712d44cc995b3643c94d16a1229d8a117261451d49136478b89e2334b3ade2b29a9430771135bd5509689e106ac8a4b7650c51d350e6d784d46091e8a87298f3a45053d19327680823c3bab22029d95519a90841b3e2e2394748b9286554a4837a279672b24845caf63949d8130ae98b35e5ecac94131e554b9b86336d598110c485b50d92fa584ae941292354a28c49553c4668275bd05f615ab0912cc505750d5255831451e22d8438e60b61cd434d4504c11554549ea9e0b285c949202d5a6aa792d27a9580d93d5413945051313553c485550e94f4a48394d951429e5249a93a28264c9d9555145253d1628083b9aa0b9aeaa79551012749d9130158f23694513561c2758d25a1836ac9b1411067a8c13c4404748f51ca5dcb693b1b24952b4bc326295bd06e214588c1172554909471215cc7a874a7a5bc3a52b16f28e968d547c51c2c451d413049a8a38d94342a8a78ce1e4c384aa523144b4a50b898261c58942354252609722e24f4e90c12d4304a0a421b2668234a08f511e19cb086108244c3c93529a354508b124226d7127427555029c4a93a4f549182584a68b12421aab485a8c114e948b4a265e47485d4671821a5591291e42945391a26a6c84e8b3162a08cd404364a08a51432824f4504a52ea252b08beab2252808a1a1a4ed4f32655c2525884996e29e24cb689917525a264f55045a8a7a424ec4a49f0ce28e749015bc51453c50cf50ee26c47a524853514e141364a78b513a2e4a197d11a2947493512a4049d847a424f58f1591ea2e60c27a9014a44e8851351026c886a761b2a283052928a3d49295725ac28d09291295c4b910d5540a65c9294841b21b52910655cb69213a52f0514c13023642dcb114a485291654051f3954b)))))
(br 91
(br 105
(k 8 21 0x1552924043029493e1574b4749012ba284a293544c9e92b13533490813855c9313e4545f296176a282fa562140be80a92256d784d57b04d4bb284a29656047292b17221c3f94913c292a59451a24046695529a2e6ae9575bc484a2a7aa78508ea50962234358b928a142528be4942849d15a2645382747527c1dc139214b40fe5c8f121455d9358c2e655d3525aa38a784d54f162274c396317cc9896afe2024b56f13521c538434ec394958a2ade334428f105f34456809c672ec0bcb386e1454ac5d8532264f4b394f13c5bc6882f8b78b64992106e12c0f83b13219c274a70a62ec9f17b21c59c5152b16f5649089f17314ca593d14e44ca78fe978908a58b79594b49a96d16f4bc95a52172ab890a0221466840aba252214a485ca96a28949aa3451f)
(k 9 33 0x1e263c7292125e1b43e894a3e588650ce11e16229ce5324a49451aa43455d870594771a52d0788ee2c650865404bb14925a4c8509d22e41ca4c9491ea29249892942176b1858aae47cc1012447c8f27a5894710d4d43d48d14a55c47d010ca5146a94904f08323c52875284bb1323a49512f0771fc2943392f09a24c5885a52f2842d87f0a114a47c4a91327a4bc419491262a8339922ae47c4a8b121a23ce52ec176948a713222678a5a3a45c80c249813d491a4bb0ca1d45386723e4ec5c8f516a264c10608a11a4aa8d518a1243a8c912719c2ece515a3a45c8991b48104f052a9229c7f1724ec658f22b2284a48c1081324328234c1354584e515a1e44b4990d547c2ed0d172688509661421366489916a4345c8f12142f83b8ac88f12d11f0f14b423cc14bc928284c14856f12f61c7a93d09549c959132ec7486b1491764b4b512b25e25eb796724ebd8608f227aa393b0bb58c338b30be4f80f95b14e0a152414236992192728126a789e4092d1ea21419c870a589e2024a9612c62c43a88538e21c539674a4bb09f47c35826c1c313c9312126c2196353c428f524e47c0f8672ec358b609e3c8991721722b44a8851ca29c7f16617c9d058d353c449c4da022542649e9a20ce9084c9d2176608790be47ccd))
(br 79
(k 9 31 0x731e29691519269c749290e94bc5392104b4788ea574aa97d2c6bf8c90ee4a4d38e924207aa5abf8a4aaa57c1d41d5931dd2f62c36453a961d29e8b184196336644ccdafea7890829a528f84e8e51662fe14e0fd5f0b616a534438572c2514568c110a29c5984b27ab3b2612f3644bcc910a4b4aa8a72cea594725615a0a63643f58c5bca48b182d8a6bf94f4fc0fc2986b04e91e365632fe4d4a293f1ac749c764cdf827bae2923646890e67c5559719752c52dcf0ac82556321c3cafe11e7484385e16a3b8c914e2744fd4b0c111e9093d4ec364479660a51aca5b4e0ea5fd4f25659c4b464ce515a25a5a9750913c4364c10772cc13c9e8852f621c3b83b9e25386493d2024845697b1b253c9d1494fd2f1cc0e6bf86c9d24f49091337669c2854b0c11b29786c93a26a2765055509dafe2745097d33e66c9095f5249e94f2ca5ec5ecd909d21a5ec9e9211b2528bda269f8275491420ee6c9133246749c5fc1c45657f4a4af93d242a19af0c115509b3046894f4bc53d1f09b494a392b1754d48a9630a4ab258c4287714a4d4b698148458cf51254f42428fa2609a9caa58f528e4389784a4959b23249a93d514898a11356047a94724258d7b04f04f0e2348929260d24a8851ea4e8c991327a6fc14297b5e11e8f97f26a51c7a92b2c69682746092d192c1a4e19cbb0be15a04f48164ca79472ec9d91310e3a49a83a52928e568a615a5fc2b05d17c539a70c119c5a83a4b085d28a3648689d0ce2994a21a1942ecd115a494908e927a1731e2ac9b714a6346c92b4a451489a6a35e07c688bb15a02cae8870cea78338acb263456f0e924236468a7e97828a4a4c110e2149596f15a344748d94bc3b8748f114cd386728e4c9a61555ec8992929e524928a12be59cd997313b364cb)
(k 9 24 0x2ba6090d12f4b44d86aa96454264850e95943b85652d3c41e29691f26a4a4f50f11924e80ce9e87f23c1cc56a5a25423c690cb2045991e4bc5c84095a0d23f84121a4ac1a49916326c23ca10cb254c10969ca1f81aa788a14bcab85703e32c1f8ee0e63945083f21a5946592909123c8509788f0fe2947313d5944f4cb1652b43289b0b9282404e512b2522544da1a4e83b8a29ca4a409e7293a2da4e05d1aa51452a924042d8411ca1364847712a13a50860a5a1272552915f2ae23d7b10a2c21822849528619d6305521c58443849c814a4869720ce304478b93c4254f52ec282284588e924258c4fc328911fc3c83f8e617c658ee0fe8685d92a1568f99a090972ab9611291d23c48094129265c4fd611424085c8d525a3c4a491524abf89f8c615a5544289301e4a8a29294f45142ec6513c4bc8fa56162178194951721f897a1a28a3547889591f0fc9285f31e4ec770811422b44889918213c868abaf651cb187f19cd3))))
(br 143
(br 106
(k 7 25 0x2e63d44e92913252c9f90932e53c9e814e4a8994d44894230410aab9632925bc204974249a8b3a221829f85ba4e14e348710d32843c93d0d31829492a0a327a939329584ac9d21c648b9035a560ec9892d16652c3a9573443442544bca707f244418c512e808ab14a5e425c3695f1565e48993d0d2564c125252c388c91725d82cca70ee478b5)
(br 104
(k 7 19 0x5d82dd4d2144a88f30aac96549c27c51a5a4f48898b26a5f45bcd305d847a9a444c3ade06528d6709e4d4d78911dc23c5daee2fa2ec5b84fa4e334a58d351c5345989955c2ec5585c946264478cd29667cab92721c4acb1)
(br 79
(br 105
(k 7 23 0x8e94acab78409464b43153f0a515c970a56ecd39632961b24243789315a4047705364c1424ba2212e2ec568b54d425c5693a1295bca78373266dc2c6b7ace51ca596e0c2a525152f29c14a9794b0ae1dc9a9671cc5f57f0b728a4782b52916a29c479252124b40feb88a32a21325a90251c4893514d36425c5b93a106244a539452cc99a71515bc59d3f25651d490748372be29c4793f20212ec384f08f28d292b216e888910ad30521)
(br 147
(k 8 18 0xa68409b213136535098a6a748c51354944d44e92b4841d26c9420e95349a8ea3044c41f496a6a314524b313169c728ab24a4c89084ca9a848a29592de4b49089d4049e89690929a2e5650a4a7a51c9a96b27e64c514990ad4ec2649d8b664818a51a4226a29cc9095242b58b91d29f98224216e6096a10e5989a9b22fe1d29fa6216a5fca113115a324969656344d4a2a022764b8609760774049a9091724f46492110114d30a5f5211721b2a29d21d2ca83aa5a0524b45b84f176324c13941422ed6329e304c68b933a69c304be9ca3243057f26218253d0152529)
(k 9 30 0x32e1210fa51c9d95113a3648097129a72872afa44460d4915c3b92f1221a516725c1ea4f4971924847493b15ac9997256948598a52562b42b87734ea28a28b5182a3a7e19325e51c9713c0970573942792153d4b25a4d47a92b15a1acb92423a4988c0a8a554d18912b2444c793f1725c41d2404e5194ae888a9229eb38cb25c1dd931ea2b495ade19655865ac623c1ca4b97d0956146489ea921d252c3c8c1062a52214650fe24c3e8c90c510e5c8814fc27e949451021fda714b2b42942948132c4acab0d61024449a8b892b1224045654526a4c84b94a10a64810a64ace568ee05352c9d11e1d24b48493d2623041f51115d23cb583949d11ea58b9302a38648a51223646089912310e9486b0855bc088b389912236451c2b1825580f48728e168b7a960d6478a597210e4eac61725f40c152d292ca3245c8c52027292b0a2a96c98b793a0dc4ac8526a5b94614d51459d290d62745985309724428c6515a2523f9a703954f2b25147a8519930563f85195a5549dace32629a7e12e65d2b1091d25f49087906e5144085f09196f264d90ea234444a515a274608b958c278568b35fc274908b94bc478e609d1727283b89e84aa8a16ea49313a453c9192d262cc8a7ada14b5f44f4a455854497097adeb39492ea95832490ade52c3a92565c2ad59095a1228a968e513a528274305212dd110e557c58c2e9672b24448709522261c5c88f2429a827a5194b2b225c438ab5144e8b951cbb15d0fa2945c9a714b14b514958ab2ec13c8f0c12424044c8cb15a0ac9d13f1cca7)))
(br 83
(k 8 25 0x478478b72024e9791ea29a848ad12156455c7713514aa28529d21e4274c9162264484c129620225e608889ea52c3b9662021d22643f8c924e558930b652ccd13503ba02304589111264f4a59025184c97d12b4848896534c28c294bb10a3046283b8ad13f2462945b8bb4d44b84047726ac88cb2540188ee9097659d4919120c598808ca166648f504085708a234348ad1623044c92a294979654ad290d31a72b47a89593a2ecde8472ca0ba329232e414524c12a124f43e8c1091524424a50ad27a9a92d1271a62eca59090ea0fca688f1828085ca422c434e51b265dcbf93d1661fcd09352ce34eb58a52be5cc978b39a6398b713f61c24c5ad4b11c4bc6492b1823d4bb0c397652c5b96719116eadac6176192518d31874ac59856a7e304314649094f42e4f5594194808850650ec3e8770c10fd274a4102568c11294f41f4c932ce5)
(k 9 27 0x2ec2565da424f4568a6a4e3249d2ba131535450479763b82c4bb62c5bc5b099095274a304ea56698a295911e32465051599254bc9212b2264648699d20775148f4d458c9d93d34a0bb1fc14a4ac5f124429761ac378931462ce32ade0b1132b78b50ec18a9592e27447851ab615c9516367c34c2ec7712e28c64a96075254919450ae234b295b1b40d31fca48a11322749692a9a858c9525e4eca589764c598b184e8c12ec2ed351965942ccc912e13a644608b52d65950149d290d316628c4e97216618255c970994242ce2ce2192e808c99d212e485c30976dc1942c57d14a514408e952c52c5686568c4b56307a8974a44049d18a2b4bb05456f29255c96896a6a5d8b914949c8483a5295952b12b63c2c6948478f50fa4246288d292294bb2ae15aa28851dc1292949718a2d4b198b15a2523f87910a2c40ec9d03b2e4d384bb2652c1625943c89916a938ee13ac789316c254329352921d45287921225c3d42552b2042b8959322143e8292749214acb909092925c9d1210d6498a392b68c4ad8f11e080ade0fe4c8a5a122b6038a583e2352910a3b9a614d304808b513a2e4588c528c2c430527324e5)))))
(br 147
(br 83
(br 79
(k 8 25 0x10260a5a2e4648e92424044b53512127e9d89f92207f304808b92e62dd490672cc2024f5350ba26a649091d2574244584a09829f83a1491fc3f09aa024b45b1611853050d04c8ba1789f8c11322dc2c84fc3f922264608ca0b60d2328e613a568b321a11e4392105e182749e213d3241cd0129a196948b90cb5f48689a8a511a2e49088707e2742d8a395f1fcc7ac21924a45c955242264be90d4fce504fc671a42d88712a4bc9b0338d2958868c91e23b8728810651362b4248b73c4850670aa1645c88702b0ce6094208f4fc122658c28b1a76349730732cc652421967284a4f12145249a95520217486894ac23941ccc907e0ac5b8cb242234408a164c04ca5e484408e6608b913f284268399ca08c158b71961783f8a116c244429364ac4f0e50874b49088f12d2123a4b2a464acbb)
(k 9 28 0x16609d1041fcab9765acab8cb19a244609551623c464a7a5052112aaf92d0ca51c1823241d24a460967242ac87d2023f86f0b304f5732fa479963385c9764ed5f25a7284a8b31ca9a857c852ca16c659352ce1fc9695a16355c6a89e92a2c472947276594a096b4ac4d8244748b11fc1fcf119a4ec508a31aa1aa4a8ee09d1822944c8c902651c958fe3a45883f86491e2c41bce9142274b30c11422449507f3342d87297619651afe16623c50860834996af93b13226a649210771822552907713a3141d8b324228460a92182274468992563944a86a90a2843b8670b625c4f0cb65c4da1a32e0c91dc329292622850d11e0ee192484a332c9e9851061465697f10d4ac252aca5a22a6086092121a4a858d495944a4788ad2824f4848244cb2d6294788c917209486a424b46a93a21a1626599a0413c44b86f36e5944197f31a614b5875276242508cd13a2d6958438ee598b08bf9d2304b58608a49352825f44a90d244304e910e0c91ccc515a6144684f57b19c529960ce3044d92b15a2944c8b929616c1fa762c4252588b91224d4c794710e969ca9f8514adb0a4ec6495d0f14fc74955212494a09312ae524b984108090d25a6149490914a1bc3f8ab1292c45d8ee27447885172304e512921a0e69d88510d4b49883b14223c6089d2cc212404589ca0d26087293a3549194726a28c78a7a26a30484872ab6494395012623c4ad02ca1a644a09692e6524428e90f22849a85196708256cb9a522927895511e3044e8b91011caaba4226d2f))
(br 63
(k 8 20 0x4787712a15a6887893e0e51dc5247894f2621a2aca1a2545fc4b4d119253c9f0a28ee4287283593ec193221a524a08952ba354be9213065fda704e025cb920c518772c64ca561a24342749f32c3044e82190a598728b192d141484504e528e51486adeb789f2962e4908429662c44e866996d38b389aa9eab84f9494f44352b10d1e2b283b83e146162988ab8b33c4658951ca1e2a085c9d21a284afe1e221a6889d0774f4a7a5e0ee3444c94f3062ecb19b723d4d2de9090d14a2545a8b91621b44d4f10f11dc4c8c117628c9794b1011212d46a89d192214204b9166202788b3982a48ad872a92141394530c143459c4049f4d45693d4b5291a70d61a46584f25e59c87)
(k 9 22 0x4f96a32c528792c2484a78528b53a4468cd10a256508d50c512d2044f9e2102484b91290b32523c4348ea4848698203aa5e3b85312a25c4d92934e67cb384044f89b09ab38a119251c29840a029095528e5946a92d13213e688c91dc4b4c50c907727c6aa56b784d8404951dc608d11016044fa9e21ca306884a89f16c3448d256256508d626c648c509f0f1252b78ea69ca788510ebf8668788cd182a78a30b31dc1dc5a8b319a32c9d8c125a8682654f1827284d8a35fc0f8a58e51061f8284753443584b84b9ca0a125a4eca48ea1e4b50408f12d4528751ca26c6888d1ac21a509821e25993e15a242304568d620c1944849d8ee50428cc907751c56ade21a1dc568760992146088315a13ce50b514639466a6a07d14a1dce51841dc4283b9aa334d11490cd0a125c3b18aa782d97b18221c4189707727c1f17b3863344296608d25c3948519a28c4d83e8b637a5e33840423ce513c2843c8c128c688a7a561ca4049594f2cc668cb2c432c1bc26a023946492b0d22b416c4a8bf8d212119ccb06b1325693e167256b793629e4384d8cb10244c1f0cb1ca478908c921a21c47864a121665c8810d628c4a90a2de17b21c9496731e2e54f0461b4bf86b053d2b1bca31961024d8869922b4404b312f07c479424e84a413e1dc5186d0c2949d2a48a491e13a6082d0a516a3446a8c1256274868ea252648b100ea40b66b0898a5212ac3847a5e1a2609450c14341d49d28423c4290e0d22528090d1aa4c4c789598214a84a5a13a354a281a21d8409d2bd9011624783f01d9022c44a89d32ab38479925fc3552b55cbb)))
(br 105
(k 8 22 0x2c45c90d13a25c5193b0811d2434428f119a574c79210868ea0b4848e91214a472976131485350ec0bd4716f21a59ca39a25fc44c61cbb9475ccb388522221c434651ea4f44c83a9a24ec3442521d93d24ab385ca1a7287a8d12265ec88b46278a0890ace44c4c925222aa8b794905bc951caa4af64ec1729090955c5444eaca17228ab7a1a0975245f2545c81f1734342e62fb4220c178872ca242ab8992843a498886aba268185092522e4f509da1a8887284aa124448510d33468a5612b1e2508e90f21424089507514c4ad3d0bb0973a43c92d27a444a50f13d4294650832d45147d15a2de3f8ac9493444a49907d2740ce274c387620c3c99f0fe24cb594b2765382984e97620c20cb51a22143c85f23c9f)
(k 9 23 0x39427408e5ecb93943289091e1d2a28bd9e23543863552b25448511084b1ea5890b2644d5725225624a126909ca354386a7a52252c991113b296508cd2cc19ca78750932cd0d129155444608750f24247494914253c9f0a39a265c9d8728d129255427c434775b44958509f2f6298c2afe0f8869361ca344f517b252a782781945f70cd98d5172c7865c1f03bab2ad94525a5dc9884841f555931a30771ca2b2c78b91aa4c41f0279ca13807d0d13a53c3a93e03e78b5e1ea3144db062825b4969491214ecc28bfb0632e7aade29ca309d09d2b2424ae94b226484511210a15348f10a4b4888504e919232853d4d256a4874a6a13a3a45892d21c1d2908873c43c43c4848a2688344a692a52c444c12ce4b49191326a5a4ac8f105a324d508719210e214509455244842d25a8684acc10ce1a472824d2334423cb110a0d2508ab949544434689921e2748aba262421ca4ea1229e32a484628c92e2535731e2354b2a961e2968ea2b25bc6dc39460a9217b59ca11e2a2841a12292a58c3a1a2144352d14948461d111b72ba5a4ca8d514a2b4b398710630e868e50ec788c515162c6dc8f1875cd7b0fe5954f4a4bb)))))))))
(br 91
(br 123
(br 135
(br 132
(k 7 27 0x27a14f4cd532fa5acab94b28e354979552c6255712c229cae8b495355c4d97f17153c58581145284998608ea65451551145234545312aa2ca1365085495d4ec51464a7a0ba53c53d6154c2e469aa22fe65cc74a42742e4a99aa2252d1451815447a8971824c4ba95727a10a528cd18a4b4994ac31d5912916531d2513b16f31d4914f2764bd4d12d165554469512ba58c4494b29e1d45093d15a27c5989b292564d1)
(k 9 36 0x72a561fc2e9712c65851516a254b2805e9da92172a78a4a2e11aa988a9426087509b2c4b68bb13b354aea521529994d28e2929795b2aa13b354b79632b652c568b525e2844f8c11522545d9472b231c0b318e4d9514ac524a94a43a8b18d52b651ca58bb21c0b122a5c8b518e52454a76284d12ba988cb05c95934425ca98a9354949170ea5252d14b1494c46389499508a174b995b2ae51c9992f2e2292a69752e45891725a2ca688a918a4c84bc4ecb10ea53cd11694ac53c9d2a622452d4918e2e45851529a45cb29ea13b12b24c5cc52c539335242927288553c52d2f04f86d30463a7611a22cb699567431d3129a5ca522de5d8949aa314b08a4aca55c658f525aa2809313e519951621f4468d522e54d29161274509571ea564454c72e42e4d11822ec5495d2b61a4c91492965ecb996516653cae95b28e45c9795710a4b4508bb196314648d32a63542646a9a24cca894d4f431c1a62cc1f85b1262844392b0ba14663a522c4aa95b28e5c8bb18a4b4ab8cb2ca3d5250a69592c4cd06aa6221c4c94518e34ca98354ae9311312a4409ea23c4b56128e2644c51529656452d1725e689330b133494a6a2562e44f88928e52cac8c71662642e4a11764f44eca928a3146695b24a32cab8959ea2629792d0509728b8e52940518c7a92609ca2964587516a454b696512b20c6989514945cae8bb4a4395332ae284ad9550e54944a53d0d34c452424cb92cc22e8a8b512a394ae96517625c871521252044a8a29666689485d9424c4a50cd32ce9))
(br 151
(k 9 28 0x15b3442b53124a9190d242bd89b0d114f4849a8909492ae53c4f14a49ca290d1065d8418419212ae274689924b43d84194f2924c4bb2765fc4d97360c484525094cc4855503244f24c528970ce1ac4a8bb136534438ad10609e9184349496f17225c99af6554359731a226c2f0fe138934a4589451061527a8d12b6554a093527a4b49282705c906938c52461ea4387b176294e512909e4349293b19a554d31461725145352104c8c113a93a9228ab882e4c94a44855724a192868698c54b41724295d0f52a44b94503e9ea4a458982314438ad14a729661492424f45898227a72860a1a212948296609092de28d710a62b4aaa760a93d47d13a1262a49192d24a484868609ca554589724d41529490926a4844e90d0f52e4c907d1366289a8d121a5d89a92134c3d4a527c1669488510e3146995529e534a38d115255c909250c91295146a8d124216526d410d528a1aab2a923264f5574242126994f18a52828a748b12da49855a12344cd0a48b99826545593621c9a8b11725346689190d26a2c45498f146a38a54c41a2b294127a2ca5444b8a715228a84972534aa854aae1a62d9b316568c28d5d0972a21a28490e0d554531177294304629362ae1a628c35469b2a3245f14e41cd78933662ac830344a3574498a953c2ac6990d3341a642453ad2126ae94d2aa3343382f0de0be2e45313e70c4d8c5156295734ec4f42ad4114a5542aca8a625349289d26a2c45c82144e8d5515290b7992504e5060a765744d8a927c2cd570ae94651cb98c11ca1fc5a8512462cc698cd2ae1d44c941344f54ac3a44a54b2ba49c2d92d10a172508728b3504305210a93443447b06092649c5c88515a25c4193613a4a47295d1d2504a289b12e2987498a18a438bb0f53542cca50b91a24ac5d94128a6985052b1922e4a28bb10a2ae688ad33517)
(br 167
(br 39
(k 8 26 0x9883aa6a22a44c9388f2c6688689661a25483aa12304909290c1153252264b287b0d362c54a120c13d4b30ae5bc34dc330607b425632ae1aa99899936166424d118a26a5045889b10a2a48499a0d5214508f513322c43a4e95851d0918f54c3d48b1a2959154c46288f0864f4c194b26a4348b8b299a55c659732421a226a748c121255c4853d18a51c7a9451aa8988b9365d8132a49a64ec588531ea55c668c111534425cd50199aa548588d528425c9b2e42cca99170de1fc3a95716251c9392b099344509412c64f49a8871353d424ccb176314e510912908f2a4f51212124e82a4931ca9981f53307d4843a90d1ec2a46f0930f63f8484a29291f44a4f518a45844c8b49c23c44c7d2cc17c3e854a122743d4291134cc6288912c24cb10609ea4c84ac932126688b8a4916224608d10ca434728b31ea2c4668aa19a22a4c89493a13a909632261bc24ca12e4c9)
(br 47
(k 9 25 0xcd4541750ed130d32e4a493327a908991672c65744389b14a266658972e624c698bb4a459d471552524d45294512928ab18cd07aac62744b8932aa898bb0e5113176ba9452aa41ca48d33161d889a8ea98908689ea5cce594d2524ed310a102952920c668b193632ce194b396083395332d65fcaa8f50a65cc28d1310e13a4e2523d41ea6486488732c51933051a52508b9aaa93865ae21963d5130f54c449c4c9352528a9660371ea649492c62526a89518a3a44b8d112712e3147492139427a7a9213044d5450e526c528648e52e4484a9a7621a6689094934c44d4745c4241a460d091292e4648a3524604b31092524284d8d108310a5c8692a61463d8934ec594a291526a2ecc4aae1722cc518751173549a957162274d311528a1a624ca99aa2a684884aba2125d8688b960458d5721c10626c518b31a23554949c34c4294a0b94c44c4d51924841668688104615c4a8c94a4514a8a82266ab815d652ae26c5c8d142407d20cc59a60ec2d87b13615c4c8e5294a11651414d4a69313343288128e354ae9062a45d8b91450f42989714649c4e8a69532aea489303d1b454cda94712e2ecb3989504b585c8d510e45ca6aea2823542a55325227470c4a9a632ab185d86610658c6708330654c4e8991bc27434d2928c49ade2f62a6498761921466883719a54c5d8a5126274573d52b)
(br 55
(k 8 24 0x2853b4842a69d8a110e26d1513b55c4848508b3d423c4d8d549c65866ca08c92621627aa2a0c94ecb88b897290889a9a1421163a8a51aa938760a52a6908f53944ec4d4d30a6192bd9631369484d8bd8ae518418908cd26a2944d9491ca458cb4cc349950ea08c1725bd833d43d4a507e0dc25906356059cb2ee54c10a23a6621c1ec2a43d9ea21c418a635e21a062688e5284bb8952664d820c6910e2941fca113a0fce585b0165dc3b03d9464b8999c355c28c304a08a50a334428cc95bc1d82d8a51ea3d8629165a4d99b72ae9d81625c876534118f51462642642f0b925c20ca503b3442388708354c299a69582e4d3043021a421a25d9290bb32426cc108b72c2a55b60c10d6909db5e5edb30f622a2e43d52910a4849589b1291ed63149196699061a6748cd0d35cc2ec5488f1363346889d16149cab89928a3545c90d44d17)
(k 9 23 0x2122562523d4a313a2b4c90f532c22d130c90b92348699a19a4a4192949ea3a8458d11a4528459aa19210695932072a52b28a485a5292c2b28c94ac9e8418b33d44255d26a32a909730515292e51712b21c1945994a262454cd12932c4851354c29a5c84e992292848a5131334ac8d508312b525531151ea434849a60f52845c95912b3045490d1ca1a46aa5210a2942ccf514634c348f6129192334b91a24d42e5311294248a8f510e26621c5b1466bc2193d24c49c648a4a8a2927a8e91a2335170cd212454c19712a6658988419494ac8497313149c32d6751d8b0698754ac256b89352b25055321248421d832e6242898909662269e85ca962ce182324b349c274668c1172344574b11aa2954d1350c149c418cd12b2e4a290d45c5143954919208c989731ea25634d0904aac6938419aa21c65a521d87a93508749c84884a9a2ae32cb893d10e424b78b9262525211351929d89a95307d3252912714a32ce51291292a4898d32121714ed210861344d45b0f51a6688939ca4585497112e15a698548993246096620c4b8ad2ae1ec4aa2a3449a8cb2e626a59849cd121c2cd530cb4845048688744c44d3d11326c252418c9354182899d22944d53b45c8f))))
(br 183
(br 55
(k 9 27 0x1062a627c199673d4908419cab187913a25c6384ad532ec2d87b14a0a66581025c8d510a9582f92a4b42e4d10853142e4559291aa3e849d2b5ec528b921417c8d2b21e43d921085204628990751f43044729a4b42a4a50ab1322998e12b2e5472b65189585d8a35042ed292b25344a4d50d15ac282518d549c39251a8e55c4f93635626ca9841a923546bcab1725489b12a265630a90cc4798f095b06bd8b193e1e4c985b13a32e4b84f05f31d090831412525349093b32e59caa8e50f22746385b2561ec5289b17664d6345c54ccd13b064a7668caa87a95525268ca395b45cc796706e117504495472620b959c4689513223c2a85f0a91828b93114a9dac62a6bd81d99a4184b8cd176c98a307a9466384f10cb982ecc725a0c5424928b114aa099f1ca59c515572b632a9085d9a2242938b8aaa0ea2564c8ab1ca3a54706a97228d5112d1eaa689899a0d11724a4f51423143c8949462746a8cd26d2310910912927d2b25a0be528529d2454588b912b344a685ca2e2762950d131334d3)
(k 9 32 0x69852865102344548c918231c2f0a508cb9829b8e0971a631c688c94ecf50314976bca99720a622e6989d21a1ac6383f17219d9f0d351c34c0f05843ea762e42f14a18a4ac6494125234c529a311a2d92d0f65aca383290a19ca32460848429ea31d6314a13c2b85e1b8bb0d78b60b90bc48c7902321463ac6306099c70ce2ec9b07b62c599275549596311a51ca08e50da2a4428370d128c305a312912e224589421f4c99730d13d42745ca461460b64d98a21248c7a8c554c1464194a136638518f532413649d232ec21a45c4ad094ec689a60673d45188322e48c528d32960fca9966b38688bb1924acb59232a6424698f524c2c6214a32f6264b5820c20d2958cb88673964b4b5a5664cb9834494a822752322e51ca582daa6136214a8949296294a9976136598d312917249afe13b3a41ac4e9232622cc588c92e41a48909a13a2a498926162688a58a51262ec598d328e54caa94128a4c42e5730b948d590e5146344918bb0f65cc59a4e27620c5d92d0f248c63936126428294a118248c3e8b91523144b49d98e5344d955123494102a0a921064c86289b2cc2e4d14245244c88a992284528b108154c5c8e51272745d8d10a32626392d0a998e9484ec2b94929a849a6252919ea2f8929290a913b4a4559721ca64820cb9354658bb05c98225d2714731c2e4b309d8892e45687b176292648b31a250463a9625245c84957276058ac61aca88bb2ba608e52ae2e494a4a1aa988d118e2cc282b185b1424b45890929a4c4689452aa3941d8b520e25c5997b3265cc27a4e7a832a5d9a22e64c424d292424ecc18c7304c98d524e58c9b0b329415334434563152989451322ac8a92907549c9090724a39467cb309b24aab89395756d23016cc74ec869a6478cd))
(br 191
(k 9 26 0x24e4a4f51293d54921255c9295b2621233d4d10b31543549b14a458459a6121325130ad1ca274899090ea2944d4d3282116909294b45dc6492628449ccb157304b187a84d5312ec938938c1324485252b61764d464a26252598898c943432421cd13943449b1292e44f1290ad4c4728bb2c61a64945da8e44c54d09069484c7049d4158cbd96d25a4a4359932e624c5255324256c324304f544c528a49722b462c49d1351c24e6589b3a517060896972938a914616a28d3114b24c4e8bb10a172628c7192294698a0935242534ac8a592711e96863a623144e8a9117294648e90993044c4b913522e2e49344c4b46084c9421829485d9a631434c8519229a68a1226a246a988aa925449589598e1829288489926a4e8b9153172968a39534c449c5452b4a458cd33d49f19a2823344cd4d18e394568f52d656c25a89aa6454929290e9129282334ae9251ea84a562564381a6a89ea4b4cf9570ab44c529151d232c49a6a10e59d4918125255cac8c922a109344a49294b54b26214b4c49290d25668c2187a92620c9989a88a94b4c47a84990e2f843533212a68ab08728cb985c8cb0992eab98ab10a574b28f535655ca6898a4a4247493344c4ad2351c2c6a09132a621c4295529a2269a8d50854b422cc91613a44d52114a1aa5c890a528b8b19290d622c558cb12667c43895a6a4b4ac95b29648c998e914a4850703e88f34432d471173545692b0a31aa5c8524a32126484e92928232ce514114b16628c6aa92424649822922c26494d25a1a28493129621c5c859a522cab9898ab651c6a9233d45282ad09172434cd49c7f)
(br 67
(k 0 0 0x0)
(br 102
(k 0 0 0x0)
(br 166
(k 0 0 0x0)
(br 215
(k 8 29 0xc925a544a088aa8e4d44d49b16348c3d52b0919ea5cd310a332634cc187510a2ec7a8be2c64f49293124263d130930b3a1a89a961723d44d8bb45c13b344a49572c626c166a09822644c50d18ec78d30c7982898899aa24e4c46a9722267488995917255ca894521a2cc524a89451f4c903eb1e26d2108317c9191e1272e4b493126a5049e98b0d22624d96d25a4848f1255448386f63c6996330e5141929dace5ac59d2b0be48d2909285098e4f94516652c4954924e4ad0911714726a4f8d509f31c5d8b1a462cc868639ca4aca5)
(br 223
(k 8 19 0x52451d532424248996331e0b92122959f13658d3325628e5ad272e622e514b5923266cb94b0b907d424a48899921929a97318f1065249b117212528d385f18e33eb89eab38cf89929c44c5043a5131a209f265312421329989284fa62484b91212944850963c1ea2644d89a90d2428984b94a1a23a51720ec78ea48c2f91e55c7549c27d2d2422946a889aa62e4a885c89693e99859a1224e9593163c1464f9732a6839770bec182cc5285327c838ad1924249589192b13652cf516734c6a84fa5a2a65149392b45c98812cc7192bb8cb4a4182898bb196354ab)
(k 9 27 0x3d56325a64c949832d622e2e55312928c698b324229c485330f548c2aa7a9474aca5826c25c5b20ca896314213c3455d29664c3d83489767c5d8850813d454d230f52cc69ace12122a34cb28d528e5553b27a1669a827cd126ca085f18f1ea2ec6a85f4b41668b9470be5dc9aa4a31e7480d35249d9ea5744f90d2b220c9988ba4ac785f4a49194523c4a49282ce95859a524f894b0e5dca5894a4a11e648b9136c7864aae48c6aa122a631e5dca991e514558d51664b499847a1a65c748a5a521a227cb924221ac3868a462665384fa124ad31029b1e17c41823c4b8a92523045084f156c78998be1ac6a9720479163548495d25659c4bb1eb98bb18f2cc21a2d4d10b33044b89d1763549b05c8d5086c78de13304591e59d8f2e4598fe1a22cd2d020c5b2e4a319616116211e648d117259c5252920ec794513a2ec59ca304fac631e518de32c6a9ea28e4f52349c48c3a42429d8f516617ca122e2643088534c6592709f39458d2b12b2c434d450d32e454cc797627662863c7a9a62ac4c9271fc63d311aa5282e27aa824cc2649f2461529a8d507d049cf5276a093332ec794510a55ca991524664827649d4126622c5a88527cb29230de4d46a9361d2a88a51724b42a651c9f42420c4349f25a1fc5698716649c2c53508e65c65a620fa28e8684c98e65c5d9271ea32459c6393d24e4358f1675645c91721268ab254cbd93127a5443f9330fa48cb58a531a2ceb195b30e15abb9572aa2aa635cf18f1726485d9560bb23c5287f2144f5270a993313e55cc92d63443f85f24c4cccb48513)))))))))))
(br 105
(br 107
(k 9 37 0x4849b86048a80529e45ca093721e4bc8112a242249951a44c88b8ea25e2b94213b53c9790f2de95853d211044681e5212b4b29251ea94888a62564a288b1ca09b9ea53cc0a520b5285210429424684aa1e51cab897aca2524bc8f2e20ea4a4e50b556425e5752921e5549891325a2154d0729425654910f09f214b7890aa688a1219430a279313025343e89325e5fc479251ca55c9d00814a449a9e55d2114b45c958e505727c8987d132508f526251c9790f2925649b9451169a81763b88727a15ca29372265080f45a94250411e5088ba1e5d95932644cbf89302989e44c9d204c089089522c0c25091a2b2b78b78a125a7282855d25a4f859ca124244c4e9311e426a3095926456485222808ac88924245c53d351261743488991a868568993340958fe4a42b8832052125e27c478908561847290f0ca5bca293721a2744588519a52804aa78512b21741494846963c1a4ad21e9495714b08ba969090d21e4c4a50a71024988b92b2342c24eade242888cd14d2144a50907f1ca4249888511a4443089d1265087295110a25284911264b908d03ea82348b914e27aac9012124845a86d10d10d14e3c92b0934f40695251511516d211490cc208978d613e1025392a14d1a4368811125944c4953024ea52242ab88b8899164c89e92f11e1f49091312a96853897a4226e86a22102444f508b91524a5752924224c3a85913a2e44a48f284c1)
(br 122
(k 9 32 0xa098e1494c52f24a47cab91310e2345293501a44595947d1313e226608534a317233421d2f4ac2769794b524575310cd22662c9896f26410e63a2a88895834a62a78e504090253d2f0d22745288310e54c3948b26a494a493716644412622c63963544a7a565a4b08ad2e42e4b78c72849e89517627c8aa52097898ac6958b34443a93d306262ac97b1110b212ca78610d25646aae21725088aaa64d42255d0b921c5d85d19a25472a1e25e0752551f2ba44c4a54f11114f12f544a991f27a9489786b15cb8853caea5e54cb19475042842052928c2829d9820aa2944fb2212f304d50449aa2224caea1464bcb905c90266a5614613ca388d11e1fc4f96f0a5254304d504a9aa294970d22b45a84a49512b28ca107f24a4b4949550da4388f9112824b4c0a262265c98e0a54a40a7a52979632045196d2d255ca3955292534b921e2d43a88d0d2172504a11295644acc72c2494e54244ad071290952965749897109489f59ca1106252568949aa444ba856ab20ea27ca30ad2cc31cc107533451c5989f2651f1112aa898b929218e8a88fa5e788a392b135172234a4911111425370bb52c4ac4196f1ca27cc58f12645052d2c626ea784c841a5a89855d1109f57415c95a6227aa88604669129a94b0b35d41d46d0a35c45c4f109a8eab488894b27a4c89aa5a2e51f13515125a95a0e25609f444898b951d150978cd4444a92d2122ba9a95116a2225097d18e26e4b49a8cd2125c4359465845649a861212544b943cd1)
(br 102
(k 9 33 0x5044dcb792604f264930ca294598b11723c45694d2029ba9e26a9e895a66424b182e484a6e898c3a76256b992526229e90845cf1242024cc1514810d12e49085ca1a21484a5607f45cad1451623c47490914e294bb1669788691311753c4ac2593124a45c930832c44dc8a9212669d87e16624a4843a97526a10a78a2e202868de10126a5cc45ce91173c4849212621954f0b329e2f8ee14145c1fd150de49456963106404909961531165bd371374ac9093b1572e425697a1a15a3796344422e5bca59772c64cc89849a565345293b5944bd732ae32c32c6f052d372a6689354454708890256444459972574a98a511224ca289b92a256749250c145c4ad010989025350913126a2ba1e19624278a0e24244416229a5a9851a21a22151154c54d6516327653c908e94d44d5171015144dc9a91744c63ca28831662945f20411122c90a5629aaa9473060d64c8519a228a56895a1e2b28b9722962965c9370b90fe294c587712c598bb8be29a89888ade166a28ae2423045997d1621028098b0aa8ad4dc598b1242254d108145cb78ea2ca151264b49a715945ca289ea42344132c293d51c5553b0951a2c98b94d45989aa22132989013c51f)
(br 132
(k 9 30 0x795bc51ca48f24a43e84494a27a4293329614a5993124a12c538931764f84f9ca2e42562594d1fd370de222bb8370a358c28e958aea224384ece50e94ad4f02e54f394888ae96516554464cb7a8263ca3894ae6282a4840ae255c5749ba220a24ecb94ac4a48f0b335496a5e2ae4ac09621cb52a2554ac95d1ca3053715a2e49e89529e68822268a6e898a683954f4a5210a693213e4c453521044942674c71762b4a52e2344958142ae94a2ccb78bb296214a985f1825543589b9a2484979710d123d1114f2623a57d06395916653c9d83fa922145d94b2de528d12e2494608b7a5a1ca979992fab2831ca513205f594e52562b54516302b942958409762cc2cc9911e29a638e54a42ea808a326e4bc4286391244c3c92d2962d4949aa1212624789da222766395728e13e979450a54b4928b8a560c2a96b189d9214ac2d57112b26472a521a226427d110e54a5371aa3484584952939489894a420fe598908e5534688d52e51f098a9a266948728ad031ca1574a50c15642563ca22112184490c123d3b12b0e54a54f11109e14a304612cc184888c10dc25256463aba2581d21e8612844c94f12a5645a8185814a48706112f574d516f2e40fe0a2728b3294348b50949024a8529460ec3e88f12f2e46a86aab2428508c11722b44bc753442944a4952ed0f)
(br 92
(k 9 28 0x4c447c5989328e4441f52f25a4cc3f92125c47c53d2f18223e22d512ae1669293325a4444a52128e2c84388b22e428979a245422e23e59a9e1460fe8bac614c58c59ac22aab794708b962484999630de16255c7486f28e21c428c29584c9a20895bc2cd4b1e251ccfa5e12b2c6a7a2a4186891113128a95a1a14e478a894f28a2527486b4dc51c8b868859095a3e53c439165cca3ac6435070a331c0d65644c51331c838b29d22c4a787895525a41d2101f93547c26834ab223e7496122a116498a393b30e55d7f10a8b84ecc75bc5bd2f0610d631c3f91710a6895a2ea27614f4d4a32ae274b30d61e4609252920f42cce928a4bc53c1e88f24ab78748b314928515112252294ab92d10a5149aa2e052a2e4b4569354a49d9572a247c98ab21532ccaca220b1184b78a7949454d116f0b647c3d86911a23c5284b15a2844ac8531d0f0ad2524ad4d4bd4f26e494aa9474ecb08abaa225e3788f04643c2c449ade22e08f24d210fc52d6512f2421f4ab90f08153453d3b256554b794726e49452a3e0b14ec1f89992623d6d0611214ed631651346049d9515145644084090d4a4a2a5a2520ba588b614a434be92525e5449692b26613aa694214f25c9089093b0c2274a88a88a22765896111f4dc8ba5228a5283e8b60811b44e9424941fc4b95724aac9d209e0d2a59a21454a49094d0fa2425296125a56468a9212d24c3f8a52da1ac2c2969075644e8408f2104349552922849290d214e5)
(k 9 26 0x17622a30e4dd472ae26e5d86f21a4cca79a209f4dce90e92ae5149694745c4346388f4844c4968b32ba484ab97110d2ed1114f065a6a45ca091113152c748772ce1bc92a8e4848710d07d2ec588c12764cca287907d3a44c8851e263427d471452cc27d174bc3c4254b131e5cc5993d29e25a8b8a3a623a49091f0b127d5515510d344748d52622148888f1161324f92123e1dc831172424b49e95126247ca28d52223c4998e958c2b68f957159514a086891f4dc868b9a2e23ec788f9312e620c9f1374ec9e88f07d23ea788ba424cd0115a0ae9622644e9ca949251532cc86a761622b52112e12d2429d99603ca768785a90f5fc4b8e5284284850a4a2221ca7825ce90ba9b850af62765255725a4cc1423a43d43c4c85a4b118490a5613729253cb0a767887489f1ca5d89d8a290f4d547111044a229492b10e17c4795713a1fc9292131c0ca1853b2d2564ab94f18e214a3ac614b2641747893d17f0f158c4b8aea562b5112ca0f10f4e914b5642c50f0e526452d450c75bd3b1214949685144a888a42b18b30a14ac1424b856a42748d50c2a4258888ab22564854f09912a3a50f0f12ec5144c8613944d52d4a51f12b0878e92544fa5221c9d91126652c27d3725a13e53c1c84325a51c9b9790c2a482846113e598a5932256428949e22b22b2a6a421628689589f2ee21ca390f31d310d791633e3c85b0c71e28f89ba5e29cab87893a15a51d4502754b4ecb1a9e07a5a886ade1423a497053a3e948a48c212a5d89690a1d26590f1472b23fa2e2762c250845d2d1322b4999e2434265310f117f434ab8994bc53c850992ccc68cb13b15a584b194d116264a5a2225a5844351114b3a4a293d2629b89b9330de4944288f2222628f92f51c45c4c8348a12624f44e93e25c47c78a8e63a265282251714f4a44e85927a49486850a5639507))))))
(br 107
(br 135
(k 9 24 0xa13947b0a4a522e48b95725621245cc90a49529687722c4acbb0e55442ba728a94048889e852d530b1a76728bb11212d58d171422b252c951631631a45a8bb1cad183d8a91dc65a5208b2a4508ab8a79174eca994d176215012ea1caa591514b4958305d1ca5c9510e50949caaca121012925d4d18bb17252c65a6a9884ca224188088322a214508bb07725209e1fc56889142a98a99765485492a1065c854a6268cc992b2224384a5174bc668116308a70309828b8774a46a88b832404274c92224c4304b7a5614d394852ba13a8a82e49d22a9a85cc412ae454252acb262548492b05b1ca978408b0b0254cda9312f664c4e99b196394254c112935484a7a0ad22c608950fe23c990978a98994a44ed934f5011065488895324a25e8b99a0a912b5cc174c1212948a68ea35445495a6a0a14ad112ec931324452b14a4041f8d50ea4c4a695d0d529a4a93b25214eac82649513d2a53505295209d10a2eca6a5613254a7a14d4ad832045249e9060bb96f2f629498909132a484f2a54b11510c17f4ed291965249a8aca4a2849e92d2565d4e51710a9a225349525210c72872ab222aa5b261ca152498b91923045d9351364452f08133533)
(br 93
(k 9 24 0x10214c5592f1aa2344854912644c4782d844a260ec2ac7704f2752126e1948892d0ba2348988f0c226c348a611221ac998f22c11e8988619a44d170379122343f83fa1a0fc4bc9514e23c8308708732ce50cd13a49a022521511069492725e23c1dc932a64b4544b79072a64b4ab484485130419532044992f11e8b84bd3322e2b4479312264e829240a6611e4189309d44c4d5872a24b501049902234e5047a5224c24c8892a5149693124a524b2897a8251c9b91314123509099a422aca98a78620de4e98f0ba4b4728445214249884aa5e4f48ba565081454f0455634a422c4cc93a522992d10a9082991a24e4849492d2ce29d2f1290be4a853c298774a42308645c2742344b5290814845d10d11655c9a92d2021149085f22e4a92625e53c871092424d41fc1fd2125a23c4b52f4a455ca7aa651c8305f0531fca3894a6212920c5592f1bc2546586f0cc4394a14a21c17c7f0a24251309390d2564a8872264bcd52a41d424c8d22214145d130479029084a92d12609e23d6f2ca1a52909494213c4d90d1522746a9131040ea278de08d1fc498a10a91bc7a8ba3341aa9582ea5265464d4d19a70c219b30de076c1841a6645c279134bcc1)
(br 51
(k 8 30 0x53c08310d4f2ee67cbf8274cc9591307e1ac4393b13613c2224ac0f82f22c37a6e1ec5591725e1294bc2f80664e88310a2d52f04e1ac5389b077136218c11969981dc3469487532cad8cd0f6b78fe1062ce5594d1923046592144c60c5bc4a8f510c968b0a7612c4d8530d616ca58d513a2acb98cb45c95889916142116434409671ca4c462a925ec4a41fccb106998cd0f6a783f84a8b792a454ac9852ca4ec659311ea1323b8ab14e948791164f4a92f622e3d885121334138b520c6a84f2264ad6349c12b53c36eb7aae5647f3461ac438cd33e44cbf9172ee1ec1383f0865ec93)
(br 151
(k 0 0 0x0)
(br 69
(br 147
(k 8 27 0x4193e2543787509f0a0a0e11241c4d8c7a7a2ac4a8a093d22a26c4a89f53c8308913c59d930275cd4907f2740a492964d7f29e14f0c9a524fa9261d211569984fa7a6fca396309d87913ea484f2e672d212b2bf83b37e29e9b84a48f67c8b84e1ecd7854b1e298ad8a3afe424ac9cb13b09c53c4f0f664ccf8a4b1e5cd570558b08f21ac80a9255cbfaca348cd13313e23c850a6a663b80891fcc88c15fc4d93d52451c72d2929a59460845ca913226c40906a783799a11e29899a762184aa5a10d5942ad3529a2e4535212124c5130c10d6334f5)
(k 9 27 0x12555c695fc9489486963c9094719745c838771ea55ca92ce45c039511362642e89896a2e44085508f1ac4348ba8e2fe83871d5361c0fe9086b0ea26c5386e1827289883e09db5ea791718741c9f20c1fc4184a4a993e53c2a4432e63483ca7625445cf510a1dc17826023d210c14949898f5fc43854a52a99152c641c58d170b61dc2ba3f9171322045c8c51caa782f0cc2a422e548fe2148a87d29a1827285386e55c2544393a4981314554b53c4294725a41c9a9252ae4449581fc2a4a512613c4d885212324a68751824444f89aa0e26a72a9e908252548862148a84ca224ac13d7720e1d495156282264b294d2a217753d292122ae9293514b41c809110432ae41c504ab8ad1922d56d157424988aba7629ebb8ab48425aa588529a2ac9d89f1ca49488a8e12d1aa4d4b2a0e296ab9372122ac9d8e52eeb3afe26a29e9094d1564acb08e54f423c49557010c7f0eea581dd4f15627a420d21192b08f18453c6f0772540ee908c10d68a82793e28e4b455d3b129276a794d0951d45b17f2520cc8389a12153d3d08f12a4284a9264ea661212e667c95843464a9e29e5ca2229e54d5728a2564c454a6e99849a4a41c8b98f1566684c413b55c6912627d331725dc14a34933484b396510d4457f0ee63c50499a6a26666896842a22424a99152624f456a6e58c26a969cf2b261c9b96d45d13))
(k 8 23 0x728a485c8792847a88090a2d5170a91dc58c9f0c1262868cd09331658c9381d483132b393d06592a1e49a95d0c212a48453d8327a194a954c4845492620c7721a5fc4799f26ed1854854aa62e84b4a924260821a3ca0e1824a96f26a20e7293e06593e2e4938952a4428771472749b88f22235847886ada0390462528389d04c9baa61424f8b7b265a85d495242958264951922a41dd7311229c52884aca24acf99a093a422544329e6dc22553222284428a711e1524f93d05a8a6a684a99a27a661630ec59c4193516d0995fd530994aca683b92b29660cac8a913220d4f0131325cc5689327a23ca7b3e99aae13e485130a388f06d12a39498886174898948ea2ced78850a9434264cd0772d44f906c78868508ea3d887))))))
(br 101
(br 135
(k 7 22 0x748ac9e22a46384ea12598599a21a424e9a925332534a892d13a27c4c50905494aa4a6616219a549260ee2cc4a8c729419975192495272a25c44691f25a20c498d13942a49e89e85486b4042d95d2222ec47897106266448951425285a9d22c5290638cd2cc0ce59a5232468a2e26a334454f1192166688c70c93948b9ea13e14a3a4589520431ac278ee2f66683b18e3d563)
(br 99
(k 8 23 0x4f4532f659c599372ae504bb890847d091424c44f8f223ca509e2de0fe3c91f49c0464f87f1ac28447c34898a465dcb3957282848b9a4e51c9508081e861246848b311a212888651a22023152747c7884f22e23c3790e23e3c45d97128e2948b9011522ac2944494124e51c3a92e1664699a4ec0f12b4838b51aa17c5588511a2944e93b06623d5315319a549ea29a27ca894524a15a27ca98770de55c439091525c4d12464ec13e989412ae58d4709f4844248f14111e334b189f3c427c44947294cd2125645294d2f64c4b19572a25149093d0ee25c379232a628e47a0228e55c339452764b4c393745c15696a220a2a4e0cab1a02234a89370a555c55d0918f33e4dd311e2212564b393728e5444b8f1142888a39352aa4949694526e64c9396b2ce55c54b321e2294849833544b456479212b693b47d13)
(br 93
(k 9 27 0x126274b1888a260c94d44dcd126eac88913a3a4a49215347288328a3e87ab1e1a229a7a8e915409f5351328a20c5f19521a3959f0a9a222a4a08c942413e7a9450fc5fc404e526a4c4869491d221260c99a6e9489993314c869010ba2c42d96b2ce4f8a905f48c199372a655c378a71065284a890a521a23a4751335cc13e99937294344f513358c218ae9262ce419535bc2624a8b1068a6e4094521a484cd1572525248496724e24e688e524667c4190e19a1a24354d2e60eccf96310d29a25c508c926e8996712721c5ed531ca2a5472e227a44444c498971424b4b88a74d40ec4aaf63249289d11311a4d4688c9484b7866a8a226988b193e1aa84949027aa6aa6908d526e48ca51092e2728a90a510624c588952424c52904fac6344548e52925ac94a4e8f84f8689ea0fe498a790e2466691f28a8384844e95d1211a4a29350933249b840464a9e564ab8ce154a3a26524948e50862c2344f50ab9ea4187aade28266847a4e61d17)
(k 9 33 0x909350a68fe2ac3788911e27c1d4f113a3a4548c9252152729772929988fa2e22647c9989d9ca27c5694a0cd2768b9372224a44f9311332523f9235bcb184243447535e67c5487b21a8980ee1524b87b53d132fe354ad98721a4b45aa2e226d1868a3e4ec948ab1ca0418cd47c688a713ab387707627d6331e242b78288218ea3c4868a719a20c548b1a5291886b2614f09f12a52a521ca224a388321aa68b12263447887296a04e25d3b19a2ad330d10e93945683e89719a808c91625983a45090114e598b3ac6344868950830fc2cd170bda262782fa462c43b90e294808ee1a466955162284648ad28e58c3d90d1a2254438a703e0bc419b734663cbf91709e0ce08c9f16c19a21c59869112355950b3534234d129213a7286a8ee1aa848a91922922a48498f1921a458c3b0ee5584045899a2a4a48d51ca43464ade1021ca21c9e95d4248f8b10fa63c21c950872cc6494921a0d254a520e54a49f1fc2cc2191e938334f11625a4a094925a4a45096328a1bc4e9171524ec5291f1ca24c6489f41c11327cbd9472ba424344671665242cd171ca16258c728b522e418c949cf5))))
(br 93
(br 122
(k 9 26 0x1fc3c49a95227c1a2a69124a8969421e2a78889821426485449892925617d1f11727478847a6e588848468ba0da448d52de1bc3e8649624d80be3042b91e0dc9505d0ae234568fe2c48b89b13543d4b07f1562b4cd0b10a792a6a8b510f23e1f4439520fe528ad142162284c113632449c47c2725204e1f9592ae292a38538de23e2181a49545c5689386892a2a82c5172944dac61922566a8d12b22f8bf94f21e3c4cd12e21e21c688ab0d52924796f0fe28421c295172a47289598258c2acb794512e4245292949c2c4c91353344d85f60c2c64791f11553c94a0e4186a86a92a262878e5095514325291361aa4385599a0be47cf10ee11847c8a9a24aca489aa1e12b43d8712b53c4b54d0d12e254d6f09d4243454b1712a42a44dc9524a4ac4582311a0dcab1ca18234517058a2e3949a91125622eb7a8e26a4ad2908b8d12c5071924983456311e13cc387f28211f3455715751c60909084a62958bd93e29e4dd6f1920d1505270c139439453cd141c1626a90922a21c9b9274a52316f0a94a48394b0d51529a8142958652e24d446ac625c8387d2624dc5498e43c31c449360ee21e5490e18231ce50c91832a4a092b18248c4254d162938608c927c53421c8d162324d10118a08ae94214a37a4e3c44acc158c439a33262ce9184f1270c95bc3a8a52224a44a89598e9b8379ca23e839565184f9925d4429532ba5644a8ad504574d12fe48c6a91f14a23e5484f4a94b42a4b113a25aa891509f4942c44a8a10d5224549152a2608295411a2324ac8a928e4f4a7953182544a58832e25149192523e8482842a69e9a28f93544513)
(br 102
(k 8 25 0x32422e498ad12a4d4811a212a748648f1242468b118e124528591170fe4dc3c4baa1a19211319c5391264ca996f1dc136648b62a24285649a9124846092b2541e24d8ad12a2acd1135182748b992309a21c1f85914a4844288122cb189187f05f2157f086aea22c55a4e31d57045a1a3c4a8931242344558e918231c6f09aa8210145cf124a282958ba9623244bce90813040a64991622eb78b798e24e54c9593d2663c497907182908d212124d0902ad215344ac544f10b2514ac9312a2b19070da69c9b9d25e41a4a724e9a82b2788ab2564c5351d2ba87891a1633c4a8aca2625150124a1a24ad091920da484988a730422e458f118258a3e202424988d116245c428c143c24260847c4392f2e28494129a48410e8f897ab24dc1a5692ac16a4bd091092ac490ab28c26e8490a0ea6085922a688909e210258889a6a18e6484a95143511)
(br 132
(k 9 38 0x5489692a9585b4d50279aa204378429124d88d1492a42a48f08f2b44bcab344508a69821824bd291112564a4898e916a4f8a2a821aa304c50d13243144bcc91822aca9a42127324e504a49f24228c4387726c93814c9b43cc70c712620c628a91aa22c2d425cd513a524629270d52a52b2265b474a3e18234447c8889d25654cb395d296608b518a44caa95125a3a82d2b211e4f8c924a25a5652114f584a2ae21aa449270a34dc47c6492131c428a112f12f5c44295326ea085bcc721e149354d123e26e888a75340eab89ca2a430424c1aa2fa22324d112122c324a91ca2a6638a98d144cab1d214612a44c47c51889344d51ca484468a72823a4628a921c256242979822143b8870b22245492313e0a3514a69412a66393311f4dc355271ca14124272992948fa23e4bcae94f2ca5141a249d2b524255591453243454b27a27c3254112512a1d5210c92424084c49594b25a2849092a2042555928226e9e8688959561aa2ac4e89f1d4168814bd1105092a304219231114dc4086a952564a59274a4324999592aa494a98832c652c939812922829091f2527289089512323e6a89d1793949490f14e5054d05d4d110f2924483b9524a8c91422569e82fb0623eb392731c10f254d111e4849388d1ca4a4104c714e2b44a44a4932a4a08c521c28a8f9872ee534a5898a8e49c3456712d5044794f2664bc31c64ae228247d2144c748d20951129489d292204354ab29a1534dc9292709f48c28d0f23e1429589e9562229098e1631112ca28c9f23e1dcc729e4bd1304498e438a483b90f14627cc72a41069589f29c1a4e910a394a5)
(br 137
(k 9 23 0x408889aa274328f111e1a23c4889530951aa5444e8a14dd4d18a1126089887e48418a448348ea6385652f5c425e68971141434a289f085484c91126094f0ce20c3b8752024d46487887e2544b4b10c91bc68847a4221455d2f13e8b8448478831a46894704dd2d2ca689552ba514a389d2a212d354f12629784bcd124222c9304d4d1564588329aa2b22c4f11355a44e8ab9528f8ab91721a2824992113a23c49d0128a54c9a91f53c2f6688c72a258c27a688392625451f13a26e47cb1a021a247cb1242888788499126290e0ab2a54d162454aa9122d428877142594438751354042848a8c496a2546092115209562c998810ae20c753446288508935446851c9794526e6096503296a0ee5489a90d2c4d10c131422cab9aa2155910d14b18955c8f9a231490a2214111e4849b93545c23cab23e242a88484ab4440ba558be18e162478588be3a84347512f45c9089a9422788b92524e4cc9f3247d0ab1424b4869414dc9093d24a4d48b83fab222e1588fa4e20c4454f266448b4a6223e5d4419331644352f0ab18e5649091f22e404c513d26a588404ab24222ca789f22e5494a11f484e9)
(k 9 24 0x564a48d5121304234a105d25e648688d52c448517020cd125622d830d11dc4287f21e68c6a8c721c2421335249692321a394c110a4d89509b2c454a5210220c26629887246948ab09b45c4b4b1133285011291233249a8b10409924dd5713e2b2608a93a41164a88313aa493648c254c10b23a4508a909b4b44a5730fe136978998d143c27cc74c424221cd98c106f0e927c649354a426c9d14f354638a488318e478ab49c8887f28a45d630e902f88758c26c9d18e43cba8c10874b455a4e2522787f22227ca306298e3445886912a394458e947c13e9b8871063a46094f54c4c44f4c71291364088928cab917404998448d252c48c12b47d2911698854a8255c14620c99a024488b93e4a8751294bc55c4c4a90b6a3e43cc729a1464f90d09545cf1028cc7404408e50ea45c850568890f12a453a3e13a8792f0a353ca090e1e2508969071469083c52f2ea52c4491718e22c13e50a424f40b648c8121c405531015645198a1314b4b1045a5226a80a2228248448c9f3a4a50959aa4848690f1824a493)))))
(br 137
(br 143
(k 9 29 0x4855525a25a7883aa461723257d153535111523446dcd2a5a324b895d2c652ca392507513253464a7a15a7891713d4855717d28a64478a622a64f8a327622258c28a8493b2b62e5471835544f8a9192166324aba962ba8082ea9ba22b38808722965191726a06522c9d9352ea28caba420cd4446a9212624ec809e2e284052d2225740eaaba7a28a9293117119a9a823c751ac2649f13745c4f49b94508b264a58c92ae132a89171945c4a30751120e4875ec4c4274aea024249093d0ad58c4f8bfa9a28c1954704b8a3534529651354047886d1acaa8d51213252710913e51c509310c118327c650722cc6a89e93536266c14c672762ccc58d544411649cc897155c9b89b8ad1946a98b13e182518ea24a4849a93b121194c90c18b3564a397127a27a888d52ae78849c4b4b312d425570a60fe3292122e5c427c32a6a26e1c8a9a6228ca38a993119a49ca3ac680bb613d15a28459a225549392d262404a281d499202a68809473544f4c91011929084052145d6d05713513e1f4b8855d711ac564a397126a27c7509f0ec444c90c92cc8b07217c26a6894614b27c648a348426e7894527a344a68c945c424788c11aa0fe3145087d0be27c51932b68438a68d61fcab898ae25b4568b313545d016bc22210eb8a7a4c4aa92124a4b4a282a4874d459d2704d57558d4d08b45c0a266856ace514989350c149c548f1165404598458a35c4405172642cc809aacc8ae95322266cad9c3356192b193125a1929a91724224e48432452a6a8089a84ca624b49e8f51633c44bae24ec2621d493ae628d55089132242294a28a12760e50908b32455c6496d1acad0788ac923424ad1925c454d210c915219ca2a6a1675149092d13215c3395522248c4b9374040ca808d1212a68a68b32e655c648672aae193b60cab)
(k 9 26 0x89121222648f10136a393714c3cb3e08c2597127c598282968a1222214c58f123cb8a021122b82f85331422e14a4c96763c7f0b18ce10a4587909e05d0c92cc4d8348f22158f07d13c8f1d458c59d2728e4dc6b0ab89b9472b62248b22a64c9a9312425dcb385718ac7826d1504cc3a7624e14c9d96b2962e421493a8e5184f83d5171a42cc952b6202a28530d128c23c5986b5c451d3b0fe3788729a2ac2b42b4424a10599428085c90a3f8c912d27c4b5311171161165c8458a6156358cd0be1f84f82e4f118a104648d62b42b86709e11c2f83594210c691412d25c44e8a115230492855456a4e849511aa4d4648ab3d427c21a7629611e4d421a4e4049b93130e13c2f8a151c43427ca5a6e21ab894109f4ec9a84f07f2cc9085f192574b1a2215a49c8b28e4f96707555c23c7909f11c64c571632ae8b86114b21c42814c9f17c1e44489e26e198b30ad24e2189d09391e4844d51728e8085b54b19c3d48899261c9b15714d49c55c848598fe28541262444a88ab84f8ab95a3452d3265ac508569ea4548ba6e4ec0d64799211ea38531bc13415cf52761ea4a97128d7f))
(br 145
(k 8 21 0x49c2e5470791f45453710a28458c3f9570cd06ea38a30a121207b59c8689f2aa9695749c19a49c3b92a0ab254a510a2844b4a288d302274648d1112444a30a14843350717c2149082145f28cab8a119a5cade21249c8b10e15d14d1525192924a84852a5a25617cb90b95bc4c44c5470b94d4c99371ec42421d5d10a3c55704048706128cc8a124d4c18c92ce558295592ea28e988529e2a293d13128a4f49a932224688f158c1163c47f21c14c75111324548438c928a314a31314041b85192515a56cab85b2a60dd6f3351f05292a2749e89f24247828c3143f85ca6a5148727a8f9872ee49c378372cc4849b94716651408c2d93727c4588719a28c9b)
(br 89
(k 9 27 0x18f090a4e4ac8b98b136b78254f502e9ea334bd887087214285532ea4ac6f22211e28443a6e08f3d48487e19226488909136238bf89913c750a11ea2b81e47510e3344d01599a1533344325a24e9093d0f5254888a10728a149caa92119a4445c9092564c44a90e0f51748b0b90be4782ea963f89097b1463d43f93d12a4e84b8cd10a628808284295211fc2e890a025ed270508fe9b8a3090a5624e808e515a4441fd37274394958a09295bc569592aa4dc4e895a2e2648889b2541d4cd085314310cd15a33464c7f1e2439b715776c51866b66b293d12a484a585d06e27418862ade062cf82953b0fe274e50f5324175010cd27617b21ccf89b86284895a622e4294959ea2e64edb30e52020c4b7aaa0eaa58265091724ecc917c2b43a8689923946085489914515a9495515630421d2d26215218843a422928489519a8083f92112a1825194b27a324a1031274394649721b729a4d47513d4a4729a11e27aa4e8f8305272e61f48f92b2a627a8497519a4c48881328a8850f649c9b11a2b45749394a3048488a8f52542783b8f51363e8688c93341e45c5490da254871d42b2424469362a46081d5651f44f54507d4c428cf51271523d45d0875ec4d4cd172268548519724040ce3cb4e3d44f50911e1724242193d13c52d7b1752549d08112d444848a6911404294b9109334c543c2844d82852128a7297118a45c3349093131e4b455c8713680895a223250d)
(br 81
(br 135
(k 9 26 0x1924c44ed11332614848cd0cd4f4a885244ea969a8b7a3e2b25dcb7a5261c276c9864b0e514cc9095743d49e8cd2024c55b12911556cc39a72fe2b622ca8a964c4871012124449a8532b24c58b0cfa5249d6b11f2967292525a22a0775dc1eaba5142e92d131584608b0a5227c19c3e8a92de5854929a49ca88a68bba92b58baa3e74c5adc32fe95822452d291ca4247710949c4c49b0774944f92d6cc5249590123e1128489d94b4449293113e27a948524c09126f49a8f522a4448f9312fe1cab796b0e513e2244ea960f149c5350922247cb795b1492228a868a62ba88499ac9a6e2620c5574aa8b91455841ad4d4ac514872a256461c61d511422a23594d2ba096a0293931515352d624e4c44f8bba56d798f0c11294ed7f1312a2314a289d35630494a9617f30e594de8d608cd389f2d66bd71021d5d172a5a3e04a55114a3452b4ec4c8750a65c4ac96b29a52caaade25247c9892d172ad84a4b91ea424e560c4941dd1f24ea38a48a4a9a2643a92d0232145497f111262334871115bca59591094942569e93524a3c4ac8ba2fe12b294772b214acb98f25a2e52918319a52d1f09892d47d5b13e1291914c4ce96d2c22baad896aaacb94912968c3957f0ba864da14a5450ea1aaaa89929a544b797f1915242924293a22262a5613e11c4497f1821d4214550a5254628528ee326314988fa26a66817bae56c43a3e9d87894b2f23328495b2c249410e8f832a766693151c40427aada5227a8485d12a3c4264d126212a69c378c90f62aab287729a4a498a6a2625252b094a9214c648f50f66089f49d63)
(br 77
(k 0 0 0x0)
(br 143
(k 9 23 0x4c46085ec5f24a0ea9393151c19c225091dcd792108e252728ae9211ec4f4a5ae21ea3956f0992de4455505f05f3d48487a8ee284b699210e4250116b1312429393b4ac2ba9484aa7a4c45252b16b62c4254512b26e9a893893ad6604a895d28a52c7290153429643ae21924acb88e52ca5149a90924e4f4aaa7612719a6481dc8740472ab6c98c127c27cb927a2d64ad0914512b1aca51311a21ad3709394ad98958ce172a58358f53244a57b06b67c4eccd052a4e4ac5312721cad84faaa0f52e4909093942ce4389594a5acaa9971a24448493129a8080d152c9f4ec4714520210117c84a4e21ce184254d202b59b71116ac9e9592e267c6495b1cac5b061674ac358178c5116256448952941d4ba8f13d4728c599205b2944e88512a4f87a90119c31444895aaa51c95a4e67c530650dc2d81f11a4ec4e8e50ce4c45290e0ee28e528a11ea3944a88613b4a5070909120ce68955202444628c93345149a87d12b654d7840ae256c218429ca1923090713a07c4c88718a5c83c4a50ea1f4688c11723143593115221c8486124e3d8448ae94a284688c119251462cbe96925a6644397f2568489915141c2948889919263ccd09f0fa3d56f09d94a132322a4a56554a884fa9632423854a12514838cd6244242ab5e32249c508d109927d3114b19a4059f0a51094047289f2965c4a88b4a22304648849a24c45349a99aa386094514a264b917d63)
(k 8 25 0xb2888f11a24844c93124e256444a52b6172234c90995546286719a1415243552b242344888a14044c45092b276a383e89d0728da409452623c5372c6102839722643a82a92a3142fe789410624843a9071524f43e90113b3144494a08e06f0d693afe8484ad6f4440811ec4703c0b61f46b51c4282e5271293d42b820e3eac69d82a4f513219d6f12d51c2c6a39094442e4c510a1e24c4958851524249090113a5284613b5bcbf97b2d651cb1b1628e1b84d4b19124b44292727a3443588d0851f44a93121216c254294848b3982444890c15342b89d0ea7a85c88894a628be4f887))))
(k 9 27 0x1630949526043084f9e24947b0c5a3e0c229a28e4aaba4841fd2d2ae25610e484b4a3ec080f47b13ca0ac60ac4b81828fa7a48450959282c982a42a4308f613d630ae5042d8d63262ea87a6e8483c45a89747cbb855a8e21d3112128e43cb9054956344ab8b91921744c8792a261c4b88920e4dcc990f33410ebf8574995659133483ac64dca38438cd51458c370990ad1f15d5dc4254925a09521c970bbac65fcf122a1e21e25aa620cd129262848372824b4ab90758c4b91563c2948f12119a5c888b0e0d64f91615203d2943492a2c62543a8c212a8a843c953c422c5d10713c1745a88921c2a4cd056ac65582563dac623cbf8be0e52544eade7a82124a87d28a4c48b2fe05e3c91519a62c4b83490912a25c4e889142264548591ca1ea8790e08b47c9b83e2e40ea0dd7723c2796f1471bc4faf612943c8f8cd18214a7889909631464c7f0f518215a668ea13a21ce509932433e21c2558f3d445cb916f13c3c45289497245c92a1e21e6685aa623d8528c917c2e49f52c4dc4542952943c3c41d54b4b421e7aa4a63c264952562ba0974b55942428e25a9b915296879172ae9e84c8f528a2ba4955922a52c4dcb927c4f451c4593e6453106490123c958c7a7a2f87a94541c45d211353349b))))))))))
(br 106
(br 107
(br 99
(k 9 29 0x8490e226a9826d7f2261844b8952960e4ab89d08996a4a41c9151922591e142454ab894a864aca90a513625c5485e14203a96a424630964799626c8a92922e2544c87524e234648670d6bf82a49b13d284630ee25c6089e0cb2a4264b5256204438e61522f85a8ae0c13dc7b18a11714918c4c8cf9ee4dca391e4ac4d94e1822844e85310e3dc5fca92263146f05322610e54896927252848570c61d4bb1561132e22849889710a1524a88ba022268895623c18c5496a1524d84246f1e41bc7f06f3041bc4796d2ae4ac889760e6a58848bb2221ac408c91ee304a589b27618c5a8aeb783245090910e434a989ea22544838791524545a94b0fe3dc7330651c4c4ba9590fe5bc7b94b11ea185cd2745c17d3b080a4e65849c9ea922845156730652c7b8b9a2e0dea992b276073564cb10e0c929c54ad622e28aa194a445290ab2ba5ecb788f1522148695122a404888870479633064348a9752124c57349c63047a2e3dc8a84aa4e444bb02ba378872d65649e93b14e4542f96f4a4f74dd5f0508610ea458cb11a264848459ee25418c448a111a544988a199213c4c8f712a0991cc9b927424a594e2024385293a1111825a9090e63dc4a8c910c284404a5314294a19112ec3d418ccb2a50f)
(br 134
(k 8 25 0xab12e22a4d8a517214a4b8874a4428ab2a416a2e5292564c91a28a522ac2d8750c21e4389132769389d8a92543044a4a90ea21c2a5492ec16c4caa20b52645d8538b916a2ecc12562952d0951526282ed5d1dc2ec5489514a5643b91209b14e224969821ec439512922ac5291310a07f2a4975842e45d9021724797f14e5844d8990ce1eca99333dc2ad1325a49c9786112a1a43b875244ab82042e4ab14e978b514a22c358770fe1822acb49312521a45292a1e426655a261134cc9593b0f24a5634442a64ec4a95265821c8b8492ec2d4a725e25e948c10bb24c2d4cb0bb25e628690a51e412e3b932176559514041614a49994b1264aca91165c4888224c1252539132022e4c9)
(k 9 31 0x1132ee4c44d9710a704aa4e454a484f1ee1164b98226c25d2f1565bc53c2f88d0848a1a5e2145f1362a255c4f25a12287935252143444524ba9454244292d26644827a9e1564992a12a12a424c11124e83045390f1ee59c4b92d13a4a8da21e5a9761e42924a94a0b79824a90f0f22d49a88d14a4bc5bc4e92626c438811125082ac8b26443c4a4f72621e4c795f24e64c558c10a641cb91090559764a8ee21e4a47b9929580a13dc939331312644689312a17c379614d45595f4a4ab89e95725a6087a8b1a6a2e67b87724e214969572ec4a47b95725a17d0905d8493264dc938a10ce41cab9331322ca4dc99947102608de1263c83dc6f59c9d8b52beb784992d142628989292b220ca59332ae49d2f18f2561e4609093241cc1bc9e9471ee5bc4aa6657c979432a60609322050914e4f4afa560be4bc4ad5f11e1fca59762c24384495616549c5c5152841ac97a6a1123149713320c5a8175454c13dc95a620bca627b97112e104838892c22049d8a12ce176978c10f25c8564932c625ea59270c12343b8a590e2ac7a93126a2944c41dc8b37e59cbb1592ca6049e9351ea2ac528875844c41dcbb1442645096a08d284c94a46bc1129494e55c488489714252d5249e9764f4bb5947a8a125a2be4a4c10a22529d8a51321e42586b1451765386290e2525c98312d59c24c424c11762e48b13d2d454d570bb1729a894992252ac85c92d20d0f22654853c5d9334a44a4284559ee144359570f7454989750da10a3b8a5176424284c512925d491354b43250f16a2be408792a221c8991132c4a44a488a9255c55a02029d2926d2712964c3f9872f62e6809a321e18243d4310e25a62894880a96b184d94a54c6584d493842ac630501152202658f522a312969472ec2ec5495615632d13053d4315658c878bb19680855a26454968c12d43044a4a72e517)))
(br 99
(br 122
(k 9 32 0x53a3e2aca191322ea3879152164519272522cc2245ed6724e2cc5187903c9669f8b3ade1a28f88893528a29428489306948688b214e848518b4a7e0f607a3791127e1f438abe2ce848c18b3a128f89b30412a538ab04a8f6524bf96f27e6089d5d40e65588914e0f44b89b10e5486993d1520d34f43c5292122a44d8534fc29c2eaea0e63598310e54c4b13f15629cf74ac4a457c7b8de12c2e89522e52cac91325a252a8935098a6e4a51102aabe41c8b8a32267884a8f707894a378e214644c2f0f70be5649a9110fc10921c5595214c4b8a30f12244e94710944c2a4630f1252528224d1544252424ab10a25c3184493a2cd110849a23aa3e14a25a54889947424888548a618c1524396611ab78fe5d82fa17cd12a23dc9491315142444843a8e12a888438e2174459761d4538631021ec34ca51423048f07511129c47c5088913127aac83ca5a4acc10a1234284a50752ec4c43992b109112408849472c21bc8d14a548688b32a61e43a95113a22450868a2234c871a1262a6821c598a7176848791124f4509515142a4208794d43045350949c1ac448bb1165444c4c108729a2846083aa224c5690891642a479060a3e2a5791312a2534a394526e2949a93f2a632c45943564599e212a8ba1e0ba96f2c6284c08bb26a1cd51292888a511e26cad85d83d10a888ab26e23c408a51a226ca32a65cca382151f1ac4458111f4d4b48791529e89e9ee4242ac9e91f5144f54b2c20c10a357c3c87f2ea514b793f2fa51d4949c4f55913b0a34dc5488f93752c0fe9a8aa23ea289ba0e11e59850a4e08d0fe294838c69fa5211a284a88892222942b8224a32ec55a8614a1ac1429e9632aa2e8689ee23e55a2e1352968f92744cc9)
(br 132
(k 9 29 0x21e398c12022ec4389b2d60612249894a14a3c8a9057d112acd102cd451a2554af97327e8f86f2862e22044dd812de152688c14b44b49499663c47d7d12d48c5f53b0a19372de4ec25d2d2551107f12a3584a91f34c4b431943276a4ace0a6ad6524d0ace57c58d8f14910c58d3133e2d6c18a48c65f42997324693823e9893f2e22eaa99492760c15d5111a64a84a8f249c5aa8e2e2294b089b2865244b4a91370a7224328b52925ccb089b286808524ab2be55ca89a223e54d4712d17640421d29157174a397349c3146885592a29c21ca91ac4052311f3043442249511a544a19291828886289f9294042d4d10cb2a42d5111e5590b332440493889514528752e22a4c0ace3042252d0aca4eb08969596445c4968873444d843a862ce09b29d3f4ec4b4608992865246f1672c224e5d90f57c6488f99328e9584fd4548c1dc2028f9121e4b586f152324529612862a26589b25a948528c513a1e46489b182889311011a223e9588714a2ec4a44ed2b0de2ec9b9430aaa56968afa4e878c90a54444db060ee224438a50d62ec8f0aca3e12ea494728623e9d8c911f4445486f0a922298895a461a2564a39312461bc64a4e2b21bc91844a22ae83785490e0ac8f0d128aaf89b5d4a30989531594fd1f2e60eaa396510155c5752728626c4dcb397127e2952d0754ec4dc2eca38a511e98a2220264a2612b4c4918bb10f4a40a91cc62cbb0812942c240b4a0f6b793143c5589b0629529f8754b432d5f0fe24628c2d88b2d214343cbb29a514b08c12c634c309132a25754708f0f664889895a5aab89f97d524f7)
(br 137
(k 8 20 0x4eca90953145a8a313a1e24d88f83f95228c2f86f136398a389b5bc3c45491f0fa4d4a69421560fe78932176448790b3078976548b210e1f49891e11226c1d53b23e6084c4bb2940e621c9a89d47c14234a623043c92d44433296927222534a290d26a04f3c5311115bc4453f09b5b46987d554078932315594fcc08529595fcbc8baad25cc26ab2a1a24ea289fade0b89324dc9f9424f432a6209b45c9196f28aab8ac860a62888448a50b318a2746089a9564c8598f24451f404604889611a25c4ac91f0fa5fc1bc9f9114d45493b2de454c9)
(k 9 27 0x6b5244d5292b22023483991227458c5aaaa252518958b2166878599321012cc8797d0d2274448a131412c25a8794654895a8e20213f1d4809a226e948989e22469580ba59a022029194731e5bc4aa4e5144aca90a124e174c90b331440449cc92566089f8c924e13c4a9451272026084c98a3dca38a90f65181ed310ce49c3187324620e4453d0d613c648f72ac9b028c889924042a5310fe45c25a7e60c2a43fa865cca3842a461ac278f729c4a41122a45990e4b42ac4a90113a1f4d99a31666884aae648d271ee444788c92ec52c1ac57c6109d2645188112921a28ca6ad22528883592b13a58cba95719647c9aa2e2522525d912062132256508c2444ab888b3222495035a52ac9234043929e89228a13143c673324fcc692d2ce548ba94b13514b4a4be8bc912132b6844a928f82248759c30a8f8a59435cca392331a315590879520c49188528eb2894834d2951443c8f89b2c25e4a3ace48ca109555c514959474b4889e22524d48791f2ba2a41aca12466488084ea5220252483917042164ab88126e48cb098a1e29687f28e11f2ccc91e452c698ab16650cab9832d2166b389e88f8d651cc904fd112aca31292a43255913221e15d4a51f31a59447895b0623ea595928e524a68a3a5a7887892d45c2b28797528e4f5314ec1e41fc8fa6a458f20f64392b2ceb189eaae27ad183cb061049b94728a29623cb692b2ce0ee2853d13a13a8f9662923249a9750ab2245d129132224348612544d49ea462b25243252928e27e9e88f28c55c3c88128e0c645c348ab4f41e57532c58ccc8951422929f92b28e4d42cd57196868b994513a4acc19231664f432ca32ea98a0209d43ca925a15927e52cba9672c255d0110f10f276b18791121fc9fa6a26ec689893b4ac969230a351cf149c1962629595251c4787f2ae45c9192d10251417ca13dca5))))
(br 105
(k 9 33 0x10f07a95f07e1bca99552e258cac93f1327886093110e1ea949592765390f1422c43c4c50f532c9522a1ea8888f0f11624bcb10ae2343286d0f65ac378770ce1d4ac9452e21c44c8c11e2949490f225c5d95529e598a4a02097a3e2ed2b0ba25a4ec5299126e28c910f625e4386b12622c388276574949374ac45959296539821fc2946092e32c23cb509510e4487929e54d09084822462929254be96b27e539350bb2945a89896218a50a56454f70a314d1314d48a93b1460dc4444718a14e9487f0f6878408a325ca7959097931146538832de25d3f15723e53cb1296146a49530f20539153322652b126879712a6262a489f90664c9a8bb0a651ca787b13f41c3dc6f10725c3f88f0b1564a591632653c912e426229e224a32e4658c514a0931024dc2592f2e4a10ee25459853c41a6241c4a8b51962cc3b87b9764dc4b52f2ae304b10ea5548890143410a2944e8f112a9485c853966508b10fa2449e8cb0ee4ec80a2e17628d13)
(br 93
(br 137
(k 5 23 0x12d3444e8891522ac5c9af33e22cab9431bcaf9152aa4f4534c1192514b393522e53c4c487)
(br 123
(k 8 26 0x21a2868b89301f9ea5488b97229e95845824c950da588cb16a3255114357c11722a4892b252649512de4344b8871364b44aa9225a2152f09b1ea60826a939472ae22ca9883286a49370a1a9257c4f1262a62e52b2b24b4b785ca5e434919a21ea45d0f0f521a2549a858a4e5282051717243d4508f04591e5485752b2c440868ae62925649108f30418295ade292af834454a569784bcd121424c9aa462d28785499617d28c978730f54ac3447511630491a4e0a325e588cb12254c2b8ab0de57c53881294116a48439a260491897a4e5c4a290f2e424c2945ca522c46892b14e11e65a1a043ae2478a529a1d48792316f4ad2d4c45c45488b12aa496328a69c528a89ea438ab32a63c5256f12f5cc14928c772ce22d2709525c0895152b43c6584aca99612964398b0ea26cb78ab24e9689792d21e538654b89a24783b92b48c54d4d14f1311dc4c4f54a509)
(k 9 37 0x43cab9332965443688d0f52e42cd110fa3145a91f0ee5244094525e25e9890125c3984b93a2ac688978f52a434478901222524559221724d845cab9164049894929412b25ab48770fe59ca989118245cf51174a48f8788f5514c48ab1663444c4a90a54bc2cd491364a8988549724bca38549a21a24889494a1eab3ab258c30422e9490143c305491924ac68963246938408a289721c9485731e18c4987511a254ae89d112324b3891152294a313309713aa99270c659c20497859a22958c912b24c4ac6f0812943448b0d12a43447f4242b24c48787a94326648caf94d0ea9b852a5e5742a9e2544939111360ce2248890f404294c9127304524949112e420c2445994624e978a52a21d4278952e22ac88a120c64bca39370ce28ca492329a3c4948318a30a3224ab90f2528f8c110a1092044384b88710a4a4419723d478846992254b3018d6347c4193328626c648b928e4bc3f0a195f424ba93d16747c47d490f53c447d291314bca913310943c9686f1e24a45c8ae2661ccab4ac0e6a199f24e266a486711e45849cbc9294047a80e8279ea788c913614a978c11728b94e015465a0219c648b90b94b4a7182344a78b149c499112a28682e4172439521dc8ba521524a4f50f54ac1eaa495924e434d10918f534429d0d54427493951514514948b127a4bc4090d19249c5c94a2524349712b0bda6a4ac4d51f28e574a59ea204564910f548c60c948b12d220517151292688949492a22444089b25e45d3d0933048692725507)))
(k 8 28 0x324a90ea5384892a51c4ed0f49c49d292a62528b85389f9522844394a087a4e0a949d073c4970c9434a881929a94e14a8789e9733061e4ad9532865bc87a52146ac8a4ac6276a794d2a24cc58c6d1175149191f40413b43ca5444544809113441ea344808ab12eac827629cafa1e9f8b31a248c528ab24e5482cd0f1429494910e54c86a62054ae24ecafa1e49c8894d1a24c43597515660ca9887292848988f515d4fd292ae2629687f14e5495528e1b43e8811294348a82c52949c688a10b12f24f427e434b1454a687513349c248549562749102a414922225271a224c9687d0812d44a9295241ea6890e1eaa894512e1614a45389115649caa86d12a204a894d262156a4945424424c53dc344344a30a911e5891718a32513)))))
(br 100
(br 107
(br 99
(k 9 29 0x530408614a43654b22a4948893d24e1043c8cd2424ec3395a1f4088ac62be9093718c890732042e49f29c3dc990ee0c64283d4399531323643b88509e5bc63234214a193a15f58c1fc9f26e1f4a587513223c4289d25619c2194a18222e9e89e88b93e3988b9291442b4750c12649d8bf96f60c29d430a58961cc538f216f2b45488621251c8b849c9f4f420eb1a4a45433844a860f29b88789e112b785688631e4793518c14aa48751122145386093b27c568572222de49c414841fc1fc751520bc509830839472764dcad54c2584f13b29ccd26c8983dc9284fa4233439879296a1993089142478319ea12c2b83343dca54f47a87d1025c48486d1ec45466927234ab89d22e52ca393727ca189911a1d42086724e55c3c82ea7b91e1fc1d9172b619c4b08f0cc51d630730ee214888791ec54ccd0a111e3793b0a18de1ec1fc5324e3341bd6305e1ac258860f627c9b9270661ac4f48f18c1eca191113d18d0f2b4056478630ae21488a26296144484791213dc4c8104a14a48491322210a444cd2e42b43c8730861acab8530ad23c27c9b11a27427c90942142898993048b08110a4844e88884245d1213344587b1d422c1cca129c29c3f1370632ce4dc329830ea49c3d8be6c822c7b0cf9162e93710a544891432755f00948993a2a4bd8432121846f0ce29c4d83f0c6358909510bc198958b19511cc9b9133dc0948a6c99250d69b91122a5cc58d1724e73cd394727624e318948f524abf8b187e1271eebfa2625230e9ea861ee8393e2c644c22427c3490a184328710d62c63184f8f626c5305317c5fc6713cab)
(br 123
(k 9 28 0x4087114910d26a1cc1cc8b3644256f2ba45422c931093d4ab0f21264547f13b29c19424c194ad1ea43ca787d4ac3a98207127c85022c609b21d44289d0ae2046285f14e5bc9794f4aca113b08527613e4582d0ea1b41b4932ac2764f9822769a88a88b18254ca10a118c214c529e9081214bc4c93a434af82f12622c1f88f2ac7709d21a2accb04293a29c5694a09d88311e24c9f0e608f29c634849b8d913226a7a87aacabf93d27657426a49b1e5dcb795f25e484a087a87745452a5253c10727a4f92f18323c1049d1164199308f132b993749c22d0f1351555cc8aa2627624cc189d94e4a4528c513255c4d4d91596142087729e868a493b24e63cb79572ee58ca790f4ac2be86899a4218a9788a9422144855526e2c22453d0284692ae6287d2425544984288a24419d1511523c2457d52422c9b8851221c44848f25e528d9052a5e14a4793712f1f45094913e948959273d441c4ec086938a13648f12655c3389d25e9a95625215693983086a5217cc394706349ca19674ec9b8a0aa655c8984a54f4cc22a4786b2fe17c9a81f8fe2745bcbd8631425fc2f926286538274844cc3f833a425541f8c514e3d41fd2729eaf8a493343ccb15518a2569788d13222cb287f29e43c479370930ab2849f14e0e2948c49ea849521265c8999350ab4accd)
(br 135
(k 7 24 0x88a860ac299161ec4295d0e654c9a8cb11e25226ab99332862e22be53b3211eb195722a2440d2b18ba13632c4f4f445424ca72ae6094352427aa4847a52a9894b061820f24996352c2ae304428771224da561268495214e31429c7328408b1ac95a521ec8495a22e50ca4849982294ba8851731424e87b30613699854a6a1b4889514bc4bcd912b27a1549793b0ea2145291528a4d48884da02668b9)
(k 9 28 0x5714c2842748b9291421e41a46b2a4c387f27c2741fc9f50c4ecb913711720ca70a719c53c3c91334e57c39aae1ec2a4869172266c85c8a924c13a478c50ea32c4dc18c4f8fe32c4dd3d1ac27c930810c14346587110a4046289d15a2e48495112218a1fc6585295a2e5212223c8ab01dc9311618ca90ae314444ad17229c5588212153caf8c126e10c838ce07f18a29c4848393e4a4659522e45d09a93e434ab91144c222869b24bc112484c104fa5e5588a9450c529212645a522ca4a52514f57c52465a1a29c2143b9322b254c24d070fe318b1832aea22c8a890a4a558a99214f4a9054a521e4a59092a2504609152226c82a45052f22286a260ab27abb95928a58ca988b12153c53ccb0fe27c89a6a2be1ac458ab14e23c9789f2261e49b95a21a5c8e607f07f21aaba424dc1bc8b28e286a789b92127c6ca569984d824c214ab1829083f8ab43418c2b93717224c2889915644c8b4cc2de3fa5645c3385f3342c620e41824245c7313cc187d2129793d2ac3c9470b62b4a78a50fe23c1bc09789e4082790a558e616c4788d0c61fc1631748f32c18c4d96329c19c9088f1961fc5394b28e41815662965504a394b26e4a446899424524a592f2424ec4288313a234478479963c95222e28209d5049796f1cc1f8993124dca39592ca4d4479562b4528790b68982a4a704e9025587f0ba1e4910a90f2154558999960fe419132764f844d5f0b61fca789b11e2141cc18c5d0de26c25290a9e242a59470631e42743f82e98a4f86295721a1dd132a42a4ad22c4ecb901847a936548750f62b44bc515172fa24a90845a524dca725624a14e2752113251494a1a14e32c484a11173d4978ad13a4f84fa26608a084d48b8e69790d2be5584b0f620c9d29e1524d85d0ab564529870b652c4f8ad1821fc848792566c82c66c8de224848750b60bc1f9372560ce2f93515a2663f8c117229c26d2f33527))))
(br 99
(br 137
(br 143
(k 8 28 0x28a4592126a11c3284f3264ec22c5d9210ca184448ce1564e96b1822a45c8a511a1ac2b4112344552222144587a8be55921172294a306d23c22c3a96617f2ad8308915a304928bb2421a45c88d1522945986b09c2ac51c4d4ab2424fca580d1815c42f91662c278458b30fc22c632d61092ac5288d102518ae1160ae1dc468da23c358962028b85d95713b28c4dc9e9852425c43e9452ac20422cab2cc548318b323428c3691e24a4f5176843449087aa2224e84855952146c58a51764f8669091a22cc888a297245c52852a0227c99)
(k 9 23 0xac94755c2996b11a2b2518bb10a54c8095114724ea2886a6e50c8884051706c8a145c992a21669184caae4841662b45c8a913a4ca4eb88c1127174449451ea1f4348b910a458568889663784052710145c791171ac0ea9b9460a35d46c89094122cc59093dc11a3a97622e4d4a18a336e684a28b7a7667c9e9231114dc62d271111ee4c8561323042e8f70ea2241f8a109b2b4358b90c128c5d91108522239523316a391e1350ad1711cc9da824043e96f2a248ca29112122e48f0ee2ac258da2b25447b9832e2444a18bb2422b822e116909092ca494155d45d8791022249392314224645c9087928a4f45197b1215bc22484a4e274570bf92715c7a90a28a49c5192322a56448d511152145c96f1b4504424a126a0aa35a0214a4851127c3948a891850d3528a6c86cada5546886caa227c42832a222129e860a2a4c8f50f52028b85143444d9451ca1f43b8558c11722a4731664ca461ac4786f27aab88aa7648448c2cd4127a2223296d22a15690823d9513aab8364a30fab881ccb345c1cd1519a909612da2de728a51522144c89d0b6a42478d928a45ca39554ec1cc9f0a33d58b276b694627d212022ac8893d1152da5556f2963344449928a08aab654cc79612864f4a0a429a807e518b348c559b21574847d1210ada42434a29552c2334b6a761826c866a024f448d1122c1b29a95127a1bc3e9452ae2e44f93b2b6b2863c4797748c3789f4dc4d49d95745c7a9275d53f))
(br 102
(br 135
(k 5 19 0x2a63da7a4552b0532643e88107a2228f8891b25642250133a1a4ad8b0a4e45c58450d7149459545)
(br 143
(k 7 22 0x56885142429b2459832aca30f21a43f856932234146318bb11a5285595220e3e85d89614528cb90ad11a28c4c8bb28a53850b6664c5fd730bb0fe2644484f0c65aca393f06e4ec83aa62761749394524a0ba889352cc0c6b195726e2acaa92528a5644950912b4d480a4628e4f49a9452b2364808790ab54428d111276cc3f8670d654c57)
(k 9 27 0x1370142bfa2e5c5630be1dc2184585f2cc35859842942398750b796648c4850727a51ca188926e4d8b90732a43d4398b329c3642b48b2642a4598f63f84c822cd926a48cb189a91721a4aca127a021adea18631eaa392117f49c1cc7b0a11a455c771fc5bc850a08fe256119ee41cab06d1329d8b19252a2518869532a224a5453721226eb7850a4241c7b84590909094622d630d2225271230f71cc3d49194e142939531371dc142428a6142218ba8792cc48c5993733e494a89531b2458fe2ba2869593710949c26559141514285170992568687b951454212b2a46116808b914127a2044c8a521a564809121ee28c4487b0a21d4ac87f0d22825289921449c49d3d08910a564aaa2e908beaf89b89e8f5286504b895d096af8399365dc8683fac64d43794b2764851103f8e628c5481cc7f0a10ac5388b10a28cb32c615f17c8b85719c15c270b30cc17c2ca2fa4648428c8b927172b195318c132518518ea6cc9b92722e19c9085e4ec28c809632a24341e9710e645c358890fe4442da51916484ab8692a63785c4af91717c37888a42a189392103b0fe508b331e4444d49092b246ab82f85e5d4538508fa0a72949388506d4049d8f71021d45b4888f72b43f82f93254c17c7d22c1fc9b2ac458f512c3588910a45c9393b2c650c4ec30e5384e364428b31ea49c630e61dc37880a8a1465485087a2642640e68a942214ab0a130e0d87f02154548c8491122e4849396326c202594aba565148693b1854842b4a8a2a2a29b85994e45c3e893890ac619c398b32863189097248d6d033a462ac4088515a2e4548d21f82ad2141d3f)))
(br 122
(br 123
(k 9 27 0x1490a4a6a52c9f93b06d2cd412de2928796127a1ec519512120bba1e1176049aafe22a9fa922a26c89d93d0fe51c5595533e234a89812fe8489b93f14614c59841d3510abfa821494ec529772c645c44884956b7a5657c19d0be2c69f8a928c299730bb13b2b44eca115222452ade13c22d531bc2e40afa8a448be5d8a90bb1f4538a527c2b85251516329c278a906745194b26aa186f0ee29c54851a6e2f9761523d84294a318548a32a64f8be16cb788d2762b44594b0ea2942787714e10c3db0e10a3f8a985094645cab02e4851522944ec8d0b922c4482f91e69ca309e1fcbf8570f6d98a98962cc0b78c2214b914e518a929654c3e8548a32cc2984f1760a317c29c6f2a612d5f0891722b8478a31ec529870552ad770409461dc548a511a1464dca991e52c57c7b15f29c458958b92822844582f97623c22ca709aaa283855a2e0ab5453709daa2c785727c11a22c479612d24f95f28652c545375fc13b0d571282514b19534fc20e5d97f13c07e51837976116568a514e5fc3d8ab6cc50c478fe0ad4fcb31cd29)
(k 9 30 0x431511a21044ac4d942234bb09629c9f88b89b2cc2964d9820a6348389110e5184a5029d25156444bdabe5bc9b8949360c69f8a5a2e24a9a829a560c12a49f93e2a60c69e8430ae12d1f052d3f50c52d5325664c538672ae1bc8f9163584799b2529384d81663086d1742488112b2c61fcbd94b2ae4d45592927e49c9b85da2e0cc2794224e2828b8653041ace49592862aca511215654a7a398524252a4a4aa593513e0a61b44a54954452c710ad0ad4d4d92ea28a4a5090ac87b29c0fe5989b2a4a889f0e22253d0a91362ccd109a89b5843d92510754495a860ca204364548452d2515251125449f92b32a4dc8f9430fa2b4c1053a3e07695a223c89e8a928208f5bca127a172368a711e2a45b4b2ab206aa58a293614a286568a727a2b8894fcdb9a14a41bc4f054a52848c18574d457c2846f49417c9faf62eac3894ac615150c5a53f094acece88916f14c688c109e574c397527a2e2958c18948de5ed3715f52c50c5713f4d5071291154fc95a222c661c6094521264c889151ec1022347330e13c3189d9120dc214d915211524a608be15a528d102fa2a22a3997215c0631c537312574a28d107e5d93e2924f40d65496f4ec3395b1112a223c2b89b2ea2228a89da92a186329658457d59088a766553713b4d50f060d155241529fa5252c5bd6309dade9284d8a513e4d53d0892822b446aea22c26d0949c0e50c38da4f8be1ec18d272c6448ae8822863986707b1a2408ac8ea2b23b83995a102378a90892145295605d20e3045f1091820f6235630338f67299315d60c2a52b26eaf8d093f0cc9a82f87b1b4d9857cbb1071549f15962c0464ed511355744593d08b344564770f619c568851022a4ab01c5594a49a9722be528529451829385747ca3))
(br 132
(k 9 24 0x1d4939372c227c468ad14e47c348a5202344394568c1574558672aa8885d0735cc3958114351c3953715d4942c69f87f1366dc4799f30251cc7aae1425489b892a869d83d9370d22aca393f18c23c4dd252ec4ec9595711e3949fa4e22259823c630558d6604ac92715252a3e9e8205270d94dcb88d12220e63652b08f48c4fc6c8be3942086c8a70ee22c4e8aa2e40e63953f11e49ca1058d3b57cb894313b295251832e24a44c9361592ba5147313e2ec549810e52e4444771292949b89ea4e27a92a1e0a948c444b921e49c4ed5951c4f51f28c58c564731362744a4ada7a2be2e4a313b54c2b8aba825449183993d24e5bcb6a7e27a47d5503dade6045d99534a6d4329cd36e4a4b695d27614a9e9a14441dc4f9552be2769eaea2225bd434841942566c95a1614eca50ad14a9189d08d13c1dc6c8fa2a45d84d15d15d11e5294212b1021945693d2763442d8e65b43b98b26e1f4750b78a92fe1d43f93d4ad750a12e42843a839a763489d8b31762e45493d5540ea95aae05087722c598a327e0fe4f88d11e52955484f7)
(br 92
(k 9 25 0x252524b08b0a4a1eca393714947ca18285451120de2244f92358450c0c228830a869d850a2a27e2856114b22a269022864288aa225185853b142938a290d0e248c52d351610a347c4491124614c3fa523124d4b3a4e3c84ed490a323e45d3534424a22a68a92ba845d3b11f27e24e9a94958c2de31aa60ba5d83f83f22e598948a62765192311f554a1a4208aaea9d8a110a59c28cad96760c52c4ad451831428791123e41d292e654c52c839470e659d6324a48428cb311f2ec918a48a61fd510baa862768a8568b888930e13e1e96119d28aa494652c214bb14314d290960a1a5621450d3b4a468955143484c595b2ae51d731292869b818d3b13e4ad5305c4b9a8a94ac62925150d0fe256598a48d21494acb184d3128b84fa467ba3e428d66142b8bb1815249f9992da1765389d9ee26a269550f73943298d085454ab88f9a24344ec50c94892a76a485326a48c0e62ec8962c2257516f54427c56a2a0b610a8b92314aab84ec6b2c660c4ed732462eca19570fe5c55f4840fe4ec9f90a1f4ab8a8a3e51c7286511f344caaca13547cb68bb332494869151ee55c248b6aa22884ecd0856885455212f251c8f8530f24dca283ca6a144b89232ca3484a55127e45c4785313524a5142991215c7b8991ad4545289b1661fc454bb28e434ab8691c559)
(br 82
(k 9 23 0x9b15261c61c398f623e1984eaa611e2183995a20e1acab14b1042ac4d8908670862a4308ba3644793721e59835850a4243c21a8622215a9e86523e434929490ad50418d211360d6364728990ea3d88f8d926e43cb309f8be4842248513219c54956274a3434519692de55c4854325651c4f98715f34262c62d5d56ca58af92930e1464f9472964ad3d0ab15a2a4b287127aac8548be15f505371072429a89fa2e2c2878d93dc12b3dd2926a4fcab94726e43451833a949ee49449451a963169aa8222e4fd491490afa2e35a022024a4ad93f26e4945d8b325629251a1e08515a80894ae6394ae8f72ae49443ca48c9a7e4944fd172ae584729420c2c49471254dc645234f42c6518518d68fa8a30e22ca289d88626429923056ac25189d966145184d90e223e2d694a0207b18c5d4a30fa14e4d8b320e5144a47115214c3faba0752cc25280a8a58c4f88095a1524d880b162642b91120e4283488fa8a2146c8c3aba2a491ab23c85ad471494046c89f1569f855ac616c5d8890995d4388b68354ec3649db420de4e946202b98b1a3e2e63484296d11e1fc209732ae394ba89d0d29181fc538d95245aca38850b31544e8a30a347c4488f95a1664fcd94041fc8f8e241c7916f0d210a3793529627c0ee2e83f8b61a44e8aa2ea1055d09f2b41565984f8e69d88f09f2b6519234841fc58c58d571749f96720e23ccc8e528527)
(k 8 24 0x274630ad4a429c7528c8b8ab07b1564845d4a31822e89086091ec085088f5cc1fc9f08507f2844e89e27e1d41cc55a92214691632923048b86943c60c428f20a2b06264a30ea1fc3e8691566c8258a08ab166bf81ca3fa8216c5d89926e51d6f28aab8548a48f228c63c4f94e296bf98310f0f659cab9872fe5bd4306b54c20e1e49f1271749584fa8655c8b94706643cc10ad10c1aca5a7e13f27d21096449910e654cb99472c250c4d44fd292b4b390d10f4f42845f11528651c9b86524e252478732a41128aa220ad28a51a4a1822e88a92721e538a593d45c1e4444a715a4f80d6394c15245493d39250cc397115a908c61820ea4fca322e4f42561e50f27eb8830a8a13c909662220ba4fc4e95726a2cd212ad3b)))))))
(br 76
(k 0 0 0x0)
(br 93
(br 123
(br 102
(k 4 11 0x1d2a78a122e29c5597f11757c4346f2de43c2cd09)
(k 9 28 0x504838812a23448a82e8a5068afe898a08a8a7a5155f0562ca2cd091733169485295f2e4242afac60c648444891117514c5046a523a48b9211124d46d14141ca11135644841745097d244b887d2524d54908508d14ce39272c662c839611822564283b1cca11150fa488a2ab22241569aa26112a48a309a929224b881c5295446081714632855a122be688508468da0a3514912cc29222caaa56564728b324e584588d131251c848910d2294b93d42948989e9732521caa2abe085594af92132e849070ac946a4841c5f2925c42595f2267a85c9356cc12c89a2e498558215290a10d28a8891a20d2a090d27a4d4810b95cc2845f08522e398244ab26e8984f49090a22c285131724d58913509145c86a8e11a12f284b95c444c7d0949152e44d4ab2e24984891732c112898e510222ca48ea1a214290a1228a1a55d1150b32e2948aba2e61450c8992321e2e5470938ab63ca187d2fe53cb790f5740eaaea6e252a89093d48f01491e28c9192b28613eac87d1494bcb290f2ae13e2aca59452be11ebf93725643c5055912b454f51273a4a884f82ac9f11e7a959182948659021454ac8a8e92e424e50a1a196584ae9291464d4918ae9424aca895728690859d2b2862be6594b26e8494e0c393e9486f15623c29e9092314a2ae2f83a9d227c28d272a24dcb783e95689847b5e29e4a4ac85f13e544b8a8a1214f465861d3d2de939470a54dca282ace54a55f12b13e18cb189595252c8992324e4844886928e0a34acab2e2242658b8abe24268a122122125157314664c91895a42242558d126a55c4897122e97846a920a7a52514899232ae252af89127a23db528e10a25241d4f14757c2448f18f24eae849b5e28e3ea822ba48d590ab28e4a4a2a922464f448d612e207529ea0a6a54495b121522ac59a121564a56f3d454c0e6948a511655d2b1221d4af8e91a25248a91743c77))
(k 9 24 0x8f8b311f39421e3a88b202938589260a25c827893a1e9785245151421a838b94a42e47295620e4bc418931562e5171533a40e63b8a329247c27893152908a9a1244c2c423c32ca34a4af9430f502cd5f3049a88b2ea93a9217559c22d275742c5530470f52de54c5cabe688939d21534244f0d151c26aa3ae22121011d24bc6d2965bc929211214257117226a938368f527a1dd290b92e24bc7a85629462c49cab4dc5ca4a53c9e8ab252294598d912b26e51cf5122564809111113444dd5314b4855f09382fac65187d25e6cca99931665c494a928f8a48498999ca4bd210e547c5245512b159155290e92742c426d212aa52c2e44d88911a274630632523045c8ba13a4884e8b9306594be88d0fe2143386591f1b21cc5c94a51a4e10a48cb29510fa50c33877142558518429272ac4dc509512669e85591e156b8858a5225225258ac61a22c4b93d50715911f26e32c9a92f44c529471b25741f4f509b9624a490a2a1ea8785049a92f23e8993d252364b1a8a0b958d070851ea9384bcba892a262945d2422e4b345c9f19a19a19a8f845c5d4bc47c2ea4223e6084bc5994255d0f034a124785c9d226c1a447c5591709e0fc47933182a2a922ee2c660a22142524b1a0e122484cb072917174ae9351527a87a83190943c4e92106f2e48390d0ae334a305288919caa8912963042424887d30e30461d2f11f3944ad0914932c2cd1717414a2e94b1522348689d26e1289e91716632c8f0c1165424a30a30ba1a49b0a32e428c8b8e50aa1f4849ea13d4842850d22e6684489d09127c9088397217257d1f19a26cab8a0891091484409831d4e949ca7))
(br 123
(br 59
(k 8 24 0x45c588c515a20c748e514e15f13a2cc2948f0b345d6105991eb78ad49c45cab09d4541cd5308ba4ea2824527364a885185593a29c498910c52ca53d330852043a8b32e2544a28d94240be4fca50b3524aa9172ca5c468935159364a094522a868244b314618c848ab0de24ca9a6e159135505172be11e9091514151c9b93310914ac788913a1261d43195f1665445196211e3d8570931621f8498498d2278a28931462946f15a0848851523a4a886f1b227a7e1f42948f0164541f956898729092de5241f8894ec6c89d28a49cab15a17c8b8a296614c3f951145204b88b14a44250f1290d217c5285292629c468891292c44895128a2b4a086cd2929e6549988f2e22aca99661626889a93d44c28a9495d2ae4ec48889a4e8b8949491ca4dca38d122e24489ade1292a5150d943cf5)
(k 9 35 0x5480a95848394f4d44e9451414f52714957c1132a53510a5bcab855a2a54c4ea2e24c91054a261526c85715a54c44cab1134dc748831263485995f2ea4d44e9451fc2a47d0a4abe5b4dc85532a1226c85f0ac9223a94f22eb089ab165142cce949ca19532de07e9b9572ba4ec519ca54494829e4789e94e29e4fcb34a4b78395412ac2a53b28e1660fe2f89e91e514ad893a9e152a39852de24c171205294fca1a92089204b3943342214c094f0e25b5592ae5744fc47aa61b21b24a49388d2de54ca910a30456a2e24e9b859aa215252448a2a24e899ea1371621fcf52a2274899a20b318a58c8383f86294eac8c113a5a46892949d0d0498732a4428ad0d2244ba9551564ec195412a61543a8c52a251489827ea79374a4689668482a5350a488f29e654a39225749da4e2bea28572a64a423ca487f07f1662b42cc5514e5b46ca52514ae8a0a7a7a84a442a7e314ba8572aa4f4a296724e1fd0917f226868d14cc4cc9a8d126e4550f062a121f44cc608891562b43f9ea244879150949132a46288328a214508ad1822ad171173445050d1bc57c0914fc9a93d2829395654c468932e24a4a194f14654432a4544294f244c19352a624c4e97125215c8b828ce514213aaa93522a89849cac87d2122149a95224c3f89d1124a47311343445c2b966212688b123c62857c2123946358c1993321a2cc51a4e09c1cd170de24c9494e9081ca3884f4a91844f4b3089a6a48854d334241945853d16639521121274538a10a92425885191247849ca94342455f12943ca5))
(k 9 28 0x2be234ab852a4e13d2943d85d2ae2441b85f22a4d43f9525c434892929286544889152924d49b9471e4c18529d21f46089396215c4dc4dd0f09113a14f5bd1f2822c28389e9352829b84495620e43c7f0670fe3e89f9352c220c599d229286a4e5c449d2902744f0ae4043e8d918a2b4128b11d2938831a42ce9089324615c999430ee24e1ca9ba7a09e889532824a44847d4241dc938b64f85193f0912ccc995112648c4ed372e260c3e8e909d831862a76939575249f9832e213727c2b8ad1824ccaba125448a828c9a983302394ac94a9487d0a53a50f15654c86a8a05892616227d27286878ab24241c27a2e0a92525bca99630b6146408ad0a32ac294b128a23c9f16655c398598af8612a4ca98327e4d46c8b8a124ec28c3a89b93e9384fa2e11e5289b95a1152a26c8a91464f4b1222879ea26e1330e643ce515a234166484912ac548ad0ae23c3d8891cd5f0242488c672ac61091748687d1d42cce916209156c8688d07e2b44485f0fe518848d29391110948c4dd15051a4e3a4a89012824349a9151122b491971156a28ac93d24294859a2e03a84f4b32c67292213e8a91717d514245230f60b12ac4784b0fa2b44487b0ae5147308128c5496549c9490d3040e609f2a5274f4524939462529f9231594544a5711454d4304b193f0b313e9392909128c729020ab39494a12212a881cd2711217c518690fa234a292915aa089f8c12c4889ea1520e624245c910fa2a45694721e2123ca4e3a49d0518752fa5c4a891113a4849113d394498b195a6148b87d2464a483a3e1272ac4687b1261bca390d13e1e43585b0733141e8ad1625294e06b11c9d86d0ae26e18222e15a4e8b35ec51a4e338f522a4cd13))))))
(br 85
(br 107
(br 151
(k 9 26 0x1214a488941262404a884ccb90ee4ad0909a90915a234958850d9434529270aa102484e52e49712913e2aeac95d2a239454834a420832e4a5142242849352827b85a8f719c4e8908a089094a2649d17244415f27533282222aba1a24202e51155c974352d0a0a92445091215744044cc39a524f41cc1b24c93d25256d730c620cc189321a494a1a8251c2055720e2242052139410d1cd41142424f71112124a4a0a5645cc501cc279ca4085d3565d5672125342664caf620c5f58328624c4a4631494445298a4d44ccad25668c21a18a548914ccc78732565449a8931ca4b86c90d26a4c45a9290734ac909ee45c4309d2022b25c8a0ada514849651b24c459c9b93d14110260cae96d13aa49312a2121394849312a25c82a5492845bcd94a450459d2555c1dca6a260b6a02998d94345cca191336e4cc9893d44425a2028996959c31699ab26accf93131e445351333162ce8992d2124c460d210728e62ce949471674d4468a55cc05f524aaade25ab38c623c55cb3b6e938252554554935bd733dc24c409210d91212057311e12d4cd352ce1332044f0b990236824d932344b4a89372624f49aa221494848392721a2a45292a0509029091108d24a848889b2434494849212a440412e80a664f488823262364a51dc204b294722241c479061064448393d26e4c46cb06bd85d4bd90113a19c932264d493a2e1262bab992924a4f49b8a18654baa228492916a4f48b90d1832526c97129a5956d0972125a58b16f5dc5255726a2de5ccaba8a1110714a4368550712a225c95071274ba8a510939456ade1b2abb26212444435750da60ca89291722a49a9214c41092625dc732da554ab9515bc5293537662cbd98326e51cf74acbb)
(br 79
(k 8 26 0x348e5092154189130a2424988d91522442541524348383990a7b89527a2e49484da022849912e484c509095120222d292d431450afa09c24e459412624246c95311e264a92a4d90ee5444aca110a2444e9410a94843d9312122d4f72861b24049527a0d289902252204ad04ea664a4cb06c93221c484f716a2444e8ad1d44244a4d91222144e90115a3948b8952822649e91a28e8884a4888d92e5350838994a4a395925a4c415a908d213750d0910a27a8084f5011ec204254628f62b2a186b10e224d907532c50c204274a915a4ad2921227a9b840a0e24218a948a0afa509471b21274848089090e9a88093226aba82bec997d29a4c49a8afaba4b4b788528ea992522a4844ad7320e7b8a61ee1431cc9393b28e224958cb3648d0b7a6e2f60a6a19932c69ea22141264ac92111a4ec9a91144cc7)
(br 71
(k 8 28 0x2421ac9689324e3645a87b94a23448513132102888ab9274d4af8870174a90a93dd2928e44c4284d422a422527b9511295041a48508540444890a120ee3294d1554442a9022666c8548d91424888896a12641c328f50ee2a4950348d92847518f0f726a424a9234364499252261528092d29a1d4849210812e45a9ca5d81353dcbb4845a86b1b21dc394950c6569311b24b49082f10624c949762527b8871ca26a2243e92d10a54890ac212632894a0e26c3b8548b92d449d010a919c4b84594a2644a95f4342be24214a5258f3dca912723449c52a1a534364504509ee7283096a1528482799326621c848a128657d290774044b91132c2b2504508930814f49b9532de494568b925a4a413528481484364752ec658a516a26517)
(br 154
(k 0 0 0x0)
(br 175
(br 90
(k 0 0 0x0)
(br 55
(k 9 26 0xa51494049e850d0145c31d3122a4ac0f750440489295212a21491261dc38891102514a893124a4ac994242944c95a14a2ec90a9a0a54846c95121a668909721263dc458770f641c9d8950c549c658751321432a4c70a924e848908e61ee6c9511092b441c7b972948b186392b0ce4ec4caae4343342b5214cc94a2222e5d8932564eca180c4a131c99a4214345c9da022b43353128e0a14a5090cd252544868812622b4991173644ac90a2208b484949720894840fcbb21a27472a261764389d94732c55c2a8d61b229484927172264948bb3dc54c54cf741c1f05da0232c398f71522b41129098a08529a58c8b8a128a434a52e431c5d97f196454b09b227ab297114d42441c4ecf708b20e9387b9432ec424990652565fc5d98324e6c84c9212e42549d4a41ab2ec8b14331c2ec989151b2b18b1a124a5116940a129494a422421ee9d9492ca3d4a90a52149889387b4048489515736455d2b08098a8685d885069174898b912a728284bb0f73647512b444484408c51726686c93229249c4543dd2129a49ca394256454c77089214142849ea121256a197b2ce1ac8a86328e888a9a6213d50d011bb2ae6c98e1520fa4ec4254331c86839a2651c54d171174044dd1132d69)
(k 8 25 0x1026289d03394a548d90a54ac314e50ea1b24cd2912212b55c848e54ac888889b268c8995920220c3b893ace0e64448b0485412050919c2a54708b050cc514a90aae1529b87728e222295130a5394530729312b244c4e88719c908ea1ca4843885624e2c6908772a6445291431434a5072ec4684253317228e808999b2444668912624ac9908b1720ac7a8771ec31517029489a02284a6a4e4a4a896327654ca195712607aa4ea0869076314be943126848d919a21ca386d22265812920492a2e3649888d684c795708484c9529e92b2ce1a4ba839929484534cd28a275270952425657d0ab9029b827a39aae889a31532aec193b28e2563349e925152149484b693b2a65648a961504a69070d945c8093126e176424889150e6948445572524dca39635bd430d91210ce4584e9522643584f51726e80927294c7)))
(k 8 29 0x55d172220ad130e258c3d9830c66c9320752544c94241c09522e494993657509910249c8397b0aa18ca694125210c970279428086c9520ce2a421929294c70952744189304a51124e41cc722e49431d2b1012124ac92880a527298a2564a4888ad2269984b4a5152494989760cb25c0a910a2998e898d62e429a50869067093ac65d85513a528338ea3942ec910cb25c4a5091272528082844294a5c8568bb4452113122e494849152662c6908b92226685cccb08154c9892d22a0c631c39a52252b295719349c58d470c729449937226094a426accb11364ca38932f64243993724eac848a9a2524dc9894505618c4195929a49ca38912265d8cd0508a914c2eca50c65c86594141cf7))))))
(br 101
(br 136
(k 8 25 0x29c3c513089868a622124c46125a2625649e9671cc25cc52920e6908a48724a44248094e28251cf14fc1b2569590d2b183d2e2344568b50e68488493b27eaa8a994a06144d4713f2ba8089d9e28f98e0aa8950ea10e4f89fa46294c74248096715d51c898f157c27c7d10621244c518732440e62124fd5514a6393b12251d3722a04a88d26e13c8f8730fe25cd90d92b428e4a88718a13c3f90916a2342551f1d4234f1142638a38651a22cc3993d26e2492109714214e4a96926a45447cad1824243b90d0c74842b5371a4418913340e6689ea27e47933)
(br 123
(k 9 26 0x12222e7294a5c427aae8a125a2a4a28971ea4249890729294828c774cc1523a4508d91822453b19a60c3a53320c57c54aaa1822c65293d22a54c9994929a14a7493151c9a86c860951234a3893a820fa98849cd921c2052d0912a44c4a49533d41ca242488a1112a08833162b43aabe17f3644099a2fe4846cb3e19a394e903995215293a5215a15240a123f8364418fe4946083f87d2448a8a71d22244a92909148426a5995a5bc8b9620a54d48687d2a20e5294204c15bc49d290f52d4508548832c42c4872aa22e7484cc911ca295211174ec28e5bcf52264349093d4c407a952615351426c8a51d21dc3a4a09ca2628693d2a61428a9172c6729710aa1bc4995b2ae0dc468e9076544a993b22a4cc988b321a6084cc811062841797122e56c469532ae394284a54841523d4e54a58f0a92e24a50923c24e62c9d95926e54cad89396631c8684ece945d350b14b44d5510752268a8a898222a9e9491350a92c414c9128a2149e8a511a0a944c3b9d2525310e91132c22c444922162c2949282908b09310fe514cb9672922249ea520752c25154125231d0912741c2c49481d4d91fc90859a1219a6389094a0c2b2894a2e2426095a0585592424dd3527a8995121a0d293893a825242427490727a4b4629492a2a6890941304295293953f)
(br 99
(k 9 25 0xa48e50a118a1545a925182394891252b4810ea5e45047891524a4b4628b518222672949092405590890b086712a4ec988e521c1d4d115a13d4108d27c1fc7312326e379b20fa0fa2f95724a097204cd276548316919272b64c4d698f19a57d3f1ca52490a1218244cbc96928a544929152621bc4a8cd0898cd12a45437a824b4d916a2b444c469e225a848a93d45249fa02344339511ca27e9196f2be41c9b9252923d44f49d15a1b24686292d152788c103fa924fcaf94325a84a82b288986747c06c946c98ac8e527a14680840a425d47898f0a31b24fac610e254b32e6938a903a93a24e404274e5306454a10d12d440447cd92b4454a091a28e405790569152421b42fa7e47caa9010faac83693e1011f41795213e7aa2605694722e9f91f1526c84084a86b0de0f4398a31422b44084f0f66c83aab2454d114e484cd4d428c09e3943b97725a58d230c608251856a3e1b23997349c0aa9391f2860c4219070ce544f11821bc548438a12b219c608731522f8275011421bc3390726e47c468c115260c7d0b19511822a5593069889e9210a32025cc9089f9ca2021d4ad1212e6be85853f48d5f1590ea4047298a2bec884f56324239462b0624e2ba129482088485095a378a320e1428f93128e13a0d63987116a21419c28c438de22693902252146184429352251f0a723e4b84392712e28c8687b10a66a0227e57cad94326a55c9191713f40466851a4e49449c919732da56cb394d2864ec9b8952be4b42752551c4049a9290ce8f8585290e5404189352b42b44a9731ea2744388d28e9884d4cd22647c4a9426c80e6448a30fa1dc3d9410730d23783790a19c5049d404468952a4a5)
(k 9 29 0x3a46c9252a61b2948589e2304548670d109d1226acc5a4e146898a92a69a844c7f1062a4279231a44296f1214244d497121054ac6091226b18d949cc19534d47496f0a34a48d01229aa4e5743794515213549c549094fce59af2de15c9b89728c25cb30d260ca9af616727c4849383994129251cd9142404688e95bca193726a21cbf8a9a3e57c1011d2529ab0326bb86d0ac39a2624ca19572b64849da6a2421529a937334484c10b094a44d41059a7662c398863265052725d3f03353f049a7e8091f1124b8e91ea18c4188f5ec49d291628b859852a2e48c1091ca39abe2344390d12a23c9f89f09108c3c44d4848e62d456450a52304588ad16a4945886511a314508c1129394478808b107321d5f0fa0e65290225421c9f4842c43f8914356307f3342743312e0b52042049d19a2944a4a1075304918b12cc252409752ce51c4693d1ea4d41cc8714a254199172252711f24ca7027a1dc670cc59abe2544f889067122279350b32523f8b119a25c919474cc26a949151a254c8b8872de04e93e4b433aaa20c505232de07893e1d55566c6092912d1821acb693733619ca49465ec9f93b0d2051b2619ca493f0ac7f1061229993e10c398a70c6bf848d7f0c657c4b8730ee63cb785f5cc12e28521395270a31bc8f8938f12d2344c38c1146544cd12129507))))
(br 99
(br 143
(br 82
(k 9 29 0x3f8445130faab8ce5244a9211122223a86522c119b33165bc44d270530ca8086b08b1ec51d7b14629c44d3b08ba264046292712a03c1328997b246568299461532b45186711c538bf87f18c9dac612321d2b03d899226568a92022249f8871cc1cc0e65689915215c1383b16351c6707348c15a398860ee319830670ca598230598272c645cc192319ca39530469588916d1b26bc198230e61ac2b45711260c15c4488e3d49582b90e5189589ea2e2da5683988e18c1192312e28c448061522b228c669e22249e8bf9575244c84398a15ac785197b15c2423c49895a1163e8c508e8988092e2985e1e24849381f41c08e4587f0ee57c4a86324669c51c671460ee438a720e2ae9397613148c3596f36658c58c3330619f316338b996660d5712b54c63c58d5f12e21c119532ec0e633a2622417445d6309922c358f618c25425cb78ea2ec4acf11523d43e8a387d4c41dd210ae51828ab3913364668770c8a9a4d4399651634a43594614690844a221a501054d472549f86710e48c938b312d27e494d49292625cd63322284284888f144c5b5011013346253d157484c185999f2a66cc6696322e21c6253d252102c1888a42958ab8f62987892941c5f)
(br 136
(k 8 29 0x13e6889915a60cb68bb2aa5cc4dd5727a51c9d9351462ae6c8364731822d44f93d54454c5d8a6a8e2041e9b2654950674d40848527a59455cb516629c6289a95a0e24d4349e226a5085189e93b1469589f8a318a63cb7a2610aa983aa6a4c4991512565b4988a72ca2d4628a1404cd05d90e4044f93b26a28c329832244ec9a9892d248c55ccc9352aa60cb693b44cbd89fa62225a709d9124f45192b1692aa4ac51a7e909292921ec4dc3389b9764f49d92316f0950ca284b68a71631535d52b112276b98b35fc4fca313126ebd833a7a3989d93f0a118ab190e27619c9e8439464dd8112e27a4fc3655129a5649b99a30e27c7b05cc673369592326e25cacaae0ea27e21c919732a6668d3a762ec9892b51c27a2085510e1ac4a88d0ca2842541fc7310e3a8469462b26695a848a68ac8aeac65c53d157157565370aca7abd834a6a0ec26aa893b1445456f05753d424344514c41429a93d4a4f5)
(k 9 24 0xa48fa1cc788d127a2461d4cd1491ec8389ea123a84aa62154599451452623b8a70ca214908890f62124e842547304838424c09514b42854927a212669070cd4c4334d12654d0d93d43641f4d10ba624b89692fa4b490a561122345387b12a41c1c95a2461094fca39871a26dd4d24e4ad01051b3209e514a6b0608c204ad1761a4664730ca6ecd3856825cd95441b243a0269c28d310732a422c99073087664671011522b433a42072242278990654045fcd91a42747d0aaac649d8344c0a6c1a5629c2cc7b121176ab90709524a4f42b245c9555436547159124d3828a622d44c4ad0a15e45386c95531e2b48b856ab229c99078ab2838aca4228e5499a28e2b4b192b0751b2938c1a0e1ec53a76095095564d927a2c6b497917f2b241ca395519a19aa989d946a889d0a88e6568a88a127a29a66a6213a5984e840ac654851cd944c3c5273d53503c45250115a515271323069594649460c28c871ec28c5744dc56afe17c3a8a98d21dd0914e1469d8b19271ec58cbf8fa5cc9e884a9aac8bf909276264928b50f61a4a99732469890706254524a57ca32fe4dc2549b931256a994d1312765f44482ccf14d55114515a93851a7a2c628d093d42b25689e97d27e848bf90a3429a90748529)))
(br 79
(br 122
(k 8 31 0x892542991528e5943a9a25c4288f710a584388c1039a823dc690955e43456914326e4d55909a959344438f72fa214a396f5342b234a620298ea6c95a2d41ee4dcd9286508ac8d90c128ca38873c436406b3046890229aa61e22347b8c6051a6e49ca39430c6565414241b2409520f715a18ca48a3081274d90f7224838939e22869e8b396a0871462a67b902548424a109b2a4568d90c6348364f70ae524838a9943212548f15641375fc93907286508a1a7a564518ba9489692514d49c9a96f1528984a4a326a284a389ba86346bd9732c644d11)
(k 9 31 0x5c49526cbaa621f43394531657cb397322e1424fc8b87514e4c49b9434ec4fd3d1cc5d9471ee5ec4584ec730628954ec268a709e3644487f24a21c10e4d8532045483f9823442f8a71cc14d910871d41cc7d2ea24246899006939835fc14d5311150c2549da8e22ea28204730ba7bac61120d21314fd3b068a7646862942a087503694250cb1a6a1422023c4449311a21275049892534e59ca927626a338f726e40878a9a5bd2d13115a0fe688c112d5cca3840935282344609422741cc3e8ce0e69d88b1ee4c82b29881cc328c51a44c8a09e24d4aeafe0338d239b4e25c195434fca3a228981e2888d115122a3c4a29322249887d0956245481739e604dd8509ee8984dae61424dd270f726e11c2e9532ce4fcd91994b44fc672be51d2315f0ac0e51824b5272a63dc7328e18f59c988532561bca29af33e48c0d969d3b3dca994711750c88ac6246af82b1163d893a0e0fa1524386b11a262889460d92043285f0d91491b24948127a51c64c6c93224e2c63997f17657c3dd532564849e9471d4530d910e4b47b01a46b0fc1793714e17d3b137234339a70c3a4626e94895a5a4849293b50c4ec6c8c609924696a2612914ca993727651c3188d147089a82b29255fc93891a421324854d14750c63ca1a7a508438f728c06292a399552624f45555d2520d653a7e13c3d8a31765d4a48b19234ac28629923143564b7898a26a38c588d13a2046288930e2852144509))
(br 159
(br 31
(k 9 32 0x11107324618ca295516a535091650994445389894113606c689372422a434b460219366c96514e9199a1465949da262c64c5590a69492ba4543e9473365146c8a94ac4c91355c6ccbe96636667c1a5632fa2a4a497728a12a98a8619a4c5350f71115fd2920e2b24a4a19232ea11a2baa08afa523164b865424b283c5631469384ec9526426cb3095a2250484878a4e2fa9892108a668918b8a2a49c7b92d1422249490724229d350449320d46893b0aa132668a110a14225a1ad412ca3484ca6a22225c49c991e2334b69910a3454969313647ba26568b18bf902284a998b2de6fcaf90d2ea59d412b64f4889511234dd9329229c5fd2b0b1a4ed394500d2b19b229cb693d2cad395b28a564a493719c444a4945151335431114c417f5051321250c989454b426c888b50fa24e968a74d49080a6b6a4e50c98a521b242454929111264a3404212348a12ce5b4be94710e242a98b32863dc344a31272ae9186c96d2ae8984ed134d4e5)
(br 131
(k 4 6 0x68a76334f115239460927)
(br 47
(k 8 23 0xccbf86c8cd28c48c7f0a31ac628a71bb0d6398918668a958c9b93555c6ccb311150c12a2844497d28c409573662ae5984850948c26d150448a1182334a30a35fcab8abaa6a3855d1314714c14ccd1123049086b12e18c690b18beaae88a860d1274204cd2a644c4b8f10cd50c4487309a28c28cc506c99a2864d8b1a2649c4e8a30e64caaa3a8a0819c81063264505093649093d09928c1b24ca92226a6896a52043ac64da2258c4c9352b23c43482b1023b8b324654cbf91309950c4b4b088929a0d2a09311364acd90a92863884e8438c28894a12b26c1c87d252268a8931095504848490ba1b2344691521f42699a1132945192116d5349a93114d424539412221b266942808d58a29131362648497b326308a325a2124b4449492b24a40cc518ee3985192e09a2945d1470ba93855d13304e5)
(k 9 33 0x7706f44c44ca19450da9a8a89326c83727a2b2788850d90898de1dc35897142668a72fe5551125a1323995a1f458c44458cd91bc3658d29460856a42226b4805614d1314e274ad1823443e9122a4a483046c95a484a9a762fe05850d2aa378a90866ecbda465fcc595b2924f49d93555d4701b13a334b69211a2304a49460de94834ed58ce1464d4338bf95a4a4c98898f7554445431bca4a622c621c5997f08b28cc99230531110989352b24446f0ad4334e13251828c6f6bc28c3387f50411d9344c28c10a1346f18a2a4508b344c4386b2921dc7309526253815891852a2e338530d928cb68a724266a02078a762cc9e9a7326514038230a3404ab898a8627a48453246334a503e95829cd295d0d948d01101504688abaa25241fcbaa4214a9d89da52132609ca0d91431a4ae8971421dc6f0974dc14c1f0c51573945695d0bc4b450afe12325a3646f0ee338a90a92de3345394927a4ec33a8e0e619a9192129280815aa0a26484a1a620a11bca092111a0a64ecae867444294d919a9584b44395d2b41bd0115219c9d8e54a5090a484e95a0ad204294990408a11dccf8c11323a94607a1dce51494dc2fa404a328e958a48d206c8ea124bd9752521b2c9921087334264a129a51c58ce515928ea48a608544c214a325a238a3a7621295afe29c5d49595b2461dcb31bcd3a4e2562649886514e454d99712824a49a9113161dc0991328e48c9b))))
(br 175
(k 9 27 0x21251ca195313748c9e92b2a2a390d2825fca49931235ec21250a4a5555d091a8ea289e92b28e5ccc197128233eac9770674ed57141292b18ac9374045c49595d27642451d114c44c4ac94145414529a9193d42414652a567284052b2b2494a2a2e17b4252924209095958c3bb26212ab86b10e334c193b09918c608b18f62fe59858ca525260c4683f2465187289a0f619aab8b1946274609b29384eca50bb4a4aaa0e1571375fcc68f120e528e519a1431cc72902252b885dab21828b8bd8bb44427555072a4e14a51ac61634949892b24e1ec19c5351cf50a094a0ee2cc458b520e29ca684c87b20e528b190a55ccd04094a264731411a5424448e515a19aac87294a468668892120e26c8ba0ce48450a5219a1121e839a120eea38d60f12948b93126e594a38fa11a0ad204ac8a5112a09ea123242424732aa19ca39ee2c650c485870b355c294808bb5342865289d1632ae2b45db42235410c59667b9470a103d94a434a99713644dd290e691859ace438958525574dc98a223f81165688b8ce4c869202484404b1a222a407d511ee24e0814849e9421466c95713d54c554f72864ac4a47ba461eebe84ca8e282668669374450920e0810d94aca38890baa08b392b4a45d8a38bb3dc1d4cd129394f504a59314c2ec5694619ca3884aae28e66898a862c6146ac9a311750ca985d2222c6a38b31471ee7aa824383d891a122a448d0107358c5d880aa60734846c9011668b86dd23123394a999b1762742b084a6e338c69631ca7b8908c6242a1836431b3e262b197f51c4ed070531b23c45492b20226ebf8bb0f719c3dd07286948b18a3aae8886c9852923d48687d1023944c89d2422a4a32946f)
(k 9 29 0x13720264c989252b624e3d5552a2899290862929085249b34eb98b1a5629c179872a62125987a9133dc2cc671094445d87e45c26c45c0ae8b83108ea088b0565686722215a1534d4889b2598a09555c449c1ccad0de54488ac6132a489387301745d2b06692b4dca092713744ca494d0fc1e2544408a944c29487292214568cd14e5d87b9132b2484e555c2c6938a70ea2648898714a1cc2f91726e31866845d5744cc38a91213c4808538c6544969491574444b5672564a45947a889132524949112a22b4ab96725a3944326242543089a861ac3183f1361552869294d2221ac9a92b55c969671ee29d470a31094dc3dd3b0cd45c4ad3114351c5245f0a31ea939211e23142e2398cd0a6a8e849150e549c24e84a0224ea4889a2e0d29593210a0ea4a89d0bb3dc2b49922e524504a49ca15a24e50a421ee19ca912728e7889b9470d659c7b9231231ed2b0a0a4e45c989213221dc95923404256a3949242a1842895927364568f710148c9292113a518668f70e5404ae8958cd424112969e25256529425a9b99f2764c48a8449094ac7a92144426e444b19212a65c4a685d06626217688a8e8989091163c05c6b34e11355d1709391724a484b893144c95afe28e1f8bf840a12a083798f11309b0bb2854322aa388497555c90833a2e2ea938ab8a925ccd043226174608891661ac728ad2922829091a16749c959b70ce2c6a39371ec14344c544432c6888d121249c534e512d2fe494a087b31e4048493156450d5329225a0ad172647f0be9232fe26e569270a539413a519761f449cb3a021632ee534a292d2767ba120a61ed2107a946338de0bb1bd430f50f619c9ba2e2464da52b78668f71290952b4608e52aa344c58a899a26c4aca1a42b78bb33e4ed07)))))
(k 9 28 0x2260a33d454d1712e1eaa194716323e89857ca34c423ebd9232869b9330484488270ceb189747c4f49b94528e899413064cc91a4e4f85bd1324e4c42f8832669782c68ba526280da1543392918a5183b0861cd1f2a6504c989328622e9786caae20c87026a6ca2650d1710e4cc9184308728c4189323c84818a5c86926e514958908954252912245ca19331294c4ab8f526a538284b7a264c45188512a0d944c9708fafe4bc91a4e22e3387702464a8911724f9b24f4f50d10e64388303722628c608830665444387d0864789096325e48c4b92b424538b12341b2629312124f44a85f0a7484748a315252819d2107f25e1b43785d284a18c117216319c6c8c145c22c81097434588d13342e434410668a4e968a711e4dca395f286292608a105491725a6095128e1dc7894112f2949aa8a08117251ca18a32da224d128a3c4548e92444bc8512613311e6894322e57ca292524e4549e822a999a24f44b88f504529293d41fc9799a1464d4a69172922569187a9a224ec38c390624d1f11f1751412be5897f087234b385452347c669a25147489708f304528468e928223ca71413155705c9823345287322e2ee68ade8384790915a2743a4478d242549262134a692314619c811261d44b91310a21cab87725a3d4424cd0628de3a4a504f9421021b84b9262828995710a3d4538870ee2948d0729ea589353dc21c21c48a122e4bf88f2a24bcb99230e644c5392112b55c27d352de25d11))))
(br 105
(br 123
(k 8 23 0x242102598990a314b22c4acb31765286d0a525c8b84ec529262423a48aaaa2524ed2508a9162d8458da1341169594258c4ac1748111655448a1a1425985296313b45cd90a1314b90948de0de0d94ac914c4951250bb484958ee051a762b4b916a15a1f487ae64d46c941166254284498839b2528485732ec2ed5713132c4847753c4c425c608bb1463149111226456898a522849f1a22e22ed3113113a9a8c527c4b56b2661a2274a309d5ccab8cb12e26a748c11b22624b425a3648113a9a898ade5984e8e92aa8b92509f12d554b185649f1b2688bb07d224608ac95714230496a822950d17110d4ec508bb15555c99896af2159434cb48425c568bb22a5ca2613534486913176504c088924a262658439662aa5c88aab255c434c110d45ccd)
(k 9 30 0xe68989e8774d4a396f09aa02728889a24849582b09e1131cc628a525cb183229d88925a5c856ab214b2b4730fa27cae856a6e4f4659570ee5394f0b92566689e93525a4ac4fca892d44cf113728ea983b9370771d28982707325c288689323649493a0bb23e4fc9b92f08931429a2611f244528f624a6095312618224c9b87b2a60a68f878a5e102b78b3159434404791326687893709ea6e1e290a764bc9581b44ca262ecb592f4d4b792503955926a584b596324a898c14348a848513113099564f128e9685aaa624c4ac929b24f84f8550d21f41a4a51762444993a1e24843350d10e2047496129c3c43c4106ac92e2ec60cb09810f64acda9472f2a794b4d429c7292b4b44d4b088929eb488698a12f2764b4458a12a65548f8892e24b92b49412e9aa2a1422262aea795f25e564e52c62ec0fc9304ba3e18c4995f25e204ad166908d12e4083364499ca47cb68b31164ac508a72c69482051321a4a4669968b89b89ba6213b4a44ed1126649495865a624dc252264748e6978959462625845c8888810ac91182404a7073262a789791113c2cd530a527428d150475bc4d4bb0b333468a1e09322c2f875122134ab8770bb19a21c1225b55922a5543a8b52c64084d0ee90855d634ac508908934343c424c2e89a976634bf96313a0d256a422d48a82ea1a28c2eca128ea794f29a62c399265b44e8490a61c43d8a31513168f8a797628443853aee11f4d5812c64ac999ca3045443955918a7489512d34425a4949b95328e1c45688b2524b91511a1549991f1a222aa79b20932b2728a323e51c668969b20ba538e927a31a9492b0cd58c4a94a0a74847899650507))
(br 101
(br 123
(k 9 26 0x3342742663b88120e3d4a68fe1cc568892441d407353c455610c63d49115a4a4138fe0a92344e896598a5066a1a274274668491fc17d2714a4a43990616c0fe24c7728c166226a98fe274528b528e2aa1585b07f0c2454418a0a1a24492840a4224e9485f13f2745286328c87091020c599264890d0ea3453117349c24495112093244448953d45083a4932749489e02450d4fc3194f2522948758c24c13a4a52104e438a30e64b44a9370872cc8b90d2ec36e4983b8bb1068685d89894f1ea439021760184082222e2c66885da1a0e6b8857cbb51c1025188922e24c6884b5842043b9064a41f03a9462b46692914a234244931122556f03d14a248de03bac24dc838f51124889095a4a4a70f513b2a2968d129e13a8a89299a3048b83ba5226274a1e1762522a51525a43c9291710e204f524e419132e62a61fc98a66262ad89992922e3b84b48b93526e102599ea44c9504a4f512a6c8b524a4ecad87754410645c949ea1dc9d8a912744d410d90cfa2a549512a64943d5175d41668a82f24a6085d8878910d23b8833a44a48916f13a5a43c9532521224193314a22489a420bb4c4b792943458449c9a9ea54cb8820d4145c868564d92fa4dd0f095544909333448f)
(k 9 29 0x3c494953047ac620d4f30a05c4dd3b1122b46891704e2b27a9330d925a25a6889b848966254748a930657c23cd107761c2445493a13e52a622eeb79672ae3c43c41b2ac840a62262ae95f24a4b48a9011d23049f1015f454a4e14326e478e913a4051703da4e9488b91526655c5981cc4ea6a2b413cf549c23d311331bc2d4a525226a5197127e14aa382544984314a27c8f0e62cc8b8d11dd3b43c0a393a8f9552c25d4929370a33c4a095911e20c91a4e31452825251a4e344a896128e48ca19532c667c9da5a07c8a8f521c868cd05189f95247c5a8874c474901282484788b084a9222249086928e2b4a08f513e26a2462b2598a69020aa4a8e9244b489096a788c105192254839a2e9389f88ba1e66828c874a44a4a50871464cc52a1a5385188694126a3646049aa52918aaa7e14d4d4534a327ad18acaf64f8ad890a465687b0a329c218918c12b63c48349cb89471275ccc189084a44083b14a4f90d4fca896f0a33c43d4a928eb181d4a0a4e6884a90d1a22ec7a96f14a53c548e645ca985192610d27c9f858c9f1614d4a992121a9487a9b2344b88734cc2046896f182454929331b254c1e50d22e668294788a70d115f3c4a0a4e13e569472e21a2668c128ca99170869da0e1461665d8d127e2944e9171353a445cc113b2a47a91518a4cd13))
(br 123
(k 7 21 0x1610b323c9784f93a22e5493721a20eab93517221c3b92d12f096a42ac855090aae21c96a260deb192b26a1721729685052d23c5489d3d414f23c409375052713522a668a99950c225ab88b529a7a95110226c8f0f54dc9790d13a11523c491722b53134410223c3a8633443d48914a2e44b9421ca74929)
(k 9 28 0x349ea117174b99111ea14c8a9724cc1172cc4493e404728812424bc2cd3121a1f4c10d12a4568e925229429e47d6b0bd9ea1eab18a3a9e52c47cd10ee0a3565272822b249d371161532522e8959612e4748a51465442c68b991306444a08a0a2a3a4ae94b3c45303f97222d3109b9ea6093327c27c9b9772c6a18b792755c0aa4b49f1825747895726649d2f0a795911a5ca1a6c828e4d4438933d541242444808f11212445492f09126a988b91d24a421c58c27cf107357c1988145c2cd310960e693827d172a255c19943086158399266c933106478608789ea4d8bb93728651c25c1c51715a5c89530e13650c3b8954b4548a795726e958a58aca864dc2095f09f4cca791f08b3c45452b171454989ea09f1662a4989531b27a88b93a51c258812526089a93713a4a4809310c118c519332ba4ad2708701551f22226e9688b23c2489d26a4acf510209d21cb912d13e4bc98b0617155cc193313e1722551526e2749588e08727d270f513a262938ea0e6318baa2e68a1e1822e422e2a9e212c938305171b2409513344dc9a9594dc9693d3d4a6899afe2048689b9224bc8f872ade27456409f4948a84f9ca57d592566c88fa6a5c8505351274548f93d53c09f3955921a6083d48b9722749a85ca1a4b827d2729e4f48a92f1124d45c92b22e4d845cf529e2b20f50da204b9142969a2504548911364ac9293d22ab889b94a00fac650c999232be28c478c115221ca784b26a4f4f53c411222c8a88d2e4968690da274aa8b50ea2545497d1421dca087d312305211510aa0c450c2b48722c28cd1182668e91172664bc4791f29e24cac92d10e25a5c8a6a1a4f4909354a50709f0f54b42f84f9661162888fb6625a978408ea5ccc797d246444a395724e11e26ce522a08f1bcd90ee0cc4bc8705c92e8684c51f3443044b03f33513)))))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, true), (107, true), (139, false), (134, false), (119, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, true), (103, false)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H3.result
