import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 1, false)
on 3 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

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
    ClosedState 0 238 (0x2060004080000000000000000000000000, 0x849a0ba208200000000000000000000000) ∧
    ClosedState 0 238 (0x60004400000000000000000000000000, 0x24920ba000000000000000000000000000) ∧
    ClosedState 0 238 (0x60004080000000000000000000000000, 0x24920ba400000000000000000000000000) :=
  ⟨(br 153
(br 57
(br 131
(k 7 26 0xb19921e4a7923132354a9081274b99650aca42948aca5a32c2a432d2129e9a89489a9729d8f10b92c44849a8ad2942c4e90d725426a94923282554528cb514554649ea2962c4a0921156688454d136409b324588f1132574484e91521e4baaae5ccb28f51b26684bcb192d2ae344aa9490b13c4a89754ec908478ab25a32c3c8d91726b89d8a92424a89099a5150d)
(br 155
(k 7 16 0x5a8549923c44b8848549923c5550a913656889911254244e94fc6c8ae89514f4c44955515544c554b5113222324238a52ba5145a95a5982549d1092b4aa9591153244c5232ba15a5a8f11112266c9a244442a7e22ca286912a4c4538970f650c7a8bf9b2668949ae25a2c468888a2655464888a924a50d)
(br 151
(k 8 23 0x172a793d1aa3c46c92318d4942cca90b309c1b86485591114f6dca4a424f4898668559925153517125462cbba7e3b89f14929628ab98a193d5dc5cc6688516a5994e13f55ca291319a868ab94f1ea4949d8672b244d5504d4ad5c4528b921a24aaa89f14329cb992e2925cc7a9130b64f41dd0d5ec276bb8a4a12bf844d1109b11144c96894a9e55c50d735c415a9fa7a1215c5250671524fc9aa92574166b78f118a2c45c8ad2862a489889aba57c19d7119abf83c551292494908d5554364554b92fe86834a464a4a490911a29c4885693a5442a4848cd484770ae1ec5751117214e3682e89f94e4f84e90d20c2429f9132e64a45c935222598f510d13e66454549364c959c2e42e49f12a264545292822a4524908a72b22e47a9110ba1e4478913241526485d1ea2644b91125a4d89090d334494a4a1219226c5c50d364d7)
(k 9 28 0x67c156549023343a88b08b57447a4219a568971722423c88d29a3544c89510d364968e590d12a8889a822d114846a96a1592a62d44b94d0ee909114240b14c4a71663145a8d136e32414e1994a554295451431525c84da123d42b24f4a72aa78832c2a44d95abb8a499258c4f8b9121222cf84a854a42bf8cf9ea33e4c4f121a5558b1092bedd8bb92e2ee20cb28a916662cdd8572766dc3b853334eb8242334b2b4e2b47a89b29ca996d2aa20c5990d1a275cdbb8e10908496d14ac58331dcb894302b29cac99f14321a5244d8a92e458ccb0a723c3253b05519c4ba423d42225545c97f2866682e5554ec2b4f50ce8a83d57f48d570aca420fc7a93b1661dc3348492d2864ec7aaae14a444cb1a715a26aa193b2e2554a28abafe32d150ad4a43d41f93e04093669c3e911122425572ba4a45289d1ea27c458a194e6481fa4634e48c9d8a2a860f555d7f15c152948548f12e29093d286514868ceb384b869cb32ee0aca22b398b07e558aaa766ec671ea15a25c2b4648ce07c3783f06e09c324471ab09d1dc4b9220bc2b4b5064aceb184b8fe6584a8a62aa6681f9361922cc8f0b307e64c5744d3f0abace0898eebb8b31211fcc90c927c29497196b389b2f66eca188f12e2c49d88b29255c484a2a122ae788b50ad28a54c8699a22244cb903ca122ce5ca52b885998d1211572cc4b8690ee3646a9452a6166869491a2b889f02cc5aace33a520cc28ad38c944c12e5ca861b23c4749962b8ab8648548ee25c1dc3310a524d395f29a9092913e13689b362224848992958c15c56819cb3484a690d2c6bf89d8b0ab22429a8d91aa514455531a24355503b95a9883c90d10d16a314a892908b2e43a89d4849e85492a1114845a8b911a2649895a6b8be8445091624d46684a8b099a598d521a15a5caae67c2389f48d4f))))
(br 63
(k 9 30 0x4dc0d23c9720ee6b890a124b42b4f51161ea65884a26166978a51561322e4851131662e444d3116e5cc8399f2c61212dcd713c27c27d1125c1329b859d374445b8c927a41c3b94b1964a4b112a2462945b8c915a7486b86955c4785b13a19c9b93f25e14c318b700ba909ae218b70c61e48107722c3d8b30d75cc2449094a6489193e16e988970d72e4898ab87912a568425291aa35c4581748114a59a5a226588558ad19214c2524842196e6b89fa460ab244b309726e928948be2a6839965489b8908a94245c8258f60b953c9f1712aa458458462422a4b71562fe13f4855516e8983385496e55d6309f294838548548409962748488393e9093708b4344a91335c4dc838971ae2ac569ea0ee44c7a9552ccb503b853c7724a5989712a264484b90d22425482a88b4544854126aab94503ba4286842ae64c40f2264b18ab0aa0ae45aae2dc4b84c89b35c485090914dc4aa2215a2c4448d72622649b89716a2e4559ea668b393109155c558b104bae2ac87514a19c838839551724dc2f98d2ae3444b9ea26aa285993121a48ca899a2dcf1)
(br 69
(k 9 31 0x14519a3456337614cdb99331e0dcbf8672123d459d7b1b215ca985c8559113349684a9b22745495d1633d433aae2aa988b392e2ce0a73250d2224c4948672929d80fd5510d13b555572864c4338a533ec381671dd610792e46aaae166338be9522aa86859a2211eb18424c91365744a9450b9192164448b51621a4748991524eca299a13a19a648d11322a51512119c5296e222565310a90ce5746c8a52863d441a522424ba9e0ee5847884f0de0dc6a92d1621a4549450ce2949894309b1ea2e48f0672ac5546494e0cd0a9204a72ba3649894f08f26cc3ac6494910dda9e20c529af19223cbf9631631625384f1364f84f4a72122ae9d8571b253c929311672c6c3abe192454788912222b24454f25242453d3125a21aa48f508aaaa4248892d17268814d4f09e60ca5949212514558c516a59c5383da7a4f8974dc077172418d52624a48883714a2a49ba9e0b90952cd5714a6cc4f81b93613c910b367cb18ab14e2f83248f16a05a91e364588c5172334cf82369cc99432fe292444848b90333243b8851ea4a4a74fc4a5371212dc484a28f519a26e19caf8ab45453171019a424fcc9332354a9aae15d32455d1114b4a49b9452cc5c488a5a21a928975dc27c334b10cd48420d551211d4338e9074a6a48491027cb1434478a53647a8908f52965dca49412764348a8b7345070a5a525049293d26a544988f513a4b48880a553cb0a225c81dd352a42d42e953152574c52821d42a4bfa522228486685485d55c1897b0aa224888a5172648628754b408225ca91221dc214551722d48492d0664e931484454ab945156334968f50aa2445389716a4a822229c812521dcae93148413a9085599a5ccc957c5fc9f0528628b9205211222642aa0e1854349293d4dc22286895364d7)
(k 8 24 0xe919a6c84da4229ca29312923a42b2418e908354cb709b314848f510d2e44346704b21244c59c848f64f86289b0d914e23c988b92ae588f516e14cab10932c59448466a6a5684c87b16e494a4a6e3555504c8d5554298b11363345295214f4d44c95322a4fc4f8ab2824ec27e5488f0cb4851315a282cd8408908a90f25888d26c32c89a9a12a242589062946a9112442d44550d0b519a3c48890925243474a4226a6585b8cd2b40ce9a93618c4689d0f229c3b87d0b2424b28c516a19c354cb252122668534fc4954916e5481b22b4b792520c3284e8a65249689da7e134b90b14c44a8ab11144c3b8849960c64893eb888482ce5592915a548630ea9086585b244524991494c48688319a1294846686d15a1e51112f3640d9544a19022a4b90c505d29e5c8a91962b43c93e26a898226c2a1a425370a926cd7))))
(br 159
(br 75
(k 9 27 0x2421bc528590c32e484864d6b47ca09151d22421b2a89314443d4b11213c430c8fb2e25e8b93e0789864f9091d49d82a25c93ea9ae23340ad1625b48a93e3a57111e564528b5171365131360789210c33649891f2042c49f09f0b1484848d51ea5a8ad5c4d184b42d5215c44f8d514a4d5530748f527a4851718a2945aa264883a49d16a13e45c9132c54c4e88993506d4a44d8e919a5694918a44429cc30912d4448489e24a850c2264d8e65248f86a9722a64f8b50ce0e6314cb0c64f41a4cd0b2113234ad5c4529522524548b86b23e4ec9e91643428664cb129219cab92d25e0a613219d1319a3c4a48f51360b52264790650d59159594262564e29622426686c8ea1b2a888f9e222c4bce92ae29d3509128655c7a85d102164848a70912e4a486714327c8d0ad16a6589a92122ea08a990935444c4f90d28245453a221d20b10e65ed170a70ce8684c9564f4484b51414546a9e24c42749523e12a4351121211532e869b224229e8697216a25e78897b4e50c468d923e32c9f30d550a989132c44c8f8a993b4d4b89371aa4b432d292ae5a86592d4c42a48b14e26a294ad15726ca48949413144d4a9a8a1211165489f42415764ca896516a224c293d13e53d53153514318a190632cf10aca424dc9892f08f94ac99431135044288d33414a569b20a610964ca91e252c4885aa863642d48309610650c6c9512e218c9899a32d8f0b53325246292d23e32c4892928226cab8d944501)
(br 69
(br 89
(k 8 21 0xe64dc7347c88aee59c9d884afe489931372e48b83b93621c23c11e54a622e4848e910e11e5a8548ce20c3a49d1342a43390a14e21c3c94513a254f509b14c454aa8e90e9274549290872c45c8830e945cd90aa8548cebf8530673a44299a122212455232b62a424248a761d22b26c91122e668488cd1525c890aa6ab8a50b10772a4559230f55149e90926e2e47485d55726e20caf92333448d670529b22b86699f29c214868d923e4a455d4511e2647a8e919cc90748872ba5250922e07371cd999a1348891f0b0b1231e5495d1e245c9a91f4ec48c969b24c45049a92d21a444d18a934e64c4dd0928a4a49894b11e45c9b12134501)
(br 145
(k 7 21 0x1b2439ea654cf92d28a214b1909027cb11d29b8831925c8ab8cd1e2574c523e02e4875fcc695d10a5c46493ec384054359c4b44a4f51222944290910658c9093d2d42744dcd9162214649631124242b13d0748ae4d87e13a3c44dcb50e657ccf96323c3142a54516a3b84790919c2145a843a22294b6886a8a2549e88899a1632a51f1570ce7a94e10927a3a44c935152668571a23643b8338370ee514a517223cab)
(k 9 25 0x23cf50911dc8889d921324a78672520f51228b8d127a254b507359c6c82a473424a283999a2ae192479724c414a2c426d1728a1972a4c91ccb38cd0462965caee15726cc50adaae59c6697f0865581ea4896a18a5486a97218aab84d909404314b11091526481dd2123e2149e8892623d44d8b90960fccd0c5073081314648ce4c47a8b908c152478b564c1cc478671b44c55f09117226a27cf52025145fccd1367894e0cd12d2e4a28c50ce3d5172ee2986686706a9095fc45cf51a74f4a796a242648d109126c21a2147a94e45c2b06719a6286545cf5222484848cd0825a93d2ce584648c51a226c1706494e23c9d0a70e959c7705894f23c98891136334848673641152ac2e85590a47ca78c517223d2122e4b5570810cd154bf8f129e3d49895d1b21fc5c88f13e299060cd1cc5c89b0a643825aaa9010ee55c8fa6e67cb89630b104896a3b88f9721d42e4571cc27d870b10de5fc5c88fa6e43494aee162668174528b914c4f9561361dcc509b18c2c68f90120c1362e8cd0a90c52945c88a9062987734e23eab8b50b50f52945c91e0731562e46c9622746285890637890afa8b80ee4a4a923cb291f26e2e47a8d919a64827c172425591362c57f14c378a507558c3b83308605a94a29a022fe2a4590e647c4890ea98418548d38831123389e99a09a2e42b033b4e4291f14b10647844b0a65c18c651ea11e9d8549365395337610c3b99310ed18564888335111a4408428ae9092912145cae8a90830ae404aa9510ce6c93d0cd4dc1b28b880a52a284389b95f4442d501242988479312ae1649b8670ea5dc8086c922324172c2a8aa489aa5a14b16a8b89a96221cba9772624dcab92d27a041ab25d49ea2e55cb38915c44d496aaa324668d13d543)))
(br 139
(k 8 19 0x3644e8f530c2d44549114a2b49089a89f58ca99370ab26c12a6193a25e0669493728a524aa9212cc074c95f40d2478ad1569685a8a09592fe1bcaa89b2022d4332428984051315a2e4a9053cb13643d4c91723227480a64f9b261891061a823d4d10a90b144d210c33c4808921863d4b13c4688ac9561b25685bd2d44c2cd4910a12a44d0d17945444d3727a13a9084d4d93a43c4b520232475135078a6a598a0a1a0e6ab8488ad30c5c5151014f41363b8b3484cd)
(br 155
(k 8 17 0xab1350c695a5585b19a8990d0cb2264f8bf88f6cc3d4c929604f9ea2b213ea195a588688d944c548571131dc2b45899a22a86833484886246344733249b0589b222a568851523345a8731220ac870a919a26c98826d233250111553c6885c936bf8a5111424a28849963345fc430911d23445c83f18b364548cd44cab8ac98b11110c5fc7313a614a596f1354b44689a952568a2865a22c98525312129481cd23252648888d934e524a2889a6255cc9929404b3)
(k 9 22 0x78996454668a92a652c19a2a46ca9e5984b0861ac4d96b25e15ac986c82196652c54a020ea1662749085b2b4444b508540430c339221a426d2d0b30a62944e84b13e26cf10c31ac4b4a902e4868865acb309130c4f82da4650c3186b05849b64ca790926244d533642745a8f132d7f0cb2348996651427d0920252c2cd6b19229e6c85a96b1626189789d2942d46cac61932c61a4cb14a5481cc4fa2613a7a859a1214a61884a9658c9b1232aa53cf1078a5e53c848a91ea5148999a0cb2742d4ad202694ae9151363c4648cd1520cb13e3248a92914a48d933642742b37619ad395616a18614a334772ac44ca906b11c3c54b07625430c6890929e294648952962d4830ab10d4b29240454965192366949151b24b4bf8cb14b68c8996615a2584fa5e16a2b45b19c10ca59130cd26a4b43352108d4a42feb59862aad1808d2f44c364cb2cc3c46c89d16a2a42186b1869186588929e4541d9210fa11c868d12262d8618618cd2b45c8a950c0862cc27cc34bc9b1651b22a4789290b61aca794316a1b284a0218616a65ac643ace23c5893a2646a8c919620c484ab11e5147a8a5172186424a99011064b4b51153642c4618b52542b45c85319654819d230e610eaa9011365249e98b2b664c48d3511e29e1b890aa6324b31531568682424e859972918d528a54ca18444b314a7887aa6a2466c84d54f344246599352d42cd0d12119a5593d16b28a48ca9a5a246079274c33162866c95323c570c310d48d2f10922a3c41369095b2d6254cd13a25e7a94514f1ea30c7892120291826ccd434435531dd57)))))
(br 75
(k 9 31 0x629751325244d8d926e6b98d2aa5b4b290d28a1964dd2d1ea14a3649a9551623a486a4a09086c91652909222234485351534dcd59ae254338ad12126e4d42826ba8692845a2a2985b2f60f51016bcb38a72eea18cd1724b42e4ad45c2548bae61725541166ba42a78bb88b47c978b88b885a99a8b8b90a52a48888b2024249d8b8a424dc6b86b9993265449d8809531624ed2d24a4850d0f513b484658b3a224549692531a4dc4850d11125a32c6c8f5555431cc1027a95314a1172c4d922a494888e917233484840880a8647ca983ca2e2745688092a908809711dc1a4c587514a9d8851965248089527a4b497a425bc3689b2c25144e8d909d3146a9412122643b9ae30a50d0d20c122b881671e49789b11e809b20a7404f11b75445152d1ea2c24b53b19a27453c7a9412a25f4b08d91d2aa8b94d445d3d14f4548491124a1e216223433aea1b4c992d29260c8f9432a2444748cd0cd14e2ac8f9612a22d4812122e426c9d4844042445c9410da1e44d961484d730c4eca78850b89022524fa22286b3856b1a102ab8aaa123a43b8949b229eb986c8a516a4a8a2aba252a48a89354044bc1165c875484848c5121274d706b972514b999a2aa29ea190127668cc99832424b49289092d4bc849522025c414a90a5aa9854d291292024eca28f529e4553535218ac68b74dc2745c46684f4568e654aa63d4a78c32e68f82c488a3e16a30c4189d1729a827537554a09452c25bc5f58d1ae8982c22b44694f4857110a50c528f514112d172b893524a334d90b126c364c311623e4b4a6935554365490a78b39862dcbb89b1eab8a520b51dca983bb0e2148991f0c33650145d4b)
(k 9 26 0x4782c43651750c1a4952446882451754c45ca923e44450cd993b2123353710e0b12e450d1111e4249f05888f27c4c88506655c6694a26e808771ae1ea0ba594274631ea444a7a8647c688772a664845cd70ae2e42149f2224245893b14333426d7323e212a987731433810a6b8b91a2444988772124ec4f91f26e54c8f0ce21cb514319a4dc8895f20e61c8f93529c26e364888f555c4a8b117553c485070b902f6ac6ba2e172278d111709e4f8db81a44d4a2aae5489d12a1176dcb10372e445db312d67c8f1021072e44f11713e59c5885ca6e242838ab94a67c68936a985a9311ea338a1878a426284f88720e2222d4a714f20e6b88383736411e1b8a71d453c839361ea4b48f88b9b209c3b92910e444689212625886b91740435ccd14320e6286b8f512147c838d119a234670a70d729e3349d95f2a63448484f2a4c958c8f5c59f24a172ab8770a71d2a489a99a2a6584c928a22e8a86716a4248089a9ae1491b25c8a910a5143b86714a4ec7a9092fe949110f519a35c950774c44c4d119f29e4a42953d2625151f18ab98e60d717242426494a3e41cb51d21213c4b108f54c2c49b10955c14a7483a96a3544c88f0812c49d0b111e4c4950813241572c5173644848391f33441cd120c3349a8b1a3e1ea8b9571ae23e648d12dc4543e92d1492a620c9a86730a2229688fa9a4846a92555453d650788d90b111f48481244b28669d24a5170525572625fc365612223444395f14126aa79224a464d372caac86c8b12421626691114e5846a9290914dc3d4888850ee21c9b1745283b8a9864d452a65849ea2e47d572b629e3f95133e096c389b89e19a3d8c3afe157294570cd29c334673244448a9211111321d54f24a45c5557d1aa4a45296a10a2ce19a8b87f1dc6c91111726cb999f145584af8d140426a45c408f112a2a4cd2dcb3)))),
(br 139
(br 120
(br 137
(k 9 33 0xbc9891222d45d96d3025344b4b118a5843495d11f5142e66289b8224d31768f9412ca5c4a504b51f224b29565845749b0bb1362ac4f8452d417134cb09890ea49c7589b2dc7905d8fa6884393216e47c07f314a516e23e3e8612c21e4399a626c558b51325888f84597647853cbb17147c9d08f08b2dcef03f83ca9e2c44c89d1de8f8bb1a226cb09660d313a1a44c8b511e20c3696b1425c51f1362ac910ef30c4dc6144c9450ee5843caca6b97d2c26a43e8d7224c495d0d2664b696511e27c458b50b5264254a10bb154254c51621e435c910d723e2c455c8f96e26c6893a176344b30c716e1dcc311f34c34d3b4053906394a6cc7599d31e35caf96b2de3445b92f1424fc598ab1862d46089d2ae13a40c5a8c12aa535273024ec7a8995a435c2949f366344608b30ba48cb78912d62dc589611de548b99652c25ac9188130a5f4ba96d2e250c9d8e58812765c4b193f2e623c588912a4625550c747c28296a8a2f27795d048a5aa68628d230cb494724e2655b029e8f8698ee2eca196f5b451dad31a64451d8525e54ca088914718a588c2aaa26c2e2c29791421851656d13e2d5654e44085ac979470ea23eb288b1369caba2ba9d810c5046716522c598c313a1dc4da723043c9750b11869f89c9de9184a88f8a3976244618b986527e504bc9993145aa725942ed7110226d891714b4b08224a0af2ad82ed395a511)
(br 151
(k 8 32 0x2ca6984d50125a47cbc9990f229e19e9d9411564fc3999925a1dd390892144c85d9352a42dd110c8a725888793a2725a94a145294ef0870c517947ca69350c250440901286a28a115223c5589d132344588b51de66491292404b79072864acbc88092243c9d861294688851421d45b88096a3042ea8097613b2928093a0a1405690baa02538a7a5a1712ca16ebea726285a54f444c309d87930d5b16f14946c969390c15145048da025cc4450f27e4ecd713914f2de52cae97d29a4d45496928244441d832ec4d8b714930c6988f8b2a726284895b25a9d9453ac2d2504595992b614130c1ad352b61ccb28b528aa4885286808ef1824b4588eb152938888879863ac608a93d41e46b8332a495b2ba655532224b4eb14e25a558cf14f46c54cf50f509f3ac444bb1de618a7ae628a9f90f0278c117661aee14930c274b749c4fcb2a861de13e5b8a491f16ea28a798614a5d91134d29)
(br 165
(br 60
(k 8 21 0x1526b8a51ea49c1d654a2a47c488d31865342cc2dd4518e26ca790f2aa34c618f52364dcae9435e44d45b8c323e8885b85991519e21c6393e19e618a91ea49c2752b1ae2443a8888d73044b4958969ae62a9218e292679912c251cd09551125346ba021455c45889d8a12022453514a3d4938d72642c6619892d6314888b127e4b46989aa763bc5151f0c73ac4ec27ceb186a38b89ae1a648a7214360c52435c61a8a33c9b96e0b735cc68d317451461a6a26ea3863831cc52841452d16521430d0108533ca50c70b3524608fa0c72dd1f09594a888b126c4388f292304548b11de1521125b89c9624f858b1a4dca695b15b51c3bd2b18613e4e83994d11e27cb18a90a520cd71491d4eb0c33d529)
(br 53
(k 8 33 0x5b8cf30650c2585512215cbb14223c33ca70370e64595f0cf08f88f2ec688851424b44585389f0ce5bac62654512d1fc1ea20c4598311e2448090728e0e64f9432ec8a8b121c2947b0cf18e6286296218c3687b11a12c388b714e204429552023444f8c533c4c8529522443393611e4e8444f52528786291f0c720d3b14346c2026287a99e8189d8b73bc47c6796a2be50d270c517140c9a88f09f2065484319e26409b40d352d43144a4a92dc4d51509f19e206418e612d1066790f09621c54d5f2ecd70bb18e1fc5b8871de698b791f11e25a3265d8c520ca985b9de26c16e779ae25a29c41cb727c54c7311f1a6b9863a067585b8b505aac627431c690772dca1094a02528a494d28a4ecbcaea2ea3ac9110f18e9c894a5a14e51caa90118e2dc759a625a67827433c91524c50771024ac879791ea4a4969760c74a45a8e2147244d104e89f29c8089596a34c29c9c979554a18d1264c3)
(br 67
(k 8 23 0xeb47c4ec959452246194d47c3b94d069594b08b8a563444589d0c530ca789b1ae9c8a3a82272b492718316930c81a6a16625a2cca093527251c879763bc6994f1361766b8a398649d891472064fc459931661cca49632a6594b09432a429c8f93226a3bc9d8c19432ca6b92718f584a086ba361763ad2b0959d68889d8538a4942314693221245258927e14e4896128251cc30b318e8f89a9652da5145493223ebca2a1124e45d860cbb0963149fa92174594810a75346249f9672a650c9b9612f25a442a2a5b4215450c750430cb304496a49d3b23e18e2eca516234d010a10b726a44927163166a783145da9e61834ca150c34c418509ae3ac4e8a91765285a8ca14e30ca190a17629c524b72a63b85ba6e2a6a38758b347c19347ca50ef4d52b09599139251c9c96937a634eb3022569a9152ce53c969372866543ea220fe31c8f93f18651c9596b3d529)
(k 9 23 0xcf16e3d459a5a9a9ea5bc3a97913e1ae8d896a8e5d93f10325a9b85da2228e9d8a38b33ac5245291114556cae91b0fa628a28c4a8e9c869a5618e0f6758bc9121d46089d052a5aa4896aaa16e9d9810fa65429c4e8cf16e888a91ea5751f19e51c5285d9d634d35236584b792b1654b45989d98a2ca5bd3913913633c8d8a55e43ac4e4d347c51c4d8b51824c89696113626a6795258829c2ecd7254a389929a4acb491b23e5e447c638bb4e44d4d34040913ad3545431c27cb318a13f15ca516b58c19cd72361ae5b852a8616e47c2dca534c0d2698d733c2dc5146993e29c6785b87e23ca19732363184180cc3196e23cbb12b51cb59430bb46cf509f16e4e45a9011162ec9590f0e61dc5387591e46ca18b199e588758a48a4a8a5b91b54c4d4a386994a13c254f51390ef53c6b91f1524aceb0d71624f86b99e1ea598b51ec3ac03f52450a8a4b48d8b10eb6d45e5392820a91a63acdaa5a284c8b2a36ab492a162c684faca4545d4a44a496853a6a2a4318809625948a94716e938c3))))
(br 88
(k 9 32 0xd49692a65e4a09230ea59d4729a594ba9911649a87d2b650c9191b26e5a45d96114a1a425c5d837ad25843c91b132448a933c4ec5da3e34c5bc8fa721766083496a095116554439472069c90f3140419632ed3525627c2c9b90f22744d96f182204f518a47c2953925a664bca2215b28e9a92d25647c548992724fc8d95612e538548a12f256caa87f1824ac4c8970b22ec4d8a710e19e968c52cc1ea9695d23647c5494d048ccc8530aa2743b89b2ec318b32ce27cf523e9a87908f9a69c96e0b398a2dc5da72504b482052d0b74d4ab95f23e5342245396726e9c827cd31e54727e2721a68f93f5bc47825c2cc532ae21c2ec8f27e9c8a720e2dca994d2d25859105da5a16e9aab626a2822229a8312c257430a9a8d2535472de47cb88b35d42825593228e2eca93ac4ac34cc08872e22745a9671569aa022b62865053b29e6645c51f2da2851508f93726a13e8a92b3ac4d90f2361a6679de29e29e51c5392b2de28eae9d61dc558a11de34ca68628224552dc539ad33e2d45d8ab0d2595391631a68f9372860973d51b15b4fc6782eca093512e5c52d2ca5a4a187325629d6720243d291391ea18caa92b2c62443990320250d27)
(k 9 32 0x2745b8448a5152624538ad8b7275350896343aa922024c8610bb112b481ae5298126e1d5492aa1f4a296d1a21127a8969522649da82127404b30969635bc9f91b2d6284b695f2a65a4ae9a11d6554a195b26ebc84b5490a7a6a6254532a244b695d2aa3d51f0892826085e46795b0d21d6244b889b2b6a49a124e9685d0fa62835c8914e26ea487316626c5256f1354ec684eb09f4ac91844af22de968790911ea8fa221061cc488b313e3d4cf1432acb595f1531fc1a48325629c29d230f51f456c912ae43c5984893e2044b41fc8351c81854a3e2928085e48908b2c694891aba1fca18ad91f55c4a46914140c56c4887146c878a292d12e51c1292b13e43cab883166205711575a44a50129425a48ca19124dc9495f23e1fc2d8a721e2cc4e89713e5b43e8a29229c9763bc9d89a9232f209d624b8995132968a12ae3bc5391b2de2a48888f9662dceb08916e284598a711f3acd30514f519e2642d8b72725743ba521e44e89112e5cc429111de2ac50cc11a655c9d9031d64d8ada4e0a71de14e948d716e2cca18a1102a2894a361a64b8852ae1169d90f24640c2e2a48778ab47ceb03b9ae808528d74444052731426429c7798655c4b8275153ac1647f0b54a48186196614e26c9496329e4ecd30f22542d42494a14e2ac7512b2a41568d9120ca4ac30d0f1de26c2e88920e53c9d89712929434c9f15615229cb30a91d69398a2026883587f1a62a48a8b30449a63bca71065b85989592e40c8394f2a62451f1631a61fc8d85a98655c16c268693143453913928e758408de2ae0fc8d9431ea5383ba1e29e43c83a0628e1129488315347cb707720680896883ac630c40883afe4dcaf90335c3ac5251f454bb21d67)))))
(br 128
(br 107
(br 99
(k 8 22 0x34a9230c3e97906914a1933024387514a2ac40c9509549c1bc9f2242ac278550fe508a188329c21c509869e81869e86529e2044f92a12a5289d2ca2d4990e20c210ec099229ea98c91025c43a93510649c16c3094225439a7a58c818ba9863144a4b50e22e82845389528a9e87d3041826553d2da13e21c2994a31479145196224224c118a2641a4950f221c5b4208810c31f4b514a02e982508c514c32cbb1392921743a9792d23244a87918a3050314127a42843cb50921d4508c132612cb583314e22c5d9534dd4b0a10c11fc2ac852d623c8186b06724e618830892ec49c528ab27ecf855911186b789a88f32d13)
(k 9 27 0x32cab062a4e45a2660ca195313620ca48872524dc2dd1b29616e3c85ba1e40c22d350f24f89a99e116948670871ccbb96d043936b196708b32c5b8ab03ba5233c8196d46c27e9e91b0892ee1f4c09832c6948c61292766584096e8789a89b8cb1421853d0f226a4092917413552d492d244460c10e81a6a9e90f13d46caa96d5d42741e491306294319691320c6c792928652c388ab16e58d2713919e4dc49cab13e2dc3c893ad28996a12713944c9e96a1ccb388193e20c5b85aa360c69484791b21c21c5aa1e1b45598610f2dc950ab0b530c678891023244f89518a0b65b86190663c9d841a1e4452f0408a19292ee4ed3d25e10e4496a3144a88d90f1961b44792913e26449d6130ca70a191258c54c13aa9a36135224628ab2c254c2153758c9385289d11e1342d8b530c2544bc7710a10a54cae88930258ca292746c46c8b244a1a921168982ce2a69e9125e4295390d258c295131392d42057d4dc5d4898814d414a4597d21e26cb5a4e8180d2b1943605291392522dc4092722623c539963124e42549e8a0a7243c8a8a72869b96d18a4a4524a79432265ec9ca5e8884e8a0a062ac979112f23897607552428aa48f22743689b85096e4a80744494220ca70948954f5111271869d81dd272a64fc418732220ee8789f4bc095284be8c92b659d3724e8186491125e2dc61a2613729650c818a2a5e23c3f93644c5249d2ecc1))
(br 137
(br 123
(k 8 23 0x13a1a65b8bb28249c7f14213a8f87713e31d1f2da23c4f9561123c8558ae05547c22ccb2c426c4ec891b46044e9a214262823d1f15626a6592213a53cae86f13627c5087f12a93a7223e5041969c82dd3947cafa6a24e6284ea765c49f88151431c5da1a1425a8c10a1272254a293b24e3043c8bb2ae2753d04e976534628b71a25cc4189f24631c5151f0bb55c55d3b21a304c90951962ec9c8ab16ab48638b51561629a9320914d43156507d2d4cf)
(br 103
(k 7 19 0x40c2ccd318617cb39454d45e5232764c8638d22dcae8bb0b129632c478bb0ce1e45b8b514a514892645989f10a2ac3488d16e26c27c8904307c2644d88d16268881922156188378a78ce244a18cb1865d85d89f0b52444d8aa0b11f43788d0d226c5a84c9664dc42818c9126e8885a986132638c516e69a720b529e9ca5e0b14dc26cd32ea4fd69)
(br 99
(k 9 23 0x14f4e4408c928a0e4329411320b5224c6aca11e21c59a062ac58ca788b1bc2244c8c52224f869a7e1869c97953c4789f1021ac5d8d105ad034e45591215653ccb0b51562ecbc97312a1429c8348ab10281b120bb53c4799213e1935954f09f09f4e4378c316681845b1e0feb98a3a96cf82bac191234c4e9410721c4bc8aa99266450879102888445390ae5543495b2ba9fa6a09e40c3284da222723eade5b4ab89e94f041224254690b56143684e86d18a428448e212a688349021162ac5a98913a4c8c48aa304284790c4941284c917d116868cc89d189264648692b69a85a8b31762ac2749f3123122a8a78ab3242656f1893050349c22423c4f8b9a7e53ca107d0d22949903794253c5baae58414a5b5395e42bab293532a4347912709e55cc914108914a3449fa723251109c94a65a460f21664c96f1354fca99230d3534b694b2ae1422c65b89f1564fc3c8652e628a6885593216e698b314d0a1594ae9860ab194a78792bab6a721834d4605453251f)
(k 9 32 0x13e55c8909232c4d91f3122ac4081dc8913e5a8c51625d96e2842d4c32f252c489030e61692ec8f8732c655c6188d16a1660f44294511a2d4b689b0c230c48a722dabc85ad4f0ca214c5027d372248f8c30e626c9c8af8aba3e418588ae31448942698658244b69a620d394fc16e9a89c95711a1244084495307e2145a92324e4f8712f221cbb0bb31449c9193f32c59916095294bc8d12ea3143c83c939284558d21861a6b687d264139444bb0e61fc9d865a064fc418c516a2729e861966166698811ab01dd3955cbb2761fc618a115f34cb0979059444b88698f2234b70b32641042cc53cd327a344448b70e62ec9f13961c4e5630a394f32ca59632b657cba869142938cca7e9a93a10322cb88690b647ca28671035149f28656c27cb108b2149e9370d226ca994b0534449191f2ecc389914220c40c5d956222b782752f24651c9d91f55c40c24e4f89b2ec2f8710ea1dc5289910661888ac614a9f8528f22cc3999208713609b27cc92ec4a87f1061165593b1422943985da962cc2dcc313940c30c910b71e49f89923c0fe1925da7a34c3e91f195514c1))))
(br 97
(k 9 24 0x17903fac6514938b18f25248695d2be9a850ad269cc6874549312654b4945504204274c6a9e29c5585da1a1323289596614e3b82365389707e9587914a1dc4892a16a2ec9f0a2ad2234368c50fe2728f88193a2448d8a1a521c447c9913b16e4f8508f216e5a9a610e10e4e9a21a667ace0bb324a39750ba2862ec878b309531c8dac623c3c85088f21e69d2711f21e4388f88f1925853b09593650c478672ca4a49a8c923e34e4ea9e22a4e49d84fa6a13e948212d421c6586786493a2224f84e90243cbb01c9225a87903596a26ca787728416a2e9662a85d4659030f247cb18d62d44c83b91e1042523c99e46c4a8a10c91421e4c707925ca552c5143e94b2d250c50a522523c9550ba244ba95712949c8193b0b22649519248c349820a4a761e4aea6a26a5289d92a304ca9692da5141062554f2be14ab285a8a296f1e5491760f2648cb4a44d45d09d8c943caf8bb4ac2449d85ba5232c818b526a3582542e8a5515390552ba29c4f8a52da57cba8910d65ec9c90348c2725a8265992744e4344795a4608509921692824e93932c2848d89d1821dc2087f4a42753b07907f2745987719609f27467099142c383a84c93a18e5b87f1024783fa36344274c909d13e53840c9d244624649813054915f14927c2748f21e4a4bb49d3d0492ea14a5246888d2da8d91f149206294598950811a4445691a21c49d0a0a8abc888a7227253c5988f2065082c9392d42748886d0fe47c5d9650ee16633a52043a064a49d12a324990275352da13aa098f0ba19ca6a926442757922243c47c819114e49109394220c478b32ae0fe5b94d23643c2949728a3c86a4a0a925142dc88a7227a878c92b6139275271112824e4489656f53b0ab13a174598a708d4a429ca289f28414d434a7b52514888fa2d44442e97d2f2164950254b74a59514526425c4f91f12a16e3e9111e4444913052f)
(br 147
(k 9 26 0xc12462ca0378d25884490228a1a53518222cb12f656c979451822545591e818b28e61a940c9a9924a409f23624a062ac39868a8610a5383311e3dd4909aa061ee64afa2d62ce16d491354e4399222fa22c3fac6167214b709520691976136b986092328429e274a10a50e612a4d853182292294bb04391e59859aaea585089940c919390264b321415642a8a2061889f07e16c43cbb16e29c608b29421562865088d96616840c4148c21450ae610e2d41e44d99528a508c114e2a8918439562dc8795f09d2ec690599425ac5591b13a166458cca1e206d688181fc792cd8505b2529a86919950c2063ca4627240c950792dca54f4c70878bd92b14a3787f1925ac5aca796725652ca493e1cc558a710318246c9488b11e918f712b14e438524f758c48cb72ec4c9932e62847727613e2ac5a84e4a484092e9e9410fa5a4a28c92ce8183594e3145984f86896648c2091b0e625c4797619240c1224b96a1a458852a1e2e84a44496929225ca516a5b88784893e21c4b8f207940ca193916620617c349451564fc4f94b1662ec8718a48cc713f0da19cc98432de57c3b8be91e25c6287b16e2ac298bb3dccb)
(k 9 29 0xa484a9492ea16c40aa652c4ac7331cab883097864a9221c3890a204bb0f71573247709aa924f4910bb47c5d41ecc740c2247909585513d46cc710259c3f9610c91dc4792f13e2725b9664ed451450615454e43b9752e64a9ad332584b888129248c5990d2224a46498a048a724dc9da8a1641c52914e1e44c97324618e598c533c1663dc225854a44f4c91450894a46490e23e4897505092e3248197327a9a92332c206a593f26e2cc5b90f1ee5a8254348532069c93d1962cc6496210a142598990f22244a94f12e3dc0da25535292264cf13d654a286914b314d314a23d3b0c51661bd2b13b29eb689ba3648c315290b33240be6395624633c2ccc72dc2361a48b2fa25c4087112a5d82dd3b05b9125d8914bc9b031c7b93b08521d4511e1cc3889110628a5384898a176104188c52044c84f8f22d422c26a45a8a2a63b8c720625c4082fa366584196248c32c9d966528950c50f64dcd327413e4acd32965fc598ab2ae3249192f27e60833e19eb38791921bc2f88f27e23e7b86315643c31d6516e28431c8115729259d1b2064ed450b098e598638679765a43c9991ee46d7516214b4d4b5294272679a630563)))))
(br 136
(br 137
(br 156
(k 9 22 0x1421662dc9b8b54f44487d0e60fe458b10cb2445c8689870fe13e588e6a9e5549689102b93e26ea7a7a2465c9762ca4f53f1630ae4fcb788711e31ceb0a38911862c9570de6648695d17231cd30a1246778508698a79764fcaa84f96a1a434c778c91a25c4eb4f52f0b99d62ec618d32fe40c9f85da8629e63a6a0bb2444fd3d35c2941a6a39430e6554a78b5a7a2de4e94b2c45984887f2ba13a419b710a162398670f24a8b189d09151c5b8671661e46d15d0478ee4496a1712ecb913d14f4bc51cd32fa62c36a063422cc1fcb794b0ee51c9b9872e26988f15d28651c36a064fd6507d1472743c84e9861fc5c89f1994fcd10b11122dc558ef0da4344a94f31426cc733cab14a2ec59820cc7324d08b51622e453c911de27c2ac5736e2da3c89a8b113e2a84182b186274aa8b912227c2b8fe13e1126398a1862dc6289d9471de33c6586930e55ca59622ec294b31350d230cc7172698648b6848b52574b29762e45885707a1e46d0c707f1621bc3b8b934cab8cf4fc2cc5d8ab1962549f8d116a083284c73ad1f)
(k 9 33 0x9e89a91213e25a6791f14252cab93f1a61ae5a8ef18648850b32047976448a11664e85a867976664690ce93e11f58c6a44f49d937136818a111652cd3224478449d655c0da44a5a0d327c4db3207333c9d13d2cc2844f89b12a10e5d86d13a5b8224cf1a433cb50b71125bc4e8b53bcb10588bb124308b52040a591211227ccf0d228e77a6a4bc22d3f0d34ecb69570bb26a4fc69a5a1d4b12de35c63ad209697613e9e9122cc508b53124ec27d2323e2829a881a7e3bc32ceb0a0a6a48c9f9571694b42c8b31421762d51f079664c73449e98729e1e45a86129663c2d92d2d24dc509432761cc9f85d9a616e6391227ab792f2e26e42dc2dc979431225544f49f2de5fc8196327e1cc4f5372249697116630cb4af20d2cc89693d56c112589de04f9d656c478b71a65f440912554b89992746b98217630c5b95b0bb55c3993b1822966396113555451d232de0c74f53f02ecab98e2249aa7a3bcaa86d2fa8f8a3ac6163296634ba95718230c9d95551cb7a0635cc909a91213e2fa5d9372964fc1224d9a66784193b5bc2d52313f47c51c64d1f3acab8c12e427a4bc9f12d35c9f8cb16630c7797119e5b4b2828e9e941224b89a6274cc88194b3242ed1f0c131cc5))
(br 117
(br 158
(k 9 28 0x15730c3a8ab1a646c6386ed1f4ec978248c34ac4f96d31a122124591661223c8f50f53454911b16a29c4894929e23c890892924bcb7027c4ba8e34c891ea6e451d8d0d2274cc8ab1a22ccb10d30fe1a632cb10b116e2cc48ca70b722c2ccc762c22d1509f8f2a79810b3869962c5a5a3453917914e14e2dc4d87f12e104398ab1a234c388b31ea5882d4892755512d14240c7a9ae1221122962493a30c8f8b324616aae8c4a5a091524810c9aea588a48ce0ea9c8b72ec0b62542c4479ea204504aa8ba6143c82ba5e448d12e211b3d5490f52f22e24aca11762d455a3e24629e7a9812ae2569d92d25e0f22ec61a3e1785d9661124e858b326085985b8b35744e4308730fe5bc8d8792561145992d29611607f4e49f0826996216a3b85b9de1664b85892a12e61846ca71ea224c70b12964e820d474d4574539ae12a274bb1710b1574c10538c1296509a95252908327e3043c96d123244528c30c3246224688a127e27c488731063045593a047aba7789f14a1142c93527e1e4398a593a5885b9962ba4543bc52962598a989f0c748c618b32725d8558c135cc9)
(k 9 26 0x1061128f895923095a9253848a5a2dc5992a26a245151475042aab189529e34496a721562dcc902cc87122b38a51e49485389f053a2a6191f2526985398e2726587f12b2925b95b28e25258cbb94f2da3d44891557460d750a74fc47c811494eca0841a5a5086185b93a6484a47914e1428a96611f284968caa524a83f859a3e6888a843ab65849c9552da0d14e51f11f0ce9594f1492542dd2d2ed4b0bb23e292595292826085388909714e2dc869a61de968b50893049f8b30492ecb914b0c12741a24a54b30623cad97623eaa9690bb55c47d352a62ac5951b0bb4b49c94105d9925b93b27e35c2ec56c3f88f23e2dd832245b4bb88934c81a5e16305334c4e8c11392ec4e49747c5b9692c24b4a99410649391969192d26a52c3bc608812824acd3141296244418a61a64b8b388327255860cb726a2ac8f88708927cbb14f40d47014cb719625d4123e5a48d8a72ca2ac6990325e56d6f1912720faba97732a244c099d1915744e9611612ba6e44e96953c4ad6d2a629ea091b13948d1505b4b193960d2b04e8bb1422d44b96e3042b88f0c620c1fcb31831763064b8b54e465a9e2ac53859a3e30651d5b15b2c23bca98d30ef4ac8fa961a62569a96d1561761e4b295d16a34d392463048f9471ea4f8a789ca5a574a5a5e19634d3f4a4b1))
(br 122
(k 9 35 0x1a414b51c558630b12245c906664c391b2ee57c6b8a756c9b8c910e36651ca78c92c6a199f15b6444f8b31869a96f0b14ac60d232ec2d211b4d4cc9625d98d13e614b6a5209117225d352764ad4904a92b0a114e4dd294d4a498e29643cab93f2362ccbc858a4656d75043cb11022244389f18e284619491222549d2ea3c89b8878b1296a39822e2574baa3e175292b788b16655453d4b11b6a4af97b23e30c67833cbb2c422448cbb5e4508b789aa96524b88d74a4cc8a4aae236174588c129e35c4399227c32494a7e12e64c958c911635c508c31e40cf12e52cc396255c9594314a16f48c4aaf230c9a8850ce2ccbb372664438a7a365245087927eae82949aa3e5244a91b0692740626c45d4a42255d332192344558b309d2ec2ed1b1025248709d1423244f88b2363585985093a3c88f99e6382ec58912724d48b713e294cc8b32a60c72ccc90d730457464a761352ed430bb30c9ba1e9e84e94b16e29c8f8d709d4ac9b84fa5248d670a48a50d65c49586914e618b1252224488d71922e52f)
(br 107
(k 8 28 0xa78b39031861fcc08ab2765d4648c521d3f2864b4ba8c72b661cbd90f2de6a4c18b7a761fc8183492904493620c4549f30464a9e54c32a6398619222435b0214e4eca50c92365b88a8612062144893914a628ab4f414a638730c711227d770a140c428792724a8509392d2454408710f2b68ad96f2ba4e4c3a921ccbb8c310a43ca184a8ea9e86107203aa0613c9792243c8911e23622c6094e1c4137245492045b84d8a52d4b484da522ac5f4b92ec56c6085a8a71555bc378ab1de27c87ace31c9c96558c31e9e93730258c58c9b9032862069e8b522a2e4948b72ec9d848a1e59ccf)
(k 9 30 0x4b443c1244e44191611640c52d630de326b593e19e2683791e21c1246903d0924b8cc92d2aa8785554b46cb12fa252979760926093f2ce10327c8d95b25e1043488110a51c448912aa3c8679de16a508b702dc6888719316e47c9f0a533cbb0f23269f9732ce2aa87a9610e43d030c909d4a4408b531c2449592d0c21769c96910231452929254454628590da27c2365d88793e5c85d93a13a778b70cf0ba3bc2ec9f27e2dc469a21763bcc91030552744b8910f259c5c84896a2cc870c90c92ec3888312e33c408b51666385d83493a4aa9e11f1352565ca965a4949a614f13e3bd6716747c5a96522a29e43c4388f23e27c1f53f1a6244528b914311f4acd388f2b646ca711b09d2dc6385d14a1e45c8b51a22aa960b7274ab9030c543c6493f16a27c528914f425d2f28412e2748193f53c8794728250c8d9772560ba5d9232d22924a8a7a5a0aea5ea794912a2e52909560453982618868588b90ee3bcaa93f51c58961312a392d2ea5c4558872aa244b52825244ac44891282524c6887156538b48b94bc3a85893a2540678954d4b127248d47282524438b705c88734c4e89529c338730d34bc5590326c2c428ea496a43d3d16629e13e13e67936344488cb13f21d151890a14545593919e19e4a8a731c162a3941141454598a4a7a32c358951562dc294c731414e52cc71622cc5b8ef1726485288727a624658c921ead82244e4b926a0f2a49a621c6589c98e274524c90916251f0449494f43bc489622744a92f2b647cc10c709ca3ea584899e182314b92d22ce64831d1f2ba2e4969612d23047904e9423049513f182ad88fa2a1574d44b96f25e48c8f95d16a0c73254b12f34c628cf2064b53d30d3b)))))
(br 148
(br 88
(k 9 37 0x9f2e62cc87a4e08c9594a2ac32c872c624e368a118a2644190714e1764b85285b942698306a79412ec959071a6264628a71563249b09f47c0791a48b22a27ccf02dd8128258547296041a5a52cb72ec2a95f011e5b9ee4a92f0fe32c1765b8ee22c872e62de91846d471162f9770bb2363984e92d53d1b1475bcb086b2fe4ac8f89d26e5b8a591e1042a97617c3994358c2ec9585f2ce4bc8f8891421e4b987f15c3dc9b1320b1a3612ac19411365b9732a650c2f87307321c9786f0f64ad071720a58c22e44d85d30a1543887d112124a18919470de50c4f3324d4bb0f21ec4c99e19e558a7060cbb20c3792d0ee1cc538ab19e5cc9709592d2ecb30a932451c2cc918f70e650cbb49c20e19241c5528e1ac49c5713557ccf92b2ec274cf25e1e433cf712e20c4c93e28e27c5387b99e9f9ea1962ec879471562644396a1a6778c11470d354c5c97f2d2534b193714753cb095b04e44f96e3a85b8308972944e44132a1dea39071322e4d309f2d45ad612842dc2d4598284b313e699651529c9610d256d810a10d2918508a394d2be0592854f14e58c29453a1a2e48d86f34c9a896ac21f429c6909741c2952b2b648c8312d172246348752ac0b63a8b72ec1664b8f72c65fc8395b27e21cb589d15229c478ab16a2d660869a8e1070fcbb0ab1ee91a3e09f2ec3a88f9de41ca98731362dc3dc8b3241540830449f30216e27e1ea9e3142f08f3dc398b894e0e68384f48b13e4387d10714c4482990710627c950b314e208418a920e2749e8d88ea2ec6932c2ec479410e612a2cc4789b25e47c39b1615c838b91061e4658c90b722c558a70f74fc17657d2713d51c2ed692a620c8391f25658c9f1071061664e8b90821762b89711f13e4bc9fae2968993d4eb)
(br 96
(k 9 27 0x5b8c794d1361ec969231162cc1e4c51631ee2dcd30f729c55850a4e5c83bcb91f49e8c90b92c62467b9761426384f92a0bb21e5344b420a7aa982d15315460452496aa668d4b05b94b27e31cbb8c954d930a71f45c83e8a2aa6978978b62d62eea98d20a2a92504b08612ce43c1896922a57497942254d585b2ca5cc9397760c4b43d9813061a4508530b7594539730c614e378c958c0554f44a9452845d8c950cd709509554c9d54d4b15629c4f88313d16e598a4992a285b89e83992d015452ca1d4d30d372428416e2cc379423245d882c184b53d6b419d730bb25a19250b3e12a285950a58b60c80e22e88d176325450b412a4ac411928f81e5491542dc1753d1a425429cb70c63e88f9720a95948f8a9a921de598b59a69785092b25a5342a8c0aba918a48a5a3e4f414ea48509361cd2b31e27e524c683f0b64bc9e9452964acbf9060ab47c2d94d0311ccc909f16b5143487d11e2c65394f2563b860c699425cc9394518148d4715330623ca38b72465d9ee7583c89911a43c268a10ea274558b50aa1a45c850847c4913e1d54916a12a4e82d0320929689687213a149611454f41e45517221a2ec692dc5342553d48c47c5d8a132a604c90a1454c3)
(br 100
(k 9 36 0xa53dc539630f22e43a88915614a2a41aeb38c73d41fc5f0ea43c2a48b13f31435ccb05d15235c6522a07d3dc9f94d0559ee659870ea314958895847107b94b3d4448c52143dc9d29209d32c7b84e8fe5743690d2e63bc4f832c9f8f7104a295208f1ac8b0613d43dcb698e27a9b89b1491521b44f8c31664344d04f4618eeb797f11e2cc3dccb18e22c4f8ef16c3d47b87b9522cc710618e23d4a487aa7a42a821ee1c41e51f4bc2dd4b1164f4b788f0ea27c1e885152684839772861cc2b92710e23e54cab2e6638558a90aa54cd724626c6281362ac876048f9730d64e8539de0ab1066ba5e152658234b72d660c3a80465baa6319233160553dcab1320872ac8315341c156548ee1f431c9b0a93bc1527b93e16d30a7b8ba13a6b8209960aa1f44c86b22c4f4c5054aa6979d60ab13e438890fe26c3e8a4a5e214918f70772dc7aace1561566386b0ab4d4869492ce3bc978cb29422a439660a4a9629c3a98e5748691518a59c9793f13e1dc599862e4a1)
(k 9 30 0x969ee2ec9183132a5b4209852d651c2688d1a61e44d8b33524d44f8452ba0d21a63dc7104f88d1c4bb5c42e25d8cf2962142ec610f22dc618b30824bc9a9ea16e11a5d8891662644392f12d132698a252410e19c7b88334c2e96b0de43c619231071649a8a7a1a2dc3acb309727c6b94210e0bb1ee3ad711c435c7b9425a86585b89fa5a6b94f1d61967b87790e1472ec6b86395352c3c96327e2ccf508f27e14a4589711251cb925610e58c2953d43c3ac5d832cf727eb084199320e2643d85f0bb31c48c9f3d41075c4bb09f31c598ef24e968c983d5612ec558b31d633d63063b2659c3b88916a314778b3116958b38ab1532c6968559966b84915317631cb18cf1ee35d0f1c4a482cd2705cd2d33a574d7246594598ee32c4b8678b290a4acb88b99ae0831d6b797b35657c9389711e59c4f8bd91665865ad211b32c2d0d719c2eea99234b53d0412461565d8b715f10a5292d19e26cf7043b3e2921d6528850b349c6796e0b435d670bb1063145996322c2149b0a551c1765286b96e96a9614f2ec25aa793933aa592b20e48d455040852ec6b8772e650d414bc3dc6792b1768f906654a787728a4fc4f94b25e0c22792b2343c85b12b2743b93f13e7a84f8fe0664785b8639064b8968c719c4d88b0419ee3ac4f945136174b392f2ac3ac7b93f29c58c73163286938308692d43acc509f32c3160e648c9e83d25e4ac9fabe20ceb1961d65a89d11626c26cc51452ad3912b0ce50c308b527e1cc4589713659c438c507920cb90eb3bc87822c870b61c44a9430ce10c378348418f252c878710de5bc3f98e18c5382e93e28e46814c872e43152f1531065b852c7f27a5a84f8b70a620ccb0c70fe10e538e66b82592b2c61364e90f13d23e46c4189726a26c958f521cb3284a9))))
(br 156
(br 104
(k 9 26 0x830b65b94314249cf712a2c52725e25caf87b90e54c41867a065d8548f628e21c9d0449724884fa3e0bb514ab0939ee64812cb927648cb51650f24ec4d9661232ecc58994f42ec4f4911ee6582449b24e7784e8a589d9521fc6488913233c9b23e6384b4bb33e3b86b1726249d94720c5a9b713b4fc2ed2704190a1bc1483f2e64f4548ab0874b4c70979068185b8b51565089e96618e1227b9960955f4b2a3e23e0bb21c2ac7d51c978630ab32c4185045c99e2a85087e1564885b87f5cc4f4b30f6c585484298e4f82ec818cb29ea386b1724fc36a5d89d33c1965db1211f31db70cf18e324508f70f21ec42891172b98154bb2cc5705999e0fc4883e96249c5091f0d62e4990b73bd1305985597640c4c9722844e8c71965049ea2a09d2464f4b3196214938a292340c40c911de43c2e84a9130b21fc3b83911e26aa592f08519c9e891a5a5d88f84f9761e4879921925084b4bb25c244b908f88f93aa594715648d1505dac65b9860552465d947106454548c90a28ee0c64f83f07a14c9787b0fe7b97309f23c48c899031061b42085925a124671422642c4549561226184b49f1525c8790ab4fc22a5596a16259832cf70822263dc618ab0f760ccca3e23e3dd2d0f74f42a5150f24fcc70c30a09761765885da7a4ed2d0bb19c2ecf716b26a8a97d25c25a30cab3bceb)
(br 74
(k 0 0 0x0)
(br 92
(k 8 20 0xb73dc10e9d97d20644ca9045a464ac54937166ae8b3a2a08b1a4b287961431443d2d22623d71096a269a84591332407e8f86d6051f29a3bc3796f1a626c8944c1ac8508b08947c558c327e3bc6990e10a53847c9593552d150b51123c821a559153ac4688b10e534b88bb19e27cf70378c090a2094d13e48c48c21c81a3e00c47d4b0f7535911033243c98a4880bc4493529ec88428a912d18633c3f1a60c51f0062060c93729a3252f0b89d611633c8788f0879ee25a678eb25c558c91a459859a3e0419125c44789f4b4bb0691a677891018c5d92ea796326e1642eceb24632459851cbb2461cc2e8c523e2cc67823d472864dc3d8730ba2cc528aa25c9f87927c33d3b0a397687a065887b83f87b0f73ac454d709f314a930a152a789b23e2c43ac971152cc6187b8ef14e1de958b112b43c2e8428b214e6189aa3e106818528b12cc1fcb71a1434d306998621c548d71ee488958d72d4a1)
(k 9 22 0x11f2ec4e88b0bb11f2946192721c644ab0bb5bc3225c45493e35c644c544c062539911d62ac4fc459529e853c4d8fe1f45282098a0d72a49387d14a2e86391227a2a4a70ab14e48822d4b0d74f49393a0eb3144e935166899421e413e5d90f27e4ec6b9273222dc598ef1d62a52f02a9d6224958771661f439832c9f2ec2089b14a2e651c9d1421167790f14e1d6939621352da55d4717922aa795d1132ce9b83ba1a5bc9d9552564bd411630ab93d51d1327652c2c5031352c67589198a14149cb194f08d40c878ab16628e618ef1ae4ec539790b1315bd1415bc2825d93d2764d43c98e4fd610bb27a12227c5094f26a176b0a2623eb982a962053274a28ab23e5b49e8a72e654ccb13d4ac979492ac5d9670c611eb992b2be29cb593b0559962747325e1bc3f98324627cb1a4e0a1156898b113e29c44ca92925b84e9de10e23c3f86b0ee26446822cab2842acc50308ee1bc21ca10fe17c3588f08d134a792b2a44ec508cb2dc2ac978a914a4f84487d29223c4f9451562dc1dc6116232c3a97611f6042a5612562ecc73acf7))))
(br 160
(br 104
(k 9 28 0x226649ea9a8ab2764dc918c125626a978910cb1752ec508c127c274b14f4a2875a3658c9f82ac3791356cb88cb15248c9f88f0be26c9d8a125627d2d0cb13d2ecb2848d3d31cd097d5bc20c11258a5a52c60810e759522c431c890aa244608a48b39d61645488f2ed3d16751431c3d49e93a89a8e12351c60913434324589660b104f9362c4469ea136a296d0825d8a112d2a42f87d0a92c66491b2765b8a489113a618226638770e61ac759a928a1f44893a41c991de11251d632de50cb295709d1bca588d0b22043a9764dc9f89695209f2265d9964bc26cb716602a9ea32c41912588599322262ccc31234ec1472752d1321f49784c9864ec408b31525f4aaa0612a8d99e18e08912e9692f26a58c919ea1ea89844ca908325c7789f21c21c9d0fa1cc2a4b119649c32cc902098e7589113509f09f06f64cf511e5f4979122463d4c904fa6a48cbe98919e8989695214327d271491d45b84789193e4bc4a8fa22612e7a96225a2a4899430892dc3a93d14548c9b12d434bb13b1432a644c91a7a2a43e94530426a4b4a493d2364bc4294533c993dc1762444c8ab1421825b8ef16632d270bb2c42ec939231032ac638b1a962cceb10724ea2849d631272cc9f8cb10654c8190e1562365d8c130c3ac4b8ef236514c18cf16e27c9f8c14dd15)
(br 103
(k 0 0 0x0)
(br 84
(k 8 27 0x2ba4548d9d629c4e9130f711e5591b22a134778a716e2cc5d8850bb32c60a7a55d2727e2da8689b8a7296304ad91b25e31c9f862a1a1fcd704112324e32cf714e2cc4d8939ae0d72de1fc538631061de59a7a6289e8cb2ecad875a6ec090309ea8e1bc3dc898d727e284559229a86584f98a35c2d8ef23627a358850fe1ee868c71661964bcbb0850641c49b0c54dca48a3a065299225496846c872263bce09231124b49593f2de594978955140cb4f4c92b626cab91b0821fc598a716e25c4ecef0cb3dc51c7ba1a134819152ca4b4b1)
(br 100
(k 9 29 0x1423d5270b725e3bca78a712b31cf70af9ee53ca497632c5242ed2f2a63bc208f755c14e3a9620b71624bc4f88549c32c509225b49184fb824e8588a74dc35c978911de8d88d8f715d4bd71058a4e3dc1ead5975524898d4a9e54c7791b52c3aca59622ac3995b2f24fc3595d112659452c629c5991b15703327a23ccb16356c2d92f2365d889849c9d4f45384e8e658ca48b325e5748dae61623f89f84f97629cf502787f2b640942116284c70b193e122c98c714e4ac31c6589f60c32c770f51349e88993a0f518e4193d55c32d4928617655d2309d13e5b820c89943246524c714a509ee9a828e3b9763dd0d0608f72a61821567bae62c45cc9d3021ee658b992f1ee54d570cb46c14a58a9e23613a979ae15d5dcc689d32a604a78c3196b894b4f4a2ade0244a71d66086096221433e9598e1272442093a16e304ef29e1aea5a7a4dcb194527e9d849d570fa5b4b79750cb0eec093b2e256c978553621b455c612564dc22c30cbb5743ac4ea961344f44e8b61d68d8852c64fca298a15614b1d6438b3154244bb18231c1024e85094b31c5d88227658855ceb27650cf712329e5244889d2f24dc9e90a1222ac428459622e25d99627649c9b89393b52d4545413e454b124e4ec608b318635c6396729644d03)
(k 8 29 0x14e2c8302244bb12e7a9623146b8a39424b53d11a274b282525e25ebc9d513244896840922b88450da174176bc840c9e8712764ac9789d2ae49c9fbaa31cf518a164598a12e230c951471ae254b2844a5a868b48226b49ea9e9230f507aa8e674b097f2aa114a6aba58c9f95723634d8912f5e4f70ae91235d1502ec2ec6b92a7a9993426a4a689d11a0b49798d142314102538938f525e18c5598f0e65dc698c32ec1745cca718634c3307ab1e1dea389612a629221ea4ca7a1ea604ae93b56caa82eaca24e284c09ee0eb2450d0a99571273dc61b025944c94b4542449dafaa48ba9132e21242c92f2d2a289589d96249c978952063d47d)))))
(br 104
(k 9 24 0x30460455a8e2a43e8659224e9d616a4d9a91472245ad450810ae7a8a2947594274c90c72dc25406f4ac8192d0a9192b89ea2de7595f12d53d3d0eb4bc23d4b08927a8f8608f5594bb02ed7131a8f8392e427a2e248a5a2e453c891921d42749e889172d093f286624a296556c196a98c70bb2ce2a62a4b714211265a5a47cb19433dc51c13a968c35c46391b0ea47c4084b4792cc548b505ca5a5b9650b54fcc494326e678514c923e40ca38c34ec2ac6488199613a448b3172514bf95516e0b798f534a59772ce9e861aca4bca28f72ecb194349cbe82a48f8b3274224b289d1ea13ca386b1362540722a98619355d3d13d49c4f51b16e5d86185ba960de51c4187324eb38ef58c2ce7aa86302b985945a89d52cba8c323e51c9e91b33c09226c8d2ec11aa1ace0740f45f1020a92aa4196e1521285d89a13ab29ea2645085ba762f2264c91de286136b18990ee6781065d8c93d4399961365a82d460cbb20c274c913227ceb27a7ba6a1de49c16b4dc9d9d646ca78619364fc30d2731a28a9583ad2b26e5d4358a127653d6d4f44eda901cd67276438b318130c8d9434d419d650439d64dc958ef16e53c32477a4e46c6793f0bb0d62dcc331a28a9e8c10cb0b33ac6187531a1a4648911e446c9d8a7a56b689a8514bb49c8f9372d626a58ceb15b61c6093f5954b0bb09118d2ec818cf2763254b2e40b9106b188f13553cbb24e1065b87b09f4ec2dd5308332c9e93f2e6276a18cf3dd15)
(k 9 23 0x9b93f24e53aee8f8d728e24479174c113a2b6439a130c635610d61a752d710a795f2de62c5d8c149d4d0eb5ac6253713754c604b089d182b9a7a0eb58c5c9470fa5847a87327e53458d733dc02949ca39831065aca29532e29ea3650c2746087bb221e4b98b796d0b752c6197320e46cafae228acc8638f715629ca18d713d14f3ac6b8b89ee3189389f66c5149d854ae22859114b2e51514309e86f244632fe0c6348b8a8e3bc5299b2da2366445d8c316e5a4aba8aba8ae8c324e63c529072ae57cd69693325d5610fa24e46d4d4ac4dc5d849d7522a3d4cc94d1891ac47c791ee34eb891b4f44ed4713d514a1ace1760f749c9bb128680a730c9d98254c52a7a3ac5991f13a2e4b69430a78304eb236a28f74f48f875976694a59432aeb89034bc4549e97f13d28407e5d8a911b4f41284d11243850a8e27a27a509552bec082852758410e8a93d28e1766192713d3ac4f561166b389ea3e24e106759ee27a47ca194b1ee2cd2f0910f71524f4818b31765a4c8ae21f45c84d1ea2241b4758a900904121c4589f1764e87d60429c5d9913066756113d4bc810c71522cc5c84d1121eeb08f29a8644c0a6a4fcb485d2c251c2e4939ee3057d))))))))
(br 136
(br 103
(br 120
(k 9 33 0x2664f96a9f98126a5dcb6841a9e1ac4383125a58c338a7091136458a7a361364a83f91b32c3bcb721e34ca584088731c5d90316612f2d48d92315616a9c8c713616a3492d0ef29c599690e24a4c308714f2ec5a8b71662249d08321e22c638970ea564a389f25e154438891ae244791290b293e3c8638c22cc1e5031021c4d4851d294d427d411912924bc62965352224bc9852b24dd3906394727243c5989b4ec564d730a5859f12d1295b4b09416540b734d292465046191b25e5858b1472eac08254d716609d4a49f21e0f21224aa6e5844bc2252921c8d869a3ebb8644a48894ecc29612b650c7789d98640c9992323613b2249558c4a430c6649d1e4458c516a28263862922a781e44488325e26d3b14f1162d49f13b2044ec6108924430d0f0796145d85a8bb2066b89218618c5388b06b2d4558b71ae2ec244952c231c388d25284f8ef0779a64fc9b13a1124b8a8aaa1de5544116651c4b50321e5842c9621562cc5d89326634c3c89d2aa4d430c558b717623e5989fa669489fa5e1564884f8d79912c25548783930655c53a6a244a09891025642255d0d25889489148cf5)
(br 105
(k 9 29 0x30a584166b985990e166b08bb2721268185d92e5c89d0a70b21d44ed032243bc2d48944c2cd310971de294b08b70a72cc585312c444c5b8a71862cc770f21ac988310922c425e4894e46c9b9de23c2284f0ee44c5d8439661491762c4539229a8589122dc1669893722c4ed294f41765c9372661deb19972da1643391b08944c98825cbb2c64fd730ca1dc3a8c34340a74fc9b9030cc524b50b51e44d4bb2c20f23b84c4872864dc2683f0da1ec388731de27a598899390f221c988fa12f224910bb87d22a43a062624b97313b29c40c772c49f05393728e0e64a59d4ec4b8770fe27e4ec691720750870794e49f0da588690ee22427a2607d4c44dd1311610eae97112e1dca38692ec4ed491392622e42e48114a58c2e48b1664dc8a87325a46cef0872142241d440a1a6289a93a0c54e446cae93d2621cc428972261dcef292274b88692444bc5d9864d8899312522245d95b2e223c4994916a1a44b8c309ca624a4478932be59c5a8c3434818b740429c4a4a513a224f508931c31c628b50e21b44088b0ee27c4bca712625d09)
(br 99
(k 7 24 0x2d4275130184954c44086d0e20642a8449312aca587513e4f53910321c8784196a4e85da12112ac84dc5592a23c878d22ecaea3e59caa94129250c4593b21e26c9f8813d42544e8c3276224850349491121849512e19c1c90f2125b8818b26885d94a04f96a688f225a48c9b93f1164ec3d51f22a4c43995910e424b314e159224b482ca626044d46108712e4dc9e93f156344458d25442253909e98622c3489716e4d4448f24a50103490e2acc5)
(br 93
(br 132
(k 6 22 0x10215b2743bada2de51c5989e978392c255427c6b2c625eac897a6e46c13aa38974cc9184ea262b655434a5a68844aba50452891)
(br 104
(k 8 31 0x45892262a486725a1860fa2c861a8e43cbb89726e654bc8a582ca72988b10e64e83d04ea2626c5b93711e25caf8aa1372264a89893a4b40105549d11e4b4af88b12a5253912e0f4409c90241f4a397d0fe2c88f15655c3992d12e1ad391022cc9b89b21e2dc190a492a1484e8619374e430d7907a154ca8721c413ac089b0e62548911f2466c410c4ea7227a989713327a860498a7226e2c9a90aa0fa4487332a292274cc9753d44e5b10e2188619311a4332ae97525a4344b49507a214408190b230d5903188126c3789711e1a44f8710fa12621c890892ac0640c4239120d23e8711ea588564be89e8989cada332204390871352c5152e41711ea2f68993a4dc5b8b31169c8691842244c42c4f5186404951314e42c84c539131524878f51625b49d0b145569044c932e44787716e22c9e88712e4c45889a93a454b5)
(k 9 34 0x9f09b09b13e20c3991b12619c891512044b961296204ae8552b619c44aae5b44b8b693e44c3191553c2057111b0532cd492e49e82a8ee0fa0aa4b4b121e988610711121544c4610b927ca505c85c8ac8da60c52a1a5894b14b5248793d22c2a29c8591d42cc2b68690e584a390a1130e416686aae1843a8810812249489a91313c3b93d22a5a89788793e21a899860872b29897513e5448d93d12d2244f4b32544bcd70b51372ae4d44f9511511c50d098a1a9c88996626a94a021664e86913909513951c8d93744c4094913922646c40915266b190f09b13e988248d721e4dc988591623183897512e21cb19721ae2248b24446c4f4618b92e617219c6a5392d2565474bc4b55b12d58c14744cac9222954322a1a944d330b125e25e2c5510b92944bd1b13a1d43b89527a4b8a892d5bc162504c49612c61a49ea265655f0a882f4bc9e89d2c650c8d88b112ab8a38772fa1243a9510e2204af9152ae14a5251b35c44c4f51b4044cc6b9570ee2cc9a89d14a87819cb948d0313d09526e899310d222c949592ea48cf5)))
(br 66
(k 7 23 0x14e1fcb509e41a2611c9d2ae174498b90b921c2e48f08729cb31ae16a44849a0213e40c4992226c15c539372b244c869011ae19c2449f0ee2cc3695620629e5c90113e2ae8685910226c619412941e4272439664042a85d13e3d44d8ab1a24585a89790d1de2247a9091a2a484c4b514935c48b4227c2e5330c30fa3d43d86929e22c7789e8d62444f90608a204a50b529c4d82444f96a404ab0da1e49703ca1a10e688f513643c598b92dc62895)
(k 9 32 0x1860f29c87b30cbb93b19c8d89308e26c3b8551de1864f889a8e22c9b89710e2545e49e95523625c2690f2a213b266899370c3a264dd3f21e1364ba72097344b99ea196244950f5624b10a51132cc4b84d0aa226288612d222655ca18c32aa2cc8d9de5c49aa621623d4618e20951365a4b11a40d11f49b93d0d11cd3912246c5854911625c1a46887326c5285991f2d230cb89ea1c4ab0a596f3d52907aa924089793f2ee55c4f94708d871344c313143c4b88b10e295091392dc30ca70d122427c3888931427a24c5248b2461cc41913186079296458872264bc3f8898ee0fa4b9390724f88d8970d722c455332629a84b8790e258c24889a362090f13913a25c5589314920c4788b0e22f222c6b8f21564483288911648c9683d06a174209590d21c41e431292184a540c35c3bd1b23e4c44e42ad032921ec4e9772760924f8c32629a83b8ef13e22c4384594eae9092e22062064f9020e922114868b303283289e44c4891504a14f1fc7909721c9f2ae09a14c21c4fd2f27c1942f43c8d89b8d716121c8b14b1ac25a0f26b8870654bc52c912464f8a490222a1c849966074558a540c24c8185994a244410811164484bc91081a964bc9f1ae20624c9710344c40c24c970ce208898a3a5e4dc530912268d9de0fa1de4488b1021e421d511334a50d2e411340ca882ad03244538974bcb188b0c327244d2311346c8f9310ac9311164f45588d9224dc8f96352427d390c20ee538710f244c490528f25992940440c40c898ab262489550ea40422c478a7196554a891b0f62ac3c8754348784893e4a4b104392e50c50d0f0fa5248183ea6626a52d1523648c24c4ec4097253c309350ba1e43885f4bc2e48f08493327cb307d0ea9889c89994710e4fa2625a1549788788b21c4fd490875f452d552ea2aec09350814c421c458922261c91527425c4488997255810e1ac41a125a4309150e24b8d210e9e8b1344b5))))))
(br 119
(br 107
(k 9 31 0x15930443c8d9392d651c9f88713f1d615c3588d2d6112a38a52e49d8609061cca98970a731c4f84d98610f27e519262ba25c3993926e306878f12763046394294861aea10e5a84e4608388c13ac4e48d8f12dc61a5255c4897b10a2d52f0c10a496e5e4788910a34bca18458f121c50c8500e9229c9291632724a89f0a31cc2b26092930c2526198e23425ca529c498528f29e8878fe27221e4ac8190e4c49498311a5d45089302a88b2525087927250c3f90321e46c4993f0b25ac4f82291243c9a86d2b64e49897b2dca19032d64fc2beba93e10e3f89599128659cab14e16e8d9724f4a308796a1229588d2ea1fc499293c44fc9702361dcb7224a310625c4ad0f2ae50c9f9672521fcc105193d2acc7051a1e4fcad94128e31ca49292ae126819391566183f8a7282524ab86b27a57c3a88912e26c4f8ab28eaca2a18211a2449794e27c8188b10a21cc92260a727ea4861a725648995f25e1fca993b15646c4484498e4dc565290ab25c4b4a493d0b225a4891b25e25c2494a0692ac7112f2364083d98213d4545c494a5a4f83048792923644c9794728cac8a5102124ab8692dc6484fca1a5616e9b88114a2443f93913f59c4f9590a34b4a38c1915226819570a346ca988da5e4ec4bc972e4c5)
(br 97
(k 9 37 0x28e2e43e8b382e547182948b516611f51c9f9563f83b87e0931563c45a9030d626c50a8e4541f97715c47c81a8e1cca994325a4bc498572264ac479972ee1acb907d2844185c93e22a598ab11a1264884927a1a2b38c912a438788b54ec47c454ab55c3c48992d2ae2545c96e12a294c711f18e3244188f0ae2ac3b8a52ce318b68688c947c2a2a4b0648c968688f223ec084793f2945249c86945447c878b727a60d3108f992ca8711020b72ce3c8811561c4f10879a2b48262a49390874d4ad91f2462acbaa2a324a113d2925449c8d325a5a53b0438b727243ca114b324b085711e26c4a84aa7a27c418879660926398115610f324a513f10e52c9d92f1a656d670a121e1ec4989b0fe23c9e89514a348528e225e1424a89f12f3c4ad87322a28cc14a44ac4e428d474548989ca7a156648a509b59c9111f0c914a204598954f4878590f223c338b7068992b896955c9d096a722629792309da7a5cc9793108712a43c348eb4ad1f04e9224099511f60c1a5692b205921c318eb2e44ac9e8509464b49186714a1f84a98e27a13d52d492a25e4b48b925e254c116321e7884ad4b14b4e44d87f26260c51c9898225e4f89c98e29687897ada142b3860ab229443c9509d4f4294f14a44fc2453917523e2968795b27a439291293044a5592468a82964ea7655c4ecc10fa24443895a1e64852895123324508b925e5594e1220c614e48947276292c1ac614678831a9e0a353d2f32a2d225a6991f0fe21e5184092f53c3e8b321c918ab09d276948508e20a14e513021c408b21a460c969a62942495709340c8a9512445b8b32462ac94895564122538a393e15c5989310a2dcab84b50f30a56453d2f1022cc5396323e14728d2b21c4acb0a762acb90b714e2ac8987f324c5)
(br 117
(br 105
(k 7 17 0x8709f4f44bc9e84f8a34ac8f91b2c43187f2ae25c948671461643189b0895e4b90b1146538538ea1dc19c3c90e0f24e92604195d0553c54727c2c4a72ae60847c9313927c478972d646d154bc8992d10a2345091b1820ca8f89d0c655c29c608de2e44f5152cc2e42e53b1ec4ecc7)
(br 99
(k 7 25 0xea4a93110258c599494f44294b2362345294e2ac688b514218c648b708944c3c88703f8419120bc5094907a12cab0d623c9589714a1641d45594e0c25445095d0d64e4a599214e59a3e1824aca98a519221c3187913d2dc4b89d296296398559062cc29d391429484ad3d0b24a4988a716646c9195914752d15)
(k 9 30 0x1470c21cc509121dc4a8b32ac4996314a21c9c8850a38d12244e4970623048d93113612424c7725a48c4f96a19c2c8792520932ac4fcb12462148d92d2e21e427c8f9532de56cc1943236948592c61226094b2e43582cc3289b236558479121dc5082e9824a4408592961b43388507d2e42c4970d6254a70870d106148c4f8f12062a28d85913d4d44b9621e42e5291364592b01b45444f2444f82455d22697860a3648c1b92909f246458a3ade2268184f51f214305670e65588f8ee52c3586732411627e08620c5c9224b44a48b10a58c53a8e1b4599561823b8930c623e4b86710e23e688fe1122e452895102284308790432445a86b0ea3043b85ca52164338a71264acbb9460733248188529220434871112284528a39571dc4789f0d62542246498252c27cb5048912518970ce1645392b0f24e82e423cb510e25c91a3e5dca092916346c2cc918b913a1ac5194e54ca78ac8b950c2ad032964ad150608b9574988a8a5652c5984e53d28e2be1643a93d27255d2b13d0b5574318af983544d2a4613e27a9792b0d226cab982588b492325629c9d0aba5e48c9ca2613d2c49882c52f51cb1ab613b29c958a10f225d2d12b46c1846093d13a27c2c54b1b34e4598a115656c9794910a648918c90b60c113e919310f25893910e2cc4b8498b34bc324850a11235449d0b30c6a58032aea8e27256d2f296292438b328c146ae94b13b4e4a713d46c52c5388b0b22e44a8850a3284ae85b13d3246445314b09d2c5530a307a0bcc10c92a29189e8a34e52b4a40b14f5470b18d38d6318932461425193d4acad8ab149262234b189d1165d4ac93527a27d7117127a9c8b3454b7)))
(br 138
(k 7 23 0x53ca32dc5a87f16254c538590a394654c6096328625c9b92b26a2d453a1e13a304b1126524309692e21d44185928c538730b94e443d9f051abec88b0ab2988262518f114e2d44e8831261d4b896e4f858d4f48c54c14e5c96e46c8f89ca465c44196616e638b39562729e891)
(k 9 29 0x831624d92b14e306ab896a1e56c62895ac613a8f96e13a29c5091f18a9193f28640c2564d92f2b618c8f89714e69834c28e699621ac339361a6224c523e43c4e8d11924f84ad290f256ca893d1a2324608e61a62944a91f18a1cc648d112e4983243244a9362844398e3144991f13e4bc5893f206558628891363049114716e27214a2c45ba8e1d49e8d21645186085b96224c38a5223e13a6098e0fe1c86095616268a622621829484d49886326c948ac94a588aca3e344628ab2ca3247d0b509da9631c8d85283c95931d292dc48c7d0e61166283094628e4f851ab61fc4989153c4a42944a4d31314e4b114e2d44f51f18a3041c8c92ccb126a4e4b587f09f4bca992313918a27c47897306ac84fac215c3593123e2626889b07b0439464d50f13e1a44291227227c932ae1594e4a70ac8ce69860ca59392a24bcab96e48c2186b2c615c14f164a32a648c819570ae5885b94e958c90b09a64ac28cbb85290e1124d86994e48c1949f56429c490a316226c4f8f209e34c191292142c643a9e0894a43f92313e609030a2a381944492b28e978512c628454553136488314a3829cc51624892912f19c4bd1f1661ec55c8f12b1622c8b088f112879a62dc359230a727d3b0a727625ca792313e5a85a9565c89692f1660891a44f5392b22b65c89e98224434d4719262834ca39574bc59859a0658c458ab95652cb109e8a548c9d95f28e1f4488b90f656c58ade0a3a96554ae93f2de1fcc195b1562cc28d392c531060cd32c535048a7a56caa89e9928d84f4b715734c1064387331c16e44a6a2baaa85a8b70ab16e638589669c84e49f16a4885988946c3442dc892e4272559928f86489127e51c2e4b524d13)))))
(br 107
(br 129
(k 9 31 0x1822f20da57c9f5d45088d13ea488f27e4d4d09261494ac7509f5044ed391492f29e84f8fe5184eca334aac80fa9593e284ab9333ac2849b4543052d12d294638cb02a28792d1925249993d28c4089b4ec6382a2af8c91423c52b051a7a6087527c3046f15b64402450d4b4af946624a48690e22143ea761d44086f5642e44f314b3828cc11d62142789111e1bc4b8c7096959126654c50fa4f87f1964a88788f09eab24f96a17130624ca395b14a1fc478f10fa2844688126a0b29e9461e4ab8c118e2d44a9860c128c508b1a7a59d01061827e449671165183fa8e1acb90c360459c9b0b95b44f9632828a8cb1d61124044685927224d3d1e231cac89514a4b487021d2d53cb79772fe4ccb595f0c32ae5acb789327a958631471bc28d0f2ec2be9f89fa761764e54709d9262ec9ba6a5acc187b10e55d13113176254255330a521c21cb52ce4d4809832bea98a78a792d26e22a3d86f226a39352fe256b795318a60d1b)
(br 134
(k 9 32 0x14629c4bc4bc22c89256559510fe53cbb2e43b8750f626c28c9f15128e2d41c8490e25649d8a3a5e1a4b393f126618cb06d1165b8c195f0ae2ec4b8731861ec4989f07a16c2284d12b174429465c83909211627c3f88511255c8d8751641b46113f25646c770e21a44098a08905122c2c81548927c224b514a1b74ad3f0820da979461a43888d4a429e60c9f9752ce104b90b94ac24d2f10a2d4ab91b2261dc4d8810ea32c790a717624c5e44497d34a5a4aa94126260c2929494f2ecbd9370bb46caba5e6444bd7509f1264bc24d332ae9d8948fe09e1722ec418a34bcc08690c21ccc889498316e1844587b59c4bd71314244628a216d2a22045392b276694c79463acb18b50de1ec5b95757c5043ca26608538a38a723618a14694a7e214314c30ce1cc3149708956ca98572261ac3f8932e43b9571020a3a9e5641b424a5e5c88b06d44c949610a51dc4d97628e7590e09489face27c4e4c50e64bc5b9462c6419532244bc9112f5d4499130b718a54cc18ab25e1c43788f0d25b43e84f94a1d43143a922146538308fe999570a346cc909f8c114e544c896d25a44ca32ea46c618b518a4c4429591766389c8890ea1bc3d89f14613e082949310c20821c851304658930c1314144438752521225d8b2156388948f21224086298e1a49514727259ca889b09255c9a9330d397108760cbb3325652f13e4fc4bd3b13f32c3a95f02c9762e25193f13e5a4309552a21cc8995f3042ec3d88719630c629674a45589788d9462041e8978925d489897ab21769c8c52dc09f4a4c110232c5293925c2ec538721124a4710d207b122294a32a246c9c8cb1023c828c7711b2049887b13f4a424533182102618390459222049f2d44cc3f8870e65549b95727e5049a92f2366489892931d01)
(br 99
(k 8 26 0xae564a38a114a54c6082b95f1ac4f9090f22528093125a5d4b50e61471e25298a25410f2ba194a09394ec959092244093111e4fc80827a454aca521e4c10e63c4429391024b49890127c9a8a128c4f42246084088926a2353d25a13c4295714a3144a8a127e9d94e1468d8294c526289818c9f2263784a8a32ec27e4544f8a39065188516713f3069e84a94622a9a9420a32244f8d6142254a713f0a313e4fd3b07355cf10875644f4bb09593f2250913140451c44a2646cab0a114e2345a97510a5243486b2760b21a4810e24247885548d2566489dab2156438438fe44c294bb1391e4c3)
(br 149
(k 9 30 0x14343c53cc39491e221e5a8c127ac1887aee57c2c6c19694dc43c608b55d4c996728e9d82f9d65ec8d93328c43c971360c19772ca4cca317753c09cb06179466955f0b9644575751092d50f28e55c28c3c84f102438a52dc21d531152ce4f53f0a309e54c5b8c52ac378524912ec26e28e22ca7184999530a70933ac25e58c1f50f1842244f28c1e96e0c128cc50a31cc314999293c41425b89b27e1bc4092f2144b87894a1c4488871391634a4628a50e221c4b9861124bcab084a8e54cb69310fa25c4d8a514314648855ade10a5b8810a98afa12438f126e294338931462dd2f087156618848b71e287818d2f1ea55ca78948890b62789490943c45830d2f26c30ca7304bb2543120ab1862145708918ab79911515d44a4e8a7a33a3151510209e6083d4c11d53f0b29754fd6926a2ee5acb68b725e64d4f04f13967c2dd374cc2246293318624c6b13112667c9e90910e4bce18c334650c78a8e5185581d4a38a51564dcc509e254998f11022764e4b58c31028a93d0d64d4a30f64b8608b93222bea78a7aea172b392d14a58c2e53f122214998873ac5a83d94e0ba64c4b93b099a524ecb181ac4f4545a94621c3d953133146758519391333c4409932761ec398972a621cc522c9f)
(k 9 37 0x29cb758c348712a61cc2853f1961721ccb393d12a13c3f8edac62848089713332c618a7133314912a21d48093d26223c4187f2522344f4950e21130f2399372825084a9ea1265288513632c1cc9c84f10a404c90c52ac27631420c6292e172999372be518998fe146898649294e438862a822943249690a448558c13c425e6094e9f93e18618694a1e0a34a51b2ae25212f0f2324930979821f43599114a1fc5ca522dc9f0c109e1e4558950c225c518a523621c912ae214659d60e62dc3087910e2144b8a51332e48d8cb18614a6290212d2524d4358a71394cc788eb27c182b3937324304788b91d6898cb2ae43c8d86491320226e43cf11564c48d8871025b91625e272524af933244388438fe43c4bd4f051c892458112f204989690f14a457c4bc6329e43c9494a2523e89e9ea5d8789290eb01952f314788752121e46093128c8986b0c558c5b87f27c4055711646c2ec48a1e0bb4044289721e1d49d8590f2564848a118a304811dc266122204b905c9954cccf9651261fc525592d65449a95f1864e4a1a7e2eeb080fe9a96b2761d44288d1021e460ac69b8524814c4a30a3252c882884dd330f2524d096d2722dca34f44d4f11d68a85385384b88b524849391720e63c8c31462b24f43b94f1364b42596b27230ca990914f4047f4fc3589f9d644cb5)))))
(br 135
(br 97
(k 9 31 0x13d10328c22a9a9032863c89a96728654d3909513d25d2b25a5a42724aa621224c559080a72978b28c54244e43388f9790d15647911e4fc1e4c90a759c2849704b9a2192a8a121a2142408d212e8184f51f14f4e41a531212262ac85da5a6385b89d27e40c8d92d25627240cbb0d11741928a8ce0ceb385d87922a638988910914e46492d206454788d61ea9789ea0216e628a223e4c4478b714a5cae226247c27eb394b4ac9e84f8f54bc40c9509ea02324c71772cc2b29e92d34413ab58a71262ecaa8c52f65dc4e52b16654c8d92f1474b48185995312f34463848a5a40c959631774c53d69c9a8455632a62e49896d2b2424b08f512a2a69c94309514228c5c9a218ebd868a5a15752c47d152b259ca189aa02314498a712a54c96ad62028d89ea0613a2eca58934ac3c43f96625658c8f8932b24c4325091e2314564274bb166b482ed5112d314b95dc27ca88f5109344818c52022cd2f5c428c3e9610da564698bb1a22843488512e46c9686d31ca992b0d6254419030c72ec409092ce4e8688fe3c428c910989425a82ed032e41fcb309d0b52cc53d0324c6289594ec190e0a731c2748a8530ca2e4a31351060fc9309d40c47d0107932e598c51356142629f9352a640c952c212a18a47cb08875d429c5988331cab9014ac4fc988f12e65845995356428d2d04258505bada809912aa5752b262978324a726a0824e89318a25c2b88112a40c418f14f427a478a12ea20c5b95725a5645c89718268a7618e21c0ae6389510a1048a82625a90e27a4a93a10e1aca713d2ce4f89e98a50863a1229e5d8a58614954f4c104a96359c3144a93d4ac14263aba18e255350c5294a304393516a2ec0e93e5c85983c93e2e42c8690e21ac5dab21671e4ac8218a74ac5d8959461ac4f4c73c427c9889d182254b692d28e2629e95913b54c789014bd29)
(k 9 31 0xb705197522462873192848c122a0b92be4acb693e28e22a989a254c5b8a38278a5a564f95b11e24c344ada5e22cc2896aa62964bd510a593e9489795316e51d5d020d2b4bc528732ea5cc8f95d25a4c4ad9612aa53cb34244dc9898e2dc4f8d12b64c42594f0e625ea19330874b411295aea26e56dc109116e5197315323c5d4c74243c4931664d49508740c27c3064acaf94b2aea78412e43183ba5e1d45b8d12c4252959972ae5e4608c71a251d3d2ec51c50d0918e5ac4acb92ce4fc3d96316e24ca7062975294968b513a2849e8a705294e649311a23048aa7623e0b954c51d0327696896aa224c8088495d4a4538116439762c48190114e2dcb32ce2129f8439224549e85da62ac811254c529712dc9c96b47c399430638a5aa6a889584492a9e863a6e564bb17229c254b109f59c31d3114b02d24492a31cbb2dc408a113e12b544a59572c646ce487f1422543c9714f42eca708b2e4989674d40a992a5b97623e519632861cc4c45188327c27cb91822842ec20d392742dc7b3444ad3f0974cc2a631d7712e59853847ca32e22a84b07a2549c8418d23064385baa629427c732860e659a764bcf50951ea3c45d8970f51e24ccb712d3145a85b8f50e64c4b30b894a6386389116e8482747a8c74c49b94727a4d48a8588d24b4d110959c8199614a1120b54a4a10b132c5d8c516f304164449224f85082087f2c43984a45b9421d44f86f2023041c9792d228ca711e5986d04e5312dca19370f65dc27e4acb34ec5c4932d651c4797213e0a52cc958c14ec5c86d27e51d530609ea10e598ee1724bc4793d13e3d4c19690d2244810c159c1223047aa7e1123d53b0b12a65c967564172978892ba51cac85191623d090f515d4244e8730d259c988a722a404c709f40cd3))
(br 99
(br 143
(br 97
(k 8 23 0x31929106648511ea53c4b8b312a4e8a310a11e29ca516a12929c428a50a22dc3185d08344ca10e21921064e8f2252124304830e22849f0832561e44e9021922b29495116a1c440a1205128c508b707e4d49e8972b2142319a20714f427439942424ac8d11465582d45b93a0a3274ba88322a2cc590e20f44f90e13a1564696d2ae1cc3186b14e20c9585590908cca8852520f4389752b2294408b52ec29229eaea96324a887914959c52d912aa3029a8b68c15d4255591a248c89821ca495d12a509230fe2aca89594e501)
(br 117
(k 7 16 0x13d09ab06254528b321c5990e2944e8538a4912344950ba8e65d8112ac92a8483f89d14a649560a120c538d61762ac21d6318c344508b352c698a48cb14a9185088929c9516a1ac6485a90614e2ed4b10e16d2ec631a64f8ae9592724d4224b514a53c1a2ae9352ec478918c62cd1301ac4494e4f88d09f34427c8f1512ae4fca597129258ca392a0892624f9422ccc108909f30479)
(k 9 29 0x27c6b18a21c4489d176404518812ca5d4314f10f22ba2ec51cb69a90b71762746494a18ccd9b90aea8e4dcab8c90c62cc559731a6c18d14e4aa88daa60ab2945d8f12aa5c43c8c38419562cc4f9922a6319930ea6a53d15d65491827cab1cc34448d5d4c4194b68a5087324698734ed132a213d4e43c8f12cea48518891561c4254d12ea5548a9292921e4a89315642d4538c52b255c3f90113a46c408f612a1e4c10e644c2a82107e0c4178d12ac1e86711e2345285b8b20da4f8628e22b244c39976176408298d125664c409132d412a2d4891e45985d87329c21c9d0a7256608318ab139292628c12e210eaa8baaa20e63588112b2ec5385d93a4c4304d128c59c8999201b4952249488d05e0f42595619c3f9670e223c4093116a274528c914e1e4608d2848449131134e42ac6b2ea2baa585d14e17514e0c49f9e24a82ac5b86330652c438851a67895527e29c3d946272598b38b32a65d4418a70532ac9d0ab1c42ed59041aba18c6995311a4dcbe9652aa4fc89a1212a2242c89f0f64fc698a30620f42ba2ecb591b26e4fca991216e9a9712da5d49e8972621c46111e2cc2544f94e274a50b1a7213a5d4a597615628cac8633325b85908954c3d86927e16e564baa1204492a558e62ccd10a313a5649f9552623445990920428c558bb07a12c14c850aa1a45294b0bb23c52ca727e11a598558b314e27ca13243c8af8a8a765c427ca709e93e2dca391326e424ac9532e22cc3f8be0814f55509613e398690a20689129e95627a4e83c8a34fc1d531304f5)))
(br 163
(br 137
(k 6 18 0x4e5532ac4e57130a142ae8872062729f827cbb1390ab4fd232069e9671093144c5370870ea3244c49d23c176349095fca78a7a362369a93b)
(k 9 32 0x1030bb3ac2acc315f2767a8758ea3acbb3d48a875b521c52b0fe23c9f8c333263ca194f26e27e8d96325a48c98a7a11b5a49b8f55e425a14e7593f2025c49b91529e9e9314e429c8093b0bb262344eb18a4547aab20a51ea5d9391441ea3589da7a3148093f1764ac8d89b8fe0a640c3f52c1564ec6194b3024dc9fa7a5443f87aa6a23c9c96304548ca799205d1a29e8bb0954045088f296276358174ab11e4d45d8b732418a358950a227a5587f2022ec759711ea2729893e4d84f8c308309d30ca10fe2769f83f93148c4ec9888f1a4af85749553c2543aab22ec4c49585d26e80842a360a1404af8410da3145d9591c430cf1035a766483c48913e53c5b89d0539823f89d9564542dcbb14a13d1acc90bfaba5ac969392d2544b08ab2864c4a795327e276a490d22a1fca118146ceb167286524d093f2f2604c693706b46c255a533a6544f56d30a564f54a44f457c2ad3d12e52c9f9d623c2749f0a12344ed4f0a120453cb71293c42c82849493a7a84fc3493a4a827a559d64fcc911527e23c5a8711e207f2dcc930c50c4b43388b0fe58c9892a40c8d9761923c45d94a206ac89589c93d4c481a021366290e2523144b4a884484488715629c4ba561a4b893b25aba93913914eb39310611822ec98a5212329c628bb50c5d4959a230c14e9193a4a848d6720464a12062d4f2de1ac3b8c24fc5389b12e1424298113e194369861d42848d0c942430c809810ea4a8c52b219227e4a89f1561d48484d91a608f110920412a06d1062798240447a9e4fc4f8bb1564495f09527a2125d93f0de32c6288f2024c4a528c14a23c3888d1e22846085530c3a87f1d61515b4a589f1e25749c93514a2024489e8fe13a969370c346cb708914a1d4af8d11d65a82d480a52ac896a123d479))
(k 8 26 0x1673d447852d292a2a9894ad655cac868a5a27a628a706b4a45189512d4f42952b13a4f98f29e21c688690865546489e9ea44d3b059ca30d314c1a6a88a8ac64ed293d4ac90318aaf8afa36062aa29d9292361fc5d93948c0a33149b0bb21c468b394f13e1fc4b871274348b52b25bc3c88114a44c6884a9828490108088127644c518752724d8a52c24247a8d14c41422b29e8a7314528872d657c8d92b11b296758c90ab30c29d5126a3d4988528f52464c48493a1091ea3ad5f0988eb29e9ead62beac8ca8aeab267c6482550959d230c32d6a595307f34c424790ab21c304c54a45042ad592721a4bb84326a21c989291a655c95855ad657c53a0215d2b214e4499125a4d4a58d318a949571235d4478609591e489a769f89d85388913b1a43f99527e2ad371492723243b8830d21fc4085d30cc089dab2276399671d657d15)))
(br 129
(k 0 0 0x0)
(br 105
(k 9 28 0x16a3ac4a4c10a34c4284b31472562569c9621827a830479256a984aca329661851ab218a5dcb393717629ca987f2b28489ca264f9570c1172294294b10fe13b2cc7aa6e146ac85c89e1dc1fc60a123ac3588490e09f47d13089abe4ec224b943421a898f52122e59f0b32724ec80859afe44c95aae09d2cc8691323c2e44f90913d44c8b18603c8eb2725293e3d46184fa1244c5c88751c2c48684f0d61a43b9572b252c848b91863ad6f2dc971221c43586d0ea23c3f89ea261cc608479d61944eca72b2424304f510d182564848911bc2dc849592ec628b909f16229c20c53829d3147c84a5623c424898a111a23c3f9821512b65ccb1226aa827cb114c0de3051f2124a4a49533d44d41fca12924e84f98a1725d9660608a13ac389370e6244539732b24248693e12b2dcf5082194628b924c4a44890d2264d4ac9093063c45c9860f52cc5d8f11292e48709e89e947294aa8509ea4cca990d0d25b89133e2ec628b50e621a89887172564891369783ac8984e43f1821449e875252544224eb51c2ccf509d98a2844e8630fe618238970ee18c948f559c5384b8a732c9b93e2e53f)
(br 134
(k 7 21 0xc52522145a9012b297a628d94b25a51c294b10c3304294ab1595c44bd3903055d27297a524bd1b2ae5c4b095d2725bca492b252649761e41a40d21e52f4a49714b32c3053b2a210a18aa397257c1d4ba92d2a23041d49b12e18caf8792924a43493b172998eb)
(br 143
(br 79
(br 117
(k 9 29 0x9c92b224a5a8e648732264c499897a7220451d491622722565190e23cbb2b2272528a394e25626aa48652b2204b509c96ab389e96711e1dc3a8952b24c4244a713a9f89e9422964bc998b50fe564899674243c8919932ce4ecb58a122620c4787b2921cc23ca330444c9196f21258c1583d2e261c418c12661cc5a94917629cac94b25618c3c97213d0ac3294f2961e4948930ee1ac17628a5606c508948ab2e29789787e64cbf829d3f23c3188489d10a2d47a8791021945087f0a14fc8730c2744a4b909d2ac30d0912f19c1fc791422564193325c3241992e52f11e19cac89514a57c288871922143a8f22d42e4bb0b129c4e8958b930419c5593b14e21d0906198213ccb91307e28c30c9d13d5dc43a7e598438a79621e4278c308732410e588a34fc29c570a719c0bcb30f11942249732c1d42045593a224ac8951722966084e9625dc3589308730c30eaf8c12de53c5dd2f1564e491976156212ca861a764e4970bb1592924fcab4cc4ac9f9150b3324ac8c12aa0776648a89311e2153915c28c4e89d92e658d493927e574a582c5730ce5fc9795d25612ccd9132aa1ec3594b10e32d670bb2ba9186194213a69d3b0ab1763a81d4bb24c57d4951cd1)
(k 9 37 0xca6295d11e1d4448958ee29632cd136e25623895ade2e42b86192e4dc338b52f65180f47711a23c16c9526a4c424515159654269291a21a23f8274512acc314711c3245288d0552444788321c1fc7909d20421cb90970ee1b43e87f12a274318c924ca30a32d42ac670d14045082ad0922428d370ea9f855a6612210e2253f14a15c999292c4324588a122a2e47a92b10a1dc0f26192e59823ca30ee2e4598a107f344359011566086594e0a30fe4a43589d30c5a8b122657cbd86726a4cc3a96e27e7883b82dc2152930ca782dcb9b16bd8b3067061a96224c9b0e4387317b1295257714b4cc2ea84ac618258a5656427253ca58750c14c45584b96326652c914ac52d4726e2c4ac8a61669e89785ca624a44a89d27a4cc61a6a25627a325352de4c494909272564f515d2724cca5a262ee5ac2ba27a8e09e9795314952caa93d26a12f21c61d6327a64d2b2de0ea424a592e25616aa4824a623049e93509630cb712b1569983ea6e16230d15344bb))
(k 9 28 0x8121224c52889205293048488917527aaf96e0609765b8813d42dc751014ec0b2518c512620caa90928e378f10c32443883989721c5882ed490bb4f49c86714651cb393b0e22c4ab09cac62247a87916253c9d9131e29a80a5424808c34acbb1e2a987f0890aa30c438a98254670ab25d2b1471fd090872c49d9133061ec329671531864dc3c9672264f47a9824541fcb91426885d89d14a25c2eca732c2ec0725d9a247810e3d4524a39a2544a593d4ac8a97612e47884aa62563685d8de2124096713d4d44aca523644c5caf614214a2c4489231125ecbc9591a244c3c9090fe4a87306196e60c5c87325c27868aceab85189590912b344ac92a59c9793b2262e53302ea958f51825d92a2ae8994b19212a5887f27610c3c8a104252b11221c8a976518aba6a11b4245194e12b1821c4a99ea7889116a1864b88f1dc10e4e52b1024245294b2b24cc3f8f116222491a7e048a56524c326624c608751627586183ac6094e1d6849330ce1d52b27231429ccb11e12a4ed010a72e4528710a11823c9130a72c4648f11462d448cbb0cb13d2ec6189721c25c4e9091ea294588851921d495aa6344b3))
(br 89
(k 6 20 0x8da5212e13e12e3a96227494b1a564aa95b52c9984ea6a7582e49726629464a7221460c4294629c25d0118a978cb22a3c46888b)
(k 9 33 0x588be0d2618ab10648c438852722243c821c558c32ed352763d4509a30de3c41822ec0f4a14ac2ec4f2b63c4589d61764782ba0934a56f366758530de18ca38af93148c9ca565cc2749d98620c898af8608a11723d5c31e268c9d8651065cc8993914eb883ad291462d83d5092a25bc648ce4b49f18f1fc24c1824a9862524d4a487f17651cad98310e758ab25c2ec4a4324d193e6cc258a718a5cc0ce4f84f8c6618874acad883276a585d85d86327d3311309f256589012524ec558830c346d671af0b6a8e4f8632be2da628871ea28ea7835a762ac2ec988ab4d40fa5daf626a5b51b0c31fc99aa6051d6509b5b4aea124b4ca818d0925a504caa9e21c9595527a11321d3113d30c23d5b2ec30d010c30f25b4558952122129985b46c648a11132c44cd5f1ea2e49d9a2094b06095266a494b25a4e4b09c110e6b4c29512520c118c498ab2464e4b289b3d4379011929584fa7a5d81124a9763685da6256413909551d830de53cac94b2f2a4a124b42547a8d20d23188da7a5043d49b0f52c4bb32a17628ea494121c9a96513556c8a9013442ec52d5325a314998a344c9d8b92ce9b82552b2964f44787f15f4d41fd5315f4c4ac9671352ce28d130d10b5212324589232a618654c4e8b5246324254b14ac4e484ab2252af8a4956212528a7a6a5d85b49c98d2ca554a09472025d8b10ca898f54bc27a9594724654c4f5351361769895913544cb3ac64ec30e0deb78b789d12630c5093e21c27a5648c8995b0fe2aceb1dc1825d93912b274789371354cc3ac918ce1d63c84e90a12f2ec5587525c4e47f2fe1471863249c8892461fc998ab4bc2a65d97126659ca59392fe898a3abe1767a8792122e49d915345570b11a212a2c4558a70d64f52b13e2124d9591092941ea6890922a57c5292920248d3113155c2564a88f162998790849392cea39232ae3149990144c3253b17228c8b)))))))))))
(br 145
(br 123
(br 99
(k 9 31 0x13e47c689d60ef2769c8504b7324b79572625643987f0de2765493f0bb33c4c8c50ef0fa154ab16a8989c84ecab9922a4a68cf0a94c43bcb716a8985a8b61e5610c915629c5aaa227a56454d570fa59c9f8c9147454a892b3041522ad1314530458d590832d4538bb15d554958d20a93acb08bb4a42a42dcbb4b4554af850a624b467a36142504a50b19824b49a87d2aa3445d83d9928384a9323e9312ba54c264890aa17c3489d0f2324478b71a24dc4c4c147c5a82653911e22c9a93d29423e3eb062724f48a9350ab574225832845945955d26c344cf44caf9511312b24fd5725246d0113707f2244fc2dcc12726b4c2a762ba4f89daca1129485a8f227e4e4a88558a516a514a3aae4c820d410831415855716e2046098513e2ba94952106bd82ad3928a294b1aa62760ee4793f1561fc4f9533244e459d3b13429c5aa021165749d94720227d311391462dcd117630254ca193b15528e6794513228ea084fb3e1529f8538a913a26c348a529a5e4aa8548a29c89ca62968b789d80464fa760f6759a70aa18439ade1f45b15267cb99570d21bc5d88095627e1514fc649012625585f09e1d45d89b1dc4fcb2a521454b5af4ac54428c4a8570f667c544ab4e4a98830aa0e6a2840a5a1a298898af61a22ecaa9011920e622539106ae85583994669c2055513a2ecab95325a1a2a2854906958448952a22944e49915d51454481145344132c48d1101535311ab2f620cab9930b62d42247315c7d03b8ae6144c85311e2041d47b1a22d416c9f09f4ac2ed7b07b1344e56714a7583085294625a448c51820f4478a90fe0fa558832dc404a997b0f64ac4053926e182a28a2a7e3446947d09)
(br 103
(k 8 24 0x1164c56328619c5945ad09574979572ec5748f0b92dc2a53d1394fc3669fa2a212a88a513213e262548bb2865748a89914a5a82a4b92ac2ac899372ae534a191528a4f4408952a2628688899762ac3f88b2aa4c4a88b514a244b113b28e9482953f12a8082265d931344ab88b1565545a825513404529512529a82ed35252214cd98d28e07f59c5488f1262aca289514a26c94a5a4f4b195341c1a2549310ee1c43e8810ea5144188b14a504588b52a24a4ef1631352ec9496528e4051b)
(br 159
(k 5 13 0x2121dca289f4247799247c5892d1825445a8c2a524f49a895)
(br 93
(k 8 25 0x9492728a047c91282ca92a0e61d4608931ea3a89d15d41c9c9612a263c628ab60c3042caca20e4093e69c13e4bc632a42a28f89f1413d52942447957028a4991f27ceb4541ea83927534af81dd310a94a51b0c9272898ae8574954ac9495f11e1bcac9650a0a124f4529152724f92740441c9c8631530f55749892f25a4aca88ae9391d509107262b990105f0ae8a88984254d17c2624e4a8aba4055f10928a575070891d44d897aa6428bf9452d6634aa93920e4b49e91520254c95a3e14606f59d6f23667c8a93515d47c58d070da22c254a29672c2544c297b1132a29884f27a55c4e50120e46c8a9351271393d49157c47c83a5e1d644c8a91f13ea98ee1ea226af86320e09f17c2547d13959c254412a61550907d22c378378b13664048a9072fe27a8985511641827d6f26c4b4989552b64049e94126a55c8d95f4bcb706d093a9a41d0923cd1)
(k 9 28 0xa08ef14255cae87f22a46c9d92d1154a43bd1f2a22d44f53118a304848950a304ea1298898ac21e48f86494245489830869404324518611063d47d2a226a294899312c40a33d52b23649c8a8792a244c588da13e2a4809312a22848a90a212154c10851525a82246094d162958c90325094ac7d18a2845587f11e67caf91b3ac4549885498241ca697225607593eb79312a228c308850de5fc978754248a88aa021124a90209f3249892b22a46c84916146254479311422c49e91b4bc5495113e234968c12622c4ac9722ce9385c89dace68d13049abe27a7aaf650457c8b05451f21228a7a92d2b24f4a09462345088f1541465c87b1622144a84f25622c47a9a0a94c46908b54c4e53504489f2e45890119214649c9509f20c2788a90a1465095314d22c478fa2125a85a8ea6882543acab4e4af91511f4c49d89c93a2d42e4c10b9544969290eb46c529de5b84f84f8f222a5a86f0d13d44089d8da1d44592d1092144788a9de08b1de1e49e95125a28458a5646ceb11520e1bc968f50ea23c9888530a4f4808b52369488494149c3ac508d109f4ed351354e43d4428a112b1d49493b28c2de848752742d4ab0c12a4628770ef1fc9b16305488b2ae50455875424504591095fc2a46f1de314a688f0fe4ccaf91b0ef20c22a13caf94d1424f49398222c5487f27c295350f51634249d8b924e56507040a1222d012dca7)))))
(br 119
(k 9 27 0x133564a792913a4f486941050cd10f28a9354ac27d0d1064e4a191f26e4f52918a272619d62522c4a08eb4fc638618ee22a608ba90d49c3ac5c8b3a725444a8c325e4282a5472c65d4aa92f24e96894867a5a8d85096129413d4a4eb10a6484189f28a56c979591864f42ad1f25a294959393c4266968a925e564679290a351c9593923e9885b820cab115274338912b25fc4f8b711523eb1847cc73125b4b095f2fe564ae88b24e2dd310b72c4d12aa2cc2844c95925a274c118a262244b09151825c89c93f0b6a3e6387324e314c901d4c53ac529271322d4618b28a5274588a12620eb51c9c8670e68f8b291f29a264478a311f1cc5096126219c505151862944d98e27a2c44b4c5126598913c42dc8f8b533d131291294fc968a39d62e4a68cf0eb166999352ea5145a899a62244aa831d475444c475ac63444e8f12564e44c51f27a9d8938c70938812742244e95653c9d84e9325653d0629d65490d26a1e220c3f89313e28c628b50ab0c73446289d13e9c9351528f83ad394541569c99227247c8a966186a093305a9371821bcbf90d22a344b18b3256558772c42446399e09f16d51cf12564f48694a0a94e44f8b324e4ac6490d1824d419ccf2e503)
(br 103
(br 99
(k 8 24 0x4043c42948489f10a26c86a0241d592c22344488098a1365b89d1e44f4788bb272549410564c32024247916e2ac549a24c45598650c4e95d28222c9c91b27a086819832ce1e45643c9024fc8394525a224564f10f12729d88189d27a1cc4288313e41c3393727e22cc191b0f2224a78b71524c4d125412d504d11431414b53f12d55421268a8e09c94d29e54ca3b4e2dcd113e1c4aa88311e8f89d94711e50cb7a621a24549f941286136428d09769b88f820c9928e50c5b93711e9c8890f226c618430aa2f2ae9310aea3e408132b1a3ec0861aea0c32650940513)
(k 9 29 0x619a22e48497510650454c186819a24d4528b94bc1524fc8f9512aa9d8751ea5884fd0914a22c3c8b124447c548a50fe46c950b926a98901091051d412024e4a8967196564b112f0f259cc312614a628255392ae598b0a8a20e54a0626c30d1526246cf10a093e13e40d3b2628689c9152021d42a54144c0c326a4e4c31dd0322614a3393716e29d01139276e88295016c4265a1089868a7229d3f3121ac34ac2186c094d25a4cc548344968f260cba9810d612289a121a2a888093d4a42cc9794f3c44251b1070f11dc9b8a716e544558d10fe46cb1059a5e9888d91328e1cc4548491b19c539071161ac819725a82a28f94f40c5a88b28a4549b8272788910ae4bd032948d8ab96226c8989f0528b25990d09c8915648988b2361a5310b11964b43391f2265149e96727240ca90f54a44bc899722264048d91f0d23d48a96e28a4e4cf8812aa584a88c321a1129e8b70b92a42c49b22a46c8992951c0592545b8a532226c4e9611225e4949ea30c978a92a24345ca0e1524dc4bca094f26e8695f26641c2e9511162450908f90d2ce4b50910912f4e4c31122dc598849360b29e84f54729e41c4f95726e2dc5989b2c24d4989093d41568396209b29e8490322a4f4a9081a5e4248688f8674c48a97213a53c9b94120247c2ac9b96758c20c4c50951c274968da25e0da23eb3b9a27c9a8b74e513344bb))
(br 99
(br 137
(k 9 25 0x3c42de318ae96e2ac2849f1572ed0128a0a1594c511532c53c2ad5d4f43253b04ea72196788a50d12843c8a90a130459cac94f32423d3121a42458c534aeade2828a90d2120a129a61aae8088aa762b25049c909315471014d49684f94f0f22a4a28c909f4e4ad83cade424988404a14f44c50d29a139284c510110153d3508093d28ea789f18a23c9d0f11564245294d15265862a5a2124c49a8cb0fe23c55cc92025da4e16a404156808b51014e44a8d12146556f28a4d42ad3d0a318c2154d13d2ae348a390131451c264378c10952acaba0229a7894f0753442da80a7a584a10ab12a4d4a68a50d2142808c50fe3049d04e89f0de2544788b28aa387f0893149e9791523accb13d4b45bca38f14ec32c5493b28e84a7e044a721fc4e84b4f127a54c9a9765588f1392d4598224f113a1c4630c51765285d902176344b7078ac64e5311311764e44e93b2a4574b393f25a454c113922a618a9aaa1154fc2cc61c28c39a7e2944e9562ce5b8c4af69c8a6aba55c4d4a697518253ca99862a65753115d65420d834042ec619151d62a4528712a65544093d1826485b8b33264c95716e27c4a88f0cb2250109e5ec5d8a90d1574a987129e4b42a4a29820a9564813022de5745d8a99822a5312762ce53cbd92d0ab20d834251f)
(br 81
(k 8 27 0x2824d88f0e62acaf87513e29c4a48a94d27a56c5386f2aa2ec23c3d9820c14049d94d156315032be18a4f8cb25a9389395214126d450808a096e1bc3e8ab49cad8a72f260cafa3622a40c9faa214a9c8a689927251c5d93b34453cc929a8093525656c5d9610f22ac9d89f0de514968b3aa257c24e9ea7213257c689351824ec96ab20bb59d290c91592648aa1a2722753f1292023244794e6189380ea80a8e26ca28a725261852a6e58c428cb27678865850a02988b1880a0645451459d634e4968c115d4a42653118a2249d8a91e28f89684a5671829f860a4e0be3089493a20468931062a8eba979147544ad84a54f2ec5653705b60c564c18a709559ccb12740430c30c2ecd12522b63994f59c3453b0893044092d08129453d4516714a9597513b2ea9884e55918230d3f47d09)
(k 9 26 0xf1454284d11413242ed071591a45393f0c947cbc8789861a2455390c94a4324a512927e8d84288194a4a49f88140426c0c356452a06284a68c929e584bc9512524fc86a020fe25a44a12202434848a925662880939274294848c513a4ad0709918a3249e8d10d12cc5b8a91823ac404f11422751f089212081a4e9aa02ba8f211f27c448b5132304688fa4c447c4d92d139135264c3212514404d115230478a3e49ca0878a0e4f451c9f9412b64c49e9a916e4d4a8a5a0c127e8492726a4c52909e94747cad94f1e24c4aa9354ec262809511528688390aac8424a91e2658a105d8c347c8393729e49c6285d9361863c4a50f224e264b30bb2a42953b1412024e850982818a08690619429493146c23e788ce47ca1937256574188891e222c4e8a0a3630449d0d0a1544bc82653521a9889e8f24fd0109d2a43c4eb0f141c0a74349daae314a08549414aca28a0aa60b1ade23ca794d302a391f4b4534808d22ec65a12ba82650124e2846086f13e50ca09471124dc5294f2524fc3044a52746c8388fa762a427c4d9e217627a7896f13653c4587d14a29c3f8c11862dc4f9353ac4049d92743447ceb1866094120e26ca782d93e23ea885116e0ca53c838fe28228e4c8c21361dc9d09f2242ea8094a16616c4589f1c40fcbb0891e45349d9472041cc5289b2a41d49488f9323484a5410fa2cccb0bb3450959c95)))
(br 91
(k 9 25 0x1574046293d0f2214478f10fe2d418a519452725449e9574bc598689964dc458a90c154c4353311527409f4a4648811a224cc309f2a4ab9391064cd3515518a1d4bd96f28e4cc5650d25e58c60a0e4ac12a519091a23d45c8b10d1304788b522610ca98a92f619caba3e26cb194f4249b8ae9393d49a8b114f25e96894a4e32c989131654044b5532ae2a626d1b22a2c64c41a50913553ccf87f2ae44c8a93347c27c2724fa2641ca88518954248d8a79822ac7d127051204254c130c1ea949392624048a91b2a64248b1272662a4bc91328e4549a95119255c4243aa622ae4c53725212f4244bd4141c404c310132d0d11309985aaca97884b3a4f456d1316222c931132ac8a8a90ae926348938a32a2304988c311e2c44a8ab6048d84354d06f44c5595f152ab8d0895a622be9c93522a3c4998b127a8f855889936968548b132c25e4b50941c4ac9693924e2b6838b126246cf5344bb093929434b38f11721e443453d3719c849552c64e4648a7a561529e85650d27c4d49c87521289862a5e46ceb)
(br 131
(k 8 25 0x5fc558c329a1f4529352ec628b540c5392b11249c9d8992a21124d49682f27a8c32ecf112d53460d67142182548990c929c6293b0624bb40c5496f4ad411720a7962999452a22ba5152b0bb49c3ca521e2a9840c26694afe51cb795713d58cf51421765293b18655413e9a9922d4a899625219658a1a14d05bd414352f2be4a4504aeace29e57c4791f58c12a4f8fe2deac97612a9388b2ae1e42ce4a99654d090938f51061dc2889d0ea2a463c4249f1e250493a5e5d8791160912ec5499609f1725d962176ab86f093976819a22123c51b)
(k 9 28 0x6492d0d11e21cc13554567051a72818a9182254eb14a0bb4e49a94f2765d4bb8c144c574bb92d32e4e53114e1a2809291312ce8484b4559391324ec94a122728a8454bb2c48199f3069589a9012069989baa655c17681901212644899530fe1d64a49890126640d3533e60cab91e8f8224b1176554b390912928c808c943419c538c11e24ec4989d2a255c459032c25049490d28646c998c526e2553f11f2120ab4fc4cc4e9911094fc910ae29c29c7f0b12cc53ca51160b117629d1f3ac1132628f8ce22ca89332523ad350ee4f858aa6146868344338830f615c3787f11e284528f11562c4599352522a51f21a4a875a06112348f532c13e4e4688a929a4ec598c194d2761cc9aa261a444cc914a2ee98a3e5048089925246d3d089a6e424688991422149994512a09c548c116a2e4398770ce3c8324a72ea504788d115b13e1dd2b27cc1166274d09312ea2ec4c52712723cc09412b64a95316334459c79424a784344e92b16623cbd89f29ca7a0212a4b51b09ca8e8199f13f17747d3d03b946204488eb1e22145d89d13e3386889f8ee8985d8c155cc313508486192b4e49f11e4dc2ecd127a4d43c4a3a2615128e5549e8a929e564a993529a5d8b11775bc28e6891e98881931192304a78a728e80853a660a3a7259c5393e61cb78c1262424478fe0bb4248990315215cb30c355d1f1314352f)))))))
(br 151
(br 134
(br 105
(k 8 30 0x588878a9aba588c50614c52b2969da5240cab830a5a4d44ec5c892162cc898af225a285692aa1de09b13e3c9910c21d45a96229cdc858a569d9a93625652926240d390b91393bc910b92043285c90322417298b4216b4a45c95716e2048187d122554c113110e2dc3a88918a5951313b272564898c15044c54920e1262e42dcbb18a33cc312b1222344797f0e21e44094d2764e429d0f10e2564288384892a1ee5249f2ec1267b94618a10253986122204b50878bb304b706094e4c4a48750f22144693910e2d45286192a348969660815c45c4bb2564c4bc9492522cc9c9721761724090f33d09)
(br 93
(br 129
(k 4 8 0xa7a728990f404a08c913630493907)
(br 150
(k 8 24 0x4d8948852e26a4b929e16221c4b9432a6524d48852b22245c94f362684b894a12935cc10cf44c61881097186214155411593dc8790724e688750c313335c4f8a52b252c5399124e0be7b85299e2444a47b8b98c649ca98b319ec18a983b8be558608952525b8268c12b2244810c143c0ee21cc50b5a522dc378ab304338cf136204598b52ca135710b8a8e0a55c48129653ca493910a5c8269652ce64421d592a60e4329711864e452cac922214d10c341c899a926628cb98ab11e53c4d8890504956544d97109621c378ab1c4911260ee6284d0912142c84a8c24dc599651d509)
(k 9 30 0x8d8988c32122ae30c51939404b711323c4f8988619829488492e2e630c5289716234489aca0b7a9a3dc3a9752f652cab97110e22452a920b2224468a511e5b95927249c558710c12a4899ae109112a98712b24e458883226678a496624e53828e2451b16627c94a121527b95330e30c93aa644c5a9290aa3dcc296d11a52c248712665e4488c512a8089494156421d571415540094a5224504489028da026445a8c324ea6894a722825f4268a91095e4949130c21c5311312e446c679a2428525291122e4c193728e50c9994b2aa5349a9591622446894141c262226acaae4e45c8c924e3044f8c32524250f0152848810fa644879872ae5545caca4e49490a16698a5621256c4890f20e4cc9b83aa865d4b68296b68a7ad221cab90710a4dd6512935cc88951222c498a9a1653251314d56421cb29a214b29a50c9ba522cc9898318627c83a5655415232621c8d8b4a9e50cae95b424abaca2c4688b312207d2dc424cf44c5b4752625654111b2629a898a7211210f304575312e2949352720612e4b1166256ba87b9921d46884492b4042e51b10f2ea27ca993944c162989332265284a9391926184a8b5192294488d70c143c46c8797221e4cc5b9520ae254548a51dc5ecac8a95d4504388b912e628b28548adaba43d8f29a345070972cd095cc2522e45989f304649692ea294809390772e62cd091091d44895952493)))
(br 107
(k 9 28 0x498ab1221043294f1733bc4248114e2543b8892824044d81dcf710a2dc0ee488a49654244ec61314295330c3204424489722769889d8931ee2e45b8794a430c9389398a43c1dcb70c316c8d8cc8c5215010b90a730c44a5a5189693133cab861814c7b8eeb98cf0721342d89b30641c30d3b21e44c998692560b720d57010aa489b0e693a024f8a70990f21843893314e1a5291392e41dd2d1de5a83b8649ee7b94929e56ca597932a57c9d89f8f732a594714b29952969d89709259d29306093315332ae2144cd1307710a8d89594e16d41141266408b913b129276214934c44e44a4b90b659c24cc951c1dc49829a62678a487725a4cc408cf2d42143295912a2949d9122624ccb72a427c9d84042dd291729d84898a18a9682793213e4688128c1dc1dcc526c3082d94e106348998879063784185ba66ab84b47714e398315411652da5dc4acb92fe9492d12951c41d3312d5e429c51ab6282be84cca92ee5b84da6e282ab9550a74045054f1291ee5b4be97536a40531044a524c4ba85cae2554a6848992282dc9014ec504988998450aa1f45194f1025f45b901296b684494e244aba92282899260930d61c45a8774a41dc4990f4048d92d30cc1)
(br 103
(k 8 21 0x1724b424c49a1e988730e226c51cb292d5fc5e535292634685392a4342989021663dc9fa820a926c5989d9061a289962159132524a69a12829caaa2524e44ed2d29e1d49895508343d7109340446c55c4f884a8e684348f723643ca9172204c5186948b31024d4548b98b34c4264830878b35ccb920e2d2a79330833442e6499551124d51b1572764e4ab03fae64044388f1061cc59a261661729f91b30c2769891b1066148394f21229c4493310f0eaabb3a25222499a9209f26668841a72968899625a80794055913f4d4b296f266574408572365c4969410ce898b929a52503)
(k 9 28 0xb1177504ab9912e22142e49726217260854828c498c94a425cd11790a324c790da2944e45b2c4b4885142204b916d1fcab85ca922921a221c9740429e5c9522024ac8791b304112a08b295234480869016c930d294982564594ae8812b287844a9a152ab84ed4f4b4a4a120328c627ca30d22f6428a907213d273dc0975cc284a34a4439010b14e45cd0f0b946c52cbd99d2f25a48daa625654854aae28ea48ef09f49c59a622728996e09492b2dca914240c9f91b2665544c86124e1d43dcc90e22563bc999030e64b4c11621de6291313e34480956020c5b4ec968519422cc3b96e1ee4f87f0939ee4cc1f8752824242b8691325644f90a0a0a121469895b18a51c808a12924b4b70f75648d86124c2dcab2861cc5289729c049a12688a11622a4ae8892b24cc9385089f4a49a8772aa152425491094b4b70e61ee558b92264e4b5122026ca74a4a795526a53498a4e4ac488142608652121822da028788084b98218228c3b8870ea204b710966421e60ade1cc930a706543d47050ae61a4ae94f0ee4ed750614a70a62450f4fc21253a362524285cc80a1e46cc3967136244938a71fc07f2ea938b9992424598690b526c4993940409914680a4e4e4a70608932dc5187310a2449f27ea4843d294b41424eca4a4e4b4b9ab630a182b9a061852624eca73bc0a149ca710a504214b725a18c3246d20627c5c8ef314304d1025d2924e6090341cc3)))))
(br 135
(br 129
(k 7 23 0x678598f14f4349865a4ac93326a0ca051ab261a7a4acb48690ee344629472ce5188f09d2cc33cc52a21dc6893727e9c88340444861816640a7a2e69a89eae2122c292b4045d5271122f2508d12665a84189d9e2588999722a40b14d5010a396f2661268088144c4b858a6a5dc8389ea4e4e9511725d8274c302e5513449397624ca693314a28462a5a0ac8bb1262047884a9329e89d20e5e45c9866081769c8a11525445993e648d3)
(br 104
(k 8 29 0x9521cf711e17c8311a2149397328644c7885890128c5a89f2662445984d53d2743b851487186564a9851aee1a42f93310262c21cc316e8495522610e2c55124e968f120213a22696a7a1712264f4a89270d2968ee28a49c4291355c24e4249590aaf85652d22657c31a6a13e3a83ba625d85990126408e254618a916a146419132dc9689912231e9e85f11e4cc3dcad87527a4cc448f1192264488b554c3dc2b93311221c588b51522449f13a2565987727e9d84384d4b32744c45892e2344a87a8b513e174d096b2e64d4468692e44244244ea5a2262ccb911a2549897630621259aae2ee44caa9432724f49893b1ea2544c92203893a5d98616a7885c8f52dc21c5d8911134b4a933c10e5b8971121fc548f112249c5a9132662cca1)
(br 149
(k 9 26 0x539468088093a25c1f9090d221c6987130c488a50891464f46098a16c21c52cc12ba1cc4c8c526a7b89494e5344b8c3304be95d1224e45b87318a4d4438a50d26b8519e22c42dc2f8a510e5d85c817d0120e3045393713b3dc698b1137176404910c31392ecb924c438608b51a62dc2d8891622e49b8c90a73dca127c0934f5312722dc25498a127a81764fa122d42ba32443a125b864986284ab8499e235c324f517242828c5b89d1621bc2588712225c4f92a3245a85daca176418424bb28a35c850952841e26ba7629c7a8ee09898263c9c95718a0995bc24c9f40464986214528a30c31cc2ec871622ae5c84b8b60b94a4d30949535bc2f8730c521c5a93d30627c6490112e24d3b0a51dc30cf52cc10ea59571294ec18a594388c114e63d292ae146324f726a12628a94a720e24c45b8c7982244ab8f5424d706092618aa296727e554af8b11bc4f852c4f545192b98492ce4dc9a9391625544888714e2e4ab9760b7172424304bb10a949570934e44f8b11ea5549aaa60b94c5430a70772ec4f8a33c42625d8f51723c4831312cca9)
(k 9 32 0x25c5493b1724a42a43c44f427d291825549c9312a493146102648b913d1824ecc31622622628097d09e90922630ccf15159444d0111ecb8b9182324c78a312e59a7e1312124e4588b924c33c853dc2762b26790124c5a878902324518b122413d594931925aca19470fa44c488a51024c4ab8b90972cca113d276424588a31121dc7b8519ae4a8b393d41c18683891266564a38849ee0d74fcc114612e3b889272684408b12a227e424cf4b40989e250c9c9132121e2419523245c8329862c4262548b1192284b34fc83aba28a25a9e9766a425c2ba9e8b9186204cf0c12cc30c9d082988528ee27a3c8c925a2629c852a022622cd0909d2c433d130f11824aa7e28c4a484877061a7a59ace2242b92720e0cf4a4838c9266514b394327a5f452849a7255440849a623c45a9ae31e304b59472ae594a695b27a2d4648a712a1bc628b1202514f71092ed7304e9094fc0539862cc3794d0d29fa7a6e4d48792a23248492d304ae9331122e4588588989662e4cf3d433c30d3d2dc2cc9885397220483889122304d30a10acae65e44c91324cb28b327213a13a55cb31592ec2caac9311324f49995124e4f8aa8bb1ae2ccaba722ae34a021e235c9c8c31467a85889116a1265d93328a49cbc8b314244c9c95234c1ea678b99665c8938a313a4e46b9924b535))))
(br 141
(br 129
(k 6 20 0x6189d10144ccf0bb1f4628831662845a8a917228a44c3a88726e59c508b51062cd2d14626c698c11ea4d4938c9)
(br 119
(k 9 35 0x2d45c8ab894854cd347c519773566749e8d131e2a47ba6260cc584991f2ea292b594b26a4dc6889b2ee4f4419572825ba560934a5651625ba925d4489712965c8433361d4418c516a3042b8f11a25043f95b26655c9ea9e172544cf2e60498609ee274b73564d448a56504ce87f1a255c4ad1f0c1314538730eb3461fc4e8850a6674628a73665197326609329e52c4e8912ca9596726e55cc19792a220c9993527a504d319ea285c860a924cca591f1e25ccab88318a2d4538ab19ec68a2869a5653cb3965252bf85ca2611f4f45dc6995713a56c5c53d1a253c1d654b52106b4a625043c57313d59426c5c85c9d6504c69792ca4cc629852e6a4aaa0588c1122759412e6559131726492703ac93324899511724d4509312cc2e47592714a29c598b72d2504948831829685485b95724e14c4193a09a1a4a70789a32dcbe88114a508991222523983192e09e5585390a15219c3c4a32662642844a9821ccbe8811226285b8f15444a4f70a1266504899572a21f4488853245a84b829ca1182264a32e42d53509b2522dc9ea621312ac5ad2933cd7)
(br 104
(k 8 29 0x12b1514c4f71825149a9725b89a9921d4448618fe504999011e22e2548b52264244e89115601dc23072a48a789e574a88c926e44c51d2b424ab93d0a498261830d491e24049991309e55c3ea3e4d4488b909b034a922a424cb92be54cf70fe30c559094c444ca2a5a5d899013a5a9514c40ba5aa124b49e8a8a8a498549361725b94109144c58884a0230c5c4898631e22268095726a1362a63ba620d26194125a4cc5c9766782c4bb2aa2e4958c91061bc518c312e5981522884acbb95f1427b8a318cb70b22923a8a89623c4848b31324cc4e8911561ee649ea1ea30c789092022443a8991562028989d166938eb)
(br 89
(k 8 25 0x1451ea28cb70c9304b98d312b47cbfa521dc54cbb26e20cab9132aa0b24e88315656c6796e47c3a87f2ee5fc9b8bb0b121c4ca620a92dc3a9491565344c87f0bb21c418c94241ea9490910a5141e8b90c320c558a925c96836ec98d34ac30d9734e32ebb8b12e655c5d92d504274608970975145a94b0e6296439372ce2ecbb913404554848651ea07334c6193d1625042dc871269588099e1766494e09b404758bb2aa938aa8aa96b13a2a4cf4fc1314aca719e44c999652923ac9387725a3d535)
(k 9 28 0x1312dc7a835d2b5244c85b98a214848530e64cc4c4932260f54acab24e292314f11221fc678848a8a02304488b111f2ae1cd31131252304489ee23e428a7898a02214b68aea1259c60a921fc16eb994e2626793324e44c969760f118255cb70e644c4192d1564cc3f91f3ac4253f0a717551c0952eccf5c4aa92b1621629a810e8f8a33525ccbc8a72c4a49ee4f4968a10538ae9ee33c9e99b4c453ca10e259c58a5227a4c4f50831765149e87325a5044d9821ee524c913144c31e44c525672ed27043895851906949332dcbb92d2aa2ac9a8732825145389b1221228492725c1369a94f10a4b4509a32f659c4b97128e3d49392b3c427a08928d5f192184518f124d290fe0c64e87a96255c9a8ab2dc3991326626c304831223149391f3ac2ac244934fc1763044497918a16e7a9e25049f8850a13245c895a120de2247a8c914a2dca386b08329c5d8cf4a44f53325a08308133c4398a2ce63c419761425c8418de106608ab96d09718a848811313c4264c116d1727b8f554c2aca99920bb112274a795754cb70f510a0fc4c8cf1425382dc6294210e3b92d078a527a94f27a112b98948d618a514449092ac2143b97651894941316514679091ea99a9218a4251335ca90930949263d44b92d0d2214a08a50c12844acbb2aa5b87f1322446791318a1d67889b27e6980b21e452480a521a42e96e182848ab0bb21c1f84e922214182a49ae1c4424f512927a3ac438852024c9354ac3f92d24e33cc3)))))
(br 137
(br 119
(k 8 22 0x9f4c4589390ca53ceb1364cc3789325a0a94cc9d91f14251455d3111f4b44196e1823c4d3060a3e5985b89f1264e5410449d62c4d1016a988ab4f4598a516e4e8a12b2504c30698651822e62dcb114a2844489c9561a63484e8c10a334c50ad21272aca93c45998a2624cd3508189f2d45b881962678509330bea8e58898b4219e6899529a2629f9750932069a86993b2662ccbc8b70ceac833aca19e96855ceb1a62cc5ba3e23e4c55513927c14cd71825c81e5392ea224c38d11864d48f89d1822dcc9)
(k 9 27 0x4e410a5d4d110e2a428967326126c384cd4d30e23c3b95527254c6287527a968c52122ceaf8bdae24cca389996e2dea983329c93a4c42e5754d49f04fa6e51cc3b5e0fa24434539212324752da26e2dcd38932da54a3e5d80753457b2dc9894711e2744885b09e5bc83030d0303e1fc9982b33e61d1f2ac2ec9c9691422643c8c9212304c38a92824ccb3051cf1276264598c31724251f34c9f840d3d09a96a51c4a89f4b553274558b507a56cb78ad881ace9f9a21222d4b926e1a25ba721034e42ed2d2ea25a9f9353321956916509362c598a518a684a91031762cc2a95d3429985482d64e8872de2a4bd93b0674cc1e8b74e4d10ca5dd710c31764ec51c5493d2028189689d2ba3d45289b1624fd7b0d10d140d7718a0ba9a25d96e4dd410bb28a2f64fd734c440c9b94134c27c598b29761362e65dc4b56716e5d8a2aba16a9f9373442dd3115d2e254c9c95b1565b4bb94d14a51c5ba3e34c274f52824ed0933c34c10eb38bb33c509091e230433d5313523c998c91cc10e499350d14b4b58631563d44b45b82dc6193e9c90926218cc397b47c2c4751424ec5993f0b734ca3099901344648b513a2a447955272ab8344b38ab27216747d2d2d24c49a93e54cab80bb59c3f93947caf99f2de40ca993e4f4b30c9504628d327e7584e831480a7e2d45b9311825745c9090ee4b4788a10f113b404759394cc9f0ce55c26aa08998a34245a4f10d62e45a93116e5489aaa633c5d9ae067314809311723049989a9422dc588bb096976688b30a15742ad571ea40d27))
(br 143
(br 129
(k 8 26 0x55a5a5cc9596f2a657ca28c12ba5549b9572da2b22c53909f14928a3442255915113a4acb10f13045496d29a5d8c517213e6494b2ae0ab51d393ac1729c96609f09f514649572ec5089911e135524ab27a529010a5aa2294648bb147275010eb144204b90b51c48393e20e5096f0ac932ba84053523c969670bb3446093d2ae618788a9162324689ea29e5dc439490b51622552d08619c4c8571525b4a6896a8a1c45285c8f25d44e43ca021767893d0731227a84e4b897d0f2224408993445984c9625b49a8a9274cf0524bc9510e623c4ca8a788b31622d49e8c31826981924489d27a2a24d4f13ac4e4958752ae5d42ee2e4913ac2753d12e2925a8b11e26886715205ca726899e192b68588c33042e4d3166294ef)
(br 119
(k 0 0 0x0)
(br 128
(k 8 23 0x25613e2de09f4a427d0925d2b36e69c4784b9a255c3447f52c679865ec55859a566cc9f1121fc21cd109f19c9b88f1262964b895ae2186b3865d4b5ccad825ca5a1253d530a72e6256c993711e344a9891156bd8244a99733325c4b6967424cf0b355cbb053986294338c90f2264508b51562c459a6a12b2125d82acbb3442ae5449c8a110a2ac30cafb1616c528674ad6f0d133c5993b2dc4e4294bb0608fa21c489311320da948a50bb20c4c4b50c131439a122729a824ca69710d2304398c53062644185d92a849a3276285490bb29c2840e695976559ee14e1a22dcab93504914e59cab95f244bb2da4ed33)
(br 132
(br 104
(k 9 25 0x1f4392965b881342534488c12b212b2dc328690e21f4a887516a2457112a51c4e8c32724c4bc93325a57cac94d2a27b97f2e25ed832564dc3f88729e5449f16a1dc3284f2ce274a389109516e1dc47a96518a296711e4cc4e8a91221d4c91562cc1f4a98b394d2de51ca593e2ac64d070f767c24cbd8635dc24c5c4cc93e544a695f4cc5ec7b8d228e4cca99670d6274cf04b9ee2a4ae9670d62543f88f26612e174b39472d61dc7b89515919ea98c581ba663186b27c25c2f95608f53ca324419c25ace8548c67b98720e59c3f90e13e1dc27cba90e5985245195f13aa584f2b65cc8398629a0965595f07a33cb715d2a65acb38893225944c5512be2a65f44ba923269c8a5986326838b34acbb04b8b38ae12e5d93105e0ec2386b1562e260c95a0e4f88f0ee4dcab8318b321c66c959ee51c5345195f2fa59411c839722ac10a4a90e2cc27c7711e13e9695730c3265d8a913a23cab99205193e5d93311e60c3dcb38b536e4ec5492e2244ccb315651c9b9574e4eb)
(k 9 28 0x18621c3c82a4c112e2d452b0a17b13a4093e09462ae24b4ab95d0b8952988c29322e2488a991209d2ed0702e57127d511861763a82a65d93309a274b28b32a42cc4b8813045b8d318654498afe13333c4cca89763dc6994d18659432a72a48aba8e1821c4409511863dc3049f254b98c909710e32654ca5952094a62548549021d46989d18a1f444894aa22629c8c98ee324b70498d3304ca9652fa51c528b90ee3145a89713a3245d88715620ca702593b1922945594b09e21ca72cc2ec69829c9525c5a97d2ca2dcc30a916630ceb14b09720451430c9d31a314514f71521a65dae23423155d0698f75159914b28e5f45f4a793a2ac9d9451a65ad31147165515952ec619472ba57c2289513a2764393133a12c5399329e2cc3884894f51430c791121765b89905b28e1c47a8b316e698c2992a88c38c3976176a58b71ee66c5146b55164452c30c7129e22475aca34c594ae982182c2a52262186292488f73262dc598955442fa2898353c52c2d6beb46594ae96729eb889d9675153927d2b))
(k 7 23 0x758c32ec564ab12d2dc4ad450ab0b88ab344c312b2e4398a914a1775455d1ea514ac8b714e9a8a7af65cc2a553054a6a13e4892d0eb524d10833042c4c90b9514d79761bc2929a92a1e25296d1ea3dc538b727654d3304882ecf14d4bd861a567595316e3d496a7a09aa665d99e0f15254b0f51863acd3)))))
(k 9 31 0x1ea549ae5542a4c95249a89f9623143c4948635cc4384a4852ec4d4948ee1554f5030a929c4f49a8c920635cad8bb30c314608c326a4a8548bb2dc4cc789033440ea3ac2497d2ce40424cbb14e544ac94729a4e4adaca1ae7a93b2ca9494510e5e4a895928263c419472e604996d504a3a565cca99525345cd311533d49b87a9731766b96e1d62ec688f52b629cc307a8eb2b2534891320931ae7b8731063acac94d304488c31761ae3ac5d9752f2564ad952256c792a4cc4084283493116e16c4395216753435c558a69ee314850ee57c3dc3a8b721c2ac732ec618afa021ee9d85b8b91a27aa92152ab8534aca921ccab9a31d64cc4189318654cb3a5a1ee50c3ac27c28ca0864a6630c5a95913356d9309228eb39bf35c429270b8854a56564a384937e2ac5a9ae7b8619ea9486b8f52ae9887a94724427c30d3b544525010a318659c9d92d2e656c649023453f42412e2ca7584ba82264388792ce9490126e5445a8a32b64b4ab9331015245d93f1a2598448b31ea14e1ea5b8c318a4a90729a4b4d30a39525444fc5d966678ef))))))
(br 154
(br 120
(br 135
(k 9 28 0x2b25d8ac88f8a14a44e93312612a5d9432c21769591b2942dc418f20ba96e448bb28c55d670b532c2ec4c8cb2369e8295311394ec818a1146344658990f23e828c790cb28a4491514e40c3388b30e4cc3f89d49c4ec5a9de09d15925418ccf11b52c9f85390e176a196708b1cca90b53bc3d915455370674f4cc952284a88ef14e25c4889914a5d49f9552864988d8bb2b259d530a90b758c2187349c1dc2a453cef27a9491517746cb388b13b2d448899196518a58a34ac4050318e6b80723289d236678ef10128c204bb27a32cb3039a762d4378b71062848d92b2a625c538ef166264498cf2c41261429c9125643493d0c71e4c089111f5c4a3867a66116549610bb5a433d310b112a4c94b1ae306126a39b933264caf9432c654c999670f65343c8991668d9270a723651cb5983272564679511594cccb3d431c31d8109d0fe29c1acc75cc2753b0a71b42844c99d31e21c33c43a762ec3f9651464f8264a112640827c935642d5570930594f4b385d1672d45396616e2025084394e2ec6905b142688948a11666584c9ea302564b098929a5a42cc9ca5652d0313146cc3)
(br 138
(k 9 24 0x18e13e34c678a71de2dc9b0b332c2b2658d319eb185ba8e23e29c9112b04199e2acb518e28c8f8b70c749c244948b719e65a6205526e488b713a5d8678ef1e43bd290f29594f1662924f8cb1a625cac8b512624e638cf0c713e9d8bb06913a5b91b13d0f23450730c31c61851a4e56457caca020f2488bb0a3055244d151415232c5997109f33c5ba7624eb18638b7404a38bb59c4a434c9392b4ec838ef1765880fc8388b2b66dc6995757c2cc5884f99655d3b0d31765394b23613e4ccef2a630c2a4b709f31ca184a4bb4dc93827cbb26e0ab2d4ef0ef3442929ea0e28a34424cef5a43bc990f211223e549620b54f4c70b14a431c77a96a388f861a922765185a9262629e8a99521a6588a4922186a2a5675819c2448b19e4ec4f4932365485b93a16a5085598e1426193f04496e11a508499862ac678c73bc0d627e46a7a4a42c89e8d219e5387d14228c3d87113a30ccb06b03b8a91acb52522242dc930e22849f05b91b5248393f18e33c4f86398628c28441c8319e30c2d8a360c1a4548c198e9d8548ef2563b84592616a6595921cd7)
(k 9 35 0x133554ba93f2ca56cb48ab525471425f4ad98958c525072aa2c40beb1ab210ea7967171206ae875a7e4cc564274b133c565450b154c2b2758c74ec0f2ac8a127620658889167524564c72949c84f8bb1562c44e9331423bca30f52be5649c88389d2c4b888193251ca9865a762d5510529a65b84f8818b52e64cc9593f2b6558b32aa59c9d96b14e2c45b858955565272620b30439562dca99592d653ca52ba2d41a53110629c13f2aca529e28c7319e6389113926259cbb2a22742be5652732c224b1058a4e9d8d34051f03d45b89914e2d43acb15449f9472ba21c8093907b58cc18b30c728c9e86389513e2a49e8a328e93852a628f8ef4a44d85593335c2a21222ce7a8449292c65899e2ce758a116751c524cb0f52dc51c94a4e8f8a8aa628e5189b27635d2d1592064a4528c730c4ed4b1472a64c47588711f2dc2dcb520612e6885a8b73bc3d4d32561065982868394726228ca9983054a7a5a4a48a511260c59d070a92c44596e52cf51365d8c30bb1862545899e17703192a40cbb0819529e852a7e27e9489933c9b9270b529612a5d867afe29c9988351c1cc2ed0320e3582accb13626452937262378658fe59c33cef0f626e49ca394b0fe54cb708730c2dca335d1b)))
(br 128
(br 137
(br 143
(k 9 25 0x1264c830c23cb5264650ab12650827ca12f223c5299705e21c419152dc658cc9760b98c328e204c4899614558691ee3292219e5883293f06531cc90619562dc5886b0e2324418cb1042644f8bb2b24cc40d392ba15630a204651221b43dc9c93e28e9b8a609916a2dc648ca178b988213ecb8b9a761c5a903e96221cb71762c4c919e2342c49513b1cc388a50bb24425454cb156414a638c31961fc690b718e2c4790951ee2dc638711942c4410519864c84c95915931c5284cafa4ecd395b2d41864c8a13124fcb18670f611e27ccb0c733c30c651592ec2c4c90a310431cd340c332ac96b2054f16624e18634c518af8a799e49c9f2765a8690a12dc244a504a98e2d45b95609f1f44a86914a49c4389311e2acb104faea2746397618627cc916619e0e6598b124e5144689515627434c939862ea5d84c8c316a638619921a421cb70cf295850c73dc2cc43cb512627c2cca30d222a5b8c91622ea5d8a50792444549d09e2c63d8f765c770991a632c2ec7b98909f28cb114227431c19ccf2d45646389d2dc176624872760c43c83096e32cc905dae6624a50418952dc698cf09d2d49986d0b5264274ab0cb3dc33d3b1769c84f8b130e58ca693b0bb24c518a512a409120b716a5ec2793f102514b89532f21c43b88d0e6254f719e28a224a68a31625c4248ab2725d8328a33243485198626427c619391222645993a1562dcae9710d632c409590c328c28c7909d3242a8690e62245d8b531cd1)
(k 9 26 0x1ee2d4528890b616a6b89da1a2be938ab05b94235cc31920f2598d106489d16e939892f204ea76998ab1ee9c85aaba14d2e257cbca1e52cd32621cccb01ae1dd39312564951a25b8d21394344c88713a21a6b86112a344618b326e4981a25a996b2807d27d331a249d0f0d22549c8c31ae5d8a782acc184f2620e5272f25087909d10436883147264b894d1271564fc3b8651a4598bb1392ca2acc309954cc715f1960c957cc30d72ec57d770c707913a5a89b11658c448619762c435ccb60c51d3f2e25345589327654c6993740c27e5645ba7660ccf87f0b553c5d8b316257c34c5a9590c328c688b317524c284b113b13b2dccb0fe1866b8499760c31a6ac84e992afa1e06131c4e8bb1022c49f9595c53f196604989592d62cc619931222ecb18b72be2d49d89326640cab0af8a113d35cc92761f45a8911a64c4b0a6e1121865b85b93b32ca38619921a43989b1223c818eac96a2cc558b126435c4f9451222349c86913a2646484996e0b553c3f93f2be27ca28991226884e54733e28cb895d1021dc4c84c9564c4c495931c24c4f9767b855831c4e8c330657c5589f324a149d1504ecb52ca4c8550911e4a286d1760e6468b710220609f264488590fe26c30e819a6438ab2ce35c9b8499ee2345b8265151021e50d564528950932766884098e224cf))
(br 138
(k 9 34 0x18ec094b27e22c4f93b196438a717668c16e2d4559a2b197326611a598390a130c4ed3903246388b0fa1c44695f166438c349ca8839272ac853c8918e4d8cf0cb1664e45b85d8d318e2aca090e2046789c98609b4ec525272ba5d4cc8fa12752461a9e10ebc84084d986ac84d8c09866489209f30caf861ab24fc21cb308134c9b8cf1ee2c8618bb13a40c53cc72b2349632b650c3f8bb1361dcc395710657c598a72b225c6985d0b19429c9865249f93711227e21e4ea4e0c1986224a32dc1a26193727e488cf13b3dc29248acea281c8a48249772d657c618390e21640fa4e9468184498e13e5096a0b24982489f32c224638639425586906186193e5199210e4f49b87133c2d4638a329c26e638c93dc2062444087d3065c44f8ab2d4678a71961544988d0d214e63a1a1330fa57c9b8a127cb70cf13a31c2dc812ecd712709714e1a62749f19e2842444e89b18e18e2096a1465585a9666193210e1a4a294b26625c6990321a22c6484388799640c5083e92e58c5b8d321a22cb39460fa5993f0b73dc9b851cf726c244cf1e428c28cc719e32c7b8d70cb2ac32c910e21025d8958678c32b21ac992760d3126d39532a24f812afa1742653d1960612642c89114e32c6b85d2845195d2d4564b70498a143c9f9812ae1c4458a48a131c6988d15914e488409ae1ee558bb16e14265a1a07d0ee154872e64f4bc8610da724bd8ab0872343889d0ba59829cc711611e26c3e9270621742c96a132558639ae0ee5d8710c221a5e4910812dc26c939751562dcb986113a5988f9961485087213214e508d2988658a72561b44f89b282274348971592442dcbb0a3a4ea795315957c26cb32725c44c8d319e4c4b1)
(br 135
(k 9 30 0x348990cf09f10258ca194b0e624c679ee24433c1ca6226455cb311f166518c90cb14250c648b313233cc70b72761cca58c91622ccafa5623e8188f89f0c713eaf8cf2eca50d3122958539425d4a88b52e258cc08a5196195670991e4245892f20bc2445310232429ea283e89110232459cc38972ea4a52b14f545832c60b2c084ad455dc6598f0ba89909aa78650fe24c538591962545d49f102a3895a1a132aa8b2a865189595112958cb398128e55ca1955196a588f8b512928c47c8706b1c454d6711f20c5448f11f61457d4506558c1955715f29c5990d14f55455ccb28652d5902844c94629c408972ae544b194360c9590d2a640c59861d1f5653b0b1a52b085089f09d31cac8cb2ea55ca88912069e828d1f05a97331c4f89728447c492b229640895aae12a27c9319623e564698bb1a44acacaa223e48a6206b256324a30ce51c6588f96e2cc9e94b0d2689860712d4498bb19630c4e8a119231cd70638d72dc598ac93b07957c2753906b4a44e43f8ba6184f529091564448771161026b9030a22ccab92a16e07931c9d986a3831c31ca70f23445983c92a6186f1164c8ba85d58927618eb187112ac19591031ac1925189516a4e43ba8e1863986491229428cb30fe29c4590e139102264274c90c1946688a130c4586194e4cc1fcb327c27cb111f04fabe81895051ac24e829c9f32c32d292ed27)
(br 129
(k 7 27 0xac9560ce2449f1164fc4c859aea64d1f1022844889733261c4e8931164fc2849f29449d4f1a613e5a81a62ac4f89716a4c89147c4e8a30a3164b08baa562eaa38690c71465085199261811e2cc5098632c44a3e18614a678a12ea51c9b9612864ac4498e1864884893a22c698f21424d84e9624cc60cd713f4eca593d)
(k 9 33 0x2551f25658cab94a9d9451261dc409371365b95d07752c6889d11f13e5d84ec958b710e5188f2b21fc6895f068a3e28cbb27a2d4a589f2f650cc30c32cc2d53f11f18652c458f727a1dc68957166658142518b707d184398b3aae2723584c93a8f88f96a32c5d93d29622c448b316250c9988727e4dcd30b199306b0f23446488130664ca3a72154cf9532d6b3851d6725c326a2aea2c6398bb0519425d46488157425457d632a665c648a529eac9860a10f2153564b382190e4a98651c44aae0f228d7b47c28ccb1ee4fc9b93d29635cbb89b28663826c6198e19629c7712e4ec3388b13b27e32cd713e13e1464385198618e9f96a1e45883b85a87b2be659ee0a33025093b2dc0aa618d11961e49d8b11ae2dc692ae0b52521dcc30648811426192b14e5184b8952f6ac84395604ad6b13e4394615f59c948b39631815d583163332ac9864fc294b38e6638b10689467ba3e1452b25b86913a16a658991a299852c5384a90e4f49f98e22c4d8b127623e658a313a598324448a51a2714958b12ea8f8aa87babedc9410c355c1ee8f963166d385b99622cc197693861818129cc98a35d4a997b12e27c5993f47c28ca52645a93b0c32dc3888119616e49cf715726c5d83486193232c188a55640c747c539511a6438938a78a79328f9862567b895976295491491814a49da961995644d8992c449cd727a98830cd70b527c8f8b111f2ac4e8518b534c2728f9592ae21c5594f2961e44f92725435c8b26e0770b652ca193326e4a9530ab272564b396b056349570de53c658930b124e16cc18ab1313dc498cb27c6b88b2ec5d43395116a4fc32cf72f21a4d12442c60ee1e44f85990e1ac9916324414e4889916e2ccd30bb2242ecd12768f834c448d11961e45b8b547d4716222c31d3f28614a5153713635c26cf727a52ccf)))))
(br 104
(br 152
(k 9 26 0xf757c9b8ef2b65b8ab23e8d8911d65344388789b12221d2718618e4c85492726e4fc619431664f8c4a7609b16a50c65a3620c638b316e4ec3e8871865a4588f533c1864fccf8ab2a633d1f2765c8b18bb24e584ba8c32d217248ab217252cb488b1ee27458883286a389e85889d93aa595d0c260c938598f716e54848ab62e4d09631760a2b421224fd712d6548c49724eca997d2ba4f42c55947c16a31c5985997230c54c27c912ed1f0b73dc4188f93264ca585b9425a579027cf72a4678b1063a1e16e678ab16630d3b1722ec49c13aa2abe54cae93b27a8f81ecc19ee4f4758911862ec5c8cf13d21e5151f5e5810bb0c30694f49109e922a382cca91042825496215221e31cbf93f1a45585499eb489d0ae65a2617547c5e4f716ea4847cb704a96e57cdca1e0c332e879272d654c778932be2d4bf8ab5a45d4b929251d2b05484d32c4c927162604ab92b14228e9da1a0a31722c51b02650f5d4aa95d47c524f7099434acaa20a90d21f4bb020922658ef18e2dc558b307d26444cc30ab05d95221ed38d25441089916616a3e9c10aa4386589328c2a4244bb1641464c8419521442c86921e0ca6386107d2cc5b8555d42a42ecf70692d4b98a321e146618ad89344c2a4cb5a41d68f93b08f926488bb19e55ca58b50bb1a4128a92e41164f8cf0d231c7b8b70cf1d63bc6388f16e44c4f8930b25a85d2041365a95f2ea58cd69a12f233c5189f186244189813722cc2a8994f42dc5493b29226c9589313e18e5585a92228c2c89916630ca10ab0a3276284c31132cc524bb1962d49d05b8a921eb48ef1462cc558cf13e2d25c99d1320fa4e8a12c515)
(br 156
(k 9 34 0xfa5883e86389d9ee7593f4544548f87913a4887b8cf0fe54ca395b286a588fa8a2e29687584c99e43424d4b25a49cb90bb23e6182aa9da5aac8f512a25a18e9f89305b99618e13c8a93f2ac31cb51722443d82752730c598930f533d1f14722c33cb105a99e1cc9d9bd14661c93a6614718e8f9d609f51c15d270cf266158c325a54cbb07a99e4b49f906276146c586390618e3e89d0410ae6585499e27633d330f523e13cc188b2a633cb2a8a13e758910969062344a89f23e49cbb1327ba2615117633d152ae67ca29872c6274a594327e25433d331ee1dc2c5272b232c7aabe1265b8c912a50ca589f26654d132765344c95f1625449f8cf13a18e558518724b413a898f62d61f49f8c92ca26467a8225c2749129255c0a32b28f9562c4eb0c749c18e8a9272be5245b9572c65449d8eb2b2619553bc23e23e75a2a13e7b8951ea9585c853d2d0b347c5895f13c3b87b8ca16693821d832ec33c5d87224e2b2969222261224f8b109f16e9d86f2a220caf99619e49d570b94ac2be43815cf711654c4b96e1044185197131c324a10519ee25a41952286a38b31964cc2be4e93333c1e49909719e5c88f93349cf505893a28c4cc910de16162c8f90e1ee398bc93b20c2ecb9113264afa2a1520872dc959510a92848a89d3dc4c93319e11f31cb31623bc1528999616e4b86796a11a2d4b90cb2447b09685155f1321fc968f511e2549d27e22aa894620c5b8cf17222a23e4e9762ae51c5da9623e2ed5930d0f)
(br 164
(k 8 22 0x274a5a0e51a3e352a58a99965fcb194f16e11f2eca38eb20e14663a4e0eb27c790913bc52c58d1f2ea61a2a1d60f26192a05b9de2766186920e8a8b51522cc57c8384311650c999532ecb90951632665c4a38c334e8a99e19e3bc33c2cc9d09119e28cb560430cc08831365c4348a118e2dc598aa9e88f93b11f2543485d9721127789b8ef1362cc9327a958498af8a78b1abe1ecb5873126438c72e21221365ba76265150bb54c679ee18659d2d1ea12e2ec4d9370d62245c95328e2be7a93312622a1768f96e12e758519de18e9e85a8549272dcf719e8d88f8b92ea5c45d8c92ca3dd59)
(k 9 42 0x8a8afaa623ca18c727e1dc6196313e2dc27c9e90749c27e83a66236968cf11b4ac15458c911928687585490749c86a9e5641451964e85b915284c48911260aa58959224b8827cf728e25a6394f0c74545b9521221527b9321153dc6597327e6485d8b11664b4458c916e28c2d8a11d69985184399630c9685098e4f4ac89149c22a5b8c311531cef44c0ab10e5d8a114631c9f88993a55527166264ac83dd131669992b18625cf518920e0573dc5d94543ce488d30259cb711e1fc9e8910a32c255cc193d11a41d5f3244ec9729a1763994710624c43d330e49764ec4ead221e678084bca1e9685b99615d325590c964c2c4ab16610e28c398b33065345593b14264c9f89330c0f528d1f1e45a819e96a1e2a69593f2c64ec21cc316e146778932e42245ca960e62e49913618619e30cb943425ab395912a5d4c18830b14ec5988fa6628ca593d11f3dca999b2c62965a4518b31929593727e3bceb09b1b911f41c9d92b26e2cc778c73ac56c8f8c719e41cc327a2760b93aca0b526e42e4c33023dc9e8aa07220831ceb0eb2e47b932186276518f716a1561de498bb16631c9e8f73ac30c8f8b513421e48996126b485588fa7660cbf93f21e3bcb185b09a31c65912c488f8a5986bc84887d17224c779071ee2c44d8b728e33c30d3b53c0ee30c1885b3244d965132274c496912632c4ad831420a34dd3b5151513f11f0f758c4594719612ca98930c92ec534970e63ac4e8b30af87f12e41d6727a2c4ab27e7a8559323bc3ac910ef26c47cc308f9862c424ca39ea264488b51e42dc2dcef2e430ccf46d51))))
(br 100
(br 148
(k 8 22 0x21e06ba1e9d9ee5cc1846395b26e46c1d630a96186b388aa9213e658a39ea13b144a793711a32c8f90f3dc3d429c6141d5110f052a1e9da7a5642ec2cc21cc747c6593b22a24c46c9d94516652c2950f1ae0da8a95230614a878a8a363bc45820a2a18eb09273dc71058c6183b8a331d3b2e62dc5dac226435ccb2922e50d03b8734fcd760c454c321c5398e1465988f13e3bc10e6185b9ae186b389f43c25627cab3dc43c11b21cd729232c1ea8a5843889b2a4146878d614e3dc959ea0432362ac1e88b11e27d814f418e2747b90e14661a3e2e446c30ca72942747a8638e613f5c4a917283849c5195654ca78931962dc5c8639862a50d28409323e5d93e49c2090f10f2cc49ca51513d453887a3604994a8d852a1e4545395213b2950d09d3bcb1)
(br 156
(k 9 31 0x448b913624c4588f1664ac49ceb1ae29c5b8ef12731c544a3976162b284493a23e5084acf71861861f4488cb1662945c9421460c347c9f8cb27ca9ace28ab0865a6610e6b87b96232265c4cd831865a4b2a4e0afac2a78f52f259d470b10c749d0d15350c2c45d8f7382264619331ea50c869652c2aca1e2663dd4b28223e2d66593f0588a147c3b90d1eea38a39ae2667782798e1ee5d858a4e09d96e999932f65a45c8eb2c661ccc93f31e5ac2dc87047a4e3d47794320624c759562cc60cbb18eb08758b30551dea797317623e7a89b11f2b220cdb96965c2dd792c2c88b19673065acbc97109127caa8932b626541027c911de31d1f30ca9a261ae2ec87b025243f9630d727cad9132b259cc388f11a1e44d8992a62c4ab8eb2e435ca702849f3dcab04f9aea3855a7e16e6584e84893e6187b8c09724ac3c8b72062ec8788996226450a1a0bb1513ac2acf707a30c5093e29c5ba3e1425982923694131226c910ca274a98b728e122508790d22c4ac95207b96e136644b991f2565e4559ad2264e83d13e508650da322288eb116564a893f31d15)
(br 135
(k 0 0 0x0)
(br 176
(k 6 21 0xac9632ce1ae898b127e93843475a2641c5b8ef29a2749f49c9d95927e20ca18932a655cf72ba5e44f432c6b95729229c598ef12640caea824ec958bb2a699951)
(br 160
(k 9 27 0x24e2be35c5d87a8b12dc4c93e1565086ba1a27a599031de31d1314e28e8380b744c9f1ae51c218b31368995231c538bb49ca295d1de524ab87f12b40c499712f24fd6b2a613d49cc315f56ca885b87329654ca28a513a2a45d8b314e49ca3877a5626c3f93f0b632c2dca99772565fc538bb41c6382aca735c29cc30bb40c9ea3618330c0da30c9108255c44cb7142af87b91354c186af87a11aa3849cc36a4244990819222dc2c8a91ae4e857c9118652424c410bb32c2d0618a729e8384e9ae152638b30b31862a4478d72dc142afa4e14e1dc4c87a43816e208c62282ca54882268ac85189f35ca984f9ee31c598ac9022dc32c3185392220849c9122430c9919452451cd71364fc32d0718e2cc3022cc412dc244658588ee9389969c13e65844d5f24cb29490c340c1ee48a7e206308b389a284ab0899731b4758d711a19757d9119d26c28e1b86b93e2647ba9ea2824461a0e4cca29131663dc9b9271ae2dc3ac638438d63dd570912ea104818f752418e5b8ab05593a618519ae13a818899662c4a115515)
(k 8 24 0x27a49c9d47c9594b1273dc459631332d222c47d912c656428575204b49572ea1465092717541c5d5030b9664b190e1812453d0a12ea5e54b04893e35c558a13dc2452b0a11465984e8838da2ecd888b1ee5a435a408aa6a42ec619220d893e4ac9116631ccc9692adc10209ae5a4ba9892e61642697908a3ac4d9528a854aca23e26c7a9732d222aa29a7051a3e5a40949f2be9588aa7a5e44554728629628c7ba665f477ae20a330a6b4ba92b09f24435cb915f59c3dd0716618e3dd1f0a11223dd4b1d14f5151de1ae4aca58891562ecab8ef20e8187b8fa4cc7aaa21222dc2ac5ba4e2e42054b27a20e1527b9d614652c9e96b2a62e4a11ae16e49cef1071de3dc57cf524c27a638af90e41c599868d824c538939762dc7b9990621044c8a94542696518e0a31223dc548b94543e8a52850d030ca30ee8f89b1122944593326e46c5994b08f9025b88f98e3bc2a4f721a49c79))))))
(br 92
(br 131
(k 6 12 0x49cbb22a29c5b93e34c59c8d93f1a63d4498c324e438878792ba34d590b13ac5da3e0c44584b9a94ec349490873d4308d31b42c4a1)
(br 148
(k 8 26 0x47c1a69596e2ec2dc9f2720a89121fc22c3f9261d6c38bb0a14cc8d82a4874fd1524e4b42e9ae162ac82c46986d45411b2dca327230c9395915460d1f25a4ec4f9de27234c4aca389f3bc7911b26e4cc7a9592ce47ccf02a42a29593129e47d3b2ce2ed8328e518790e254c4f8c319e13e144208710da4dc4482e95233c5da9618614210eb0ace968368a32c24e4348968d72a65491f0cf1e469ab21a62a64ed2b0cf104b108f96e35c9687316652c9389f08f92d28cc30a35649d9de8781263c88d4ec4aca795b1562dd514ec968a513e5643c8499de0da6194649c52c27cb12864ac939d6524052174d328428435c699262a8544932ec33c9d92d2d433c4382d96a224508e22a4296a788aae649cac9bd27e1a65649fad226ca8a620499de6992716a35c558c3136256538891a50d)
(k 9 27 0xf20bb1a62a5912aa514cf18627e519470ca5247a8544870ac9265196715927e8f8d316629659cef16e10e678308ef16e3c8d0903584348a194f13223e6998327e4ec598cf0cf2ecb14540c2c8ae21de3221fcbca3e27ca58531362a47a94214628e564b14b460c2acb149c2561668f89316e35ca28a7a2a438544bb09f30c29cef1162cc4ccb70bb35ca314b1a69d82d45491f45496ab20d7225270ef0da4ac998992f25c4a695514f47c3bd3b0994b4224cf14749cb143c4cca7aa26d4c297d2f25a4a6955286744e09a13225c45493343c95859a4e29e49cad93329a5c45597614f4554b1514fc43c9d9c112629c455590d2264d09912e24cc2449da5649cd703c9625c49999e8682ac8f8c317634c51cef2442ac690893d42696516b4b427648a660912ed270932dc60c3424484496a48853c91454294d31a16244c8b733c4b47a84d1662dcb287f0b724c4107a8b0a663089f18659433d3b5c41a65b88f9d654c34cbb13b4b447d272c430c5a829a6647c7a83f9a650a261de51c548d71472ec47d3b2b233cad85cc9f8eb24c348871663bc9b9272762f24fd1f44ca486b95319e0ca8994b30230ca489b46c47c43caf926b98990bb2ac2888f8fe518a72ae33ca5835cc09262eab99692ae34c21d0f2c69d83113b16c43c8f8498cf4ec6b0cca9e5883f8a7176514b48310a3194a5b2e2b22c4358d20489ae4986b16634cb18a709352c58a5612613e35d4714749c478b144c1472455f1562cca988329e34c9b8b719e21d6113b26c28c28d2b02f1540bc6b1562eab080d269a56588488a644c468a9136508a785b06b9461ac8f889a8e4981fc5333c24d4b11f134ab88f89f21c7786794e1ae958126a7b025888692b1a4154518b5284594542044ec28d1f10e4f85b14e2dcab8ef2c226c126519492ea1aea5a5623e5982449321a8d8a591b13428ca154531)))
(br 97
(k 0 0 0x0)
(br 168
(k 6 28 0x6983bc4992d2c62541124992d3ac8d96e2ac658659ea2b28fa520419369d84a49b4c4cf2be7aa3e52cb195b2c24c4369330de23cac94f26e26c3ad0d11f27c59a522628a8cf1a655c1c97619e48833c9143c81941)
(br 164
(k 5 14 0x2c6a7a2a29e9d893ae65148d8939ea29e51d2b4c4b382123e4f483961)
(br 88
(k 9 31 0x878ba32cad9430da23c399532761763dd132548a89b29e1fc9f89121a256758ab14e1165a8d224e4f8b31150830ee16e7a9ee5cc32d3d1132e6478a30f7226a389da9e25c4f49f0f713e9f85d9561154dc8d9d626c4eca70f52cc4f4a99151225cc4f89b28e29c558b34ac2ec519130e64fc598f71569395205b9067b9472a64542ed1315f1cc2eca30b72d44885527e1763e84f9d60b52a4ab14229c2ec878972cc0b343d4f10e5e42a51323665a3e09725612e8794f0fe244693bc1de2dc4552b1154346916627cd307b8a944c8789521a29c2266995723e1b43e8a73bc7a9272641d621aa787710d32d3b2fe2ec53c13e658eb17653d0d49c2ca4ecb1a1aad93d10d50c3ac65a6e0eb21a5b94b14e2549997315657d2b1271d69f91f05da1a51cbd8869964fcb487587593e8a97f1334ac4cd2741c16e939660869d67b875a724fc435630ee2764d875a8e2cc5d85da6e47cd31273d42dc32c4aca196326256c9e94b2a625c8f9767a8d312b3ac59859a4e26c9fa360b73ac938a3a7647c8d9de09b96e1526596b0ee15258c2193f0b196e7b85b92b07327cd30e216e4385b13a25c1aca34ec47c659760954ecb30a38f610c5189d49c2ccef2950f4a416c27c9b01dd1521a1228f9324a48d84caae1062649b09758410f2cc7712250c2ec8d8f744c44c4d2a41c42c8398992a4b089b2521fa6223ea783e8a54e44e45290f59434d2d08350443c3105282b0ae27a2085307205444c528812aeb08948b2252b484d4c4a786d1061543e887113564838791124e4cb1ea40ccf)
(k 9 27 0x2dd470965dcc58930e641c9fa3627c9993909e93b43cd707b96e9392b1662d44d80f75c49e9ea3ac9f8b546c2849f2a635c598cf2761262950f24e3882ecf521e54c5b9812722d42dc5a9ae33c4d8eb24ec892b2848d86b12e51cde93f1162747a90711b21e7b8ab23e1cc5286b8b711e574bb93f29e5149d8a50e64e45390f24e638b31d610f24cbb19e3082945742dc2c64389335cf74ec9f9472ce14a93a1e3d44d8eb58424c31c4f8cf17687ab215b18e41c599426d4d89613422d45d86b9962ba7b850a4e675150cb1422561ee4fca589922a4ad3b31c598bb0cb33c4ed4716e86817c8fa3616e9e94313623c9f89f29e5644352709f35c434930cb33ca388d9374541713dcb19891712dd1513a13ab48591962cc9b88a99e604b093d23e0f53b0639ee5649f88b22a5cc6589f0de29c1ac4e8a30fe35c5396e0fea38519762964eca389f16a498499660ca35ccf0a50f6274538931763986ba4e12658cb98a70fe49ca143d31))))))))))
(br 134
(br 123
(br 157
(k 9 43 0xa38c726e5ac1747584494a2847b0ab15c31c4b04b1064d812c2e8ab0e6638a513254c8712e0fa0b62844287d31c5293e14314a43c4f9525acef0838892aca388330e52ca794907a50c478c1324142648a31364c431c9f10e53863855a124c55904d87527229d6b10e6984fa0216a15927c508612721cc4a897146174d32c49389c84f9d64ac8784fa8e324b910908f0c654c4b88093e20c1f9312561a6759821f434c872b243c529390d32e434cef1322a44fd4719249820c318ef2e44a88a83d06e1643086711e28c9c84f93122cb09411812a44d8958a929c1f49508b21c930b92e22544d8d21373044f93213e3b88784c93e18ca784f1de23ca988d1ec58c1c9531064cc3496a11220e5c94a2c627c106558692a42598e0e22e24c4b956456451c9f11a254b585d0a724c528ab2728086042a926030952604ae94b295410ea2243894911a31c3d97113e144154c1161564305010fa182538538b62e4c90348a55b4548c7282969ae0612ac1dca988b09a56454d730ba20cc90320bcb388d2924c43496326e2d4a935c3a8950ae5c4a8927162214538d312e13c2ac649a90e649cb88570ee154a895926e50c9894923c2c47d14221c4e4eb06495234cb39432e25449889710e2d50907b10e23cc7077404cb05445316a50c3990f2725c97110e5843b8a512a20c29e5c9621528385aa020a92e44b89e1ae24c890a9194a087b09f34c0b64043b96b34c6b93314a2ac83893132162549361724045293128234d091091066389c90f106404438559ae6599e0692a46589990613e6985c94631c2e4449610879522841a4b10b926d4f0afa1e62d7708b41ca4851898952a392721c27c9590f3042c41789f182285010418692e43d8d31161d46388516a254a08a124e5842e4a51073ac4ac8714717c584ef09326625c5a8a311e4d8348ca0c127d010b533c5b0b9324b7)
(k 9 32 0x5dacab09712a24044a89954c5c4b51372c4519310bb20225c5a8a38b54243488505a926758a396225651933262b99270549761a43c951132a480d751c2ed2d106594712924f88708b214548a88bb28c348b12e42e4a4abe12626e4ccc917643c9388516a1628086312e6583b8a33bc2c47b0eb28420e5c8951121ec658a32924044d9a606486ba1e07f2a45d90f27c3eaa62e6519a90a3264588b524c938a101f4bb24c9b13726652c249272ce43c5aabe1a4778759a61624247b3041dca71490692e460860907284588838d724c28e5c90a1ae9b8499920ee1921266b952658b989b91e41cbb0b918264c938a39164dc9c96712e1d45a9011923f86b9de4acab09f26e25a848a1a621966b9772961569584fa1e638162a7972112c094110f2be54d4b10f21420c136ae98128258426d4d4c4a995f4cc8386089b4242e44a94a18228452aca21e424328a7a0e16ca49614b4294cb09f1423bd730fe9994f2be0bca48a92f21a41264f849a563380b64993e838549092140cd811074b4658588ea2f254c431532565ecaf96f1963184f9a629e51c3689711263c638851525bc969094e44acbb10e5ac519d61d626287909202ac82849f05b404438cb2d629e9c8bb25a938939925b8208a1843926548988710721047786d15245428972172a48ac92d4dc1265ac4f92d544308a90f21dca494116e43d651310b50a2104b90e24c89ba0231c2ecb10559ae2ec9b8b72e243c319510772c2234a69a94c44b8998e62123c87d10650c8088732ccf))
(br 165
(k 9 36 0x9f1d62ca638bb0b99266b86590e12731ca125a524598ef0c5016cb91324481c4b924c4a88a95213eac869027952438478b92943149b027cb91161a4279823bc7b09f0932e4548c53ac314cb35c35cb51420a12a4a09712a215c28e3d8a13045a98e12e31cb30c91d451c224b50d7314a08a1166808498ae98258c4c8a11663bc639014c43bcb108b1524cc6389f10a1cc3185c89b24c778a116232c31c770952cca74ec2ce294bb8c714e424808934ecd32860c935c4d89714e2c45a8bb1a621c638af94295831ca7067294a78d70ea5645ccb50c75243051514754484853a7e2024b87f25a32c29c6b926314428a39273ac21c939760eb3045d97234c284154c918e57ca4846b0259443d091964b44283094a14213e648a724c4fd2b1725181f4c112a4543a9de6189882fe5196f2a260cd71424c43b845a9e2c46584d8c62cc758d31de9d92b4dc0ee14a2e4932d643c958608f62d48084d9766b8a11621de5986092b30c4b5470a926e658b59a6a985c94622c988690eb26c598a712a1f43383cae220cc10a214f35c448370ce21c529521049c860a822725889710a2841122c49b9821d49c88512e22ca789d9062cc524a33bc4dc4c56b1fc09f4ecc12a6284bb9593246accb0609d635c6592d2ec6184789d9de146508b51535243f8cb57c186608bb10a21c588790a14cc2148b1961862c52d0eb2cd270a9089304c70d717311629c7793912e2ccaea7631c6588510e2843245c93910a32c3497710e618caa6256458861a4e2950f1a610f35c27ceb4ac4c4959471922cc4293b0f221c65828aa259c9b86ba5a2c293941424b7)
(br 179
(k 9 28 0x27c5a52d2f2848410b21e43895914a2765489d932212429511961a49502954135cb093b2e26785d8c20a54ec254d740415f4055949c1c4c90d326e2a4538cb24e324378a796e1fc608bb21e3bcb10b109d8b72c4cf2e41a42dc770412ec4b97910a32cc310f27649c4598f0fe32c7793720e2a43bcb12841ae9685284f8b0a8e27e8084fa4e6b86092e2dcad8610179924cd4f14e9d8c997357c2dc6492b2661fca11620ee5d86390a34c284ef115185214968772be1bc9f8a11363bc4ed2b4dc51c104a12564ccc795f26e35c648a543c35c549965183e83086711a20c5b88b25a4cc358bb0fe528ef027e9da8227ca98ee41cb892a1122a844ab2214324c30d21c45089b2a22e4608b12ac29c8389b99e3bca786b94357c8786ba8e2dc28c9688517225c658c519e41ca381396a1725d98614f18c83aa619e2a651d0f20c20e6190934c4252b04fc504c928c3889f98660ca998130e4dc5c9ae2821925097131c658b119e20269861cd328231d4f14f2dc838ef4ec87)
(br 164
(k 7 16 0xafa4e16a9da02684575153626046992d1725c42ba8091525a5c431c4ec9f126449ae21c5396b077a8e4da7632c428931a658ca88a730c26cb98b9a765ecad877ad65b844abe518b2858d1516331c4556b2be1429392d12718e35cc30c1324a30d2a7b0609da6649c5092d1273bca334a33c9fac2146c8907)
(k 9 29 0x53c9314e49c18e4c54f14e3aca128e14f3165bc279263bc848b330e26c698c71d62ac31d2708098e27cc32cab986ba820c331d430d72ca21ca186ba6229c57ceb4ac49c779472564245d8d74dc3bc30cb298228e9b9712c2172998a5282968448988c12de23c63ca88a8aba504b793307b51cd70b749c4d8c316c0b725651cd716c6389b29ca78a792b33e13c9b8a513e4249694724c598938b7284174850c714f2e46189b34c23c939d69d81265ba7627cc889b20e0752dc4f9d61a698887a7e2e6a38ab0b71420a6998c90fe16e598a710f25ca185b15630443d3f0a14dc349de19143c34d074b42cc558758b658c8790119230434a4e13125a20e8792658c93976588938ee13f14727c17c398692625488f1a628c49c83a1e588c714735ca1937161194848c313b16250c9b8b720e2ecc932c5ac54ca528641ccf5949688d12a57ca18cb0d31e4639910d341c3b83c9121725484dcb1286759470b935c5cc850eb26461812e30e6993733c3a96217233d0f0b128c2c4cb0589a63bcb70cb41c41cae9633ac2e5470cf31c618b189935d3b34221e0678874ecbd8b353c5d9072c43b89d99612ea19315c41c441c24c9f1851267785da1e33c969312c45943c90a1dc41ccb12aa8858852952648588b72863ac448ef30221e9696318e2ec6b86599251c618853429389d92d4242ca34d3f24e5ec2c56330250c9c867a5a30c13f2725290713649cb12be5cc96854883a1eb285a9ae9d82ca9f8b12c631ca930a2dc5388d1124e4518c31766485a8939628a93158419e26c24cd74ec598c528632c714b2a4e24e648c309c8b54ec990991a64289397616a4fc0da589a69b8c740559)))))
(br 119
(k 9 27 0x31e9598515d5942c89f2e44d9670ee52452c3dc9b8b72a42e4a32ce2cc28d330aa1563e9421915245495f27e59c698cf18e2cd45095aca389410f726633ca997f28a34c3dc2846b96930e56c67953286a786d2e65154760435c35d3319e4fc60d2b1662acc89e20999465b8b912b3dc5593f3041d69593313a1d4608830eb2cc9f8ab19e1dcb10cd93328a52cb58cf1662ba9ba92266589914c41675143acf712e1a43b8952da4c4518b39312861dc54d4935cab29e0f714619c99a922ccad9773025cc9e87524cb1505491625085590a10c598672b618757ca326225453d3d0ee75854d2b0c92e4a08a50ee254ad93d262a28832ce1425dc5ad4f08622c9e8832a66b96e0b71ee3c4a5aa69685b99e8d8958671312d656c9f9a92e652c329670e62cc6797228a75a3e10e16ea58571721cc9f8d330c1e264c9316259c608a396eac835c5241a5591eea38b145430c850e62cc528c92664e49691f49c9d8628788214a53dc5842854f2b210e588f12ca254a30519722a85893a5b85999216628c7b98225a1625ad3b13e6982e4b317c1ee27414ca9106304b718a17c438d206712d28c19d3b23623c21cb70a125c538518f72a428c9f1665c862a7a14a648f124c11f2e44b8c12dc7d0b906734c730514254c12624cc9d9422e49e8a92dc3792d0aca765acb089e8c22945c85ba621c44c87f12e3dc9309e9266487304992ea99ae15316634ca51462143792d142544988a71826384f4b314621cae9992d65ecb387349c1e29e8274a353cb09592621ac2753b09d47c968d302cae65eca993125614aa5871276564b912a2e25eca792d2ca2969d88fa7a13a36852c9f11f594bd8a116c0c4690f2454c130d0f)
(br 99
(br 132
(k 9 28 0xa283782253b21eac9650c24e4288872a258416d312820e21f50111f324224548f2ae8585656445bc9d9612722ec3107710e2682baa3a3e4dd2b08094f664a18c32c2146b287f19e5443ca7e0e240483973101254b29432c23482c29b945272684c893f332264a391f2e2a999d1462b2618cf16e1452d159282584225530a22824a9ea09f186609410770c151c43963077614939394eca390f674bc84dada53c8395f29a614aeb1e0ee51c254a39394ed7334224e3049d9393aa5944ed4f052b3a4497930a182aeb020a317c1dccf18429cc904fc939469dac22c212e2a4c113421c4b4a31a65cc618cf0c21863b90f10f5943884d19257c6b096ac2314792a24042dc4049594716a2dc870b72245384497616e51c95051132a88438a928e4ecb98a718469856d5128c27c254b730425446c518ee4b44acc130c25460a0e8f8808610c321c5a93b182348504a714a1f44f89b1521c44a8890a692a4fc678c32b22cd5120e1e4f559c03f8c628c5491212a4f8711661523d8a089629c21c6f16ab38548952a2ac8ac9564c4cb15328228258454d4329e4dc2dea2ace51c6741a52b0a916ea7855b520a54ac5b1074dc4acb0b0aae84c8b55442d4648b095251c3889a282969314ec0e24f89d9d621c529731512dc27d010b753c2dc6912b2e20d2808a3106558324ab10629eac8630754044eca51a63b854841a7698a3e1072565496714e1d43e88d12a0c2a08b49122a6a8838a3e2c651c791474fc989ea0c226ea08b3a1e544388d717623e808b532cf7)
(br 135
(k 9 26 0x2255d03c43ca3e604cc97127aa2854c5987347d011321a427462a7649ca50b514a4ec1649f1a620ca10952024eccf14f57d735955f404c093b07d1048a9421812dc830534952844e8cf24e4c82550116633c2d84117638846aa21b4ac86488728e14e1426488f28c4a8649532ba298324b9a964ec5195127ec2850a7a19eac8508d28f84c93d4c4b081e53d41c53c28e50a7a28cb39072561bc2286d2b2294f10a112a5449895d2c24298613e6592d05196113e2764489e99e5644ed310a32ec96927294574a11065482851513d1e220c2786b31e564a70ba224628cb0a521c3b84496a27a564a90de2ec969ae0a116a174368690fa4eca72c24c49385329e404958b706489394709f52d6709f25c8a93127612a9f86930c5b93a3144487715225a29e8f84fa8a63c4587709d4ec628892b62a5533043242a4518d71124b4508a72942a46d0ae5144c87d2e61524f84f8b74042dc430a634c418cf2a2304f7)
(br 138
(k 8 23 0x51c1ae5086b9923ac870d73044ec5589f1ae304a3a4e10e524c3095982b982d4875644c85244698221413e1dcc11064e45d8b7142448c29321bc3041aea489b2244689914b184214a13241dc628991b412b3249f9862c94610e34c16ea59423049c8991a42dc35c93a8a4ecd086ba8e63c1696121c5b8cf59c2dc7708730eac89da621cc349531d624e4c428d3b23633c5ba9611b28d732a41042ac4289893e29ceb03a9426b89d8a92dc67828cac95235cb08770a9594c090e05ba8a4dc27ca732a508758ee1c45a9612b226c8909b1924c86b84f8d74eca986f15660835c9f0e61bc429531762d45b8871d62d8558fa0a92764193f2d65cc35c731a654c5b8cf1a4f70a90b39e29d9270de5648d90707b3dccb)
(k 9 31 0x5d8e6152ac83d8bb16e34c2c62a6398b32924dc9f8939462569c84a93e5285295d5ad011590f6514eb0c193e608398d35442953115352c404cf03c89713e23c3585509928c1349d1a62d4ae8a58a59925744a9828093b080ace4ec9c9912625b92d27e0a2a026094d0d21c4a396b10a2d49c8534a2a0254c9927633c5d83aa962ba9892d27eac9510c921c0b52d62983f0a5a8e518958a3262524b74040f2a594a4b4a130c2a49694d3d51f0bb23e2d6608f51ae1ec57d531631bc2a4b711f25635c9c87f17628c5298607b1568389b11f30c7a8732a62cca183cac2504b48a32964e4b9945324438cf28e4c53d13d2ce0de1d6302a79692821fd3d13d26c47c952ce4fc458cb13f28c938a5284809511a625a6b86b28628c4d8f51122ec3acc09921bc285070a149c4c893a029e97f2a217347ca9ace28ebb9410a31312947aabe0ba1012cc871fc1d60a6a4abe1492a4f52025dc6b89b3dcab07b8afa8e7598223e1464c420cf71ea5592d0f553c53c809314f457cc11ec16a8f852a02a583d48f92b28c4a86913d14128cae8f72e252c7a8a1294285510a34c449c7f1811763d55308fa4e5981ee57c612961d45594906e1b41e87d1162ed532a24189393634c60841d3d3acb706f0fa1925389b12e1dc0ea5085b0ee4a8a3932294604b48a4a7a56c37893abe29c524472fe60ca588fb2259464a0223e57c4a94714a9f8b513d25614759c2b97f0da1dd012960c9184469510da518951322cc388b521c0de4a8fe0fe2d4518a114a14a4ac524951ae51cb28a314b60c9ea02106968f510a3c87a8852ecc309e97630c988f72a24b4cf46c0e6b195327e32c2aceb1a62a64189fa0251c519311071ae1d61ac5297727660c5b9491ea5342787f2722cc5195651d271532624fc9390e13ea586f13630cf1))))
(br 149
(br 135
(k 9 24 0x9315d2a24c51f09d3245884991f2625ac2a6a5869d4b5949b93309f28c57d672e6849761765385b93d2622c4609a615222cb387b10e57c24caf9765c85d8b90bb424b30b709f2e4a1029c5ba02508b393e58c2686d06094620c388a10c10c12849547c182a58830e2b28538ce16e3485b90a41c27ca590e12e21c7886f192598988c114628a4a86910a3c53d30c28407a4995314a0c67b89914b25c5395215d24c8716a1cc15228c5392658cc78609530e61744c8a518a3257316a1bc5d91b20e25c7b91617324c7b18659cd70da90e3c49885716a0c91b4c98a92dc4b8a50c963c4a952528a797215ca888b13a16cb70a9adac785b94e2d61125b84c9524985c8a9324294b53dc24c7733e28a294ae8f116a14a649314f43982e4c58630821b43899d1327b9013265ac3b8c118a6987b8a314e4f4bf8730fa3c44e8b51825ac3d877152588508b90d32c44c8f11923046293e04f96e3246b8a128cc30c32cd3b)
(br 155
(k 6 23 0x5d85193e2dd832c62ac5d95f15f22c5254b0de59cd70f734c3b90907b9ae758699663d43dd0727e2548093d)
(br 143
(k 8 22 0x871422c4a59512364a8b30b32e4b710957c2a4ab0d31525346293d1622e4931515ac64884a8e1562c4af8991e2534649471727a8548b11724ec3d8ab0e64fd070b71dc26216d29a589ea08754509192304b705892a19146c832e60ac106549012dc4256b20e524f71072964c5470951b418c788a319251c3994e10e5c8b32ec52c5d9d6099182182228f516621c4289d2da4f42dc570461e4950e241c649863045b8c90809865d8b931e284a7a96296176a99733dc8387baf62a64ecb5825b2253452d6729e26450ac619230c608a120e21d8314b4fc424ab13f4f430c9e9d61d659861889132294509a620e2acf11072c49f)
(k 9 31 0x28e49946a49092c62548d96b2a659c27ca10951467a85189f126438a48be2ac14d3d02c96e51c27cc909f4544c9311822c428e4fae60b94c5490f510a5482e49f19228c2c94f2e62a4a104187a8a794224c4495226cd796e5cccf97f46c292a78b72d6424378831122645087a85baca284a9109162698509d64386988da9e2843ad150f63b83ac9f29c27c0a32868a99f27ca7a8e59c8d8549ea6b88488d8a12121924f8b7126b79561621eaa784d9821dc5397333e5fc4f8548b10e2304b997635c5592a13e525013dc53cc316f16552c8496b2ce19cb18690de4f44a8f557c24c618b394b14a21c4a93d1d6a386ba12292af8851ea2c4808d34fc4245cc284388a92e63d49f1ae1dccf8d30a993e559ee22c4393f0b49413dc1ae9f89f5cc254d309f1ea254a695d2854702925b952b78d31e23145a9451762ad3d16527a6189e861a36af81764f86f3ac9f8d315658a0e15d1411724c4648571321c45199f27cca972a385d14e136b589d1461724999f10a4f8608ee0eb27cc90d21cc3e8874541520d2848832dc27ceb14a17ccf94522c09705d3045aade22c388572d259c9f35cf703ad150eb35c7887363d071562e2bf95f0b18b14540d327c98a2a20c29e6b8c11922c4b084f24c4559b34e19c24d072825a4f714a9f8c309f4040b796e2a4529eeae9911324fc558c518628c9527a9d8b3))))
(br 89
(k 8 34 0x15147cb984aa5a10eac9012825249e8548bb1965254516216247c969492824f4a2a9ea9821d094c45951514926c7a8ab0b730c4f44287526e1b4629512023c4b70fa23c498c90f156460a1e10e848424b71823d44d98752c2c54f067a1e57c2b89b1cc33c80ace19c54ccb0d345461a7609912a3c49c8a116e524b59311721748aaa64dc5d8b11523d44d8d325c424eb0a9a9e0b954c75a6e4c443c758a5202589731ea998a709713a59c8f8a50872ecbb89549c49ca311f0d313d33ca4858a3e27aa58f554ccb85bace3245385ba4e28d1b04f94a34cd98ab23626c5c8f50989521949d90917228a4245c9615642d54b0a929ca085293a282588529a626c7a99e0b543c4398623627c69ad60564a5aee4ec53a1e56ca098628c2e8b12024dc6992e172186438d312e32c3b85d14626d1511f3244544f85a9869385394b3ad3f)
(br 84
(br 164
(k 9 22 0x3ac4ed1b262266a28c9302a58ab2a60d6af8a7a8e2964a853d1b28e4ec9bace6b85c95d0c11d61926ba3610e0bac087a2da29e8da621ae4b46794b50c53c98a6e2762849b0b90d74c4a38989969f8a38cf25a999ee08b0cf15621c459ee6b94713b3ac64853d3b39a6ec4396e2eca1ab20c6b6a9e33c538a30cf0b4a587319226c7b93f15351449a7a19233d1f0a3ace1943d95f1924f48f94a1d616e4b455976142648a51e24ec3c4cb0518a796e8a86f2862ac508f712a294c088aa624f4d70a347d2703c45186b30629cb71ee324d724e4fcaf9ea08d5744184998233d610b6a9e674bf9912be60c455272860bb5b4f708daba9889f27e634b09672664dc9da82182449ae0fe5d8c912629caf8bb8c0a7a9393b1275142be5d93327e694c698528a7a8938f52e23245a8f214a8f8b91270eb2dd5913d58426c9389996e144648b92362ac5a89d2821e25d8eb4541ae5b8b91925081aea99614f4ac850a3e65835cb90bb2ce4ec5088a96e2766b89d9364dcc10b522c2accb0b68820be5d89f1363048aa823d4f7005d35d634f4a393328624d1b17247cb093b33d07)
(k 8 28 0x9327a2544789f11625c6294b14259d3b1621fc279410de2ac5054524e658a326221c4d8a71ea1ee20caf88912e2aca195b13a254628b918249c13b24c4488b13a658c5172304b189b41ca38872620c932c7b97328e8f89894e59d0910f46c8a89d8839472622be9394f26e32658c565312e69da2a2e64b43dccb1ea8484f853d3b2e68a8519964247a8a559c3dc4ec7b947454871092540e624c649792ce584a1a2a5947a95b25a4dcafa9626258c9995929e26251898ab687893a7a18a2d4878c1062104a182669692650cae9653dc4a864956196a08f114264483887ae63d45653b08b51c9e931296a984cd4746cd70e2a7610f1c43091f13e51c478f132c0e28486ba7a13c7b93124c539430c51e28a88495621e8d88a9364e45b424d0f25a47ca191b2b22ca8a9722124c54111b2c4cf))
(k 8 31 0x1151ee52c398830da608992862ac6189d0873c4a99ae1ee758c506b9ee64861a7a2943dc7594e4cc9b8bf84b9868f86092a15625ccb04d9326787589718220e9396214a8089d8448ab524659912e20515246294326e32c5c992276439410fa4c44289923e1644a83114a2c49e8f51d65182d66eccb93911261451a7653d1528632c9b8f514a6985188f9372ce5c90714a14ab2860a5a2143b8a1112404254f109d29c458989ee262658b11a68781c4b51823ac194a1a961333aca19ee1721722d460a5a6b8a70d74c41e5010c33d4274618ab32d09)))))))))))),
(br 136
(br 88
(br 122
(br 139
(k 9 25 0x12e4e9472c24dca19592ea5349e8b52824a423c16c4093a2d4a1ac60e41fc204ae8c320c44c9715b51c9e8454f1141264449695542743914e1321324e8a512a1722e8b5276488a39969f89f8b18bca7e2ac91242668458b928e12e7896f19a6641cd6355c27e459921e22b69b95927a20c4e89fa5247c4dcb78774849a87b090aae4fc4b9353442dd89286788d13325bcb094d1922e49f89d1232b2534ad88313a948aaa6eb192f0459063258303bac63346493f44c48c4595d0ee274910cfa525344e878aba4a8c32bc13b0662549d2ba2e440a7e5684f59924612a9496f26e61c4d45c93d05caaa2e84496e27450ca7a52324af1571e22a8aba9a23e48c948b330e8a8c389493aa5852d2951c53ca39131562bca189f1224dcb69150a7a6a1e29ba423064dc5caaa129484691155645754d246b185a5372b2ba815458c8b1925583f16e52c6584dc6908b2aca596f1124785595e1161164dcaa85b11eb189f0e650c578c31667885bd212ea4ea825d84189b9612f22e45947888150c7f1350f4ba84d5654fc5e55d2762549e8690732868a96f18b27a978c92b256d0f)
(br 74
(k 8 33 0xab8448449312bc4793e184a58b711629c3aac626a4ba529b8e20844f8770721d4ba8891372ac2bcf10890c44dcb794358c1e25046195edb8b50c22749a947082644989761210ec910949594843f95d25e25c1c96713e244a393f2b4244a39130acb961571e252c89252c489d10225c3e93f22a176999474dc988a389d226b38b195a4bda905dab20ec9a878a7e28ea18570a727e3989491e23e5689d5e41e24f8970af13707a4591f2264cc4f8310c24d43e9760f11565daf20faa3865a7e01e4885d96a242568b693abf8aca1e13f0f158c618ab2bca588f13a18443c4915951c484b515a02256304a9b97936e6a42c69baae52c4ea420ecb799b28e534ae87d26243cbb5a4045a6613ab197644c9d94b23e4bc2a8831224fc2ecad484a384ea1e5343e8d216a2aca39322b2598224484bb16943c478990621253728e1370af2ed7f28e1761d424ac620cab102274d1)
(k 9 24 0x5799915a2449f92311e21e13a9fa860b28a8c989b9764547d07d13a2ec9e8972467884c44b92925e51c5966c26a4e84e9761145b8a72cc0f11fd995bc27c3c48b56423c2bd350c92ed5d0a1a7e5bc3e9852aa624ab94b21e574449592040ec4fc792b226c2447d1566685c823ccd56404325c5589994a20cb189d2ec539870bb2445dd1f2ce4ec9f9160bb12e47d5913a55c4884eaf244c978b915aaa8ab95914e59857824537174298cb17221c5b9161122696b2be5d8cd0aa2b49d92f066ab240b0a2aa4fc4889d5bc2669b89992e0aa2243c8830f6294af0b1a6e26e4e9160f46249104e916bb81e8972ec27e58d3727622c4b9e215e438a727d2107105545b93d25e4a4831a52111e2bc4fc419331e458c8908919623c4e8390c25d84ba8e2441c50f03d93eb38491325a8ac8791791315a49d16f2240ea579150c21245b8872969081244b8872ae52c7513543c30afa25e4189bac21062749d84921e454a588922c3484ca8e2ae43cb18b728e4d4b9099a2a64827d2123c04ba6e45a424549194730e5d418855121274879312ec55c2ec7707a1245b8872961844b90f0f22e55d14109966455cb930a1f4348892b212e9b8550ba32c4783d0c252cae8664b945464a7e20421e4f87916e2ba5d97915e1241765591223c4849d2d4d1)))
(br 137
(br 105
(k 9 21 0x26eb2a72614aab0ac594a4bc8094328e47c810596b410213b2042c94a4f8cc8ea1dc5952f4fc4e4bc89ca661b44e8aa8ad47ca895b4844855d14a61cd983b93a674604d945cad92f0bb1324bc9f0895e49ca6a0e627e2729ba42081484ad2de26a9889aa5e5757d04fa7a224c503f86c93527e2643f13a2dc6dd2f06e9b89b89f2625749d9332be4fd61189314b302a84fa6a224b2ac27782949d16109d3645295f25e2653540c0811744d8ef0ef0fa4888716e9a84094a4e44c8778b21de368812aa4bcb795925a485170c60dc26d3704a12e2a8b72b44d44d966106244c52e41f44889926e224ae820c449371862bd612662656f18a5a89b8969434845bc3b9de2bc5547790e25e818cd96e2068094746c07e4f8418a630c6c86692e4bc4e4b907b22413e3342f8692c621caf8c314c5998a16a1ecc291b0cd2629a8b093a2e4629832be4bcaf09706d1d4229331352ec20cc51b221c224712721763b89c8690f64c49f26c2c64e4998812ce4b4a1ade29ab295d2be56cb08872944e44d4972dd0d)
(br 160
(k 9 28 0xc48aa8ef2425d8752da4c41d45d8d218425c5d92225e2ec90a722aa4849d1036642023496328e1129b89913a4b490ad25844dc4b49c95d27a4dc909512bca3890a6615e818910952045448f1632f61694b2c2ac85793f30227c9787d20251cc914f2364e49e94731648c998a38fa4b4b08b096645c9b9b2090a6e1128d96125a324bb19623c5a49d1b25289096933451c9b8bb2ba604b4827e8ba6e9c95b05745595e1cc7528e2041923e9392741d58b26e9785d9393164dc4c8ad10223c4e94f1de584a398119a918ae90d544a584e95133234456969272968528af16e25cae8ef46c434818a509d46c21a4dd2f26646c970d40fa8191725a19a9b8a5075114479ad12d2046455d1de1de8d9b209f664528d11372bcae91b0754342c8891321170dc9706d21a3449d1fc4355559446c8b8c087a274818818c26495d2963e845cc92942723ea7e14ad482907215ebc816caf06d1f4ae94b27e4482bc7d6242bc4ead20af62c2ec9d23623c9c97d13d4dc5511b14a1648b8af0af224569222ce2dc998ad26e624d491727a5a5b108f13653c5693d2f25a4908a513d45ccd26222e2dc3d8591864cc1f49d2362b43094b09f93a184450af334489322aa46c9f9392a24b88b96127e16468981262554a58a3a6646c9b95136429e5d8ada1a4cca595125e21a4ca5a25a2629f95d27252d014d435253c5298119a5793d1364b46256319651c5b85709746c308910c6264a58ef166204c5)
(br 61
(k 8 27 0x22e9c8772ba2449093516e21ca385a88b862a1a2d42d4349a21a24358726a578ad09b51c97036a2e578d106211c6495128e21c3c93e554478910c62549a9211021e84a9351223248b9550fe6c827caf2ba21c3b89d0562441dcd907747ca38398c6b183f88109d344610318af4cc2a850d3945c4899a155484d68d131e62caf94726247c9b8b91223144ccb51374d4ae890aa2334b1a960fe5983f9210992cc4d82b88719a3995d16e13a254808b525c57a361c5236575552721f46494718a244ef0af0af1d45589f33e5bc7787f06e1cc50c2bc7525c2bc31ace2721dc61c7d2ee5a43c93d112404551351654e4d91312424b44489f2023bc97939254155850991861549987d13e2ac3983715e25cc68892ce266978be87d2b22449884ea5e4f4b2a725a84d4911326684349731428eb089ca8659c9d8992964b42d56f1393144a92f45d03)
(br 72
(k 8 31 0xab1721561ac5526e1cc2247501fc25c3f2ac8908616ca7883186164af1471b28d81a99a12e5a8ae8ab2ee4cca38870d6614448908178774d44d54713562c21d032661dec283aa2e5d81798628e418730d90c31dc818ab26a46c4e9010b24a84a92e06a668af9330ba204178c31061e4b523c0da558ef16626a4085925e3244f4b51722068d88207e4f88f174369b71064ccb38612965dca3857a2e18c5995d0ee1cc2244a8690f23a82243a92a20ca38b92ba18c3b8811247791b0ef27445ccd1551de6c9361032662663b88912e4791b2942ac15455afa0b45285f4bb09526a598974dc2aabe93a2044d51b036a6a21c418810e60b431972568aa8bb1b22bc615031035dc40d470a1a7a53ca89892ce13b5452d23e4cc50d470b33244dc7d2024e5350872362724796715e26e558791025a85989a88f1594b49ca068b99616620c4d84e8da4c8c5)
(br 182
(k 9 35 0x4e413e20c951765788b9761643f84a9065795528e2dc599511de574568721764381c902176314aa95120251c559634343142bc6926c02e95e4a95d2aab78810ef544972c20ee1548f0830692eca394a1390e54b02aa4b5690de3492a2d25293a12a1376146288f4e4598ad25a58ca399513a9985583887229414a9c9172ec438cb1025a45688f13a58503139594294418c53244bc9695d1a24851b04c49f2bc9904f93a08716e18c778b31368688120c568f20af17616945d951de12d2ed0d17d5543bd1b0af57446c988559768192a0b44e4a5192594d913118a4843e86d20623ccd0ea0fe25c2742548718621a5291740c2424ea363144dc9989920227c4e88696f13e8189b9232624b49095d1924ccd12c246caf11b13a25c550b195636462b0a1672bc868b31de5cd551672422649b840a2e314aea9614a21a24243537254a88431061964bc870875dc21d4715a21a4849d1172aa5f49b8ad0fe2a82ac999872be5f4a89770ab51c439592558505320627c7792e12a5b86c8ab46cbb08333423)
(k 9 25 0x1562ec5650d1025848d8e621c5d95125a46c6184d0b61546596a2724dc5591b25c2d48f01fd4d15eac92d236544c48450ee584369691f4648ad0f20fa4c8968ad36412aca93a334161274209912022d43f8fa19a4c8810b513a4e47909d364654950cd25d3517326a1e4669611a216e569012729883154d07d5445695d1610411c4352624b42a8b71a2564b909526a1332ec4d54f2be176358cd40c255670af976aa8ef19210e4bc778792c659c8309713230c30d0323e59c6495e10e25c3787f1065b8478cd2662dc4b8c621a628318bb13140c1389996e3148f9961761022ec778c52424b857a6e5589b8872cc09d51c1c49730c9095f23e1acb18ef2de13a46c9192125a58c2384ba9e17c5797615e1d46496317655831a6e28e418819662dc28e2dc9093b0c632481ace2ec59a661181189b88916a2e44793b1329685d8832746687916f1765a4b295d27a584528aa92e13a9b95e0723185d96607265a2e26d83))))))
(br 152
(br 119
(k 7 20 0x30640c5b94715558c4384e8f6a7853d035bc53c3d8ee21a2ed6109d3442524543e9664d897852a0647c8313909d58d2315914a4b82ed0330c43426c710fa1149c8910f65544c83eaba698624bb2525a469a6a0fe0b192221c83584a789727230c15cbb10d68457cb91352644548d88312a4ecd150c26e3b94f2364349a8a50951f4178ba8a61371e5611391864d48687d20c30c2990e2465b861932344b5)
(br 129
(k 8 17 0x9713e244568b495925475c8694a03746d1508aab24088a92d2742b25aa722b615cb914f404b5afe2d63b97304ead69e8d117327a9c8ad26622a5644350132aa08404b50ad45499a769f86c8872d2584ab89f8a727661cc1ac64f43b8bb35246d350cd09d2022ee8d8ee2ac4797f1a255c2544f88313a5d8578a711d6f0aba1a2542ec5aa362deae89d0aca9ebf8d10952b42ad391722ae9aa5e0765bcac86c90d4ec4eca509722c4ec539352e44349c8d91d426a238a52661dc584a7a1a264cd0412b220ca59012d22b41c44799a1223a8809324b48751c4542bc9d0d12e42e55d08129c454590d91729a8a50d92550f)
(k 9 32 0x8b0f246c47c878792bc1f4b914b2b25841d55d58c8d84f99623c4395714e51c488b1aba13eb9901106ba81d49f16452c2d19111e229b509b95e2b43c9b311e274b98a18af34413a4f8b2ca86897d2e41371cc558a7172b18d9106aa84549d0832bcc308a93929651cd112e2e45d091272156ae83f89d18657c3649145452d2d14e404b34fc454d30593341e422a6889107d1c4ab8a71a623d3f19a30c4c96a09552c5782e93734c3086992e26eab82c99a2d4a504544fd632f65794d28e5cca588f057a6622c3992d364b08b91372949193e34c364454ad0592442e89f8c227e2284a8fa3364e92d16e404b30952ec66b5a09f15d2943e86125a5a44b97d2aa344488c34fc668751152ec574b50b32545c90215f1cc4d8af2ba534a79b22e48d89da5256c43ca78c658453d3d50c4bc29d0f2b647ca7ae611b50d5716e0e63b84d8b920427a4a4a7a864bc8304fac64bdb717d21e4ecc30950ee4a45c8c315a1d8578cd176585a90b928653c4b93d19a5cd470b49862e42829790f276534b094750c9e9a2186aa843c2bd431565748d9a9344a7811d0f2b42549b89d2ec2e55509958c40b0615e2524a8bb40426c5697314a47ca393d0a6a029489d34c16e5c8c312229c2944d89127a2b4949a6122668d92cd3506689728669494936164bf95d18627c5c84b94a09f53caf2361366986c92f0594dc9494709b4b46994128609f4bc968d365453c4aa6629a53d1b13a2e4bb1590832543e8cd0f225c5d857a52694698a5302808b989b28e3341e866a022643a8d90c2504451471834cd3906c8cd51c398b32ba2ea4f981176114949a50a7aeac1ac22ba2ec9c8770a7b2a979910d35cc1dccd0618ee15ec1b6a32a2086684195e1e57504faeab096a0f207b36420caf0d92ed75132604d28c31721149c9a22ea4044053f4d50d)))
(br 157
(br 87
(k 9 24 0x9b29e18558c99899a9e9a8558a71364fc8b2c24dc9e94311f1754dcac967286574d32de26eab8565632662dcad93f2ae5bc9f8c32c634d872ae5f4af8ab4e427c9c8533165b4a784ea6630c9b8449a68f8b193f63427d611372ae66cb78b78ee2dc4e9920769ea4226e0ba9093f13734c618698f1186c48770f15743c47b0cb274648b9132488484a788f9a62649f1864f4aaa5e13727e9aa023064cca19371754f46195b2c24bd0f16f2c2156648554f113e26c8aac647c48c25d614045548f93d12240465b0643c26c39a6e21e26e8aa862ae16e50cc295d1375845395758c9e8a1a1e458918c319222c4f4aa9572ac59c9c93e47c9bb161573c49e8aa9631973c49f2c25bc3886d16e0ee4e9a62ae14eb193f13e5bc6985d23e5ca2e09f4b49190129a32e9a95d16328656d2116f2e46188b96f2b69c8d909f2b2a88da97f2865449a96d4a426d3309cade1a6c189c9864cd2f03c8b7294a8862a6e19a1b4692ea1f4335350b955429cb50f60cd4d499614484ba96f10148c6492918f25a9984d91727c564c48ee1e2618a09334fd4f0aca2e1a614e65a7e2c64a4998f650c5b8bb90116e57c64afe2ac3249a92d2c6ab8668693641d5555850d1392665444fcc92865344e9632fe30aad96112d2024bc9ca2e13325e86983352544c59152de45c25cb91a53c420d7f53c25aada1e2029ea0612eb194f2b653448d5504f92a5656f4dc27d7525e25e418c316f4cc87887a064fcae8154a1a6e9a8ad8ba9814dc9f9332065bcaeac213a5549a88326630cae95962c07345c9a92d27a47d633061161dc449432ba55c4c8c948c978971574cc6190314323e9c8998c3206554bf90126ec58b784e8ee419562ea56caa91725e47c4e56f2e40da5c96e2724bc9092325a5050d0971551122064b84b202558d78894344e49509795612e9bb064543c89d2d4d1)
(br 102
(k 7 20 0x25e21a14ea6897a829f85516a2b49b9351374544e49721e4f422c9b8ce92f28269869a1a21a9c84d51f3c430a9b93f29e26e9eade48d171610a54f4868991b22e4b49332822b427a91a2a22e9aa0629e45992154558a7a721b4b789b04fc59294732a21728a89c98a2064089c8e213669845a7a2721729995a0ee22cb51391a63c44893727a584a888125d21)
(br 97
(k 8 20 0x43c3790651d1716143cd90795742acb50973c494803cf11dc59852c971723c43d242434778b796121e3c49494114e2c23b9211664341e2aa90d51c77a7e12a61d6309d14f20c9e894a1e22e434778b33c44347712152c345631643164b43e9692725f4298a78b29a8be92a2943b89c98a1225a84ea1a345031030911dd0110f2aa5f42b855a2a5683c8d914a4bc584911321c45c89d1170e65690f20640427456a7213a5a8979435bc4e439a5213a55440539434d3)
(k 9 27 0x14324216c438ef31625c9184b9064bc4a93926622e2d56f1354a481844a1a03b9224dc8b3224a45844592e7883990f12a4bc5a943206322788771124344b93e08b21e204239033644390d18a1dc659660971224792f04b93925247a6640c878810fa1049d097266484779632022545984aa1e5b8b49291123889485526e5683495b0de29c8192f0e64f427d3921e2b41e49a969206584810c22d427c9113a2de4f49493716a184378e213d45c868ad2dc43820c818a64f47792e6983d86986c8d2458ae8da3242784f8d91cc45c971b32669c827cd36141ccad20227e8783c48b89f16650c69b664051504cc5314e08314c3a9a650c87b6640479034d174dc8693f1e24e4a89151de48caeaaa1571748b87b12e6288b93f4d40d243c9d0aa5549b9231660ea3995907a2b43bc9a88b3642b42909b9b26882b9322244f9012543c49b92127e4e44e92313334c478c907522c808254691744c922242344a593329e5444a93921a24443c9d1b21a69f8a7aea324aa9014bc2a2b09370d35bc4d50d07a404314b68690d32943ea522521e48085213a878948b7a727881b4d314a448910d32d24c85d4ae9a62ea3694b21e6b49098509731468ab214325c4892a13a51c488d32c629cc290f2b299897992ce93614345c50d0d2024dcb195608b13e4185844fa6a2249109126c25d7508195b10310325d5729616c998b713643d3525e1a423c4f94a4e88109a8ef274b330a12e12e21c4d93516e45c5993a206a193730a5551509120655848c5526625245c9a8ad0f28a89aa9a2aa3e84b8ba2868192f0a791e1e48784195a2cca50218e24bcab8a714a1351749715a274453641229098a0ef644aa91723e4dcb194721e484398870813224d84b90322425cb70979365983693524420c4a5354342648f9550be50c3989710f1ec388c526e454438a712226c8b34cb9))))
(br 102
(br 177
(k 8 29 0x13f0a6ab8fe488c522a176b79931212ac388998f634c8d96b21e3b8488c315659c3d85317250c6990f11c2ac1ec9110431e3bac220c34c3f88124650c5c94d51c34c8d95d1665b88b95e0ee2364886d2a20ea908552b40ee1e24785694f24452a2e2dc50d614d423c23c8d94f2cc879350fa2bc8708b08b0e61747712250c4794e24247c9a96f4f426a54464a6e4ccb08ab0c91724e42ed4f1372acb310f4f445d431372825449e9330f11d44552118a0331fd3522c564d926c2468b843a365840d25288f484ba8b503c936a884d8bc95621cb087d30a2d45293910654499a6a0f62364d88324623ca743408a29e47c5690d4e491959135534ba84598a2d46149145c4190f2664f4990871570ac538ac8a523c5c88ba6a0fc3d8cf891132324d694b1e2434bca8614e2865e53515e26a05d171668d8b48b915e57cb088310e325210a515e264531172423148a8ee43d03)
(k 9 27 0xee909012ba4fc869672fe454a188689b1722bab294d3220593145a9210a54358522a9c89791f176b982ed2325e4fd4712158451d0309c8ee878818a52860d4a893321e1545a8c52721168b961133454455851392a24cd3711747d3d1650f211720462cb321e50cb085512e9f97d172568979172369c992ab9830464543d8791764d43e8b910d26e1834e5332361dc970a1a2e48c9b1323364e4628870f6488485331b24191633647cc30b911708b1d4869854e48d8911920ea4c8da0c909714a298bb0fa2864d88b922242419165ac6196f5fc568295850c923e27a9c87b2ca8b8c2a2a26e5692f0a522a9989085d9216a51b04a25e4e55905288da2e4348b1171e4a89670c90fe4e4b38b94fd9b091314b306c8752ec5a8c51724d4c39690aa1e49f9022a22ea8b83153d2668da8e1234349e94d2c26f4b788ba6e47d0102ba4892f2664785d51c388b312355c4d43c8bb2b49f83e99213d23d0108f26457a06a784f45c9021729c9470d34bc4e459901314a792311712152c14d7b1062ac4dcc92c24042429b97648c578535232e66348094723eab8789374cc8b0a5a6e3c85c8c95445855d0ad0f24551b11725e0a38a78ea4ba7226c5c8811796d44c98a5fcae8c91574045d899b2a584918b0b4a46c51d5143421aa38a522a4bc26464a7a584a0aea10d2365cc7710650c918ab93d2e627a8d8c910645834d392cca5897902236a083aaa214a99aca0b227a5043692102ca2a9c85b9928b89c8b93142ec8113921c23d0115a2a81d52f2822e46494d0aa244438488a529a4f52330a27a8a8a095948451cc540d6d))
(br 97
(k 9 26 0x14b0974bcbe91527e0819e29788aa2e312b7897a1a9c8a5a522721570669ca9a5fc8a98b3065dcb295b66c4549485f2de5f4a888750c25c94a3e15e4546ca460975bcab94b122154478810f28085789110e344478b321a4fc7892110125c4e8b92523651b1670398ae20d3f2b4244c49152ba50c8f93527a4a459d6f12f37a9c95515a20c2fa8e1474d4818249474bca088aad22425793d10d0af0924ea7208345d2d1390bc9572aa9793d2969a9212d2a8823624a2e4345a97d26a9484e9753bc2723b97b1de2f97615e13d29a21c175852ec4fcb38975544c8868b213d2ac3b922117655291768695b2ae52c8f93d2aa3448b9670d14fd4716f2ea55ca5a0222e8792a2425687907d3c42024a85d09521a3490f1e25841dc910349064088091e1223c8869325a8948f121a2b44b89934c1568f8aa9471de29d230ef5f45990f2068a82cc4ba2a40c4d92f1de3448692d59425234d011061f4ab84ba8e1a45c8f11662ac5384b8af1664883890e28eb089492d4f41228b8b35544342e93621a4c98a12945c1a63885f1b24b4812065d477891166122788cb1410be4794aac89e820d0d26a1663d88f21c6989aa4216b47cef13913d21cb393f40c32c87b362b20f64e8f155c40d1b14f11b51c9f8b0aae3c42ed0d16696877ade1762bcb78ab16646c69a0228e25a2a2a396714755d2310128e8f8ab94f0fa9a8a6935272868ab9de24651c28e6592959cbb91f4fc698ee1661a951c87a0626c419212aa47c808af21a1a67794e08743c23a861321762487b0f221a578124bb1021ec3f9562e47882ed4f2d4538d30d35cc1fc4548d8ee4883644114e1dd611672b411c4894a0f11a64b4a589246c538ab0f2554a1936246106a79571723c4528b32e65845387910251ca589b1b334c5f05584764c20d670ab40c2451b0b31641b8bb08317c9d1552868782ec4e8922d42444d89d3c49487925a50c4183fa7e2b48f45d63)
(br 92
(br 104
(k 7 17 0x2fa5d8af0af1764dca393327c20c991660792748d9170e626a454af26c2ed5921e26a2742988a8da2648b16e04d06d2bd4f08b2ec124452062dc8792e04ea2a5e49089725a9a97d115594b690f29aba8970d5172363f90f04a0da4588314321c2989c91e0e22286910222a3e94d25a174d9)
(k 9 29 0xa18b7a2e4bc2ed230e62042ec2ec22caf55cb18c916620445c9b28e2642cc7789c96e2649d0530da4f8175392aa4dca38b719227c550bb18c1b440c5990626651c8b82f27c4488113210320c7d0553244dd851ec22e58c7b117614d902c8971ec27cbb13696820caaa2e4cc2483b1470ae0bc4b80bc5d2ec2188b9364dc5513248a6a24213e28e6150309b45c544ab88a9a8b704a204ad12129a4b4a1ada0e23bc4f8810f21b21544b8bb0c63bc4f9472744484f897174274b715a5283884492e2449f86329640c778b310308e20c2065bc8d9332bca392e324d68ef21a3d88114a264c50830f62ec9b9472360f61f51726616c3497524621c1ec9d26e51c9f14c2e6389920f61f41c4484bd92326e51c9f0f2298b208b14c6303e9761fc0fa4e91646c0e87b12e0a6908790e20fc8f0530f60fcef07793a5984b9020a60fa48c9f1062cc9909926a4882a88108327c7789926c2444092915e554274551041f4b7091aa24fc485292725542742d9851029a8b704a5683684b95d26a388912aa2ce56836a064e4d908312e4e44d881132554c545447c4892f10f2ba94975115554a892d2464cc22caa9661224f820caa88b45cba91f2464cc2952d16621ca897623e1025685d26e164ba95512222a27227ca53c414a7797d11e27ca892d116244369552ec26a422a234cb0890a861750309716134c4d88909a1124089f0d26284596f06d09c8da298a7a7e26d1529a17440c4855512158c5f53909107425caa93f1066b49b8b7164c531216e6455d2bc4e42249f16e2645284d06a5cc1887d28e1e41065288f09a5cc2c8990da788b29765550d12323e58440899a862ba4cc3c90f17625c2096125a5295b26e5542684f9552724b49788f26655c9b99929a2945511540c2e90d36559))
(k 9 29 0x3da52564ae8199e2434b3a2e61cb78bb08e21c13520c3d8ba50c3888913609c5b80b8b706c3f05215450caaaba67c5d49d0ab83f0a6138e606650d1b45c2388758c4d494a3e0aba42a18964dc0874dd630ee20c5babe4bc0f120c9693d33e4849bac627e36458d172ee398625211a25f4c98521e250c3f2a225cb392f236b586240be458970b601a2e11c438710951b4c396f0f63444e86f48a97659c138472fa544c396f10e4b543078a6a4e48a95d2825bc574b70da32c6889d1324f43315913a8f93760c12f435392ee60cb79611220972ae1d9432b24b4b08291229086c9922422425f4b3a52644489355742525bac61bb485370d110d129484bb22a5bc97a360ae25c41a7e27e5ec4f93733e106979832debfa6613e0e60e69b96326655cc48aa1966c8b713f5744189104925e61cab9332ec2dc1142445d16e9087d1414fc4fd591b2788398d92743643992f112564248b72ba20c5d9a204192a5d8acaba2d42eca51e24045b49f2822750d07310d5549911712940444877132274bf95521a4bc4392110d2ba0e43688713a6489093d2a250c1c95d3329f82e88b9964888681e9152866448b1552645753f1a2aba369183e90d1322943149f12a12e1328084b30e4d49998313e4e4439160f6b383d8c9274bf84707b0e241846cc92fe658ad9672ca564a893d10e26aa189c9764fc978992360babf9773c503))))))))
(br 97
(br 76
(br 102
(k 8 26 0x26a3f8b6a361227894b0771352b478a5e246b18d315e47c4d42ac2c698a36236a389a9e23b8c50d226a5242487d4bc9182c82ad352b44284794a3c43e9028185e4b4a062369a959254254a19490ad45d0f044c974bc9d9092a258c578c522a47c919311a643d3910630a8f88fa7a5a8a71362bc534a50ad50ca08a1a265fc23e2ce899496153908143c5253102394e2c86d0ad0af21cbc88fa928a89f93d0ad4c43b94f5ec23c61cb52ea1fc578ab2821b44b89b0f65248788545c2a29f9390a21794fc6cafa50c4fd3b2825ec1654d1635d44f50f29213947d171494c42bd152542b458d670da134bc891a7a28e8a89e96522a9c9a329213687ae212329c4c4ad40c23e5693146c4ec1dccc91b1e25a8af09529c43c53136236a18ad4d4c70b99132865fc5798522e48d3f29e26a364418c54e4a88a7a3626d0d)
(br 137
(k 9 26 0x2545a8d3404a59691675549e85f29a48c988ef23e51cbe87789796f53c9191f16f51c29e96a962965ec5f4e43bd0902ad6f10e3145c8d90af4b4a8a5e579031025f4488b933625eaa971202a784ecc748c4bd5b13950c2de979a61722acb48d121a25c81a8e25a988a79311a2a58a59672622bc978639de8f863a12ac8819472e28d9350af12d25c554a6a0631ccd94129e057a1a9691718e809231034d498863a3e1a6a38968c21db34ea397b16650c6382fa9e47d1b10316a06d5b41184f282638ef18526a698528b52e453c5aa1a26a688c51ea9c8b3877a8e848760b90d659c9f1360b545c8f0b50da4b84994a1a63b8951a236415a338a517211e4244a9511c42b47f0ee47c428971360fc7796732630eb585bd7f2d63bc8f9232624245331c31c8b8918fe40d8b04ea5e4b413c9f2de48c8ba1a13a51cab5cc52c51c3d53912a4d440a8218eb794316f14a4783f9b20d928ea092d40c2ac598af244206568579561fc4089e13a31c244ab2d45bc51cab12231c970a896a1fcb9057903504504c716a364a8a1a2b62140fe5448f93e56d7f13d2445688f1471654bd0309f2bc2744f94f23e5dc9188111e51d7109736445c5cd472466385c92328e434c289518a294a08b39561dc51d1711e13a4889a827a1a254b513131d396645dcb89472822f29884946c4b431cb513d29414d171312bca188ba5e4d42b44185698e1b47a97215a8d9a69f846c5f53125a4bc4184fd0321246c972d446cab07f3bcd7)
(br 151
(k 9 33 0x7793d26a3d44d8b313e3445590d2ee6895b2aa53ca89850b22041788f25210e214194409726989f95622e1656f0878851225549d1a6ab84d94f3143bc6b14a2de2ac5d0f22544c4ad8af23e50cc29391ea4ec8094f206554b896a29e86b6a0fe40c528a710626c698af2b27882544c485212da84a94a6c86d4b792943c8694f2a2a38878a51562e4c28871a21e2698af26a3d4628598b92062763287f15e2acb687a90a3145287aa2e2449d06554413a5c8f51662549490d53c7d0d92de11714e579290fe51c150af55c2b48f2960fa788789220bc7704f50321a4b4d91a226c568b52521e416615a559412aa3446c8a721aaca7e0fe1e44890216a878538a516a7888690f2ae2456d09fa525fcb494127251cba8acada5f48f9572b65549a903292694d304d8ad564868d11665c821e4397d30a11c3387718a294b4ab245c8193512a344868579665e4d2aee0a52bca48d29a6848424aa9352b4b993d2740d127e4e8815bc4a84e8fe15e50ca39734a44e4ab09f3c44fcd33d44344e8f12e61e494a9eb384a9ae10e1b20bc788d726a274b886ba1a345b52921ae17c988fa51c1369896f28e45d0f2a234c0bd0946c16a579511723148495727e51c53cd91311728d8434b5156294279351226b853caf1fc53c9f8f12da4ec848d75cc1662985a9728783c50f26c46ca79a216a7a859852c8734429d7313140c1a2b78f22448491b11b53c9d09493e3bc9a8f12361365c8af2123d4d312406553c4921e13ea896d0b956453cd72124ecb982e4d10c2194850ba4f43b88f1021723449a95609d2043b94e27e34c3084911e1dc578a708715e689ea1726286c8852941c49a959206244788a71ea20c1f46b94a3c843cb92a213f4ec4f896a1e244a890920c3c5350b940c40c9f95114a4247a8a613e6b88f2d497)
(br 158
(k 9 31 0x13929a0d20e25787b12623c2d4ab2364d42c89d8620e2688e60692d41c90a29c46cc504f08531c4783126a1c40f4b9832ab22ac418d71ccd905a95e7a82c8832943644785f10631c5686388f15a9c86caa207a528591fc36823c5996b2ae9f88785aa7e8b9351de3448a89120613127e5392915e26a5688f10f2cc6893a27647c8b8aba1e454d31291a24b884aa215947c529772de50c1a24285394a23d2316543c52487a76102989510a55d434555080a620ca5288f14e20c1fcad25447ca5939206114a48a52d452464d4d45c4c53514d08a0f43693b13a4c45682d26a5b452a5214913d0906c94e23c3889f25cc70a685f53ca88a728e6342cd0926225c544d746c790910915e4f110f05688329623d290fe5aca8a7e214408c528e22e19c6b9830ee5a95722a34c314ef122246818578b3a7e544a193b2ae5248f9352ac0da919e23446b10f10f2e26048096320635ca3a3627c2f8d31352744b8c990f0f635c80ace4ec4a44fa923bc688578851312b2236254812d412a5a96730a4fc8091b5342c86d29210a3489b1a22745541cc9cab24c49d95a0812d5291550b407698a6a08a1fd0931c4a431cb51ae2442b51b1b228e6988d94e4fc8f08aaf21145a8ef0b51c44e9e24385a95714e62d4722e4fcaa9832865dcb6957296246a79b53162ea8a9512121430e21656f4ec9c98e21245cd329222a9a825455a76988d3a1e0ab12a23ca38b307e29c5285931c87a3e34e4c49d92e2aa254429a20d105a6390f2bc2c626a6b94f3641ccaf08f2444b8b52a25246990946c069122164baa463d496ae24d4f111b3145d)
(br 165
(k 8 22 0x2ae19c779431e229c2b4d31662b4d325a56cb693b29e40c5c8f10953647aa2e16a3c4a186d10a2cca490f26a2e45d1a20ee604a68651363445286c9512020e52d0fe1b4c709f98e34d1f05697340c3c53523e4885686d0fa23c5388528e3451b13a09218e50d291ea554ad94f0d120243ce79b51264fcd3a3e2444c45253b29e3456f1291fc4d498a061ea344598fa21e8d85a8b309f1664e94312a2366c896aae1666889a89aa52534d387f10f40c53d2d15945c8f859a366385a86391b1940e87f1a63d46889b15a4786617129459d652aa274429151ea204f10f1129204369490fa2547a8d1144790d918e4b868892544b291527264cb39632123d459d0f0934ed3f1490c74fd1f11b1f446d0125a0c74fc5984da1e34c7791f35e1ed290ad136364a713129218e688ef2122443f8971a621e8192d5643bc3396711f4fc948d32b65244b87f2861a21fcb8a1e4b42b51b1eac688d94f3c487)
(k 9 32 0x15125a2e69193f22a1b4c70b54342c813e6390e29caf0c72aeb18b8ad69f863a92604bb88fada2b6a089b18a14f0d94fca4aae4b4ad90d2de1f49505a98e848a7a6a0674fd291570fc5bc4fd1f4ec4ecc19412a25ecad86718d55cd38f108748c81afe27253c7b03993f48d431432d640c9f8b1a4647c84a8e0f121cf559c0af25494a7e2ce8f9431ac59c28e63843a1a31a818f148c8a94926a60c7f13b09d8ca968af25c16a3c48a93526281820c5693926a4394909547c2552914a2ce3c90922a4c4c70c096aab86b13e20648881b0677853c5a91518a3485914a1568090d2723d4948ad45c50cd30f51752e629c3d8bab2260c8b93915a2768f943254948f143c4c412d4f2de3148a9510b28d88684fd0d03496a8d89f2725b43e8f51562944289b15a43c952523c44b9ae0528f222e568d12bc6b8ef28e16a86845c9f08651c6b88325a1e4d911e55c0825a8419b229453d010da14e194a486d27216a4a8b29a22b414e948a3a064e44d94a3c8949516044fd1531c4b44fcb52a255c568948c70f2294ad863a0617450c6b095365231514341e46c9294c4558fe2625247a9572862d44c4a49292aa55c7a92a8783d90f2ae0598850b227c17b0a424529554e48a89ca62524c713914a2d84a8a516a47a3e2442bc9717228623e1490af2546b9474fc3f8970f6948ef2d46881ccb50b515a8a89c90a16a9889da9226281842923344454328b543c5545aa5a0822d4a893125a4544192a638399032723447a91e09a48c68929434434c506524412a6389712210a454488d12cc8690314e6c90e1de10e43c77a5222e358949725042e93925a40c8f9a6032972172969412724a487031294ad9551ea2525a90f3c559))))))
(br 64
(br 120
(k 8 30 0x1294fd3f21e13c9f13f1545585f2c60741746b1495441fcb31295a43d59123604227c4906b1564782488225246c932d44d8a709092f0ce3594a0692d45299a19a14a629a608711ea489a8e21748785299a1049e89312126cbb042a1e35c418a493e334790710f2434aa813e979ea4a4b191517653cb691b52453d9715b6a42cd8312f26c4a459a7a176524528b31361063ca424e81ea3c8bb10e2143893a2c840cc525e1949d85d08da925a89d22a7043152325a4d43c84e94a0f21a4ae9153824d49192d6249115917629c9e8cd13614a174b28871065995518e4344f8488b2454d9)
(br 108
(k 8 25 0x2cc4d46dca58da2142a842a2a1363582ec9b44cb90cd2ac23c6594a14a4a8369a210e2548993a5644553d019c792948686109e26c488ab0d12ec4d4cd2aa12a8a86394e14a6988684fa6a2968a91f10f2cc558a52e4830a513613c2e88712a344538db93a2ac17cb946c13e5c8ab20235c5393d206334b98d1122978a7ac24fc6384891b4d4438930a558c46d011ae13a41a7a1063346514112a594a388348c19a8090f23621c6b89314c15c7712326c18e3c8ab10e4f88daaa2368f819c4ec2b4f48f94125e1b4248ab09e08491f22e9e93a614498771044d8650791ec4785d10e5384aa2a09547c5297618e26a4e9a20a712a9e89b0ee56ca787f0a534c6b88709e4348a8ab1769482144987d21c584a706a27c2a84bd512364a4791552ac2cd1323e2944d5152e58b)
(br 128
(k 7 22 0x5252f21d2909558c52d2d04f154a882d08216627c2e82d196104791590f249855897334b514926c348a702911e4b44189717632c5a94a11e1ac4a8bb13e2c8528b525216a4b4973140b346d4911b4c48f93514e2ac46c6925a4883c85da5229cd30da2464bc8f85aa524c4969512ce0d21e49506945431ca893e0ca4a46d10f2cc66535206568558ad22a4d42c8b3159524d1)
(k 9 34 0x15615a26d5112e22a9a8368be45c8783693e0ba1044d8aa2942087f246574a191b5442f89303a51c8798d0c52ca1f47790d20643929021c9f19c8d9171941c57309f3d427c90a2a19d194544391ea62c8da2621e2ec7a83d10640c6b1511ec14c850832a20b62b95a10a27cb309f206242429560872b42e91e294b508a8ae29449849a363c8206a8ab246c4281e9150ad3d426c8552c8481bcad4842a8484c5890aa220c2a93e214b287b0825a82a88525c0d625c8d93f0445d10f11e2864f8671061ac1e8f22cc10a3c8692064a4359a90720da8a89084653829d4929413c3d43911e1349d93114a8998e07920c2520c42691508e4c49b206106358932b42f897a1e10a1643390e1cc19c9721a13621c4b9760f229c4b88f2265284192118e314b391710e5a9a614a27a4c4b525a4bc8f88526a1848a84d0da314be8bb0ad0872cc4786b07329c19c9f04196a1fc1e85911e215211360ad0e48b81d13e5d8790d31342e9721611e4698bb05953c9d0d312a1744b896a1e23c5d8d22424c497859ac26689e95923e4d41a4b525a20c5d841115544ab0b508219a5585918a2943c83590f10e44c9887925a5444e8b5584490c291f1554854928e1364f42a86f1ae604bb9130ae485351151b445469097a92484c50b94fc25ea489d14953cc097745d1b0a527643c3298511e214484d30ba25c5dc4790f23627a598492fa15a1ac392d45443694d0ba27c5989b0ca5ca124896908a95a2ca5c84e9132ec4242e4bb4bc22a5cb221742b4424a493a4bc790f52aa46c2e9850d24d48aa7a13a1e45692a27a27ab28f5564d1))))
(br 52
(br 144
(k 8 30 0x3bc4293927e4344b87796ab78871361dec28d704a20cb92ea1a62c28193f45422a5d84295a154419850b92c69497508712e5a85c84a1e42e8948ad294c70aa9152b43c88504a1749f11514a524819220b530a2ac4197246c578972ea40cb089156c3c4528ee15a4a85c89713a18e2753b1ae34c9784ecc71a64542e93e2ec919130da56c4a9ea07a93a2acb90f54a45386395a1b4288931593bc6591b0a62543b92f30a8f819c4f88f2749c8af19629c10a4e8e22443b8950e42e44d8831ae4bc8f8770b5122a782e51f28656ca79b52c26142092d2825a43c9152b42e4f10ad4a41e416abe95a174418d73d44d0a7a2a6689d9410551792ec3c8f50fe25cda9a12761c83d0af2143884d0b219c569a21562b49c89d1a62365a856a2a29c668f514a2927887925230859d5b23e31c94a121492724a864c9140c3c4ef0cd44c2449f08f2b4638569a23d4236489ae4249d85f0b54a53d)
(br 108
(k 8 22 0x8521cc70da32c2e86b0412543f88330a1e429c650ae9852149b0653443b82748092a2e4ab085156668344b91f43445398322e2ac6694127a1748f9294543443b8f10da4e43c82749532c3f88314e13a3e89c99a19c3d9152ca5781171dc712ac9488f0fe24caa90310e27c3349709492aae9650cd4544d97613d2742749895522a6544189729e2ec951361dc9116704bace3b8788949961644793e08e11e4f8ba0ee8988d847a06668479130fe26c8780842c8ae42847913664104329410f21dc3f897334c7020cab09723c0acc75343289b254a5)
(k 9 33 0x4e45a83f86713a23c4b93e46c27c529761764283f86315a2ecc28852b21741d09d0f514a1ac4187f0ca2b49f23645c5905693eae881879136174628851b420626c9d10e1ad0d1490da4c49d86518a3d44d91523647c949a609d44cb39592c60ca2264d9a623c2ec6b09b174206568d7136438428631e42b4b50b527cef05388f1945544a99522a568568c22924d83c94a0ca6292222627c27c6b23618c34c870aaa5e4c50305d0b248827539254b48e22ce10a2e49f352584198818821031e4558bb15e2786b0450452748709d31427c7796a57446c26c87434272628e213b524910af053d2f21c9d16429e6295b12e3d42e48522a2ec948ab0f2369e216a46c4a8ad11e5941743588f12a5291f03c94a94913156434770790c22b4128852ca2ca5c84d22a59c9d90d3442bc368ad2ce47ca49612ca4549d93114e34c629390f24a4868a54041ea3689d23e4c4418312e48512e1dc3d49b09a1674e49fa522ac5383294a2bc275750b9454a489484d22a44c579751ac3088aad21ea2ec950a492a2e8b28a70da624ae9692924ec989390b92140f5292aa1541144b94a2bc4a8611e44a42140947902529487aca1292157d1495342e4390ad13410a4e4b917427c56a262ac578955642944e88f1062b41c9290b921cba9691562bc2e8951c42943590d2aa524389293c40e24e85c90a2b43b8952d45a48794b2ca454a491f15e8098e0c515e44c2e9171061dc4d8970da1064a879244254a52962b42acbb21e2721c4a489522645c9693123e4ec9d09d23c45d1b09534415a44c358972762bc5d9a915646cc491f27223c5394914a2748512a63840c914043445f0794a53d09ea462e229221c5d87916a8189515a2bc244ab4bc8f878a7231cb490d3341564884d2ea1e44b4c71ea2943bc9d18a27e8d96519a4a509)))
(br 82
(k 9 36 0xbb0c74e4b90af1a652c318b50b211cb915e29c4193924229e4a44e55b23e4bc8d9660339e2b38970c67a8388b21ea2481048796627c851364e8d70b30e216442ab210f2cc5304e89f214c710313e1e2699de3c831c792b46588f09b1a60712761648531c6b06718e2ec8d88f2b63b84f98a09d4e413a3393530a242b0a9247c1e51b156214478ad0ee5649108193926a32c8d8f29e821e4e8911e48d8af17625c628c70ee84834c4b82089340c8d88f1612444d93a18e5d869b121a6089592d20119724e9852ba25d090d62b46b87713b4f42fa2609f44c358290f517231c4b8d705cab647ca193129246cb79471ae3bd570f534c7928218e5383591e13ec28cb15a2ca1655cc118d72ce20ca59210c72b4b914e2527a89f2824283d5654241663c8cb12e23c4f9290d63e829c79079564908ee0d66293d0940971264843b8f2244f10d635c478bb0388d62485915a44c848c214e0430ce3b86f10a47c62879524ac87f0773c4419392c22acb490d21231c1299a0b92b243cb49490b908c34d13594bc8a70ca24443d3d0c74241e49ea761e2668490f13145d11b15e4e4558c50f24a845c4f4568f248d1b23e4b4b389f2724d4b08ab4042440de4886715b26250ca787f23e3982e9761f45782e8b319649a3659c4195d12e0970ae35c790731ac288bb1a61fc97833926948c29292144d83388527c0f2a59470de1fc4d93910a4e859848a9e166668c29614d4a189d136214f113512a46c28852d170a250c1986b27647c418e617c4e89f1a64788988525e5c81582f84f442922669a11761246b94746c614f105912a34c4faea25c1268d85329e1f46584912a2144f94732635c4b90f2ce4ec792721e225c4f93a13a06523c7f10a558ad8632e503015a021fc3b82b8f20ca5c85c8616842149f0611365d8274590f2404878bb15627cac8b90ee0d62b8ce10a788af31cd9)
(br 22
(k 8 31 0x52cb90a63d4b29661844d8a71ae51c3345c9e234c5d8af12e1221225a89718cb484da720f52e46d0790b22bc3e8651c48493d0b54046283687915e3149483c96606220c598551ea1942e85d936122559721de1ea36a121222cc244b519a90840c910521047a97d2ca2bc9495a04e97220c2998a1946986b1ea1ea3c8bb0ba1e25788f19a2c82d4910ca2b4610f11763d4710b34045102a89b07a14cae8652e45684e96a4d4909090c24f4668af1564044b8a731c2e44190f0524246b8bb0920bc29921196194628711362b46686120222817253c2c85517648a6a29c3e93d15e274aa9b20932064e45d8a226c568ef11e29c4b8ab18e4a4228d91dc868164898bb0aa0da1c42a8ad2120a42490d4e43b88f0d61745109d1144d96915522a4b4a68450d6484598ab2e42e4578ad07a59c4d8c729a154790ad614454d91151f416725e44caf2744790315a2ec228d925ab286526a25cd1)
(br 60
(k 8 35 0x13f16a4e809f25c1109a13e2d88f08329c498ba1f426cd316612614c438511ae18c2096a1269487a87f0ce3c43991b20643c4f93a2368a9720512d46b87719629c4b8422466892923e45ca787b226104b69591261f4ae9035948a86888a5342a9350d61943b82114e25caf05989f2725bca787310623ca89210b218c3685517427d3d1e22bc4b8a70821dc4e92226a8088a89a89f174d90388688672cc698f522a4849d16a0625382109d3c46b90a2da23c7a95a13629c7a96512e2bc6384510a2b4cd11b25417439)
(br 46
(k 8 36 0x4d17925e2464285511e594d91a631c4b829c4890a4d41a87f04a23c20c9b1b434cc52e42e4598fa1b23154f0b91443081666c85908a594628c72e4711032ec8a836427624898935584b32421641c9224e478897212434638bb334114d796510a1229a8d90ca29c8a8d318e4f8f50ee4f48086c8650da1c4639353445780e45527e4b421893302564209310fa1fc1487327a1ec2b8854e42ecd902a9061f49f8c2194d112d43c2ed1b0c726c6b851cab4040aa5d91b23c598a721a25c2c891254242499031ae34c5d91b15e18c19c24c438878ca2bc9c9660671344f27a4884892e42453c12221c8997223c650b94241f48513d48453c908e227a8a85c8a63d46993e1662284b8c227e6389c92a2362ac59a021dcb5)
(k 9 31 0x42922788b918e172228611a23d43288a8d90978aa424a8915654d68c511519444c712ea31a7a82c8714843088a9224e8114848e22448086529224c3096a2a215122a664188b51225cb2a184809392425684882298e3bc819130aa3695b21a164558412925d4388f116a1fc489724046c8229a202a628930ca1846b0d93343345589d22a166274d92522e41dcef15519a35c4f94940c2745a8cd2522b46121a1ea2b4d104f13a344498e231c4782451510a4a44fc2bcb3314808d90af25e6884295a10a7a84e8c243413a2024f83a114b50d93342d47121c46c5c85c93a34c808cd18e1225a8369b23d4868d144c0c24547a9612921c4ba93a3c4ac8cd15a2d494a4215a0ca2bc3089318e3c43b96a334948f518a364868d11ad7d08b82e44f13f4e48d8af2828996312f5541cc450b189f2e44790e1848787a8713c451cb192913e43c3090931445cbb22a4e80ca8181e896a26274c71152ecb91a62bc3095a1a244d3d09f0ca4fc818d30e20da4d85f21e104ba9490924243f89315e3c4628d609f2065549c87f25a564558b32e43e83109e44c3b93d0c223cb5044cb1889ade53c9d0ca1cc6395921a6890a404424b19391721dc2747d11e24c4f9590d6454d90f1335650bb0910924c49f9bd077296505152b65d4c08f55f4d68428b25642722bd7d0b2808b518a3342446b92127a58c2087d46c3890d32a4a495))))))))
(br 151
(br 105
(k 9 27 0x4791b40cb510329c36853089a06568899124e444cbb16e19a4f4f12523642922045545d91b2250322630a11e8995b26e968a89372b44dd290534e440ccd2e42265d85649da5a524948c52249ca1a11713d33444cbb18a21c45ca728e4093605c8a518aac89d0ea22e9d90240caa93948415a5c93d26e4a44d8d92bc2aa2245296d106524b92527a84e90d0ca4f425cad1032d4244af12621a6689b2ce55c538b715545c435371e24853510312e031ade2650329ca388726e4a46c8b715e3d44da624d4af10a52c8193112e524a389109121c26e1ec99224408818ba16a3e88313626e484c51311ea538438c52942949e97b0af654ac862922574a58991024ccb99473c44c48b9b2226224bb0c54349f0cd292614b487d15e26c4f89910e45cb393916e1b2265131174ecac89689da921328f9652b619a90866a361369a8aa9b24c53704c84d94a9889f09e4e4b393b16e5657313f2925952904fa527a84c887048b26574f508723c6c8b993a594948531292944a4274f54e421c4893609b4c466a363261224da6e102242529765c8294b9434b30ac9222b41d51b2d216a2948911b574969990be8b8b0a334b39592cc3357316e23c4b9391652723d43687513ecc8a89394dc46d3d0b32ec44a921ea635291b251cb7a120398990da568c52ea52456c8f8714ec4e456a262e659894a8e276aa8294ad28e4d9722763149488728e2044187513e2d45293d1572cc9d1390af93b2e4bb9352b53705cae28d8cc849ab22b24d89d25227c3a91b27a5d85a84f4b52b4529291132ecb28c510e20c4f85da8e15a294c38872762cc629572962153704c8c52e44f88f15d4a45d8ad0b92d5394242cc5d89497298844c9d9724c4aa8750ca20c4fa1a2ca26c4a4a53c4ef)
(br 93
(br 132
(k 7 15 0x2045a92613a898b33bc224770b95c43bc9f19227a5240ba1c8b35247789e09eac834a7a5a92d10a6880e4852ea5255d0b91710e625c4789f0ee072a78d72d464a421de52846c569de365411512ca4845686927a184389750752ea689411b2b68598ef17213c4e82e48514f4844496a0973bc9b8d710e2045d0852b491)
(br 137
(k 8 23 0xaf93e4dd350a51724c49a9392b616e578bba862029b96f28e8695516f266db8b68b917b3245ec7712a1a4988912be204aa93a09cada47c9eaf62ac5c9312be564aab0e14a16f5652d0d91725dcbe97114a5d54f26a56ca094345c5f4ef0d113d11e272868455bc9a8b72821a22dd331deae81b2325370931de5caf651cb796d544544434771354dc779172cc4d412a21c778333062ad711ae4dca396f3643bd850b32a22d44ead24044c50d0a51de6484b94714a5ca3653d0d2864d4ac9690d23342a9312aa21aae8911431224ccb917d286578c38750ee9693d1770552e4a388954461c4988912266cc18b915e4c49a92d18326aaa95d46c089544873365cca193327a2364e8ab57c2e6bbb160ee4f56f16f45d03)
(k 9 26 0x5c91b32a5049084f51b364cd13e4b455c890cd3c46885c9220ad61c488ea0b9564a488954446c564ad21a48448b4a1592e46c8d1112294278ef13e2549b09b1a22dc4f8a50ee2b4af06d21a244c90752824f4649211a22257512d10aaa93513a10e4d44d49d04e9a22b42247894911b5b494868a02288d904e90e6484aab20832b4910512e4af01d4692545c8631de27c64936087544be9020871c4448610d218c408770871d42bd9303a8e24a85c8892140a4910af2b4a510313e48cac88913646c2286923c46c49849a2e5b81b28d8b326a3c4ba94a1c49c8692420ee6495106c8e240c6495e067294b70b323c0ee6c9032b415ad39731e24e49a95924410a598ad15e5c99a02a85b0a660d3510a5c88319a10a5982bc933443b82449f25c2441665c90a1de4497506a1dc9b09108c2447511b1724f46c9290e2404318ab9e22244894a1a22ae7889125403e9224f9292e4598750ee254391754f0890891a420651c7782e9664346882a93e45cb29722748089516ea78544b90e22244091b13a24808919c932e45b8710920ce21c971e25548689527a4044889e1a25453903e87153c4a8850c229e4090109d3449e85591245c3b84e8d22dc510711d413aab8912942cd292d40ee498631b21cc8d8ad16a2ba2a22428d92a19a868ab252998bd89e0eeb684a87745c1e25795126e5bc9490f50c14a86ae625a4843b9cb16a12a999730d9435590279025c85689b29e564338972ea294bd85297512d2e493306172a88b71432d4318ab906779ae1b20ab2bc9510a0ce4dcad2520ef2e46896a1352bc3390321a528ab8d120440c6445294f364868b9a921b2778cf95619a4b85a9a22dc6b937048aea9192946c09e5c8710912aa9c96914a2045b92927531)))
(br 87
(br 89
(k 8 25 0x9f864a923d4ac9550a4a361921f84ca2e149324750b920c172c493e26e46d0164c46caa8652021d45289f2449a821c1ec9926a53c9995764c4895a4842e4d110f0852b49d0b921e6c88089d90a4d4a4883266294648b929e868cd90d4c421a6498514f2e43b8a72aa26c7a9132fa13c2e4910f52d40e45a9a21174a43a8279262448995a10a4aabac68670764fcac8270fe48c4189314a29cd987a88e10d55c9896b2f63b8ac9b327a8b9130a721c56d0f1091ea94855d5d157365330b9252294878a727a42453c2e529624244f559c5248692115a594899174dd3911b0215491369b8492fa1ecc90932e42e4a7266192808830a54343e84d98a21e5a83a88d95a4a99a05246c8993b11b344488aca6217253c4a913132a889895a1224e868a7a2ee998ae88759d03)
(br 104
(k 9 32 0x192272324832865243c88910e36407b1d49d2ba1b2ca8b710a56427d3143416a4f89d2e411320c59d3305516cc49312744c50308e15c2984496a5741ec6b0ee2dc510891744e42d4b92de424ac93126a1fcae8850d215c358b704193a2dc1d85725cad06515940c8782484ba725c95726426489a3605693a5747716e21c81a4608644c9ca6e07aaf65645a8bd95a27864a2e0fa5ec9f07d40c9983a87111213a4c84fc9d2b45c83b17b2dc9706515a46c42a0213a66c2381d55526a2e49714f0ec61d3310d6942e5851172dc2d5371092b2b28c38b73d53924c2dc8b832a6e40cb384910e1dc359590ae25c9503c895274898930d22644fcab91746c48c9f04e95a4044991313e2789c9554341214dca193321e2bab215aae83d8991265744f8b721e4cc4b9724d8b89211924a9591125249982d0fa4349697d34a4d4b295505532459dab12645c9f87a87e36539041939254aaa76056cf54e4aa92a44d5d2362922bab3a0626a3d4ac8890752763649a89d8ca4c85525c1d44487d2423d4b515d206555310b896a8486484f86d2242248316a364b90c915722e3249d87d2069c943292264848279b213226c4491325c50d31274ab)
(br 79
(k 9 27 0x2de26aa18388449722b4c29771ea2144e8a5192cca8655425c912829f8a1ada27ec590929e2ba50c9f8490ae59cc592915628639a7615d04c4fd43434614448ab3243993d1ea2742649717224449a7e21c4d85c8890ca9b88689962c2ce39a6a5ac5645bd515ec3261ec528450e23244e9ab12626c9d8b28e6b7a2e07b2e55d29e89826c2950d44ca88298670ba2d44c96b2522e53f2f64d42950f29e2d844ca892d2b2554bf9430ce2e53f262424a789326e918948c90734ec9185b0ab1727a90929e47d2117f05d0971ecae8330e6a7848a7e29ed393d2262544182b93612a5595f14f3260f61567aaba5641dcad27a0f54854915d15c5653f0b615a4d83b9b212208c6c93d15a224908790b64b83ba462ba4248359c2244b8b90ab2645689a9b204f32541121244d74cc276b788719b35c8f87727a1cc8792126a53c4fc9195529e59c908ab0f6264879ea788224628b553c648732861e28b89d8c95dc569010ad2642756d05f2443145a96f5644346b16d2424ccaf8c90c95bcab0ab099192cba2615a4ec44841a9e1ccbf841a662445596f0be5c87884b94f2e4930b94c503)
(k 9 34 0x15a9a93b0ea2a2aa8c530a214b79c12b28184f1ae13a25c831b20fa20c910ad4fc20d3d1032ac20c20c80a1a264c191209916e4b8d91924dcab8a610320c9b8d710325d7b025d031ec9e8752f646c948d9112132244ab26e226648b70155031063db068b8898b6113236525032b235c5b853032a065b49927a4246b1332e261cbd8d934a172ae899a6a5a45552d0751ac40da733230ab790f2924fc558d710d45c9e92926ea18488aa8a7a06194b90894fc2251715a4d5210d91723143150126c7a8c9434c39592aa4f4a797b10e5749693310d40ca891b0559922648d97d2a2124ab9123d42ae4496a2066289a95a103264a70649562b42c82a9064c4878f52744cc792122666c82ad6f4dc324628899b22b49b13b4a40c91ec43a06488b7955272334f10225334348b8f52aa35c8489b48477052a023645c9031923d49e864a424e456841922918628448a791340c9e933324669090753642749b1332b4425211ea4984d81f4bd926126a7a1a0e2a2e5749f90144ca89992f6524c19562aa4e8871ea19b64c8baae27645cf107111224c4e9771e23d4ab94f4d44d4809512aa53d43093484352808f548c3649a86ca7299824d3543c1e23a8cd29e4cc80a061b224cae9232065683d44714a0ca2246b9571ac4d852a363644e8a70fe3143b8ad10e488484ab21a1834848191f2a24a49e8f52f218a45cad8652fe5c4489430fa3d46b92953cac8488b278931067274668ad20c95))))
(br 108
(k 9 25 0x40d1327642409345cb3a6ab38f65dca59432624eca7a06668ef16527445d372aa4a4ad06499a53c46d354cc1cc9b10327c40c24d1743c24c9a92e1128688104c55535a654a889f2ea818559952ca8685d22e09144ca784526209691727219caaa9e62c6b8f643c5593e3345383684f8aa56a6a2ca15a9a8ca1265284346d26c2242750309aa065688193b26246d3f1030faa78a793e1372ac4f8ad25c2b46b89f2944fc8d9362062065391726e51c5293f12ea59de5c84e487a6a262818970d22142e9a20a764cb983349316943c2492d29e9a9570734349d95913b4cc4d4d108da6a33886a722ae4348518b21eb38668aba362e49a91345c44c848a5252ae89e9550cd10e45d1315612cae95918b10e9490d1a24ec5c88493b5cc16cab96719a4ec5c90d0ae1fc899364cd3f04e91b5449c95d2b24d45384051b1015f4aea6215a4c5550cd19286853d352ea5944f8a52e42e4d105d1011014c4a52aa2aa8993913e43d3d40cb3)
(br 102
(k 9 21 0x1ae4fcb49432921dc418595447889992e1343a85a898a1e0932269aa3626a4ccab099a6a26c7f09125c9520215662846cab0b6a924fc4fcab0aa16f26446cab102b98b9b46069314f11371e49305c573634b907f11b1cca793f26c43c2e51b60c594808ad10f2e49e93750c25440a268b8879920f212e0e625c45d1b2643186b9852ba4849a9025a8b28ca12a808314b6861332404770c520ca507311b2049b0991b43c4a704fc35d1b1dc9920218c1c495102484ab09913609a2986b9022d45397216e2e4529928688b899951174b28b711e53c5399926e26c99ada57c791495c4bb9511724894f0528e613c5b8710ea53c4a8b226a56880a268d88d9332acb4814961d1b2ce4d48ba9e4ec5596d2262769b9922364fd0d0a890f2e41cd1b2ca5649ba9211b2caa4a1e2ac8993b2a2505010914cc1fd691062b48109f9724049b93b29e544435334e44fc528b92e243cac87d0f23145a949102849662922ac27aa38218ee5fc8097313146c5cd4f0aa12223c792d49095111b0499225a94e1565c85302ad9933a4c9310c248421d890b95e42ad690f2404ad13b1728782947712243414a55a765dc2c88723653c5c9922360a8b0a3294126a5cc46d4f32446d012622f29e8544b9204294809734344f4950899925690f2cd03)
(br 90
(br 85
(k 8 23 0x44c124a88891cc2e53f2b2b9878a422cd331136ec38ab659caa94332a29d970d72261589f88621a2f84cc89a7e848389330b91ae90a76038a269fa7a12606ba42ac9b714a274868b330e2dca3a66bd8998205334844a9231664dcaa94755c44c204890be2ccde9bb159614ca8a3a7a2dc909372ae3f82093d0ee4d43f83f91744c59d3b1092cc7789513f26627c4a92e4dcad04b89f1de48c730565ec9e96f16e4dc59a6213f2de9894726e12a5acb29692be51cd287710a5bcaea262cc8ba3610d44c5cd090992123f9010d70fe5c81587f55c35d7b1331841723fade2e69d88992a1ae7893162c16f3163885697251d3f0be15d1c51b1132cc5f4431594b451d670b34ec25445d131124e85ca428182250927211740c4b9724dcab8909374ecd10544ae8ba9ae55c3b8b314a9087f2ca6349e93928e99913139344f5)
(br 89
(k 8 22 0x8d82949d29253c4d4a48a52e22aeb9a3645d4b01cd1b2e20e64ea121f4a795564cac84257d4e44cc2b51b44c2952907f21e7a8a4aba0e68683f8851734e48985290e4d4869171575549b9310a745cae88507a2954934e6641952915d4e4968a8aaa0ca9893726a8784cc7316c2e632a362361fc4f9652a244caa97f10e45d4f2e446c52ca51294ed0113d20246c26e4ea1e2b4d104b29e5944397725a45cb38a793d44c5f5591a213a9993b043a6244ca795543503)
(k 9 31 0x14709507aa7e61c811de2ea529230fe40cf125a1ea2943a9311224e87910f424204ad0814043064b96e21a3bc879032ae244568f5212254990810a52647a8a7098902488792122066891e09e1e2266868ca2b44e84b9333d4434d108f4245393e03b98b1cc809314fca58b710e4ec8495d21e4344cd214a416c4b49f8ad25c3c87a93527245c568e6102e295712160c5448907127448840c8126a274988491121a4a710a276244a79352ca2b4899231323384c9171fc224575292942048f02b9022942b50318c29c2050343427c409a25c87442649ca62488b9a922de9d9372ce5642650d252122348898fa1024484a9ae13e7886ba2e1e253921040ace14e2664b89d84eafa819373164f84ba2e13e2b47f0ad23c45c4f13343425c51d0311e35c5310355c8d8a389714e56c9b9512ce45c948d743c4497212e10e23c4e972224d11332dc2966884b86889f2e5331222650914b13d43c9984f9a22a29b9293d47b09f07f07a4f9472721f4428ad1124b89d14f5d49b844c9f4d44fd570a8a7e7789fa2e05d53d1b2e427d0f10f1de9884849f4342e42e4a393e2b4318a727a4c5031570ef2061d42f94716e56c8791708a4093225229c9e90d1de104308891321d4a51131de45c909291121f420c448ef24227c5394a3b81cc991025f42051b13e4a44e49140411213e329721fc8d90327a1dcf10992664a85c881097224309310f21a44e53b041a1a819a21a220446c688a726e12e40ab6524a383d03d27c17ca50d15d4266b8af61729085ca1e84848843c4fc972e49f14952c1744c8672a2424479231dc13e4b9174840970e644cb927c9ca6613725cd107f11743c953d493)))
(k 9 35 0x930d25c84f89b23623c4394f09b1ec9e8832444087506294e428770410ba26c5c94a10e20c8793b24624c4492a0ce0c52248d89535c5298b2ac326419332dc2867789b0e643c9d8ab0ee2043c89526414a4849f89112a4b9ea11304f0ce27c930c620cb91021e44a87505950926a434ab9660854cc2b4499171de214992e444d551cc2e42044b8334cca50529723149b09714a44c569351a25584089b2aa2b44a8a7aae5b82ac7707727c538ad3242dc4fa6206e17353c4d97d1124a4a89653261725b8c510e3254b30648c998ab0754244c4a52de21a324438b744c4d4aa8c96942de89a8e1352e4a390925c78a360672ccab93728e554b892111209e688998d21d43b88116e0cc55c8712a13e8b9ea1171672a27a93e2144d8b72ca1d45288109b2542143c865149294b2813d651a2848b2ace1724c4f50be9ea9a91712a598a190e3242cc5c8c9136224408b714a62a1e4e82ce43459cb327a89947236524ab93113129c2ad6f10d147294ab8771025245398a4844c4951e24e88991e14a4b8649a213a4395914712e1c48b967266484ab93aa784109e4ec628418ba12e528a384492e3c82aada1ac2748987914a18c8786511327c931130f2b983db0a20428eb29a2022a6a59c34a264849d96d32a1e4ad06493a48815422899274408d12da2948f07b02aa9e4ecae94932a224c29170ba294931a22048514e14f594999660910d24f89914eac868a622acb940c04f9064b9722dc2f85293211ec593d09f26c3b88112a14a1031030b652c848ad24c9f23655c9b8ef16718c87844c9f15a418898e617c90818c9321c1ec970511de1683c91e21e4d8a7842a066481c49f294b910210f24cb705ca6a2143a90927a244688a515a3d43b8814c4344408898fa26c2e4f52521223983a89e2dc2288794a5984e4b32549d062a264dc688b31362b4484c90b34c47a8972b21ac2e8b92ac7f)))))))
(br 79
(br 137
(br 105
(k 7 21 0xa3847a7e31c275352aa6144d4b50af3d4ad21212e3e8c526431c348c51364085a90e07a5c44d8c524426e4c43e96a2045d05a922b085a97611f4249b94a0fe09e4c8792c2424138b0ae219cb308516a1a4599032e24d42d5310af2442ccc51768090d)
(br 99
(k 8 25 0x2624c86910a2d42a85695a3492a4c44b91f28e29829a6a5d414c9c96a1122d9a209b2bcf504b95a28e5aa122622d44c9030aa4e81544d87314ca597527e23e7a89d2121744c9921320ea3c8429922043248907951c3f08516a2547a84d8e62726488923c10e13c8311e1fc8496b13a1743987907e3182bcd109fa8659ca390920c6b15108312d50c9f9230991cc6507e4ec9b9390329175949d8b513c9889a93151c3d48f23e554b90811231364b48f9720fe1f8852da172579012826285694a19c58c9f8808990d116a2646913a2469889b9ea29814c553242656713716b2bd1f14305f4dc172762c62729f8ce1a2a389f9470fe4ed0915113747c4244b99b0c55ac98ade19c1023985d0d625d3f1635b41cd3b14351c3f14340cab0d121229e2b84e99209a872cc93926252ca192314a5c87a8b9224bb)
(br 93
(k 8 26 0x2e4814855f0b56249685526225d3734e06b48433025d214dcd116621cd982752124c869712ba40c3389b8529316a4a586a50d6bc5456d0ea1851269a94324413a998c97545c50916347d4706a53151ca19de28605d2453310e0ce1996533e4049e849ade066a59312c613c2ea2e4cd8752de99969296266b190927aa38b18b91de51d1f0c90974849aa6ebb8112479014dc648d125a47caea461235bc2e5210912eab196520229e8f8b1a8651c204689611722ea3487f2c6a582bcb9574294808b940c2445c8b54b517)
(br 87
(k 9 31 0xab1961dc4384fc909673562ad6f15535c9ea760b6c589e96f58c32c1acab1060cea189b48c48d7b34e12eb5886a6a29e818b08b91a758c25a14a9ca9e2ac2d6558ee5540ee55a7a1562f81fb4e24653d3f13b1a265864d2d4344f4d75bc4ed3517b2c243491a862de808c9ace8b84057f4c44ece79bb2a253cc997b13f1566593d2621ecb5a3e16550c6584f2f640c8f8530ceaf80e6af94135ab394f31e4c44999b4cc27ea1850499a7e4848f95110e16d7f2c612a3443f86d12247c9e8f5242af89f93671cdd9cb36e65cc58b90f214caf9631cc0b8470b621c4f05324c4fcb19662662c69092d1ec48d7b19629a594a78b382b5655fc9e96305347cd394f2d24b53f2622ce86a724d450c53d6345c272b2ad625c9d81547b12a4fc4d82b49b196328b90569360c827a1a0322b42787b21a9c8b28462f61725693b24c18a4d87b1cc1a23995f1965acb291709564cab0aca2e2769e8ab06b534af95113f4cc8687a1336b4809392aa2949f9650cb45c9704f53f56421aaca721222e52d1595a45ad651995ec2d6acac62da4f56107327ea88dd8f52d6afb1221a265315bd37)
(k 8 26 0x2765bc330d24c4aaa8e16d031331cc2b82890e25c9f9720a7a1a4187793723e5441e83f8c545c20632a7e5c86709d13220c174349024b85c825d994fd0903d0e64dc438670810ea4b9a216121a818d1404b50f5051d354cc4b5031ea1062653f0ce5c84ca0214725c2f86b27e1cc8b88709720cb18a18ce6884990303d9336ec43537326298238c647c2f87327e5fc16a8b98f26248caf93307d1032e46285b0be21c9194b51c8f9060f63393a2796d28226659c9b88729a23c1ea1ae178f625c9f8770ca5a86b2440ce4c824d330fe6888f07b2444490a06740c43992102172102188a895a27450c910914f47a8772020970ee9983f3442cabf8ef4240c69987f28648c3d9a70c545c6713313b51c532d41ccc90b95ac479560812243c9030ab344a5843992314cb06598a1725a94a26c22e4b456a064c47795f23e59c1dc4e8c91720dc2b9bb21a1ecc9a6613c4fc48a6e2064784899621cb3)))))
(br 144
(br 132
(k 8 26 0x48c65ade22c4f0c91cc2d4628830ee69c538a52d623cb187f2141e48116321ca586b9260c92bcb30890852d59308118e4b96a24c5984d29648cbc97129e524a696d2ba5d4368892aa31429a5a94a24457972112314648ad15e31c4b8b30552e47793a16a2e4528ef1925d89b87911e274c283495a26c5b452c4f554274f509d15a09e3a90a1662465690e2aa648891726881b85acb925c5dc672ce1dc688c909367c4385dac635c2bd3f13315e3d8a707331c244538c912ec4823cbb3bc5d0c503496a2cc638af12e13d3714b2b4d3)
(br 122
(k 8 28 0x106102a186305459535a5c42e294899aa2be95d2049c96a1631753515e16a47c499232662bc3595d16625cd1156144368850690af31c3c8972541028aab25a4b09551262ac711661441c9a12824e4638a4a7a634bc9350b21e4f10b90af1ec49923067194288810932141a48b0af5046593f14e4485c84296a5d82665a8790d232c4585c95e6244a8ba06e44816a2e8f122a5c84d5f425cbb26a488224789392bc4987311625c538b913f1a4254aa8a70a220c6888f0665a4b510e172638b30f22d2ca8bb2740bb3449d1223a81f83a96711629e9493312e7893b32650c6588f1022cc224b927a27a5a84093a5280ce3896a2741987915e294ad04b9e214e9b8bb18e2b4d3)
(k 9 31 0x4889322e5ac9f8b328658ccf8bb0e65c4348c7206434ac886937252528710ea2545a807e32d23206cf9372ba788a885d9515acbd8f10a54a45ab121e221ca187b2744b8ad011d430ce5fc9c98e5ec498b32660be274568970ea9b8a1a1a6884a54b2464b4aa8b7a7e2865744a42945a8ba8b8ad13a2ec4ba9e4d40d2a7840afa8a8968a75440f2459de27e50c870c757c1fc1cc3c46b48c778a5926274578b18f62b44b8448ad14a5554326a12e8aa6e26e0fe9f9660ba20c5289d176204af85f0a62ce3395d1362b44585dc791ec9182f89e23c4dd6306629d3304b93553c8b97d2924e421d5f33648d032e42e42cc112408ad2e45acc958c4b813cb94cc53c930c7076c985993324469a3e2c65245751527a6342d93905585695e429353242bca512613726d9316f22a8194b0d132c1dd3308510e4343286d14a628c6ab211758cac93f2825444994b2064cc8a91614a5988192222a5382869b93f2d247c9e93320611425469154949490f22949d0ad25c40858c8918e22ce289b94e5b4ba83d9924543488f0692745842295a2de1664e94a0524897215103d8ca45ca793f22a2b4819024e44883d93a5c8b19a113a6883285d0ea23c9c94a2523b93d2d4174b09a60b91a64a4c987b26625c890ee23c638950722ac5848693712353c698ab0d34cc8f98a0f234cb30a698a5a86994d2921e4818ef156584408b516623c40cb92664e89b9634549e81e45ca9e4f57116313a659e29d8998568418f653c4fc9b95d15a544498252142b4790792d43a89c94a254af13364c2864dd33244172a788a96a29c778950ee2b44293d40c1e45c91e1064cc8199602f22c3f8ad13d1ec811770ad2bc3d90325c4cc0d25a87b14c4cc44a062068b89109123c6583da6e24c3c8b79030914ccb93c4d7)))
(br 158
(br 46
(k 8 25 0xbb0d226d37344d920621c4188f264599011ae15e9490912219f2bc488c732448d611021ae2442a8f526a52c819292243bca582b9222248493311e4fc818c729414a6393f1664b49993512a40ca59151de4c4478811942ac9488129640c8a8f615614a26cc729c2ec97023d3b294639030fe2044d8bb1ea424d305295e2ac2a88112e266848529a66284ecc52661b4778bb1ea5244d9353c422a244f51321392bc489561228485994e12e26a11eb79229881023c9224247a89aa92b084c88f34c244579b528669ca78699ea438479492de4d48b98b2124dcd710911f3d48193514e34cc71150915e49c89aa92788a794926a52c2a87b1024249f8a71393d5290ab10335d0108f294b5)
(k 9 25 0x5acd32064cc9c96329e1c45994a2d42b4d104ed29294c90972b222c9908314a1ec598ef28e204448a70a53649d0af1312cc9102653f4a4d704d49124647c8b8d118e5a8b315a4a48f0579a21b45c4b295a2246b8c914a4d84fcb518e2bc61cd31663bca4a1216a23c5292913226c648cb0830f44e4b306929c45cd73d443c0f44247f2cc4987311625c5ac6b96a266478598ad34c58c3d4d331d3705793a78863a623643c87f16620c4895e32c4782d4ab1b26b8930ea0d2628bb06c93b2bc9d0d91362b4244af20231c550af12e2ec3292918e1c4a51311172066b85298e274810808992bc488c51764485d8a793b2b266431c6703493131c9da864cc4982893a5788111e6886b94f1762cc9a89d1021e46c87b01526c4c88f3c413713a144af16a6895114e26e9f8a4a6a1564088f0453c4164b31174a414c419291391a4c714a7a92a0f248c9c8991ae27e578b1856a5a45ca58cb13f14e91a6e156818989372ec0632449b96a2ac4a8f514a1643489b1962244c8c915a4783449890f126578bb3642bc7a93f47c58c9b8ab15e47c5da1210f5743246b95d21e20298a7e156848a1a962ec8b8ef4a41161ea4189b2126889a92d50c3f9370c62124485d94a194628b9a020f62bc5699240cc70af045a7e7a94b24640c40cd71b232c5d9e235850c91a6253c479492965ac2cd3b1de48cb19810c61ec4797712e2eca597b53c7a8ef1a6525370b31a625c5d8c7106574a499921e84850d3125ad38204398c70b314c918954dc7a9310af69c4789d0ce20d1f048a62818578988d148c9d94b1762cc6990321e3d41664e5232c65249aa6ec58254448cb106578d320615e15e9fa4626c539e20cb2d65b42787b1765794716318ca58a715d4c4878405354ec4ec9b0c9a7e7a8196c9897296b3a862964fc3d94711e50cd30af1eaa48569de9482d50335c87))
(br 165
(k 9 24 0x5d83c966106638790c620ca19172b43f89326621e5d8529164d8970a50a52ca18cad26647c5d9a62244dc5d922176658528bb2742948f9e218e2948193322a274c90a518e1ac5998a10216f1e47887f2441c82149118a3483292a264568d12d431c1eca48a527e819350670f42069d88aa7e4a42750f20c22d1f1660e624c8193718e25c4883d9632be0f69893b0662061345d192328538ce07a2044d5030d2294338972b4206329663c822d0310e4cc9b8930e610e45cb31fc5d8a188b06913540c7b26624c5d9120f20f24195107926a6c87f27e0f2458b317624c9989126c24c818c726e20618e40cb51ec43849a8615a0ca6389756420c7f0c70bc2f8f11352244884c4ad05e5cc9b88aac26c8b190318c2b4638570ce5cc9b87f12e2447309916a458a488f1e22643f8c50ca1ec488988c64d88b976358988b516621ca192d11e0ca25c4d88308b24c59933176d78c0ada0f4aa8be8aeb2a59499935454d12e423e9f88b12e34c21cb32ca2f2968c918a4cc5d847d552dea48b08d129259469afa2c615a9b8d65740ce4cc7914e26e598c510e14e9f9720654fc5a8d34a509)
(br 172
(br 67
(k 8 22 0x2d621e6385ca7658440d0d4c4628f113128e9b881a822d651d8b0aaa629c99305a881264568bb14a245012a21634dc87aca13f12a9b89fac65c45f48aa920d94fd3110f57451c9fa8626e3150d0b1b0eb28b18d915a26cd713b53c77a5227e50c94af615a2ecc58f129e0ce22cb92762449f85a9063d44fc5c9310ea2b4948b5ac672c4fd3b11631c31c7b2bc4b83447b1e259c9f88b166878ef47c4542fea79725ac658b311e57c399031064788b0e655422543136096bd9632be5acc7053d991a263a3e35a1122e53f166294b6a5217153cf114f28ea087894e2e24e44054f0a195523e63ad62cca38a18ce136789630f132d670344530a72e478a7e2546593b26223c5da6e15e544314b91b24a4b2a1a2be7782d53f21257c9d94f1662b49898928227eae88132e23c539373d523)
(k 9 30 0x8b8932bc248833644cc8928e524809512522145687d2ac7790d21e4544788120610d0b54fc8a92d15a559030da5443388f00a43c3f87d0f64c85a9e229c224c50ab2442bcbb0349b2404538890c5244a50988832bc4098e16722e20481a9e4c4b3056a760d91cc8a90f1a450c344c710251d3113b1241125790a26e434639170f6174a38891fc6b8a1a663c44c4b314e15e628989761b2528579224d8948f121e5b4ba95d0b25a49c8ad11213f5f4a48bb18e8a8a52a27a863815cad03d9322b4d12525784d91615e24c4586325c2b4811121327a868a1240c204949510a204baca8f90f2464ccf5112364b90b91b2224a50a89721d44a8650af2941c9e21332e47a8811664e49d9310ee2142ca5795a25477a2a15e4e49f90305295e7884d11e14a63971165434458551021d4808390b91666884caaa2141ae40caa8a52e48922a2e83c4809091322142e8d912a1365298e3bc598d7206538578f117248852444878a7e528529de4cc8a90112910a4c90322e1664890d34c1668a84788a96540c651151261d4478d35bc638489324dc4c42e4a4a2a7a8178811ea398578d726e3b86b90a4e42042888522a0e43b8755742650d1292942944dcd715e80835c812b44c4951494241ec1743489a4349f99915e2044a8348271d4809a25a8364ad122204818f132c79))
(k 9 28 0x4e8653444186892623c3649987d292544a38830a25589989321a4497320648c48cca8753c48085d8af24448c818f521c0ae9b9360f623c2e92331c1ea5d88193f106a793b26623c6594a29c294b307309b9a22249995e544a394f10e29c599031ea4c83c8a48d2264b504484d9225798a13b14320c32d1f1deb193f31664cb585042b212b58a710a274488b530e5fd3f2c622c2c65790932c5c49da863bd2313f29e32d7b057a8631ca495123e4d43d9ea0b90ee1e9372c23d4689663d43589ba126ac0d86337e6ccd395f16a0cc45894a869f98f0f651c1ed631de4d47f13b25c4dc4ecb19470f6948671de6989496b12925a69a1e13b19c868ef0d651c808d10ee21cb58cb0cb53c4492d18a20c6c8970599b224432c58cb33c44fcab0ab5bc19c1549d344196118ad0d64b4599012d69b8a7a1a57804b48d4f23e5fc388990ce578f531c16a998f614329e224b996b0f651d3b0af20cc997b0c62cc9986c94a1fc4dcf513f2449b063a3e8792a0671eab190f45d6704c43b8f515a5a89b13725c4889311e1ec40ccb041996264d9254648b914322cd7))))))
(br 160
(br 102
(k 9 27 0x9322a44c5686720259c91864aba4c41ec42839254ac9690488da1224a8450924cc579b2144524810833c4848c51374e44fc264a38811222cc5d8971a644d372922e6264b595f0d74f4bc856a7e2f6a39912ca8d88d99214746c35d7d4cc26e49ac2292789394d43495728659c5389728e20c4fc898ee4c8998d258435d4f0992c629cb08632da2ec184b312a918999e24ecc49591025a44dcab97329e4fc4aa92236125012724c50d10d0b6af613286a6e1cc7a9592de52ca799d212574b393f13f1a4788830fe4e49d8405372e6132a78b393d29ea396104aa7e528254d9236568bb0ac9e228e184ba9b2ae856a122c228eae99214f3242644aa8e1327890117686a4628e1b2425372de5649d9490d95748692310a3d53131c56c8a856ac2166899770a1a8e35cb097316155ca48691668d808331d232f218ea19152ceb18b2a2652c579332be2cd3d1755b43226c856a020b348cc92d22646b94953c53d3b0ba92a26a528d727e2bc29e51d352b4b08850ad166488baa020c2ae84cab2434454811352eaa4a6281850cad8a48ee2f2a795704cb42868f52ba2042b653c9928e2ec434f11eab2850ca4932204b38d745431c8d98b29e44cab95d10259cad11b192c8a6a1155ecad80d53f58c5ecc18b1a864fcbb87746c2dea7aea15a236ad9490bb53c4553916639859ace2c6ac84e56334c3645587b12259c5d8d328660c9a94744c4fca49ea9b89b86ba3631ccd98d1a61a6b68adade1a4809594f458d3b0d90529b2455011363524c98129a4f44f55d2da202ba8568f11c47a8392528f5574c909b4342946c85d8ad2ea4a8f521a5644cb2215d1b539081202244c548d1702447512e53cb7a2a2948d8324914d434cf50a219253c4b91b12a3490d022cf514a5d935292788092599ea3244a90a14a324c71591ea578b71152044d4ad18a42521)
(br 137
(br 108
(k 8 24 0x4c852d1713b4fc4296626ec093312e27eae811d3f40c5549babe27e4045cd5532c5d445d3553c106639de18e106599a218e46c48898a6a6049995d2bc6d431d174e42bc5751735c272639032a2a38854e4ad95f29e4f47798126a5744b8d329640c9988bac218e9694710346c705551aeb288d93325a5d49b86726a18e4a89a95e1de4d97d04494a559552a223cbb06d18e114a588529e1644d4b313a26c3b8ef27a2c69c96713f2bc2ac9ba664ec2ed2332427e6395b17653c4a94734e28e9996127a5b45952d2362fa9889ca6e112a88918a3aba4c5551611612949b8bea625545551b3024cca3880aa222e9ea6a12a2aa638a54ecad)
(k 9 33 0x20611b40c15a81a663b9310b48d112a5951b14a4e498a6e1663447f0b331440c870c92dc1224b43e8a540cb9a2e1171969f8c9afe2dc68a6e4d46b89face5aca1a022744dd692be56c9d93d10d544848b3886a2e4e4a18b7122969211376043449093f2764d5332620c7b2a5d4b19352f24f5370ab1ae2b448b022aa5b9832125ac4cd2146c46ca78648ab45d0309f94aae95e21a45c1f4488872624e503296a3859c404aaa7629e8185596745cb591b2bca584a98a51c5b90925c0ab344a393a4dcaf848a062d221ca50f522ecc848b1228e45c2d2a38870e6484bd8bea2e688d704b912294b490122e4cd3704494a2c8cda1a23c9511b13528e4348d9212742bc38a061ac46c8709d23c23c91133214344f5136242529921a24dcb314727a554b295111e22e80ab21354dcae8295613164dd172661a28d9472b456d092ec4246dc2248490662caf93328e4844895513a5d899056c9d1568496922e2dcb3091314810bb1391325984ca2e51cae844ac22064d501212434d30b70c953c6887f10e35c559470bb45cbe90d2ce4fc4c8c511b2ccef12313615e15a4a95620219c5b8971a62bc9884d84a956214698ef27a5288309d0c25684fd17246a38568da4c84a8a5087274a386b1062c88d92d2ec7a851c4dd1b13a26489089564969310c56650909d1474d44f5211032728b9010b22424fc5b93911e8699208f2029a9591354e49d9230da135264950a52747a85298a27e9895d0a533284845c892365d89ea423883a84d90a4ec9b83a92e2741fc96ada3249091b2621546044c9314d41a44f425ab4889404ae97d332485950995b44f55913a4e49892a2427a9a22b20ad224b28d316612a2955965462c849432965d8f52aa20c1a49d14b3140da5690910a3144e88094a25c114b715640c99204c7))
(br 67
(k 9 28 0x1ec5d53127257d4f30615132456d7d2aa4044893d13f4c4b08f14ec4b4989de3d48489d9ae0fe5795b55cc98f536235c4093f262364778acac659c2b23c563346454630bdaae4b89898e242242ac89312e3988a8fa2ea8084e5212aa5646c965202324628ef2c635d4305da42554869652724546c90113269a6e26ea384e831cab9a226e7a89ba1a2ec8183445513a1925289109d192568f11321322745289119258cbf8471962ec599b2a787a8d6276ae95e0a898e2753f26c29eb38404af40cb095d4f44fc5daf62069885da8e1372ecc09393324c4a395d2c2848529313bd2313f2fa4e477901176424a3961286a582248a9634dc9c9010fa5d47794712135c12e4fc689472c2ba8812ba2b5310954b4b394b4d42620b309940d752554f102122a589b14935cae8a58819ae9a89e9de0d758d830ef1268490d07503aa12648850933140fe848ad2942058312a50cbc89b1ae4b49a8349e29089e90351d1b)
(br 53
(k 8 22 0x8d94916e31ca195f11b52c789670cb4ec4c88b95e31446d3721a15a6893913748c14a8b9ea4ed1728e5247788116e4dc5d93521a1752bc48cba93d26e629552962ec8a91b3c416e529360d72bcad04fccb3647790d16e1c4ac8814c429a55857a62688a38ad1063149a8d122e4e4c70a593d2462449ba2e2b4f51311173642c86c9ae29c368f528e2b4308850f620ca58c526495077a362f69ba120c726e58c8493b4f48d923272434819921e23143d445d5728657c1d44e4a51ae9b91b16f13b56d3f2bc12246c6387b2bc478f51563c4a70649234ecb687f2963d47795923625cb704893911635c868ada365288515b40ca586d2ec2ec8105d56f2765fc8d93927e4a9a212235c6495a34c2ec5792304495a2144b84498a244658812469b8d742521)
(br 132
(k 6 15 0x2a9164e8b3089204ba8cb0ca215372964cc3bc6398a13a2cd3f0c535c0aa4e8c512e35c5694d18109d2ecb7826cc72b45bd3f09125c244ef05992240aaa1765344090a208a5)
(br 122
(k 8 23 0x9e25cd104a0ccaf18e2cc228a716e3c42248108929434431ca52ba5d8409ae0bb2746593d1225e4638d11a4ac88ba6a529764493f27227e1128ba462421c82da4d5213449fa6e1769983452126a52cd4890ac69e9510bb11226645cd114e2dc9d0448e26b8176529123081a4751375f4ae9232b24fc308a715e8a8558c720459814a9c88b292578732962144781c4a52ec3d8811332cc910f10bb5f4528b24a84481764493a4a94b1a623ccc9612762ccad0ab2644544e94b1ae48c9e9350b2988c9)
(k 9 28 0x53d49091274ca8450525a43125a4d7292274891555b4294610559124e44f0892b456cd11021122946909e8ad88d9895bc5b86526a3149c8e295aa795e1ae8a93310313cc927a13c53d6d2b64cca894d2fa648d71a62de7895d0e22044b9b90a513a20549195214689b509d0828a8528cea2a56d6908922a4cc7795d36a3453913d2b53b0244af18e4e45b8a71566289b0925f4348d122a295590ba8aa93b27e564b39a32c650d174dc3649e8ef15a4542646ca6e4344088f2362aa4f4332167654d92bc59a9e294c708313b5546588f0e2ba85693a14a7888b9752065d82b5154e52309e9b256c8696910d0bc9693224fcc193b126579754047889e9765fd4f04f4834ed59272969470558b31765549c8852ba276568a695540caf0af4547792215a9983bc539b22dca48a689910a2ea6c834ab226e3e89ba8e6884ca021765347794740c2bc4508094a598711592043bc8192227e454ad21a0755249d4c420c568a50721644b89e95d0891223c45e4b4aea5645e55516f5fca89150bb1654f15a5788a94d4e5210488f10e2574a89691031366caea554448b1ace4b43c5211174e4a389e96750c4f51b1024cd350294c72d2524908974ec9991b09ba2e4b44ec9e9592aa9091b14e4cc5982895531c409e21224e857a023bca398a0bb156364911362144987b0e623c868b709089b0ee5448a80fa2e1ccaf0c525c778bc9952665d9590b74f42ecd93c43649d95122a2dc499312042ec4088d9b25685689726646c4e478975106434559761f498848a921765ba6a0f16549e9552ea4549894d2fa15a3c457a361cc538850f623d030c521a2043987b10a0e4248819b223d011311e22666c86110a3149935c95056a621de5d88913b404788c522e4e4294b18ad48429e4aa7a58429d4328e4cd4b)))))))
(br 178
(br 43
(br 137
(k 9 25 0x15e3d45685592d294658bb2aa36454432d6f20619a8b8d727218a9b95b2be46c8f8599031321a24ba66137344648c70c752c52cef04c9de8d89ca0613229e8698a26e264438692123d45689d1a240ada22e20c8908c1c45686d1a23bc2291b1ea4d8688f51063144d8810ef2ec2047a8832b447c870af1ea31c6c95d2241ae8d933296172638cd4d42ac4c89b8bb2963a8f510d4cc9714310360c8d8892b657c9984ea3e48c5cc991ae2286394b206574af91b26618e8f90a2788f1322b4a895d2b62cc5c95e272818b729610262909139334648a793515657486a6626a2369babe26e6b846d4b1034ccd90af22e8f85c89c92e45cef1333d47b09b2ee2cc6b8f510221c5c88311725d3f0d115a25cae90918a2dca888f2662e4a584b9de1668d88d99220446c3f8a51668689693340c26c2ad3f0ad45c5b8b3192166a586b0c946c8f98e15a15a4d83f0ee4345995f1de424448a51561ec478c519247c9990316e4188b9ae1512b4648c51ae1ec8190d3346505fd2d31c4093519a61c4189711e18c5c95f12d2ccb384c8c718f4fc4b95d47c4fd3704ba6e59c0b29cad65748f83b95e4fc2aa9f8a619c4e54345c45d0d0b318e47caf95b18a50c4789714a7784e5371de5d896a1223e4b48d93930a314ad9710d25744b88f206334868b71764d50111f4ccd3)
(k 9 25 0x1927a8528d31de4c8579ae2b26c86b8b31364084c98a11f3bd0909940c2d4d10d311f31c8783d57715e8b8d7106344868aca0648c6b1770c724640c4250f16645c42825cb534447cc50c953c8089b90335d3d15a2e56713a0a52b26b90d0da4d46387b0819ae5c8b308d8d927257932172478d30b91392ccf50af34414a5c94f25c3d44c8d732431c5788f1a20a5564b326a568398b8ada43c9d01cd592ee53cb91773c4ae8d90975c440cc921e4042947d52c2946c89d25a4a4b08972e24cc47cc90d343c8d8b913352c6ba123c89f9932ba5244fd432064a49faae56cac85cb262ce6889714d25a8189fa525254f0c757c53d770d917252575091a7e524f50aaa7e15559d4f1a260c6997512e5251513752c15aac8c93bc53d3510335c8782aa9face35cba89717634c7794927a52d090599920a42b2344af2b43587b19629c418849de2744789721e8f89e8638b321e578d326a4351b21c2668d94b15a4f44d4b32d23d4ac8b909f94f4d45ccf52b234d170d34042648b93f48c8485693d2924d48a89aa062666b90f3240b353c408bb1e25249b89b1ae43ca514945c4c8975344348d8294aba4627a5697f1761368b94b2361ec4ba9e524b690f31c1e259869a2e52c999354e443966459773165644294a2d43587d1061665c85395a25c4c84c8f127a3993722e116699011492044e5331391929a90f47ccd))
(br 52
(br 137
(k 9 28 0x664779611924dc5c8ce2145a8f52d62941195d11e53cb38650851121645c8c94fcc70af22e6889c92e18e84868a960c751c5b9632b22ecb094b34c3d8c39932f64f4a793f0849a611e528af29e4f4648ab1a22ecc70f50c74dcb91390d131d5d16d5f431c9f8c5a7a45c9b8af2021323b94b16a3455947c16f6649f94d48c3d8d32c652d4313f26e27a77a360ef22e9f845cc72ce1ec8da6e2c69196d55420c4b841a9a212c58c5236408b489199235ca39432c68689f90d19261c5686d0ad5c46b9672729984e468a8e53c3688110e31cb38b91de45cac95515a4f5030c72da18e1245bb0a70431c770f216e5c82b4c7344bc9b50ad4dc52ca79372da4fd55081ab25359905f2065d82bc638ca1d4528ab18a8089e85ba964dc3453f1855545b501584614c7a362066b863d4f1b22e4cc8d72ce4e48b8d317652c5bc8f1672acad9230ad16a34441a7e2e2225610a79322e51b3bc58c5690126e274368c5176408132a193f2bc478b71a611e4e88118a26e5c9334352d)
(k 9 28 0x7a93f47c918d925a1165a9370ea43c8089904c8bb45c568c92ba15a2ce9f87aa722ec1acc911751c968408c94dcb90791dc47d0f236a5853d5d2bc998554a49391e5031591591e445c9b2662025792329a1745d8ab3443450904095529c809390da2644b88f16e26c568f535c424ef07788147c3589325a50c1dd1721e40c22e5d88512e14a8189496a3148488f0b53c4408c935c1de224a392d2de52c4989d4248189b22e9c8b193f0e62bd3703c98e16a849a216a3446588f1362eca49431323244e83ca2e7a8689094cc3441923329f8ca08d4f1de29d234f42bc53cb92ba50c295292023450d0a7a4656440d671a69693727e5a4ae8bb51c538b389198e8a856a7210159cb895d60ca484fcc709198eb3a3e21240d6305654331c4e9291e225c6992d1765249b14f159424564ad3bc53c40d595d440c919491de26c58d1f4f44a49ea1e29e40c77a360934dc59d0335c27446cb91ae8688d937176574a694927a45431d1f0b92c69490f52c292639ea4381c445c8114e0ab20c990ad324498569492e48da3e58420d0f2860f51322c6a7a2e4e4569611174f46ad674dc404569a60c753c8f95b26e156568aeab227eb086d1ea0bb2bac397527e40431d4f1925843251b13f272b18f54f523048cad31c4097129e5845247a9614dd1504ca3e20c4fc811921ec498d31b20e652445a6e15a24c419712c246ca7901192205151dc4fc15aa3ac662caf94f2ae454b68b9192818525474cc266a7973434cd))
(br 34
(br 137
(br 105
(k 7 25 0x4e4528a38ce20c19cbb0ef1b256a6aa3b0e6cc5d9512965c4ae95f2ce22e4095b0ad272819972e65347797222e4fc31d390fa2cc2b5850af14c46d3d0ee6051f0819722cccd1354342650108ba725447794b2f25c48d90321a6256d0cd98e7a896a1227243533)
(br 61
(k 7 23 0x266338832e44398f2ce5349e9372aa404968cb13732425c4dcaf3442e4c51032d41928696e26e59c4252d2cc51d3911b35c4d4568b72c643456cb904b9725b42f8d728e1fc428af19a224a68b527a314b0a06102aea2e2ce2ce5791713325d1f064a3616e9691f28e1fcef)
(k 9 24 0xc726422ec18971de344648568e62dc264c70b9314230f22f24e4a598e364a393f1ae3344b88308c848119925742cd35172528408b915e40c8d96a12631c8f9122365b48699608b841a5ac18c19262bc31cc92361197603fae64c93619215e25c3e91f1065c85cc9b15a19c6b90912e1d47a8b926420cc519617232c264c71a21e4b50bb15e39862ada21a2e4b30b70972d42e4b31361326c8408bb2b416e5c95e22e4dc730ad32c3156d24c4f11704d89e778d78c71fc5993311725a47c9c9332faad8c3827ab61961187f16a2725c909266688649370fe54413cb68ea20c9191711b51d0d04f2da3bc598c71363256707d0ea1842c8a50462e424c278832644e4730b72ec4d8b48b92b43246c99609e1925d8ad172298998c93157127e07313c45d6d1de46c9fa061333449189198e544969372f646c3646bc4f2da868b884f45c9f89c8a7b064fd0376c5c49a8b792e52c5997d1de10214c52842936638b89763068d89694d4342cc1fd672f643460d1b23e1262ec4d9ded989c8a7a5a4cc8d95f0d952d8727e21a2da8d93f2faad8869832364b5037142bc9f86d16e2949a8b313320451d0d0811326385c97627e848a39b22b6648408bb1a25bc9e93918e1474e4a88b948c4fd2d23eb88b688b89e14aa396b40d992744786394d20613640d4716e13f31cc929609931d3d0af35c20cd10b5172344544af27a2cc9310d46c4fc5c53d2ba14c5c95b47c46c9f9de16315a918d945c52c31d5126618e2990d1ae3453710322e434808d132c4fc294a3a0635c2ccaf0b931c1723196b58c2651f0b934415e998733243bc648c726e51c868cc8b92cc3a8d746c294a893f4043024e8a51f431cf54d42d240441818441604992c23442487d31214a44831d671ae1d4a890136435d094b465)))
(k 9 32 0xf129e1e83c53f07f15a6394721a3bd230af56c4b863a6e212878d712d286818849a61032646c8b546cae83110a1cca49290921c49c8b7166528c513a3c4b68810b3424648574b30aba364d49b95e3c4698b71e413f61caea125c45d8ad0849324d4528820828196d14e63859884a364cc919351de4d88086c90335cab95d1a631c5988f0d92ec9c89b18a2b44ea2e11b21e4492d2b62126b9030d7364578f12da324569231ac36447d091095bc9a9610d66883444fd1721e35cb51a60f4ae8bb08f98e264c91e27a87a85aa123c425cc72da274818b08f518e6884e85a082424c508da1262c638d126e3d49190e0825689e9e84383c420cb945c688bb0794d44f53314334cf512946c4a468a12087424ef09496b58cab95f28e4f49c84ba6a5b4bb87aa1e22e9b9b310e3bc8d8d622a07a5c8d32661e48490126c4fd0325aa585ccd71634d48f9692f26448788d88d93761c4c9c91aea48a4a9621ace82a2998d32928da8e48c14914d0d50c21a47d3531a43cc096d286ad87f10d26ab08a49631323c46c8814f4614a4a722d24d49e9492962da87ae218e2d4f521223ea6861c5b45b44c8fe29d232965c4879771ea4d4324a393553cc71a656ca490d26635d670b914f18109229e6c8b54f4b4939139246849771ea6388fab65245253321a35d5d0932ae29e0992b5572c6918d709b3d431d3912e2c65390f26626ebb88489e2e231ca894d1ae8d853a922ee8688d8a74d447cd34fc10253c5d9472c65c86396a35c3ea2a27e14e2653514705da7a9194b22ab1862aa2236a48a3a6643cb6a0616323e4c89a98e5cc4086510d3147a8b3047ac65a87a9725dc4d4bb04ca6e204ad0f110350c5c9ae17651c569432da4fc4ca9e1474dd4d05c8814d4a493957414f4d5632726c8a39430ca65c4d94f14f1e48a9891b25349f8c51722b4aea3627258c568d948c36448d6d27226e8f8f54f427a6c8d72da47d0145ccd))
(k 9 31 0x18e4dcf521a4b44b469a2e35c57896a0646c3e868a121ea292849352ba5c43d5171ae2dc818ad0809032aea79151021326b84c9ea3c4424895644cc2053720647cb909307f26c1e88520625c458d921e3c440c4e4b316e26c9d2021d44b5090c72654b1e4212638ad12952c628851723bc4e90d2064543e8d71b26485acb189aab63bd1f21a4b458d3713751c424d312950c6b851d2d2b24f503129212206a48ef2ea60c9b9351ae4351b21c35c4b8a895a214af26e25c3f9032662e47794b1062c66985ca7251c4e55511e1b25590907d3d42244187a95a5cc9d2642e42109d32c4344098a2dc1e456499172424b51950ad0ad1a26c859132b68f50d9564364d309d2142bc689122dc1f4b50993bc3bd0918a3a823d0316a1d4848850831f43989b0ee404aa93d05ca0626c59a7221c5b82b281a9e578a19ae22e9b88b89d47c2bd1b0b71728688d9de13625a59859a3e46c5b88f12d40c9e93321a4247a9a628851c9d1364dc4cc8195e13a8f9091ea4e4c944c10234c4d8999b243420caf1632cc9c8ef041ab26397215e31c3b91511e3d44594b16426c579e21562d5090c51d487889a0216a9e85c84595626cd10a712926c559153245d10f26e18e18eb99812ee55c788d710a2cc2e85690253c5cca78d30f21744b9370ce2cc4d97219480831c75365170b915a4e4f51034cc4cd610f516aae84053721e2b481ab2172a6909139139524c51635444d44cd032728984e49918e3c4808c94f428e9994943435c8b9011730b34dc6288b9722b56316d15b2650f135604a782d54744c51c9aa66166a690946ccd))))
(br 187
(br 52
(br 144
(k 9 31 0x1164887311e4349488107a92227434c4e95e294898489265a45b9290631552c60cc9d8e626ebf91307334c5289d2525c50912a5a84a98e0f61222bc63aaa18ebf8449022541225a8c744c1d5151552764a44091326cb88579ae1127a86394a568a499a0af50c899692ea12e2b5550b0abe564bcb062b2b68bd8a7a9a52c8b96b2921eab1857a8611e6b8a1ada5c4c4a7a2aa6989ba2a55c2bcac95729a53d1f2062361a235d091592b447903056a124e94b1615fcb8a6615a424ac88f2d231c5648111b35d2d11b3349497608b23615eb794d25a58cab97619a6980c6ac89d25a3d450c931ae124668d32ed1713747c2ed1320612e29c5b83308924c5291613ca59753426d4cf95f09a5e4ae89d2261744a48119a23c565152ec4dd6314f47c25cf5089345331372c23d4998af19a2fa638d122a2948195d25a5684597d040b4a3d4ba94936e34c4e96322a345332965548f96f19a1253f1292fe4b45241ecb519a6b91f22a9d82ec9d1026849d8ca8d721a1747aa52b882ec6b95513abd93b226654a685d21a2f2564a492d2ea554a685d14aa78d1164b90a79121d4638a70da5d42bd551551e44783a8651162e4555152c65249d09d18e8489992217231d130b929e1ac2e89111326cbb05c90a5bc8691535c6684282998e2ec568639362e422c8993a5299205c87b2d4b187925a1dcab93b1632bc2988f0932945b89b35c1cc4992234c6384dca194d35cac87329e1ea9493d23e1264e87a9a6334bb169172b884884089494a14a5c93f0f2244499ae1764e8cd0ea998224b19494ecac89d40cf1)
(br 129
(k 7 21 0x1335649d2e46c88512215a29ca54c42649513332c4ec4b98e226c28c914729a5d8c515e2d2364ae8f118a2246493b312564a58a705d2e575093171244628569722ec6b8ac84ca263146393f25412aba89d15a50c4895e2c287a5a132172ac93b13a46c4c4911312546b9614542ea40448a62254aa98552415a968a516935c8793f2c225aac95d0c753421cd314744c6594959c4b4aa8d713b52cab95d1b24048a9432928b8cd)
(k 9 29 0x5c4ad19251d132ae1ec878af12d4247a86983291629c409574c45c498a762ec43d4f2ea55489a7e184a58852762044783a9552ec27e5cc808e644cc715542458c8919223628e10256a7e43c5d88998e4b4b513f2e421e4fc9ba5a2665a887916b389e9ea6882e49732624c4f57b3022dc478bb0af15a4f57147c2ec57857a665647a93b1921b25c88795f2e622c5d95711253cc713134c78aba147175404951a228e5a85a94a2e41364c8a511629c438b918a6b89993b20232cae8aa9a6b3844c98ade3c4c08a530a534a19572baac8c943413f4f49b9a21321325788f26e4044089d15d2e5310b959c2e4f513f564488d74540c715e574a697d2e6684a19a2564478a714a2444e84e9729896727a26242447a3e34c86a92043a1eac93d1ea56ca590110f254658bb23635ca78ac94f1ae2ec9ea8621e4fc7a8d722c574c2a9221e59c6c4a7a9632d3b23e4cc49a523342aa44c5c8ad4fcb795b27a31c4d8bb2961ea2b46598b276254a59670c61268085da26126648499ae68c4ed7f3362264f5550204934f5832b61ea60c3354f2c211e34d5545424c5fd4f46c35c7a9591a614c668811b246cad961226b1a6e05692a46ccf93d29e59cd727618eb98b929618e0ea5da260bb122899a696852c899492ce58d4d34260c555152e255c9ea8633627e524a795b27a0a2a191b35c2bd012e633a694b913d21e5cc6314359c1e54b0bb3d4454d34a517023d5929e968b7a760e68b83997625ac183c9a6286438aca2a2868d84ec731a650d310d716a4545d93114c4fc931592628f826e5da5a2365751f0a518a9491514345c52d3b16331c264538bb4c53d04a89b344489551ae3644c8c50f62625c8c913b16f31c5d95923e59cbe95d0da62caf9472b42ed1744cef)))
(br 61
(br 100
(k 7 23 0x1724f44cc0e629a9e4ec4e8e62bc8a88218414c8513313d2104989e13a214791968487d0af2442bc4894b15a1e89a9b20b32bc538ba1ac29e598aba7652c8789d21c166578730ce5bcab94728643c8d90d0b931c4dac605693a554b1a4218e9a8a728e46d0309b1721728189144c252639ea0a710a40c8b28e18c3b88f1362b47788716e43c899ae15a1214d4539492cc89856a2a51c46d0311b1f4ba88d88a98e4dc990ba236868399223d4cd)
(br 46
(k 7 26 0x638b30793343b8cb0fa1ac4393d06135c1e87898a16aa3901113136248ef0b522c26c8f0ea1366887a8d71364a8338b50b92bc478631162547789b24421a578f11a223c4a8b218e8484d9121222e45793d28e6c8398af202364668951661d4a7)
(br 40
(k 9 23 0x5c9724e84898a116ac85307a164b393d2c61726684c90e18e4d8cb24223c80831c9b0ce484b706393a2447509b35c21c5a8cd1ae24c4584384d99a5c87518a27a4e84d50324424446d0318e1c44d89d19a345212bc2748b8ef21a3442c95520221c9485b9ae14c898c509940c478a198e1d431c9b25421c3a8b51ea3c4274b90b221e4984999a314478950f132c9091321a53c1b24391726a0ea2d47922618a658cd10a0438ee5aa1e0994f4731210cd1dd8d1350ee585631492541cc9b0f12c22e41e9ea4884990f1362e41e85913244cd10b52b2334264d91a223689903404b312d26216a5749992d0823129e85c88a02a428cd6542d5ad2b22a2262aaafa0aa2e4ef18519444c6689b2b23a83ca5213b0b445ccd17235cac8ef266262818668ea8a8a89ea1595f41d4794843d4488d122a3bc8189d11e4a840c448935e477881972206408cc89ba1e55c999032fa4c8bc8633028d88a88bae2296a398e3324f499b222e218e644879151ae45cb92424f5290af0914c489a0213a6582bd79344334898a7afa29e638892aa59c274cb27a46cd94d4ad)
(br 64
(k 8 33 0x19d4f27a6696321225446cb3202554878254879664341e5011cc1666690164443c629e22246581cc4896625c4245ca2622419c4b844a024a4952c60ce25d4704aa0286846d1723c254d70d716625c8b0b911624d2110f2063584b90f2dcb510115735ca71013442e4254cd15726c8694712e1ac8a88914e32c6b9b20795246c9470e213cb48972522248489b16e484628a72744c49b93b252554b08d125a55ca188911e2dc2e49b0b9164a394f212314338a713a3d49098e26a8a92945c3093d2a257c999670720ec319690b619c3b8592062fa40c9a93216a809090b922445c4491e1725b8cb14e2520ca4c9660ca1e4ef1a2099334479011121363c86b14e40cc70931362449d1130792b2164cd10a32c1e4d11123d44e891254ad)
(k 9 34 0x4544287d11e52c244989361224e9091032e44d48a99a22e2ccf50cd22e26a21d0335c1260628195e2244789122a35881a260452e4c51012541726b94b13a4cc8f8b318e3bca709d09e3bc4494b18e1125388f1b214c698f521e2448089b51c4d4899030a61944b8c715e22435848a2e1144c484a1e2e453ccd10151c266a3a1a0e640cd70989264a8899ea5a86685aa0625a8b8d11de0b44b46502d19553d1501b5153344e9131333324b59105910411c4f14f184172a78ca1bc3587911b18e4a8988cd0771843c8b32d40c25a92217244a6a22e454f52b423caa95e5bc8093522a2764f49b9364c84e9ea202278612061644b8770e21f44386c92a2028986399a35ca388b8cd0996442a9590c726a7789da1259c46d032ba13126c45c9a903226599a21c410331c8b8b3364578819ae2e66890922626eaca9e3d4ad03b932404aa88525a4cc4391314f2550d0950d915e5699615e448598599b23340a4951ae25c449220912bcc508198e3bc4a88b0c64cc8f8b328e1ea4e90118a32c4394e27615e669e20952246896e1494dcb78532361474d5031a213222c9d0cd2766389b9494241223c8af19a40c23c8498e4041c48713544c1e55d4c4264899ae11e31c598a712e2dc4e8870793450d10d2927896a3a86b9090c21648990d10a25c6388f2c626c4249d12a2dc40cd11ea29c1a2aa8ef22e50cce93b29e5c48191513635c7a8952da568cd08912521)))))
(br 105
(k 9 29 0xad1ea23d1308f1e42e8b721e4346288d99a3c42b417666a2e3145a89a98e1de3141cc4b98e3c53d16e19a5989ba1a298ac90e0848a616e14d131373347a9324cc868bb1e23647508995a3643e84c9310b731c5321a0a65a88940448a2e98a7a25ca193b0775bc8a8a19765449992911722c45d3516e2a24cc9bafe286b385c8b50d65bc5d885252ae88ba9216a27e5698e32e338598c50ce23c5a8851121ac4b88b16e1e23a8cd2528f85288a95a1dc638aa8ea3144f4b510a224ef06c9762cc668334ad2e43bcc710e2986c89122e3144c4ad0b34ec66a022aa86818e5fc45a7e55c999375644dccd16e8787a17626e12e8993116f4ec1e4f13bccd877a922248085ca1a43d5b08913623e2e43bc8910e2bc9bab62aa7884908f1223885c47894927a25c57a3e338538971363345988b1e23142e82209b2e43c87718e2cc4388b15e25c4e8f114c144b713519a3d45a8b713a5d846d5b08f2e48688b18e0492ecf12952111317257ca19570a62246386f14a2c2538af1131d42a24899a10e878bb16122e50d5913548503)
(br 89
(k 9 34 0x5784ca0605d1322b6848f52d44d83c93a2963c4a508d88f0f5870992bc484528aa90e8188ba2629e2e44d903334911031712362064c9222e4579753644f4c70222ae298544d92f2524ac90314e21c8984f032a361c4478b88ba4886c8a64a47a92a0a53643d15e574ab96b30e8d93b2fa31c264438ca1225a9551ea26cb087116e1d49486f13a25a1b25551b1ea0e64889fa6e1324d93313a0c29492a0952645a90213224440a1226e31c2651b13a4845309d3444dc5a89d16e1d43792914b2655b0d90b64795a1172128d97109618cad85782043745c98b663664a57b2e611e21c90b0612a45c6708d93d53c3a9310466388dabe11b31cef09522627853d3526221d031492b24c49eaae0b912c399b706e2bca5886a6e1bc338634ccbb15b15d15a2428d8792ce5554f29607a638f514f47c11e5da2607a2bc4387d2521d4a89752aa26a489b22ba2e4438a613344d0309109ea364344fd1f2664d43889b0750ee4794a3d41e4b90911f4cd32419a6c8c525a2d25a8d122e324a49352c2564564bb1312bcb6881a7626294861d3131d01)
(k 9 29 0x1732261544e8d90ea2942e88b90a4044498e10a64844cc922e25c94a36192628b896e286538434b94cc242299712bc0cd1cc9e8d116eb9a1e0ea2624dc2948aa7639856b063d4335131221372bc4e8a514e4844891321a9986310f2523c4b72542b42368692112260c2995e324529171de6b85c8a504c8d909914a6b8d11ea25c9895e52c5ca8624450c5a88f18c0ce3247310a61c1f8872ae1729b91f30623ca70245551cd3b16e1211ae5785299a14a5c89d12e27a8780ccd725416e6b94e21e9d8648c60909e22e4d713a2643d4952ae5a82d43189b1b20dc668c929c5c9229987891b2a22648a9312ae16ab08d1099334628328ce3644e86b9721723189721e819160b54551526622c950de23c60c3199a56c3b8324635bc2945d14312a1c8569221363344f0af2363586b9de0af50c4cc8b8c6118bd90e2423bc6386704f45c730484a780622cc18c605c1f85d0ce23c5b87709664c6391752c15e99abe14a56caf9332f60a508c4b0b9274344b719216e3b82e83621c4d81f8e689864d7b1de45c254b710e31c3986613553c4d53330631e6bae60cd2b24b490b363bc14caca2eab8319171de6cca88cd2b655cc991b5ac1a29993713329631d1b22e8785c91b0af4d4999212c23444849d12132446c2999a12a274b540cbb09d09b8d92ce9986f0c6204b98f1254a58a509d102364a588940c08f16e9a8bb2b21e49515e6b9011924342945ba263142264a8972b450ca70ad16a3444e8c515e3d5170af2b229c43d6714a18c8b88747ccb)))))
(br 61
(br 205
(br 102
(k 8 21 0x989010ee2cc6ca36b18af1725c489a6656464a1a2c6a68d31570ba6443991b18a2cc57a0620651c9ba7a3d450c9ba2a29226c4c9430e62c2b589730651d0f1031312ae869091a62928782d5311ea314a794958440d511e24dd3b13128e4553913929a26eb795b1a640cb89692ae5744dd4745c13d58c535434dcc716359c2d45989b0912544588b8d218a6b8349021642864b91b14f1a622c819224e42c883085324b90b51725b8648972bc22a5c84d2be624bc86122e5a4288752723249e8952b41ae408c942521)
(br 137
(k 8 23 0x16f16f13268a6e2e434435a1a57c344b70d14cc434b39665786105aa66204cf9631cc4e53109b9672bc6588112a24c478b747c434d716f1ae45c670569a25c47a8c52aa35c488950c62048f92e15e6c8d1a8e26e2025549693d2cc9894330621ac78b5b0e2d64b8d712134435d7128e8d82dd330b546d5d02445ca66a39511b22629c847abe1cc5789ca422626b8b325a59cbe91b40c4eca79473bc22e5d4b195f11e47ca38af2e47a87716a46c5993316e434d3)
(k 9 24 0x4d8879664046c93323e18e4c8579a22b4488ef09ba3e244a19493265bd550b3a527a859a2a2ae555030ab9de15d5542bcb518a2aa4d89b9ea6391508fb064e4ae84f0c65bcd19731361cca18d345c244448489923d45d05d4cc2cc4cc4e95e15e8482e8aa2664d84e8b528e2dc5593315a968968d668896a069e8454c71092ba689172063bd1b0689031592446c8f22baaa84c8b910234c84891292b889d0d113a4dca18ab0d6778a7a1a3d53112d2622363c445c5c916524b38b71923c92926e3bc8689e903364d710f0d106945cb52065648691b0911e45b81d47331c4cc8b91b25a1d45b9e222e53899a521643d4689121228087893216629ca79b213140c78881a362dc4d8931de6b82d5752b22cc7790313a31cc512926e47c9991b22e40c488b513a35c9895a2c629e638b30d118a364a799311645c658b716a18c5987d1229690359c950ad1266487715647c771721a4599092742148b2bc5544dcba9921dcaea3623c156648672362364e8ad2124488109d18a46c2bcb92444a89d8579a27a8949433bc2ba46d4310626c569ae05c9162ea4e8771663d4af45c2b42866b91b15a5c8951022449713909d2e503099a121ae7a9671662663c86ba2e4b44253b11b40c9493903b2121a28b832966434818d709d1dc3595e1512526b8912de18c8d90313a1025686b1a25c96a1921362a2648c0a1257496ac661c53d6f11f1922124d90617113658d3b50c30ea19633268b8811290b1a9eb79512be3bc102b1a6e22c8f88f05911f64c970812ccb90692868d8544b940cc70489721720912556326e46cb88a195735c8196a1ea4987a9662063a858c6b98a4d82e56312655c244b321a5bc47cc70f240caf03a9ea2bc5c93a7884ec2b53929a5249ea3e46c3a8910914244d91718a22e3c4af11f05d2e4b534d21)))
(br 46
(k 8 25 0x929e8650a61dc7a82918e484308438930b925c690b94a4b511321e6885901796a3c863a122246985988b97235c4b87718a31caf0d1081156248c50b21a46388940443c5790121235ca393d12e2acd9055ac253c4b85c95e1943b85c9ea45424521097314cd08911e2cc4387917252c8799218e1e42e4af0ab32431cf10b925c2e4cd1220913345c8ab1e231c68966172778770c72549b036485114318590f222430877102206ac83296a1d44593d2021ea64909242254a7)
(br 58
(k 8 25 0x2ac15e5a93716618c7a89b0491212d4ab2445e4d90b51e42c80fa25c913349506b2dc5384dd012b412a40d311b21843489b274364ef16321e554a393127a4e4668ad2ba165091134342bc848cd10a46c628b51ea404a492127a4dc9898e26e1376c49ea3e24c8087d2de35ca38ef21e29e818baa1a44c1f46b91319a8d99215e5695d28e45ca4aaa4348d8b71564848a88b08d95e1acae96311e1848a94729659c58d212d447cba91b3242123c8ad1154849b08d95e898988249369a84e8af1f444cd907922626c8909d1564a83c89509d2bc5b93722624cf53441161dcaf1962dc7786311e1125587d12a52c538319363d42ac3499a364f1)
(br 34
(k 8 22 0x408732d41ae4099a43c308870fa0cd43cb30b94e435c8908319a4d825cb929c25cd305114e6c822cb90fa5784488122662815e98a7a2b621c9d8550224b49e87f0faa584b2422549d02a9722744a881aa22aa6c92d2425684c4a7835ae65c9130d92246b92d24222a35cf127a1726686c9a22063649508f1de2749688112a344669212b42426884b9e235c668ad0fa7a89c8f1314690931b223e6885aa6248496a1216a3444c48115e1644b9490d25b43e8c518e2a2668669b280821257a4240ca390f11531c4254b1ae3647a8b30fa15e898b90b9334c9)
(k 9 25 0xb513116a3c8652920b54a49caba4b4c28524b55d42623caaa22a344638d94f43e87a88aa922d49d0b93148682c84e8d223e688ef05934c665030694b407434a361728690e172204ae85a922364cd09703b9225793d1361042c8791663d42bc4193a134224650b53342d4ad21213a2d4d148416a2b42489b2d2334635091a23248aa4253c40d3118a0853346889d23e2e498a921e2949551512524049d95b23e19a98a962064844d87a93a4c40a26493121a4a48521c2024091f1ea33429c591a2364950668a4a4252caa8d72061a24a8a23153909cace12a8b9490408f158ca4a523bc0b55254b34c45c9310f40c52d1b11b3342c25656316f40c698bc9ea2c28a929484695f40af1a68bafa21a9689ba36324af825d2d40cb889c9de1395f4ba848a9e5444089519a4b462856b1a324ca97148446d471034c42b53d44c22c4788922c698930af4e4599311ea236668ef244688598ca5242e5290b218405e498f23643646887726c31c9b94f20632c5a8b71661065588f0c7224578930ca568245130c620c598cb2521644987d1363d4668d12541b22a8650b929e5a86392a2a2568612d215a9485a9294f42e48913b2264c5011ea1b23d45a9a248453c9d9e24081e49da964f42e4af0aa6a43e981024c7952c5c87d4c42b621c458a27a84d8639ea364950b092958cbc9a92d24e5212741369d8c091520643caf1ae46c2bd13115334274819224047a87d32535)))))
(br 46
(k 8 38 0x242a49590f21348480caa4a124848d91309e614aa9712629e93909a5a8bb29e2924a81d11e1649136a27a0882513d0e416a4a9550f231c7a86890a4e4245095e4868b90c21567885aa524042e4d90ab2242424243e9370f2224d11762e4194911b2334af0af2423345d8c70ee3447a90d32427a578bb19644c418ab206404988cd0f252412a7792215e5e4524b689eb0acd97f2e24fcb19690c94e47a8849492c65c4b4aea5649687912e33494a422ea112969e20d74f44187d022094228c72525a8909392624b4ca89715e32c4492943431cb92944f4789012123342949531429c5297522a5546288b2123d43b9211123c4808910772bc669a60931922e48497629c408689092ac3c8c19e22440894f4c912244c5c8950ee5788992e21e204809211221dcd30f123c9b)
(br 144
(k 8 26 0x5a8a79a212a488229592521d4d711e1a24d85d845214344ad05694924458cd113a8a85251523e434b893d2d24e4da9a52c22245d88ab0a6482453d27e122c299a10a34a2b4752522044ea122123444f4b50af13a584c90c947c3c5291a945458c4989522a4f4d70913359527aa7969346574a59491260f277864a3e4fc42440b264b4bc8919091264884a9124a4ac8499ae15e116648c715a4b48488f9223064b94b4ec6146554f27e5e44897525a56466848a12b18a793d1de5c4b197925a564a58cd40ca506b96a58cb08c0ab63248f8b196f2ba6d4d093b16f48cb6864a2a524585036142252910d5d57d1290bb3bc8b884a3e454d311b13b112579090ad1948688f16e112638751a65d44ec5f53f26e4b486848a7a294b50911e4254cd10232a294be94b0894e4c944c2d46689d12e1e4408c70bb57cb495d2b24ecb8845a721762445a9a62b42ecd71174a4f5)
(k 9 30 0x4e98e2ba9f87a929272a59031a209d5b531129614314a5a5a25aaa822a56a760f2a79312123d53d0f518a8984889bb5a6686389da2e32c9f94e2246ca9640c969311a214b2e49b2124046b8689761a2578ca9921492e4cd06c91222a4ea7a1392e42e4629365b51305c90e087215091ae18e578c28429b22e49ca2627a668651293d44e95a22847c43d3b2465a5ad19a4f4989555d418a488d69723c4195491b2113204b51953342d55d13d345591392625e420496931114948429b2344808629922724ea1a12331cb688f2364545b92d2aa32a5e4d12924e445879149224538c2a524344e49d0af2d4628f508316a524669e24a89d93f057aaa4044e9694544888b857a3e53cc98d326e9c843a922aa7a89ca122526b82e6b5b0a524b79232b63d4b09153345550314b46c19a8faea1a22ea819014c41173149110230a6c8f52062728a9792b6344405315641a6ae8b50ee53c57491131664a584892a10a64848a022de8695b20646c6888144d7d06c95502931421c3c99224421c9d1133bc4ecd10c746d1f16a2760a712e8ba9643cab8ef2124fc1ccc70ef4e4af88a96346c5247a9a613f45caaa269b82ba9eaaa5d4668c50d9254255150b229e5859913d3447a90948c12a6885a9223d4848a49e23648aab22724545a8d12965248994f40c2249ca1a1122442ea4e9b29684253f18e1a242456af260c5c5690b52ec9c85a8f55249188da0616e7785921a29c5249d202988ea0954b4358bb20234c4b51315911b4f43152313d4dc7895f1d752c4b57113d254ad9de18e2ed1f069a76a4896840ab257cab95b12a5a46594940c7a84ed232063c45c8f55744dca79091ae43c4f51f0c727a314daa7e3d41e2638639726655d2929c83c9391a656cae91b2922e50d09113a2d4638a497298863853ac610431d230671e44189315d34c86a520c911e9e897156204628f129220c498d312223e8d90d334a5)))))))))))
(br 139
(br 100
(br 102
(br 160
(br 69
(k 8 19 0x18ea497626a5787aa7e4e450d5728e286318a19ee29280831d3527e26a9c9b22924285d5374f42ae398bc88954c524588a91aea593728a2924f59127243415e468b116e23c4c8a921a3651549421a27aab9122cc9f8631453dca694b24c13f19c7320251c0289911253d0315727e52c11a39a2a5f48086d2ba28a8693929e3dd3b23d954344299727e1949a8f524a40c6854503516e1562a48f4545cc818af29c4545488111e4fca393b10131c429360c71eeb99451569c84e4b31622645388915e6c8baa7a9188a9a10cbab6579bb3523329e89e8ce40c55a42135514a385e525364429151734042ad4327e4dc2dcd71632f251c9a93726c2253d06715e3649b8448a51a44788553c58ca7a422e62aca789b5251b)
(k 9 32 0xea5789904d08d8d21c44d8530fe4d430b9e498c08da535530921849b94b0aa1ac26d1b2b61a4978d70a619c3f86d2064685690a08d26c9a8fa15e21a6046d0d22443f9120fe24ca5026d1b2b48993b08635c6c86d0aa2444687d11240c8109b15a778604932a62ae579370a63b82b424d4f08635cb1a362449d91308531c8f0773dc1f44289b15a1bc539630ee31c3f8638991525796e23628611253d1b14a2143b95a2343f82b0ae5241268d91e2362a90d2c62467b87b8d61365b8c718c1b28d9491524ec4fcf50ee09b4fc7a8ad2ea1847f06d2ea2a82948540c1c42b5750ee40c3e9260a51c4548b727a3647a84995a2083b82111e4bc819222062c60cd1b2722041082b48f0421f4408a7152638b719c1229792313911a5289c90a7b8368a714540c7a91301d3dc638ae11a3362764e4a50ea154268ad096214710a526e8087d2921b44990d15229c214672bcb308f15325e7b9371124ec868d0a362dc368a72060e65796209340c598572920ae428a90fa35c1f4a707f152328b99ee2269e83dd3d2442ae339ea0d92b4328a91ea2ccc703890327a2143693224c6395e2c446c1f4808b10ca214af0af31ca383fa7a1627a93609124650c3717719c2188dac62c62f8b10ae62c6b9131362b41fc4d8f71ae44d3f23cab09b0ae5247a9030da1fc3b8448772bc23cf708d93623c9795b2962042bc930913dc898d92063d43d457ac6136d096d0531ee5887f2cc15e1025b92f26c5508919c0730ee57867206484429661aca38c090312618c891533bc638d9069524a50772acbb))
(br 128
(k 8 20 0x23459a9a2bc639792d254c5583b8ad2bc81a4254cd0890a76242ac8c294d4dc8f85a4a6a7a9794a2ee66d5d049aa64dc2bd1b18e17446c5891f0aa54c9d93730aa683aa922ac54aaa11a149114da8ad276b8a8a12111223c818c70d254c484b31561ee568a7162c2b1214aba82bc5b9122c42b2a294a868484a51494dc54d1f1a552ca38c2a760eaae863a9a2b4a2afa2065bc4ec4ed3d54c6390d2360a95246ca6e2e26b4b39372b45254328a11e2a6a28ab26e8f8bc89da8a5d43a8812da5c4ac9215f515)
(br 144
(k 8 22 0x6246904595e31c890a79571874ecc713b2ad3d08926a5c8568af2c44ec9a97d40c2c614aa795e60ca595726a8d84ed3d26e40cc1969112494be9890a55649caa617763cab83b96254c4d5035542bd2f13d0612ac534d094a54c269590ea20eaa8bba4aa482945386d152578750fe2764488111e2444fc9318146c30e468671396842b92f2a611a4f44495e29a8da920448ee578592c42b42b53b0ee224a796340c26c4bc8d96624c81aaeb789b845aa6116498a709e44c298550b62b42e45d95e15e29cc70c71163385da5e15e2c6459560b317297a068f823e9f84589b2bc5d09224c5f4b9176163234538af1625b82c8d229c4d8b328648c8b1722343f83f09a16c9d96f13f31c4991e18e56863a060572ac5c8b319d15)
(k 9 31 0x4dc1c5234f42f2bba6a6b4c48c593d4bc4ddb10ad31c1629a93d25e1485c53d362a681b4b1434d084589110a43483899494448b18f726a0a91623b93d0a625e2090715a29c4488d3641160572c48f28a2343396629c838991122e45b87e27e4347ba761ee22a6c89a0b308f364f716c22ca593f1a40ee48a1e09915743ca39131dc9e9a109a41cc09360913644d8b920e1b45597615327653c5cae2564be93526e0fa4f52f21a624930b32142641c4bb0ce8f86c98e1720ee3f8b114e24c5cae26844c8ad0d91f52511221aaa87529e5141552f26e1625291f0b113624c6388d4d42959b0aa8e2a6897afa1162a42e5156244295e9c8478570711b4428910ab2648390224a21a9793f26e5648f94d2fa4d44d53d0996c4c88208a28ca054a4ab891f0ce8a8f50e627a1487d2344bc7a9252fad084690a0fa5d8469721722645711222a03dd352cca188117224c2e49924a2f281a5e28a8aae22721085990a05d4959107f14e174a989b1121dc1f446c753124788111b18c4e4928892e44bc851032645717925e05d2cc3ea4a4e49b9350652e44c91a48840810247ae25497d10a1d46388916e2ec208b915e34a921714f48d91f362144132578c72362e44553b4945c5910599222b444a7223e2ae9791b4d42724d49b91b0fe5d44294912f244b313247c3e88a97229c604af0ea2248d3a422a49428e409351b21668a91b049a4a46828a929523489a972b8846a3e135235811354dc364bbafa1725f49aa1a122a6a922c461))))
(br 87
(br 88
(k 9 28 0xa63888331e47cb595709f41c1c5031a2234315210948ba4d8a7094a820e234486a2a314448c787212447c294d93124bca089b20c0fc6cb062a61cd3713904daa63893d30647c4d5230734dc1d85725e1188093555c26c688389524851b15325e47c9a9832367485483982b8a62a49b1061245d8188ea4d43311b40c5b47494325e26c9181c5532465ac7b83325e1f529236484449571a222a469721724889d1230b6916949411292428d9550ea0ee27441a2a11546d7502ba3662848d294d427c3ba6e65a9e1161b43588305d26c4895602349d172a987f53c4183b9361ac1364354f28207c9e83b0d64591b0865b83887d0f71061a49f8731c41c47d0da40cab21a458418f20922ac278790e64d81cc792941f4a904bc9b1c48d135364908a703590613e448b48e923e458a514e0fa9b88d29e2728689cb062e82e92210629e3dc5313526c3dd230e613e8392114e40c6897208b2e480886ade1b47b90f1d25041d96e1064e84589d02752364c9a95d0ada468683b1122447714e1bc358f710709f13c4494f16e1dc5bd391a20fc831251ee3988689a9ee29cc389f50c56c1cc5596d086cb83714e53d3f16143c8f8a09214dccb4ec0aa294928bb1d24d48f9631063dc9f11a30a0a54e448ae2272869351dc2c8468912a41c4d113940c1969f8ab1d2808468913642349b8b90cb24441a422c65ba261962ba2ec8b2c62ac1e49b15d27c878948ba1364a426c8d45427c55a06136688b916e244f5)
(br 144
(br 107
(k 7 21 0x2b5535bcad8a512227c1cc4f9962dc9a93b116077152a99ab2f64d445956206a18a7a2a16e454b92022826749a8930a1ac6c0a522ee44d371412a627ca494d2c619c3a83f1264ed3f080916152398b90b22b4539030da1166589146c5bd2f)
(br 137
(k 7 18 0xe78b888d17167d9b18a494ac8adb7e3024ec9caa613a37e4fa6a53417640d436d424a5c4b19015ac4dd3927e534629536240e69c94326e4491a4e83995640c2ad3f1dc9a848a3e6845983f09da6e3dc6b1370f262833b06404cb03492514a50c9f89f1cc5d89daa647cc389baf60d69a8a187e9e89e8569524e4b717b1764ec4f8a19ee314548399262cc4d8cb12227a5598b27e4dd41)
(k 9 26 0x302554298b71031556059f23e33e9a95b2ba2b45542f143524605370818d69793f12512450d4d03fa525bc9e93f2b61d44893709b93e2ccbb95318e4fcbd95b0ea3c8b38d10ea6c4ad25e35a1a4bb95313e4bd5d06909115a4d8a52ba1bd1b15b20231ca493937e2ccb7a0607e0ea8d97624c08c3288daae6245c8331521a48a90109ea36488329260ba32c9f22c22454c919364d448c9d25e24cb728218e2e8890be14c6389313a3445c8cb46c5d4a9103314399350c50554d5890cb59c554290bb2dc554a69351354a53916d2aa0a42cc8314a24cad1351962b49b88b2828a8822362725996316e56ca484f51b2d624c5b95533aa993508daa62dc9496f0ee56c56d63306a08468691962dc499532b4979ee23624c4f8a090a50c1532947322a24c50ca090a4585994359cc48ad09aa2ad480ac532dce953c5c4598b59570fc194532062ac4189318927c2ddb507354c1a49d0ce03f48c4fc7b95718aa988313e65834ada07e40c9103f4bc5054314316622cb908929461450d3929a5d49f87524a10a20c2949292f1cc2dca9ac6344c18cb12618a59ade2728f8ada0623e56c81a6a40431ca086588b2443c9371724d51515424c4d96b14e27c214a90ce2dc21444a6e11526e398a532c2ac4190331458c58cab24454c9ba5e0e640c9bb9624a454629a925e5c8d60ea4541cda908a26e498acb0a2b2be8c795334a4f4850852da6389c97213e9a81dd53294ad01cd6b16e63822d3758c5989308d2e4658a09890624f5570cb172488b1aee4bc2ea6592f27273cc389eaae58c5b84597229a6289126ea98224b71521242145302b2945c8912ee2c67486713e32c978b1a865582796f1562a68a98340c2de918b30692ad015753b)))
(br 128
(k 8 24 0x22a27e5bd2f27a157434b396647c4dc2ed2f0671cc4185702b88d5640ee39a5e20c534851bf4547927cbb9572f662cb795b2761a49e91b13560c978773dc14d55c9326e4fcb79672b666c4f0c1a5e4d4bd93f11b64c569295054505ad2f51503059c35aba55a461771e42353558c58c2b5152822cce909797328a3143b9293dc4f8b69154fc50446ac25bc1527ba362367484d54331c6053b07947c4fd370caae235aaca4624620d6313540d4f05492621e9b83ca5260c4a54322a4d41cd1b12f13c4bd6f10f10c13c8310f59cb190335c1354345c56f28658cb092319653c63a7e28246855a3e2ecc08a79671b22ce50cce9612c64fcaa98719c658b72d64ecb79812b64f461d1f5142a4a693f36a2dc3a9a535a654c296131226caa93b27a58d6916f0bb4bc5b89b13e554a688531e4ecc09894dd13)
(br 104
(k 7 27 0x498911524544d8ab17243c4f89d2e62b49f8ada5e9a96f0d2214a993b0a2a2a918ab8f50a28d6a4a7a174454978f22a64551f1491494bd3705d0a2ade0710ae5ca5e31c134979ee428ad11f25e4e84487205426e554c298119147c8911f274275a50f7634d697109a228429ad0ba634ac84d0d44344e849a3e9a8b8a7a1414d49b96f1d45549a85d1725249ea2a9c8cb93d1454bd1b)
(k 9 25 0x2362a6cb9a937e40caa9571b22b45bc8a9ab2064fcba9571eea789787bada9d81e4a53a40f26297215614a43cc3a7abb83a4a78d9236514bab7eb189cb5a1ee514329571726b4ca97d29a5d4bbac21526b87b9a504f25e3dd291b25d4c09550d92529a84dca98f248d8309f25e3dca294d19492846a2a14f4a44d4b89b22ce97a7a172154e95644a43653d0f2214ae92f2067a8c18564b88c52e61ee9a93e54c59d2f29a9c8978ca27e74a261ea44d67206294ca95d2364fcbe84d2ae116628d721e1169d8f509915244c469b2272748752ea1454a47a93b23e8a9555c59b0c1a8a0d28a95b2ea3d4929550928d29e83e8ae1b2495130931064ec8987d3060943a8552944f4e91832fa664ab869585690369562cca782e86b2e66440ba4bd450cb565450ee1c4a91665349a89f36487a7a2062a53909c9351b22cd4515c174658b325e9b810a548a50ea4d4418f52ac2cc6544c2a609e4d53d194791490172ac659ee1562943a97d29a4d4490b324a5c44191322a4d4e902e89f18a1561bc468da13e8388b22a9c85993520e2149b9d226ab09252e41261b265a7243c8a8f70933a4248c4a0626c9d13526e494c097724635d1b2442de9e8f725e2265250308b46c0ca7b9661034bc4dd131ee5483984993d2a67b8b3a4a2869793913943448d3713958c9489a88aa52a789a8c72465a49b87715258c86929272bd93f0c546c4a44ed2f22a5d4929672b232c54a8a40c584b30851374ec9a9d2126106279ae0ce3369794314f4e49b8cb1d24f5131c45b8a288aa9e58cad88aaae25e5cc919154349b9252762b44dc4d55729e9e82953b25e25ea79522a6126a794324a4f51b0499531acd705489e1dd3f1731ae4fca18aaac65649d92326e4953913d1252aab79d20734bcc698313632ca18a2ac64f42aa9a97334263462a724dd1314326a4e48a98d3065250310541)))))
(br 108
(k 9 29 0x398585450ce46c5d5412ba3584953b5bca3856d453dc4d4b99072da4e52f0b0a8aa78588f2164558732ea5487911a2244088330a1b4b892309147c2ccad8f7048a82a287911a2b42a49d1390449eeb18e628aa5a6a4dc4e45988929e11232d351625d85149f94b13a2343c8598e69a96d2de54c3491f26e4bc8f052a822a44788d2da1a44e98e1522c4b69751251c4448591ee5c4368fa898156489614d4aea9a04592214a8f937302a28879574ec228aca4a5a45887129a4d4ba89d94b5048da7a11b0d60c24685729a4d43a87908248897a82a482954b1352c61671e4898a09ee2142e99b25e528978d21ee9e95351453d3f0a525e4dc750c747c27ca089fa5e47d3b1131f44ed2314d46d011450f22749f85998e869151252b24dc46c56d3d14e43c4953f27621e52d3713d4d4c2907112276b99631ac4e83895a2029789aa2620c3c9ae06b19650c418ab35c14e408a526a5648794f16631c5d8854f44e8791ee2c52913d14e2ac2951313f2cc24a9e9812e22345d08f1569787912f0fa16355cab14a26aa286118e234f709ea828a84f4810a50e62c22ac8b23c7b8550fa588584898a71629a94d0b14f4429152e21e48fad21c410211e929350521341a55d1761c4a085589a91e41c751372343e9621b4a28409121062cc558a531c2ae5587d23e23ca59150f24fc8792526e29c995640c22c432ca752c8a8930a619c428a09321444f859879176a289f8e228a55a520b20b2a09590da14152d350c76944d5030b0a6aae8558c71321b438a2a26a878852b4f5)
(br 99
(k 9 29 0x2925042044949a9d23443a5391255041a40b6458790b31cc524851062b25696326c45426c8527a22cab14956d210218790aa684a193d2b619c459071cc368831ac26c408d128660c868a91162cc3c9352b63e8559ee9d8a9a3e242818ad94129a9f852ada1668198130e52caa90d09d4f42acf71413449a84db065153b28e1ee3e8a0a0213620c9fb1e28e5b8c19472065e4b7a7214116c42ae614a8f827d1f2825d81cc42a42494a09d28984e48513734424627642b1655462d1f28613a1124d8a720c47d074842ee34ae22b29a84e55728a4349296162453c74a521393441a4a991513a9088a89a4d44c894915205490a48a4a424289fa464d45391f16644c570ac8d2102a49732265543f99121a514928712521449a9712c23449f0810b309d2ec8da42242568990e2345032e44a40e6538b90d226c5b8a508635658c5287122c4f840b3227ac38ab1ac52c4f1632b6898a593d2e214436aea13d27c288752922143088d2c22cc408d094a2dc5693b3dc4f51f09a93e26c4291523e68829d291e4f5)
(br 93
(k 8 22 0xc2a5248cbb8499434d4f711b52416d4a5010a92453d05d0d64f83389d28627c54a5e2c68f88da060ca2920ba4d90a2925289d09d27cc79351771074851f157242b68b184e915215290949ee20c8389b23e1221fd2f09e4982527b8a52aa41c930831a44d91f09b1744f93728648c9aa9e29e1c4b10585632eeac8134674848d89d13525ea788540cb909f16328a27ca51391412949d13914ab78a086594aa589e868a06ba88f97211e15633a420aa2864e92208f4d44d4933dc2a65989d1cc4da2613623ca085329430867066246479590e2458b709e24c36891925252559130912525990311508a9ee9e8512d24dc8f89ea5243c9f1291494f4919031661547b89f2b244c5d092847a6a1169b929137235411151744a4a530e5d44a4592062524f855929154b1135179514cc9871414f48f867344f5)
(br 122
(k 0 0 0x0)
(br 78
(k 8 28 0xb784bc8984f24c749722c447c8f1615045b8979133dc539070da5c92f0b127cba85b0ee26427c8308b50440cc5102172242505032b42b45287910213c978b12a45047494e1265ba76226052a764d4978e6454f72ac0f25289c852881484459ee34422c409d22dc5399622624626a9d88b26e55ca796f0f750ca58a725e47d391d24943f8fa13e13232c45926172478810f70d247cab13d206538498fe4884bd031163dc3dd21282205490730692e4548a52f22acb78ad27a2dc3c85325e44c4993627a4d426ca51d2878978411a240c3c94927a3bc4089a8a0a0626cb493d23e8989a916a281ee3a4b927a4bd4914d484a0a3617229290a5225213f54c302a49350aa2b5892ee5b44284d8b713c3bc9315b09e9d81e48d91519c568a999681813ccb27d210ad196294b994744c22a40a1e05ba1eb89214bcd7)
(k 9 21 0x398a0a4a4fca192322621a97858a6a4d8ab2069d84d47319c22c9f9034e42822ad353dc2148196118a47ca49572fa52c9b854d1522d211569c84126a23c329450f7504838a3aea22c4851514b5246293721e4887f25246c1352ea7b9374ec4ed2f23e1454f5491011fc1fd4f0a2916116a994f25e1fc515411eea5845ac627a4e43c90d26a52cbc84f43f98aa0ab21968986586b16631503080a7a5051b0399a12962143ca7640c5250110126ca79072b23149b87f2369084f4599432c652d4923e19638a520f70b31dc208530e29d90f20641c8f87f2364a4b12940f29b814e949165d44a46591540427a9619c1165854b31e5c4339434944944594308d040ab245a522c65653909ea5258c429552ea515014fc1164fc934d427a948ab31229c4d85b0d258c9b93546c2da5bd3d50452cb095b28e404868ab2de13cb193926a1e53b14b12646c7f03592552ca093940c58c10a2949ea9227ad082054b27e214c516140c8b06927e3f8278672ea26cb78ab27e9da4221e4ed2f10124258cac9470865cc9c8c544cd7))))))))
(br 148
(br 122
(br 120
(k 8 22 0x4f83c8c30ba204b9ac60f22dc619ae25c1e42e8d716e2144b8d616e23c42a965c40b24188918624c4f94d09f1fc4b8349762bcb509518e14a5d85aa961e46a4af28a388b89490794fc1954b2342cc58caf156116638bb36429411213e22c6b2da4b44b94a2cc6c9452ec2cc79102b384fc9f09f2d52f0b195e26c598a716e2943649f8590da5bc2988310229c618a516e0e6979ae1aea597f12e4c83c8b395915617c3d88d2d24d4be91528a624a18b714b2d49f92a0f2618ac92ea38a08970234b70a61f4579372862cc929215042e9762824f82ca82565791860ba5793f1b22643c88112e2c6a382ec5d1544844096a242d49915b43527045d090bb2b494109f15e4c84116e2e2c8a2a13e5382bc831ecb112d08f2c48a86d2922cc52858a424fc4186b9022644fc588af1fc3c82ed6725c9785789509e1025894727c9d)
(br 108
(k 8 21 0x7b84081e53f21410a408e64f8528821723dd4b09f4545c49705593e388b88c227e1715054b07118e2ccf7132144ad0b90b78975c49922a4b4b087914a25e3dcad2bc1710813dd453524dcb098d2c64f859a9618452b02172102619670e23dc308619561866585057d24a264ad51c2545bcb396314eb88a50f24f4b088129630cd70428a58c24a87117227c9e9762bc4f2ec4e8994b49e8af176a990712d48ca7ae21eca1848d432821644fcc7b228a92f2d629ea385d8922ce9285da6a1164085d94706e1cc4c96b26a13c5389752c27cf707b9662ac5389f24a4545d95a09f22a50d6328e2c6a597f17cb1)
(k 9 30 0x7904088f98ea59062cc08158c639067b8368810f2568a3ace0ce4b87b81883f9456044593f2044fc97073166b393e11a2649d08d2bc0e27b9760970332ec13aa98b522c10ada7145794b0ca1ec9a85f5af2342b4810c7116538408da102598a193f1435f422cc70212ec9a8af0a72341993e2862b4a48af1432ec50c45ac6102a58b70af2c69b8a199b5a51504697714a25cc707914a2349a8af14e4f8b727e2ea4213e13e7ba5e01ccaf11eb181ccaf2549e92f0b714ea5906116318569ee5fc408a7a8e18459813640a4a53c3f92f14717c28ea58b791524a6dc4c9ee5693d14b12a26c9a93d0e6484279162bc9d0a59065cc9709f87b8ab58c5d0c666cc6852afe2cc408b7853c2917220c448cb13213caf0f25fc40a460290f639855274286b18f727eb584e8794d44fc9709d2b422cb398b136a393e14148cb7aa653d2d33a584d497f31a5648f9372d2116a396b141534505430b7286a58a392361c4b4f7056a5a5e4b594734a564b093731a50d6312d18650d850c3594604c295b17227ab8961322564cc83f8830de2dc2d49689d12e3b95928628659cf71631071acc489722d215b4928a3850c8b15e2e85645d0208baa3ac630c58d2314326e52d250af2c2644b74544b44196627a9a976588d7)))
(br 107
(br 108
(k 7 27 0x50c3488d59c8a88f2a6b194b30a4a84086b4f454c4f13d2acbb2e61ec9f89f14e1e2294658931635642987b2c25784a8ab1c464c50d730e29782a495141234b088f0af12a4995a04f2bc9d0538733c42554121e282b1932083294b18a722a46c9e94b0e23c84a85049d0b6538a08ee2b2278ab0e227c5d9860ad0821944ea964bcb9)
(k 9 23 0xd25789f1211212bc3145792124ca282345b92658c3156d2422d5010af12f24cb3862a96184b185b5534842ec8d94b50c2bc9094916ca506904994a8092116d2bc3144f121454484b18c23b852416ab68c5294a58a71c51049aa42968174af15a1c44f94b292404195650fa494a293516a184732a426a57a0224c1cd672c61444bd592a424d4b0af2d4568b710630c2d46113a4b4990bb21e2922c65242a4b518624d2125e2c2b98d20931c45101a4a530a29c619630f63149aa4243c268af4b42bc990ef234b90bb0579264fc8d94308d296b181ccaf11231454d2d484a909525a7143293f292314169252ca5149788d14a4ea822ca165116548b70f208a4c8734f42865cca9952ac89fa5e30c5694d2422741fc2088b0a9a7a14a909520ee9781a4b528a26c7907b30c063174a9186628a58bb25e4fc909011863026287d29a4988d93206913cc093aa485a92a40857a825acbb8448c2a5aa985b0c6204b28a08a085d2bcb28a713ea494a5cc39852857a4249814554caf2943d94329e46c538734bc2548d09352c2ec578a712652c35a92484404a53220d2b38892962424f8838af2345d121204b285788b0e63c8a190f0932bd2f0c513f2bc5952f24214ab18e206624c8f05d93724c318a5a424bc8d92d2dca904589513510cb787b0a524caf23649422d4b1064c8c30a7854c772045285b08b27c5388f1122bd492ca15e978528e212a50c9908f30cb51770528b72a69091535a5cc878e789352c46a9225e1e441ace1762dc9f88b26a2552d06f2421fc3c87b13224c4188d2bc9d3c413e908a52428d8952fa2dc9b94713e56454c5289088116a5253f16e2ec8b34610cb586f44fd2146d432a40af0e69e9520af54d5908627d6f17359c16a3991b52c1c480a1e1212e61acac9520a5ae62ecc9b561ec9e953282274539166640711a48b2025044a921156294468ad4fc8385dade4985a90630ccb))
(br 97
(br 172
(k 9 29 0x4ba6a5c96510a53431c9790f2ce4f8850f143c26c5310f13624841947264658d48e20e29c8f216425c6397252834c6560426ab88661725d84954b0e21e4b505aa5e0814bcb90f232c8389e0f114a698af132604c50b906c90224c8a93924625c5a8f22bc288335841c40671e4f11720bc328591064944bd0f2945343889e10ac08b19762ac5985395e2641c43323429c5d85b0ee2cc638d90fa4e4658970e22bc364418630b22bc1dc4d897126144468591e4a50389812e43e8af13c604991040e29790f2b409f58ca50a52ec5787b0af2143891518a47c5a93915a32d210879711e4978bb4f45142950f2c61326388110f52c1acbb08116a698578b53145252103895e1b45d91a07913247c5d881294628d232d011710a694aa392522a4b4215630f117258c990d92ac5984d84f8771666c8970b23f88a88531c1a6408ab1614fc5991a0d33c436a720a795b2949f9e25246386d25a454429612bc2947883895e2ccc50f1404569d20d929c5987f0a22bc3499511a32c9693f12e29a6549687318e4549a85111a25ce90e906241c208c70a24e457857a025285e447c791d28095a484404bb0712d4950950951b2748790af2024c89b12e1d27887b11e2c68f8b50a79430ae2e43c89b4d4869a62024089fa8e16a34d4b12314a484a388123e52cb189b22a5d816cbb2b42545d83b95a2d4629470b517d2d13d0a54b50f09521e658ef07f2ccb1)
(br 167
(k 9 28 0x3c46c8578d934c568b916a27450c838389012bc788856146589915a47ca48d91722c6ca92d2ca7492f0b119650c979714841a6588f12423bc80b2603c4731625787f1063bca51736442157d1364b434c976cc2866980752c15419ca596301c50ca51969a8a383393e47c34c972024082b41d48d67026a578e25249688095a365672fe14c7886711e5d88f84115e6387494746c13e3648f895196748b315e2b45a8834fc48c6389d1e248424ce916336402a588ad0553a4a2a6a2c64d469ace1b24d47897615aa38be9350c619c4f89b25e51cb897313259cb90cc0c54e4a49772ca5f427d611b248cbf88da8e184638b095a195295413a44181b24f874afe52833082236a38593c40c26c9322ec4e8b512f0ad34c5d84096a8089183d95e0af294bb2fe32c2ecad1531965049f96d1663bc3b8692966253905dacea39622482bc7893527c1e223c9688523e5289d4844087890624c31a5cc3a57d18e578d91e226c4e8934e4978bea960e9294418c50f61dc4d90134c1e4b50d3246204b90a0ac620c20cd324618c658ef166204a589b11e5897f08d0e652c4d8c71a68d826ce951c5f)
(k 9 32 0x138811e20539b26987f23643c59d2d2ca2bcb10a39621622ecd918a1e47d0b0a963c5a11950e451c6c89512c59c51d1f1028084a84c9b22bd7d147286524579a125a43c25ada0852b4d496130246c7892d033a8e594329391664d4b09b2286578c53a4314be98164440415535484a196115618c478b126a1624a8b31025243f8248408b11b29297f11e9f9d22b44e8b51761615252125a0578a61959311a214dd8a707e1845a89d2ce5fc478bb47c15d0d69f906ad86994351c11eb991f0ee15a1f86752c3a456a361d2364990f131c484748b395e8084291b2ce8794a29230a13e979e2604a083309e2924a85d8e24f44bca58a48ca31c5c53d2648780fa4c95e31ca38cb1a680834c5d94a2cc9b0af1a6154b693917650c6593d2b427c9d514364879250a515a1a646c4d4c73a43654b06cac2594851071d28f88f967484204878b9ac22ec86947525630714bc166b89265c815e2645696247c6c86713e4d4808851e25f4a38578990ceb38c70c723e49426d3f1e259c3b9d251563040a422649d19650c2ecaea7a2d523)))
(br 135
(k 7 18 0x54ca5a7a5e415e52c599531ee2ec6585995252a022744f4ad24a15954c9a93721a66c5cc4dd611614944490d0acab6c88f71591522645aaa6136398a758c176ac9260f627c1646c8b554c5d9662e2c499b524811494bcb9125041364b10a918518e274429971125c8c235e29c8a9971322a4c087b2da51ca59e204bc8108154c8686c962162928409265c97b5644a8612024f4d3)
(br 92
(br 86
(k 6 16 0xe911ab084296e3c90214f364f73422644984f95e1ac1c52f08d14a9081c4184f726a574b496315e485615f41de2c6b39b258838a8a2b22c4a28812424fc184909d28f8b09651595c4564af23e18525)
(br 167
(k 9 23 0x16106c8698e631c3dac62c64d89d15e12158c850995fc4989720c2bab0b5e46b36908419626143f8274b11325782bd212d42752d10a14a338468a52a652d61083364294969ee336259454e42422044b90656465022cb13365f5392a65fc409650815244e4d928e5144ca2a01a34c6c8932429784b8908908b10d94d48a8b230aa9a722644d9d207b8992962c56310a2bc9790624cd79151523a4242a988f1b245447c529064bc259450ce2145a8a93129c87a1362cc4b88f071163116419ee1ec624e91714841a61b24592d1363bc579620af2c51518e21422a869ee2d45485793529631c5a94d14a3bd2128a9cb022ee15e8a83485954328e322a492d28a5c4302428ca34c8b3dc19c7b94a23c11e459624bc2a45d16b28614363cac8a52462ee969352e29082ea3e22a589451b224297ace161081594f75f4bb0b8a965bc1c49d25a1d24853f2fa27e2de578ba514a38484af28e5249689908b2043a4578b8a42364b098eb18bb25e1d2198454bb0d94fc48caf25a3141747b2c49f)
(k 9 25 0x7b91f1623892129221424a2c49f36469ab230a24222ca52ca2c42c52528a2c28a9764289f29628ab8a4a4988914b584cd8a6b1a2fe9084590663c58852cbb47c52d730a993f564ad87b29620ccd9714b41eebf8c71d247c5d83a2b2a38b70565470da20c588b5352242b88b327c5dd1f0b21fc4291b1a62f89b8b32965141a65897628aa39b24080aa28641c34cbb2c4d918a2644549329a1a68f8b5083215592429c8978a293f18a2d454c9f92123e5349b88a9764bc24c9f16a9c8d309c9628684f90d7140d23a49f16f2c4918850ca28a7b93f1a629c868ba08d484a915d2cc17d2351529a1f4b885116a10a38b1a2e64e48a88526559336578ca95d1362148a8bb12d2922bc9ca42594c886c8c513922a578b323e5883488a96214a598a22e24c9451591265254713f0791d22c4698bb22c5b85f236409815b41652057120e3084b40f2a495d52c67c4b54914957521083a428f95b2e60811e4d90a4a427b88faca0f727c8389b1a62bce908151c2bc454a593e4b42bd1f0b241c34d471ee0d9454bb2c41028a8aea42714538e91b251c235910f6594b9899214a2ab22921b2106638a92ba2d4598bb5640bb56469104564671ee292b28a28e2286524af2422b28fae21ee3083224f87b84c8552bcae836882224454bb0532ccb10b154cb2ab230a9080f6b992d564c78bb2ca264698c7152274529362c2428614e563)))
(br 87
(br 162
(k 8 21 0x2cc4c827c498f220c5b88525413e3c9b22c6254498d9132534628d226c294890892ec4e42791a29e4bc599522da5c4294b886b0a554c9195b27e1529ea3e27a564b1aca27a6586c93d25e468e223eb19650d25645957113626462834d2f24a48c9f1667889d08336459cad1654f447d9114469c4bcacb262dc8d9431632a45a49794f594658b28b5a8659c5b8951a69ea0225e224b28d934a34a4c8c51261e4ac9231664d42a4598a7ac64944d9432ca15238854a7a09e8e224c469672922cc1c9632a4bb13d3143c4411590e21ec515c425e254b68a72949e9065345d0a50a53c454c6953d2a44e8b893d365810bdace54c9f923202494ada8227a1012b56510a2dc6588325a2ec92949112274f7)
(br 128
(k 8 18 0xf60b7154d328620c498ac95a5942546510a2d44c83c8b529a3a49085532a13642ada15234c9189f3142464589f18e2543a465a7e2423a56305f06c3a57d1212dc32d1f2940de564b12862d42d49910a2a4a082585bad624ca516b2b21f45287b4d4658b9a5e9c8329528d8530f28d94a1ecac854a7259cae8568953a424c4cb0a1d2594d31851a648d211062da484749e227e574529392ce2a49798aa09d2a686d2926d48695d16e20c254d30662643d96524612a329120831ec254d31931cc505232c469)
(br 156
(k 9 32 0xa681649513eb69372f25a4b889b1155cc65ad629aae8b5b7a0921bcc507d2dcb11265f49a8850b1234a98418b19764bc5cd5309d0552e627c5a8b726a2743c962214d315322c6383c96625e4994a0d32c42c4952de31c5989313e09f2c4cb10a2e632c459350f231c5984b1265291f56447cad16b136214c495d18a4bca987b16e24cbe93515a2cc4345291a548528a90f634cac8790d20e63e89d176968d88164e91765284b0ce1c44189d15a0e6349b50e94d4498391522143d8b52fa4481a64a9622cc428a515a4c8b684a87d1152ec27cd31322da3882e9532d61c4830831ecb11265f49a9b208318a528590795344d8528fa0a64e83c8ce1623d8348952143157d1660b12544291a2dada85e4d305b94a3144295337a1f5850f650c890e93129a864c5d9670ee4d4cf93f2de58ccc98f1062cc6394a50c3d89d24254c7106994a4d43887b1666c85885d14a4c8348390465bc3d96a788cd95327a2d6748cb33e3dc5b5152de2a6ac83f8f609534c418a92dc5b454ccd9a61a65b8cf8f72b22d48315222c9a94a2da2fa2f93d30a24c1999b0b522c548f70a24d45bae21a658c1c57129a624ac86d57b2de58c8926a90b0228664cb597d1262cc569590b134c3028a9ee2242b4e91852424d44583316624cac8792fa6749f1153724b49095d1d2a9ac20ae4546c8411325bcbd95325e3a4071254208592e22c4a51320cc3d8a6aa64bc5bb8a3dd41)
(k 9 30 0x712425945a8d23dc3c8235216a4c68a50f72c26c8749120f1644ae87b915364428971352822743894310a1ec448ad1635c56703f0552ba4d44e87b3c4388528823dc428b18f21692c4aeae225d212b24f4979062fa504991492861d233635291a42326b58331415f41f53558c5ed59048cca86935ac99353ae69cb5ac65f416b64c9a97d09509274ac6cf867126564194cb4fc5ec45a7a14148c19cc995d1665bc6594a4d49e9592d65ed671212e20b45295a2429793e2a49513a5ecdb90d2fa5349b93d25e664ae8d31ee6940d2909814542a95902548ab2a1f4a9634c296502094a4b43e85d2249a9a90a0838a5e024b52ca9a54844bc48447d2f654c2854ab22ddc50b70f49a94a0ccb28b1a2a12a4e9e22b20d27bac208daca3c49a87d25e59c5a5152a44e87b91b5f5710a91262144b8831664d44489091a5684b49e9061f40ba2dc3992a26c2d8388ee6984a9162b2198529961163792306d0770b614d6d0e615c658b68d91063884625a6b4ae8b72c26a434d851915c45356315d48c3794315432cb188916d1c59907d594574b1a2a18d336255c50e20e2c792350458d352c4bb))))
(k 8 28 0x54a967893f16632dc510a1a44b8710f24e42a49293f236b889901e4f125a48c598ca1c42a51b272d78ad3221013c4c71016642ed6d07892f255410548732861c43f8a70f232c4592a594ac94d05b9e22a46b18a2b432cb30f126497ace27423e3c8452864d44c8254712e2564a19762dc5985b10a17624d4934c53c1661dd670d652ca082555941c5594d3c4104ad0b332c1ac510f14bc4e9b211b2024fc4e85125a54a7a2c62c6a58cb27a4bc598a98a992a2ee8085db36504b28694bb4bc9e9255c42a5810a09660d32ec5496d2822146cac60f22d822a5e24a66d473c4504428e20bb1ac8091f302a685d8891664049288b2a62023888519620c254c51012a49193e16e32cad13a40816eb289f12a2ac639631665b50114f504f7)))))))
(br 154
(br 88
(br 122
(br 120
(k 8 31 0x2e21a93656529a554186a393230640ca58b314b13a1f4c19326b44a85d9654dc58d675a42643348918320ca78bb66430e4488208b2259114711eb0921059132645590d4961594564971021645989d242364790a50ba2cc22cbb2e433a448991724bc4a8b32dc504206b2ad229e4dd832ba2b260c8f25a4849f0abac24dcaa8990f2224b394324425c2bc9514a1643e9570ee204a19032aa1542d8ab0f6b19990e64497125a4fc4e8aa84b9062cc4a9322b23c85782cac66c852d69104156b19475841e5910bb1165c840c3654b25e25c2cd3f5c460d6125a1e4175212ba2249156c58c58d551594fc668aa92e2b25d8a78bb51c9d85c9550994fc9d9d125e4884ec8b1632bc4b9034851f)
(k 9 34 0x40d610c98bb276604ae847922b091f58c5953f38a52c2b42e8cd12e3322b4bb2e440c53d8b27e2649f0b2ac2db9b20bb15e624d4ab650450cab1631e44f94b4841b2b0856d6112252ca0ac67b88f9412c20e65655b4dc9e8ae97f2d26a48397b3025e44c8b395653c2c8cd2964b5470c585c9764b458d371374fc2b48111e16e4e8cea961569ea42594a38bc9ee26e3c87bac2265550909722cab092d29613adb8b0846972254af0d92b4a38282c595d5842065689f2e4688d095923e344c59472ec2b22c4f93f16123c2c24592d2042280d3520044b85104a254688710b20f4da94b0c24842e49d0b95a4830821168389f88193f62c489cd36e52c669212d26645c85c95e2c24e84120e0c8244d927a51c418cd30e60483821296104b48591a2c489092d0b94fcc38f71a21b2ac890aba52c4aaf213a2ac36e4e8ae2b27b9071021042908193f0c2234d912a4ec2c26c93b15a6949d2961ee668d10e42e4a789f85ca424b4ae891aaead86cb4215e4fcae91f65c6754727a2c2b284ea96097584f70c59b24f4a388319a61cc082120e52c208591a2c48244b912d584469471ee1729f95d12abc8ac852cd962c409a10821487b98b12d282c994b1a240c9f85c99a4943909097255d6969c4cae20e62e49294b25e2b44a8991434dd0f))
(br 137
(k 9 31 0x1632bc404f7152294e915d6bc568b519a2ec8198130615a2e47b87724458c7b27ac58808b923c3a57b02302bcab62c418ad3a4a194727a605691991de6985685c87315e2eca19032aca793d3641b22eca390162c810a79a62bc918614af2ac7b93d1969094b13614a2dd2d0a91b24ec6587b12d15a8189f2aa4e4b286c89134c27e6c8d3196a38478bb19626c4b4d09431962b8a90fa104369651a6332399ee2421ee5d87b16e2b46985650358c9e955172684b2947204112659030ab2440f6408f230eb185717634d0114f0a94fc4b4810fa3269d8d313b5742a57b0ab15227c7bac60fe5c8549967483b8b90b51222a50130e172368a50911d4928a7a4259c2f8d916e57ac227e5ec9788f15226c2b4808e927623d5d0f62ac4ec9e91f25e2acb4b261fc5948fac60a94852d12125a5d94b19615a27eac9b2296a3a6e0f60f65c94b3440a523c4185912a2b42f995302334d926e07e968731632ec23cae89726e3a4968bb0b25544f89b1121c4568cd2045b84b4e934c9e855a023443dccb0ab2461969f92f29e2dcaf0ab484a5a820550fa9c8c30ea2ec1665c9a64f44d85b0ee32c2e4d10324fc2c8991521a22084c9561065043a9b21729686589f28e3645484115a4e4390bca72504c58610e61644847912a2d44c922139172b084ba822dc818d315e5294b0b94dc9d18328e12e12e9d93f28230cbd89fae63066996507d32d0125a0c1ab29c9b22e64fc9d94a30e6684e4d92e50d)
(br 157
(k 9 37 0x1a6749812ae6449f86cae240c2e52115720658c8795e21e5482bc9c97268857839a1e52cc38571d22dd011371a24f4aa91f1965d4b187725a16c90901136478125012d424a5a4a694721e4f4aa95b62c4a93a3dc25c2dca505b09b34c6592d147364531a21529c8b50808a66186c92d27a48830d3f1773dc598d156c56ca398133a5c82993a3128789699118348cb4a0615d2e41d2b29752d2604ae8a90aa58c530ea2949e9010533dcaf13f1ee27420d691a61ee9693d48434d375844e49b9911ee58cad83d0ea4f4a39553341b250c5992123e455390579064f4bf9470ea74857ac62c24f83995a2c6554f70b09630b550c4c8cb2bd010a1a02365031434dcab1553065948a9752e24b46883d8b72ae32c6c97525a186534830b21b24f8790af344ad93f16623c5384f9a615b104b285b1b230c9b92e1b2028a90c19811a29c92d2ca2a49b564a3834c5b847aae264548cb0d34fc50cf7404968611f43dc67445571404a39a913a224548950ee2866c93743c2bc5c4d92e41dc548952b65284e4d93350d19310613e26441a460fc83ae658cba9252ce5841a93729a56cdd9553421d49688312309958c21901136488528835942444f13f76cc38231592ba8a9af22c116b1b0611522cb71631ec58458d9730ca382bc164c355c970ab87b0ba22a20c8b1721b24885924630caf2fe1cca3a86106a58668b925a3640b85f0de20c2946687e76c5b96535e08c8a9830f667cb317317f3268f88fa9e5846189108b29ea382999a28e5c8618a795e8a88a93f29660c5855709a1023d8a525a50c9b04d8b713e528b30b21026184d15e1dc4483a99a4056534c2a456c2bd0130eac8a7a7250cb485590122456d2505749156c4f9722ca838c499a2c26c8a5a8e818b09031125644c88185b95e254a58a9352808771724549b8d943cf1)
(br 101
(k 5 18 0x2d4344ab0f26190d1121644f90f2025782ad3916613a8188f13e2b4a39b23dca58a91162ec9b91b)
(br 167
(k 9 32 0x7530c1f46185508f95b25a52d9127e5555928e15e748de841ab29c9e22b41869c9a2272155594b885da2aac89f2f256c5cc2649c9860a4698ef1f4a3a1a11f1064547494313a788d912d2b65e49e83a9b21b4b38ef23e254c30f11cc5692215213e748aea7251c7b93d2f213e3a44794b27a6c89ca1a1c45694a2062bca09551ee4f4224554842c26c8590be41caa90d0d35645692d1591e4908d113a47c8105b91f3c4a389904bd1f3c5390e22a4bc8ad171364cd1631b24b5370b8b3a61422d711a64bc578a533a2651f13e1c4a68bd9152ecc08dfac2c888fa4616ead840d5b48456d4b26e2b69689c8d32ce6a4919812c258c9690d2b252c9baf2062134698cd2f248496afe2725ec9f923112aa896a8e1762b28189f0f6134969155944e48f9a229625e34ca595722a9c94712d2ec5c48326e48c1c4b891f2722c28aab26c83f8d924658c48d79069a3e7894b2ca5849b89cafe4b45b95517156ca39d212d5843655927251cc89651d2554b88cd16e47cad2e40bb6549f8adac221a4b96b24657464cc32bc2bca50aa52c4886189536e51c3191f0da27c5483e9160d32bc5b8aa2b6488578fe12a4b834cb18ee4bc318a9116268ab84159422ca50994fc2a44a97652cf111f23c0ea2644a88913930cf12f22b50309720501)
(k 9 32 0x61c489e21031dd472aa2ac364bb17243c2b66c95a22a4d8ad8f12f226cc08ad972908578334af4e4554d330652c1dd1b0a09a25d90f1831571dd01242181364879015841f4e90f123623ca506c8772f23bd6111e2ac910992362044e8d921e3c8b08d12e4434a087b1a652c8d94d28e55487a5a0ee34cad12508229a51ca59b24e456cad21e2722ad0140c19a3c455aae4d9862ca365370992ae2dcae87b08b23ca387115a2a4334ab29a0773c4d933a272bc89d2e213930cb91a23a480a3e11a25c8793d22a204344d901a84192e5788247c41ca70974b42bd030f11e41c4578aa2cc2ae4b93f23ca588a8970a61fc4088f08f15496976156568208b29e269847868932132699251f44e48956d4325e0bca593f40c15eb0a2a4349b88a8b22c27884d1391041732bd3929a4dca5a0e5e44e444869a4a5e4aa9370824549fa3e15e68822caf2ca5749293727e5e4aa95b2967490f15a11f2bc5da5a11a4fca59372ce1e44fcad08b43c9c90d23e09f1549f88312e234d10b0a7252d25364b911f101176869211023a46890327a1644348315a43c9501d55b3c4c08b0b2e2ac23cd910160c8794324a41cbc89c94b27e8a91f10329647c534b0a722c29685daf243c534d30ad364b918b22441c9505dac29e92221e1d24543c90f5947894b15a504268771224846890109c95e4b4809152ecbc93d26e4d8f71520808ee4f5032ae47c969212d41dc43c5d84f9722b4d920220e14c808910b61dc9e93747c388b51523dc3c49c8d90ea43ca09010ee4f438a060ba5790d16e5285d8ad242242aa9410774e427e8f94355c1dd0d07764411f3c4772bc23caba0e1e24d88f91220e434408b329a4dc789792b652c9f8891b22b4b90d91765050327a0773c50f33559))))))
(br 82
(br 120
(k 9 26 0x1ae6d4b48f52c635258cc38b3afe58458d772249d8684d730c5c890961132176b48c203382e8f2489862646b88912a29a3d52f364484b49491762424893a04a86a2a45c87913a6c8b70c21c420ca09124682290f62c4c85bb4a48c388530a725c43d571e4564bb0a917224c6c8f5276352da957176b885bb322ce6b85150f0e2224558a914b2e45b88795e2b29f91b1832ec43d570b715e69a5e352c08b192f5a443d610d72c63649b97f50455c35d071122929d838a8a504b09254e4524504d70449b25d8b317f102264490b329cb88790891361dd0f13934ccd59426438869ac61dcad81c5652bc5b845aee46c4b8a9020d63364b919a16622c4a85719a41c91057ac627c891650d92cc27cb915e60d4f0727484ecc32ca34c538e91ae20ca085a94f2762dcb38a927e43c638d31162ec44ac624c9684b55b1265049ba962964f866a8a282093504bb2545a4504953d44ea8e29e564928a9045a72748b292f52468591066ae62545cd595fc4bdb51ea2b24bc615391326c89c8ea2b2c085652f5a4565210b524453cb29591ea2cc6393b27e58d710d90755944499529e6047a8ae0ea53c7a93b2421847488908d58d770670ee41c44857a5e1765c89f9ea1124bc5311e12634ce91594849f0e92925c44aa8e14f4849d47c0651aea58d62a4bb99704692f1ac890c326cb094f16e33258c2ce3389f0ee538819662245489b23e1864984d8ea22c1063b94f16658c4595e25e5b8f2292136aca8202297624c671391c4ac8992e626c478a71452ac5dcc71632465b8b325413e5941e4b32ae23c4d8ab16eac94b16a9d830c9f95b25e504bd9772b2166ab8b2a9e5787f16e30e4b94b3a42bc564c311e1544d8bb16a1849c8d091f1611369db721d2bb8dc9ae2a4c088948501)
(br 116
(k 7 28 0x26ca9161594ac95e276bb89fa820eecc87f0af55c9e87507a11f2bc3a90716e5249e9652aec58ad28e5ec0ce9d88b122226579ee4bcab1a62824049f8cb28e9b84fc658d34dc3dd3b53c1fc4889f26e13e4592f23c32c5792e15e11e0414fc973642ad3930c27220e3a8ad2ac2c921089244cd29628218648a361a61a65e49729646cb9)
(br 108
(k 9 25 0x9e8338c0ab218653ca5a7a186224cd524898990698bb4f4a395b20c2746688227a27a618a4ae22e45708d3dc46c9ea5e4097915a4e45c4bc8ca4f4d494f21eac88108f27cda8ad25e29613e2341dcc325e60c7b937564a795b28ea2999145302be8b18822962c88905e52f514618418ba1d4b99250b210444a7211e3dc61861ab643ca3861a7a4e5610f725e4e86596146c910b48a28f26b4cc8252ea104ac96319aa49570cd6048985d1ee1ee9c8ad5944e422644841af229e9c855a8628a9b8591675245e5bb2544e525236272b08a28f52ae32c8d94924aa585e55b2ca674a49254bc5845e57127255c5e4b2889b4220c31d4b58c8d82547ab429b84ab762723d42bc354bc6b0288448d6ce94906a20c4dc592c21285385591e1455e4ad0bc95a6b828a8e2bc4c80d912122514a7a72668b393728e3d4a78af18e104a59574f420c59810ac64e80b8ab0b31044b8a919a22432caf2864f48d9470b331c3d49f3dd4113f0568ca13244caf5143c82ed4515c504cb14510625c3c8a71325049fa961064f89b9412cc9e80e859a9655c9c93f4bc097976338995149e8a712e1e49f9372045848f1032c652c97857b2e2c2a78bb2e643c9e84130c22c409392962ae48c9f92f2cc4788d13e4f42bd3b1527b850d4527e2266b93b0ad6bc5dc910f74bc4bcc30ad2ec244618ba1125393d2ac17c4594127a3dc25d130512642247509953c30c8f0bb2b42650f31d01)
(k 9 31 0xc08912ec3c90309f31c4b85b8b311e2c83d0912d5590af2bda92ac8d8c711e2744094721e5148d08095ed082e9ae5a44d8a28404af4846393e1ee2e257ab215e5159908085994f1212bd4123651c31d4521ed49692b2209521772ca24229ea28c721e46c4e8512bca383f83592113a234af35c4042bc8927c27d691362964849689d2362ce53cb0a8a15e2cc4dac61ee87969104a9114167404899522b48789094556424cd72d24b52f08f91240c2b4812961844b8bb15c2ae409752fa0f2a298124215a5594b12e23c8304e95e2ca3aeb18711ac15a821d42a88f2424ec2ca1e8a20551148312f5645945714e156434b505118e2cc5d8750ba25c5a9b90e21c82a5412341125793e2822a46105d9ee4bc548af244564bc8b28082a49796516625c56891404404c71a65c44e8f29c8578ab18e6184f4d741c7a83082b4c30bb5dc30cd703927c4b4548d74bc56cf50412b64ea422aeb28c1a8e1eab0972181054a064fd130f252c7b93707931c1e41e87baee52c3082898e1ae5a8ae80855a7a0b316a2dc9e96711643c2d54b057a8a7b85a8ba4342d47910d55c6182887912e63831c7929d015940f22d4771ee2542c8ef0b5204548d72360c4968f5122979691a627499025c639371e44689f2ce1ac1e473079204a084a9226043084f9762065a818a7221e548a18aba1e56d2f0a7a8a1ac638c32825cd4b40425d6128e27431d3d1eaa48cd))))
(br 64
(br 120
(k 7 24 0x2645cd591dc81a5e47ca788192a5a8d128a3641b29f92d13a22cb193b2365588394e16a4bc8916e31c59859cd11e43640a730d572c64fc598b28c352ca388b30247c9d18e7a84890126c1562d2388d71d48784c96e5c4488bb1661842c94911a156254a38d73643e81492f2ca47c2b98911a3d5b507b2243d49b33430cc49010f29089093b25e31c4e8b71661e4a91470ea4b48f83a96e2244d8a722a20c8089f0cd364e9)
(br 116
(k 8 36 0x24453c5853f2c634cb292d14752cc89212e44d8489ee4f444901039ac22e45495a13ea686336a684bb95511e5649694b12e49432972644898ad0c24841693d1125048085b13663847c899725649289b0c34f444b2a0c726e328b926415aac8acac6276b8848a02042228994542b4449151361e43088b12e32c5b8ea25416e5489113e4544988314e1d46189918e26c4a8fa1634545501f5714ec07758d5716e2a4458c7276558930b22442b4b926e2428f99a19a1dd1b)
(k 9 32 0x2b6584969226048f906454c288992641c4d94f0ba66423e40d7722415ccd25a0ad5dc4f9ea22a468d0a5e5c8555c908b2b64b44d8c368448861ac2ac88a835124234548c30aa3d4790dca2635d3d089a767b89515916431cd121e1d42e4978f71863d54914113f3d5470c71363d49903c9861667a8b70e22242c89793201da927a9ee13d3451333235c9d063a9214b5247b913274ab92d27e2b4ac8b559418612a2ec8a9a2234658ac9223dc2449d08213ab095613e3448f95b1765c90f1632c24dc9292f27a1eeb882444f97222c7b875282ac84888330c1e90f1410a29ee43c8d865344389321868a8612ba2ecb3040c9d3d42ce559a2a380f245458d4b2e44b877282ac88d13a2249e94721e1864a85929c4bc898cb1566b88a84893b13e22c9e91513243c2ecd71eeac8452a40aca090f13251c488590826682ad5928a53c12e275713024f4f511213e6588d9a223e1ea4f98e3161a23d54521a4dd3b04a95730d470911ea4dcbe88911a4bc7b96511b3450f13d12f43c4b84f29e47c4496528e668559ae156434b28cb11227c4f5592ec4ec3dcb193ab08978a79765843295200691b1eab88612442286893e5845d8cd1ae49487915115604a3972a49b207929e1dc8f93b264514d30d3244ae8a294f1125850312e32c5b8bb0ab8c721a4dd5927652cae83c921122b18892d41ac8b13d25e54881a7e12a0ce978fa0a94ec9b0d9176688f70b30b3344264448650c23dc498cb0ea5686c92e2ec5b89d9361222255d1ae32261cb88972ce1966b89113231c1145f16e5484fd992c65743a9591a62547d0ac93f20c4fc9908252cd88a92d4244618c716e2acca8d713613e54a428981063c89126e054189b72d45b86d14e26c6c8d715501)))
(br 58
(br 104
(k 8 25 0x1ee07e4a8638950f74ec2890f0b2ac9630d64f49089d8f226e5683eb2a46caf09d95e4e8bb07925e3dc9e9152d42d4978bb23e58c4f4a397922a32c8f88927c4e9411b223c468aa04d97627453d771ee43cb18771665788d0c61cc4791b244b195e1f4308670fe2b24b86ca5e3c48793d29e52c36a4a98e5842bd0d0af25e52c9e93a0ba598592360912cc7912f2b23643c8aa0c7154ad30c12e154658932c2398ab1123649c89958c468b2a7e4f4bc9b52c25f4bd839a6e51cdb85a2727b89b09930c4e45a49928e1647d0c218623e578f724460c9097626e2826ca9628256c2c8792424f4b48245392425a43cac26549d09fab253cb19412fa5c4bc8492d22746596528e654ba8611760f65aa1a8984c81b2598795254b2f61e24bc9e95e15e58cb715627a5f4504f725e2faa584a92f3c412478ac221eacaae0af564585414fc15627ca795926e234a593f0aa4489b1862cc9e9612aa27456479484f5)
(br 78
(k 7 25 0x4895e3dc910822968991f2ca20c8793b09530c579692cc2c8ad364308a08e226c09b2bd491e43c53903d4b35044f8c72762b43c8f115e30cc484929226c6b8510c2b08166488ab1362ec5385316e5a4569a904a1843884f504550951f49e921)
(k 9 34 0x97364c32c64ec2726c93b2bc2a87d17635c2e61671ae3ba5e5a8951ea9f8b528222c9c9490aa1043e8912ac254530d7296449070b553c13235a7625e5d8a716e78881a7a1b27b8809151564f4b492d4840d90ee4c93d242c58911ea8987914f03c89f9124855929e4b4b49492d4838f511a504658bb4dc6f40c31c4d92ca524bc8730b21e44491305a13916a4545395729e2dc991e2235011131542247d3221446bab22ec30907282868112434af0e227c968c3564839696542260ae8985f0fa4544f8104d930d5911e52c59a021663c9b13221b2b887b8e22ae9e8312763c4838b7264309211ea29cc70891667489b05781dce927241cab0221043994914e2dc30ae20c32645d8c70fa664488af5042c8791122d48683924ecbb94f56cc89126d4b888d1362ac3081869f8c49731eaab92f0c5b32a094b5542bcd729e1ae5b88196556430c578b543c991471554ece9074991134910c8ab2164489471123a4790ab93b11ab29233065fc3c85b2862544994d322244a7a7213959423563122a48638af0892825d8913645749c99129e28e7a94947cf109f9e252ca483ba1e2d48f89122a4f4365794dc26e74897a3e3d4aca42668a097704c95e2ec4a8b50cd524979e2194264598af244b489b1d20f12644d8e929261874a4241c9ea362260ab224868f10f11f4538c7166578449ae184b88618f25a561027cc70a61fc818cb1261372ce2762494f564af14b3a44792f07930cbe8ab0c28084c9363342c91b1ae5a47a83d42ac4f2245641126c94b27e4b4258b344c224e919a26c6198e0cd364ac857a024b4990cd46c3d43504f1643a4b7504104c387f2762025592f13630c4042822bcabae650cb594f32227c8393b31c928312d25e4aa9b5264334e90aa5f42c9710c29c85c466ab215e364be94b0c24ec4b9374044d91b1c41cc6694113630c6b8f5484ad)))
(br 76
(br 120
(k 8 28 0x1691ea6c86122a31c9c95503256c3d42ac599a256c8a88f14e13e54ab21a23e83d5412ca3588310114f2aa5648d92d106134468892ca2cc7a9a24d856ca188d3443e9072aa6194703e9663d44d8a952c101364af0fa6b8404a91ea25cb703647930c8393b3024e4a085d3225544d8d724a2ac548f524440cb90d712a2bc6196a1865946c8a916e4e84887d29e2ac43c6b8791227a89b15221eac8ab344449551ae26c498499ea5049b8731a640c694a913a46caf0d704993ab89721722bd1f0a6a8a35d6914f4e435c87a4a1363d48d88320634c2bd1f2545946b89529e5aa5e1262bc2e56512224a6c8611854044a8aca9e1b2a08893a45a4224d71864e42994f16e47c97977030c6751d412b20e20ee1145cac6126114d70c7224d286b84f23e2769c96a21aa286bab24dc51d4f5942543ba1e26c2e48187d0c329c3b89516e47cf50f5244cd)
(br 92
(k 5 14 0x4e90315e335650c24b4538d3068a264e85992256444866a2a9c8e9)
(br 102
(k 6 24 0x2825690d2aa282569b21f4448d312e24c5389b0e92bc2b4f513c565870d760419d4908d0e2534da9a930a5245388f21a9c8569862b287859137302488ab96e47cc88b5)
(br 128
(k 9 30 0xb987d254449b51d22456327e3dccc87927a4bcd38a58cc8653061a22cc7d18b1ec69b024fc5349144c1a6c095b25e5053713714b604d71372964e46193f13e1372a47d15a4ec6ba9e1562445a91e27635c8984529a554b8a1a0ee1410ca2086d09a25c8a84496a1ac4695e52c29a6385911a1eca590312e1dc4f84a9566185a863a26cc8898b50144ec898772cc31c8f0c729c1942265a94f2bc468a70b45b80c744c731392bc8a8772762490f16e59cad0d315e53d371372764889b9360e62d4618b718126e52d8b35c3e86189313e2dc5988f2962ac4893727e4e44d863a2668ab22ca12a27d3f2c61ecd109a1e43f93909522c3688d0fa578b70d90f22ac9f90f1164988314e11229cd309709f19415e258ab126398b72b427c910c2092365032961ee1dc8988327e29c368d31162ee4a89120652d3b0953022ac4bc970ba1b44f87f22652c1dca707740c344c70c72b450cd329e61868857b025241288b1221949b0399672922343c9a243cab87b2060d65694f1132c64d89127622ca58c72a40fa6889b1131130c24a89b2b4619590de244b30689ee30eac8c329e1b2be8579222cea093715952c4d8579528a8b190318643c2a51335d45)
(k 8 31 0x13e4e42e2a48913d4ab8399ee4f54122a27c9c87915e3a4b30914dc8d90d0ad2722cc710410aca825142ac5f2965ac4797744cc71131223d53b03895e87857855922539473644d87d02bc9130246ca593d18e494b491512a5fd7927251c8789f09f1c45c4e90915244d8a78fa5483d4a085589e9664885988243c604c72363a4d915a434c307d6442ee6c8c30950651e47b87f13a5040e66ca2609f44ca923e638296a485d0d62549e95511e4dcac87f1ccf523613e30c7a92e0a49433dc9f0952c64bd0f13915631c9bb0225e618448448954e5130953648d93d0b1a2a488328b28f743c869410b21664893927aac89eaaa21e13e6c8491227a825cf723e152152364bc88a8991b12256caa91527a4e95e0c99412bc6528e5542bd3921e4ec0a89112a18e6189b27a454ad34452cb191f25e34c5789527a5248a8ad21e1847a89b2dc28a9c89eb0240c3094b1226b8b5)))))
(br 184
(k 9 25 0x30c2acb30d91527886113e2ec3348f0792742ec7491b11e30ccb1492724188a8cd2b62ec5b94d0c22cc7d07d21e5344189f27a30c3c92a28215e488e924a2dcad13b0a944c8d8590c230c4e98119a27678a421223c49b06b09ca5e4898114144c2453d0f11164e49eab22b24a87d0822e65b84fcb190321e46c9122a524b287d082145610d9184364cd35c0ca3a4d90ad514c09070c259436456a721643c87d28226c209211663884bc514af1d23dc35c9fa2648465c484a59e2c0897afa1ae478578ae8f15ccab0e907d4fca496722a40c87957242b093d2a42882bc7d164ac83c8aa4346189b0e2808a2959019922144244ad0ae17c8d9b241c208b3091164808f109152413a488ad12a59c4b8d91e42ec638f72a43650f0f126c5b8488fa688558d1122282bc86ca92134b093d1e25941649d2427a82ba59513322435392aa494b38652ee56c1e2135653a41e24e8a5af24fc87a5e13944d610512726683911f15e11f5e45b96753c9d8cd4840c72742ccbb13e2b5210a21ac3894719a7a890890a3eac83a4a391f24a7886b0d74bca687d072334695792c2564c0a920b724c5d88fa264fc8791b3449f12229c8d9830654bc3588330a50c478ac95a14c7a89c94b34431ca4aca2b2868b29630ae3a457a26246ad81997d11659c9c89f2ca0c4878f5292345610d10663a5470ad0e2035524d11e453ccd0a5967334a38e90af53c51c878ca12248c8d9392ee594c3ac21d2ac87914b3444e88f89d4bcf1364b9)
(br 196
(k 9 34 0x4dc15ec999d5049e9d132a156b395a43cd493b362156809b2644909810b25244f8790669b2538b316e0ab2448d99529215a184b095514e2cca48cb5044f9d21f446c3dcb090d176898c716e282484cd0915143e86691b16e3a4c89610c25154908689b8cb1f4194ab4049e84ba4219c4f8bb2ba2b4289590ab1ae4890f0569226c8bca8a46c3a4cd09f31caf14141ca90ad26c484c304895a7a8489451ae2dc4d8610823d49d08faf24bc8796328e3a4aa95b15a494e08978aa4dc1c8364af292534838831661341c8bb206b086c93a01a7a9720fe0489b22dc3655b23e5cac635c35c9fa5e1ea5344916543c43cb294b25e40c83877072364a78c30ce47c4f8f52b63c9810d717626c4899a18635ca7945302594a5a8e2b259cba981296e489db6a0b72e4d49811060e474912022a7658c3b959136b284112253c6748932243429266a4a9c854a82136309210890512a48a8791d26d49c8b313620c4f92a2424bca5897a9e2ec5ba021124e43c92f17643c6b947274f10898bb2aeb18c38c70fe3c85c93a1863384b8c317213c339410fe9f8488b918e3e85d8c39720ceb1ace2262f8b705ca768782d9361495151b0d911221a549ee0e61e45491b1e22dc4d92a17629621eac9722cc2c84aa82122908224bb3dc254b73d4d1)
(br 172
(k 8 28 0x225014dc5495a4e4d881930228a489912aa2aca68c72422c636415e5e5413a42a474ac21d2aa854a722c2a293d0ab26e26e584418ab0c627c894051308f11f2a54f21a14e7882447884a95e548411062dc9c94d112404d709d9b23884e5151122cc7d09126c618ad857a5e1e4898a19d22b453d3921a43c4540bc7d5241e28a96521a44dd13820ad454a794929a32eb193716356c5d9131ae43d610f10f141d1f2aa4943a447d212fe43c289495e44542cc978af2b6789396445942457924210492820a2a43ca4b0211f27260521224b908aa9e43c45507272292788f71393a4524251361b29e890912282b299a1e23344a94b242164aa98109a12e2ecc08cd5e48786caca524c89411ee4f4f50338d92e43983f92a26c4ed3f06721e44c9f93d2a43645d9222ca3c427cd91262a47906727e44c7a95529631c5d90f25c31d070c310f2ec2453b16e47c7889b5d43646390d3dcd1)
(k 9 28 0xb90b93a46a4454839723d5211214bc6b9451ad33456868889115334a2a7212230c979991a26c8788a597229eb08a593d3d45152f091644344a28e932abc815278a926b91315a3343a451c7897236431c5d991344c18952ce1a27b92f0f1335390f12aa3a4898cd5dc068aca555134e44a8f119ac086c8b92ea644ca9992f24f4bb92f1ea334748e20dc9222b4a91a2908a21225244b89515a1ea39813caf1752a4b09491965696719620c4b89f14e4882b46131c2746ba96152128dba7a22c4e4899ee1ae52495073272244d13643e88988226c2ac818d32c631c2f8a71663d45792512a184c30890c26686185492246ccca420f73446696e12f2a4488d91491844191516534435c9d2424e4b09e204da72688f51c419a31d391861542093d16626cbb9951061b2568cb13e74a820e953c6b89e9572c61f4598d32963dc74a8228ad981cba24841b2a0813f5e541514a90d72dc748b28fa4851304a9792bc2e8f70f258428a549411a6898830953c4504e9242ca80ca578f744c458f12923a44a8d30915546b8711042bc3c8911540392a4731e21c474815541364328420be952d6a7626c6189f9411ee4ecd10448d92b4364af0d33a4868f12921f46b8a260501)))))))))
(br 88
(br 172
(br 120
(br 144
(k 8 26 0x4b99a23e276a78b71dc1dd9714a29c4689b092668a684ba9e3ca0215526ea795d286c189db1a15e7a90713b584a092d152057a029d9390c550454c970af4fc96ade05d9ea348791224ec26cc509b254548521ea2da48d4f0592aa404c29434fc2ed611555051505aa0212e624af2aa41c2ecf528219a2bc335010a453ca956c20c254c69832de1ea25caf1641c93b02545a95e2e85325a0f4478810f21b49f07b11e2549116328652c6998326c1e4a514d27619a20d4f136255010f50b212a1d46287aac250caf0f53345289215e54bb216311534d3b2824b47a87aaaa0f2578528592ec614aaa726183a9030973d43792315550430c9f98a25425a3c94a186a18b726e25a2ec4f896a5e504ae901056c59504b71434dc6195ebc84b95529658c459071361fc6696f22a0ba6984791515e488bb0f5234b9)
(k 9 33 0x25e0b2857ab641a761fc4b9c51222ec30c9d9a553ca3a5a50c15e96a6e25e15e91a0227624680aba43c1869f93b286276b18a7a6e2ecb494b09f95e4a90f5542bcb185797128eaa82ec1ecaf1d41684d1521f54111a03a2548094a14a5984a0b213b2944a88198631a30d7913b26c58d6528e3a52d21e575750770b289514a56cb098f1669d9474343502bcaba1a4ec489995d4749a5322584b6896aaaa6834b0a05ba5a3a53b13b554ae94728625aa689da5e25a9f857a4625a618b18ba40cc514113f5549d9233340b330c40a5a5e4d690f28651c4a85d5714ec5c52313b4dcae98519a2a82c85d8a6122295070d95844c81d21a6144d9652e451cb192f27e4dd1f02cade51cb51ad14f26e47c3498a21a529611b223e1892d09b91f25a57b4a15d47c5d8af122154b7891b0a26cb08992e42bc4b4b9a1a674c291f5543146d12a32e6344d96120e4bca68b0ae24b4b790d4ec0ea314cd1d230c8396117217423e8099d1d22e4b69856b450ca55953913b1862c29fa2a31a664ec94735258460d790f65b43487d2e655cb395315e53456d6112e6c95511a204d48b90af164668b529eb8840a5e2aa9d93728625aa090f30a574f5))
(br 116
(k 8 25 0x6989d89289da72404732aa579710a51f422c8113b13e54839b3227ab09a643ca696124651cad84f12a404aa94b27e4b49c9222a64b91511e1fc0e69e95515a404a385729a5844087f28212a27a409994b48a86c8af4949198612a2342e844952364a385512222c568810ea25cab12f24a7b82e6b78559ee9c8cca5a2b4a79472f650c33255a7e272a68a9a821562945994d1534b42d0ab27e9b89ba960e6574249a629e2b4a68cc9a64087b8a5a5a3165489f106478b299529a614b8ac2055a72294af15534cb092316623c408cb4051302ad131a64fc4595710243d532c21250d34bc49481202a994d08a95e2cc2a9562dd3b03b9524789698648c9b02444fa72ae96130a48c59836aaa20425c0de57936928928c54b425a48cb898522c4084fa4a2b4778b3164b9)
(br 128
(k 8 27 0x20c5da4630cb18b291555c48c7921e25c5a939434434a51222766594b0b54848181e4c30bb1544591e2864ec810b522a5d4b19650ea1bc2e88111632630cb196b06215e4888b0ba2b4bf88f0fe50d230af2ecab09d8b1a2a314a9a464bc3c87f12252c878970aa204528c311e4d86193b47c16948447c812c25953b1534e44c8b728e5bca093d34c48c485633061fc4b9531664fc4f4909632824fcd317647c9c94b4dc12e528af2ca18c8a9411662ba918d31767b8272264b512a2e662956276a98432961544088f08f0af484790af2ec16d4fcb99c54e4c08bb2f658c919651968689d92f2e65ec818cb296a084ec730aa47c139650ea27a4090318a2dc869a616a21a579413dd1309b93d05723c8aa7612f4ed0d24626e34c30c971768f9750909361dc6191514e578368bf96362ca194d23e5d4538af18a8189e88b15e3dc26cc52accd)
(br 108
(k 9 31 0x2964356120e9d861a8e0af2953d0534dc568578c8986a782e9a2968528c30944695d023c3128e2ac68a5a6549ea9a0d4a184b49b89f11e124bb2761a28784a9223dc9e8618a91765289e95a9788392d14ae28a789d8f727e7152d2864dc9ea461612942548f15662c8693735240c919471955751310f13b14a176619471470a41293d15244c568d14b56501d57110271468a5a2a85fc9ba5a22c9da3e2c62c28992f156714bc896976574ba8b195e13261896a8e4dd41062d612e2d286d2ba1c4688ab0b1937594c196f1ee34c4593b25a2448f94f322254b88ea5342a90d4e42ac27aa9a464dcb090f2ea4358509b94a668176b08d14b44b42d2ca234296b88ea4fca19852ba16329e2344a8d120cb29852863343f9072ba4089eb321575758b16f1764f44b495316614ae943534978b18754dc2040fd372ae1ec4696513d4bcba9852ba1c42494329a878584312b41cc25d7f2ba4dc5da827a841822c5d94a0946987b19a13c4b87906a154a788d3165b57130a5744e4c283a3443889115e1b4869721ea1cc4e4b1a3e41c5854f11e3169d8b921a8a83e84ca262b68388f2f251c568bb07d33454c08922179574a5047a264344ecaf584244458bb2ae33469866a0ebf85387d0ea264479861472c625ca5176334ae87116344c810ad0d34f486a1e19a4e441d4b0c648ca18d34dc1d423c0fa1547526e41ce2916408cd15e2ec5bcad01885ad69851327a8868818af41c208a712e0a661447ac20820ba36866b5a2cc9106d5741750f1ea13e528ad2e525)
(br 158
(k 5 22 0x15659cc98972064b4c699530a2345695709f2d4b888f1ea51c5b93b21e2a44a881)
(br 134
(k 5 16 0x27c57a4a16c3b8cb25e9c87514a2a45a89522a5e4ad965)
(br 64
(k 7 24 0x226226b095b2de40c969370fe7a83f91523e56d4f1523144496a1223a89b10330c56820d2d1865d89b88934c2ec15aaaa3e5c85548b20e10c2a8f50ea22a698838c54dc2ed6f3340971164f9ea34c4ed1308312227c5a9411a6968ad2ae25a548549962825d9ee344a390f)
(br 156
(k 8 26 0x9f92f4dd130e64497b15a8f94324632ca79572062de9d8c30732c64fc59d3b54c0ba5791f34425a1d5556342bc9bac20f22d42eaca226c1824a9d889aa6909ee14f19a3496118624a2ca2a186a38b702bd254dcb68c32ae40c9d98131a534b08c51ee5285bc4553b12a5552117620c898a513b14a454669573dcb992d20651cb2890a3e2649b91e2062cc0ba819472ae0d240c5291614c4d859a76242b093734c2e23499a2b40f2349de1164f84b834a761746d2de22a4944f9ee14a154cc9551321a6628ad4b46b4b898f09731437841d2529a909850908baaa8378534544c8b72bc0ba6289a2de3dc5d84f344b9)
(k 9 27 0x1550a59763dcc591e34cd48a91073342b683a6e44c2444a8c31b423c898b51a640c9f1754ec50c1961acbb20e55c92aa630c3dc7b15529ab093b2bc6282b497122254468a51125849d84486924a17c618a519a478178bb1245bc5db5229644ca188fa7e0bc9d8d34dc26e4b8af1e45716105bd4f1cc4d86f0ae11e7a8b755440d130f716ad485d88f1243dd3b0aa9251cc8f94b20626c6993b3522949f20c05a4dd5529a50c8a91f2ae4fc6684495a4ecab1150833d4928bda3e13e34c918c311e56c5d8f74b422d3f15a55c8193b0bb294b909f2760914ecab10634cab8cd1761ea1ec62ccd2b425aaa8a9a3ecf90716e23e4949693b14a4789daba50c2ec554a195e4b49d94b1a69b8559133bc282cf8ef2ae534a1b322a61764787b2ae50c9d85da0634c8f9862de4fcaa92d2b6534315371862b44ecef2e563083a062769f8399a610344c9f08196a5744b9073d4334ad08a9ea2a6399ee1244b9753d45688d1962442467aa862821fca520e1134b5371a63348191f29a1eac58a92c24bcbb12d15a2865d869a3e2868194d09f4ecb95fc1529f972584b68ada5a61c2e54b3422b6c698311f5e4aeaa62ae919250ad9221728fa762c2a68b0a8612d5844fd132d2286aa85ca9a246c58a1a4a122a7854cb94bcf708a84b91664c66a7e2c223ea9a9625e838aea86172585230f753492b4e0b953c116a98cd4fc2e48fa9a2cea18aea4660c9285c9232ae334818af2961728f8b54ec2e4aa8c516a3d43b8950e452c4fd61246495790d315e40c8f9812ba48ca58b3b162d46685c976495a715345405693e3988f54c668b51614544a8d21d822cb91ea1dc7785c88f15a1dc4a8b51dead85c96124a27c7a8b508f1d44a8d21728f847a2a2b89296115b4fcaa90729e12ea68b0a96206668b504aa5a5dade1614ec489071ea2ec4a8ad0ea50cab0f52aa4fc5546f16e2de3bd230a50a55352d66571484a390f)))))))))
(br 184
(br 122
(k 8 29 0xada422dca98ad17643cb950ccc8912ce6a4c298d2da5bdb92ea2bab294f16f5548a94b0ee254a084846902946931e909412caae94b0b74542d4990955ac5951f2aab48a1a8e15d24292af224252ca393b0fa5a414a5a5211a44a82ca82114cc8b54b4242aa9992ba494a096508d2952f0f1172c487b9252ba4b4529021720c54d05293a9e88a9a20af27e30ca69610ad93f23e78ac65dc23c970af3dc47c9f08f28e9e8b19671862ccb58b924654c9e91f2ec4f53b07b44d2d0e220e48cca93b19a5d4a795a5944b5690f14bca189eaba43cd9)
(br 137
(k 8 26 0x9f057b1654c65830a9d93f54c7b95e50ce9494cc8971a62de978bb29e40c34d1f0e928eb0a725544bd411231968094b27a2464fc6643ca7a47c5b83d8911a69d8578cb206b084ab1213f54c9e9250bb2ac4ed6109123ca91c5156a08b694d296664c59530af4f4665031032e48fa721032e4c548412327aa98714e4cc96115652c5c855102654b69b218f2e4244d90d948cca8ab12a49454c9d13f296aa8a99215a45e55b1212d22a49795566463ca9a821725b85c8c52052d0d31b251c919552828689f96329647c408b90aa404868b6b0a4b4d1)
(br 157
(k 9 35 0x48ca683dc9fa4a28e1ee25d5724258c1a49d494558cb15e61cc88b32c6b39975bc8195d2965349785ca3e9c8a7a82156b6858d6956c5a55528641c878484b48ad1323345b92f28e34c87ade9e8ae84792f5bc334454ab4846991f4044e44bd3d3645052d13d2720af48c5ba826884fc690929ee9c90728656c548af12148c2e44e52315262973123594a38d909d534ba99129624a3a89295b4b49e89688f5041dcb50b56246895513d40422ce921eb089c8478a91226448195d5bca18f722a2ac409552da56ca792f16924a9094d0f75849e8ada5a16e688d9282a98174418af11a3345994d0c54bc838d10ea9c8d921e584ca97512a2d4ad9652aa6a48a92320286814a29a7e56cb095516116157441848ab64544545b95d2b6aa869a8e2d213669aae15d22ca397304e8a64f91f2ae3bc294770da3342e4594e52529e052936928b729e97849557272838272698af0ee92a1a15559451c55d554548384bade56c9794329e47c8695d2c21e42941a52515e53cc68990b274466a723647508b52c2c26a52515b41ca194729e5b503054a4647c8698940451c86a9a0b287e51cbbb062ae2c99d165694a693f25e272c894b12a5d4ca84cada554548839b256d2d15b09f14c3b9750912a41498916a2543a85922a50c8086a54f5a52114d43cf1)
(k 8 25 0x3b83b9074e4ad94a1e29189921e61878a5ab184ca1a55441c9096922a434aa8f22a474896a3e0bb30c1bc918a54e4b911f19aa580eeb188130c74a8e14128e4e454d1f10f19a9f9152d6b18a940c16d4e4af1ee3a4a3a8632c25a1e2ad97530c4a98b30250c3c50d22a5dc8f8e91722b4d91214bc454d11214f44345b49e9152aa2b48694d2f266a02152282161174ae94d2821063895e66450440ca1a7ab484e857a365049f88111e65a4215254c419672865347893213d59cd10bca82274669b21b27485793d47c56cb9057a828685c86593a2b4a588f0a547c47c174a695e26cf10f12da3a85c99a30c2e54721a9c8868a52ba4f44097529646cb295520214a40c8d9752ba9094d282978348aba5e5ccb08e905ca3e5847b9154e46890d12f404568631662044785c99a15e8d9650af48ca584ea7a246659472dd4f))))
(br 178
(br 128
(k 7 19 0x23ca92943323a8bb1a22ad6913b584ae8aea2658c6282a4af2f229e9784c9865740b72a481a469d897ad20af48d13091a9e34cae9131a22b4409474dd4119918a48c3e96d04a0d4a58453024355504114a46c9796a0b0a46578c0a763a481a2a1232bc8999647c62c9d94351caa957296614a189b26e788d11375bc1dc7f27a152b089198640c4ed2f2a609b9562d43d92f2bc8f8bb16e2945848f19654c818d344d39)
(k 9 27 0x26e9d96323e29430c2bc4d86d28e6546196d554409e21ea91861a1a4bc58c27cb18b49ea48c3a87a976789ad21a51c56a4a176ae8d10788bb2aa8a848caaa2a584af0af2a44086ca8e46c618892da1b258ca50f14bc4ec5545495e868c50d927648ca39810e27545b95515a26c579ad1322a4369a94941529291b26e584aa8ad0815b4e95040c3504f11d22b48791f24a2d27a95d1a2bc89d85852d2daa0a9a09794a748a08ea5b46c92516a2ec554f54f41635a4f107a1645d87a92d276aa94d21a344b90504bb25e4fc9d9473c44c96d29e5549183ab320846643d081164c48ad22a4f43c8a929a2e4cd02a52d13eb08d12c62aab48c53161d2a693d2ba2e486a2630a0af172365852ba504558ad1831d4cd1ee185584731665c8b320cb18de2dca39ab274668ad0ea164d89414949791f0752ba78824a5cb0aa9a7630a58d43062a765845a8cd55434c1b48b15e9b93d05acaf173274a392325e43c5690723e554b0a761fc4ec275253643a8973a42e49d8364cd0993c49db0a246b093d2aa5056d05bcaf27e51c878971ee26d3b25a4bc9b8b717268813723e50d633c45d915342294a098121e2b4cd2c23dc9e8d125e3a599027d254eca191f27a0ee9b83d18a2d45d9521475bca99412c24dc468528c089d15a3b89fa6e2ccb6857b32504b09d215e25c699723bc5acb09533328184f8d92a423c5c9760d9504b08ea0de51c50523344aa82bcb915648c5b8751664f4668a93142acb544d39))
(br 122
(k 8 29 0x44cb712158c2a87d1a23349f94713e2c62dd692ea25abc88d13e25ca692527a32c478399ee25a2a8d11565d8810b1a5a4949ba8e1e2669121472dc9d12d089a8e4a9612c6344ae84b4bb63c9d87b11a48c48c4b8834549292f3644f41d4788ab27a7144e9994b4929320d91962052d26e5741a93b2c62348a847a4a24a3d8493524bc4c83da4248820d6d14a494ae9751993643651528e584408992b427a50ca98cd15a4fc7b96113a51c97af2aaa8243c3c8b9)
(br 160
(k 9 27 0x4c89caae314ca92515b3c4b48d31253a44e4b732a1129085494a5a4618d493231e9c89198a2aa3d8529d25782bca52c23449ca061812bcb49394554f05796932a34c4c8ead085795509c8629521ecaf1a216e4d88f15a2724c8e953c63c81b2a6856d10351c2dc0592dd4f3c4bf8f71d251c68a5a1c52ec5688b13ebb84846912158c8105d947254c597725e6049b9152724944f8ad36415a918d918a294ae97715224a3d88111248848c809552bc404b716618c30c830f61863988f18a13a4094732c0fa32c6c94a254225551234044c8e91214e44e47b0f12466289b9212468a8de1e22cc24ab7874921152bfb422728a8b795a14a488d10a536414ad08972fe4fd5b10d2c66193d12116158c5b9390b70b756ca191529e7898b125434bf93763c4fc8a8d126eaa89c9370f72dd0109b18613927a809552ea484688d92bc404f704d9ee74a469d8628690aa8b718a5791218a54853ada0ca912789214eca39032d20daba8408a92ea4348d8b72468a89d9323226c8248f1122264205c12ea2a48693d494cd0af26e4846988112e604ad92f15b4ec484f70b7344a58629634b44847ba4a51c24aa9a060750812449e8b19762d22c8ad3029292f26e6c84dd0127e27e9192d43513)
(k 9 22 0xab89ba7640c978c30955a44f51323e32a968c5048a5a40c8d8d1584294f109695e2448993f1ee574818bb33250c6892323eb18b09b22d41641a2aa869ade96a264a86c94a4f423d012ba22620236468aa6978808ea47c2265790f2d2574b68d31b29b89b8f70a52aa15e80a2630c9d96369444cb50f720e1d2aa8689864f45acb511f27a4dd470f7404344752ac25ea792d24652cd689b2c6788918a7a6e51c3c4c31161569d855a3e2027b8b527a62814a555014bc7b86f302344c78d919658cb594718686a7211309f3dc6c89787b916a78b315d47c61a723bc40862ac218a868d12e42a614a7888996d4dc5c8ab0aea0223e4dc5912243cc51b56b451cb54e4b4823c9b91b332529b240c554813341fc5bd6d0cb5545552d155584635032ae4bc8385c92d0a51854e455d2317f4ed6f1814044a87ba5e40d4f04e56f53c6890730e27eaa94b2c24bc4092d30ca184e54f47c4eca1ab615753c4fcab4f4b795311e2e4918b34e4a595722641ca1847a7a56c8d8ef1021728f9033346144e5012c25b453c5b96a694c394b25a6542dccd102272628448f2c482950116f1ee4bd55019a9e9e86a55532a8980de34c818c32ea3496325e684a185da7a529390c795e30d555b453ccb9071566049e93933455429e9698f27e41c978b7276b78f719a58cb513b13d2ac9ca3e0aa2aa8f97209b204ba96316b54c5b88f1862a65283dd4f46c955a521))))))
(br 82
(br 172
(br 128
(k 9 29 0x59420661d570b34fc5d8f72d29e8c515e5f4a582ec7b96640cbb97d2f65fcc294b0fa25c5794351415e5992a13d2cc23dd118a5153916f534254f10992e6594a093f1025244fdd11575142d4b3434292a298d5e451c4090d29231c5254316f44c4f45aa76093514a19b22a6a0840889a824ec20486a8ab18c2a969b8a28ad1962ec911161c48989f9031e4c09691453dc40d572729e89cb5a58c2449b897a724a897897a8a60c89943272cc8ab937059a7a30d451065248f0955f4b089c98e3c5a514f29252ca289b8b258465aea1024ec31caf1863c4ba8bb13925481840d3958c0e2a194f55c6650d48c27e5a4a698f3729e855d4531e2d49fa7628aa498134a5d4b194b5c41326392f18525456a3e15654cbe8af0cd48c6549f042a7e6b82dd2f3c4585ad2ee0f1654c30f12a62243dc6187892f20650c5388b122578b365462a762c66954b0b713f4bd4912f2d43341952f5e4112a78b52fa6145904b95e52cb18bc95a9b89d94d19530c9796915a4dcbb844aa61376548114d3dc224639372d47912f4e521)
(br 134
(k 7 22 0x4fc4f98a22c3156507931c4b5570a90443156321e2ec18a3ca8e18a335230d713e28234ca6a5e48ca38cd0ea1283888131a246e28a91324a835c628f20f2388c319a2c64c8b92462ed7912d0bb13e55ca3a0e2e4a793b31a43c209392e60d34bca298a5843916a28ec29e24947b889)
(br 120
(k 9 30 0xc4488af1062ec638b713213e5481e43387d07d4bc188550ca0f21ac6912f2644bc4107915c23c810d71222ec9c9473522642ce3c8620be2093b30d2d30a57453c6b9432c648c4190f2761664f94718e23c9519a13747cb79d2214d9029c310d7694f56ecc323ea49750fa4e4174990979022b8d08d2062ca86c92f10423d774b43881d05793b29e9699511e25a5d8b70e24a82044bd494b4bb995534be95d19a3a45a8ea13927c33a389794bc58d5b28e1746198a00c549152664ce9b25852d059b224a88110a2dc4b5a12fa574c29450e218e1c48193f29627c698a9122174c519a3a4bcaa617246854853d752545b8991075147a8a49020ce4e47a882292cc9612461c47495d2864dc66a8225a2c62c662a925b4d08a7af233425cf502e9224bc4789b1562dc668b535c2066192f19a0915c4a795e3d4638ef12e2d4a0ab614f27cb8a3e30a3142145a8975bc128f52e41d45c8812ec9c8694840e20fe7488516a1881118a50cc283483a13e5c8990b733a35c790979d2a0812a8a194614ce8d61742095b29e3d4b69912f258418a3595252565)
(br 116
(k 7 14 0x1a12ca55ca3838883aca9c9a5185644c089ca3e52462a7261ca693b1226946950f296655372ea1ee489561225785798627c4f4d30a92a6a085b8b325e27ca98c323c22cb1a961a69b8698af43d25029865494b90a927a61561)
(k 9 32 0x2a64bcce98a0fe24c418970a491224c2a8d605c2ec410f22066285d86b22c50c7b91f2e21e49c98d27e13e4b93b1164689c91f1762b4d31532d40d727d7532a0d62245bc9f94b44c6684f9aebc863a7650c9c84589b314314bc9ee0fe35c558bc92a29ea48a499a1124d90750412ebc90731a58ccb88108d2255b2a4a947cbb0aa214a09992ae5d49f87910656c7b8af1223342bcd70d32b47a85d96a4e453a5e183224524b08979ea2d4468beb0a5c84a027c5d0e57910a35c4093b15a2d41287927261a4243c3154702513eb287527a12f694ca8a29532ea3d5410d723cc28a0a926848f854d1f21e4e45e523292634c79632da53448c66939614cc9a52ea5f57106b08215a3482e20be97a8a6b44faf254ce282a8bc94b2b62bc4bae22a4a7b2a322d88a3995504292a9aea2821dc179071122b48f2452d14127e15e174478ad0f24b49fa7a9b89b8f727a6547a8b30ae0329492cc579371761881d0822343584b5492469e81a4cb1665d4a906b50451595244c2ac2152144a486931c0b30623985991e32c578ad0ae15e559221046393722610f0e63492f13e1f44782098e15e668b32a41222bca93dc11f175916152517209128e9688b09e9a640c878548b331c31d25112338449451165d85c49521ec08358bb13d44c8509fa7a4b45d9373021ae458791412248799625e41c4297225a13f26e9e94d2ae58c418d625a3c98b20e2c64b54b0c723c1e42ec6b48d61054a4a6fc6987316643c919710b91664f8b1aee54c0d69290a234979ee18e282a49710d76443a90f10a669026c840c25ca098658c879811de4946688b18e106504358cd1ee22c58cb30ae0ae878891ae408979521225684895e0a9504c89714e4d90b21c499)))))
(br 178
(br 120
(k 9 31 0x12d1830cab885253b29a5e4b48a2a727442764dd4958cc8896b026e4d089912f1322a5711572e2b68a59ea3584e44fd492c2504c89753023d46b094524969390c44e458d49132654c0967614a78ab86b94523e524a194f5c4c58a90d70ca5dc7a94f4bc514d32463c9990388772f229ccc9952ee3d4778a94bcab96929e644c09b92e25055d10f2760ca6b8578538eeb88aba9e176a0a1a1452722ecbca5e05b95e97a822d2cb98b2ee66445975302614b196d2c253c5051b14547c91a020c51e4a79850c22bad088f136644c09252f25a449408b58ca79451a5491de434a681a6ae91b29e3bc6921a9b8698ae48c1dd2f14940c2ec8f90331c0744bd0d684235792245980ee26c45aba2cc808d72da9c9c93022883b86516623ca69452825244682ed5d2243c85d364614a48ae9b2644210458754349c9322460f2869255c4cd09dad20ef58d490ef22ca694520246c6982eca390f494388751250ce4494f04ba3643c8fa0225ea289796329e514d293723e48cc8a7e5343656d071169225571a6668494cd2640eea48992aee48868d72a4968418d313e202598991ea31c618f204490f2d251c4ba4a604b89232ce4bca78751a61e4cd2da3d4a692d664810da8d315e2acab86329ab1961246125504a486324650ca693730a5853f2da34c448cd4ecb688f0c61dc558512ae2342488513b1e439859c83202614b096d2864dc5395e15e388c29b226e59a7218a5b45989d88134cc3143282c0892aee0d32c21cc428a94ecb929e29e4bc7f07f51c4bc97149091a026695d1728d86296d43ce9)
(br 150
(k 6 22 0x364579752c623c5b92f18a27ca944c246a0af25a44c80904a6149e81bb715413648f92527a2dcc7947062b88a094f28a7b8898ba1e486981)
(br 92
(k 6 18 0xe9184ad13641c6b8b3a8a1947129a13a47c328ad0c23494f1122147a8d90710f7494205131394dc08cd729e3d48d94d5848684dd391d2a4991)
(k 9 27 0x58c8982769e8d62c61b22929dae2584e90e946c812f218491815e4bca196f3a463ae24dc1c42327a3326684947134ca48d714e5b44958123e2653913d302c885848f98d2466657126e58cab95d07493d132b8a72604513a44f94717655c56869cc72fa152b0a721d2b78b7aee1eeb6856b32226274479ae14b204f50c7524ae8b88d72729785b92f09418a8989c9b29b85b8af1521529c8d726412f204d90e2264628971a6274638250e948cc329e15d3d47b8899525b43894f13235c3654b4f44f51b09911211b1dc5988b3a4c88710c228e35d2506b9562cca90e9524cd50412f2a5411615c43c94f3326a48d897a926454521a1ee0b7a5e8d8b1ab65dca196918e2c64fd3711b55ccd1611614fd3b14914f3646398629e4ec91a062066b967023c633354b02cccd1d28d8a70a9a3653cb39a93229790f1ae11226c4f8b315629cc893f2825dc6b8c70c35256f1a55a42d2a7a6e52cb0897a7655d3d0cd26e4ec979852d22ecb1a268d96b28653cbe94b2ea2bcb48a0952224a68335410bb44cb394b286306a4a6e0ca2e9912ae1b21e4a6ae260444c40ac22e27b85794d1121529ba76059a5ee294f2c255c4c9471164ed3f09b29e2145695b2966444c8f72c2bca8a47ca39ee9d95259c8f94d0f230c9e85499a52c6b95328a15247d2f03588acc83c99914450c8f8b223ed089781cd2f08d490d94dc514b093d29c4ec1cd632c22ac9e8a92264484bca90fe25c4689f0ab1a44bd490b21529b85691e12e619d226e4fc4594d186514668f71615cc4d9572762b4a592f5053909da8a524c08a733e21ec18bb32259cb889b932534ab846d4529250cc294f0af1e49d85a51b14e20cb3879224112548994fc56ca29ee28aab8d0a9a1495cc538b999a2ec5159730a87a5e5845052343501))))
(br 160
(br 116
(k 7 28 0x16d15e22cb797527a2dcb1b2aa798f404a489f29a32c2026c89d19627d2327e574a59810a493e9086c90632a2c29e9014ec2469e95b6d448c9ea8e26e4851327224246c4045352153c584f718b44c5755b08320244d9511b139292a7afa1377143494b302524ae89ba36484cd13951c3c46986929646c6693b5d427d3d31436450ca48b8aa658d3b0f744cad8898a951c51ca499a4f525)
(br 120
(k 8 25 0x5256f4ec5d8a793935ccb84e56f5b47a89b825a578a948c58c419234054f12d5b425ea2a7226e48c969494ec5146c9492e653d5b1392eaa38ad92f52c46c4dcb715e236a190335c0f448849167364979a11327a8a48b4ab65c44898d18a2a43156d25a5d438aa497153cdc823625cabaeab784ba9231423644a5a5b477af24e5212544e4c32763d45b97b2a638ab196d2c2b795d21a60ca195b1ad6841575e4a99494b49512f2729b8714ebadeba858cbca4a574408951ea0af4bd0d5f4292bc84495217ccc96927250c9b8c321aa385152f2ea58cb696140425497a362b64345494548c0ea3486b8bcac65343d59531a5fc2bd3b0bb31c6991248c224a913b3141a4c313b4e5211ac0d2b482b6b9a0253cb69b26b44c844b3231412aa2a7257451d490d717624a9c94530228a4c93b292868628bb26c29ebc949484cd)
(br 108
(k 8 26 0x4b45d8af4b4d09630ad31c31d133162f2a28c7a7640cae93f36a714be8638af2064fca29432269192a2c651c30d232fa714da94546c1ea2f2a29532fa27a8d8c7a7e4ec9510aa582dea781d2ee4f44f94b1ae5145153b254b6961292808ba91315a15e9e9672ba3d5370cb11258c3e88315a9284f4cb18631cb0945226296b189ea361162bc8d93f48cbe89da6e0cb52c46cd70bb4bc4f9371794f45f4ad0ad48d2509697630c578c726e46cbe92a1ae27a9d9374046b053d2f0ae5790309534c494c71230944589d27e164d68b7aba4b44954b4e414f19ce296728612aa991b2965a4bc96d11e8088d96d4bc665a128a0952b5370572144c8979234e451d490a915e5244e4d715a9299a11319ca796308527c4484127625e808b189931c659471434e4f7)
(k 9 30 0x28a5793d2ea22c9b9232f252c308971760be92a4dc9196d2c2645010af66483831d010d6246898821375a5750d76547789b0d6514b99612964356f145226979075e49689d0ba84a9ae0b44e957484b099954cba96726e574a195733248c6b25e5c4da8a59575a49d8994f44842509791b2c252d0104a1841dc9913a4f49690736aad807e5da9e7b832cd7276928908c70f72ec8394527ca395226e0d72ac4d94712660412d5724a5149d9522643a8bb15a214cd0a5832aae6741c58f18e549371014ec9293d25a1564049b94532cc089d33210126e31ca927c48d4716e1d44198a054a7666435a02090882264a940c4dc40c4128e31416e548ee15c3159921a214249251326684eca295241c4185918644c4a9964b4810af19a2145f46b8c51c54bc13ae28420d20846b121114ad88d0d7494485a113e5489089095e3344189d18e34c4ca7651c61a9212a0359525589f11b22c929451265788314e23c2a4b308da0220c2b98a30c2a489815e8d9ae1cc409962143a925186514bb15a1524c89ba8e0b32a4899ee34c124468c3176214568990d2224cd13a4884e84342ac34b6a5489d112494c514f2ae32c5688b2c65854525a9c8f5))))
(br 128
(k 9 31 0x292489450953647b9752ee1649b8b705931cd48c5082044558453a25d4365450f26058505d85325e1e4578538ce2dd8518a654ba9812544ec651a415e9c84f91631cbd89dade56cb98a9b0244c5cd631ee654c69750ca5b5a1024430a72c2b2229e5256909da923648994b32a6448102bc6ba5e30c35a92684da9b932a604bb92346c0d2a49e22fa34a3c43c47bb42654c69692966452f1492044589ea466044f5373a446d610ab8f2744dc8a716622ca18912963dcd493d04ecf12bc7b827cf16e4e906b342448c715b1225dcb194346c52c45866a362246b8a79765845b4c714b58c898cb1ee409230b79e22448f9530af3a432c468579d22cc97956292628c3b629f8a78c2ada4f4a98910693a5390652763dca789da7258c898c2b6a1c4524892ea30a42034922c2848a9e62c4d94913f3a45387498a5b478af215e0712bc9ba7211e489771e225c5b85918a31c458979024c809f1153b1ee25cd8866a7e4f4818614845d8c72ea47c4c91b246364a497928ab887b84b82a83b9e22ccaf34229240a5e48d0d)
(k 9 33 0xa78665391e246c23e9c8f14ed7104eae23dc6396f26e4f56d32a1e2b1977058ca59d23c4365372448d8f76045bc8103dd3b4e5a10489b258c7b95b18e205910950d94bc7b8c229e58c5dc789b21224a9951ee6049da5a2722b65bd2f23e3dcb90b89d23c4c081d3aa1ee4f478b4a224d489caf2254ba995102388a48e95a44dd610b3ac65b47889c9361362728fa7616d3c45c8d720e52c47d676142ceb19991964b46b93965c5256112d0692e4ab9392d22449191f19a1d44a89c97f3a497a9e1853422056f1b941cb49c136a6a43899112f34c2dec29912245249114f3a4b0b1a50c72409d35c619b561435c6b23e1e4b938a694ba8910f131435d8d3423a55b0ad9722bcf703156f3b21c4c896d352684c6a7641c3a55b1764b46b8690c54e43a51f0792d447c8389b25a334409432b6584d4891184ba8c6ad21d57114f4f5210b08348951362acb096f19a32cc69430fe748890e958d211212ec6b85bd2125e488ca8ea0bb4b55b1391843a579139264a393727a8985c4b198128e7893d2d225e4f45b8b518e4dcc08b9296409612263dc9191f0e27a8a58d316643c5396d27652cab9a930a979472de104308c513a1e43892326e6053912f1e2604b91025d4898f7286584cc95b51425eb3913322524b089dab66050d)))))
(br 76
(br 172
(br 120
(k 8 26 0x1010d152c4a8978cd134bc8810cd5041c84fcbc9a2332b28ea1862bcd902ea5ab88b3068a6e554a794523e0e42d99135216e808b36142bc4a8a290a3c83658528a5c4bca9a12a548b28d71362e42ca9690f4bcc28ca0549ae1f44d8254b49d8cd30a5b4aa8688eaba89f12a5790128e5544294329a20c3a90f2ae1524d9411533345553909329a20c2bd7528643ca28a71569784b85387129e334b195e31c599862ca5c8429452aec288089502f335234344e419c4991f26e48c772d40f66c8b309a1fcab88b10652c538b728e5545c83c92e7a85552d1b274827e57a3e2e515)
(br 128
(k 8 28 0x31ca284a9a2534a28c72fe4fc45a3e1d43696527a6c8591021a225e6c8b523c514650d91f44f45a92225e4e5530af524428364af27a54c4fd4545429a9c93f2864ec978912a6a789c832a8a9b86c9371161644094935a6644b8852ca2442bca2a5e4f4665152963a5410ab9852ca30cb184bcd9514a095e28a6391507948d0d13718e18e578b711e2ac8196308536427226e5786918658c8192f156b297d3442ca68a8a27e3297114520434c9f8b195e1f45a87525458c9189ca7ea08a2aea27a1cc4a93f156205550a2a6e5b4a797d2aa5cc5b8c71ee50491a1a21a28a9ca9a0ad16a9ca968982acc326e53c8698a2c64fc3b9732a652c4788312643c538c316e40c629ae0af25431c32aca5548794504b4bc2ae57b021a24894b1a63148a8c311635c9b)
(k 9 30 0x6286d0c517234c40862aca968690da0c43895721e172268af13d3344482512a28634c878c73322548395329e4f51509120c2865ca46c0827d2d27a334579550eaa08a5824a62915244878251121529eb0220c3a8820af504668a22b4e928a10204d93e43ce90a9314838ad0ea9294d27a27618a5ca4627ebb892a5e2547a94525ab8853d712d42cc43c5394f11a1e49f94d2ca254c322a0750ca8f9ad2ee50cba92f5c41026189512331ac09b112527c4e59121e9e80fe4948130cf51ae0ea4bc8793933412259952272244254a29a5292614448a72ca35d3d24a57840a6e1ea31ca390f15235c524af2ea4e4d69372ca4952d0599d23dc4a98d29e4dc549131134e44e4af1254549e86392551c244cd0a91564fcd75041135046530a4e46682d11a0e28a8950ea22a248f52b4d90ba9852aa3146391524a52496ae22d4549914342ca639231ea226578baae255456861a1e2923a887a6e0af4b51f1812e46149101cc7921415e14cc70af1cc478ab5945c85048558c4f405113054214251654fc44c7f21e1412bd2d11352c4dd2f0578f25941290f20623c5594b2762e58d11315e4b8558d60a64f4569710fe25c9794f28623cf717d25450c44842a7aa289e92216544c9d83905a244478ab2a539057aca2a4aa9852ea5350d05783d9ea4f9651661663294713944c194830af2b40652bd2d272234a90af28e86843cb310627c4687f12e51c851452444e49188512a3d475364d1)))
(br 116
(k 6 15 0x18e9d8b289e936968af28e4dc8d83e95313636457a4aa08928f120246c4b94f15e5545698649571322604b18f123e2bc4a85921e6684f4929b222c4b94f16e125504cd1522744ecaf5244b4910c51225c915)
(br 160
(k 9 32 0x12d24a0771de31c2188b18650c48a4a23696863a2627486b1e24a4e57d09f92628a8d9531ea50c4e889ac659c1043a9430da1844899a1b2698559012864ec46cb331d3709e855a2654cc09452bc3648308915a534a799a2442b4f515726c26c2bd132cc2cc9d09522a554b698124a214489992721ea9e89d19a164c3165435230b313731c9e88b1a6274669020c331c40ccd2923d44fc9727a35c3351b13e26c698669524344e88b0d64dc96a8e2362b4308851731f4a48d31ae5b88998a08095e3145b9262de8d89719a4342dca19032265484f4d925a40856a7e34d2f1012263d44f8d70d626c5486199a236568c516ea5844cb88b88914e49e8a92026c9471364543651b16e25e6286399a7b848c9b03dd1515a514a7a464349f9751234f427c9ca5a25c3d95e1364887a966152a5947057a8a1663dc9ca5a2c650d370a94fc4fc2dcaf1eec982bca18b748cb48ea4f4a5896aea27a7a89c92e40d130ad09548c7a91512e6182dc9e89ea2a3dcbe9012bc8688f0fe52c4094712e28a5549f88f28e1fc4b94b4e415657a063589b94525a8d85589fa263dc24c5144ea722a43d854b4229e819431662068999b13e5782bd7d26c7aa5e688b712229c3987f20620ccc94329e2052f1a622cb19670af63c2dc618812ac4bd751014542dd1b1ea1a29689ba8e1b2a581c43d454cb75e42dc89334419750b29284093e1012bc97952137254c71152ea3322544894729e5d4cd48c2dc9d12d2ccf1)
(k 8 29 0x53c25c9d24c4f8c728e52c4184e98623c09d1d43b92f5b425463a8a604ab06387344c7b92f2aa5981ee1cd130d62bc8512f1741ec0502a5544f97230a48a725d428e7b9ea6884898a122214d31072265a840c5f52f1ee9c90f10a1ea4894709329c6394b3026c806729658d454e4419a50af554554751ee194ba85c9ea688b55a40b92262249b95513638a7230825e428c718a2d45b96b12a51c309a12aa9ca1a20e244cd0b397d4bc4dccd16321aaa8a290d5a4a78f528625aad9813c43645947ba922e4628b5246334899692044dc8529247c6c94b2ae40cb892f11e064d48952aa244348a74e49d8d70d13d4668c716e194628b54f42d66c8a28918f71666c92a226129890af524b689c86892f5b45b95711234c5394f1d44bc5b913246ba8b28559b29e8b6aaa0b328a24c788831b231cd12142463c8ca16531cc29812ea2545589ca8a3c4a58c326c2cc9c8f12ea1946c9221866286c92f35d01))))
(br 70
(br 160
(k 9 28 0x6385b95e2b44a9d209b1a43c45517651c890c322a44c4a9021026b82aa021a60c5590062568d2b297522a204619813642b4a492225e1014dc409b21048397529646c255150da434928f71e2a287d0379e263c9191316e534a29552ca51c8a8f727a1c43595912a7a8748af2720e5012f250c749e20e25d84aa3616ea4874aaa5d47a9250b74543d52106731c6c86994e10230856c9505792a194a2a022b2818ef11e18c1e25b9023645387b07b31c29c404af3a489057a024f49c9252421443888130c4e55d31a51cab92a46c81885292514929750229d2b284d8c235c1a4bb1011948a874a7a27227a9b923364454f513d484ab0a28f129c8087b11620437922122115236a489515e3c4a2a021d4b33340bb565211210823492f0415f44f82c8bb3dc2362b45589f1ee90a460c424a555212441214f4950ca5848685f13e244aa8a9a4a59513042a261ac9789522a8084051325e2047d17d24a56446d2f35c44c978a5a02a289c9591012bc918d733444c66a8e22a2ec48c25ccd14954d0124a564428ad1ae2c6a2848caf2424bc928c744c334b32965b8a392510a524308410fa15e05e66a0241cba84093e2b4e90951ae40c9f93b20227cb287b1662149294b12216e5652f0d631c749e2548c08898ad93a59c4aa8a4f47b85d8c726eb284eaaa13a978b19595d45b82ecc3276224b28b32722749b16305531c4849d10a1644885ba6e534b29472964bc618d928a4fc599ea46cd1)
(k 9 30 0x1224e44189f0f243c8f94720226b1a34d8509091f2e44488318641ca496327651d551551842e46536a10abc889aca0c4a725c9e207121e20c78893122604e883912a1a461af256480a8a1452e4a58d314e184808839226c86c8ea35cba835c2f2365454bc53db52c651c89971246694ca97246cba9552ca524328750c258480a1a28a12f23e41c579212aa9c8392925c8890793644852316e1552143c8892f2434a48d228a308711211d4408485492f2434ca9e22923282ed215849d05989d344538b715e35c4aa7a057a422923a93a404ac8c31b2254e90d91d231c598aa8e20ae4086108a1d216e32a484af0af5146187b14e2ac5997909bb1630a579d28092a1d21842049510407495651c9b91b1391e4954044dcd95242dc2c9550e26442b8d914e2bca293921428ac58690f21dc215491b24887497111235c5da0e12f514919213c42ee44cc59233224e4bca021b21858917160478945594364b92ea668ab94b2c22bcf5))
(k 9 32 0x1ae4d9e253c2a44113e32ca285525a4fc5987d0a931c4b8d31ee13d495130ad3344a88329a13f26e32c7894932259ca927a34c7b8818f712e34ca29691969d94b137564a68550692542545ba5e27e6b881854a5e4f4195c5045654aa9890aa2146b89519625e7b94d46d010ea1492ca2dc659ae44c2a9452742ec4e89f14e26c3e86525a32c08a55c918cb13aa295203e8cd18e2b4aa94940496952275650951d49291224205b4049188529a1d4cd13a2dc4a89b84aa364bc3f8973c49688309fa9625c9688312a9d85498e1012a4f70a91ae1d43e8b713a3c47b89510627c5387234c24cb303e9524ec658b71ae8998a0cd2b4242404d71011942ec568974543383d8f146c3352f27a19a7b92d2a48994d13a1d4910908cd27a348ad30c18e4b42551b5a42dcf111327430d491222767b8b33442745352d24a4846b93f116244568b33d40c32ec3d4b72745993d31244c4886b2b240430c4b8f727a53c898891666286195a2c88084a8b3334a794926e32a969b5095274839610f725e12a689ea15648cae88f26e8984a92d05a1949793704f9667aa7a147274c889f18692851c4127ab28559121866b897859891176898a5afa31c8a89f101334a90d093a1ea4a94e6c862839a763c44591b1a62b45383dcb2a264949e9472026385548089f26cb31b22024b4cb02b485594789861554dc91856a7e52c40448d6346c9285b51b24658ca388916e4fcab93b3025749298a15755521334e9))))))))
(br 148
(br 134
(br 123
(br 132
(k 8 30 0x9f0f61144e8c2889121132564b1971664b08acb02654698b90b920453c9c9012c29d8a7b6a15ea094a10215235c438b36bc1a46517235e544599692e66945493213e6983292d36a6549f88529413b4dc9fab2e28a78973021c442963266cc896ada172a688084294a5796a0d227e4094132c1c4808a099924c6153b065584c90b336416d325611764bcb199107b25e6498f2d62ccb19525bc2884518e25c5d95d16ea08999632bab883289f2a62ecb191a0649523287b0a21a4638b711a3c813a328a9504809592d258cc893214a15e9d933214152658b716627442852a5e58c8115d26658d071a65442bc648b33641965495d12e4ec5b8af2a259c638bb1a6878b9594276b1858d476bc9985dca387b265512722ba5ccb913a2e61ec9d8771362cc3289d2b2468aca5e2944cdc51716646653f15134d25)
(br 107
(k 8 26 0x565153253b26e53d9313622422cb195e2c64c80a932c93112535932622044c94a04a8af1025253b0e6c989b12e8090f0af4bca38558c622a58cb592f1564c4448b8a4a5c820d6321e4bcbb064c839152a4c90fe25c4d88925a1365789d9b215e4a8bb0c65444fd0f0bb14a2bd2f04590f1922ed1520e5944497109e18c9797258d730529065a86584c85494ab68549764d4448408f60d26c95113116d2a4af09314a41c4ea4223425e54854aba2748797115e4e4909920a54ed410578e25caa60b50a929e5cc4f8af2e21c49894a14d6d2ca5442d4811614949a8b9b321611a4d913609e448528a7a624c82791a0d91c4cc881242648c915632ca5136254448af0821543e88137a6a4348585531022d492895604cc84e9b22344857129a4c44c95119432c7785313615426c6550533)
(br 92
(k 8 24 0x41cd92922787125a14705350d2519243c969332920e4a8a76484cab5e0d20694ec978890451c457b5e484b50b529409324252ada4d84eca881a0729089d9922423889b53c04fafe9990f25e4fc16a27b2a0e4494bb34e2dc47ae620ca789d94a988276929716bc4eca519253d6504090a2942c88b25a2d43384285325e5c4589312ec1c49d16e136478878ef1064989092e14a31c92a72698b58c913250c4f94727210218e324498a92622045b96b3526354f28e2ca4d84dac619528e20c530ce54c9f06734c3244d9372ce2dc5a9532ad3b13b0c9ae62bc5b8a62769b9472a62c50f1392acaf21e4dc3f94f1a631c4e981152524308b50aa20415e9d8b61344e48790a3022ac6914348424d4741d15)
(k 9 33 0x49826d2f176504a988d0d25495122ab98b126e21c2543489d2da4542d89a93e1f4548b709f202544a38712e623c1a5432c61621a47912c2548091a12e4545486513a5b50f09524a1945491212a4c84e9562029089310a2a620e21c4c96a4844f89d2e24e4404b09710b66482aca925c4a88111219259492a822dc4d82d50120c6983888911a20c7786107e2d450c9710e1365b8448b70ee16c8b08b20220c8f07732c32c952c4a509b1561566498e9d84ec9a9332da59cb29072c253ca952424a0f6495310fa1514c4950954e44ed4f30a26ab288f2c42a8850b331c329b212a26a17632507352588589122cc2948aa822a66048a9061735b444a66192b089aaa20c90e2999435c45a8648951662ec4dac612f20c3287d1cc9c8310b206b20c3926a7145589318e2dca507350412e9995d26ab284b943494a881b4b10f21f42c49d4545749a93614a4d42482925412a294b12821948910a13e2944a8b72d412a588a507d3244849308aa72349529d827cb1192564b88b32645c45895143c0874ed432fe63caf8a1a726645954130e5bca494d1434dc4ec9796f56450d6909357427c3b8c731e62cb69063244e454a1e0ee20ca189b16a25463ac62cc2dd7b4044d4ac89524a5b42a9b214a137524a893343c1f487829a865884fafe0a543cb18ca25e43cbb0b120c5649a92522a2ed610a953c265014c4af))))
(br 144
(br 157
(k 9 23 0xc52a40a922ca512a5a84f8f216a2da4b89528258ca894906b9526290226c4682a42789722c2a5412c45985298616a53cb90439526482784116629c2a88d0e62da574b18b5102224a08a729412e6b92a16e42864a120a927c6486498a3bcb110615235c53972539410f6194b19091920a427c8502094a408ca8aa13c4a85896a6b44693a9984b8d7196324b589c8a94cc2a4b10d757c619434542e4448b70b54e4438999ae1414cc5fcd72b22e4c496b0956744cd3915d4bc438998cb48ca908b2cc2350128630c6726e14f1ab4e4918b30b73256f05986529442b1a21c324a72a212f1392dd4f28630d870978a499299aee14f2ba99abe13e9b86492f05caa61ac65ade2d49b9ae2fe152c4ac62460f6a78c336a0b753d8540432c5385892e0d26b92f212115282cf9921ae5c84f90a30a634be97f29e61c49a72246808b31869f95e13e2bca78b88b748c325432120f644864a6e22a618ef31c12e1dc4988f14e2bc6189b2c20a52c4891669c8c72ee4bc7793710229e4fc3149b11a80813a4e45a95e29c438811374543b96223c6193e30e294c497d2c25dcb58952c64bc670b9424d3)
(k 9 27 0x3243154905a2245d8a90e2204a697d04bcb95245b96a1522882e4a91746049509ca9e20485181048caf4543c88153c9793f1124685aa120b9694699630694a953c6294d2ba4242a4710aa1923c8b52bc42838b6a082c294a1372462dc5995e674a98d321280813e99943192a784fa0e29e918a7ac658867cc916eae8cda72504498a0a120aaa18a73122ce4b84e45b8ab2fa59ca18bb4cd3710931c224a18c95ec54d6f2bc0c52a44a95e4d884ab220428625c5b99f2ba578578762941765795220434c9308aac62945a89732624cbd8812deac9092e42465794340453c8496b4fc53cef1aec782c54327e31c9798617627c5487b06715204093e5c96a2dc2d15e27e6181e4a50f66d4d707a1341e42959527434c5cb4a1b42d42ed091661ecac8ca14a5884fc578c3654951092c230c12a47a7e50cb894940453cac90915242819cb694a214c50891372468089f8ce504a48225092ec628d72a222857a9e584b48891622dac294a34c539712861142a8850f60952c49f36a0d72bc5c8851a458c5c90617684854a020b95b549109204a88ba9689f93704f9528488522a2665a8870649021a49d11a30c48cb113325c54cbb20250ccb))
(br 151
(k 9 26 0x26e87993107574c2854a9253c5d94d2865a42cc25c5785f16e5ec1269f8c69665a4b595928e878a79765483b90a2dd491325a4a19592a6172b79472766bc4ea4a2d2494a6854aba54c5da1215eb8ae61729c89c8af2929985da5a5944482bc9996b28e6d4409ae4e4594a68a51470a924c710a2204c50af20c424bb13b4944e57b16621ca185cc59952988c329ea084eca78e2614629592d24e428947286524308234af152204b4857889314528552866d49287f10e53d410af14a184bb8b930a5649294729287824a9d89e18a848bb2722e4a78a50f24e9922761764c57325a4e44f94112a524d30ada7612a4b44ec8321e1dc4ed6f4e4a18564b694d2a69ca7e5042764da622764dd6524a25a0a534c2e9592fe50d3b04da62878968a52041e4b927c30d470a515d21e4fd531665eca194f3245bc969392ca2e4294c316650c478b52ec2a6b885b93b1712fa9c8811922a54f0a550ce08b6b223629f94d064ab6a085ba5a51d332c424c0b31129d97b162534b3a7e0d74fc5dc6ba76124b485f2ce61cbe97b2b2b98b72bc318832a61fc5ac4b45249f96621c9ca76534b394717354c29a848f65a42bc4fcc916a5bc438b72ce29c319ae1262d4890b120c57c6b9676a44249f94926c4eca69532925bc9cab28782d5091534b4bb28609943c264af30c1772d251cd4a7e30c4ed092fab989b1765353112d2821754f404564c69692ba2b212a2a4a18d32d651c558b329e988bb1591714ec6190f15d4c44b5472c5951311542648513f594494274b12e4102b89924e4d9)
(br 179
(k 9 31 0x404992d42086911a25ca189b2a607332a2729a9153244289716a314af0a22dc1eca91a6196080ab65c56330e578b713625a4ecc712e28e5d89baf627e58d4f04e4c92bc9b96919631c9fa8620e6b90f064a76a98879a64393327e35c404af25a29c449521ec4f8830a243c4b82768095e4cc8394713326e6b90f6542bd350d726c1ec790c2564638d313a2d4b8915254254404af30c13243aa20872bc428612665249686b1125c810a5da0e4dc4e8890ee25cb789912a40417648d2d4244244b45496b51d0f0bb35c6484fa7612a6589184395250c698c31722ad3f2664081365789710e43c649321042c949352214c08a90af5840952bc9910e324d72121925d85114e27426aa89721591a64549193f14e1ec9a9725cc2e883a9e4246b8770ca2349d97112a2ac4e933196584648a9204d9095026c7f20e6755914e4cc26a99a9e324919373643649909aa9e3148090f59431461ada09a91528234d8f336534ad858d8f564a98619760e258d2341c8097f0ae0f64b891a7e57c5390f26e57861cb992d10734c238630f62664d99b0ae5ac918b998aa795f1de4fc8794726e29c5d0a79924041f53928e4dcb708393321e4dcb094114e5794a2864cc548b50d31762a50716e1ec2d8a722415e3652316e0fcb590f26e51c9f8ee081056563454265412da1ecc4923039a72968c32bc36e579b215e5a858caf2a5072be0f6698972ba376b78a71de5ac16f25d4f13657cbf95b24641cb70c91a69b857861cd353cb595f40426d470d30ba58d3f4ec1160e25649a8a0a7e57834ac230c32496ae227eaf83ba029d8b6a8e4dc3f8bb32cb1)
(br 172
(k 9 30 0x13e2764c48a96512a16622a9895e30c4fc879353649693212a294429a924a594c28c31361c4534d92724685285aa7644852a129f8d32be29c5b8831de50ca794716a6144492d2124e48a8c505394a80ac213b454528852e45e44a94d16a2949b9010b1a7650c9b89b2a440471342424c296118a494b28891a45dc1cc27935404a38c52864e48a8d9324276294b99312a630d0128e2025a8cb1722ec6c8a913f5848a92d48c2ba4044e54f22a2b6b19610ae8f23bd314ec31d232ee0f2a383ca864b45dae22e22545d8b92ca83880b0208512a6c8b51724545d8c324a4c55109fa0222c348892d24b4292b293518a294a92a22e25c89faba1726c82e4a945421e6c8a926e4b85c8d9202698c33022ec8109d9362baa78ae9b26a4575711964b4ed892a72264c88c51310a91764d90719650c91a2a594c2826c4c87913e5349a88d15e30e928dc96a4b4b90b91741086c8a23144aaa224a8484091210721e4ec2a86514e27c5b90248c6385cae235c41c7d15e2245a89514a081225090a72a5810409630964d45988d262634a910635c618b71762d427ca51a6152968a38bb225610b50a52044ca0203584fa7622c3d8e224c1095e29c4c8d90af4542da9d8af1b2574469152a4204b90d935cc921c26c21c1866c92e58c5b94716b43cb0a76136928cba8631420243c5394316e6987f12e4e49fa6e0f24481cc5b29427c87a5a10f3649c98f3025cc3696525a51c3f88f1862764b8ee10f24a6ca0e14e34c8796a2622942c9432a410726ca988325a254d918628e878b514a2dcbb0b69764ed2313b1866584fc918a62dc9c8cb14e1ec53d4313758c61c832e25cc22a9d83fa86584b694d14a53c969373964d50705ba7613e9b9a614353cbb14f16e58c4ed372ee8089b8b0a7e9882553930c54c325235ec4ec699152625cca697b1864fd0f2bcb1)
(k 7 15 0x9b43cb896530a14c969612865b483883a463bc56cb58a517732c5c97f0a50af5b458d3115f61c13cbe963192ad8b0afe1365383b8532b665a7e4e5411411045a861ada15e5c95f1af43c6c91541c14a879312dc29c4c5412e22dcc0a4a0e6a184b8d33bd3b))))))
(br 132
(br 119
(k 9 24 0x9e8438bf89d176634575251ae978cda7ab2892b422361ee51c935844bc5054f4b45949e96163c24ca7b0a7b99324c9289294f5943c9514bc24d8f056c9328a5ecbc9854bcb693f564358a8a362b64944f8ad2d651cc795921ca5849ac259d7106b9714ccb99471654949eb0229612f326b893318e3893f1af0c91c4f714f147195c50712cead8a7099ab6a086384125a514c294b4f42a41949293d3244cd471a61546386994a13f14ab2a820f75c54512e408c294516534d514ec53c16e2cd2d1a614a498be992c28c527a6546b91b4842a44fca54c42665d95124a25aa39312822a6648d72729b851c9faa62a68d8bd98e59c1ac5d89f0ba6984f8bb4f4172439660e2204548a51e4166c08a91a62a65c979684225910c914a31c418d317f3152106994b264c303c8730714e49fae22bea38bb0c92a22e49c88d12e1846287110a2089eb421a630c5c8a5644449815cc4f53147c172408ad94e604388ab1ee20c6395926e4f459925071324544ad0c96442eca38c92b2235610d21252e2648ad264515411532662cc5d8994c42cc638b09920ba5d8ad294d9)
(br 99
(k 9 28 0xb09021c480852aba314294a909915d099545250aa2d4494811514ec9684c9b21927a8a50f51b22d4809a610f1ed4f404b50aa224ae8cba4a8f856cb54b40e57f29a1845448107b5942bd4111f4fc1ed450d3294504409453645acb1a7627e29e4188916643c6189fa761126996119c2d4408a511a50458d3b15e34cb709c9a62d66193b3d5672364393109b87a9535bca79a11892c29691f17635ab490264441d412361029f93913b27e504b1840a5a47ca928a0a52a53112d26e808ac8a3952204a793f08747c504d90f24041c4c928a4c55d11b10715347c152c0a6e46c648d9101174a28792045944118a6442bd3f6153d05b11f14f3d4839371765c84d0ee1443493d28206914a568bb2a641c2a8b90a514e25c47c9dafe5a88fa0246c9185d2241ea5c84495a4683d56f23e46c9f8970c22949d19214a578838ad2764046499511a26c9f94115e2cc2095215262a420a0aa69b8a084e4a510626c2687733a69a76514bd89d97351c2bca093b2ca515231230529a69d9912da2caa08af0821844dd012a22c6a2896a1eb389694513b0e53f16115e1dc59846a467149f9994942946149195a27e928a0b2614a8784697228a648528b92dac089d1252fe279b226e2d42953b27e9084948128a5b4a093d29e102cc84d8c22f26146d0735cc4e57109d20c9882e53b5bcbd89d8b948454cbb15351c9f8b33d4f7)
(br 144
(k 9 32 0x7b166cd92f31226d9b1566a45993e266b68188ba15e6599914e30c5ab0a1923082758547c96826cc88b76144e99914e2e4419412a62cd7f08225c850e2224c697109d16a0652826495e1a65344e92d10a5c85a92e1922bc5b8b915626c4b822b4a6548d8b32a42a4612940a995e52c9793316a4491f29441827c9984f08a2d489106c284dd5320e4cca78571ee20ca089f12e21ccb11e11f196548d311e20c5a82a4a51c4278971742245293a11e32cc90439922144e96615d294b91861522248d2ec13624c978bb3321543286d10625c698c31121ec4f8b5614168770f22e4468712b45645b9ae0658c927a5488d2a624c9686531a5c5613521c4418891a5065224a092f1664cc498410ba234568c92da13cbb12e34c618428d317647c2696d126324b906a13e32455083ac227623ea697d34a29a2ecbe96d27e20eb1b0a5c856a7a15a29e54cbb35229c3dc7b25e24c890b0aa60d22b4a932cb518f27a4fc54d891866b9022a627c598791862fa276188a50736e4204792da134c0825c6197108b56c810f71e4a9a5a25a2769e981654b50d20a50aca909d91f204348e2aba4b4a68831124286d11a13e08a5495e1672a45a92f18654c388791a60b45988d0ca5685281ed5d2da5c4be8a723e4bca90aa54cc94045740a914a4f8ba15232821449152458ce88516e2cc791726489e8510f2224549891864e857a5a2ba8088092e2c6698b531427c2ecb49590da154a88972245785449f0ee4bca99690a253c349592d416abe89729e114a894115e2ecad0bb15a468409ae0bb2953d0a09022349e93a13335cb88852461442e96331230cb48bb0d22b25449f29ec286993f0975456d05a94b15a30cc689313a34cb92b22bc6b93d11a3c86188d2ccf5)
(br 159
(br 89
(k 8 22 0x14cb381e4594c956c515311b32944c57d1314952f17118a5742b46c8651523cab213b1e54b0791fc29c8b03c8ce10a204772721f4264a9172294a596a25e2d454b8a0a965c569775045b537192979231263141c4a914e15a324410a90ca288cb11e1010ad2b657a7a8d84c91b22c2a4214ad2ca23cb08f515d19453855186ac824c98923264ac96a1844bcac8b29412a24c49293b0ca29c3084d264658f51064082bd672e42a54b02b21e214d921c29cb38a50b5ace2952f38a664a093a14a2b4cc8504cc93a4c93925a22c504c92c2544808b90648ca5481154f5945c4cc96a2626145a9655b44bc988c90c95fc4f098a66504cb141234f7)
(k 9 27 0x21cb525e2ac9914a23e4dc2046590e24c5593d1534bd010b5584664890813642a658d990817153110152c2024dcb19311024394b50416564d532665c49193b171494b089b112504f714f2c25c86c85a933204a70812c252c5386490e0b2a08204f714e21c3ca622c21658527427c4ccb5172224a283890f4f4ca82d53d594c283313d31423648d6521c315912fab08b2ace5156d11a2e69785cd614941a4610595612043689918a4bcc8a962940c924d2f09352c6589b15a514a7a8213727ab09ee03cab616556d6d1c40d6b988129e2b5411361ee458204930d753c5a9852a6a5862a3e0e22bcd68c511647c6585927264443a4a4f5c514129e2665795923e25eb393727acc82fa294c38a72bca097b29e4eca38b50ab495732c64cc2d4329ee14ea58a597227a8fa6210f56c1770cd1b1771b316514a6492626c24d5343c46d8f26e12621c9b95314ca396b4f4a08ada760e653c9b8ad13d29e659ee13d14f594c90da6d496a9608924c35ca79bf0cc57c9b91f22c5953b16d62c5396a0ab1cc43d3d58c2e629cb193128aaf8ab26e4bc3691f25a26c6314b0a3ac271493332514b68ab14b18c1954f2c647c9b98a0c932c31ace18b2767ba468095212347ca796f1264c4204a726608118a2d56d112ac89b9ee50551))
(k 8 20 0x26e324990809924c47904f1711c51e4c9246228364c92b2bb8324795943643716712f2965a977167514585652b23d48102a464a5e204772341e44d96e0c94dc5b94a5048161d3b15d2bc4f59128a544309672e213716eac96747c989410af21e1fc3d9a62c6a782053716e514988612a25057b0d92ca3d4bb94127647c6997130ea58a7a461872ee878af2625fc66d4f2828d85789919223ebd89ba1e2962ed012361a65ba5e43853d4d272504a59011564f4658658529b214a649011325041fcaf4dc4b52f13121eb98b09412de918a08b9a62a28514af23429eb092313e2ec9e9ea29658431a999692ba58d4f594f7)))))
(br 131
(br 99
(br 122
(k 7 17 0xbb2945c961282274a8972286b195329ecf8a510a2543593e62458c8114e0b894a20446a865689a9492742c6af95347d2108faa26485c4f74ec5dca996131234c6194125a514529374f412ab389d192584a09372865249e8f736432525)
(k 9 24 0x1c850cf129ca081e2c39531b22949b0662a4b987308314a2a48f9b72ba3c4a08aca465a426d67286b1a760812b48a961282294558282b193648ca929254ca78b51767b8a88791ee43c58c732b6649210d902948b1523653b0ce2b41c4c904fa76558e646c5144ed6d14e1e2b3a460e2b0858c7d18a5141183b2b65bc538532363d85bd2322aa18928289431b21f5511e25145588b14e2545a96113a418a912a50cb68ad2b654c2799359cbf9370d63c49e96f2363a5412422c61924554331216cad97b3263c4b9839a7647c8d8a0a461120f2568f73125145a89520c48c4a9b22942e2789390c53a48b53caf09ca864dc9088b11e29c314f113620c408b511546c879a628610a878208428732da5bcaf0298f62d4bbac654c9183996347c2144f18a90887a7614f4849d8af2da2048d9251b2388208bb4542149092315950c9b84c8424e4a68649395844b4ac8aa314364428e22fe9a89c9215c41c45948d14e43c56838a2a2645d8c5544e90c51650b39495c48129a4d4a897913a2b49c9d229446a8a14a2de2a84ec1fcaf0aaa888104f1e4b194507a0f2629d20813a44d0814b46c869302288a493b23e484bd8731163645d90f151514b88d309090a48c8f98924a2945a96558c6112314a5145a91b24253c92887881286325150ad286698a19232da324529712425d9ee5c85d94124a4549a9612a21672b2485632042b5390fa0e20f20d4429021672049b09b25a9084e5212949291b0812a2484ad2e44ed0f04692147c6b0a52d414e34ca092517623ca194a7882ec5290f23e54d8516a694b29252a24d48a8ab0a2504a28812764e85f43c9d25245a93514a4a84d4e922a274a487490a4942b49516a29454d0f2725043a4f1264c3))
(br 144
(br 122
(k 8 25 0x5bc9e9412a2c49432ec2a84dcbb3dc5c86d1632342c479048d412ec4995323e4d420c730c24492f10a0732ec3d88f1064e8672664e450458c294632deb187f0f65889326aa191f2be1764f49aa46282b892f1335fc22a4f92f1541548aa720b122a4f93a14f0aaa0b12cf853c4191f14a12c9a89310a5d98633e69861827c5d0ce5c4731a632c5b8612de214811ae024641ac652848ca9ac63592f2bc348d70b10b196220cb49592be1a46b1636248f89308b4cc3681ad631c4bb0692745049a8b52d2564b89391541392243894a698b198615b2fe24d3314e1625592d2de4d49e9591865c45b9027885641767b89e54ca794123e4bc275330bb4b411962266408790f629c1ccd322a4e44284096a2bcad)
(br 107
(k 7 23 0x104388ad2bc5b94d352454bc9611862d44489985496129ebba36154a69593121ac56a5a57c4cd5312f20c4cc931865299d05b4af16a788bb1122fa4bca18292be56ca99890d646c692821ec4e8c35245bc0952ce5daee505332a23dc8d9531120a91dda520430a294691261943d8c526a54c31e8a95e5c863c4484f2b646c3b9532bc4992f3242d41a454c559025f51b22a4d4116a985710e5288313e24c3d8c32b257ccb)
(k 9 30 0x1164a9432365ec3b9763143d864c66d2d15e5d95d15d0b7525630f627458cd32344097f2a254c9193725e53420c8aaba29429cd333a4b462935564534a4a3e0af2b24f8aa11a8d972040a921bca989314a1744787b14927c969352e4558b713a3144a93605509f28654c9198918f0551c56305146c968b711b34d4f14f1ec3595e15e2699d027d4326613c3f26a54c918770d66248309eac68f9620574491025292326a5d91513a2dc629d22be27a2949a91516a12ab1976214163294af27c338932922c64544298731a24c9a92f2de54c8d9726182a48d1d230cda97d16a224408b10b52c68f8a7a6a13e204a52b41728f813d1cd632b261c9a8931ee2dd4f18646c6988160430d2d041aba74874ade26a4b46122a0c314a5885646d2e48a86196a24cbb048c4f8b92bd4f14e204478ab0b924c4d94325e4b4a95c434c0ad4cc4d4ac99b53ca695d26e36aa981d9d226658cbb2826258f18514a1a4a089f22a7b96f25e34c9195e33e1720b94ccac8bb1a65047bb1e1dc428579d2224c494d53c53cc49410d65495f246c08266a98d313650c4397d2dec78c518f294c995f25e48c9311f25e61a720812ec5bc2b64585d8b118a9e81f9522469b94923e5f56325e5dc699592bc33ec789b10a5bc49a72189254a4969336534bb88111e47cb595f1262d51b2667882dc112574b88ac94167d4f2f667453d4925e4d4174a523e24c558ae9764f84184112647cad2bcb786b10214a8d83b9ee64815246c8a97b0e61ec26a56aa620c61a9e2c4162998c34e42c46493e186b588d9e20b12543c48529263c8d93323e54c5a85898a20c5684499226e8a95958caf2be204cb)))
(k 9 35 0x17615e7b8d732407b324715844c8a725a2745a81929db5e5146b89938a4542647b13b13d32c8f9c525a302176a293b0bb27ca193309f3dcc882111aa48278b888911a564a7a92b08b196f21e46c6c93306921d1514e1ec8113526646ca292d1ee2e2454af18a1a49b04387b8bba661ee5b42c67b8ca8799111a29c3d9155245691b204b92a443c5c8c91ae14a92a5e2546982eca52764944e82bca516e176073514b3a1e29c2192d2f6ac8bb29e494b795e2ac17687a5e1769994323651ca952459c419321534ecb492d2de53c8d92328634c538832729e85753b28648c9991b1a621c6c84b11a4e4538ab1062dc529361331332ec8d88913e12ac88cb08a4d4978a4a4a5482c68a90f2a64b4a959cd713d26a4bcb50bb3d4628879867883dc2642f65cab28784c9562549f14f664458c3082204788b70b92ec2e4b523629c69aa20b94548f91b1a67481ee1ee9795322a294468978279ee1946588935c81272164568952a464854c3d9eeb083b9e2544698f51863a46105c89da2a54c40a665a4a187f09995e9193717721c968ad28e2661ee2b52326c494b51731154ec9ea1e1728f88a9762942d4c31435ec47cd3027254c731720e2274551165793728e5451510e15e7b8a51865ec96869a3ea781ccb894727c5d91f3d48d96213d49541)))
(br 135
(br 99
(k 9 28 0xa7192224969370d24fc732023c4a391b13a3141451ec6493f1cca916e0f74c42c6338e60e4a5034936438bb13b22a276a283396d294b30b294a2cc5303da762d4538598ce46c5b88928a698598ad2622dc8d92d3a43c46997f59c3144b4ad16e41827ab697f1121014b5991b2528408ad1ec294f116a20c3a45b4a51a63dcb712d29247c5301f94ab08524b7545530364535ac2e8a516e0e6458748ac95a3d89293126c56c9f98f2f654c749612cc54c9c9890f64c53d16b01ec5134ce92fe2b66483c95254c56c339662fec984d9e20e21a46483f14e4b4529614f45ba762b654c4c44c4d934c8089b1664f4b3a6e2c67b8324851454f47ba361533148093116a2cc4e8d920caf0f709f3145251514a4d413732a428152a22cc812e220c128a896a14a38852a6a2a64dc5513f4542bc408578e29289a92547d5909aab254c8fb2230a494a4892a3e2d48a93559c0532e27490259ca38af24a2b6388c0a3e27e51cf75141493dd3b191454528b526a5c49296723e3085c4429025840e64095322a34840a3e46c5655152c21c26c574ad3a4584f714920c5dd3509b27c26c41a9611a59a625c8c885ec8516a6449a93b524928ad2ca59c5652d03d9020a64c89713a6449f951292614b8a3e25a9e8af05c93614c1e4a50ce14915e529254f42e4710a5264d90a717d2b454caf2922d44e88094a234a893b03694e25c418bb13a2b49b254264294793c4c3)
(br 89
(br 154
(k 8 24 0x27652c9f95f0531a643a7646ca593f64ccb8a74f4bf8cb19709c21da7077186588bb8ce1fc2ba9d94913d2a64b43e97d24a6243f9a758cbc97b29a544b29611969b8548d32dc4dcb913f59c21c2fea495f2cea5a8a13e29c4d9970cb29415e5ec52b0e32cc31635946bd7717359c4ed332960a664c58c4fa761fcb29674dc4948f93d0b0a76205372e66ec21da72cea984ec6591a19c6c8a994a26c770a50fe34c6596222a11a5496eac83654b27e4b4b28c926654cf7)
(k 9 30 0x28a59caf13b2047b89d2a23b8d912f14a5c8604545451b246cb90e647c9b87712a26e5444aa7625e578ca12f2e43b9872c656c24abba660965b8c3a761ee8aa620b932480959093204871930578a91b234d774bc5144052f3dc5151b08159c254988f725e9b81796e4d8b99312362dc438b526e614f11372ca6445a85a9a51ee4549696515eacac210115eb989b0f632c5b8d31ee21c4595b2c63024044052f2961ec658c495e2b67888094e2dd3b0a547c405612369e83c44385111a328530fe46c1e52f09e254254990671e24bcb0a7a16a8089b30c52902b39372726444057707e2b46c91f13b2dac08b11e216a3da7a52c2957f0710af2c62c46994ab08a4b4e1d21ecbfb7610e2765496e1f42dca59675cc2ee1025b96715e529370f65442bcf11373642bcc9162c2858c302de9692ca9b9712de2febb89eb769d9730ad2dc14d610b7494d38b9ace4d86496109da5e408bbb7626ea5840ace2b2b98a5887176a28b096247cb915916a1b24098630a15e405453dc1922e44f4e921c979bb2e61925b8579ee3c45896146d531511e258cd98294648a912665898a7661c1494c46cc9d8a9514a516d324e2959126978a2aa608d4c51b11b34c8a89889e262588ee69c4bcb90f130cbf8b68d30ca2b42eea295b2bcb08a293630a26cb90a2aa656c2bc8d2c259458afe2b21a697a762624f446c9eaeed38204d930c1cd6311b2ee3249291f13e56cb18ce52c4bd6721c46c34c9d8b103b8d9366cb8b12b221c9ea621025c89e98697861ac208b59c5153b32c30aa29312c6d389db1e5382c4b9a622344f8772ca4b4659672a62baa29ee17f4cc9e96730e34cad9b32c654c649934dd3f))
(br 154
(k 9 23 0xc9a723890e1cc1c49717634c2ead622420443a021ec2d4995642b4cb0af0a7202618894f42e29d9921510e234c6193125aac91509e29c25c56487364658bb2662759d0af19321d4503288916a27464d3d2bc998bb1967885a89b0ee4f44489920232429cf117615a65a961012a219cc92627b84b8bb0468615dc4089893e6c85296e13c8a8d79e21ec539ad078aa634ca59331061f43d9321b20f65391b29635c5d8971966187891f0f12bcb513d1124e92a23e13f5644b8e632e9d91b32609f1cd3728e1592045d86114a2548099928a16e0ca578a528e7891554c15aa99371765acbd94727a29465839ae6b38398772762545b8a99762c627ccb52c1ec405531367b8af89e93127e9d96b22a4b48d9392922b29b9470f127aa985c89e17335c9d99352c52c98a8a2b22dc3391b14e438988af3dc930b29ae172a287115e9995227a0f620c9b8bf89e2dc27c9e8b734c2bd151869d8b909f09f4f45697f16e4548d95326e2e56124a4cc4dc7f027d6309a3dc5b8bb5644b8b50d32bc548698ae0ec4e91b0fa07e46c3d8e60af58ccb0af2e426cc34c4b1)
(br 84
(k 9 25 0xa28b92764545382c499a765140e6989723149b11b17f25a459ae1622fea9a3e31e29459452ab227ab08a990e23427d2f0721365391509b64426d671312c459d012bc19263cac95e4dc1a458c8d14a6b9472762b29994b1333dc2bc4cca7112588a285327ccb0d717227a05c8c916aada5e27d712f646c5853323e3dd6d24a27a5645ca8a1723149b0d718acc8ac96d27647d9106b95310e26c429923145a852a5e52c4f54540432c5ccb94c4314979e20ad1cc1cd3d23e21c4489eb360bc4a829b6a5ec459370655649991b2c22e412e97a6257898a2a4986289e8f70ee2244d9ae23429cc916d4dc9793d12a25ca58c91123141c9ae0a6328a295e1ee9d91508b2e42948513210e4ec4b94b2ce46c3b8929ae1bca38429921ae4c99922a2bc9b0871592e47b54c2953106b99227e13c8aa961773153b0a52363c4af0af2024a83b90e2964ec6bab22c6988f71314bc224b389b25a54c7b0d72a622497845a7629cb504a88d35c4e99922a3c4175311312bc448cb2ec14c584850ca1023dc5d0c22244c49b173294b91cc13632426c7316e32c5d89d92f35cb385a8c64546285ca960c65290213635cf10f10c94bcc0a8a24a988528a70f618a4d931254564af4cc35c6153f05792d4f5533761e227e9d8d72944e91b2f6276a585b9bb4cc26c613220c2b08a98279470be29c3395b2f62ecc088b0e621c8d99232ca58b716a408c29ee19325a3148d8329ee4548114a514979724c42625789782f93b3dcb91923146585792a25a5b82bd2f1922944d89d514294c788b25a2d46591b16e5e47b8ee2620d65b8a71962542ec9b0eea582f8b70af29c52a7a27e19c528b700fa7e979592962ca8a9a71313dc4b55335d7324d49)
(k 7 22 0x749595dc7b83897203f0fe294774ec988c92725ccaf1e22744b89306c9a63144096328e3dc5316a2e45653723e1a61a65294e54d6b1160a7364cb98606558429d3d1ee254568771123a4808c937622c9997319c514294e90a74c45a8539972e45cd4713b324525671312c49685a95340412eb992d16a314bd8c328e9e86c861a9254c99ab29786c84ed332bc2044a98624ccb)))))
(br 141
(br 107
(k 9 31 0x55a7e3dca799b5cc1381b09621cea8978661bc2023c4b096b64c3788106046c8e6c9892194a08f712aa986312f0b54fd7d1534944bcb715315e3643145296124a56ca288d524648b728229c7b85292a1eeae97f22c5245254f2c6a5832d3d15e52496a860ada92978f12c24c46588b2ee9985497d1962c618aa093306295d0cb604a50e61b46954915aa987b0370b514929429aa606ed4896b262741bd430811cc574a4a667895153c31e5297213a294c903155363ca889b14e2b4c58b92ee9f8648f134226c4b94909e254be8a7174388ab22c5a96f35217ca89011722dc18a298970ee2d44a86963c3d8529ee5781241e23b96e998730be52ca893f2fa3252f48427a27a080ada9e8c61f45caa64ccbe92f27ea4943296a387b87b94915e5a4c89525cc969c505514a6a53f13f52c3dd1514e266b289f8ae1ec90a6a22a0bb53c54d2f0732e43793514a5ac4bc54d7314c3193f0b93dcd90d92a65ac378890d62745286c8a63dc7707b16c5047892f2a29682ac6925a62853c694845b85f54f16e604ae8a72821b2b9890b364549a96124a50c9898727e314b78c94ccef0b6a5e254c3)
(br 152
(k 7 23 0x26c2cca78f726648c3991f3364f49784bc9b54cd912e2dc5a8cb17d0a92de4c85498e25e348b79d22d48a92514a5789a96225e47c7497211a1bb3dca53dc9294d2fa5ac788d912a29474a922dc4b87498e1d28f853c8f8710d22b4c596f16e52a7a15247d350f730e27a9a9621664d454d4926c1eea4a5e1ee31c5b8f12ee2549e8b131e18e6c9de5d856847cad3a4c311f0c35242d53f16254c15231d490a93dc578b113d4fc3c4e929501)
(br 162
(k 8 30 0x204778af1de0f44b94326a47ca487d3a4369695c42e252949274308b718e5d8893225444682bcd924a2dc9918a10218e388524b30e931c22c2047799b352498a5246494968af3dc9a9765c80f6578792464c8264f722c4688117652c4d8a70b889353c8f9252cc97863a7e166136639de1de4e859a7a07123eb88612941c4408b714e658a89b2648408d90d95c41c45f06222c2945113a2243c8b718a644309511324a84fc9789fa82749862ba2a65c88fa6a1d29f92f282a38a399b2824bc16e528a098e15a50c6724a51c4f53f0b95257117125ec8821caf28252cc926a54817d2f16e58ccf95b1d213f69c5b95e50c12497aee22cc8859a3e18ea586398615231c9f84906522cc091f32252c748d354c27a9f91f2962dca9aba0c331d470a511e254d497d12e2b44d95d3dd01)
(k 9 36 0xb5a7a02b45445b96b3dc2e8c918eb294b0b72a213a6490a779722a65a87718a2548f93d2823c458815a9697263c468954843bc5889536465a9e2a60812d4be8ab12e29c46a428080bb18690854902544b92fa29a5b82a63dd612e4448f12822dd6509d2643b8cb18a2554f15629c80a920b9204a092311a2dc498ab1e2254748c91624047d17705ca925d9432669094b1a65045892f1525743287496d1b22c4699de1722989712a4f46287709223c124ad05f404be8cb53c5b9252942c4618cb15225c80a7e18e04598e388628a519224c8f862a9280864aa222a5d89996e3c4978b10b709996e24c2dc919165d97f12358ccb86548098522cd48b72667b93f2a23243245498e2e440454923186568a88c7314404b54842ec808999165f42a5492a64ba9e57812d2ecf727e264cb84584848b22aa09212f67b87715a5845052d1721ee998b8a5ea9864b525f4235510c91529f8484c9524af0952824bda70bb61c1bc648c215e5443d88b2fa0f66496330e48c6717d121282648569d263821c3652f2665d9511321ec8117d3c4588748a530d4f0af4045392516e59818e4bcbb2e22bcb18a527a4fca085d8a518e2bd2107736412f2e48a94124654c378470ae2b4bb12f21c204d92660bc3e8790ee2dcb30ad2542e4990ef2c4788a495d27e594c30ca92a59452a0230e3bc29242901242294c71b2648b59632fa4043b953246176638a50f761c4b887192548548c93154f24a4d874853cb95445a9252fa2dc31cf72ee1524594b1962c49f92f51c5249e8638d951d35))))
(br 151
(k 6 22 0xc314f4b4bb0d752c9c98727e1ae54cf71661662bd45262295934fc5b96b2be4e4569590f726cbe96715e90856ade2a6a4896a9615e618909664f4a2a76296b2973)
(br 89
(k 9 36 0x26e0a959c4dc639671525c455a429d93113f34c5d898945186a593718e18eb397b2e64cc458613244087d11e26e31c9b18a34c5d84996a2741c45c8812e61144d9412a421d310813d4a28a0827c7f2e54b186a785c85d926778408b51062a4f10a91765cc6987895e4c45a8ef1740b921cac9026c89093916a2b46c92a18e1022f22055928252ca2a9e5446187a97227e998b19e213b2c6c38a74c4928ef05493624c578f13366b4a09391569b9321921672bc4f8f11592d44697b2a627632d3f1162ec4ecd31452a51f13f584a585690213b2049b08b1741dd3140427e298ad0f118e1fc5d8a9484a513b13307f26c9ba9e29c7787a89b0ee1b265a7e4b40534ec1da2a29cd314a1528f8c32c426a5245c84c8811213244f8872be54c54c8b2c25ac0e257b265ec3f9630af4cc5954b0b948c204bb53c48cef4542e4b1123262a28264c730c92819c2728ab0e292638ad0c71dc5ad232c29d84398656c58d3114e14e999771314dd3f13b294e90af1a630d3d04c4569512bd4f30a26ca69672c22d44085fcb19a92c28aa925aca593f1625cc6c92d0ad5949e9252b25147a97714a4ccf7)
(br 138
(br 145
(k 8 29 0x1613565ad8530e4ecc097b2e65e44fd7f12aac815e90972af863ade276a2890b1a13931cc30b92ec22c1dcc99351920e64395316e2ded3893116286c395e03d4ec549412e20694845c8992e63c4af0b5ae21cca19b20af2b4325211322a45a8e9634c707495a61822c788490b218c41ab2674499214fc6499f2e660474830d3f19ca1b0ebf8c08b3996172bc88133e6ac428d92da5ccb29911d2242a08c358c0cb59c5b8b958ca1976172a285fcce8b12bc4a94527699a9e0f72bc13e2bc5fc8b21c418589ee9f890a721b26482d5211865c45697b28a2acb79024cc5ecbb2c62ce3b8b714e7a89a9630ae95e254788ae976544b79411613527a8b09026346a45c9920ad19257a7617263865935282324a9484485391b227e5045b9531b22a4639352ba545671d29b82dd3b27ea38b383dc9f13658cae9452a21625c9614fc3dca90b14dc618bb2a61eeaca4a13a5cc9b851cb953cef)
(br 155
(k 9 27 0x1622ec998c509f484254548d313b0aeac62ecc999b2a6b59331264f82c4f71a64cd311b22624c8749210a91a4ad1216345f49286f2a2162bf8931529f8484ad59caf13b51c264ef02f88b366b194b1a65b458c694ec5b97d484a885109f4c4b284fa7e26427690a6a2862bcb1053d211564f8b116e5949a9d23261ec5b951286264589de26aa389a85493f52c634a19de51cc09b215ab39721671d29a82bc53d63574da8ad1522042044113a90857a7e6481cd3b29e172648648f70c950c5595e6a414d470c918c2765c8f1147364a488734c2925c9766382bc99899abe9097d2823dc6c9472a25eca58ef4e450415e908bb28e26ca093b50c48452d3b2e4d18b08b929ea48a593b5742729f92128e2dc4ec8158c2425ca6a09d4845496511a1c4a0881324292499de0a91812e5212623bca39654cc0d23bd312541a41a54f09d26c2548d3c419243878a9612a999b26b84f8234b931c2c44084f87b9166495f0c952431cbb08751ca58d750c27c6487d296524484b958c15e57cb58b7484950a093e4e4b28c94cc14e5acd09a931a2dca0a427881027b9332925c8b715651c6b8459761b43b8952965946485d24c27c6397d10e174a38952726985c8b395a58cd90d3264f5)
(br 146
(k 6 20 0x2d25c424c9f15a7b94330a59c999526843159109936431a7bb0218e9c8c90d31ee2bc61a8210e274548b729678864aa69d86542e8f54eca981504e1524084da8e1bc3d4c917250c6196214b1ee9f8c335c3a4ef)
(br 119
(k 5 17 0x28eb28d712e2dc3988353c2e47d28a5042e5312a61dc35d490ba18a4a82c5311724d921)
(br 157
(br 167
(k 9 21 0x8725c4d4194a92bca38a09ee2dc5a8c31731864e44c84116e51cc08f715954cb90791ee64952204a48d716e20ca98b52823647a887172b384f9a60d5afe9f98131a5a43b95d26659ca58b728e78827eb897f10224ca594727ce92861860cea38b52ce5c4544574a39d228e988b8ace56856a960e23a53906715a5c4f70a59723dca887713a419410b88e6548579e21065c4c917112a30a6c89d1727a8548b51063d41ccc916e2e98e0649ee548f128e4c44c9331a652c364e913a2dc5a84185b94354451d310a65c8639ea15e20c951730ac952998872866b9161ee1eea186498e1432b4b89a92925748d13911a6985c8c92042742b4c73d41d2578971a64f8459ae27235ca0a7e52c10610cc718d14135c7a8951d27b8c3a9615a69b263365dca48d726a2fe408c92b232c25cf518764d330acafe16e6b96b2867887486b97261a422de0485431cc9713a27e65a7226650d7f16e056b024a81c48727c549360ee2dc7d09993e1ec6986f16e26a2dd392e427cbf88716e50d3114b13a2a4c90e951c51cc30973d4b1)
(k 9 29 0xb6ac632c579b12d22dcac8b894726ab58d726650c6489f9525747a953242c09212965acbb86535e2424f9a33226dcb184f9364d450cd71161dca398f3525c4ae8a9a7e7b86c8a962c152b88a39ee4ccc09450989d2a896514357c1a62bcafb12b18c696b5741529f8cb1ea30cb13264e4648999ae565730a996316352c7a9692e26446b89f9a52d258d73286989330a3a6a54c498b72667495f242bf81ea35d5f28e7b9772ca514a8863aa6364c7b0a058b0e2544855f1ae51cf7282594c09452de54c4387b98eb38c394b2824c4c88c71471a61cc788ab0932bc4b9362dc15e4d9ae27e14b64c6c4d70f62dcb396b26cb9953286595590a398e52c998af0b9a7e4cc4994329cb38578ca2dce913f24227e4d8c729634c5b8b513f3c4b38ee1165649097f2a650c5b8d32ceaf8af99131a29c559892862dc5c9ea06ba6258ca92e220c648873025445b9a91772c69089b1a63a42a49509b31c484f53dc31c3a4f74d549))
(k 8 25 0x3d4b8ab257c9c9351773242c47d1361625b84f9021b26b9790c7a4278a9e0908972c54f58416753c9c92e29c154b707935cb914f5144842c44a93510231e90a9e0b15dd9504ba425c9452a416e908bba7eae94113f09f13226ca28c51562dc2a4af0c92e4205650d76bc13c6bb0e12ab9890976bb94126aa4818d5657727ce29b331e5cc5699d2fe5253114f1870af2a4b70b726cd78a7b4a32c484f528266c98aa626a2e4584b394152458a8e0d7242564c99432822c469aee63c5dd311ea5845855f2a6a582b4524b9484e9))))))
(k 9 32 0x548bb26a9698f326674c09972b613c4995d2a64e4bd8a703d92a2b4b9861cb19672f64aa9e1a64f89095215e5fd4516728a25c69a7e027c9aa4656d670f657caf18643a3e0589762dc9f88512e28a27c9093f2d629c27cc32bc4849f90e8f9613a42ceb195d2f629cafa7a0a297b2d648c3d95e1634d49198654c2ee5acaf4fd1f56427eb39ab33a63cbe95d2a65649c95f5bc57ca4a9627ea189b1ee35c2a63a45ac659931d2b689314e9f8528c68b1aceb6977065854a7eb189f0f62c6cf897126578b7025c57ada9fb0e16e29c2bc952c6204afade13ea181535b4a54fc4a88f2de2043486716e1eca19ae13e11e548b52943295d0da16a3bada23464832a54ada2d49c9592fa575c50a5224568ac94f614a485292a0461948509726c2a4588c90d2714a986513c2bc6b8f609f50ce93dd2105aa3e23e5cc7b87b22d4b0af30c0951772a4af12e54cf738a294c983da3e2ca9f87b93615e2a44b92d27a50c6b94e2c6484e918629ea5a6a2c64fcb38c529263ca994b11623c2b4c08a18398af12ea782d2fa12e6196223c23c40a3e5b43148b09b29c53cb70ca1024fcb5484d34ec3124594b51c34c58c0fcaf27e2766b89d93e0c7a76b09392b22b4bc94b176a181ee39855ac6664af0fe22cbd93f1769184ecb529e1fcb197b27e2dc5daa611a11a15e0d22bc9516a2dd3b2c4d30628952de3dc478a515a21455a7614a5a8c916e4fc5d9021762d4578c55248fa421f53709f84fd63176524a69232f65798128a9a8a90a952d31053a8a242272264a296557c2468fa7e0f664891a62579472ee504a994b03b8992ce29664cb58812fe1395145146931a4c4ac83a23c564a592d16b59c5a892484514552b44b84c94a8f840ac26184b4c34f44d8f70628a516a4d43e85d132204b78f76244d9672f652cc9977282594a9a6e50cc7)))))))))
(br 151
(br 100
(br 108
(k 9 31 0x2b49f97110a52cb797711e274b693b29e504a28ab1764049191f13f2f24fd1332250d4133610a4fd4913e28aa98cda9e282be95d09d59cb693b0d2a028789a8e20912bd590fa3228f844d592c459c80a46162928515790824ece094f2da48caa8f726e47c9e8853225253912541ca90814241cca5885109048a8a8d8a2959204244f50651c4aa8aaaa22928f9230bb26e5dd134f4322a4a4a212a08495512825882a6a895528a39a72167162264cf94115e4cc9fa26494a489ba1e152808a0ae627c4dd4f1ea9a8644a8a7a091425252aa53c8f941292ae9661762ac598b78b99665a4a78bb4046685daba164515550da27c2bc5504fa8a4485788111b335490b38a70922aca9923126b295229220289a6a28a2cd3913a1362bc4f8870822344e81dd391d4b11574941c49ca0e8682b444d355445454513528a50d4129e07d44c9d2922a68788fa360870b3126a297d30e8994d2b247c5396f29248c4f90f2a680849ada4ec838808b119a224a4a1a13a09144cab21a9c8568b327212222624d512ea5587929243cf540c2ac152818a75144797b27a274a595726e1414f51b054a366b93b0cd1132cc3d93b47c48c7f1412ba22659c8fae227e92a120b899a9e9252b24fc3f94152413a818731514cd390b107142491a1a1ae2943e89f1625b49c95927626a569093dcef)
(br 102
(br 119
(k 7 17 0x21a49a7a4e486aa62e4339371622121769088526e5155715304353324d13162b989fa9248ca591f0851662ae504899264244f5511734d453c615494842922d8bb47c58a362429d8a08a0a4a14f544b693b4844191323e11b294bb14151ca9a060b311e2ed1b1225142250d26a4e4418771624ecf7)
(br 89
(k 8 26 0x4d53327248ca08a78b2a8a4d4aa93929248453a1a0c23b93b27e389211764dcaa94529252c7488526a5642bd4149443421a8da821e4428753626849caf2172494a495547c4253d0ad0bb4944f57529e5b4a495528a4d49c89292126a9188494e4ed51145187524b892224a5889b8671264d44790d342244b88b1236276bb91f16e8982e53f0af44cf50b3a4629211f46d4f24a4ec99a423d4898495412422c44388d1dc484a0a1a818a489ea8a5a4bb96d2b21dc7a8b12724fc5150d3dc2720915153d1722929aae2434102b88e93dcba8af1254245689c89ca1a3a44e53d16240c568e21655251b26e2150f054d592d22bca89712929e884a7615ab692323e2a689852962242aa97507750459c53a060b388ab896f2b25249b8350fa5548191310321545141154514a484dae68685383891b0ba21a3c94a47c909552a501)
(k 9 22 0x1134044f56507127a848afaba564be89113f4e4aa84951315b4242d87f2ba4e4a793d504294b123e0ad1524ec4cc7755c338408da2aa4cc3a8912aca491f15e50c2bc8494a41d2110923627a2447b91b0e22c4a093921244ca91ec102a0889a3654cd896924a5649094917143ca891f1ea9a82bd211642e5452aa4949a9412ce194449022269c8a71554845285945288f1eea08a792654c3dd8d2a41362243f8f709e29c3e899172499854fc15259c578ab5949095506a1142a84d94a8082a49295e588808b109e29c448b21454044e4b1133504538498b148424cb70af0aa29c528671265ec478338b11fcab1121322c47b0af3dc7743429caf2a641c478ab136264588a54343994715a2422dc408991254248988d1222b4338ee52c428f71ea47c8317b09304b2bc5b84509e15e4d8ab11e2e50d0d21532bcb388d1b4524850a51648f976093125224ac85110229d0d14724a5dd132641b85714a29c428a92ac5049110d2c4be95320e43c4d51f058a9e5451b0a90ab2bc14a1d4a78ab2bd0d0ab276a888fa36908294bb0da1ec1dcb1145236614879232a647cad145204468329452a50114f0f55c487843a422345789094e164388b12e503)))
(br 87
(br 104
(k 9 24 0x2753926e46c4d551514ad94329a55447c23eb39652da5ca0626a8089ca0e27ea088315528a91883a422aa4049a91b27217490a1a1d42f65c9531534844cd2326e504ba957159434b293d09f20680881a8a3dc16e5d8852068da9e23e1724290127a504435214ec282bd85a57d29a1948089c9361d42b62ad392a64fd3516620d67042acea88428b74ec4e48711b272435370b71061d4a6951112274a98b903f21e9c89c90a4f42ec9c90e03f4e56f1531674e5375945bc43a02a28911725b42a95329e56c9d93d2b243c999510554dc5b91b5d4614a90f26d4878b113a4cca89530d25b45c85515a045515391412145d88359c4889340d13059545272b3827c569592a2b8a3e43c9b8b8a3654c1583487a13a5d95d0675341675ccd3a8a28a1483f0d65649b95d2722fa5690a4842d25445690a2a4ad8cda7a2ac2e96509b90a9c83d6142de2a4ab86b2b60fcac95d5950d165165042af64e93f514d694d0ba2aca89212e4515750a890a4f41c9a51565d45647513a48a1220616740cab0b943ca1899a9a5d49f95d2ae21e4f5531535bcbe8a693d514a08b10428ae1225593327e26eb78b744c5bc9b91f26620c3a8ab2465c43e97d2b2515090b952444d35089194f5)
(br 89
(k 8 26 0x10924a24aa8a8a27a2b4ad94d13d1672e64f525424aa9370898e227a315512aa9c8ab89eae27b89e882a989c8ad32e3dc5c94d2aa44c731574e47113b4f415c4112229d9129e1731255c49999d2aa5b4a793d54d231515240ee15d092668f8244515712ca9e9372268d84887140c44c7491b0a740c4e44126e9a8b98a50f74e4aa9251368688d8b98918e226d0d24a4ec9e89ba265244f4e95041728495310353ca48104a514f1d50d16f26c2ae9b95a26e8f8a78a7a3e40c539352fa8da4210327629cc48bb23621d0d2aa26e898852a22b4b38b990327e525410734d42b6b9a4647c2b49da421454d49090921a5241f13b2365cc3b13f27627e8da7a20648c4f51318a15446cad26a5249091f15d0114906d1095c426c53a721f43a922504f5)
(br 84
(k 8 20 0x1351625bc26c55a1a1945691b26e5145390d44c44d3f24a13a2643dab624ab78f727a41c0e2869674244345ba1a59c9a95653c8988d10e40d2313f26640c930b10931ae8690314ebca821621623d96d2ae4f44d50d24a47c8daa61394fc9a8a218a4d43d8a509b2ac911130e226c9284da8a0fc8d90927a5d83294121a0c52448793f46d4909d21a0b48d97d15a5742695524a1a41aca50c52449a8b1484135194a495b43c11a9f94f1628d96f1352ec08513689a7e24ca19492ac44cb3a062e62ac4c88993650cbe98909b29ea49550c524d0d09347c27eaba46212908524428fa24c0ca1a4ab11a21c7729501)
(k 9 26 0x8d9730d62ad7b26a1ec485392ce1cc314b10ba09e53899044932388ab8bb2de8089c8448e69f83885891aae8898919012ec08a4c8411cc1ccab10654c2ad2109b174514ad8f72f2524879534e429e2e9622263d82257311a264711392422b24d8a70fa1ed5d1dc12342438aae5047b8a0aca404878b2a262829c9490ac1264489c8731dc5d8872a60ca4d83698a5742c8b91621e8498c5087484a08405214ec21d131723d51b24643c8997f0be2342465388d59c4c85d1cc234498990ba1882e89309c21c4986e2422384989d15a1744290f2263d44c95361c4849c8a209215ab38e22024844689d15c21cbb1012ac5884e93914e5244857d2de43c8693b41c2821942b94a1b4248852a65444047310112514a1c5131ea48c83956314504ad16221a47ca714124a5bc2c93510629c8392310e5e48791f2a21e4428ad2924e8528ad10e5dc5882909d10e3d8512021ac5591f4847740c11a3b8a093920c2e46b09d2ec41c931072ac2e455a421551b56f08349429d1b2445443d439a7250ca796f08751447d23107504b38d702b5390b6274a98672065349985928a9f88744c47c899623dc9b82ac4ccd74e45d9232065dc2e5072864dc2a2359432b24ccb9a92206245250bb3dc4dd5d0528834e4499772a62725586526e8fa6a043a7e4ec1dd6f29e4dc8face574a490f2a67485ecbb08740c9d8d710a48c7b96f40424a9a84d9131ea5445d93743c8f93b2de4e53d07aa4a4cc8789328240435ccfa268481c5672125dc6b9372aa0e244d390b15bc4e4f71130f620c4982915629a6289faaa2269a94119348c8194f4040e2a0a4a0f2a4a1a20620654caea9e4e4be8ab14a1dc8688527e5bc0ee99815abb8ee81a76276808a7a6e0ad4ec429ee122214d70f71531ccbd8bb42454d234849f))))
(br 122
(k 0 0 0x0)
(br 93
(k 9 34 0x13914f4e42a8b147c4d95310a294c294d2b650c9b96d2aa5dc4091b083a6a688ef1ee5d446d451452b650d0f2e49e9012824943dc418b930e274ac939102344588752aa5d492a1a2a21d28f82e51f12226c59854af651c9b8a54e466c49ad21a4122b390a26aa984d4d14f44e56f24a1268788fa0226a8d97521a1265dcba8ab3262cc3bd1b36e4dcb3a821411393443a8a530a338770ca204a99750b8a8e505351415dcb78a09450e25d50d0a090e8d92540d1308d0ef11e1c49b87706b10e4f83b95210e4d8b9841a3e598b989d23e5b83442513a3485d51421a13c388b324c751450ca9e8106b395d0d6a296d0ba6b4e09991562ca9e8689651565659114554c1c8591521a28090a2e20ca17b21c7b90a1745b91b21e688488aa0871a28faa228a869016145c4194439a2ba810e8992656c3499d2724dcb393d12247ca5089a1a1ac4393727a59c8da820814cc549692ba244c3887356674b98b315143cb7a4a84821459c8389d19c8695b26e3dc8d9092e4748b711e1dc5649a8b71622a4c296d0ab294aa93710946c4ea3e1cc4da421591ee5b49c9724342065c90d2ca3a45489b1eea790f0864f4808808559724cca3a361d45452516e50549)
(k 9 28 0xa293d27246ca78b120e528819654948f96719c4789b2b6564998931412ce554aca1a54c46d472de2369e92513f4e42158716e4dc4d4b3880ae2214929591628791f44c46c4d48fa2643c929220ca26a8d9a221a09126aa293710d46ca3933294ad975272494c895920e53c8f8d1282a489c83996513f624b397d26a52d0129e2729d843171564a08869352728992520e0e6ba9ae26a7b89d83490116e2c4688ad1222cc839ee46c2d9030fe4d48fa4217316518a9ea1e2ac5b97d0fa23ca79372963bca0866d892e217555d4113d5943ea360b355d3915727e9d92305ba8244cae97921e5649ca1a1de19d1f08688f1561264f442a365f54510e688b8901282434f70ac98a505210b8af24cc3bd593126349e8aca761731c5652424dc8691f494504489212f248c28299aae3448093d03e21c2cc4290143c1d8b70652762148126e47d674240d1424a915a1cc6b91b24a156a88b714a08222641c5cd1b24a3dd411893bca989f0a254468926244588e92420e64941cca58a095229a9085488d96e29c348b25e49ca12242528e90931214249e9ee0fe1528da8a43c588a2885345570850d159452d1b1395cc5951321e26a868691621b4b910d20e2a4909410d73dc688528d143c4189089994aa785288521eb6a920a7a66494a28b911221c731d24dca993927a27ea49070409414cc5056f1414fc478b715210f204528b9594c485c8b626658a1a162214d102aa425049c9072aa4f4a59492e62a4409ee14d1ee399de9d8a58672a613c53a3e0439de9088693e4e42b83094e172514a396526a52892962204548ab2821625041cc65c688ce2c4ab0ab11234456aee13e2b89c90e0b14fd252de61d1340c9d))))))
(br 88
(br 172
(br 134
(k 8 22 0x3c49892529e4844baae08355cb524650cad8b90b934c2e5652260a94c4a68c354ca798529a50cb992e2b6ba95528221e8992525a5942d4d117521e554f10792425bc2b6c2a723c4b29a69d81b4b91de2543c8b516644c688a92621e26689f2023f84492d05d2e4bb0689574d49d98d0d30f29895b15751ca784d93528e23c2584da7e3225d95729e3445ca5a176918ae869aae2ed251250b31a63a92d1727b89a92525a4f81c9354e4d910f0d35d49a8c50d1534929411e21e29684fa4218a9c8295392de55c909751862ec988cd06280a069f88727627e2d94326e33438896aae2ae9295d0d94e44e49297207b4d4d115b5344e468a8227e574919251322dc5a8a527620ca79394c48189883b9551724f8891a255c44d3924ab78a697127653c538d32f650c9c9574844b46c9312f62ec4d90f2821b2a19253dc5bc40d2126a1a226d3f0832421ec4b13f294485231ee4dc5b83d98d55c50565404af)
(br 135
(k 8 25 0x19926e68a666c8632ae2d4668f72ca30c698364b91a25994312a40d350cc9a25756f0d14f459d012fa1ee26e59cb9a6a40c2a26c9572e41ea55cb961c5b89a90227a809751032bc27c2e49b93d13259a5a2ea5a846a6a2cca59a52ba554be97536434889272082968b716a4a85c85c87b93d2047b05b9729c89eaae40455cbb34430c9e88919a2d44ecbc937254c29a6a989a9520389b24ec810d92e45494d25a172689571a6264bea7e0830fa8196726e5544d8b293d14e26c9f09b4e44d4912ea2d4528ba99a0834f53b0b92ec808409862dcad8a93c42049f9571e24f4e91351ea40c6684f8b314a4b4d897d16e2648387d11a174448f72e4c29714945ac5c93f20251cad97b37230c549572e64f47a96f11327e55c619a240d31)
(br 137
(k 8 21 0x9c8b3a76314a08ab1ea4ba7e0d94fc9e94124aa384fd5313f2ac598e62a62b81cd5121c166818811e413e819521223652d0d90d15bd3306c82d5034c53f2024cc92afa2be25a1515ecd91d2a993316612e272b3ade206a38c397b47c5945aafa2de399760e94fc4fc2fa54c3926a4b844877262819232ac4fd7b07307493e5e46892e4956f04fa7e2d84f9ea2064395e34c34c365032622b42bc9f25a1a66296f04fa72534a8a8e206928a79663d43d4d12e45b89c95316f4b537)
(k 9 32 0xa8a622dc748f1068a0e31539131574778ad13115720ea7a6a3dc8093f1511791572a63d8d32a2534ae8712da20417281b3aa797d2de13f2a2a9a622dc5688196f4b44049995130a9d8988af2ac4ecf709f3d5210618a78f229e528892e629d0317251c8382725da06a894b0a54ccb28a90a3a06404cd12d2ea9d8989ea20e7b89da7e3648f13515221c7a9732a65946c9311663bc9f93b56c2a64ed212ba2a47795b1724cca593f04fa42688e92823c4569472ca3647aa860d1242838f51e2aa813e9a8b50b54e462a0605d40cae8a92662ec7316627e8089b14a3a44d4d91394c45b8789ea9e8615032fe5a4998712f22cc668c315a1e26c85c85ca0e1072e54f2da3bc66a7266c2a4e910351c335012a65549d94b027cb940c539391532667889f2a21d4be89530a5d447a0629c5a8a92ac5b8ad2aa15e5d88199a2cc808a79862022ec57aae0f2a593b4844ccb395528e56c9d9692ae5747494b1de48480a9a1393c4cd8f50ab3443c54715a2949d9551663a53d012e57a06558b91663bc568d12962a44087914a4d451cf52aa988485030b91074d46fd213c4618ad16e2d4548e92ae364598d14b42a640c61a0e4f46c8e90f119a2bd391534c453c9f29a3bc9d8b334d1f04ec579392aa808cd1726aca59511a64b4a18f54848fa6e11221cb794b2761769893d1ea2428388193126650c9eae209f1a641cab881976908f7166418989de176a084fa6e102569551d251d25))))
(br 154
(k 9 28 0x819125e4aea425c4208b912141c2e55128251c40d39030d0120e909413622a47bb16202be9371a220eb9854aca14a3c50d0b92a24e47d081a4251c5499a10e12eb885ca0e4f4569472f25543c521139404408b31521e2668d12a68f8619d22062ae5781768d953166ab92528e27c54d031574344fd01101484a902455546c0f89b91b2bce09250aa34d1f2a221a11b28e5c55711b47ca92a652c28e54c9940ca6843d995742446119d5447d026c54a1aab94b23e484ae9552a21574053710d6a42a51b1e44dc1f51b1762b4909255a443c868a7a062b4b911f3a53113f2864d8ad2e64f49190311e2ac2455b28e1668f94f14754d311032e48682e68d93f10250ca90aa4949b90d26634c5caee30c748f12a24e440db125a6c8c18aa89baf25acb89694b4a889faca2723d8968b934c27d3317146c9e8999731692725ccd394329e534408ab2e24352d0ee404bd91b27e6889fa6251c3bc51c4e874aa25d8b912e34c99939166172a793d15a236969851a24051f086a5a2942a93128e3354113f2624e4b289d2d216551cb90b95749989c87d5448da062a625a4389526e25c819471412a4389a9141152b48598a93345c4ad21a282a18d11512e42a43353f17b5749190d2a2989b28984b5512ca5cc9e9572965749f93324a0c2a06a893f2e29084faaa30a8791304e92d544ae9a22aaa08bca8621e1e22a2878d1144d492528e2f2a19b20f16247d1034c4f5)
(br 184
(k 9 31 0x2421e44c92321a5044044cc7b98b2ce534a9a42264be8d1099434485511572bcb48a92aa808d30f14f43196718a3dc4f8b31de52c40d212a2a08788a8a422dcbe94d2028f881972a78e90cd2a26c89e97d15254c6c8cd4e41e223e9c9412ca3649ea9e5dc7b8ab2de434748d141c879250d11662942ae87887ade4e50d2aa2e44088f15654c07d2de68aaa07d1dca52ea1321d50d10d4043653f10213f2946895215e344b546c14a8d9572aa778404690f220486939172908598a7a02186689472722444f8489de2ac5ca3e49423c4181647d2ea50c1dd1b1775bc488ea03a558810a52a45c88096f2ae4e50d0912022a4b490d1062e4a399a14d53d2107743c2bc5a9a21761b23a8d3099334ad13f495034c4968485691de624968d3266594aa95d2a25cc5c8d92824e430a56c3890f4e44e5310cda72a7890b5255443cd920286887a7e13253c96a0621a3649c9411726886695a3429e83c50d41c4fce91212aa41cb4890a624f474a4a47d3b13f1011035dcb394a4e42fa9f9d210e77852972052966438ef2aa6c87496d1742e498a1a0af21c8d8d35ac61c4c495131286778a92ca32a314b294f29a494a198540c968528794041de6caa20c54e480ace2d64344793950440c6c898aba53d770ef2063648105514a4c4e925c12a40887ad64345c9a21651b2b392d23e4c52313f20653c4f91b21a4ccae8d11d24e4a6881aca5448f90130a31492a8e21a262779010451024345c9a23a4b744c1474c49d2ca14c5685d14a2dcae94d24a54c4f4f10d14b4478ab13d2a225a5c94b47c4c52314f2262dca58f75042646895141c09f12d512ba2045b9232b63dc9f955484f5)
(br 160
(k 8 27 0x8d99934c9514a2dd1b13e554434688bb48c344a91663a462881aa23649c94b53c40da314f3bc4053f2ba0b58ef5d42eca510d2dc68a361762a8e91065fc6689f28e152aa81dc818d12fe8d955176244668812ba3a848d0327e554d94c440c6193912d435210b2a1a5f4ba95516e2b53b09da1a9284e5032424cd070819127a84a83e90115e8d9332722aab388d939274968558a3a364b5650a94945b8b28bb14d2249995d24a5549c9471a28689690d3144353712d3d513)
(k 9 30 0x14a544c59072f225a74880a065f4a39232ba0b32065b4a895520212e40cc516d2d46154726e2dc5b42d5033451323e41d3923627216e8996d33440577054d2d4054f03450327a3353917247c748812864dcbb8a529e46cef1032024fcf10a54342cc86881a3e6a4a393f19a3447798b1025b49191b2ee352312c48bb404693325dcdc96917250c4895523647c46c5c99a2668382be34a9e41c68a0616e9689d95b236112868b92aa41da105d9552247b96f2866e4388c33164e52348448c87a7a1034b49e868a72bc854cb33a44b490aa225a5a41232bd01172594969330bb2cc7784ba3e4dca39034e440d3d13f5442a2b68b934440c3e96a8989e81474e5032944350f296205a513621e2ecbf891a062e5750bb21e4e4dc953226598ef29e0fa8f85b8bb1ee55ca59a21b21b287a362ea8089c9014843648faaa98a9a16a544bc8ef1d23c49f95d1723142f643d472aa2045c96730a3c4808a8a5a2a23a49d8b55a44ec61931484404c527ea686c92113147c87afa03ba1e5749094f2ca2254d22615e8088118a5547892d1522e50d101176364a390f1e22a444c9da5a2ca29e65cb7a42b493d15a3a4a508793b4b48d9371b23c4bc90d1de4fcae8b918ab582bc9f91b2f257459a9a43c898ad28e5acbe8991522e46c951335950a89b22dc9990327a1ec9d91f2f243483a4a11f5349195526e41c4e8b91e24b40813650f23e2dd252262b4f5)))))
(br 82
(br 154
(br 128
(k 8 33 0x2dd832e61d9030625dc9e8ad13e184489432a61dc318811662a44d8d910d1372f253c2ae8f979272b98b72a65accc98328640d45067504bb16a3dc6b829c5c55727261c478ab16a8f9860af55d2310d173206166a289f15a5f45a8ab2b625c5ba3e5e4a98f74c41795ec4f8afa063c4b595b16a53c53d3147c48d5326e2aecc90d1ae3dd591454fca58ac8594f10b32a46b8d91321e2d0ae615e4485a9060a6515851431669b85d93628a2ecad16e2925653927a28a51cc192d54d0f01956543c31895272244598bc85da1a96896b3a1cc25cb998b4fc5157d16a25aa98578ae2040ba5d49c8b32ec3994727e6c857848a8a54c4988115a2ccab0e947c16aa385493f25c2b4d925a5345986caee8184b8b32ee35cbe94516e3648f16521e2d53744c47c4492d27e5f4ea8ab12e35c9c8e914f2a521)
(k 9 37 0xc28f889a82a29b11ea56ca193d23e17444c2e93d33227c9cab21042c88f84ba26564aba621664e84e91323c2ecb91a14b44c48fa4a6c89faa615e4482e45053344c5a92d152a38b7113272048966819411ee59571097664968103244b312a6c9312ce2dc578cd48c778b895254c40d470d94944185926424a52d31136224b38f517155c7109d262c885d8750fa2dc4782bcd92ac6192d10627c389ae0989766ca6e17244c449021315154904888904aa8240cb895a2e49b85697647c5c54d1315a45353d10217635d490a9292a39b22dc38a3614f2e48d9390ea3dc48a421ea2e2a7854ab21dc4a8cd15e5144c8912925049ba0e11b1d42044891b26e6749195316617346d313643652513e1452f2b894729e4e51f1132242a68fb221391062b48d8b31228999126e27c929531254c4af27a16717227c6c84996654c5fd370d93bd13286614a7857a3e4f492aca55c4c5490b894547d0724274898854a6e574b99132ce2e496854a922629e89ca66564c89531125950f11f342504ac9491030a2a062bc5b9852ae3351f15259d6528629e9084f93a4dc4e55b0af1392ae5c51f09f2e45b95b3d412a5792d2462a43d55b2b230c6692215e60ca18cd14930c4e89f98316e5c4f543c47c5d90f18659c9b8af28a2d24e56525a56c4d9b216b47d311491311762d2618cd2ce8794326641ca294f10334c7792d282a389893319a3bc90a4a10f494a093926253c7a95b28e2544f92d0bb484d70d746cf102bd0f5145a8c30af684ac824cac9ae3a8acab62b25254f1494c415e3c93a15713924cad9592cab98d314e13a8394f25a224409723dd0d))
(br 172
(br 144
(k 8 30 0x2e46b8712ce18c478ef12a504a90ee3bc8191f29623c318731064486b92e3344086b96a26c5b8b31a630c4dc2241ee8390d0dcb38b32ae5c8bc96a152988cd0b5157224d70b9204172a49e223e6197611e2242a4d72444c47b94f16e434388f527e35c96ae230a2a48684a13e2ec6b8b521a3a87aa722b422425aa793f5e4408b895230aab90d2921221855248f933246434891865c4bb1ea848d2814e789862d4a997540c5593f136224244bb16e2b47b86182157b2de5d42c8ab40c5b8ad1665b4af1750a7a066187b9762bc598caa1210d65c7896a26e43444b0aab86185a9e254ca6a3e8087886b903524668911ee2dc3c5010e24e4c5)
(k 9 41 0xb88ab90a4ecb28b728a6647491312a2a49983b09234c2b8af54c4986529e5994d13b2e6ae92d0e94940c315ea98e615cb394315344cb292529a4b59109f952558f509f504988404202409a5076574578490ae5e43297528aa98a72cc9c94329e3d4a0931156494a69b21662a62a44f8808d310128a2a5092049292d11227ac88204b336416c4b46c966594448ca2544f4491ea5342ba1e2e255941262a485b834ca496630c668d712e4c438a4a4784e5330af2129f855a022ec7b93148c4cc15e67d531565994729a4f44a93127244d1f171141245071310911232043f9650b627c438732a66c86c92e2ae3c889a8220254c4494f2822d4cd0d951448d7518a28a5d84f9232bca48244d947c2ce9e96f34c2ad25034a8a264388f529a5f49293943c2ecb893941c5149f88f2a496a0618518527a65cba95d1a62bd5324653c8992d24a59a6e05114717543c6b8a3a4a6c9372a61c48989b1ee4fc5689716a989851ea104a694525a1b2409072725944497213613e2ba9185392d2763d4a48b51865bc751795344c50f1395045d45496733252430cf50c31e48385c9a6504d9179152504a390f5142d53330a0624b5652860f25d4b88ab2ca61457945272808c540c4c4ad94d28a50496a7e788a4817636545286525711ee224a79221a618a0f71dc9129659444a12365251714f451484a824c49185da063c46b8629724dcef15d0bcace56cae96f2e25dc9b8b710225ca385790329a5b4d09912ba5c4c38a92ec5aa26165405571a63dc2249c8a94b4a482ec3296f2ca1860e25d8b7166a289f92e19aa48a496a809071451092ec513620952bd910ea34c968a943c55c2bd6f18616e878549764e4136a2a0212e19c3c90719a26cbd98a1369f8b5056d0f405851a6788878b4999404598b51762a53112d2ca1647b8d32262cc4090f1124c4b91314950d))
(br 160
(k 9 31 0x131112ab92d2ce2dcb69392ba50c99840c2049685d95227cbf84aa72b393110151c6b8b7514ae8819a626684a260a2a266c9572664b49d1ee56c06c8a918a808d72665f54533228a8495d16729a5e44e97d266c58c5a7228e5f52326289855ab63c53f1334f428a8194d2b659cb6ade4dca485981a44ea625b4538af112595031575244b9371ee51c898b708995f40c1791a4b6aea5347ba6256c9b8ab8a91762e23488953c28e8193f26e2cd4916e8085d8b33a444c2a549314549311362cc40d9712e29cc19474047b9332ca44c628890816844e8b726ea28a788197623c628c32fe2b4b889d0923c45ba5a18a514b289f97528a2ec34a0251d091032923c55d06c99a32a848849222e29886ca8a292bf92d1e22dc629de27e4c4779ae8d84e91327e7a851c6ba7e55d250c305da0692a0e11b0af2641dcc3092524a78873c42c88313641c1323145799a848236b498925a8093328e4249291219a59841caf22629c6294726626c6193e26627c628b33dc3c4b793a1e269815ea7891a8a62c4f9130ce8b759509012a124e91216ea49252622ccb697628a9c846cc50898932bc8493b25a5b44788d96e12ea782f10e16d0120e2da6ecae92d2924cca39791ee21c8394f149274778491012dc514f12ec1f42ed1318a3dc9f05da021768493608e18c4682f0fe4fc5d9571ee2dcbf86529e0be4e9662ae5748389b2de4fc7b93313a6b86694f13627c9194716e574ab9492762742d26b4a389f276ca9e2988a2a7228e929528684eca494b236274699572668484dd093dc669792da1332a45b88336a50c628892d25d48d89135c46c86a9e1667a83c53b4e4568929d240d21)
(br 166
(br 144
(k 8 24 0x2663345a51b5244197528624c4a93f157172869ae5fc7b86b9694b457857a7625a21a7893e0a9a9253c1dd5b12e2747b8af21a624389312ed0905d8b9524c89313128f8848b326230cb68cd27646cab8c51ae48884854d49089614bb3a409d8d2788bb27e3dc1c9692da6250d16647d3905a88493a4898916e2e4578bb25a35cb49393225b4a18308579d22dc9c92d47c8689b10d3c462874a0eb89030cd0810b4891524caa9e348f727e5d46289da722cc5783b94f2ea634d89a12b65c47103b95e5dc478ab25a4fca58f70fe46c6cc911362041dc4f848a925d912081a9e788f215e7483a43493b27247ca194f334ba87915e4356d0e90912bca497511b47c81a622a62925d8b32ce5d44f8f727e2bc29d0d42501)
(k 9 27 0x48931059a8a2ec7a96f1534f5030e22ac9f937059ae28983653d5a4448a997d1565143a53116a2dc9b8d72264c8a2855a8e2ec4093f27a4cc628b716a3dc57a461b2778a4a5a1228381314e44f8b75c4d08cd2cc2cd1327a1d228a779312ec2cc9ea92226a382de335715249b94543c62ca28f52a63645aa7e2250917105dae25e4ca9663bc176a4975684b28b8a8a2bc9f969102062d732cd7115327ecb877a9e292c293d424449471ae4b51b06b9de5cc0bb53d5313e2365ccef2862622cd490d94b57130a12e7a88920e5c84c85caf207116f2e49d16a0932e43aa62b893f10f34c4ccbb0712bc4485c87515e4284ca92644209034340439b22ae9ba9259ccaa7a5a4ba98b27ea98ab07304546d6d2962a67b88495e4e4a2830c57a3654d3115348c54d2d0bb15e89966194a78890832362ec558c51862cc2f23c8890b22549c93211230a1a0ab90229d0d25c1dd1f11b0af21a33442912244bc87914e2cc2bd390b32642625251b1124fc8793b2726c824ca71cc4f48f06c8ee29cab11b1222645392e51c2d219a6c9234f4a286ca721762652d13143c8698631503404173524cc8d913e9883b89989330654d1b14e10146c4e95d0f2988a4a762e440d3913127c2d280a8a13a1e444a4634d0d1312467a8868b8976778a49454fc46c9c9494b4f1))
(br 116
(k 8 25 0x5993f2d22ac4fca4a364e444a12292328a4ace21e8496629c4b8ad18a24ca59772923988dada2365788d9862929d86691323ca193729e21e5990f16e314619372043e99d13d5a4a19132722b4a79a92f21a4449915149191f13b0a91025246c8310a246c628af21e23628a9f9474043bcb70ef5743424044da92514ab88796e6a4cb94f2263bcae966848ad0a2b0e6a4ad99312e5dcb4859859d45276a496943c6191f0a953ca395d1453bc92a7a0bb42523089a7e4f5395c478907)
(k 9 28 0x46c5b51b524cd312664539791663dc5781dcaf264ab92317915e132818559129682ed034e44b49f0b33650108994529651cada725c82bc668b313b2d42cd394047a8a493e34c44cd94fc0c628a4fc2f9532de4dcc48b721a9688f9790bb43487ace22440ca9a7212d37635ed09711940691f1664e56910d137194a788930621cc291f525011725485248d91332e48cc28ca55ccc8a720e3d4da9390bb5e4236a491f1491b22a4ad9533065989b2464b44fd1329e8085d89f0bb1520d2bc89d1663299920e2243154718529eab86694e2e50d02dc812725989f34d090d089925a8485ca1a7783c854a724343a8cd16e43ca18d95745a45cd4921255c698b7312212132b88b71a655d531ae292548d9a723d44e9370429022b4a796615a818711123146312e35cab8d30924cd1b14f48c206272b682be819022dc4c8ca4dd011092a4249331a68988088925a40cb69571094e46b8f52264cc69b4241cbc95d23e3bd3d0aba8e0c29f983276524698a749411228aab88694e5b46c8a2af22065151324653d010898a940491887ad2274bc91f4f49295d1de2e4a48d36442245d95b26e50ca588685bd3b1b21c50f1474b45d8ca29cb48bb90f1722245d98926eab89693b4049c8176a48a732e27eb487117255d0d2f24e5450578bb2f2868a2a5a2ac5c9520bb4b4ef12534c1debc9692922ae9ca3e0bb51492a4646c34c2652d53cf1))))))
(br 154
(br 58
(br 104
(k 7 20 0x156a997329630c264772ba2ba1e2b9a1e186296599b248c2bc46cd92ec4dd5910f434a3a6240424c5d95d12e5eca399327221c99a3e21aa782bd012d22ec3ba4213353c7ba0e09325c9c87d0bb46c46d3111f56443851d1b54c1268daf62369b815c329b22050f0d91762829ca1a0d943c998ab27e5f486aca23e15eb98bb2863649d44c1652a278889139264af16651c8984e5132ac2ac8111e13944d1f0544af43d3713348cf5)
(k 9 30 0x4c4b327225c3f88d89126e5dc1dc4fd0325a5cd011010f11dc7d0f25a826478a06a787889121c2cc9b0d93dc83877264558972061f49889127a41cae94123610e41cf115920caf0b33d426c8989198677821c57879122809912a25044d86d1de27c7a9121223bc1c91a0af4c4898f5206156618f728e4a8618f11ea1543e90721a698165312ec46c2bc404b54344a89b29e41c7a9ae0d74048393929c3c4b714b3a436428826c9516e20d311494f44dc890f13d49193906990d26e3dcbca1e5945b9411125455915753c3d5071591ea4c51f03b95626c408510f689824c7a9e2204365591b416e8d9de08d92a6c8ef15641c8f98623655ca493911b2ac5393d29e564839d20d926c9994f2725043e82f2ca4f43b8f523e5448996614f434b50af18620455979112544b88559762cc3651b10f4343652307744c46c789432b220d4140c2cc24c59a3644c4c90723e29c5a85a91b2f2544898b340c7a922668364af1571ee14c1e4618ce5985903395e24c4e4b301c95e7a8511ee504710c21864089c8fa2262ae818f72363bc3dc33a62434a389f12e2626193d20e1264794309f1f46b9320919ea818d31de23c4d8ab23e254a71310f25b82796a2ec9d0d90d90e92ac579431ea595132020bb54446c5d93f0ee5cd313224e50f1014b4255231372741d22b26c8b515e16c4e96544c7a866a1ea992504f4aca264a94f1ea4051f1132625647a89c87343c1c49916a18444d0118608f364879731ea48c8f8d30b26696626246c810504d91a68989918651cb88711022265593929e2749b9de41c2620ee8991f21e6694f0f234c4e90714e25c968b51862bc9c88140cad08915715340c558b315a26d01157112748f50b527521))
(br 64
(k 9 34 0x14929e50d0310e4b420ae2684c288908d94f5c4c316a124c896716e20c56907083a4630c7b93f296689410a713a7882e51b26c554c288188953cb39b505f69c248b70b954c4d97d26e3a47891b13a90883987494494789594341562e45aa06434928aca422a4568e91492a28d99a2363a45454f21aa385c4928a730a644a490d1ee5145aab216a334689e22745b8ad1510bb3652d0791b22cc448ee17254a1e2a2077aeeab8bb9b220c9f94318627c43565087aeea4849a0e789451723dc9094f35c30c9091f2061e4448e928a1ae6c8a29560f2568569363dc9f8b31522dd01056ab623e40c4c88335253d5113e35ca3851d0343c5249d362236132818bb29253c47cd13c440d5928613a13a87a4a23e172a8a460aca06a8a422421728f9432b6da827547434236a49ee2923dc9f8ab2465147892121a35c5b89b2068085d8b51ee60c8d95b16e0b54049323e494228b919a54840c35c6189f09253573246788c5b125c42a45aad22b2668788f247c68a7a07d27a8d9d29885488d89713643448880a5a3bc4f88d172494a38950aa2d49e844aa215923ea893d2ca504809470926897615b344aca662e61595452d43c2d4ae9314fc4c44495134c50447d3133410e2ed010aa2544c88096a34cb494d19a8189f93a1032662649515216c2645485d12a236338cd2cc2a4870ab16635c550b32e61a24d8e91515a4878a91ae224869252e44e9b28984e84f85555126e54cb993d3622550f13a2a26c44a8cd524564d10d150c25d2d08719316540cb913a4dd13364c89230ab09747d2115a0ad34c4e94941c4c881a822dc6b88386c93a788669034c4f5)
(br 76
(br 122
(k 7 25 0x2bc9e85653d1eeab93343c6988329613e20cc19452962250f3c45c93329c345490d92624895b0b951c6b8999562625683096e0931e24e8b727e2b45552312a334698f71553645ed5b29e9c8788d927296840cb91a2272969571a62dc568d947c1333444d88f28e1dc4a8d91032ad3926e34c5b8cd44c13a6889f91f364699230c213aa595915a09d43d312cc226579031b25dc6b94714e2b46693716e55c9894b1eea0840cf10d94c525)
(br 90
(k 7 25 0x25a2748788192d27c2090715e20621e5794325a5c88913335c092ac8f12542265649f494ac95a53cde9952e248ca58b71ee4dc418950ee55cbb92529235c989de1313bd1b131202202818f72d246c998b910715e4f8c309524c2e4ef13152496a1a13953c9289c90124a1dc86ab24dc1dd4b1ee46cb304aab25a49291f246434bc971272224a88ad20e53ca491333423e4b4a5939404a9)
(br 50
(k 8 32 0x10f4042ccad171156ac833afe4f4bb95b2a68990d20e47ca48a70a727e8094f05155c8d8f71231665fcb889323e9882028795e4fc998a723e3dc4d9251d241c8d8911f4a916e51c15625a8095320e43caf1366b8a89a60d1113404a49510809a25443988914e35c5b8d943c27c7110f4c429d2523e46caf0932442a45b9d220c698ef25c262548c215e46ca995720e20c4f94729a25c2bcad0fa81821e6c94329e6acb995b24a5345389728e40481a623a483a9615227e4987b0fa534438770da244838499a23bc9990313a27ca78d328e20cf11570808919e26891b2ae1ac6c95e53c8188f10626c308730d92022bca70819b229c6d073254a58ef10f0878e6489671065986c9a61a25688d9071e225c899d26184e91329243cad9572b226c4996923625c13f28e899572964b896a1e48ca79072b2688d30c21b412e43c5789127c928931de46cf11032cc34c599d235cb9)
(k 9 25 0xaf1313c48397128e3bc19a988438c21b27893304cd513342bd31082504710af10f2b240c9191f334a7a9a1b26992a1f44184a88995a7486c91315a9c828aab9312a623c8f9031566c93f26e10e788f71312a43e94b40441c9d04395e152558f726e1ec418ad11e52cd10999311520ee24ccd2544b8d313a5b8878404515571cc99880a063dc6991b0d94c4a588325444c809d221a46ca594530c2bc7d1a2274b30f12065c8a78b91664f44d8ad2f25a4a49391a23a4928d31b22363c4a38788930d11f50f081a1ea19231531e28089b0d9126494478ab2463c4818b72a41b24d8b952d310f101d35c4c48195a53c918d30ef2e49c8e933429e5786ca024b440d3926633468a3e14f3c447c499723dc698a72925a4a08e941c9315251ca89330fa614b394f2063c430c81a5a50c1ee56a465243c5070b920c46ce911f1a243539078835b2662c5589f27e60ca196b2bc368a92963dc4da021523c49c9072a22e4d70771010734c4af20e434a48f706895e1dc499031524e857a7233469a1ea28694d71373a4988832aa25c3bd4713e43c2a4d10599b29c8669332aa35c8787326246c7d054a7e2b498a021b22cd030af2621c443cd10c20e6749722622b412ea893f21e4c44c5032e4558772821a2598731b22dc5493a26e2e49c8779b269a2622891))))
(br 92
(k 9 32 0x27c46c2b50314951c68428a1e372868ad96616e4d8ef4c440c8935261413e448a94e48383645550327e3344b94b26e56c59aa2494919ea30a2085444e5852ba664548a246c2c9950514c4d49e215d2ae988a39332eadc8a4a063d45987d15241cc28bca72352b2889084166a88d09b25e4209491e274847d1320e48cab93f2964345495521e3c417c5e50f16e246a8a623d49c9a220628ea295b2364943451332a10f71c4e49306344c24c899b22729186c94546c92aa208fa067a9252b61b2898b75dc3c4244d11f42750d0ad91f4e4bc8932cc524ef0b31de6684f9ae0f15dc689523a4292a395111b3445691308d9a28f9034c58910717f0e5211491554c49994b2ae614bf881a7236451c6d286272548ef15123e554789312ae688aaa462069090d1aea7a7281a9e52c4d8ad1d22a4999733263345b9852ce50c9b95b2923443a4688b71a64dd130722064488faf219d4e42a29ca2652ca693736440c9b94b2462dd312aa1a286925107187544ad8f126e4fcab955266908544d935c4cc9886c87a93ea89250d9524ab8a4a064350f5642b698898a3e614878cd08241c40c13a81a3e52c66a9e15e6b8bca262b443cf504893a206778b321a13a388cd04a1f454a7213a52cab93f13943c47d650932ecd113156414f47d7913140d2113f2b252cab9252620e4909d21ea2668f8908f52b21f49998329620e9190f149615030f559c41d792aa4fc4852514f2cc6b881a2656c40d1b15516544c8f8a4a36688a49d2a887a8bcab2272a387aaa2206668549ae5944354509f26c5695b17b27e8d849a9e2363188d9de2b253c4b8a92ce3451f0bcab229e4994310f2a48d89ca1a21e988e90a9334564ef10f35d1336571)
(k 9 29 0x7119cac859312504d91a626caf0ba1ec3c88f10f2dc3086309529c0951c4bb1363d4c492524651c838b71065649c95626e2ac0e20e25d9032543f85111e164308ab0932068d9b2095405391ea34c3c8b72b4334899de11315a1f4a49572364a9d201ed0f335031ae20c4d8bb12e2bc8081dc7a84120e29ccd254c30d927c44cb30a70f140c46cb313e4049107495a908778891ea3644d88f1762dc5993a1794c50d0ad16e07719cd90c61acdd89d0a28910b64dcaf21e788870f109ba628d90729e10c9191f13144c0dc611411f49c82bd031450ba1ad7b296808569223dc4e976014c452bc568652968085113a18424cf11222547b08995e2628d9d220247c2bd452cc3641a99a262928bc8ada024e444959484a90358c33642c88f20e484a595721e4fc2ad1b21a3dc788504bb27430c43d591563dc4e88f312435310f10b23e85f0c32621ec4e82b95a4d88da920bb164b30c31e43dcf51121ea5b8194912a4d1)))))
(br 160
(br 64
(k 9 32 0x2a976334a4875132868969ee25c9d8d70bb1ae8389115749441d552ba52c2753f1a613a4cc5496d21253d2110d254434929552cc244f50a71761ac4189516681853d03107494849b22661ae1ae54a7e5447b94b1a62cc4c98a24698834d212aa3bc98925206568629d214e2b44d93b1ae2dcb48a92125146289d9ee4dca58aa95b26222456a7e5250113121a3d45993720e2b47b94b2664ec5b8973444f48488689d264a29011222020ca214b72a4748aa95a1529f824ca294d14e808ef0559ae7898a1313c4c309912a274405090652a4a290d101314b30c51575552104a9325a4449a21012a4b48990a93c50308093d2cc514d11521de6b9b214f5952d46c2ec778a914719a9f856477a8a4fd2d13d5749b8202b9a8a4cc9da1a202364751930b708a46c669762be4fc66a0213e3a95d29e1767793d1b213a6886895a34c5c4b393f202574a79373a56510d5544b5250d93d4132b38ad29e5cc9f92d13e15aa38d32865547a89d27a494535310a94343449740c4fca78d728e2dcb393b10a5644888927a544ae89293a3bc998d331513)
(br 76
(k 9 31 0xb70e618a809332a44d87513a634bf9711d23c4aa8951012bc930d713351c4899a1266c8ef1a627e1de424cd2b424ca494f30c554808c51863a4568ef2cc3149315e21d0d2ce50c418d31793c4618a393e5344048d96618a778912723a46c93d2ea52456a5a0af10119a514579261267894746c9d93940c03ba06b58b307b95e53c40d0134215e5b8279864994746c4385baca3429d9a23d42365590d0e43644b25a24cbd8871ae21484955202314c312a3bc1b24996627e549330771de2ccb707a9b2434cd0d1171272819a12362147a9551362545984d96e1b29995e4dc6989f8933a5130cd1524f4568d32ae3dca58f518a3bca488696e928bc9390819b21ea388ad0b651c998872f63644b9550e64b4428e92121c8a92ca51d670af4342ac5490d2cc628b744c2a4ef0a955c3a48f1ee34ca492526e52c788cd56418a2a52d12a2dca18831a230c489032aa544569391d252c698d941c1574c4af20621a4e4bd8a726e46ca3a8a15e6c9672664fc41cab8344af2720d621cb394f2b2aaa0613aba93f0f149440c951452b4c3043ae2244ac9c129e1043589515e16640d39266364cb9451665588f2f621cab97f13620c4f9473443f8ad27e4dcf50af21a5b825503334334ef18a25a594a3a2626227c4e9d22027b846c9d10d2ce654998b72e24c49c952334488ad1ea5d46c8f742523)
(k 9 28 0x59ca88f112e4c46189b2ec30cad11b1a641c749092762025ec3994d13e5ac839091866c9490c34847a8720f551ccd14729c2a4b30f121a21a8495e1492126190d27443490a4a2625cd492424cc9c95d27eaa86536a152ba89fa8a29eb289d276564838d71ea236788669452421ac74a1251c0c346d4928e5149c95920e224a893b34422412a548f12bc618d72768684e8a919a3d49f84b95e1ea568819664dc74a260ad2a474a4a498514a90fa21c4d8f51012546682b509202514868871ae26e898d146c2bc21a90a66b386890621a4849d10d3c474889a4a112698549092ccb7048a6236440cc326e2dc9c8ef2423a4564a28f726626c74a0e49440cf50d144c8484a90124230d0d0ac9a213a5484ea123dc9f8ef2422267497524a1a27a85d8cd0bb344779b2e182cccd157344b38f526e2bc5b89ba2641c779211214244c4428712023450d13f3a4928b62ca3344a94511b3447793327e4947493924241c40cf53c523)))
(br 166
(br 70
(k 9 32 0x2121748087b2062649c9224f4909850bb554339652764fc2ecf70f2114789a234c46ca71ae43c5789c84f565292848d721e1a43c889175484538599092642a8539b221257881921272788908553a49d12109d3c44190121e34c578b32dc344538b316e7a86c88927643c9f8490aa35c3989f0f23d4748a716634c2ecf715e4a82cc5249b149424bca023bca29390810ce20c9f8731e230c1e49b3a47a86914e16e3bc890e92bc2cc5794540c40c3c446d212123d4a2951204a38d72ac5543a93d332574b8951085614ba8f51033c4910af26447c8d8bb2126c99a071274208592761243487913e2246b9552725247885d2fa56413a919551a220c9911b13e5385d8af43c555210d11e240828a1844b87b1a2214d92650106893a5984e8992dc69a1a2a216646d3105f0d927c988b710659d0d1ae2ae3a5550d14e483827c409574345cd5332a364a8a1e4ec43c4091b2a2c289d8488aa1a2428b9a62224a8a26167262688af47c4c5491390344b388a2dd7951478943102544c29911d2524aaaca0ef4c4688ca1714c4aa859a1aba84885c4b3424689ea20e5542750d484b9)
(k 9 27 0x17129c9e9ad29243ca98710ea13912d4247aa266446c94313955481848a921853f16e46c2925f40e2a99492d44d93d1ea5645ba1221ec885a90a1d25649f9a62d4a796716e4fc91ae647c4c5091ea29e898309025942bc4e9595144252d1653a4b90b91392624f50954421e5c98a40c4c49c96527a4247a871246061a062453117d52440891a1228a9c93f27a21eacae22caa887a945214d92cc04196a544c2a7a1126694f20e5dc9d8ac9391125dca2a1e16a5792d40c5c8b73c416643c55a064fc6b8cd0d92049684fae241c898b718a2d49504f48128a84884a764c4be8ab2b248c64d1f0fe28a2cd031ae166578651e2224a79852262dd010beae2ac95e194419568188510e2cc9b8aa92e1564988f10252c09724d130c348c555a110e5249d048cd39534c4a597926e5a496aaa8d88d91351c2a64fd39113514ac86523e55ca5931292554b911b2dc2546187910253ca988f2ae2148d94516e2923285790e20c2bc9b0af24448cbd8851364f94b0af2cd011013dc24453d1b172246968b73c45c4b487f16e0ab28a23c4fa465449695928e2dc9d87f4e44194b2923dd07344424a79851e24f49686b8b946c424b2a92272628951133449185aa061366c9de0ba2664fcb691b2ae9195527620ca38d70f113e4fc8093b30c30d032720685654242e9032cc448d70732065784d9e25150f0af165214a710f30a204b8878b423285a91b2ca614a288f10629c970af2dc0a62de988f11de4fc8d8415cc2054f1361f4449720af4044196526651c7b8579e225c5b9691724ec98939344404a299924646c5b8d72aa594b490f2662e6849470d11125c8611028986cd0f13e2dc408ab22616e2122dd310621c4308a73222bc771725545c54f30a41c448d113148c53c2e687a624e4f12743641b2ac8d70ca4fc4494520e53c9d969101524af28e2042bc670c24cc4047f155214819392262dc950973150d))
(br 134
(k 7 22 0x2726882a4af272a28752e22f29889532a9f8ab3264b4b29452ae2625389c9521861d4a187326255c559e2262818a2931214d91731734e4a79852d22a4ab92d2d4254b29551522d45553933429e8088325a2ce9fa463145e40671b48527243cc689f3c4b90712028488093925a7b8aa880ade40c5b88719a6448390928a594a78c51522e54906516a3dcc29071722a444965326314e494525a40d25)
(k 9 30 0x20e0b32aca289c9e26b4409372a635cd916e2b4628b508fa06554a28c51124c4b913152406d3d5030ea3144a8812922d46ca5a0f140ca9098a06544b88ef4943bc9b8c8a4a2961513bd710872cc25cd71125949e877a8e63553272077922929374b41dd230998131121dc6baa62ac4f91f2bd091252fe2e45793d2ca634968ad13747c4a9551e24c4e913d042a3eb29e20f5990b65444aa0623cb79571664dca58819b29c84b87951c4d8830ab27c3f8ad16e15e549a209129253c9e9451914b4bda127b830c578812f216c3c8871e25bcba9572863150329e52c9b857a8a4ec4d8d71ee52484a02017c8127624c7b880a6e1b27aaa624a748489524c4b31a95148185a9e205993959d3d12e3c4849a932e2a67a907136514c31031866685496e16e2045495a1372cc0d63a8850ba59c4a8651360eca492d28a4ccaf16e28a549a20ca40c9897b29225c9289515a35c84873106204668a713e2d4571031e21ea688e91125ca1e0d913130cf110217540cb50988d130ca193e1e22d4cd15a34c598e92920ca5c85ca5a1e23454507328a848788d918a2b45789b0ca5f47b9571d25b45c94348c166878af1a28086691e16734480ade15540c5c8cd1122b44d96d1d255c7b82f286344809569f859c968752ee25cc288f10230ca38f52ca3145a859a129f9010811092a4809252625cc8f8f511e4f819cab24a4b44f8c515e1b2a98a940c20440c650ae12d1953f262878b7084aa6364ef13909cb325143d9532bc9889f2ee51c598910f221c5b88515228e3290f344514d30b29452bca98c51d261498a6e03d8914e46b95e684b88712aa5e4594f51d2314928d31de272988812e513))))))))
(br 100
(br 160
(br 30
(k 9 28 0x5491518e53c2a53f16340445889a7a18e9d863aae5bc3f85d9622269084d88b4343450706396644c0ab4ecc72a641c499ee27e488bb0d618a908f521a8483f86715a29c6298b28e45483890ade15c5590d28a55c9d8b132c4dc2ed074cc2951b1452428189f9371452a2594928a79de4fc65a264ec358f50fe4f45d844d3f454589330a540c8391b36427e26e658531262ecada2627e868868ce29ca18b704d899434529751563d4a9aae4f44350716327ebd883a661624356f13f22a53c86a8a28a45458d4f27a5bc8398e19616283a0627a8d88986393f4dc8d907113435090c726a56c628a51322a4a2863a2622659863a022a68491b3dcaf0428cb44ce91373529b95e544569432da16c9e86713758c5b4a29351225449ea9e14a21a49a0215e2b4690b329c2b457a2a07122c55ace13f43492886aae4f49ba761762a5131572367b84d8ab22a21a1f49284526a184369324044084494a2b4c712513746c898c73bc2943a8a798e132868ad42427652a421734fc4fcad081236a78c740c4fc448f72a62ec43455a06126778aca4a6044355718e50c9ea8e1321525693d2a63bca292505210244844a6a6c84793526e22c5b9473d4cd)
(br 45
(k 9 27 0x18e14e214cd1610cd20d031962aa9f863a760a90a5434870e64d4688d6276628ac84999a5d8b3145196578aa8cb14a90823cb598e32c6686b1361cc498532b61365da262762b4b10bb24274889a7a22651cf509999a5b80e632caf2765848689d90236431cbb21c4356f0528828d8236578914853d10d07346c4788115a364b128e22a7a87a8c740d1b276484b0947147594488ca94a2c431cbb2ea1b415e4da1a2de4986303f936548214c713b484ba863aa6598f5063a2a9a85988515a26446c930b1544a38b39168199a26a5948a975514484e91450ce484a99bb21a69c1f97f11e3d46593b1630c71a56712689a9e2c6364bf8b71261ccb7845a6616e4d49299d31e5fca288746c489210fe1262a2b393328e819de2120ee2ec6342a54f2662446889f2a25793548431d3d10a36421d3b2063d474a0e09931c4f8f513d4549d8b112628a68863a0e22a4394727e20e9a8ef11548431c2d633ace8984f4af46cf7)
(br 15
(k 9 26 0x5bd0d2bc398811b20e64395b2c254caf21a4f54f0674908cb2bd3714f1f4ac86758c4346b16118e9f97b266152778bb0aea1aa294711528a224b09ee3a43644dcb595e21c339670d926e4f45586c8ce14cf717b24c4d48f10d18e5b8479de11e9f89fa761b24fc4f95321a63c47a8e15651ccb44c0b14dc638f72bd1b1210872424cd0d07654c8d86310219c638419ee0e65d9351b283821410e2c84132c9da42514a3865a7e21a276908d210e53cb293f16e5985492131c31d131211522ec57890899434930b32262a65d9b20bb1f45993f0b327e549ee8484ec658430ce2044c8a7156839570d613c6394528e818998a295313227c55933091154589a20ec2c8630fe36444cab96619c3dd751024fc4fc19c7340c4dc9f8d90d6206589160a99227ba127a86c9432a251c10e2bd0d55cb68a7099236514448c72da54c15a49a8e29c55a0609b31cbb15d206428ab95b15140d210c1a9e2bc59ade14f40cb796121a44c84953272544579932d615e31d5759c31c57a7621a9985544056140c9990924244c40d0d2a62d68d94718e22a2aca28abaaa46c5550916728e929133644288d96b5bc2d681ada1265849d94f2da47a7e15254cb708b0a924c44cb714e0e65688f0934cc4344096323626899a7e11e358458a90af4841893328e5bc1388109a4fc2bcb326c704b099d0d26c85790d2de4cc5b88d92654c90ab618e1d29090a126364bb14518e9da6e11e24cae9352264cc558b714e4dc5d9473d44fc44c24d3f16346c84966224f70b794f46c29c6391b40c4d84988b132244851214ec435430c744c5888693b23c44cb73bccd)
(br 0
(br 85
(k 8 19 0x529451ea1ea4fc6895e4f44f5211d21362149e8548a63d4908b115a3dc4799a3bc2bc9f9472fe26a1f4599ee23c58ccb0d92ec3dcf51de50d1312121a41c484f70b140c8d8a99214243dd471094fc5c5451de3a431c4545487a8ce7b8cb1262ec5b94344c3dc17cc72422cca38d915a40c7a99a0588a9ee3651328e244528cd1660e656863a7a344908cb16140ca189093d41c41c7b9ea3bc830f514716731ccd27a3a49089d8c71ea2dd1306b11e24c8d9352ba3647a854902226599472427b846c44d5331c3dd5d113344998b31a94842646688f4342ca5791b1b29f85d9ea32d371133bc47)
(k 9 26 0xab863a425d480832caf0a94249c93b0a9334409214fc26e90976212998669215bc1d22152141c1525785494a314cc8671362748489fa2624265a1a13f434294568a918a43490a12ae84354f16f484aea361ee12631489a1a778bd96526a2ca8688696e27ebc95d0d922aac88a94e22677863a8e22a2ec778d60a92b28a9612f2ab8ac9510af60c428d92c6b78a3a6634245844c57a6e7b828e86a26574a98ad4244fc5948498e604b788b2663dd7510d1552bc6856124a214bc9751b242465a3618e74a8a15e26e55c732665d4528a715a5746c8b3116424a388119a59c9e8b120e7a8638bb16634414cb08d12c67b8a52864d49293d1de1ee8382754f212908424f71ac454b10b10d6868425212c24d4929831de51c7ba361a22cd450bb3a41eeb38bfa7e2dca38810b72ec4784e9264ec6590d2f68984541a5014fc1c5450a650c9e93500cd3f55d1b22648431d0d0933bc4046396e11e5d94705796623cf70810a91224989a2c26c99a11e34451cbb2ce41c4586c9027aae265d092ce2a6b99651622a454cc510a2944493d24a0bb31c52a0e28aa788492226e112a287727259caca6a242688689673164ccb792128a9d8b395340429e41a2618e3648d86b12632d470cd12659c9d9de0e6aae13cb78a735a35a9b95921259ca399a2aa9085899644d0d0b33d55b1450a71572b42b51b1162ec4299a2741766689d2c421d2109314c338cb15914e334485672bc2b621c5891b2c24e4e780f24a13c358c72bd0716719a19a408bb3d503))
(br 70
(k 8 25 0xa2aae3348d8b12cc1165790309e4ecc70ce29c10e2c53f1a250c9091b0d24d8598af2dc10a2244f95e40c5314f16631853caf1ea658690fe56d0914a32a86857a6a494b28a790920223c3187f1628d8d913b32c335451ea2ce3347aa2a9b8548cd1ac063a428d8f553c4dd631a2574b293b2661acaca7a19a434515033bc424868a51ea344818ad51c16257890a124ed0709b95e11e5382bca92dc4853d13d1ac484770cd51c485071092747a8d924c74827caf16614c7786b0ce3649d8cb12651d130d12765146c8cd22a50c9e8f52661665789da0e46c449ee28e54c44d3729e19aab889a025bcae91b24229e8190d13a1033347b921202434209131ea5286ca1226e345330f541c22c9091321a1a44e90717110c498731ee214818672bcbb)
(br 50
(k 8 25 0x21a454838851224cd212064d45d92528a31c3e886a125946c9471ea17b0af58c299b70e650c47a6e53c7794704f31d1344c4299f32663cb895d14f434bd94715731c44c34a7e18e1a4d91152262b8ef13541c2bc08cbb22618e5997b1071cd671671ea4ed031074f4294244428a714a5793d21a908a68910ea294848b3b12364a393d27453d1b21c44c9f88995655c8088b2c248458463a121352ecf50428aa598548bb2044fd471de26a404339b22128389ba367b840c451bb11213c24c9d86b34221c2bada2bd652ea0e23687508691e3487d057aca1d4b70498ab206b29330ae2eca68752041021856529aa289e92213636481a2a15e1fc8a8a52a60fe5990314e31c1b4870ae5684d8af27a2cccc93321251485103484454f533431c3351b20e32ce9)
(br 35
(k 9 29 0x5288515a0e628a7b87492110e44c9d8549ee3492626c1cc5709310d3444889d0ee0b31262753728619c5b96720e3dc210da1662b95e0d226c868fe15b0ae5988f3d42a41ccad1022cc4ea0633a1a42f87f09b36433842ab618c4790331c2cc7baca669150c744cc089d09b2bc868890ee3442bc1364c8a533424cf70da2744488228e19a8da7a41c27e4987b8ef3353b03995e358579ea1132647b88920e29c8689d2b6b386384995e3dd2111313651cb793f09319c3b85996e59c9e92131e4ec838689ea2786689d98e748d394729e31cb390740c4505790e1ac748c727c1a27a9132763a4389032c45fc1a23dc6711e36431ca74fc0b82b0a62dc4850723614e8188da8a50c7a87b91b206a38899de55858d3b13d5bc99857102404818339ea424275131d223c8d9960f54dc2786b28a16e898670f541ca38c71b211b2bd031134242944899a15e15e688f53dc1fc579363a43d4a391e21a5bc9991b32cbb)
(k 9 33 0x24cad40c2f88f0fe4cc4299a2ec4589d1223149a8af13e2aa908890a61dc6885396222a4245702b53f33486a8a2dc5bc548bb20659c58a0e28e4349984b26a1cc5988b1522bc9d94a28e7a88da7a2767785da260a61c44796f13e2123b91b0c741c449152424f44d4f528e3bcf706895e484748578e6212428f710d242454349251521526c96526a14e7799a15e3dc58ae221a11621490a123b86682950921a578d11ac818868808a1a1a18e849ab3269b8672da4fcc596f0c75c4998b69ee3bc819074ec22c849ea14e3147b826c870ce23c6889f2a474a8a19a3647a8c518c2ba6c8548a52bc4c8689212141fd671215c455d030a513614a6c8a711e1dc428994fc2da819de2b2a289f93e13e2bc689ee0913344f04899a2bcf51032c4749661ee3bc3390d0a623c3584d93f31ca3a2624209e242549152bc275031373d4a28e92266589d9152b650c869090cd1ac299210ee224688b720e4f4a28ef0c744c344f509f8e641c1f8b7a4246ca983e9ea4d427cd91de7b89d8c73a4ab1472421668996128a2945151b2de2428486c98e4d42bcdba1a0ee26c478732ae9989a92141c3d50310d1a24f48d92118e4d481909081334a291311e3a54f2ec29))))))))
(br 178
(br 128
(k 8 29 0x13503650d4d42ea9e2048f8ab11e54c4fc4fcaf2de5b43488a99361c3e99d11256c3498b2c24345b8a52ea58cb798e2ec68ab24ed131812b222a8696f0d29b8639d22862349d8b11526689a9372f2604565752b6584b18064c71b22ec459611a2235510c71f4348a52ae574f713b13f44d4714f46c0af44c4c8812aa214e296b16232cb195913e1d45988b2ea3a427a7e3449a9671635745393b4f44341ccb118a2ec6394723e3a47b8852a2176898cd53459d09)
(br 132
(k 8 29 0x13b0d14e423c2ae2ce578d9494a6ac2274a88d129e5bca28a290d56415c4956744c32ca74fc3356310705b5393343ba7e2a23c9750cd43413d1329e272a689f95129e59d5d075344234d90732265745ba8a6380ab334c715244cb6a7e41ca790d13f53468981306408554ae9472fecd9532a219cb79732d6194cd2b25b4b1a7e434ad94d0cd41cc197529e5147f17b2a6272639761320e257a3608514e668b723e1dc7a90729e6044f9451a2535331452ce09e9f863aae1a2aa97b1812deae86510754cf7)
(k 9 30 0x28a5c8530761dc6589315628a61caf8b726e3bc22ad49ee26eb18a1a8e634b09250c7334b6a2626a8387f0579510fa2ed3519a2e47a8a518a2c2928851255743029aa2a162998a89ee21a83ab20c728a1e49a94f5645651513a5b4495670d921a2a44e9072da59d812f22bc52a0628a53d71038a2a5442095b20629c839792e255c3e84510a31440d251ea5b45caaa1622bcb19030fa4cc9b95930a2ed1f29a13f2a459c08c278674fcaf172514544cd15151c6c85789f90a294c7059cd13dd830af16d51cbb16109e9a953066b0e57c9b89d10e63c2763884116e344b089313a21c4f0ee14ab683dcb927c584688cd26e54cf541c22413c559a21c45c8c53bc58c3455914a4d43b95d13a4ed570c70c50c713c5298326e54d130c54fc2ce899723d4ab87f26622c6102bd135b42e5352ba5887a8bb2ba18344cc72da3bc9f93316222d1f0bb14509f2ec2ccc71b22a5591562744ec6114a15e664a99628183881761388d13a5c87b8a62ac6c97109333454820ada8981fa3e2a2226b7a760ab44d551851995c525092ae234868af216d1713dcd15141c43dcb95641ee3884c8f27aa2a15e28a8194e9c8b8961166494b58b12b64dc5b8b6a8e898a519a18e8f88b17660cb39534e432975054c8f89e9c96d27e64432ac64d4539332ba2053d0a299a8d84d5070b18851121cc4398e1dc6586689aa2a9d84ecc71641dc428fa19a9294526619a8daa20c74d48a902139544544852b249419aa887716633820cc716428a4555124a4dc498e618e40a2626a24c8f89f90a1644094d26615144d2511653c3f93d3bc584b88cd27a2ccbb1392a24e8a50bb2c4e9)))
(br 196
(br 52
(k 8 21 0x2ce3644f95715e5645da1240d6105bac27b98116218e9e91509f88a9c85292523677975294ac89eaba534539672ae1162ae52a1a14a818869033bc2a46690341c32c32d0d126674459570fe46d3f2b2b69ab2f658c3f98f33a604818bb2e2575150ab98e22c5d99d2364fc4e857a2a7b84dc894e414a4356133a5750948440c40cd912144c4086c9de0b153d1b179454484548f74249111322a514b89552b21d4bc8b11154f45c8f521a6882bc65d3f13f2a46385d55729e4fd374846055509b8a95551509b8a516f4fc8aa42242818bb33a5cc5d5811b229aaaab213b4849b9ee2768f88aa8e1531962ecc0a261132bd211214ecae91b4f462a0213d31c8088aa423bc65925121274e9)
(br 70
(k 9 33 0x68a26664b79372ba9c9250a61fc458a513a33454810a4fc6384155492a722c2308af0b28487b9022c44251b0d126a8185ca9a5d49e91521a1372149e8a523641c869092ea4d52113d085334e913522610215e6690a4548d90940424232cb393f40c899b531a5e48f91b13b5349e852a02424a390d2ea3a4aaa9e05653b2954d27a6d47491f28e54454d392265d42425d89d1012bc6390d1221fd1513d16254c688ef1ee3a45c95128e4544f4cd46c32a90a061612bc6748096109c77829a9e226b890d14a2443f89ca0623e5c8cd2369ab0221a44c3088528e4fc8d81d4af27a454ab857b7e64d2108a935316584aa93d0e66745898f1754dcb895e26aad8f71152753b1554244d4308c72263e889a4a1154853912114f2bc19d131de26c91101242818638812c253c8391b27a574ab86520627486909185484d1089a6a454b91611727489a27e0d14e48497144c8191b0614348a8af13a5d46693d51440c2448191511e334248410b22c4bb3d44d4408a72a22bc21c4d945152868611012b444c569621629c8f5145424d9)
(br 79
(k 8 32 0xb383f8b395e13a8489127a63cb991f0fa204cf9ab29e4ed87156294cb0af0fc32d130a290ec983397f1cd3f0578cb4fc8f9522ce5d88f14d2aa5d49a857832c7912664c5dade21d091673d44588993547c574b39355ac2bd3d121274164d9121434748545451622744593b13b1645c8f5102364748a89768a82996b2a222c4991f1b280829901212bd8484bb23d37045a7e2421fd6f2e64545c93b1ea0ce39b2e3bc5fc274cb51c2a2b192141c23c5494e11f1764ec5c8a521c2e2c991f44c44c9f87f0fc1cc4f2ce11e23e898f21b233868a0e2767488488a8790ce57a42638908435212bc588f51728182cc559350f21f4af0b315c44814cb595e8989102b2ec2bd071391227a89310221241c4095d1de24c9f9151d25c87a8ce20e2a48f13b2725147493a172294458bb0af41cc7109364f7)
(k 9 29 0xb38e634415239a12434b693d29e09a8e640c9c93f2bc1cd5722a908aba8a2126591f1391226c8448cea42242b089c972242688578b91b27b866a7a1b2a2aba27a26a9c93f28a55c8692110753cb6b220d94f42a53f4042ec578b30ee3649f87318e23c65a261814846895522a47c6c95121a494b1826a1259c56d3528e2e44248a9130e641c479011763646593f4dcab903164334b092121a26aa795522a5144853d1155b44f48aa0219a5c8579510a5484409010f7364484a29512e65bc7b8ef28e69c408891060b28f98e18e478448a52ec514cb1736449fa262284544c9032b222cb0935122688813d54f2263bc8f96720e204c299d2f25849b93511319a1c90d11b13c4fd6d121244ab8488d945444c9a9a226a44d4511b176928b915729e534364515574fc6591f4247a8264f71ea2ec5289d21223c4893f18155c6c8cb20e40c77a722b83b9131210f2224a88830e629c438912722ac4e95e15e8f866a061166c88995a15244c4e88f32c33423d1320629e8d89089d2b2674a392526a8694a2065c82764e8872b25788a96e2b47b89a97623c5c84da2640cd10f73d4b10a8a3e2148d8932c240477847d5344c54ccb2424ece9))))
(br 88
(k 8 27 0x535593323dca391b152604868a90e6684af1332ec8391b11e1024e854881166134d091b11e26e5b99a2b5211de1214ec9f91b13a51c56a0647c454d91132062bd250750b35653d11b226bc88a9031de5848d89d2aa4949eaa219a2745d8a52065c84fd591ee4ccab91f20e4ec6c48b24a3bc818452ba9c89c94d34445441c5b94327e274af03595e658ac82d97226cd113b3dc2949d88112233503081ab26c8ada1a46c2ba29caf40416e578d91371561f4cb11526e3989144d351351664942b55d3d44cc8989c8ab2bc454cd29a2263353d14a19a478d6a1a1135848394f14a455350af0ab95ea790346c4849f91b13926a8194d2aa344869720c55649c91319647c688838b722a5e4a393d2e647c6893f53c80aa613b404578a7a364542e4899432e64f4bcaa611b4cd0d1de5448191f13d364554d10c522a1ee398ef2ba23d3966c20e819132a62cc9f88399a3bd251353d5710cb1663bce9)
(br 169
(k 9 28 0x1391554849f9750ab32c0e29e99a5b44855715d40c7491f103404bc89328e7b89b2ba5bc488cb29e4f4998d91392cc55d3f0ab47c4e5030592a5150c0a2a4dd0d16129e5443491f27a3a48088112262820ea8947286639131de40c86a4a113614a79a20409b247d37202604315212da53c8693f4243148d93d16659c408ef0a7a4220581202364bc8e926e5ccab866a7229e4046c9794348191f0f712647d135342a29f933151494448ad11523e2dca3a7a34457caba7253c86a8a20617315d2454d4e4929153d418145559242554565030af22a4fd3913951458d1b161434808c09992f2584489431b23228f9452aa2869c8bdae612623d3f1151523a48093932d1307baf2364f54d42b247c8993320e9e846cd92266753f17920ea888f9d255c22ac0957484564ef083a42818899a229e51ca2a1a206314b911f1ee2ae90a1228a47c8a8ef33a40c838848cb44d250af2067a8b789ea7e5fcce8cb1b2584ad8364f72e6899252ce4cc33489a8e1435ccc71d2212ab8418d141c10e83a06226908ef4e571)
(br 79
(k 9 25 0x3024554f15932d2113740453d1f09e1acaf1074e49282155918a10eb394710d4950913d5cc454e9029a9e15eb79432f64e4a698f2e627226ab3a3e5c492808e6594359c2bd1f0af4dc4088f4fc21a65b2e3bca385d926898809392e22149093329a574839090b95ccf70c7083ab25c8a7266818ac97129a1745384f20e51c3589d1ee544928ab1022149c9b213959cba8b33524949989a9372bc9f88b2064544d4d91027a87b8c717640440431d134d49990714f40c29cb3a1a4944d4aa93d24a32cd68a7286584af93720647c83a721ee4e545085107315a11730f74d4f51153646d42052142551212404398b3ade1dc488931961fc19ca78c72bc425331ea2265d90316d2a226a32a0e20e31d7308098e5389b82bd134842bd512122129f9011395ccf70d12729e8ef115202434849b2ac8654c705b1512ed35302404908ef3a5bf1010b08c54842723e44c7a83d27e5d42055515d4f4212605211fc41cb90b92428a858cc994327a454af20e5ec8f947266298a88d917650c7488927a4554524a1555bc61d152e66745394713b31c3654520e4950d13f09d10a2049fa4228aae8409214342bc9fa0222641c808a514e6389ca3e27a44cb09ea202202868913654d1450a913f2bd1316b4546589fafe38e59c549971964ec479ab286a788a9931fc5bca7b0e2ec9986394e15e31d1f13b18e8388f915242458898c749431c8aa0220e4cd0d5c4544ef11f20e514a394d2ea1767a90140d9b)
(k 9 29 0x15d1571754ec998c29574dcb095b0f75546588094a908899b22b68f9071133445d50910922aa28528b9242818909393bc12126d15206264538a92c2204bc87128e514528579b228a848909a2868689ea15d09d214d0a42434635952f21c4da909068a72a28575215646c86c89314e40861485206a882ed854047485784988090a50d211de47c81881a765e46c9390e22442e4d15544849f8af14e24252a7a11b4849e9455d4584424d114f1de908ea2067aa9a2062452513d1dc3393310223c5c8baa7632c53d1b0af24c4ccb71572767ba421968384f4c736414e54a8a2126890314f22a50d0d1131d2778da889a2a9c8849131de9284e48493d4ec4e4af30246c498cc89d2360eeb0a422266589f91b2126c89114327a8089e925152838849a224a81860d133bc226a795d2f21c4688a70d6494a294320241d0d0043a4898a528a34481a3e18e28a9c99d2363bc5156121a2aa908d111540413aaa8ea1024352505299a74b4a16624c688578a7a766391f19618e6c890901109364838cb574404cd1452a481840d454e45148190d4547907bace53ca191f2ae27aa28b92c2534ae8d112146c55d0911540427652a0e07731c89a4a23e81853d214342e4ef61c2bc819eab881022725ca2a6647793756444cd10854044851b113434b08a69212945655d18521ad08a78a5202364899393349289292142418548515152574ce8cd2c242492aea22a22a90901212344751393d44dc6699910255c48559122364b0890a0e15141c8f8a915a4fc9289d40c8d90d0c8a2a1844096714a544484791630e24fc30973102245130d93349997923e18e8390d53c44c46c933442245c8810cb1049996727a1847b9792723f8ce9d229e23e9b857ac2808f54d40af53d1523e2748d90927233aba866a4a11f31d1313927e4f4b991f16622c659a30d6405671393bc49503063a4a484a79092e42e4f51a229e50d0d5c5ad)))))))
(br 88
(br 172
(br 129
(k 9 26 0x47c688ab2762e65449f93327660d4f0f510e58c3d420cab078a9e52aae2d654880932132488618689729c89f07715721c808bb0404bb31a5043c93f2762a557122a789f65c2b08719a10e5788e16721c4055764c47ca7afe3bc204a78a7aae3bcbf8a621a53853455a625048a9010bb1561582e9e259c1dd0d2b64b49e94f13ea383c8434b091f4047a8b90b8a7e3d44a9e2494a8aae3441dc224871565d83449faaeb18b091f4e421ca90b327c4fc30c7a89f14a4ccad93b1525049c9314f4ab94e262112539de1a54c4b094117605e27e4f4a790d25a5a9863340ea618a611c30c9d94e2240929897d2a6604f50cd4546888a972a391e08f51c54c7a9763642ec572be122b096714e0f54f4808914fc18aa78bb0d92545a9513c41b29e88313e4b4449572625592506190e8f8695472a418753c4a90e1b4548891a229c7a95e16a2a44f8bb2ae8699609527c5287a9562a658c4e4c348458ccd09f2642ec15429a7230c6c9720ab2ec8f0cd2a40aa5c8a511e24a6694118a32c911354d49696d3d49985d2c255c538d916323c5489a9225444d4cd2764e4244c30f526ab282bd351863d57505d9eac889083a9eabc89688b3144e4a506d12231486862a72484b93c507)
(br 123
(k 7 24 0x814844d95d24a4d44c50113b4dc968992bcb99651ea4b4988e91221352ac489532a426d430af344a38749762b45b84189f23c1529da7e898579892ae4b4b99512723149288328e244528ad41c2bc689151ea5c87a92d2cc20c1d5071666c86c8b93bc2cccd)
(k 9 31 0x4541ea40907115554a185a93e56c6593725a908e912d27e1646591f14a54854a260b94fc8f9070298cb19a55c3ba2a459b227e2668a8b50b53d4950f107713555cb59b214e9083b9524b455c8716e1529b9664c41ccd1045aaa5345a95125a1cc449410cd484548d143426a9ca424f85934661cb38a91369b88717269c4888344c1589ba9e50c26e9c92112230c8a88313761cb584f88b2e53f13d18721cf12f64cc53c90aae29c5b8908ab27207554cc31392e44d43d068986418a899a19a5485c92212227c459e21726ca0e27e26e44cb784a9964c49f34e13b27d072f629c41c6c883986574d395f14e4c4830909414fcb3a9e2aaa184ed635c4454b2aae2dd0d2bc0522ba26ca78294fc7885d186868b32a62045588f08729e2cca988126230c478a532c55d970788952bc910af29c484cd0af47c262a796e27e604a79312762944594304355d0771323995e09cb795323eab8579e22045688f022d0d2bccd1222cd3728e80826a9b965186505572c60af4d4a094f23e242ab9392ca3649293d41c54d8718723e8a88f880a6a5984d4b927c53cb3a5a14f3d45c878a0e99823d6316e89853d0729a27c5c95f16a4c49c95d2261029b85527a544b29255bc5bcab88f20e2ac2bc9688f13621ca7953226618a088b2fa47cb09ea4c44d4b92ca1ea6c88f96a6889b88f11655c0a50726254858d1351c15141d7b0838e2255571514d420e2a4448a512a15e1c4d90a53355728e1dc89a6e2ae1dd6f1375ac4dc5b04daae5b85ba5a07755c6c9712ba554a68a8a6251c1c5430c1916ba8631314b4ad8b313ea78968b92264781dd1311351ccb434bb09b9430ee4853f23e44cef)))
(br 154
(k 9 28 0xf11122064ccf153c56d3b0ba4897906ca064549faa21e20f140c912e45b89da6e50c6885790314f19954465a2a2949994328229c9f0869b2334365031962dc549760b955c13e2ae54ac66a4af97b14e3bd0d4c42a26c8c3a6210e5c843a765e42a4a716e4dc968d147c1032a45c87511259c9b8b717650d4f4847b855c999a918620c4c9e24b4a097b1ee50cbc8d141c17258c9691f27e4f5712c250cbc8b726e3dc99931171484f51030a720e5c9532824dc8f9152864c47b95a0f51332e44c8a7aca266a0a0e5747793f2864dc8684898626eb18f723e2e248481a2a13e484818992869d8504f52762e4d10f1172344b39372f24ec7a96125a2b47b9b20bb55d315fc15e838909ea20e9d95d23e33498aaa1862669d8f728641caa9792824c4e902c6a7b0e438b714e0a69b86248b29e47d572f608a95229a90a766653f1891fc32cbb28223e4dc5785d4a9435310af043a6281af229e29e3c986286102989ee1524c4e94042ae286788999a22dc808a7107206c184a9d2574af9634ec59c7489d1729f8d919a1fc5d8f72a64847788fa2a9c8ae84f9522e44c8cd12220c9c84388a8af2448682b1372944ecb91ea3353f15313a5d82a265a6e8f86c83685da6e30c5294f32c6693b1ea47d970bb156d382aca919a20c809395ac2bc9b8ae0ab0ba3a456a6e0dc7313f5ec08321d3f196a183f88723c26eb18b91661fc9c96e141122909511434c4748135434b47a8559433640ee4d8bb3444ec7aa7e25a4787a8d91764dcb30af2dcf70559ee77a2602a48f2ba15257922989431964f4b29731123440ee26d311b25e4b996511e1526587b9d24f4bb0cd2b4334ef17230c8190727e4b51b)
(br 184
(k 9 29 0x2ce9695711301dc9f1fce911e0f513e9e9572a24ec929e227699866a0220213e7895e2ae2bc968f51cc2da808d2295132863344e8ad29a4e4489252a23d45ac6c957116749ee166538599729f84b5132ec2ae6c9431762bc53d013023dca392525a186b1a3624a44d3120e5b9012aa4f4b395108d95ea194d28231e5e5331131029f889a5a226cc80914c51b27aa795d2a2534a092d1eec4844caf4545682bc7716e4c53911b1134e4c30c52365c8a71891722b49ca0e0b22a4cd0cb0af4044597522a50c5b93d0a953c4187515a4cc454b08f116a58c9995f2ae4c5394ec1767b9ea9084fd3d2a24945b90729a4e4968c326244d1f1390fa1d4348b72c25042748f9471ee2fa2086913f54c6c8bb09d53c5ba2a272968b50ab1768089d91e1322bcf52662722a4a795341c408838c346c1eeaaa622aa5c9a20f746c3653918a27e9293316a3c49091518647cef012a505073c46195f0feb189f22614d28250c4c8a793e578cd3022e5510cd1b2a38a3a6228e8d81d53125a664659551a213c5a88f14a5b48a8b72825d857a42236808ef43413a658a50ba8d94c4c29511864549293f1e24844c4a90a9405571012bc3d4528ab11e6689f97227c26429478957364689011152a42a52521a1529089f9722769685291f14f2a47a92d4c4870a90f510d454348ad0aa32c3c87521c21cd91722386189f9722cec096d2422a4ad9314e459ca79312fe15c5c93b2362ac599de1ea3349d9211b256cb596713f266ab85691f2ce7793115e1ea6594e16a1327a86189e9b2ba91518a1b25298505d94a5483e9a22f280861a725443d4629721321ea6c8a933414a6c93959d470d29e22643d56516a5b4b0957078a762ec3888f3024b5391390792bd212ea2a4364cd0f52e45947a9a21b2a889c89d8cd1727898a2722765c8f527a272bc9411522b52541d03)
(br 160
(k 9 30 0x30c9888080fa688ea2764f93224a838529015e498880a060d64195e131264f71a91e25d8ef1130e62ec478ad48432c789251de4549889291e4889083151323640c7b8b2a7680889922202aa85292a344a38434aa95e3dc839471a223c229761a208b2764f47794a81a6223644c4f8869769282bd9927655c5748699131a4849295527a584a788d0b095e3e8ef28ed4903454a901c4a92bc7b8b30f140ca38bb15a4c420c993343dc15e8394314e51cc3057a268a88f0f715541c488b32de9d87ba6e2946292d04fd3728e59d1316655c458c340477883a06115484cd0cd242789254e414a28e4eca92de3c53f3024c49988b2ae41c618ef3a42ec3988f13d2743095d09d454488815f4ba85929a27ca396d24a584b293d2f64cc2545b8995e432d530295fca187d26e2745993f22a204ae9e22b4224cd2627a89e9250b303aa6e6894727230c818814543d4bb1ee2ce186818a727626d071250ab4549b892a0e2069987308b2ec9d8f725a50c4d8af2441028194f294156818b327e8d8a995a0aba8e11c2b8732c22ec9991b14e818f726e5753113f15e8989f88995e4ec2950322a50c299071a25484c93b3bc44c8d89933444ca99073a4d9)
(k 9 32 0x3c52d4fc14a9d9132a246d812ba1d24ed15103334688c3030cd15449687f26646c348e919a2a49e90318a4c8344a193f14ea88e90bb2cc668a52e4294d90b091b28e969135e446cae8f72f258c9d9de2c63c4a395d27a50cbc8a927e9282de3dd154fcad98f3321fc5d87492516a0b94dcb68d11ee61cb18c51d23bca3a7e08cc18b315b2ed131135ec99855a0e0b930c8a8bb11e2a4cc8b19e260d0313d1ee4dc4789d94eae85c96126e6647b93d2263a4a509fa2a2bc9b8a526641c779032ae3dd53034a7e3c4838bb0732bccd4e426e928b0a0214a2e4929e224aaa8b0a2618a58599057aa22e4ad903266224348d92c2688809135e50d040c96a762061b2a7a6254c4e56512229e9f961089484af1d2176132c29b21e44088f14e5b45792d1a25950329e46c0d94c5752ca344b393f434b0921075404749860bb4c4ae8891224b41313645d92d27a4057520e4a89d9a22f2229612424e47493630a6043f89ca424042452d21a4c5131e208093f58ccc8ef112484952f2242a796d2c23c4365311d22a8b299a2e42cc8185d857b4a9089d121272614f10f1434404c2af2236434b9103364484c4aea24236447d5322620486a6227e7486c9033bca51210afa065bca9a724dc6651f2c2204ae8f72a23bc1128199a46ca193f0994344e5130cb96127a46ca1a62bc89c9131ee46c348b729e13e3c94717623cd12d412a1e29f9512bc779430cd37290890a7a15e9685c91b28e5b85e4f12d44c8e931453c899611392e48d87b8d1404bc89c9b22766683f9de25a4fca197929e4046587f186364ab9331164f4e91014355553412a574689211b22044e8bb40c9b8a6a7a3dc9f8b924a2b4aa889226454f5)))))
(br 82
(br 160
(br 128
(k 8 25 0x54cd925a2ccbd88f12632d1311630c5c44999a5fc2a663a6e18eb793b15953c18e89859b2a29e549750c764cab88b089a5a6293b1969f86393e3c41529b97119a0cb4fc7b9712f6244459565bc7895e0c7424a18cb2e255c44ca99ee5d93d0c70a699a9f89fa9e56c969832864f46193146c4fc2726c84e4f74b49e97d44c619572b24c49d92a18e32c19ab297926250cb694d2b619aa786690a154af1134b43356f0c7196308669021122a4f1057952424bb0cd0552bc638f11961a44cab210a3365488146d0d041a8e264264c33162bc9d8548419121c4488d90c614c428991570d22449689915e9893b13e24c479470632b4658cc8d92b261a9e19a358aba6a4e503)
(k 9 32 0x2443265692d1162a448aa659c31d5d27220c18e8d8ab102214ae97b0ae4dcbb11325a4dcef2661deb786b14f55c44c1fc63a7227266883102226a388b2de4cd3f13e13d58cc99570c1a8a6695d2660cd51c98a362d6b38568b33bc53d3524a2ce9f93913f1ac4ea060a2a7e5fc9895b2de54c998af26e5ccab9662364e49913f3d49d88913651c166898af31c4f9ee1ee206a28c341c44c152629611762b4a398e2665cc910419ee51c9988b26e9f851c5698e56448b3a3925844e8a3aca10eda8a9a8a408a78ae8a931ca99472de4cc9f0f71664cc4e8bb3d42fe2ec5b8a93dcab8ad266334ba94729e98811416e7bb22584c70c709f4e4a91760a26c84fcf72b64cd531ea132988b299a128898d613320e5d8b391351c27c6598a5c451c9943509011635236ab79768d95e4fc6395913e43462a9e1acae8f70ef2ba8993319a1575c43350d31a62ca78ab26684838ab615d126564969332de2ccba97653cf50a919a2ec2c8751063d4811134d4224ad2729086c93910255c4e88b18a4ec658b70b342456c3dd1316e4189995251c3647b93e26e55cb28c310651c8997607f4fc458bb2ae32d35121152839d21952ec668f528a314ba98d2fe22c2de5da3631c3347a9752ce9b866a7e3bc4ed3308192d262c49671863d4bca8e59420d5914719a564870c70ab2144d8932763d4358c315e40c991215c4334578bb18e206a385326e28e4c9b22b29c858c8931e244229352fe4ccb88992ea60ca99652424e4caab6584929712a65b4c697513a5944850d10e1a44c95e2722dcb295326a5c4632b236421ca928e204628c70955144353b18683821c908e223c2546927221441cd927c28a5d8b33a4f1))
(br 178
(k 9 26 0x43444c2a466883a7260c5d88306527c5e54529e2f2a68a70813a50925ab895927a2e241cd9089ae29a8c183394519a1524f94d25a18e9c8830c760c514999768493d0a3a1220c4f93920e6c883a6a2b25396d1353a456856a36b083a47121a264b68a72865349693d15a3649a8616443644fc585572b629c5c55d2664ec2051f11353c5854509f6450926e1329a8424d95645693d10946c27d0d2cc564ef0871de174b687927e47ca799121a4b44c8ad2f2185030a798e0cd11e4eca98ca9f8b326e29c29d1f0d953418e1525f44f81a8994327a5849b9530a740c44a7211326e1e45488b13657c4796d4e49d93d2eac1854935276ab87b95b30684844d3513f4244d5574342063296d16657c9b93f2c25e4ab9832123dd1b0875e56d584a9a266dc5d95b30227e9c82bcc7534b188696f4ec4e49f96613f44cb19814d4226548899762bc5588b166604b1aea16344ca6863adec189f8654f44f5030f751c8d8a79862ce8f8a74b43646689a9521669e9d28082869c8872ea604999b5382224c8a6a204228bb1525e453d7109ca3e8084fac215926a54c9fa7240ccd02728390e228311025154d066a06928e913546c20c152ac8a727c4e85497630c584cd2e24049294d434f1)
(br 154
(k 8 27 0x3644e453d7111e5e4b093d1ee808c493f44c585451132e43024a913434364f50f133a8391b0bf9b24f42a5012e298a9e3c4e88711023d49f8cd18e1244e9332b65e4ac898a360e4839130f20b2188b94841528993716161c5391f13a18e8194514f27e58c6396735a274f12662b283889a1a2062666c97121a44cb927c27c6687b97674899089939364c08c71e24cc5147aa0e226614578f52b24e4c09672422dc968f158c1ee98a364343dc98aae1034c51f13f1522dcbc8cb11664c7898121a55c9b90323e8088091b20e3d4898c09014853d54c55cb39611760c755ccc858cc71228186708198e3c93914e4f4b0a0248440cb91573a4bd8538c74fc3350d23623e8386c8e92b2434f10c73bcc3)
(br 172
(br 97
(k 7 25 0x4e53110a2d4489790b24c8bb1024b4a1848a7e41cae84c5033c43350d28a4944c43c8f12b62628f88128a59cb09431314e4968af27e14d4c5010c744c31d073641e4ef1071222bc4e50310355cc283a9ea3bd21032a261e4418b509f2ecb90af10321a7898a0f22cc4288118e19c4196120244c405391032ec96866a7e14e2c8ef4f4424e9)
(br 79
(k 9 25 0x121404999031211762bd091074b4484b9103364a28b796328647c6c9524c492880a7a17631d130c72622bc2ec9ca42364f713918e1e24c4b9107484808909ee13d4053f14d27a494b192d2ce0534849c972898538c74244dc578951763c48185a91e48b5a30e51cb39371ee778204cfa422ecb994d2ba196c29433a23bc839471ad4c49289fa8a86a0e5142ed470b9494b094329e4dcb38c727e1ac20e48a122127b840d211ee21ca90989b21285c8c7152898ca87504a2144588130a51484a1a21a18e5d8c0a723bc8191f18d644204d915a29c8912121a514a193f29a2249c8691724b4c50b31de4fc9ba7a13b4848f9471ee21a9f9752064f50166c2c26c97910941c8089693b2062b47a907484245131de2f28687b8d92a440c80a7a242628808c719623c4089c952514538911ea202568c52243c498972c486c9d227e15e9096f0af3dc5c42c8952664c49085327a5990d0bb4044785d9d251c1947494521a4b49c96d2e4568748f127a4847b92d2026283dd791394049693d2d440c8f9070e623c1948b31d53)
(k 9 29 0x669161dcaf17632d2128e4e45a8f50f24b4a28409b211e204a924a18e4053d2ba24227e9d94525a1e45a8f540c495b110126455cb78f72f647ca399927a988ef0812e453cc293f28e4e4868d90f2788e91216542b5370522cca393f0fa1e5011524e4ae840c9510244cd9078b5a638534d93d407892a8185d4c4c09711664fc569850b2584388915d43d5791030f55e5071010bb6546b5793223d46ca120813654503ca02302bc945434224488ad1724c44093b20609426e909672f64fc7894718143501272365891094944c4bc8892666fc418f726e584578ad0c726e2b428b3640489a7a3a44f46c90d3bc8d10d20262881846a623dc389611663a44e51315d4244083aa425d41374245d913484ce97312a2646c8f123e51c4c50330a3a57913915d4fca1a8a2f2b682cc9126223e89a4a0b0b1a84a5a1762b45796116644d3d0cd27226e909092ea47d010f11d27789294527e484b692d1216350d096b1a2e4449451393646550112a3c49892527a18e404b3a063023c480a3e1b240d071133bc4fd0d15c334a286393f2c28482ba424944e4b91d24f4c505790726644c86939484818485a532a434809574c4a289c90931431498b322064349fada1727783a8b71e29692516d22641c7793925a2bc7a9310e29e8e91a553)))
(k 9 27 0xa793b1564c49f90913f3a483831d013c52112d44c8f9450e919a2745a8909e2314812f2202335031031e23a4849320891e2908cb2063144e93728a2650d10320e5e48990d15e2624c84928a1e4952ba2625c8f513925a4f4d91453024e44353137e3c418e9ca4221a5e50112a19a2e4bc9391962bc9e8f510a5984848b2444c46389d2761e4578f116643490a0619a4e43b8931962bcbc87890122419c790850d24884492a272818204894f44f4d91eac4844cb316e7491a0873c4908d91d246c2b9de1212ec4dd010e607a5c9790c70c55c5391732cc4a84789d24424284aba18ea2844a7a28641c9e9393642ba84a620734fce91073c4179224af28a2e444d73266176c08cb4344b4ef1391394850327c2bc9f95723e31c2624e49b93327e59896a42272514ba8cd30a59c8393f23eab84f98e8488489525a8d89c9e213e77890a062ae24278a1a262484b387a8af16e899372be1b2639031e22128696d2ae16e8f97627217690865a262644844d94f4c47881952d2624f4bc93931c4e47893e3148190d405530a3a622629e9912ba50cb393f23e4b4b084c93927a157364ca88127228e3653d25a81a022628490d24227a838ef1213c451c80a260fe31cb90f13a4c3)))))
(br 154
(br 70
(br 128
(k 6 17 0x12a2c6548552ec4587921a29c4c93b16659895136434b08bb0a953c53d5724210eac84d814c951dc5995a27c2b48a94316e0f2909ee578418f72ae22c549a21a26189e95940c26c26cad16615e3e88b1a23dd3f)
(br 184
(k 8 26 0x3647ba76504e88f53325144a8568a08b71263d4658913448f8689762bcd495f1512e5131412ce41d3d0bb27e1b23c5631ee20ee893d0c22542c8750f246c8a9551222a4cd14f27e55c9ca4219a2821dc4f921126898cb12246ce91130a0a266c84e51331cba88b0f22743c50d2ae40c8d90712a16347c7a9611163bc9f9411e241cab89d23668831d673dc3448da7a53cf120e254b39912261643c84116e1843a8992723dc9e915152504cd0a92c25e42ca420b919a455132c22443f89319622ccc8f12ae1728391b3a5890a91a23647791f4c4ac83283ca0e5049884f0c22546686c9562ccb19150c73c4538365590b9484838cd40c31cad0872ce274d112119a4c4af0c720659c83a1a46cc3)
(k 9 32 0xc70c7544c8a2622c13744d514ec4e4af0f7065a2631c4796b14e4953f3524dd4109c9ee244408a713e32c61b021152bc63a42152ab86c8e953c9985655541c364d10f72725d94509f955344f518e4ec7a8b328a56cc093315234453979176274438aca4257c22657a2a3bd39056cc7152839132f2204e9077a2a544d926e53cb923616b4dcaba6213e05ca760ab3a51313a29cc0a724544894f28a2cd510ad2a430851539226688812628f86c9134342a2454555212e42b232d553644e43c9321324a89c93a5d43653d15a81866881aae5ec999411760bb334639612d650c48ab2116a289d2423bc9f8d93c427a4845595b2bc4a9b10674c4b28599ee1f42e4e90b91e21665d9213343a53b27247c4f478ab20ee32cd111b29e6184dc4a89d3c421d812665e4aa94f0952b232c9daa250498a1a3d41362d6639b259c5b93902acd927263a3e3bc20cd10af3dc4c4b31ea16e4c4bb0548672bd210c70fe9f88f0565212a468996047a3e638f716674a261872a457cb92763d42e4a727e55c27829cb915630c5987895e166488bb152668488ac9b232c548cd1e4568668d913e2b46192a1723c52140d631310f723e20e345392ec3f94f1de22c9f8a0aae23e8a9331390ea4a8b3a1a2728191b1795d427626e57a2a15e658610ea674448ab14f2aead89526240c4e8bc9ea3dc41cd11152ae41c818f529e2758923690877848933484cd0579724c8335151962541fd132364c4ce9d220e484a084d0a91768a9310c21d41968a92213e4c84a9034e422483b6a2622e50d10734448481975274748b1a367888682aea7a2aac9312b64cc4c4cd09f3bc4345655740c564668af26e59c4397947c32c4f9d22869c858ca913a21c868d12b63bc8fa2628227cf73657f)))
(br 64
(k 9 26 0x2dc951a2404302898a92644e8ad19629c34474a62206484f509d41c13229c818951266c8498b195229c3a46719640c3aac21512cab197f14e27454b120cd58c8313a50cd92ae46c8690719629c5490350425a7495a22690854cd955444d3b14f1767881f5134043dc808bfa0646d310d9172344f511444c4a89b36e6a49084d9d22264c8890e92dc13a8995a2ae47c659031162ed0114e236334b50f52065c93b0605131364549698e5149991b17623c6590310122c3e8f50792745a8b88bb2062d4cd1e2b28ae13f4042ed1f13a4542ec9b0a91967488b11f2e47889f92629cc38d90b517131d3b11520244d0d0871212e50305cb0e778b3a6625a16a9d94513a58c6c9313dc2826c9ea0e92e50727c33455d012622028f8911a2274454f10d12ec44c4fd1513a32cd908aa7ebf83f9de0e92ed070cd20e405550a2aaebd8bd93f23e554bf85d8fe5c847d010bb3644c8ef08f8994047327eb18b3a1a0a7a0229ca29321f45d92111e2421e49693f156264b919641c2d4f10d92742e59115a1b266a0646cc3)
(br 76
(br 97
(k 7 27 0x2ce22a9c84051525a59cbd9391152729f98e1b23089f8fe0c298822a9fab27884353f29c2c680953262274a28f155c44cef0bd8564c0ace639a22749ea0e11331cab9071221ac968931ea5c82d4c721a1e23f99a23e21c57915166544ab87931c3397f1222b2478f129a808639561b29f86387329cc889d11f2b43e87a972262779070ad335030a098e2e4899153a43451b)
(k 9 30 0x2b4b1818ecc98b1de50caaa2641c7ba722a26c8115392e2435450a893f28a9c8b55649e8ac89b8c74549c853d5915a2d4de9371396051304158c4fc639572c656cf727a8080ea6893f4e4f52362b28188095203ca02ac85791b27a114873c420ea8811531d514e44527a29c9b91b1633c4c894521a3d4455591526686c8a8ab246c3e94515258c789d21a20d653c9f89b8c7594aa89d0ab18e9fab23029b86128a2a427e9b9226c89fae615a778c99d223c5b854926899312ae4cc26e988f746c15620cd910e1d2498b71162448a99a28a788808ac9313450d033a2622ab58ef033a26a790d1632dc479571d23c49893313d46c7707b90127264ccca264352d066aae818598b72aa4e4f50f528a2b47490341d41113031d6321a50c8d8f73344b51328a6c8f50a093758caba6241c454b70f71412a483883151454d10a091544c8d8cd3222369893321a41c4cd5508d99a41c8a9d22dc81afe2d40ad4c5632aa5c87782ae6895e838c3a7e28627e6895f31c99889a2a40d391631ea1223bccd0b94c42c8571d24348d9e20330229b224c96b020faa09311228987b859a7e64c5a8ae55c8688b20680aa6173454ba93d1015644e431c4f0af26e3dc80a2a20c59a261fc3dc5593a22c5444e92229c40431c57a265a81e4d14344fc2bcc732e1fc4593d1ee4dc778a715aa0889a6221a202598579725ec8f8a72727888aa660e63c45ca0e20e3c4988b93d43c48a901262748568455590753c44a89d1561ccaf0af5147a97b14e202989331ee6c83c5152265542bd391d2404478a724a1a23c47d16a4c4a90d909e90e789410f141c6390140c9f))
(k 9 25 0x4f90321a254538b30fe22c3c9310c21644d88390d2364547b8c98aca6e5c4988bb16e61cbd90d08fab26389c9ee899a21a244c9ca422b244c4490d14e454489032629d82d42d53913655c538791412448a91b2bca99313c42664dcb89633447b89c9224fc4e51f27a29c599312067a8a093933434456823d5909f1e4de91544ca7971282334334f11363d565061113244a786727a2ccb18b50fe4c4869032021e4668a715a46cc30f119a44c27c7905722599057a262268f8f714e55c5b8ad3122668385597d1e29d90327405593e579a2594a08aea6230c3f9392424cc8d92d2060ad1125798e0790ce23c638ab15a2dc499a24a8ca93a2c64ccf55e41c444c8689b04e4549991b18e2acd119a1392024c5532e21866588da824b4639890cb274338a79592cc9508092a3344907119a5d49695931214433879282404530912361a24387926e20c808c71740e2898672242444a93e0c713616513066a2626e809792b65545daa627c44d1f26619a5588ab522269889d23618e8193b1ea568898cd2827b831c559713523444ea264cc274f72061266688b0cd2246190d236b29b212615925455c6192615c55c9f9591162dc5387d2424f499a826690120e15619a30cad47c1fc3ca5a1dc6593b0890f2185651e227ce9))))
(br 160
(br 70
(br 120
(k 7 25 0xc31226c89929e404a98bb27e20440cab334bc89b0c74545b8b30892625144a9524e46886897948459c9093a0cd24a4cc9ca063449f89d26e4845b9ea3a45e49e8a904e9ea908a292a3a44da0e09d202484af24a51c3593109930d0d)
(k 9 33 0x1a443a2644caf2e25bcad8ab26615e7b9572aa41c8da4214f2bc8d8f72ca599521529c8c70809526685793a26c6189e932494a28f513f0b73dc2cd130a9484274f52ba3343d48904c99a51c9c8ad1522ecc70bb1ac2cca98ad40421c5da1a848668f7352494ba97915a4f4ac94712a4353114f10230ca38639654fc9991b20e40455cb311b2729082a55527a6048996532a4c49995a24aa984289a166498cb3a416544ce93bc51c6a4a28f513aa793140c19a2a4c708919c21c63a060ce5d89d11b2065689fa261863584d8a713e4f49d9312363d4a286b2129b9070af2367b8569311024cc9e9013a4334ef13132cd91130d9226272569865147a89126646c458f704ea0e1ea4f8ad16626c55551236404868a8a265144e5652ec4c4898f52dc2dca9344484166578aa95a424b283124a51ca928a0e62125493a075424611134e43888490216615a899d213e3e8484ad26c2ca1d45798e274929151261f4ac94521a2545d98628a98820857a260c4ae8610e24344094526230ccb14f0a94fc849531868089084ca122ec8099a1327a88482bd3f2a4910c3107202578f540c3a4669de0264f72f64fd1331c848f510222c4e93123641c44d0127a40c3584c9863345c4549d20ce2acef09d262659b21452b44c4c712a3dc3688b2b21765b82c9661767a85d9121664e84a86d13d31c988912ca274ab0bb1224ec43952688020c72664ed551675945d8af21a26418e5755527227c3a4b315a2a4484bb0555d4578214a919a3a4908ad1950906919a8a889a4a1027a8898578a9176849221d29889b93b2625642799313630c5b8910d6264bd96f14e51cab88b23621c9e8cd4042ca8993b1eaa28598669d22448a9013dc244b29de15281846cc709d40c548569d21ac408bb0a71522eccd1133bc7b9b2136274544ad0c713a2c8899b222c8090d2361132cc9916e22444ca93445b))
(br 76
(br 104
(k 8 30 0x2a6594ac90d2da55444cad2b64c4ab88f10319c4dd8333e50cc89971862dcb78789372265942bc870c319c44cb3106b38b598929a594a192d0b340cbda7a0595934fc4fd4516353d132de55caa8a28af26e8a8bda7a06730d0311513cc70c322a186898931223d54710311544c6b1632064fc9b86b122454ef0910a189513e3d4872f667cc89452b240caf1de51c989162061552b24a89d30c5b8913061b25e4b2947122274ab9ea435071450b741d330a78d24c4bd84f1de244a396d46c1714e44f95e514479012b620c69c44cbe9ea5148095711e5994709b10e24cbf96f1ea2a4a288f2ae22cb70af26e838a2a6246cf7)
(k 9 29 0x62aca63869d3f1674dc7b95e244a99592de55c4591b09b98a2dc5149fa26534314b390e2b644c4096f236b28569535d42bd550b78aaa72638ea2363dc930a913f3dc8d90a152152438d61012a4c9a1a8486385d5952ce27c7b8b32bcac94d2544e426c568c72da494ba9454fc59d1320e4cd3b09d095226569862a69e8a2844cc52acab88f14e20c2a4ad16e18e598c31671674ec428a78feb78abb022ce4581152d10aa989313f4cc13e62a0e2024a89f88546ce90204458ea2769b88743412aaa58ca99750c7314539390da848a915a5149289527a4544899a1667a8434aa8f524a5d4ac96630ca38cd10921a639134c42cc63a0609fa262ac4592d0ce63815a4d96b4fc4893b2623d461ac60ceb78aa94f5c42a45997b1226043988b2d64ecb78f52a6b397f08a844d014fcc70b5a26598a78ce578a7020c45b4e33a8e29ea1819a63aa613d202454d594731d4f1014dd1b0cd0ce9988a857ace18e9d89fa8a3827a959262ab850c9c98e3d49b889a8a4ec669312ae5bca39ee16626e5793e1364ed0707b96607d5bc668408da2cc5398e1eac085990a8484a93f0561fc4487311653c21c7a93f2b456463966147334ab0cd1ac30d0740cd906c94f28e454b989327e5fc478b713e595130b72acb79371164cc2451b11b4c49d856a063146190d3bc30c6390328a2ac31c8195e3d430d470ea1ac5b8a399a3bc31c830ef26e5c43345ba8e8684389527c9c854a0e2ce2dc9d1453a4f1))
(k 8 27 0x1063a4329470a3a7a26c749566c90d262484a288916e0f72424fccc90d22a8993a0950bb36483b2a4948a89f28a4c4a39e2095364808ef13e41c789860ce538839033d4274254d90b246c9888b1ee2ccd103398612a6591b0ee26c2b84a93a44c8383394e3dc988598b21667785993e1a24780d66c9a24044e976124909220208244b31cc5b820b5629d5515521c9d0ca16e7a94504ecb32747a89f4fc869012ba848aaa8a5c4499532b2574d68cb2421ac9686519a848952622448088393f112544999452bab28909de176688f524a4548195a0cd3a43a53b13a32c26cf1186244c509d8e9242202639361b224417c5b93b2ca808b393f4b46544046d3dc4dd310cb4851318b09f88a638cb1762dc2cd5320e1ac44d0d242848818c718a4ec9088912155498891212514928d9334a9)))
(br 166
(br 76
(k 9 27 0x2aa3bc9f93919a44c5c8d90f10ab40c2725c89d1e210e489a225429c989b246878a5a2267488191318e4c5010d120215e26c5c94520e7884e87a9560d144d3f3021eab88a71132cc3588b28a10e5a90313f3c441ccd0753bc334d94e43c4e959428a51caaae24043589123660498a1225a604818f10e94f4808d12042bc3a4c72ae4cc358244f726e9889892d47c6048b13941c9e8969313644c49503e9131b231d3928a53c988833441a248a36226236989de1067884895512a15e68a0621280aa655c53a8e3453d29e8186c93d1e28389e8d921ca18344950915652d1035144d86c88093d47ca79532ccba88193a31427240cf1122668ab8951e23d4a28cd4c427e6394719a8984096a2e44c4e91571d22d47f0f11033649f8d11728d80e263ae2226a29812024c47aa121393c4749de6187b8b79631eea995f11347cc388b0c523e809472fe29c1ee8991f2cc1ee8482e53921230caa88128e5fc27268ae2404a2a26644ba8399d22029ea7e2e218e808f7058c675fc848b544c9eace1534c5431e212a3dc4e89b172514a794326e604a98811563145a93d1d242453a0e12a4c53301e283a7a21c599b22d45792d0c340462a061a27793e1632fe4f8638d151c126439e218e98955042aa2695010a710e6c91b26616a4050318a13e276809331024c4a38830d92ac3387f1161b28188710a2dc898b52550d)
(k 8 30 0x44889a2655c9d91f196434438c320e4e8c723640c55842a421a4449a20aa5b85d92a13a6c8a71212bcba86c89d14531caa84890a1134e45553154c44d3f1315d477842a1a10a27e489a10fa194b094359c44c688711a4424989021092144f93b272909720b92ec3f9331ee30c8f84f0b941c538af0ca1d44885da424c4365092ea3d481ab220648410a5ca1a46c435752627884a84a97644c328b30f53c4538b7139484838af4f42e4839391223c4658aa9b24f44a9d21d246c31d090b210a908950e91b28f8a185da7a515070b324459c9094528e24c7a93127e788899de0638ab3643a8894f4579211212ed0333447c8d93108926281829ccd4844f85b95e212b28819b243501))
(br 97
(k 8 23 0x2ce4248688f34e9f8d120247c59c5b53910a2aca79252864f4848ad41c59d9708696361c399012cc4fca70838ab11e244428c51729c9252622d48a90955c66947068a0e3656314e4a9431665e4928b390e2ce748b912d51c23d1329e2e234496a7e1a24fc6ca7a15355d011510814fd151134c4594a99153c44c49f94717242451d132aa34480a1a6389c8f10b9454498cd1221ccef03a95e2d48689518e1a2ab86507910e4f4a78f111f2bd0109527c928989252722d4b9080a728a8488872021d44f87f20e6c819b41d3d364238f521a254478ef0b21d45794e314494a393133503)
(br 79
(k 8 23 0x1395fc5c90326223cf12861673c50d09129c2d5470d93bc64ca7a6e11e9985aa26206838f703a9660e25aa1227e748a784589b4fc8490314e8084946c8e23bc288b91d24c43a51520241cad09c9814dc598d91e247c4188b28e07122d071132b444d011374cc5c9a211626c689520f725a4cc83a126289c92523e2043c89ca0e11641c569d2214628a71562d43a4a912d22a788a29514344ec748871520e28a87524a29c408d123e6c84e49f88111e8988321a455010b7a1a4b53106c8e66041c53925a4050914f40cc7)
(k 9 25 0x5ca724c57d18a2b659878a2a122548599d21e2ba89887a15e6c83144fc595f50902c95e15e5c89b16a254418b71de18e4dcb31742062c8a90b51522b6599223442d1031033c4bf8d12aa2a46caca1455f49291502caa2b29311ea5682ccd10d12b4164b5262314748ea18e364c99571162d4819094040b30ea3d46d4e411359cc727e6898d13f22abf84e4af1de53c628b519a172a8a061a24f4969451ea3348a95a20413c0e26c8f51ee8a8d10d12444f4cd16a102458f10f541c1a2489151b281aa615531c988f13a429e2e2514c72663d553125204245850593342448b10a848226639b23dc428b712255c7888b16a0a8a264e4c70c542431c4e4af1e253c45957345650c74c481a022b82e42b8af1b2a9a1a0a90788ea639b2494818f50c73a45c838a121b28686393d27240d01055cc73645a8b94c43145c8d921214e4889ea022e89693d2623d4d10d91a9334999450ee1c43c4d115a604aa8ef0f11d451c56a5a3d4628b51014543c4e924a42454aca34883aa28a98e3bcb912a434898750c72ac538b31222a47a8638a921a579090af21240c3448314e6c8c889c9a2aa88182f4c4b89072e43f8770d61cc9f8ef21a4cc8191314e2cc988a91223d41665c89521a5790910d1526cb360953645c85c9de3061943495727e4cc5c8913447a87f26256822a6c85692a2cc2092510a638369d218e78838a12172488489092a4364ef2621ea6890d0ab11e2bd0354c1b2578b74048d)))))))))))))⟩

theorem closed0 : ClosedState 0 238 (0x2060004080000000000000000000000000, 0x849a0ba208200000000000000000000000) := closedAll.1
theorem closed1 : ClosedState 0 238 (0x60004400000000000000000000000000, 0x24920ba000000000000000000000000000) := closedAll.2.1
theorem closed2 : ClosedState 0 238 (0x60004080000000000000000000000000, 0x24920ba400000000000000000000000000) := closedAll.2.2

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, false), (105, false), (123, false), (135, false), (93, false)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, false), (106, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, false), (106, false), (103, true)]) closed2 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1.result
