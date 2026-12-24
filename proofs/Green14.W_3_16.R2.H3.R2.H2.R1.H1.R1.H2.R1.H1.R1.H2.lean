import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificates for the central word (distance, word, colour) = (3, 1, false)
on 2 groups of fixed cells.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2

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
theorem closed0 : ClosedState 0 238 (0x60084000000000000000000000000000, 0x90038000000000000000000000000000) :=
(br 136
(br 122
(br 109
(br 133
(k 7 24 0x5694625c3f85a8b154c5b92b1aa0ad28d290b117c4789493e35c398d526a1ec468850ae19453955282334a329655c4ccaa93d2a68a949256244288993244f44a4479870be2344a87f50c2d49f0b54c4848a322a0a65b98e0c93544795325655c999661962b484891292224284c72562649d)
(br 138
(k 8 28 0x1329c8792aa1bc5396b0f62343a88311e55c408a315a19a554b116612e28cc30c34ac2569189716625632d175fc2c456abe1662c49f13f35c26416419d392fa2d44a84b14e2b42b8652c2668d71225789486b15523c2b98908f1512964e4aa8a74dcad0555f4ae8a882ca6e52ca096226e4882bd292ae618a89661361441d88713e30cad93f2d620c6594b16615e49aa66483f84782b69486b30ecf8ad0ad23c15a47aa619f1cc5506d15cda9892bc4888b949574c92422544e8ab10225c5a9122562c46596e25628cc7)
(k 9 38 0x5183a824cc95443e95e1a4ac89913d58c4f8b194e194558950af35c4894b15a0ae0af2625648f2c44a92b187534324d70a20cd29c991560be15626247961242244af24c26e668588950da18c8f2961844289111224835c2bcc923c7f0ce15e2bea994929a19c489310d2254458ab0890ce244508a335c325392c258c73091937324650af27d330ab0a313e5fcaa9624246491732c29c5892e19259831265939244848439422644f96a0a9a62998266554574dcae89716a5889b996156a88b356c2d44cccd2ae196568a121240845cb112e2d49598616f16a19caf89f0ea45cb09494f45593712226457d332741325794d2be5845593714635c5385699a5b81629789f1ae5244993926229c5997110e2aca313132c8b9aa14258c4989c8731862c63269f8c2849ada4d49e94d4e42decf9626d45b4a893f26a5246b2bc14e50a12648568c30caa5829cb1a961941ed2318413f15a23c3a8568895bcaf06252cc92142bc15cad22c2bcb31633545586b92f2925c42d9871665ccbd89f2a619c5692b11648c5896e27e4b84c8b10892dcb504792e1ec4297b2465bcb18af0ce14411e9c92b2644ad172c23543a8ad0b128c9b88b13e2249d0b78d729aa795b0fe6a49f94325659c2497d3921f42256f1991d4d284993564c4e4a12c22de5895e27253839a920e63094b05849329a5790a648b68d52c24849594911e2657312a2cc9888115625c4ea6614623c4388115620ca593915a19c1fc8912a10227d0922e04f27c9d12e65a5227230e1374e4a695106b61c2b9420bea58a5a2e4fc5aa520a14ac7f2124c4c7)))
(br 99
(br 100
(k 8 20 0x16726a1e88f8858eab885329a30460ca494d26a5751b13926ac88bb2822a29591b2ec578c329e4fc608958eb2e619cb78c32728a8b32160d6176618b347c2525794d16626c3a8a50d2284e48ba135224794f42569c9150b947c398831862945981fd3d2ec4f46921c4d48f92922a2e45699e31623c458db8a36b41fc5d8a519e4389c8f20ae4d831a9229228c60a6e1122925d88b2e658c598a4a2e13ca387914642d3515f1421764d46785921ca486d11e23e51abaa584f553061a2a52c5da561e4678a35d41164d42352b22e1bca48872ec3d8790ea2dc47822d1f22e5049b967186584a79432b4284af11528c0d25da3633ccd)
(br 96
(k 7 21 0x2249f0a213e3a84b844a7a59c7528e07ec0834ae225c9f29609ea98611661ad1f13d1461a49d095abe20c2243c8a32aa4dc9f9712b28f9aa0ea3182dc4b94d47d1b11f30c0b920d1f1862bc56a2e2de45c0e6216ae92b2e251c5a8b31869e89d47c27c9715e5585b82f95625c398af15a52c54c4ab060d2618a116615e2c8bc94928d15)
(br 92
(k 8 18 0x296a88e695f1534dcb708630cb18b3292b39090b34fd2914b51c4184e82dc59a72b389f2c651c665531864399b11258ca989f1062dd2b26e4d51f03695514a8faea0f217647c8726e54cb19750a620ca3a360892de4fc5089f1769483c99e8b89a9432964fc5295d2aa272274508390f64a45b4bb0892c6555352a68f95711f1769b82ed2927e8d894a5611f2563f94f29250c27cbb12b176214a593a0ba2984099ea8a420bb28442c6793620c578b733442c8f9292e2274a3)
(k 9 28 0xb51061372365db0619c5789f14a59c3a87b0e628e2d465149354568b38a34e49f9570bb50422415347c61a965d49892119a9581e4b49214ac6695d58c4a56f039a425d4b28a327a2424b8cd046cc82b5830db92e29ea58948d65d4ae8cd4ad5116912952c66961262a389b94b2c623c4ac398fe664b789f12945c8d8b4a8e334ae821ca98c316653d2b26e8f9316244c4b18d55a4b28a32c225c52cad09d5c43999913d5bd2908927c5d455a8e094a969593713e5c44ad471375bc26e948ad14651cbab5e3355106757451c2cc60d934ac5bd9914b4dc98b12278398145292425bc9d2360a4d895d5b4ab941013d3d2525fcb882ea4228ea5a3e50c2b51726223e4f861a7e23e54452d1b5b4ab9415e40fe9e89e8d60b2438a314b4d452ccd12b14f47c448b514a5042e93515e9089e8890d65049aa7e1069884f52951d3903aa724c4a095d12a6643485a8b31465043383495ab493f139262468b4a362a6a38a596f15628ca39670a32969ba5215f36e958832044e48d9472d261895a2e23e0b23994712a4a49f4542a613d1f14623e90943236112ae9312ae5049fa122ba0da4ad3d2c2534a0890b06242a984f2ae27a8b84f51f4d4988b7890a9e1fc2a93150c4f49a94126255c4e92a23ea38254a393158ca1a6e2a618c57c7326e11a368b311f30d4b08b1470ab57c9ba72154cd1612f24f4a595d29a614cc8952e24c5750b1a4227a13ca39392ba8f93142423e468ab286574a3090943296b19652ee4c46186b1373345c53d18528c3789b46cbb09527a27a949531572cc57c36a962f25a58b1672ba4fca09472de4c50908f9566684393113f58ca342ca1))))
(br 139
(br 138
(k 8 25 0x6186593a1b42925791e27e3b8909662421cc8b14f25c4f48109eade555570cb13a5a4ac9761e64fd4b2b611e2a6618cf1768f89f89508913a5a5215f455c5795b1322927595616a2c4578ad14232c758892d25b4b38d7176325290d727a33c65949122505611555dcaea7e5f4c498132a2ecad96b2da594b08cd30659cb49492c655caf861a968d85244f4c11422446495e5fcb49650b35543b88123e27c5249d29e52c3257d1494a52b04c98912232cad8ad3825bcd4961192a096d2ca12a1632bd6f1961825d88752414cb119f48c242b1aaa1629496716312a684cc97d1165dc3197b3025a4659612ce324ad93f2468d89f91b4f419e4989b2422545ac6791b58d4b049a361292ed632965bc67ccb60d37)
(k 9 35 0x7f5fd35306564a78a7a6e0bd8eb354a793516a58455aba46c12a5885748b11224c3286d2d650cad95f11b29cc913e53caf0894bc46ca988da5656c6a8b310a35c3687712a27c7907555d0d746cb8999304618ab10a25c5a8cd2921e56f046cc91e6254b125e5245aa7e1e64fc919534dc574abab22924dc55cae96256445875af62945253f10a3348108908f0af2c429c77166354c916a254409420af46c0af29c7989f15625c9198255d6f16a22c4286b99a4c8a789aa6e192a492b2f2a5a7a0a729223c428ab142798bb05e45d304c688f13714e3a89b0972bc3d86d10e27c4688109f52489166162618608ab35c528b519a5c5210990953044f93f2aa58cb094126a182908b12d22445c93a135286284a48a715a236618c907f57cac97617c478b313e2045c92f0971e452d871324fcc3326594b095f25656ca686b10e0f4b387f06b2c49f92f1262b44c89710a1e49b94911222c4fc5d92f3245c84b9665784794f25e4fcd086d0a12b4af9490b12644fca71562e4264af13e1dc4588927412a2845c9211ae618bb1211764bcb114e2244589f2d42ec13c9d1562d44b9969485593f079274a485793227e6689096f55ca58a492125c2cc4ea6a26a33464d37242458978b115a2743d9672424d4b6a521321324fa7a13e2b49494b0b220c3689d16613e4fc668ad2bcb915713e5744799225225250ca0a421629a8cd12956450d370cd5244dcc90b32e4bb33c2d427e458c313f25c9b9822b44f8d50b533c30c5a8cf4a44dccd15627a3249489493d4845c9761aa4f52b16916b2f690a6a186978a592b12b30c9f97f29a23cac95525e4d430d2119a29a4f4ab3ad1f))
(br 89
(k 9 29 0xab057ac632d1531a56c9f93d10a2bc5a94d4c4619711e65555316e266678b1a5209ea523ac478a32662dc559494bc65a7227e54d611531392aca593f14625c5b8c32fa55494a4219e4bd3505a8ae95e6788729624c75897162272618a32e40b12e52f094a66574ab96327e5549e95e27a608a9a2a584c913325258c28c999622a6c084ea722144e44688712a2c49713122c679aa27e304a982b464a2a5f41cd592da594ba89111524299890abaa78a792128c4f44e909172aa89faf65342644ea8227e9789f890a9eab8a78af10e534498a991628d810648a14fd3926256d230b91730ce15cd498d2964e49e8a313a13a4a4cb4cc43867aae324324919aa19e9a97614b4a4585311494cc4ccc912e252324aa9aa16a304a688f172274c08bb2b64c52342c25c21c5c946254a584b93530c4889a99e12a28c8b16e1aa5d825cc348433c4885ca662ecb5020cc91329f9822c63acab0469164a46a8b926a11e2753316a3cc9f8b725e30d5347c26419947cc32e43055319222a5784bc24ceb30c3253f14e59c0eb30d4b47c3a84e962186b195f4a42dc8b0b942c24c588c92521825ca660b13245c89d2ec14c4a83d0c2204254998972d24c44598221425ca12721d63c83c972102b882c4c10b72752f0c921cd51a72ae5fc4988516e254b493925230c4592f2ad2b)
(br 144
(br 69
(k 8 31 0x1290b12ec7593f23659c4b85dab22acb104a1343087536a2dcd097926a634b892b2a24f4cd272272164a10b12bc4fc49014849284d70b552415650a1214f33e19c4b99661cbb9672364ac9f87b2ae47c3a8af1562dc890a108732ca50911622ec4b8a8a364f4244f32e24e43cd332741625a8f21622fe0ea57a6e1769589d1265dc2669b91e53c2044ccab85d95e23d9b0af2c4bc9690d2a6e5555913324c75aa614f2c54b0999562dc3c98712e3aca794b14e60d1f0f313a32d3f11f5c454c589771262e24ac99a3e23e9f93746c4fca798927a54c84a466085045594b23e4ccae95503b584478912c4428750b12042886712615e3c93912e4f4a48449234244cc244ab13647ca50bb1624e42893a1564f44d88515e25484949334cf)
(br 64
(k 9 33 0x2b9490f329226a4ac4b9862e447ccd46c8a85c4a4a565049a94f14a224669092b22e53f079a361d4ab9490c14549e885136aa84b99e09d33c589152441fc9f137296294558b70be30cb894f1063342451b32c23e6083525399127a47cc12c233c9f8a530e0b93059903055929c668ab5245f52913a1592c4a489f0c12ac5289132c2ce67aee1562e51b1427994f4cc2e43a8952121643e8432ae46c1e85b0ce998b13043094b0c132c9f8b718613e4788d13618695832c7320c27c29c559821848a86729623c5b8b90b533c4d9122842a2275330c2454c489b1624884890a2361fc848cb16e26ccd58c0bea125a99e27c8a91b2a620c4d8751261494cc8d9822945b9ae0892c4528d72e23cc3a91523e11f1cc1ccb10895dc224b701b9124f844a9e2fac88290fa244b88b182316427cd7055a9252cac93323e8a982584224a111f334292608f20fe47c4f93f2e4196b1a521ae47c979865182129e8c328650494ac62dc4a49ea5627ebf88f9224d4564cd12332c27c55a6616e4a4d70b1454eb)
(br 80
(k 7 25 0x8f5e4790ab23e1b48a91225c9f09215c168513049a8b72362d45889d13528261846cbb35c4286089f58cd495712e30ca5a7a614be891aba182c697f2d21952ec5a89d05a5f42eaa212a3b88742425652c6b8bb1464cc9b852d954f41e88f9330f628d350ca9864d4510931d42ac5d13e4a83ccbe98652c169330ba4b8851374552905d91a668af8692e4b0939)
(k 9 31 0x7512e28c4d8af0e223c4688715630c9484f4448971760cc4d93530c714a4bf93704b8c66086195623c1649d0551a421c558552d26644789d13d4a499b522522bc609332ba7985d9371d44889484b98230cb492f12947c2243d0ab24429c751236a423660afebc96211b26e5e4bb11e50c9f89ba2a4bc60d330521841d4890f332c1c86911a21c559295242523362bc274f31892bab18921bc52d3f09d1841e855122588930ce6782bccf2940c33529491519e244a79624cc4a5791294f4ba95d0ce1445f5491825a89b88f8b38cfa6e7987995627ed488f12f20c5454f2c4a48670831a5590f31e42be2fe3a976544468871564a45a8c3424565710af9761e44b8a52e221c57c8f0bb22a21d3727e1335442e53f29207329c8f8bb17b2de3593f044956578b7b6a9b94f0af1330952ec730998ba4fcb91435f42e432a56274478999961511d4ac9411371894f45c8ba1725647594155429d491512a63acb99495f44cd431a54acab032af25a4288452b2424a497d172aeabe15e4543983f84f29c2884b9962de7583a915246aeace27ab89820be9624ea521562d4244244af23e4fc418a709f9725a86519f1b42e4790830bec385a8912545d0731a4288578ea2142bca509123c2c45a8bb27426e4ccb919623d0933c2ec2bd370fa2145a90912e47c9c93511a294948659625b93e12a2ae1934cc12aa4a2a9b95d2a622a3b89b9765c4978c312e2e28d982584224cf09f2940892d4910e25a4ac9391d628c4993d0da1dc2e8752ac949ae11f4243d9152fa4cc148c310e33c9a8612b22ac468710d20752dc618872fa4cc559350c22343886946ccd))))
(br 151
(k 5 21 0x1862c44387914a182538ab4ac224b515e5e44f4990ce2566689495a25224cb79ae28c998cf13524484959)
(br 81
(k 6 23 0x948c12bc454cb3022944b8852ba1926a93904495e9495111e0b132cad0af2d44a4b915627a5d8b70b91563251f27c30d4b0b71768d8588d526a52c8d8a1132304558b519a47c8b)
(br 149
(k 9 29 0x182264a789b2a62dc24c5fc1d4af4dc9f82c8710f225c508691222d51b14f2643243487f12e4c4b493947c47cab3344fc9d13e459291aa9f91f28e59cab8eb06329c4d8670c127c17624cc923422c9908b17652866cc912427e6488312e19c8f8ae1763b89b8cd2dc2ecd505b98229c9c8af2742bc9f8bb2962752908b1422ec2e96a14913e1acc119a55a7a05a4a43041ad292bc4a49f15a13e3a88fb0612e2489d17513e6a88d89493e3b85d92957c262b49293cc2742b8bf9aa50c3b8c61164c8a693530a57c4c8d52525384d49f22a2644b8cd2ac1160f466a9e47c2ba2b95e2d4248ae8d5304af86a93a5b9620532ae19a8d86713e4587b0ca26c538b528620c334730cd1dc558971122367589d1433548711506a99227c5ba7a50c488ad132052a7a264a79161164995f1aa998ab0ee54c2dd290cd2d427c8709f42c334bb35c27a27e4f9823ac4d8a514213e224b515a52c4385a9624a4811860b993247c46ca715a684cd26625ca889b8b7614ae93d0ba8a97d36a0e6d08999ae5441443a8f251c5744c93e5a42651f12e6084f49a9430a259d1b1264fca783f8d6236a38a4aa26184fca742c47c5a9562d2454304c329626c5b85726a544ae88115625c27cb52c40a2609351424e8911490a3a924e9b9151664668911625d80ea574c110258c468b9a9630c558a552458b1212626426eb49625041d53d3045394d0ea574c494f17625d490750dc4285111a21c4d89f0ae0c29828d9022b4528a5922274559352242d22962965f5890d6588850a2296409710b15b4a48b8a7a2964c9861423c8c294b454998894a44f42a228225cc1252c493530a1b4188610c124414d75352214892ae4cc3049f0d20948a757c4594b12953cb15a43046f0ba922644d08812524f5490eb2843c93f3549509d1912ecb9)
(k 8 31 0x8d8c317223625caf2ae5742ce8d91f322759390af0454732bc2bd3710e2144b9612724d4a89472164a44e8948b50b51265044492a2945685515a798932d6214338a52722245793a4245c84a9224d415e588ad1229899e13d48ca992915a35c4f465324274d503f29c12e608b109653c199510be21c1e88b09d454338c91aa294ae93932c2ba21d23272504a889d26a554988853ac14c498671321b444885122162418a10d60ce458ad0fe3240fcc147c9f0ad30d3f09f11b2624a4b12ecc18448b49292c54b0948b922a244ba8ab16e3249c894a7a4f9572362eca5a921565a4cd)))))))))
(br 117
(br 143
(br 99
(k 8 24 0x4ac5bc59a7e58ca78b90c351c14d16351ca10654fc4fc3f93222495172ba92906b033192598598f25ac2fe9588f2d66195106b4e4252958555244e88912b4fca3a9618612a44a6a13f52c3b94d28e4a4ba93530a5ec8d94f18c0694e49f94d59c9888f1722ed230b52549597660c3d89716d5cc6187f0a11124385593a23c3589ca626041fc448950ea204ad1550952b4b994f0e62d45da1216a424790c310e2acaf873294274989090a12ec9f96607f2842848f1166045a8ab16660a7a17522a30ca127e1665287915513953cb913f2240ca5c93e0b5a7a60c3b8a52364e4a12ac25420c7516660a420872465a8d51724845293127a27e27c730b930c20c4493d2422946a90216a0fe4a87929660844a2a04f2245c97620259ab20c31fc9893d30653c4185d8aa2e43285da2a2d42ac750b91164fc55ae6172359350529862ec4593527e1ac8d8b9324cd)
(k 9 32 0xac4a43329f93922a5240953053f2729493e658990ca25c4a4c3028cc14fc9795b2665586a8a60ab3047706593e568588d527a8d84889f1165bcac9091824e4508991aa5a804ba6a559126a94f2e427a6a99214924c07e6093e5544c8bf96222c4884894932427a499960ea244998b12fe4bd670b923c8a83ba0209f4a4998609aa2c44c8b92745585cd3f13a52ca793d30ccb8294b114f1625c8c09394a48aa6a2b4b31630cb0b90892c4979aa30c29a6a2b45253d2b214f4bc9ea5252cb7976166608d52fa5d4b395f3162149c88914a166294bb4bc2d57f27e2b48d8a711b2443047f0ad10a46c488991aa2249f8a72742748d8ad2722244c87925c2943f0bb27c2522cc4f5a93049c889132294be89115a46c6705708d25cd393514a2444281f986067354618972ec1d8890fe1ac5391b2e42b46091b14a1826a9391723d8248b90ae29603e5d9aa46c4e9920b146c649169585a814e4c86f11e6251b19628cac87f1764a99a0b14f4b98652665f43b9591560ee978670a71766697f13d5542748b091176608609551d414e8da564e429c6581d4772e64d49593a4f82ad6f3266048a88512e2945d88b12252ca797d2b21629a860a664bc959392242ec42865186304c90c12aa5c85c96613d32c8496d2de564a889715630c508c12921469f92f2961769586190a194654750950ee1d464841292224328852744fcb94a52106195a1864893f061956b1855a6a1569c84fd6f32c52d2b0ab1964f8b199219230cbb13913d275230c3156564aa93f15a48c429390814d4b90930c95f48b09713a324659661621825d88b18632ab18b196a3026f4d294d2fa4f4ca88b13e1a4b6a561629c8304c31165b49909d2140d66186096a5c8ad9732569a89a8bb325290b10a12cc648b913d304278438ee1ac2cc2e4971823c83ba5e0b352c5897627a4fd230bb1493049535517))
(br 139
(br 138
(k 8 28 0x4f45c4c09662b4588bd8b15554f0aa334b39922ac4084fab214f5549115929e6ad3914f5a4b28b9a520b353c23cc91ae2d46a92958c5b43254f2d24a55d17111a2044e864aaa5744a93d0f65acb3959122614538b515aaf8a7ac225227a574b19052ce5a4baa9e24453d4114f4e4558cd1aa564538b552458c949392b22c6488ad2aa5d54b0949863349914f55c4f51b0c91662d46189519a574aa91b1574f415caf1a9296334a7817a7a15e9c88932a2aec098e3060cea587b4a52b2b624229e348791954a43e96930a4e4bc85899a2f248832cb12d2b084895f29e354b089f33231c94881176a4890890992334409412ce1ac3f8a7236c08818b34f535)
(k 9 26 0x16d4bc5c90312f55ca9963135296102448cb29a9688195d1790d2969632da3a896ab21aa648b199a2925085d9864bc918508754842f96723622cc912a2d43241424e8af2ec6ba9213a324459261af6647109d242608484bb60409d524c092d2ecc69020c1224a58508bb4ac2294d26a4b4908711542ba918bb1965cc818b32da18261890af22563059905d604a70c715a35c5e4c11e44bc909352466683ca7216a2ec9c8b313a2bc2c82d97925654cc10f25b44e4c319a1872b61fc8b0c23049c94b2de334618bb13a2d64f9925885d8569552c49cab29e89913f2b62724ac908b313aa79632a6182a589a8f607b4d43904acb12ba2a9816644d458cd72564e44c94e0bb4f46094b13a26c4c9532d2c185d8c29829784f52129258cb491b25ab6828463b2a1ec0c9bd05a5b4208c92924bc4c8c10aa3a85c89d1941769e9390fa1a4c08b90c34bc4c89d2c258ca590a32646c9693f2b65fc419391765b42853d0752726585c8ca176608598bb03d2152f0c135d650c707912a4bcb89951262ec27c5530458ab212f4ac1a53d27e58cac96f2b62ac4f863976256538609ae1766585d9625a86592f0fe1e45593f2922141623e96a0926485098e18e3485892f12a604c109f1425c857d3d12f53c9f8be2a653c4f53f2922548b35529))
(br 141
(k 8 23 0x11513f2445784a88d6050527a1e46193f0a724415e4aa920be66824cc11862bc4b93226c694b186f10e2dcd50b727a4fc4d89d0e651c669922a618cd717295843829cc310626c6a8cb2b64a8d7156274518ee1474a4579551324fc8495b12226c518ab1ae4cc66866a922252f0cb23cb783042bcc9292998958c94f457c5bd3f5544f4770a1ac64f495a5228219aa4a5e13f29c978c935d210afa561054ad4926250c4d5211574f46693f31c55457c9fa8e56c338a30ee25c57cb70751fc2c4c313a5a41e4cb11e35c988c72922bd0d)
(br 129
(br 153
(k 8 23 0x568890fe27c13aa38b113e404b083f95a5586088291214e27c96867564bb08922a4d44294914a22c590f21565984c90524253c978512be2c424c6312b2cc9a8609762145297225c9c86089d25cac8952be13a4e4672ecb793f0b927c5bd430fe1ec4588f0b12d42c43aa5a0bb4bc9e9392ac53d230bb454d509d182194318509aa2b44583f132648b78b909d0d62c41f94d324558648ab27c2c4b52c222c4a95e15f2a64fc4588d1aa608539761325c8ad0a733453c5c95e324d7)
(br 173
(k 4 12 0x2e482a7e25c6a88f1665443553d176324af915)
(k 9 35 0x51ca690530c6a89f14728c5585ca8625e6696f0c348cdda5e524908d72d66bc5247715a4349197309790551cc197310e9596129a4d454d8b3025dc4bc204b928e20cb49591926d418d710ee9790d2425855107528e54d2d12d326639a729aa78a1844ad660c9190d2c24acb98fe2e2564a794919a2c44a8a38a7a56594589b72b2c181d54f4844f9a708925a55895a0a192a68aeaee48d7f147246b182296367c16b35461a5e54ca38b690e434d394d26a27cc88c720a67c909234e44bc5595e02046a9721925787f4bcbb9812b2414a694118e29ea389f2e6a89612862ac909632a6af851cb91832e2414ac92326a6a94d15669ca98c721a35cb097f15957ca1aae0c5a92a88a8a9e4344f9632be584a69435bcbb0b90b53341fd0d1561626089c8ea1566385d93e35c45a622e61869894f0d54ad3f04c8b1262618ab06d1565c87b14750c9a8a3a5a1725a8959ae2cc4b4c113f1822f8588c11bc262b798b2fa434b09351664f92107f2de5d8af11e5385d82da5da5e2ac9092d2462340d26a8ab24c5795330223c4acb1304529310f2584538525612de2b4a9986176354d71212566689692f1621562ecd518619c6bab21764843c92b31c1764b4919aa2ac63a729e84ac2749907e34e648b153c282a7ad628c3f89596151c564649aa0f6a589586498e274d38731aa29e9c9210af59c525772aa564b5afe0fe176638af1aeaf8a492332e57d570c918eb789eaa609953c8f1568a823d2f12f4c49a91527252c2652b0e654c9694710243453c55d3114f296a49632ba25ea08aca7a11e9c9150994b45c440a8e25a8684f56f21aa68b8a6a0954344c8a495e9598605690261ac225e304b307514f4f4a986b2e257c20d67095ace43895aae15e1ac9e96f2925554312332457cc194752c2725286b5640ea4486310e23ca69314d4c71491864e46395d22a558b293d25a54c9193929e4d44090d2565853f0b535d01)))
(br 145
(k 9 30 0x8505891e275210a74ac9c8731332e42663a9aa12a61832d85132404648650ea2e46a8354c1186324588b90c14853f13d10a21c6485c9622dc619715944fcb504f996a9890b06948252648a9a821cc95a4230c538ad16a264408d52728a828495a52196848c913620cba8a317214aac9871aa115484b109560c4ad8f2ec1aa2e45d9294ac9e96f2b228c65a8e1163244c8ac92a66915324a997125a4c4a18c328e2b45a93f14a3049c8408c61743c84a83c9928089f8a222a4fc9917214f2dc57895a7e454988991729481d45289d4842529e92a5d82645d89492a8084fc89574908949724555914f05f2ec5c99a13e4fc8731c25a4c4ae92a454ac8a7172354a98b111e51c9986aa7eab82de4c85a9622744098930c18cbb0a392b0ea5889d14229ec1a5211e0b74a4d52e427e949961963c84a4ae89d1424a8bb31c5745898121c5d42ec854845e4ac8811222e45894155c2ec3a8a896266a1a099a424c49e8d52552f)
(br 149
(br 99
(k 7 20 0x50c286c195316657880aae2ec9483244c90606b50c5284b21c16e21c528fe17c4c87b37e298419161423982f97313a59abe2aebb86f0594c32960baa98a99120fc5a97b5fcab94351c174bb12e2145c8a51829082088aa0a2b96718352c4144f1a70aa1bc6092a1122ec94a02242404a58f217530c82a8e22a30c3d88b14a2544c99aa786bd5308b0a1112578b3182af84187f2ecbb9470de9e8af81ad011cc54cbb27c366198c32963353f)
(br 134
(k 6 17 0x2f9aa61a522ec4f94d1325885dae22fe3f8a88f21165a45c93933427e6190e27e57cb313f28e59c4f8890c32a258891254578669ae13210eb493940453c5295f17635d21)
(br 102
(k 5 11 0x305491324093f1620b753c4d85f27e458651924e45c8a7)
(br 106
(k 8 23 0x24c1623045c8a113619c932c611230458a662a2a18338e6112b393e20c3b84fa7a21c978a585c92e20c46aa258d8d26255cb38a50afb1a99869c9c8429e857d8d454304c90c12ce15c528b52a24f4438bb1294bc070a796222c9896325a5dcab8a5266454ce89f10a378d390527427aab93125a15cbd91513a4ccbb96313359dc105b88b57c5257f0de64cab98712e52c3cae65981cc4e8851762dc2789127ca18972ae1a44394e0428ce2c4b30c155c648530c150c9789b4fc116829631121c48a89b14a25c648b510e2ec979ae2521762664e8af94e4b4a898229421c91091136414c888b1262144b93d2d24a4ca8b714a448575290b996eb48a716621c9e8a52a2244b10934fc95)
(k 9 27 0x4145785d8c794e224418912ca5d4aa8234bb16e154b910507a3285cace4fc2c4af27c50c338b729e2c4ab86127e4e92f1290b527c4987d12214e4c8398af9765c81e4735d422c650b72964e9552cc5744ccb494129a3325ca0a55521024ca74a412c539012dc16e2352919414e5ec4f87728e53cda94d34a949752ec1249d07d2bc2c8319122961cc5387d2645249125410227424c9083d92a0de1e8852860f6418b68ae29680a522a6a3a9e04a93aa79050e6484a187b63cb395710e2a6126255292ce252a884ab2a2445295709d1a44a4588a51224d49e8f210553ca09672a65d4aa89114a525214bc17658ca1a524f4489672a65784bc1792615c538af0d651c3f83b264296949472ba9f829e599421ec5b94314a2b42b4b12ae59c809470feb0857a7204ea0a194608854a45a8910d61fc5d9470c65c9860b32ec1665d85ca422652907915c399670654bc13e5c92215e618948ee2526082da8aa424f43489114a26c2c54727e5d4b395722c09a1dc5d8d61e45894310e4fcab92f1862865793a6485b94f4a43d8870de2141889b13e29c4492a2b4ba92d0f212a5a93f15e4e43288b0733021265d98215c4a4991213244fc24c5b93e5545a8852e4d7)))))
(k 9 29 0x2a25d8648252648a98a33545a88512ea7864a6a5d85d5532c45596705d95526a6a9362a64e8275292926184d929272214ac8a5484b30b31923285d9120d74a4a095913a30cb39535bc166a79430a652c5a9954a4ab89b26227454cd52de56c6197659c668a8aaa162524a193119a9a92a1665684e4669ab0d65bcb39552861fd851362244aa7e1861869a9430ca224a785d9ae4fcb78569828088085d8d52121e4d196716e25c428c315a4e41cc4a442976649550854fc9a966334a196f4f4326a785d93d4bcbb9570948772ecb08b731a0913052f5244f56314f2c4538ab8ae99610aa192f4fc29632c529662244c9612b42924c4b09772ba55c9f9668096706a8ad2e24044fccb2cd2d0b115a2944897527a524b393f12935425d2f4d42cc176979650d62c45088b0fe29c5c49aa52244449aa1dc5796f2ce9c820cb30405531625988915a1443f9965bc578994542ac355352524bc4c8b90f26b84a53519f22cb78af27e16224c4c9093166a4809672929780a26a89f10a4fc849669e8588aa2b43599209d12a9e87331629cb99611765f43b8658488428bb274399712725f55f15e4f9591092041124eb1e17632d291710cb23c17632c951921168aa520e62ed6f0c1194428479220aa0aa6093a16613c4291527216e58a0a212122b89022722449712922a2eca189712a4144e95ea785d4bb12629c5798d27213e64a9220a5584e8a78bb27ca488514a5c853c5c96f2ce2c4a198225c55889272978424bb192126608b90648971762854f4a422c7f0a145427d4314329c2e56735c3046485899622c59a7e9082c4214b91761d460a4216e9c8ad0f2264649313353309990532a5ccb194d2be4e46488b4d48a89aa5228c27d43172584bf96f51c868c7)))))))
(br 132
(br 119
(br 141
(k 8 21 0x2aa55891064a7a4e8852960a34dc909432ec4854113d25425c608a52b6244890a6a7a5245c95f0ca214529512b65385689e98e244b50aa2d53d2c25c44895b10a194438b914a26d310bb4bc32a4a89e94d2d44c9551721fc4688727e4c4649ae15e2ec8f926112584af8990ca2945a8c72e625e9e9570c929c2ed530bb24ca59415d44fc35c9e94b4bc2ed412c2554a89435942ca4a8812be54cc113a52c558931944d8ad10a2ca5b84a97612a2a8574c113a28435cad2c23a88f98e4c52913114b176aa9510ca214504ad14a0e62444395147c4dcc904ab0a948a6929081554b925e0ea4f44292f282294b195559454c5d9432ce1d443965326638979410ea4f4438c72c2594a88d72aa26464aea6c83253d05aa6e5345395728290897b261e4568488528978825d8529922b49302ac632ec5384d90a5744bd732962b43c8d712ec18908d615a2245c88f2ba52c4d9a31b21ec8715f31ccf)
(k 9 26 0x2962b529106296a78870ea12930ca70b9224498adb4e1869e82ed4b36456cab12e36c1dca793d1066b8a599215b2521fc4b9762ac3a8832ce6785c94f26250c9e8338a1ada1943d8a70fe4c52934e59c730ad94f14668d5124250453d65033a96948a7165364989675f430c8f14f27a5f4c995117b1cc09e5d912364365312ce50c2cd5b0bb1fd53013ca130c0ae6b9822523f8b314a2d46644b99e50456c91061a52a385654b62c274c909d54c1fcd94fc30c1aebe92e4f4a598b55c0d93046b92a2ae52c8116e1b29e8a693a272638969431262dc519851b40c197651a5a5649c84ca7a52c67a8e30a50d6f14b5242c633c6babe5f42ed773162bcab93f32627a4e8912965acac8a128624d210af976274638504d713e5094b172a88654bb2720bb254c714315e304b494729a53cad8d927a5645b96718eb786790a54ca5a52176176678c12864a4a69392a659c5ad752966482b62243b94b1365a4a0949166bd8a9a8e364529762d46486ba7a0bb3052913a28e3f93919e55d2f4dc14b5f45c89ca526187526e54c448519b21ec146609061564597b13e1462e45288510e30c9c8ad2cc284930c119c6646c92e0ce22cc90c32dc16a458ab172156b199e1560fc448d93261ec4986711e27c5b89f94eb785cc7312628cbb96f166292298b798614698851cc1296204aa88516a1c4528d94f430ca707319e6bcbb9122624841829b94614e9e89e95a146279731721469cac65d8264c18870ea6c85d93a07a508c91721634f4ad2722722e4b50b318627aa996735e5cc1461296764ca398313c306279121922b4a51812ba2e49094916a4dc4b855a72272448aca8e272988ca2fa5bc7b31d1f))
(br 109
(k 9 35 0xa30c94fc29c6082bcd72e2948b70b315e64a6626cb081aa30453cd724c6645e57157c5c52931a63d332ba1055f53f106988518af0ee3245a8b715659c9f1330b54a425e608990cd19c4ccc91064985a90227ca59614f41025a94f27a4e52d0ee53c2a89731a6944d9610b24f440a52544e09ad32a20c4297f282534828b52920af594c099f10e6d4a194f20a26c6aa722543549125a4e8b78c91224e42448519ab182a613cb495127a1829f8ab20a2bd291aa504a489faba2145b9ae2444f94b0af25e9c97f12f274890a68cb2c635c2e25f4b0926ba83096e214668ba99299a4229e64c3396f15e1fcbf864a86224a095d1334e44e52f15b55c988cd48caa84892314f1ae6595727a52c518b713220c4fc20ca32ae16e6b8398d712e5a8a194b27e6a82854f1121aa5192216ebf98212226c27c732cc2d46b949286504b088f27a4845989f996aa82152913a64835c813350b026cb08c913a4fa1628c448c316e20c9c896a9e2acc7)
(br 99
(br 133
(k 7 20 0x15a57d4326eac8752ea51c5184b4974f430867262262ae8379473343349697652414a4f42eca157c27d3f13d304599754845bc90aae0d54a4c9089146554648ad28e10e64cb98a661c4c457413cbb4f4b985295a324aa829a8eb189893d1ec2ba56b060a358c43b3e1962b45c88913d1ec4f58313d4c457d7328e4dc631690654fcb347c50c2cd4132213c9492d0a34dc28d8113767c324294ad334534a1b061822b5590a527e9089b9764c523)
(br 143
(k 9 33 0x9e898ac65a4908b1a36534bf9932e227aa497324617b3354726e14a9c8909373240fe9e93714a1ad6f14f2a64b88d98615a1b20e69e97f2922e45684f92ecc93713a10520c610b951c2343399a1469c8bb19216a4e4890e428c366519762b4dd89eaa648cc98c92e251c2a69b8a21b2ac89baaa23652531056976b781296a0ce9c85589703aa7a1429b99921c21ccd2622cc6087332c2b46c8b92722d48f13c0d7ade5745189d58d3d2b23344b8399425349499558c59897116634b289d163574438712b22a6569762e4bf97119218627ab1a8e27a574b1ae62c61b282a9e26e9182ba9eac653cd49512fe2e44f53731a564b88c92a69084f5054c41dc1fc4a8bb4f4ac98529e5fc5caea242365550a115a9cada14913d2d6aeac65a4a68b336630cc98cdae646ca392316f1511cd3714f25cb8830cb50791665c4a50d62e451a722ba364b7a620cf574c087318646cb98972e2908f61820834f49885994a6c89715951c2cd4d29212e4fc9d13148c564b7a6e28e449210c11722d44e89909e4dc9f0a519e2745c92326e5c4a39512426489e8d91124dcbf8cd16a294730751662b4518b919a3253919422425c9527e2d4398b3262304d5)
(k 8 31 0x1122e4bb57c309a114a5d42ec5297d2ea509894842ed050dab18c11320aa6497b15a50c27c29e584bd8c929a564a1abe5d8cf1aa2b5291812de50cb595359c29a94a8e05aac65d97d0aa564a99752861ac82a9219eab894a7e055a0a4fd2916a294aa9490b320a2aca488933d390948e62ecd90d90b2aba26e9c90e16aaa8612de14a908b793a106a38909762525745958726e23c9f94619e6a826e30d6f33c6c9712baba828cbb0fe27c5089911e2bcab97127e25a5744f8b795950c94830a7e58c1cd3715d2ecd916f15e21c9f93a25227521255230c90af2a22e4658b511e2844a8ae97658c2552148c294ad2f25249c93d3341755744f9b2554a4905252246a38d525a4f49fa6225c3642ce948cf26230898a7e5242255d0afaa25945193d1434a4bb1812be504a48cd0cf4dd470bfa864b8918cf3551b)))
(br 144
(br 79
(k 8 24 0x5bcab07a14c4395d14a20a22453ca530a5d4bb1052cc6145312a9e8251261142a8c2ae22e45389d14f0a65a83989d0972d4770a78ee29ec2a0a27ac68a0afe1052ac949850da274408552ba52c4a8b922458c614a795d12e4896d15e2eea092d28648d55304224a58cb0cb29c4fd7f0c125c4989d10a294578ca2aa24450ac20892ec4cc4b96a2bc1225aa462cc274398b92941125c8a61663b8a887514a1224e8832049e99e26c24c8589b0f62246598110a2dc5c87f07328c4ccaf0af1264b95d35c23c2ed371721949489d0aa304c9)
(br 64
(k 8 25 0x4f4305052662844a88927a5444985f2d45587d050a3e6189b09508a414cd0c21341758d11a16a5c97620a3286691f14e428668aa9561f4508852162d25a9512525844d8871d45548298d11e58c5588519a29ccf0bb2ba176c28c10ea26c3297d11616e2ec42a0a0da4b8c699a1765b4c69992ae134a89492e44a4a9829d952529e95925e30cb508b11e20c6188512626c6699e12a2665aa160a89125d8a717226cac90b554d70b518633c2d5ad38a6942e9950ee26c3290504d28c6091f1511763a86112a4885d8449963042257312d53cb693d0ab2c24f44b96626c3046786a23430445195254304b704130c5b4a10c11d44293a0a9996254519412ec668c3172528aa96f584a99692a21144b93a564b68a8a664a4ae92d15550c268711052aa6b85a8ca1824a8b08c2334528b0b1a1612444e8a51d571)
(k 9 28 0x24c2745a96e1944cc5b8830f66588510e2c648c5188712e4dca50e226c6687911f1b3294bf87b13628c4288728455447ca52fe23ea789b27e1cc3299213a858aa8c923c0ea4f533122578538912ae23c9f8971462bc6684896a225511732ba64c518cd1d427aaa84a0fa2888d1066144cd0509d19485982184a888514a1c410a174bb284ab06310e10e5d93f08524c5f50b20a6b86b8bd8c34f44493f29e1428f97f2e25542445d94f08a1424985d8832dc2e9961e43289b05da7a2343a8930f25fcb89550ca26c4495e1ae1ae3a94b12e29c3d83a8fa0ea8f8338e623e82847c3b8a2618e88ba15e4f48d12242c329822665fc20d6329410b35c53cbb11e1e4498c3142a6845182174b507513d4dca789b2e2194858ab14a1c44995316a1843499a4a8b905797629c2ec3aa6e24c4e85a92e13747d050970c22149795d2ac2a26497230cb30449822d42a89994b27e1bcbf8a32c61eccb0ca20c3049e85394f2dca135c378650891cc4b8284b70ca1cc4b9062c63d86903d2ac4d80ab2ed5f2ce564b4b0a4b4b52542ac710b51e42ecb30955c422c870829964e8254a112e52c538211365841683915e1e434986234428b91929485d848844a3619c0d65d94a16a658c91512ba9189b106122599165bc2d5290d725c478828b515629c578a510e4b4b78970f24e8cd1862e4cf05390b2664dc9498225229d6f0c212aa584519e26c12a2dcc11922bc228cf1362246193a604254948aa25c1d4cd05cd552ba504a194f26635c669821e44d8cf4142526b889614304650c92141742887513a25c57855916234649422e46d)))
(k 9 29 0x21caf5943055932a26c2a8ad0cb254529551592445a8252ac9472aa574c135c2acd513d10e2d4cf0a32e448c998871564c54106095e2e46c8852ba35428ca98ad47ca0a0a1721954b0b51722861cc919332966089b1b2214a705dae656c4384e85d88299e28cb91333054f15126c2ed772165049e82ed9b4dc5cc47d7b2ca27c5390b282bf9551371aa6344da622ac6196106c89e2163249e860a0a4588725e3988714a204d396b19610e13a278b967c3789b0735dc0dd7f10527c4a9411332ca554ba92d2d24a4a694153cbb09110e27c9e977216c3809e3b97622cbf8b610a3654f14f5d4a590527a5853331a554d98489862b44d89e90e5dc52d0b2fe4baa627229e97a461760733045c89799227461aa625c4c494923186565391715a45195e1294bca798b1aa42cb58671462e42b69797729a28d4b15658454caaa6248ca0aba13e5242752f2aa48c5689493342c578c916b3644cd2d14e575670af0cf4cc96931246574aaaae13330ea98852fe33cb38a70bb64c339392c250423ea996b0ce9b8414bb16a5349ea5217667d2d09d10e9184f4bb57415954d1f2b661d4b2aeb184f96314e2b435439a0a30c6793d1710ce99824cc132cab8b89592965552d2720732964a93920a9b8c904ba3e4b4398cf2c229c9b8d519232c870c116a9186485ca7297864896a7a097992ada525549884392948c2e4c112925c2b44b9b208e9995e14e1b24888315d27c8583a96a294244cb0c12166a8ad10b06a94e948d93249984a47514e4b86c90a1921726aa7251a7e5991b)))))
(br 107
(br 177
(br 129
(k 9 32 0x8b33d592424144a95127a4542444591b0af2e45298a2a2594a388722a46ca99832b6294710ce23418c5c9320f66a88a99227a568628af36c27a679860992bca993d10e3549886a99e808a18d53061328d8a115a2366195326e19e5c9051b647813e8a93d4dc4095b2864b4ac89ba02202988b90ee2b42f27eb791b25626423c4308f22c4a94709b91727c8d84f2fe4ac778af1924fca70c216f46cc330448427c57a7a4548088299e172a38871161dc831372564d4908af28e2449881126a95924251c4a91b2d4478791868a8a514e5445686d9922049b02bd1b11e5386508f26c265470b52444acc52a628e8688104f49929c468812a6608a397226a53c419210ee454528c91162bc9f91733ccd02e94a23420491286122484892b211b234c108124219c568c30b42345292129e2bc969722be2e4870ad14a2549e96133c2e4d5069117485690b9142565390b919a86840959404bb0c5182264418a715958419e5da2e0ca568c309520a3048f0653062046788f1868a85cade262a9895a1a077a6a2b4488cf21a5d88f13221c4d4c318a27a958c90a73045c96746cd9)
(br 141
(k 9 30 0x12b2a6544c18792864b49892935e15d2bc94a4211614e4cc574c92529099e19e43863ccd8cf2b6579152ba61c47a7a24229d670124bb33660c62aae61cb39970fe64c949171e629c218c32b645455ccf67c2049090525a574a897b2a62bcad88b95359cab8ad262bf85794622a1352ec5b8b52bc629292d21c43c8812fe2443146c9121126086c9362f23643c881186574cf1320af4d4968cf2424dc47a2e17628cb3ae60d94d4658cd14656854ccd18a30467d6b0de9592a17602e5054d4b38cd56ce789b30667c2ce364a19b70ce1e44c89b15623d7f4dc94a2e4f4988a8a4222ea98a32664ac6318f0cd3654718f0911b2a38ee19e56c6c8485415dc969651465c4a896729a4f459d432ba4a43b84f54954c30ab3a664c4a3ade12226464866a922e4c895513559c23ca32a62a23c8a898a57454cb285456f10aa3a5a534325411574c45452b16f4850d060a92434cb8b52a263cae97160c5394d25a4d4c394626445567172324454790d921c678b398a12ac88b3aa630a594ad94d2e259cb79530cf4d4ae9491373253d16f09a9b2b393750c0952ed3d37e50cb289eb0621d2b09110e5b41c8593021a43f8b914a5a43c89e99216a4dccf484ef)
(br 153
(k 9 31 0x9f13f364a0a6e56ca694729e5e4ae93d17562cb78a193e4a96105792d364bc9472de4fcae8cb54c27c4a9aa3242446c84fa6a5182d51523c1769593f20454d391724a41954549b93e6944a5811354f44295313f4ac4a52d2deb38176a986c94934e55a561494ac8114666cd89431725bccd055ccd4ac54cc59b25e49c895afa4b45256f19227e9488f172c884594f60c22ab792d56455c33c4188b34e23c658a32724f8f212a26e354678b92ae32ca9a7e335310cf0b52846094f11e1720ee6792b29e5cc448c50f32bc5b83c88120c6593e073244cd07519e314558559765cc1e4b70b515e304cd22c142458c51962ba5d87929423c5396727e2949b95718a5bca18670c65cc658b90ee0fc454c13242dc4f9af15e4fc669751922de4a4b08ab19a2d5150b72e45285b94e5183b895956204c08cd14a2443f8a727a30a3048a9290ab535492b214e328cf0ab2a64492a90812922cb70e650cb50de19c4685b11e16a264ab13e0d52242d4a711e5183a8a32b4098942b796e8086699207f0e62044494650c4c806ca3132308b52a60fe1f93f0de17c33a69d1527c28ccd216314ab83f85f07f27c6696e6084488a8e62449e92b11a2544c8ad08a992b783b0921928085b2621314a44553715a15922446aca60894ac21125a86499a07528c9888516a264a708b54c2dcab2bcdb)
(br 163
(k 5 18 0x2dc5b8bb1922d4539011729a92d0bb4342deb3a525195309542cc393f0a350cae957)
(br 133
(k 5 21 0x33e5ad5f0fe958cb35e64cb08b732e61ca99770ab27a584418b9282ab8958de564bf92d13d33cb790d)
(br 139
(k 8 23 0x55165414086508a62b64148092930433c8b08312d2ec458ad2526c85d96a07e14c869391de2ac459872b607e4144d9214fc355435fc33c8a88b2b62accd09f3cc3d88f0a10c348426d052d6334a184f1e61ec478ab19cb3879866aa60e62e50519e18a868ef20256c2ca4f92150c2865d8cf0de23c5389b15a56c6288b25418ac48a52ba3046484a9de2e433d0520caf08289516a579150e62841ec3f9821dc408ad0c122c2348f1aa19e454c90c926c4e4cd19330c4a52b1e49f98627c378ef2be4aca79532d620c298670a71ccbb83f8be65c29c433061ec47853ab643829cbf96f4fcb588f0b7912324ac89519a2ac9f8e620cdb)
(br 159
(k 8 31 0x146868c127a2d69690519a4d4305150c94842f85a8b918a2548711532c2d65193125a16cb089b32a66ca715b10e5580c68a8a112227a278fe2945c8b51562bc7986a90a3141fc9b0a316c2f88a85796b314298e64f8578224c128d9b2c22451515653c2d89f0be21c4d97f2ae2deb59430a34e44293d11533462898a026d828ca7041457982334b58cb5bc64a2a3cc80824251982214668a526226c6588706c5c8829b23157703c93e254668b51b21642793d1de21c2d8810ad3cc318cb33c0735acaf8fe958869861292ca2bc57c5784f19a5dc650a720424a6e1e6218519aa19acd8850cf1e63981cccf2ac28cdb06d8ef15e8a8cd56cc795d22c41953)
(k 9 38 0x57ca3066a2a292564252448cd1562e46489f139194b088aa7a53c52959484799465ad6f2021129687798a5ec1422d4225154847d11e21cc088d1222149c85599626cac8d527a2b4528cd1323245c94640462b06252988d90d91de9a815e1eca336c378c11b23cc3987f13e5381deca8811b264cb793928c948cd3064c479ab61460d94d477ab625a3f8730a70e621c5594f136908c52540b714a2044f91224213c478fe3067795b13253ca319a059192518671aa4c49e89925a3a836caf40428cd918a1cc8b08b2b6ab83992133ca989e87788d12a9a8a53120c6bb84a8519de4883187f10e4158312114258456a821169c8d51512e45bd43151564b2833da34a4b584852954c122778954b44f5010813041de8a9b2135255312ec3bc2181560ab55c9695e298d522c1789b12a06c2d9b30ee34e3396b07e75c198b910e0a6a185589e15ea786f0531fc22d830254a12dc4d8ab0de318318c128607e19c4d83316a398b93bcbb07336c0e64555f27c2ac4a54f0fe6188a961182264b29293062dc6686326e3544587b13e36ca714359d2b09c94656ca488112a1dc779732c2554a08555a72ee4a4c79712d6584ad9414b49a94d322256ba8519b65745e5570af3342ec5195712a295211374c425251895976294808db2cea785c9e620c6189b8bb2b25e4909311374a48096f54d0d))))))))
(br 152
(k 9 28 0xdb14f2b63345a91514e33caf0af4f44bcad2c25cc3b89f0aba6e5254309718624456828d013044f8d90ad2e4658cd0db45450ccf09f1de26c678cd09250c418f321a584af4fc58454cad1fc0b64b8a351c4fc6d8cf13e5248b30e2be574a78d2a8655c4fd470b61293045c8b724c2d48729a2c24a53d2a660d2b09b9de584958baa5a4e44dc6310222cc38ad27a404948b9a2a1dcbb02e54f34e51c559412862b26a84a99e23c6593916e4f80ee4a96d27d492b655cc194d161334355530b6853d6f15eba8949aa6086b1751841dc7f129194d293922a4ac1425196e584538488c122a668948948b7654ad07510222a9496a6d8b89532ea4fc564d519e2ecb08959b29ea6627a1b2a38b52b636c3653f11e3542c9892022044fcb92922ae455372529a83353f09913f19a4cd5729a5744bd5319612f364bb13f4a45e5492545c83f8af43412a949021b247850cd95fc5356f0c3095364489612aa57499881172678a493f28c28d3715312928c22a608bb1aa1826ca7a176ba88717233cef46c25c5396a4ac5b8bb11e4f4b08ab19e3353310a2944cd152aa364a39871492b2294b595b32661ca39610f23657526e4d4968b92d24350b0ac8a48673348293d2ec2f8791de23c9f85d91b21a5a4cf0cf2b42853906796a434429052aa54c4b93227c2849c9460a315c3991b11e4fc4f8cf1326c86c91b0d9584479570f254c2d4a111b4ac33d47326404c30a110d2649c90519e57814f5d48a8632a6b788aafa4784796a4149f9550d91262ec9695714f454539c14dc29e478ee28e4cd7313d1328d92b3042f22954f28e6d4d08ad2662646790502b4cf1346cb1a19ab092b2e503)
(br 187
(br 141
(k 9 29 0x9b8c128e4f4968b92862429495313212a9986198a4ac30c13729d0328ca99570f619c399333640a318c5683b11a5389b1962945b8b522c18653831a666ac7987b0e632c5b8be6bc061a6a4a49529c479210cebf8c7b2e60c2b45c89b13528c4fd2103f31429c5f1962dcd78d62fe3795b0ae97529caa92125a2069b96b2ce4aca999730656cc786f1368b8bb1032ea3cc3b97b2a62d4658c316e25cab9712ba4f42ed2122a28c206264a312e30d3f15b27e9485398a4cd6f0a896a29c478bb434266459612aa324334a722e56ca190313528c14e45a4214e628455031ec5a8b90992dc4d50d0399b22e4bb0bb26e3cc3652b22e434818990f650c5194a57845d43132151254d9066132298af1373cc4dd0d13760c2647713d22c4d48bae6116a386c9212b64dd3308b12a16b55cbb27e30c4c9832428199e12a3cc4d81729b93536456cc896f4a4504b728c5a853aea32425a799293143645197633c9585382d92a31429c850aa574a988711a0d2648a51362b42bc5196e4545a8cf0c10925da7a14a33c6289112b28460903484ef)
(br 129
(k 8 21 0xcd574b53348112b26e5c83352b182ab85c84990233c870cd1e4454950cd26e3289594359c2e4335372ce99899ade0c92d24fcaaa6e5195912b534a882e5670c52545d8224b918aac8acac2968328810651028b862a5a55c619b60b94cc508bb2564142ed1712d33c649353542025a933176414669571b2a98b592b2b636466a1a22a146c18a513629cac9432e655c0c628cb915933e9ba660c54cc5d9152aab8850ccf4b4a684f8a7286294649335044cc9ba5613760cb994345c2450d14f54d21)
(k 9 38 0x3bc8b824d2d1531e64a4828cd30657ca48a9a42579510af56d6f1865cc2a24b42ec672b24a53750c6d8a8a6a1de9582ed374542dc8b16f42c45ca78531b622cb98f32a24858712b25cb38d519e5d4aa93542cc19012ca56cbc8c9132364ac9150f2544a686509e63c9686f0bb1aa778859725fc4ad4f2de36c126a98991b66fcd19931e65f4b09ab14e454af11e434a0aae1214a4204a696b2ce22c4789f20236c9aaf6518868ab8cd4ac4792951c13e25cf31725ec2524dc868b92e64b4454cd242564f33161651b6959292b255d9324c24ca72fe0971aa2e4439050a695ad632cb789093726a4a4b5a2e1b64d494946256334b7851894a42335371b62569e89ba023554305ca8619c318cb16a25c7997333c26c49a8e1826182bd1754d3f026e399b25e48a86511e3544d5291465bcac92a1461469688aa6a051b3232c648c53b62e48aa7e9489f89f94632c4792a2b2a98628934ac9f15315e55c9693f16a5244b8324f3584364bb29e33c5b9431aa32c519791371aa8a96f2b223d3d17527ac183243cd371492052b14e1bc4794319628c679591725bccd04549f2bc07524c4089527c27c27d2928cc39570ce2524b84f95e1465b8518ca54c6498213e4a4b90408c927cc50af294254cf0a714666850c3591529214c9e92b2162245b9e654c5296a09496e3cc53849122294339925cc4a4c995d19a54c2bc75093254c10c520411e4a4af28c16e574c12d415e4899e458ae8811721422484a99e294519769085eca79353245b80c6a093f28653d5f2ca545371215644d4adae20915848107554c1d45c515524182479495344052d08a95f29e608a496a6a8a48734ac182968b514625c9936d33)))
(br 182
(br 129
(k 8 27 0x14f1aca52c229c2953d1369b84889225c28e5954946c56465159434314db10e1424f88f19e0a12d25d90219a5189e8f2272568629aa20a10e8d91719e19e28d331794842ec57905314b912d13d4ac3c88f30c13622a9095e18aa98cf21a21c6d8d513328cc9024c8f4ccb395522a2b2524ab95b2aa594a68a498a9b8ad2d251c5a52b186147454b28ad3245d8958a33545c8b8a5a1de2bc53a366082365d8710f259c518ad4dc454cd18227a4f87311e2e46788719254c46d1708f574619592aa26e9c90d3643045d88727a50d01)
(br 141
(k 8 29 0x254af2ce5bcb888114a2b46a8cd0f230c15e5d89799a0992bc4dc8b2e651ca1a5621c45cc33642ec66aba1761322ecaf5242bc4c8fe0d91fd7f12f2dc6588b8a11733346f1721424a49993d14a2bcaa8850a522c358750fe1e5210cd24230c6591e1322bc5d99e18a30c668bb2ae584ae8b92a24cc2ed4928e15e3652b14932c8a92219a0ba3546197f19633c3ca925a4ad897ace5948a840a5251c5689915e4b833c991b2544a68979221b29692126e868b99a32d21e4b297b1324a42e5671b24f44588f15e2b48a9460b725e0b74acc3254b284c916354479152fe2b4c1029c4188b2aa4c9825744d8ad0a71362b44b92a1364dcbb0852dc5cc4a94d0fe29c569421b25249113d454182b796b282284979a52aa584ae88515a29456cb712f5249b91528c454790b71b22ed7515b18a15e6c972172172a193d4843149491513622c870d933cef)
(br 153
(k 8 24 0x404569372bc67c9f29e18290959314ae84c83aa42ba82c8458c9484ae94a0c127c7704594a4783055914f3648109f14a3156f0cf8713643655111e5bc54d4115a142ae9592541d4a885297518212213e508ea2046497d2b2545211370a73044f9472ce5d4578ab3154915127a504a4939594314334528d92ca4097229e6a8324559a9484b295d2b2242a49471aa8a89089bab2354b29471371565845c9b296850825caf17654c168b782849522aa78af1a957c53d79305211b240428cc90af2e4568992ca355290518bb254284c514a2ac578c914e9786085f4cd2543293919211e4b56508f1fc2b50b08f40426eafa2a584142609392ba1a42a8954a427c5084b95a29c66996137242524c12042648a90a0af3345095612930497895aa64b43391510a5649c8c92c22acc50324a128c4091525a314b08cb2722145392b3545744f51527221462899256584a98ab15a3345796e6d8558b908b334cf)
(k 9 26 0x20c498bdb2612660d4f0e657c525a30a611e4bd5312d3cc4f477a8622e569610a095327a968c3346284a394912f574c195128625e9097314f4143aa5e254b48a52de0ae4345c92b4b45454906d25a8b88b85f2564f4668cb16e524690ef21a45d5d22a0915452115d242172a8939284435015ec1aabd84aa6e609762425c4d4959484a093d2d218a2c8951aa594659011b226e94aa22568a90d22e408a995f306574908c129228c255432c22a2409150ee5cc4b9471fc5cc4dccb22c2dc5791761c5bd0b14f2161534b45bd4934686885a9a3022bd3d09310c434f312d14c3048690220c61855a864e42041512e457976958790af2569e885a1a3249ca420850cf95f4acbb54c798a72e623c6789693d2b213c67a16404ad88322c8289b2c2524bb3463cca69730fe50c908909054ac608792ba0af1b2a9a7a1264f47991613d4bd5b15f5bcef0ef13d2a2594b7aa620aa78cf14f56c5bc9511625eb99430d93cc618a985ca56908a9a022568592e1764b4608c30ef126534afa5650c79895a164e547029240926176558c126e3cca7a562bca38c90ef30cac88311e8aaae2864149495d3225d4ac90122a20c9e8f334662ca993e13d2523348a9532bc2bd3722e42c658c3116314db))))
(br 141
(k 0 0 0x0)
(br 167
(br 129
(k 8 33 0xc126e57c40a6e33c409c52926248296927a5bcae97329a26633d35484455410c9abeaa8c1afe1694dd390b926e9689685646d8954ccc114a2e4678c52aa504649aa0b94849a9392aaa182d4d526e3044c96f28632467a0225a2644d8a52722663049696a2ec5c8c52fe172a1a8e26a4e4d913727a286968d518751c6c89aa2a5cd8f1355f42ed0d1865ac43434e33a6e2e4b2860a0a15a6c81ec4595e15e8699a3542ec874ac5ac4b4cf0811724cd354fc242628d91862ec9989091ea989e8255154dc21d2d19224435a96ab25845c862a0a1823c9670af36c5249f95d2d25bcb996b28654cb899a15e30c5289f0c15bc649932e650ca98cf1729084c89f36517)
(k 9 26 0x25c8692b1e64b4a6a5659c619011cc9e961066a5654cadaae3643652d2a24ad2f0bb4f57b11e4545ec2ea5d9652a2978f34d454d2113d1212ec609172044849796727a45ca996511ea182bd2f36c1763049eaae8589f1532ae45835432c730ce23cae93d202454a48c31e65cd1712eb789792655c8588122a544959055ec299b32de1172565d8499de414ac88bade13d9311725a3193507793d18222c39969102284c99266cc5aa4227c6d8f34dc3062fa978650ee5746a90d2021e45bd2d22a50c4588f13ebd8db28c54cb395d24228c8291512e5cc859434a425e96821a564e44590b22a4a54733e499e65782b1b60fc2998b31e5ac3188309354c5a82989e9e6b7857b5610d2bc6719627a454bd935316414a30935cc2d44dcaf33c45d431862a24a46192e9f89f85daae40466d2925a4f4ad94711e28c6796f61c0514a49526e214b096f17256416a4a4254cf09e2e4648c528632d3f2722523548087516a3046789516e3148595359c24d2b27c5258302984a96e3cc318a49029587714650cac96f1726682f216e4fa52448610e605122ca119615e4b850a1618255c9a8a316e23c9309f16e3b8cd04795e428489021025284f97215e6786789f1464a45c8b709f304b508114a28ca997615e2841464096e2942dc8f0ca1029b8b8a5633c9548409e4dd2108f54c568812ae3649a8992ca5653d06a5212552f09b982574429391022d45b8578b51651aa1a45747d32a60a521aa574a684f2ae234ba93d2724d4428b525a485810154930554a4af32424c910c13344b42646526a56811e66939102184932021125b86699621428cd50cb1cc1ccb515c2b45a92b42c1215bcc125226428cc90c15942793510b2d42d46116f2b4224b710a16a245a51292e6524af93d32254cbc90157424c9799a3a832c489811026089f04889912b2059334e50c5b95725e5849b96a354c536d33))
(k 9 31 0x2a61469b86a5372f6869011931dc434bdaaa176b9897a52534c180891769b9396a4c195332e778cd4e49b8911825d44a89faa22145b955302334a6b0a4f4b9ab65841869f8bb15ea486141cc4ba525853f2e64f45795750c182578428c51af28223c9b97b30480a5e3046685111a3544785315a5c45b8832a24dcaf8c34bc53aae27e4887f36c27eb795304f53f63c54dbb0ef21cd286d90d16e51813d3f21a0d4349bb16e54c310f20a34fcc126e97855887176435572ba408a996104fc81544b0a865cd2115321a28c8b033c628c150c808d91164b442a7e67c9e98b2d64f98713719a19a798832921cca190109e9534fcbe94332e59cb8a722a6c39811375d44056906da72948949860932bcb38c34bcc189f824a5a5ec4dc968492bc32ec9a5e54c4fd7d2ceb78a1aba2de9097345c1765552f2b63ccc197328655cc388b13ea389e8bb0bf98312223c4f9932d29c92d13d56d370af33caf9512925744dcc19532e6584aa94d2924e48ba4226eab83da8e405031294544dd0b1492520734a42d4d5094af255c5694129a60860a0204296a28d2f272a1857cc14f4db0b55840e6608b713247856c5e5493044896119e1c4528c52bc2ac6296114e6685f4ba95119b4f4a098336c3896154c18c628bca924e50302649f2d4a68c14dc304bb09f2e4304544585290951b6448791822dcb51391124298d051314174b3a2a1823b8aba9a0af50d5d16f25e57d730892e652894b2e90856881a7a224a68cf0c11754dd3f2c2182908bb1212e25c9474b43148a90336533)))))))
(br 152
(br 102
(br 129
(k 9 29 0xbb2565845188f26e31c5794f4542ecc112631aa394d16133c5688517222a5e45a4991334ac2e8bb1375249a94d28e53d0505d04fc49525150a20924084529a5745696a0515e44aca708a534468c11323c8a51350b515a0ab142234b8b1a165494543c95d0bca2a998bb18426420ca71b626c4a8a31472c220cab1152665752b18e156524390a7164578a39332b4136a4b12115265690c11365d8ea091a8e7545395b2d654cb89321992644fd1b36a124639812da58515256574c48bc9822ec9aa7a14d4d4ae86d1020f2b48ab20a2d28a8a3ab229a29451d5920a264591472e4998cc840a0a2d58d1992d29585c9765881fd1516a21c3885127a5646788a8c32562d49904ca2a33c930a10bb26e6094e2c24f48a93526624ca69592ba0e45d96215b0da31d352e40af18e3a86716a4c9611724cc5dae2ba8a68bb14a14a418538f23461b43881b906588bf8d61543285d8ea1f454c9a92a14a289330ab236b789905591b2a6294a3a6a4cc4c8652465685dc2e97169cac95310630c2b59117651c23d4f0b125639a2a15a5bc5184794a264c70419625349b14646c2686d09b1c43586f1061549a95922a5d81c4b1146d38518fa21c0c25d87d5c44d45d0c733c254638b12942ac510b12643c8b794e11a2942ec9514e23cc35d42ac1457119e5c8ae891214d9)
(k 9 36 0x16e33c8d91f15e4cc9e8c315a4ac2ec3f8af07121c388752663985926e244578ad0a515e4cca999169c0dd4f2464a846d3530c08e46cba9472a64aa7e1762e8499620a78ce0b41c8a715e154bb0359265894343410e4a9372ba4fc2e88f0da29c618650bb1ac468fa0ad21a5d8af0ca21c6793714630c5109519eb79b216e15e958cf0cf30c998254af186434a5085aeabc88d90d114488b79622b4991691624082bc792144ac55c30d2b264578a715a19623c6191f12e20467922216249331765a89f94708d2ec5b8b52a64ac568a390a33212935099296a184c94206b19c25c4c95a286a384c9421c44d4cf0672d421695aea19e2584c96f47c2de339432362b4bb29450cb7857486adeba8a11445745086c8ce33c868bb1643645d9350722d45d52b1326a44dd4b2d2634868596c44f48131c2c29a91f15a46c9e8c762413227a5698eac8244951362bc9f89921a2f25388b10d16e2bc6387f0ea2c8a392626a5cc7918d4cc1e64c99e09a40a9228e0f2aea7213322c5d8cf41447c9b9632e242c459331262c49c8a584c847d1b1ad492fa14958d9911f75c205bd0fe1420e8a9a7231ca784686e15754c512c2958a4ade27229e0a29586b14e4dc4ad1b264525c926a2c44acbc8c21495c48112b1e4b0a7e6245244d42892a488558c70952bca99910f21f4288798ab34e264498c34ac4aca72de1a74d4c688f2de54cc89ad27a5686b4c74e4254910bb174589b227e4e5594542b4264af08b2444d53716d204cc82653309942c589372d29f809242cb529e28c9104b29a6249a96218e5690558c2c42444acb1454591351354aca1086a16418d69152da4ac6394327e434ae9231429c92f09ca2a5e4c495929e4bcd28951425d42c8c72ba5849aa7a6d82c44ad3311e48c979b629258d1b0a4a364a856a6e60847c4682990e2645b90b31c408852662c4b9))
(br 97
(br 91
(k 6 20 0x5bd2914b4344b9350bb4ac1fc9948c3192931e5fc7788f17260c5786b20a52cc704545428e63929176b18574c72ea52c58cbb29205131c5da564d51f09592a2ec97935095284589231962e4b790d46c31cb3)
(br 80
(k 7 19 0x4aa5620d1512b3044ac8aa0a2569488d93f3cc5685109fa2a254948c124c12a81a8e1660b277a3e1464e46705792a428609222943bc4886715a58c5796a31c2ba4349a9432d4958590da296598db12a2deab89592331c12ea5a3e27240ca30b532a174c116f18e8aa020948b54bc8293d22a3389ea3e3042349513d18e4bc86a3621a40c4a98d2bcbb)
(br 47
(k 8 24 0x254c12546094731c5d86091a12e31ca52720c131c5914723c30463a9212b304ef0d91c46d9350ab93f2acb10d94a41262c52b2722ec8d96a19e27e4aca387d11a4d4479b2624498a51762c497a9e16228e9592f27e46c94a1a099182638a516246c948565014348113514a5c4429030ce4b4ac92358418ea59631b650c4fd0d1764a49192d15e55c2ae51d012722ec8aa061e631d1b0fe5884a93221c778869a71a4598853122045a9492721e446c4a92f30452c8da5216d4a50511f21a2c69497227e6d84546711f4042ed051b663a560db4ac4089597246d616fc47c52d731534bc7795709726c9693f14f0974fc979061b2b088fa2a50c5851b14f3cd930254c14a42ea95a2a1321c4b519e47c10c4c8a715e36c4d88d1b28084a52b0bb23697849a3e3cc58d012c57d)
(k 9 21 0x13260aea4fc8f92921a31c4c9b24e426894902115364651391828296112912a5649c95a27e4bca49014d44fc6c9722aa2e48505988d92615a8f9321741084b1220a42648093915e5845689533c404c117611e589152d44342ecc7306414a492f0c755c9a94b1b646c4bd291661662c46390329e9f8ef16113f2b51513f1822024c8cb1222c446c9314e1f4404b31de8f88d8d91822c46d894a0229e5794318e236958a59de4e448caa935306414ac94b2364a4a1ac629ebb8a7a2a2362cc49a3e136244678b314e1e6518a795e47c2b4c711f21a1e6a796136446ccb4fd7d0cca384a4af19b46c20d630ca2364d857ac24e4206a78c12de122b98cb2364a53f13f3cc50c8a92f4ac25e4a8b52562049a89b22a3648fa0219e166808bb20a2e44d4d919c2bc2b24a9824a46388514a1754ac9f9b25844a452cd94d4264558af252a48809490672649c8bb18236cb50baac64b4a59391694ac979350af0e42c4d92364a50d06716246c4a92f27e3049a8a525a40b5220653cba8ab3062065890512e12e1e54b155176978819572bc2bd2d1390515cd3f12f18ea184fc9b2068d88dac2236434f364c49))))
(br 87
(k 9 29 0x9a84bc952ba2443e8589164dc9189f26604aad6558c8aa648cc194f25e33e94a561754d4b92b214d25254cae9624e42a91b0ce8689594e2b4bb09515a1e45191511e434b327e264d90a7a460f23a89e93224c8f0fe9992f14e2ec2028196325e4145d95315a9b8b892d2ba2cca990522a4f497b6a0ea29c4687f1e6414490993644045683a9011cd3f0414db53ca48b527a9486c8bb25223c3587f14e7789e88094d20a58c9ea063cc949622aa5c83c8d91e64dcaf9691724a4a492f46c40cab08aa6e0ba9e87f1262e44549e8b527e4152915a2ac9f06da7e58cab85095660c2497525e40c55497a36115254b486d11640c5394d16329a5751b16a5d4b10952ae2ec498a72d2828829729598212911b4acc10a12ac20c8f26a4dc868ad1725b829e6d88b1e620c4f87f15654c2a64aa7a46c1fd2913d2d41d4b317216a568244752e2829820b9304a7126434428a526a3285742e53513e6cac20ef21a09c1888b1e619c4f8511662e49f8993649b1750ae90d15abc8b53125549ca4626aa19590d62461fca1a0654c9f9050214218ad4047509522a2349b2a64d427d051051ac2b5594dcb083b6af9774aca993f0921a43c9352f253c91a7a24624695a5246c28c439392861fcc186b2a64fc5293d2c21571ccaea562569a9150a32b48d9b22e4c713711b4d41325a49540c5984d57d2e44dd970a7853a065882656f6a49499725e0b153c978b93648da1a13f1e65ac2294323625c9c9152c49a93d0b14149788526c1664d57d27a5689198325e40c488b91660ea568b22c22e458aba2024bc998ab28646c8aa922b214a2549927a2b43590531ccf)
(br 109
(k 8 25 0x9514f2c427c4c91e2cc2163a8b154cc11364882923c88d256654c128428c6595a5848688a860962414b49571666a817d3311625c8192f12a2b4598349625a49c95615a5384893645460895102534c68610f232d4915a09b1a4aa98d0a232ca6825564354659620b33042f871142184658930fe2c432c791f42c56900ea669c83a93240c5196a2729e8488cb15a439290a32dc22a4ac419734fcbb9970ee17c478a32062fe58c9c903175405370a12ac284d509f53cc7)
(br 92
(k 8 18 0x2b882a3e264a4856ab62dc2ec931752aa53854c9f975415332164341762cc3688691a6a88f98e1825389b2162fa678639052b4664ae8ad2064348514abc847d2f16133c33c872ba08727247d7d18242c998a5b2626d7907d10a5d85d85d2845184f9aa5a84f85083055d604d50c0976638598ac9710b2524b0afa6c5050c0a969a8828a38bb52ccf0c746d290a590221966b189f1de55c3f9333544ac949aa2c6779762dc5095725a2a86a8920d54b49712b46c1f53f2061e4569620a3a5e14364d4b16631c568673369a89a94656418e28c31c5964c2e93525e0f2588c986382f94e3c8671464f81585db26194a385914f57c2b8a3a567794a206122ba9392665bcac8c15f45c44bc5f1664d44d44918e26a5188755414d09352c5f0455f5351751243e959434d9)
(br 82
(k 9 25 0x206524958ef2b24f4308d51025a45894d0ea5c4809392a64d4a492b2ec52ccb20a3482d25d8cb20a4e46910a184808e21aa558ab89326429c3e92b13e40c388850f62644d8f22b41e42d44050d2c2678d512a4145896608b2c4388458358954ac9693d25e6a8ad13529225cb786121a658308ea1628d8308ce2c82d4cb16612a4bd490f21dc4d8ad156264a113715a4f4a79390f20d66a8b31325b827ea787323e23c9a91b12a29e4584a880a7e3c996264568ab16a1625b89b1de40ca30e4a920a6a1a5d456932524358cb1e4558cf09929252c8183f8750b25d90b1012cc124cf15a0f22b47125412acc96910421a8086b4e44044293912eac83a93920657c7794f28c0f2092ac91b4f4658d52c26d4c091f176624b495d26a5241d44c880a924b4ac98152c264a30c2408958a593d0c25348695326a292ba83c8cf24655d7112a5648187f0cb30625c6796a808ac83f8428a64ac7942c3583a8922d25d8ab21c47d0531c13d4acab25e164b08b329627cb79031031363bcb18ad2a62ac9c9614dcca847c378b11464bc3b8e62f247c9992f10a2f90309521d1b08b1462be5682c96608d1648713d0740b25989717c9a8569b51a426a518a229aac8568d60671cc5995310a4e4a19590a228cab04aa024e4958ad2644acc18ad1e4c70ba86931c2e8a70fa20c61d5325a4fc328339472b22ec428a710622cab13210e59833a5e1e44dcb104ad1f2465bc428872064bc9b96118e5da3623c4905d8ab88f31c4b93319c9c94b26e352176638aa1761de39a3626e968638f24fc26a4fda92c45695d1032362365d84298e13e31c9695a18eae8978c72ac750ef16629620cbb18e51ca793910a4cc31c9f11b40c8b33cd9)
(br 80
(k 7 26 0x4887729c598bb11a4d4568872c24349c8850a72562ccd552c408ab16e5a4c882025a91521c4f88d1662dc1a4bb12b146a38ab31c3553d0c196a4545b91b16624c5da5216a11aa48812364c85a8d51369784f8d525418e6a96f2861f43c92f26647c538cb182828b1)
(k 9 35 0x6c8c1916a992f11a524499661543f96f09f9b25591b1de29e819610ab194869391364893d26a21c09b0e2434951664cc2c95d15a40c9a85d2c4cf20a354428358304598570824bc8190d23622c6792b1362ac34855244950d5414439692724a4b093d0c14ac1757326e54c534254ab6b45d5992ba5843b8f33644086caaa26c454491535a4245392521069a90510e256154ac8952ea5e4978c12365a44bd291294d44e4b33544342548d89694313e454750aa4d4d909f1a4409391c41de4349493926cae8869aa2cc9992d206678b99965888504d5372525992b15632cad2ec20a1dcc10684c19226a8b10f6214828792d24e494a562342066095a1aa9a85690e4f4b090d19626e598cf29c2b49c8304bb08a4342e84788d92d434129ad27e164459624d4d929219629e5996110e434428f24a41764893f1824d4779aa51825e1668a89baea564c10479028288d9462eacb860905292a789b2444288712a434569320aa93221a1aa4044789919e9796312f26ca6887524264b114b32c910695a420614e204c10d221c998bb29a13e6a90d244128869960911a422881176588434914e5591154a433c29c4d8bb22a20434845524cb92b15a5a4948992540cf4dcb792f2a64348d8950932c427cc1059996c9867b2e4ac5689b24494840c459224c82ae599221fc81929256438f20ea9e8a32d42d49493912a5243388d10a28cb708083c92d2b25248da960eaba8a59592ccb69320ae29a5a95d4f40fe5a90d21427c6910133c4188d09f9b227c468512865646787f2ac5b93510210e08121c8a89573c9a88d8992aa4548592d28e5bc478b76044b95a15a5d8819a11ac3bca320a354c7))))))))
(br 102
(br 177
(br 144
(k 9 32 0x4dc1641221224788194e28245ca1124458a316e2bca7895b5a8a846a7a5348695d16d2545348a9330a1314329590c2244538b7614124cf5243881dcc52c44289e8c50ea30a5886788b41427e4ac771164f44ad530ca8a89e98e4353903298710b434478a70e2254314589025c4639032d22c94a1225a8639434d430a8f9736544151f0fe6844694f29229447c912c21568591636c8190d0ca216638b71022142ac1dc19c8b27e2d4438398fe5087b0ca32c5ba2a2de1fc328b718e4781425891636cd090d18e1944288f14a578868658ca23e454775640c2b492a1222c4428af0e650c6590d0ab1ec8d8b711e5384791526e46c368f316a14a2ac9115e6845399e14e2664790316a1948d90d29231c4288d12a3a82ac4789522a30a5390b1625091b3826f4a997139a504ae9a13025e4389c52c233c4299526a1d53d0ac95629ca597d28653c5094127a1d4ae94d2162c4ca969304690ab19e0672ac53cbb11e33c8115d47c2048d0c571434862867a665e44da0a2c25649c9621375449991f2729a84da2e2ba5382ed372922c4828b540cb9073061053a7a1fc4dcb16142889b19e1d48589122e26e8a88d8ce1f46085896e458a988f26629cdb0a522e4286d87d16e2145291b0b12bc49052a6e46d0313d21653ca491f27e33c3d9a111e2dc5798e14a26c5b87d18e214488ca18e5c8678c7434c9)
(br 139
(k 9 30 0x29e54d3718a2544fc5e58920a60c911e6504618af07f312504bb29e8a8cf0cda6e5bcbc8c7186684c92e6a485d97219e5889ba1a19e455230a4a36624cc97d35631c4794f17260c9f90d2f2ab848d1527ead8679151233155912b53418a4aca0a92304619591e62eccb97315a2c4ad94d52c4ac56d4150c33d5d0a98a78952b648c7995f1029b92b504389430b25c4ac8a9a7e6a4c2863aba4345c9b20732d6a49bb32e53c379732b2193524530c34fc3184fd493cc918ad11e8f8a494f2ca2842ac9f88d91e33c588ad29e27e9ba2a2b66485a41d65c5a4c4afa1b2206b29721023645118e1b22e479a3e2ca0ded396711636ca589b8ee5241dc5d0771cc4dc9b0cf53c2e51f0d923e63af20bb53c3b92b19e26d0d4d46145692b15e1b21765585929e33c328a715e2b53728618c60c2de5d95932259ca594d2ba30c7754c614a9a46246478b909b0af19447cad0c553c505052e223ea494317f23e9598e19e29e8f9151629a8b7891a6e6d89a96f43539)
(br 149
(k 9 26 0x14e0da4145589908619cb582fabe634818db2bc29c818812864353f18e27e31d0b0302b595613c438ce2fe4590b11b18c998d99862c446ca70bb1161d94b1492be52c648d92726647d3761496149e95129a57d5308364c20cb747c1372be508609762dcc1a9237a194c9151244236af96227e524648c11223f8a18252be6c9671430764154f063b7a4344895f4e431c539320a705d3658528218e9c94930659c99bae14a284a8852a7236c6188d95a2dc5a8a7a9215a3c83f8390c22b45a8b7204254c1103236294910c7264670c752445b166ecc98ad14e30c5b8792363045249916237a6c8651772045fcdebae132649390bb18ea9a3e0e8c88b2afe60c9b94f21a322c29330991b24cd3915e0639322447f2660ce6c94310d2bcb08c95444e462cd917654c8d8652c215e648afa162becf8a1b1e9e82dd3d08b1513658526653ca596927213246d7d12214a648b48fa1b24cd5347c85041a3e18a42d8515a26c6c8910672ac5889f94e27e3188595150c306a894b15729cb38a8a9e21c1d8b127e818558fa4ccb90248509725d89b22a1ec8582466385921a40c673643c8638ab2042b44d86c865102c29610e21e48694a30a2ec3b92215a3082c8b920a2845a8870ab10e434d390527a1ed392661b2858616c431c20c488af23e6c8b515a454c30d93623a8b70d914a628db1822540db1fc23e3398e22c5b91b29ecc8af15a0e2294a6841b222b4d926618a5c8504c7266858612642142dc47c5d98e455850591942485da06584858b921a36c3a99229e13c5598f2ee1b2af8af10b59c8d83650b4fc9993d2c2a181fc991b2434b08b91f451)
(k 9 28 0xaf0ab2eda30ea1fc288c919e9b89b851192a78a08569921f4ac9732c253c288d908111e1fc6787d0ee59caf9372de264ab4cc29e81a8e1374fca09512a651cc78bb15e33c3e949624192a48ca1854dc9e89b27e9c89e8db42c26e3983653717642cba98e59431d7b04e5654dd3f2e257431d4d067a7e45499b225cd3f15e2d66c8b89463048a8b12662ec538cf0b88990d2074a398e3054f1516f431c429161b25ac4c93f2543645d8f319e51c60a6e1453d05794a31446975062624408a71422d48a8b11221f4acac2102ad85891523c18e53cd9192564625851515b4ae97129a176584a989fad6564a38a709923d3d40c53c8193921629c5897526656cb914127e31c338b50f22bc798bb0d2103594c92c2574c48b69723650d48c19d4b28604d9b2c78a71434f43388506ca6a4f42786913615a2ec64a8e1e45a8869621354f4c718a28ea49790911765344d8c72965c89a9435fc2b499179574cf0a896528e28c53a9252ccb8b11b2286bcabe135434638b12a6314434a72ba40caf09b0bb1565fcc714667c3383b15e15e2ed03141103544ad0a70c719e50cad57c17c6785da063b8144952069ea6e26e21a91ace11e26c6286714632c5b8bb2b62bc2ec3d9050ce57c3245d95e28c55961102314658b74dc679731031dd6f143292284bea668d8398c2a720b3a8e59451b46294428752b22b29c96f26e2a257d531929e85bae60558b716a294bb14e1d4950fa244288c91474e458a6a2e44f414ca312a22cc188f0fa54cb7915122a78b29510994dc3384a8c918656ca78b1106244478811729a96f14e56832d392a653d2304293916a254458a5046144145352b22e4c712229d5d1390674f54b03f98e4e43a8639b2294648c116233c4188b22a244538b94fc1b29e8ab0c32549f8c52ea414a694916a328a497d4cd1f))))
(br 167
(br 99
(k 8 27 0x30d1f28223e649032fe50c4a8ad2e25944e5470ae1372e5231372463084aa6a2a222c544b94ac8b8544909765049a92b0d22648b91f08b9769eb5618711625c18ca32be2b4b79050c221ca10b72651508f8992b4528b51763a8649412fe4dc4b85da562dc5a89523e2e4524c512b5a4ac895932ba8518c54fc2a24c91e09b314568909924d4af0f20832b44b89189b2e4a58b529230ca089512351c9b97f0b92ec51d030f622e9a84da42678918a315d47c9b93f11a264a0856a722726285198615a5c8cd93626e818568a32823229c8c545448c324c394312a569352bc2b46288b2f6454192584a6a465796911e55ca58b90c34fc9cae226ebf82f8b90552bc2793f4acd9)
(k 9 25 0x1410c908b12345c4cc8130e5d857a06242bf85da82a99511332b4d48f30c12a2a3857a7228e33cb09490911629999b19208b325211e622a9c85892136c4ccd923c4845acc93524e448cad1e69f88193f0a322a4bca38951763cc9c8d94cc54d0b29645d35176798650f225c2ec8116e30c338ad30e54422d3f19e264519a919251c9c94b47c12a7992134e264498db12e133284528b11361646d87915a1869f8c11324092f23e23e5ba560bb16e55c9a86f13632ca59262b4a893d18a4d49c89b2169f8cf11e45848d2b266608458c154c3255b25e08b24ca8840976272325330b133c4549ea461269a9054844fcab9e60cb5ec4ad572de23c4ad4b28e4bc678aba464843cd530a89b2998ac96e4a8bd8952465349f905132364568f328e518408b10abb324d47512b42c629b63120459023788708732426c490552bcbb08b1cc568650c51ec324a30931dc2b4db0af23d034dc0673145a88f146414c393f4840ce4989a99e264ac9210e62c4478af0af1ec4bca30bb36421c57936818b729a4e4b909c8db12a56479983292ab94313951c5a5031395044585c85c9b22c5511392ea518818ac8c92ba5d94748c1234ad5742c5456f0b11921512bd2b4fc4ac544bb18aa5856d352ea5a4cb9792562b6ae8ab9b2176a5857ade36d1705da6e5bcca94b12e574b09892f24bca089514a22c9f87507514a489690cf324a49394850d))
(br 154
(k 0 0 0x0)
(br 172
(k 9 26 0x9b2060628c14bd03282488a99b64f45941650d1b22e4829434e45788b14709140c950d921a5049e8af2723385c4a192233e9ca661b6b08aba1608f4e4b08830a316226c5593d15e8197f2168a86c886a728b88688b24636c579570914cca49614dc4dc6d88113d22c2c4a320a45429d332c22e4ad08192222c409a92c22c4b79150ee52486a420ad13727e15a8596d0c395ab393215ab089c9721b219e0f65795a164859471b6a197521a1462e45b90617262a465249098e27252ca393725e524ba8c114b4840995fcc73765344a93d19619c4894712652490a7e15a2c4608991225244a87328c99a3e09b9368195d30e2dea99152ea56c9c8c39155242a24da1a47c61d170d912a5789989b22c4bc47d1727248414e15624982a48588c11644bd0d1dc4cc40d155844f49b845a72568628c38a62e4ba88d0b926c3b9212926397627e0a51dc458b9484a695b2921372e4608af14a4346512a4f4810fa61cbd8972ba26e6590d18623c5c96928626ccb9410b948c304bb2ae4851712152c484998ada7e51ca5899aa68a891ae613716a454828af4856111f2b4f3)
(br 144
(k 8 27 0x1c45889e91f1394aca9999292459165888f2724346387532a1c4d0867294690ca1428283898a0b12bc628720a71a51b0db1164282948693322a0a4bea924a8cb93d5e44143154922a1f44289212a1568a8a130443462aa2352095902a888f951524c508131c34821d512c4a695d0c74e4bc88f9e65c8a69150ea172628691154e4294b12165e4910812a24549eae222e256a990305d9424f42a88b9620ea6d8b713d30537092194b085d98e17629c6799930e1549791f21640c6196f08319c3b94a1162bd0d1721f4c9)
(br 149
(k 9 29 0x1b2558ae8a4850a7a32448aae29aba9410c152cbb1621e46d8b714e2fe52c149174398c95fcc892321a595bd216292a095d0a5b7a9e86555110b57c8a9b22fe55d4d0b2995142a890a136254608b70bb284314ab1447f05242dd5f55ca88fec797b14d4cc2eca58c12665d45b8b12ba5051b11b0b718a45442c6c8be639a312e63cbd9332640174670aaa8865246bf94d0f22928298f1825745b8fe4ccb909b1866e46496b2ce50ccc8ab2a65d4ae9572d22960a224cd929221c3b86c8b21e4648b1132a8826d7b1514dc4145f12a5949e8aea82176c595351c2541751b25c5b8db21a97860caf91531cbd90d15718e57c398b931e5ec6d50d2ec99a7210a14e364648b163ca095d1561249baa639aae5dc8b87b28260c33855d492ee59c54cd946c22cb730e236bd8999b65aca187617646d7f37e076818a483992a36d2f0d926e5a4265492661429c92f09240d8d0aea7a4e48193357c266528c90fa4548189b95a3046509c9b28689c97210a0ec3c8289322e4a68c931c2a25246494122c819431bd57cae96725e45c1ccdb32218a20ca895d0722ac4b89b10e114289031b61c48a87510a14a50a7a20a6085ed4d10e114509150c1524ae95125431d230c522a3653921a2a25c8aa5782acaf94b524182a48871225d9813225443c8b715a236618b122e2926386190b07531c99863a2e4c8528cca9a544368c89025a4ae9b215a64831d7d2be57430d993564cc31d174e446c3f8812e51f)
(k 9 29 0x2362ce798c94dcb996927257c46d5729621a4589cab645465d1f14754c32452d3914b51cab857a6e5c53d13713754c378cf07619c579572e256856a86296859612948d953296254589ad182544ca90b2e25dc4d96115e56cab97520a50c97aba12f2a286a8228604d93232c4388b14623c8d8532f62ceb8aa26396b23e1924344988b2e6644ba8a722a42cbb98918251d572b64bc5d9610a525e5049caba2864f553115255232660af264919612a6434ae895106204608911621374ccaf899a5e5ecb090d32429229c3e961162284828952bc4090d286ab827299a5e414439611064b84598a19255c4cd2f5c43144bd3352c4e4c712342c4bd7f36c4f45bd1f11e2acab8b92d246c488f31365045d97311b54cb088da9228eb888fa964cd4d09b037af2634bf973176614d49a731218210ec28912e6a48a88e62ca8689e8d2979611510a11729795a2662bea3a2a2a22861769e85d0e66b48694b4bcc89712c227a9995d106454d90a4a8eb485454712217b46d3750414a9795b15a31cb094132422a4f53748c5bc91a9a8185a5371153245256513d5742ec9114b30cb98bd9372ca5686ca8211b4dc56afe1922925da3e26ea689ea862362ecf314326e2e4ab9152829181b29ea5eb88a58c724655c4f52f1871dc5bd0d4e517)))))))
(br 97
(br 177
(br 129
(k 8 25 0x27e5945888aa8229e455391b656419d4b2f233cad817d3f4f43bc55d3f12d53d35095a7e33cad9355dcb78ab95b59c5dc7b11e54c524aa94d2824f46796746c33caba422b2484b3b261612369a8b515619e5c8991822966384d54f2bcac85caca292b796715515e69c5ca7229619ea7a5a157484968af54c1629696f31426ab296f4fc2e617d4f27e60cb79532da564b394d3651712d27a2aab39050cd90129eaba6a36ca59595442b49f93d2ce4e4ac94f51c504ac96137e5b44044c8b12da56cdb21a0bb324244d92ba2b4df95553c2eaa094234221acb9792b62d4a98c5236b385055951c5642c2ac8d2968b906555559c5caa227e3c8aa8af29e9082755515521c589a74e45e4509471016646c8b3a722ed3d16b13f55c5354f4ad23)
(br 141
(k 8 31 0x13d0b54a44283b2ee23c489350ce4b49194134e50c2b6b385890254ccf9552864ac2f83fafe3145d86714911e439052428b84c8790774845695127a678aa8de0cf484b3aae2ce518af0292608a48d22440b2c29b216a94a3e69d2b3362dd1f10e26c3c86f0fe2b4588d913d6bc4881f4bb0fe2746c97b16a2453513d5dcc3aa624230a9eaae504918b3a5a2cea186151f56c4142523fa96554288bba8625650cc1a9269c919415fc3cc4189123c314a088fa52b789a99e0a08fead8af1362cea184da922529586c8760fe36460923256bf8578cf30a2f8539420aa1dc8f45c14e959324a88f87d28652cc48d499ea3857852d671729694d11e33ca489aa862dea085195148c1fd2b242868254bb13d1fc23cd92fe33c15447c3b0a219cbb94119e829a711f28c3045da4226ac9833a9637e47d67056a3e14433943132176ab8a32ee59c4f0cf09d3645d8de2422866ca2e2bcc7)
(br 139
(k 8 22 0x868b90a525426c8115a0be5a8438a61e63b8538909566088a8d909d36c5850116114c628b11433bc0f66d8b32b44a4b08d918a65c568fe54c5bcab19e0b14a42e8cf2464d44b4db4344a4568798a18e6a79572a64845592a15660ca996121a4a4a7a565787985347c284ab5244e83ba724044d87110e12a1dc911923642964aa522e42550d04f1de47c6790212a47c3b8ad24243494bb60fe2842a85b0c61425587710e26cb10a0afa4ad8d1612faac853877246564439290ef2bc908484959deb0894ade162254cf19747c2bc588b91022869091f09e52c2bc8753c2c44a94b24253c3388713a4d8925d833c5f14b0ad33c9510e0bc2184197613f52d1f1432c247caa81fcad2922d487564254a11290a61045289b05347d2114926a272b796541423c2842f36cc7)
(br 165
(k 7 26 0x808bac198e4843ea3e69cb08b8a9e23c67863851a3e56c67a525ac47d3d0c915a1dcb99395bc2ed412b25dc5f4b79532c256c67a7e24233819d292026eca99772a28689f9b62565bc2e6b7a722e24ac3b8872ba454bf9492a6c387d31659cbb94f17d4fc3390d2c2504ef15351c53d2d04a46397f2e65a4a48fe9f8bb50c53d35)
(k 9 25 0x59d3d05929e1364889c95a21c648952c22ce4e480a522524f48f172518b7894a7e868908ef33c28c589b22cc09d2ce9e9de1b69487795b2baa78ae9663646790d0951b6106778b594e2b45984199e13a48a7e27e5c4dd88719e484be92909d252b3a725784f45c50d29a4a4a311e54c67a8e2b627eb0aae21a5d81729f9b22844f551028d6727e2853d0c25dcab93a1b2868b387b192948398d909e08533c9d13f4a4aea9e2ba0b71fc6795d59c28d3921a0fe6da021294049693f15d4e44283f9b23526795751c29e5198f07e4e4908cf2ae5d98e0b595e9c9650c21cc2a29c9a529e4a4b29495fca182bd3955c2dd8f0c1a72594b596112a242c094e1b24a4b29495742cd15029cc52bcef15729a50c91890a7259480834a5a2428686caea504bb0d49bf2ce2dcb595e50c8a9a71715849495d3069e85349c95d1569e9651724345fd291bf2cabe84e4ae8fe34a6389c95d4f48ab5622a4a4ae8671722d4968c714a244491429f855d612fa594ae9670bb4a480857b5665c408673062e463aee958c78a89011053bca69551662042c4db55c604b38c94f45c9292ca574a7a6a1724a49083b8ad0ca2429e9290a3254ae8aea6a0ca5ca7e2524854f09148c5645caa63649586cad69592139e64c5b9b709e3cc3f9593365bcc784ac7f07f2fa2dc948ee20c0e4278c91222b480a6a14927a4a84f21d531461dead84a93d51c2567797248cbb07715a1943988725651c3c8908b28ca5c93d0b923c67a722cc1066042e87316a594d29590a514291a7a04a958b595a64c4a49592310221cac8d92ec2ec5113d33c256c2a6a40425291a8e2de484ac9851211fc614cf20236410d5526a295390b30c10fe298a313a2853f31d1f)))))
(br 141
(k 0 0 0x0)
(br 172
(br 129
(k 7 20 0x4fcaaa025f4b38a72ba2926796515e21a9c8869623146153f0a3a9e96a5e56c4fcd905da5e9e85f595282234a39752ca60ca697320a434ad94b5448a84546c95315e2cc9922e2c4678ae9514045453d14712d23d4d0ad922554b917d4e44e45a8d917228cc70404c719c5a90e172314a68c715e5da4612f2ec9c96125a2e521)
(k 9 26 0xef12a106398c10ad19453c8f0a32044fca19390e648840a8e1b6ab857a0216a484b913d2cc6c82deaaa7e20c80971286868519212ec2a2569432de51c15a4c92a36c9085a8f253455ca09821324d867aba27a468809b212a5183994a132428c28ad16a5746d92114a28d391550794e4a38a32e450c41976638868404b5182544a98255712ed4b0bb0b54a424894aa21e46097210d182a592d2ba254a88ad27ab78524489512ec9496f33c554a88679295c5210a5a5a6c8908ef2acb387794f1b6ab82c4db1762f69095e12129c304950c124c5283396a15a678a398a2bc6c8db1534f53f094a4225a6c85da721367785909520c5d50115e4f45695721c544ad84da962945887312940454d5710633c56966978614ef29e264918948f32aa4045b9464e46281dc519de5a8c2a922a69e8a883fa7a2949087329a5244fd55091b0ea385ba9628c27a9f94f24252c51a726389f9b22424f49c97618e3bd75023cef252a5a5e2924bc9c9672b62a65547992315a4f53f2cd1f14f15a27e9f8c720a5553922a15e8093d14a0c69783fa3e48427e5795522a204a59211ccba81152d44a8fe9f9222c44a48a91f1624f4c10f2106968b3aae0e8bb04ca7e27e6c8651560af15ac98ab2c24f4b989b0eeb781dd3f13f2d4c191f2863f86c92d0f25ec8111e23e36447d0131c132638489762c44790152c4bca59720ee4f4454ad2e6608a69610b14849693d55c50d670cc2cc9714f18e2ec908404c14a42ed411293cc3c8b98794e45552d0c51823653f0bb26c4b56714f1394a496853d0d2fa65c59957242799552bc490cf16155c9784a53950c8f8a7aaa28223e9ca961a94a4a98ab17231c588830831fc29ea1b262728f8c114e9f855ace23e55cf317d17))
(br 129
(k 9 30 0x14b1624394d2aa594628d91324145c94708715e2fa3645690e12a5d85f28ede99327459c6caa610e3e85a8b315e16a438a221aca8a515309124d0500726425a575832d652ca3951122364cf0489534045290d62c5446c8c52ae19e589d93962a2c299320a264439792ca5ca5e4f4ad849a7e21a9082c52b2aa54c9094910218ea587d2824f4479474542ec96983172524828a8a425046c94711e36d610365391832ae4e8c12ea5a4a595d2ca9793d29a544ad8c7242b9856ade2922b4c98bea7227a5d859d3969c2429a9922722e52f17f12f4e49e9b20bb15e57447afa3644c93916259cd3879182144a99692c25bd0145c1261922845799310e8695104297652cd388f1325c8d906762d2f20a484a68c72c24f4b78572b6454a30b106daf2a685899219ccb8a88cf4bcad9470c93322c456a82162908ae8b1454604bc8bc8ce9e84989f9320c5155974ac24c438950de4f43b8af2ec18e518b1166584958bb12f4344bcb936523)
(br 99
(k 8 20 0x2dc508c928627aa889682b56f28cae88359cc98219b62a23089e97617614a64a4227a33d151652aa5c557099155364264cf5045ec274455050aeaf69484a57b4046d86c89725a4054b15c36473043a96484b28d909e1bcbb18751d2b05193a10c298730ee26c264cf0cf2e53f051a7e5687b2d2604b69752ceb598317154c5d94926a3069c94706ca7e9585d8d88a24a495a962725bd0118b33619e4c84b976404a389eaeab9a3e08316f5f4bd95723c2b5010ae08ec984e95e4f41923644089917225c5a8615f42489e23e55c418af2f62aeb98be4fc272249831015d420d0524267823e4ea9626c438af10610cab8b79835ec214b90e64fc5294213620c9e9212ed17)
(k 9 36 0x932ae5d4968db12a304b39652aa4f4a981669f95117c1f9834acad85c9552724a51f13964c2729f95b1725ac869432a2b78aaa022dc16213a49890a52778431b233c80867893242868ad2b615b20ac996724219c918778f612aa185f45c27490864a1a4b4ad90161c59ca18762b62de919b627248d5707314355ccba5614955c214b79394fc5d50d1b6bd88b848cdb12a52455086478ad8d5a464ac3d88f2ccaf036c5525c95a5e2ae13f2429189f97b24c9c93509555c6d95e60c10d5b3260568f92f1bc1228f8db28640447d350b94bc9490d5cc47c5c89fa5227e6c89f9924bc9c8f32025eca309582c23642c8be95b063069c8d387e05f4acb905f4344856f32e252ad8b991e18223c911464b8ef03649492e5443145289126a33a725942da4b85140427228c9355469d2b3169789799e17d2ba4f5732aa154b78bea5662cd3a3e2f645c31297929404c596125612945d1f033a2eb789099e12222e8091f256d3897afe398aa91f28671494851a2a5fc95a7e2b41290bd0d32479a9651c12924c9511a2e4568710e626c418770ba14c438a8a8654c5d56b05567c338958ef10e314b49792a2524d28ad136615292ba5d413c6311a2944293510ebd8cf052a1a2e8af05521a4d45792d2a25546c92a18f2d286b4e97830a8697525a4ac6795d4bc8aa8e15d22a2a84092f2c44392d1e61d8be88715e25c1f880a56ab897867019d5b12e4e85d2ba33c6c9151822c412a5895e2a8aba5a8b84a5174f44548b97b4844549488692113a082428c12ca5552f15a2bc528869212c456c608ba09e2c54704f64c9e8de34e55c96ade2de4a51f0ef21a61cb494128e57460d3927a4b4c98f329a4545ed2911f484a19612de518ab8771572a6908a348cbb))))))
(br 101
(k 0 0 0x0)
(br 92
(br 172
(br 99
(k 8 20 0x65062a3e11aaaa72614b095721a272a88a891f08915133d2116f29a4fca98b345c2c8c14dc48c33d212ba5c4aa91f5e45448f95a1375450309ca462425d95f34a714bf96331a45c528a8a6e555430a328628cab91730e5bd230d615a8f97334e9c8c12962723c90559403d912d4a3e0f22643399ea485d89ba3e594678c520a1ad4713715a55c59891a862ed0b0b30890f23d86293612e9089ba162b4484bb0811711e4d908328c5b4ca947272535511712dd2d0a189e121204428671ec598af11e2342d49909920c0bb2d4872b4a382d45b8854845509f0ad214468f2132518b188315a51c9ca0a4fd29)
(br 108
(k 8 32 0x21d3f2ba664468b28da5bcab9710ef204b68a9a161363594704ba5228d0d13927c3bc9fa962963c8b1086a7254456a5e2a29982c262a7e4359512f15453cb8862a5e2c450cab2be18a4189f40c2ca91b4a12921c4088d1222b4608550871764289ca5e1e4249671628b828d851622344f8555344dc4dd4d29418aa8aea2720814dd3f29a8288b94f1754fc314ef15a8f84fd392962048692f55408920459857a9e664c50a3294b08ad1615c42b4519612a62cc5894d554554490ad5452d)
(br 103
(k 8 21 0x10d02e8790da2c52125a2429b844a1a0e29f93e20a484f30b124440c4849193eaa820cb12a21443f89114e574358930f22c84f9322b42a24986284f0388ca3c88727c14c58452a42798329511acb98a79034343cc8909312f40cef12111227cab09f1565696a0a7aba288711323bc409731aa4842d49c9214cc4d88ba0a294589661660992ccaf14a584408999e60da4489b05d20c5690a2a2599652ea1554f11225e5586d09258c5789093e25a58811858aae4d817c8bb064855514f10e2069095b2e21249b95d23e45c599752921125a82f9de488408672e68282f92d2522c42a8969de24224ac203f8aa4b4b1157224a50332b4bb)
(k 9 31 0x2ac27d211e6112166a78a892e0d64f8349362ae4843f90a2962997609f176295214cc102a892322e594ad94727e818a88338339662ac528492ec9fa5e1264844d94b14a2a84d8850ca5385257d32a4844f8890f626c8194d0852ec2892212e242498450d640c4d8ab0972247981c44ba520f6a889b2ca4f843b121211744b8a73bc124511225785787b0ca449712da08a389734cccc81d29629c349651662444a4ef0af40c3185914a2042bd172b651c8f8994140a609f4846512651cab0930a19564f95b2ae51c8ba0a52c3cc4f8a31211663994729c4b48b95a2fea789084484f2429493725a1643695b25e1fcaf04493258c5692d25e234a393707315e558b32ae778328a396a19c57a062660ccab95d29a51cad8ad2e645c8f8b32ec12127c47c81224cb973082594b898528656c9685315e2cca7aaa29630a9f9172aa524ab9032a248c9684f85da9e2da66c248af14c2ec89185634225750bb5341764f8a71145bc5d903296b192d13f55521040966264538779569798a6083cd3321615e6295514b4dc9192f28e29456885272434b710d027a7221c3f93327caa9630cf926798a709f26c489620b30a727d292aa55c2ad4718a16613e608814cc146558b120a8182450d42c18d2310d2064a4122868a8a06978a8afa10e249052be57456caea9229e54c829294cc4dc829992be29cb593e252a3826d2f50c25286a1629e919760b8a925996f13758c24d3f47c1de5187f27229e868852dcd5))))
(br 99
(k 8 22 0xd910315c4e51f0a35545a93510313f47d4b0429b2398949360e62864390333c19eaa93514a5945a9232cc52c8faea03d21c21d1f4ac47c94a8e20645c958cf1651464e4958ca21483043b061a428d752ec9aa6a4ea3e48c9588526e50c96842b0a2a255c8f9762aab788b89731627c1e49d33c21413e2e99e5784d4cf1943bc574cf09f2044b96a1764a427cb510a12e6784b93a2bc9b8ef5e42ed490cf1764d57510323e52a4208127c958bb13a176438510d91a45989094a23e2049916e2424e4819712563d9473145244a46ca562145686ca7223e3188f8e616347ccf20651c33d3712b2ae40cbc94726e4849b147242b986c94616b4acab8cf4fd05)
(br 89
(k 9 25 0x4e89e104428b51024fc969512161e4908a111a2c412655cd92922dc9488d1320de1062e93f091414c50532c44b44eab62524ad0b06ca0a14c408910ba23c9689f0908812ae9598213a3c8b14cc21a4fc17521314b525c7983d867242b184bcb520a56c2c90b1062144bcc53543bc828228438ca214a58330433bc4d50d364508b703cac66a86c936518529920822e63649d10a2642e8c933c0499929989a9b20de62a5e0914fc468cf2d65ec5089910a45d050cf0cf364a892325ab184152f2c64fc4c95b12e4e8ae951048a0a6789713a30450a422c65195e25a2944689f2c63cc2489d4bc579234bc2f37e082ba99313e2344856313ad381e84a4412fa978af2c627c4e8de0af2149103b13c2142044111a2444f97d086b990b06713a5185eca5a5e9584292d13a244518b6b3a42c9b0d5102074c112f2e62661d90b1825f44a56312152c518a604356c978c9a5a5882da408409469787114910648c99b0625e958af16d27c215212ea13c214910d523413c5196a274608438438ba62aa215e4d4529425d86c8bc8a308a2c4871b24d43289919e15eb59375442ed932fe69d2f1a758c69d4b0d399ead86c9574fc4bcc516513945d7315d2aa2c4629a72e65fcad96326e9186a9a711a24cb295112f1b21d8b10488bb4bca30af3249f89f246998998a32c245c6297334e908829514ad03)
(br 103
(k 8 23 0x18c8b84c8b125e13959c9711e2044bc7b02497631a1a12e0b114c4d4871aa1624b872332568930ce2244d87909d10e3289086552c16a3c8f321a364448871ec4fc9127c4dcc9a422945688f12e9998728e56c4883d29616427cd909f47c9f8632ae4bc42a0a06324c4c86f13e59c9b84bd51252909051623cc3d84ba8621c9193f3bc2a209d5455716a52d2f0a512e908aba6623c968af13e10621c4982f8870e64f88f102488498d3976318968d92b65249994722e25a15e97899a429a81b4831cc2056712152c2050508921c390b8a66126979470934b4398648c63282bc9d1de24c489471324bc2c84f91e364b388512e1b4408b51ec50cb88811765546c9470bb13a36458a5e26682896ade56c4d51715425e3cae609120ca89574fc324aa97f0ae9065796315151c2b5672e64fc4fc9f48d03)
(k 9 42 0xb10730731934141cd672ca959372466284849f09090526a2d5334e49fa525743698307b4ccc50da4b45897534e60c5a9552d6594ae9672a650ca89230b10f43153f07623c484830f2b786486920a4295b0510a1a6682a062525bcb290511e8b89592115a5543989925a10c2b8592a21127795b3040a69294ad051331629a92d2464f86d11e21cc195b3643152f2bca584ccc126a2c43680a68295516a5bcba9511621a4468ef13340c4c87910e498ad1712aa2a6959512d645c4390656c4cc6d26a1124e92f2bc15e4f87613320c8b96f2ae26a589b223c971291053045a8b728e135364ef12142c4851f25e0da3050311e518484a32664082ea588ef0f61e4518b526a214af0b798a4fcae975122554ab8a516a28d2125e52c8590328e2050d0608a31929993518c52c8f96324642c999aa1b22064990b2ae25c4291725e274778c910e52c5186316a51c408d526c4344f86a84a45327c2940668b9233550d1351a4798ad2c4a48348a59512ae20c3497561c6c8c3a9a19c61d8311f45cb8a5613752c4b9472861066c9332ba2848f84fa465182f98a09d12915496896902868a995e4cd2f0810a6324468b10c51742952f2ba28c4286926a9081022ea4260851824c4098a266544d509f3246302f88d18d470c92c4ad80ce6aa5e58ca192313e4844e90e45c2c4519b209e10e4cc2e82e94213c3ea5e288aa8c52bd0313504f1021c44287d14a2c52f25a5d4368630bd98a4b89f2c625227c8b8690a62c4a68632ae9096f09713e8186c8c952c3649b12d2ea518c13bcbb)))))
(br 99
(k 9 32 0x4dc9e92918905d40d231154144552115d50c45c4f4d915a5c4a684849ba2a948b5069028c2f654a48d92a64e5151323a86c9230de50d6d14a12328d590ab9123c86ca0a1928181d4c911a1a43c8a51324149688b9b24e8908831ec1d44e85742245513e3a82a9b21b43c98107256421a3aa5a4a44c94645c3787b4044a807348cc90bc9092916a4144a88511a0dc5b89f0ad1ec379b6b788297f25a4dc2d939286554ac8d913a1648086714a0e21ec6c8c114a2198a4d440459c6d9422d44c95520a364628a54ac1a4553249696d2b21e43789d14a2ce5750113d5c428cad06f36c62ade25a4f47b10e22c5bdd309d22a22c6c8c56ac28c112cd87505e27462b06c3a465249c8b326a24650d2b06d97520a60cc9a56cb845d435ec0a548d01132246454c920a5fc9c882a56315030db1469f8ae09927a6c8ad2922b2ae939252246575432f64d4575630c940c4549683d2061744d4c95d45645285d1b22a855c26cad2c6918891924a49c9350f6b381ed6f0ca5044593d37a4e49496d3024541544114a2cd21083414cf)
(br 100
(k 9 28 0x13922a4795519e50c5d890aae524a0847a2e2660b11cc5450136c818915bc1335748f2ae1545696727a33c4f8bb20650d351175f477899a564fc8a9492243e8b327a26c4794d10e45c9a8ad0730bc1129095b15a26c598999b64f447926124174c50ad33c0e69e8db2fa24236c652ca5d440ca31014d495b122427789e89aa2a6c8484ef14a5d85d89f10e33c6d89308f364ad90316e3bcb115f0ef3269191726a54c59933053242818599460d922e23c9e9162cd1516f14656840d0122e6d8ae9b8ae86c89aaae484489871462b4ae9332cc24cdb11e9789b4848b95734a4d4c98db2c64e4958a32060c53bd510da0aacf9652b627a568b109f33c2dc339762461b6da95b15a23d330ad08315a17c3c93d16254c6293e8a84f96f1464ccd90428ad36d2f27464c4589d17626626620b024f4484c529212111662ada08b2ed1725e0825981ccdb5bc2de484c530e7787992b4fc2a636d332923bc9a93f59415d4d45d8db5c4b496f29a214067315210b390a4d4ae8a1614c183d17615d214db19e2c5870c567410a6dab630427e6d98115d4cc5d9355942c4d90b34bc7d0a496d33e23c20a4221c22cbb26e45cad8209665bc15c4fa7e8aa520d92b6918778a32b6a082e29098a94894aba4e44fd03183272554ba9214ac24d350d916f59cae8990ce23d1709c9b2554948a324297897897ab64a4b193f142484b31572c62444e92126a50c8193936d0d)
(br 103
(k 8 22 0x1630d91592cd3f0e65c49992f26a5844d5052924842724bcb328661cb896f2c21a44f88310a176174428671e65bc419432544b9225745f4b789929225d0304f8bb26a274c1a6e4bc4194312148c79917206574b112122e8b8aa919331e6b695d0b14d422cb512619c428ad07212e3294909f9364c88ba5e1ec25e4c87d20a5989fa02225290951e627c8185d26a4bc5d883081912124b288512e5749c88b2942549d18a3064dc255232060a64f94312e574504f32c460c3649512e24c978650a519c22497ace18a7989d10a1ec1ec991642543644c87533e3ccb10ca16262858a060a42745510a5746d13725e908194d92cd0d)
(br 98
(k 9 30 0x39810555c932664a98310610e5da565644ad3912e0e6b79490930951cc528970f6818349231e64aca485120221c5d8d927c22d1706c873182224a489f0f69b9de21440c2544cd5312f24248c7794a21c7328420c9f25505292644c19590ce07327d210691165b87983e998508f626c9784f97609f48c959de2de1cc4d85a1622d43e88525e2551707316e218a4ab612f2c49309e8e66c84290e1e60b13ccef25e3a69585b8872ec45c799371362dc8b0f661c574a4654112959622ec529792b25541cd852e26642c4692021126c949584364809712561c43690314a214305052424bc6507312621c3d8bb29240c908851362dc21ca114a4e84a84e92621c329392921ec428b514a584b309c94314a14d2125e5f413c6909354c274ab90e176214b789711620c4d92a2c49104a8bb28497821c49b3e6d421d511de5bc4f92204192654c9592e05a3122093f1743bc399e627c594a51291a45bcb719f244149621de27295850a6e2949790348426ea891713a25e9693927e58c3d9673650d)
(k 9 28 0x20cac87d0754347788d05e59437806c9524c9a8779e61064b821c931e645c3a83993e16c468ac92e1bc25c831c412a256868f31c49796f1de4d89b83a8a61444f86f0be0ce3e94a03a5984a8ab90e5682c45713620c798ad244264b890320a45c8a8ad0f60b1a6658847a7aa9890a9211e498969765a43cc23d235040f6479172b224d430b312d11e8b9b21269f85da5e2aa1d4b112a2344c89323c4f8489420aa8a8b30730a4828b19de0d223c3b15a1666c83486f2ec0a6478b31762843d89211545cb49210f216a4554920a264574dc2aa6c941142524555152f61b68097d2a21a49fa560b22645b55316f3643d8569b6328604930fa12e588290955e45988f15a194166498b12422b8a484692a132498692da195011630c297f2556f13e694b884aa2a23c979b213e36ca10a10932de284598510ea162ca8e620c568148da116379650922b24f8692ed2930410312e9095322a2ec22c418db0ad4045d8f324c0ea6d872194524799321322de47b5a0da45c918bb22a1b69091a08b2b21b48f0b16055d0db15d1d4574a48aa2c845413d012561945da6e4a8959de2664f84182b92623ca187b1012ba6d89991527c9784fa421896052b08b1f409f5bcf33bc1ccbb4a4c121a2948908a89990125612a5d87b0ae4bc51a522567789e9e62c64ac8313312a4798224c9a90d2dc1f4869751221a49a9712ba2245986715ab089d))))))))))))))
(br 88
(br 128
(br 117
(br 134
(k 8 26 0x5793714248cc288112a15e48d731394ac528910a3a4e24e11ea792d2529d89d8872ce9189c8a589150d2b135274c30ab2a45647908b2ae4d45494e20c3698611e489310fa454538950951049f84b54f18c20c9d14622c558790a72a4990810af129256728912aa4d44e894a5a4e4c31521e45396a1322444585329e2bc9b0b501e88122c4c8b5314b08790535bc1d44093609b4ac4792e2728a84b92b26a294468791161f42f89b49c4a49d08128c5496e0ba2a49496f16e25c6188f2cc2dc498b3049a7e11628c4e90e29a3f84516a10e1fc9fabeb08a711e658b392b2724d44e50314f1242548195e2a4252618a655c4d9372ec4f889)
(k 9 31 0x1121864f4548635bc4389b13e2ec6484789954c5e49d1374d41769aac2186408bca5a4e4204c515511e1161cd4f2065743e89d1522b215f2dc97845a9e50d291291cc168a90493042a4af2aa2c25549d8a72ac204aca6e2b24898a4f45d87291209bab2554c49612249589d2ba4c454afa18a11eac8ab1662ed7506c5b92f0ba5d4aa8530ea5c49694d18a2a44a5810554ac3e93d0a94c44a4811292745588f0d24a8a694a4d4584af93102f08f246255530da2b240a9e12f5c52b13a2ac5bd3d14d286204bb95d13b2b220d4f2de5e457d732465840bd270714f45848f14615e9a8a72da949860a69714eca514f25235e29c51891152294a7840b0e44a6a2522de21c9486d2041d09f26a5543f93a24649d750518a94d44fca514c1021cc509551222998a6589485193b08b4a46089f1cc1d44689260c2949d16d23c4dc4787225e5b55508b0ba4084dc4789e176408cab6a1a4119ab2522a49e89d136295353252101634d54f13c618298bea5e64c2b93516a9586588923c4d49594729660cc90b55b43049595929a2cc9a8c316a5cca74a45f430d291824e8ad13f2ac0932cc558a632a9794f25a244538cb2d662851ce52422ac5a93518a2cd3747c0a9a466249d0e6908af14e2d4618ac92a2642426495215323caf91f2cc2e69d89d5f432d8b09d2ecb2895899aa64c49c8a998648c9391f4d44d49994b2be20495ac21964d449c91992a086182dcc92754709d91e2745188b15e2244d9470fe27cb38b31764cc9596140c584a098a26a54c8f9560af04f0fe4cc918af2dcc918128caa8a716a2ec65459a821e4b096512a2a49c8991561f4489314dd15))
(br 97
(br 134
(k 8 25 0x26c28c6d25a2448184c92e124228c512a2942642492916e25c5d8a110226a9587f139584939791362545293a0e411e8189525249c691995d445428c9393a1a4818c514a648478490e62646290319e57c8bab208f0922449c941106a796122e2064b4418a74d420d27093314235851392c2534c296518a244ae8b71e69585cc9911e146a78f316e13293a2a2942464c8b7252534ae8390948e2248aca420b2188b19e62942e6248d22744884991e4a95e1325644b4a312e2444b5350812744a8b8aea13224c9495e5aa7252cb095526250caf87f2b20c4ae96315948423d992f22b29184c890922938969271244c4b50972dc2964b89911e1b52914129a40c9d05f09510e4b44e8991311d43687115948456539126a786b2560a624c489393145656114e5789192916e59c9d8a728c5642488d22e1749c82d1565b44e89c94a26c148a32ece5)
(br 139
(k 8 24 0x95856450a7a59c8f9552ae092a587294a2426d853d595041e4564a791f2aa728e920464872976b784784b9825344ec9e93929a818db2ce0ee4085f04793927a59c56ab25a46093b2562ace519e504154bb192b082426d87916a45405e394ac91e9e92f14f254aa8a703a104b99670dab7840c918a64f4a188322a2ecb1891aae49c7981d082b092b2bc648a128220c20c95a465789b0c61b49791f1262cc818951021fc4e491a4e4d42f87290e2ac9d19313912129aa7a5e52c9584847292e4ad3b07f23e17c3a92b48c554c9139206b1847957505530b192b2bcb6857848caf6bccc8bb3069392f28213aa58c52ca10cb485a8f24e42ec7705685791e2544e86913c4ac7f12e09e1189a96f6bca098314e52ce51821422ec930af3241ca1d49a92e15eae87d32a1fcb696336d29)
(k 9 30 0xb783a94a51a9e21c11ea796a1a41cc9914733c3f96b25e59c64847a7216aab86490214f534ac8a7932262a392f27a59c408a326a4e49d9ca19e5da069183325d8539cab1a520b096d2822769ca062ec408c92522552327454c94a9614f2761bc1d93516e23ce513a28c9728616528255c988812ba3249c8871655850314f4a40ee8f8e54d469d7b49c12a5643686f0825cd6f2c2324538b0a4e5784b85aaa66644897513a1764a56325a55c9d8af2c25ec93a5615a2ccab16f2963949696327a5349c84a97616f14b40d4f12a146728a7ad20a6af859afa13953c771e626253d2f09747c4ec8f94b2864d5270db26c5a53d23c1543cc51ab262454d7d24e1249a9610d21ca5d92b25a4f48106904a9764ece523e2d451895a06304ab09ca9a29eb08ab1e62562d2a7a762d25bd3d13b49c9d07d0a7a6a1bcb7975584608af07536c2048f0a3294598c52a664814d270c529e14636caf91f1549785bcdb2bc12a5796126a3484a8d78e51a4bb13c146728b51261689b1634ac58c8f94e29a4b49388f92b5f46d84b98a1d46493552c24e9a8c50fe36c5792b1f43145d89312e1a44d93927a534c58830da2bc6dada94a420c1141276a789d40c2f8cf13d2724ed632aa1fc53cbb15e13aa58569b6146312674bf9392fa5acab8cf12e1fd0309d56caa94b262a38485534ac27a81abe2c62bcab0a309d2965da3e23e1828196624223c9aa4e0ee5bc9e94b2ae57c4e88124e2ccb48db58515)))
(br 147
(br 101
(k 8 23 0x245611fc4ec5843f90e5bc5295f14223d0d16e0ee2748f96611613a3f93e15a244868b71a41460d24789f4ec3f8f30c62749495215b23c4f84589e8b84a5212de55cb993328656c868b715229427494abe0a6598949e645c5097609f434454d511e2ec3486a93a504968a78c54a4294a90ad8ee2ec4358f23e224a792d13b12157c57c8f25a53d6109d4a44b4418fe9a81050d2be1469f94f0d52241a5210a311e3f91f1f413c4f8349764a45a87b91e8bb92869612ca4b49e9990be4d41c90b0b61462cc9113b18c2447510d1a748c858584a34fc8f886aca27a6a90e04e0fe4e90d2be4f81f864a76548459e60f716a4ec7715a5bc9e94310e27d1708721a1428b976c382993d1122b4bd87716645cab07f0a30c623c870ab1dc4584794a0fe5d8458ab1f42acb31cc22cc1)
(k 9 39 0x26e1d4609920ea4d52910e182b095927c3693325e4fca195525a594a091522e40c3c8870e24dc6098a0833142a93126a5044392b26640c568a111a1e49b9ca18c3045b9311465487705798a40c9703895e0f826caf15c324a501ccc121628d293cc1ca3244a8b72bca386b0aa18c568971361dc4f8a523c5942fe9d95f33e40c2bd4f0e62ba9992b27e52c2bd3d15a154a39922b24b85b9ca0ea6094110e22a11e3044f8a51521425185f3242ba5798a1dc7986487f1323cc9b15a4c53704842a892578410d20466087d06295e0af314a387d0b50d0af15c5b4730833a44d4a32824c52909b42c8b08f21a4887290247c14a9b8a098a254978242519153250d02f15421c9f16525c1415b49e8a32a49aa5214a478368c51322549b8a556498818a4593b2a4479392b22644f8571f41c42e89f3944349108f15a6086496e5981590e62b8510c625c4f8a30ba21d2122c5491523e4bc859170ee4aca396f13616e868484af3cc5288126a5a89092d2724a47289516a1ac3f8830e625c4f89114a5045184d95e4e8204b589b0724842bcf709225c728c13144c87ba8e2d45688927a4c44880e448912314a08950ee21c8682727a2b43e89b28e20559043952599352ac484728b512a10e28c4da6a2465289a8a545c324f30c95bc9c84a91f4a4488729565d82244c83113f244ab1ee1a4218550ab22c3c8590da2045285985514a4c49c8991121f4489462544a44a8811665844e8692ae224b48912725549e9410f30458fe4d89507f1f45984ea5e50d1716312322ca19592fa4350323e1662aeb185307f13e8b89e88b40c27d232662469788a9464a5352ec4343a89716629460ca32565b85598a304d5))
(br 152
(k 9 26 0x4184dd4f29a4d44e53d4841574855332c5187b96e3946d8a093f4b432d7307322a2943a94126a42c408b504dd0348c7285652142c9f9352822429792d0cb4554f0bb13b32c85ae617630474899104242a78b32e62a68192d29a2ec8599e488534ac8a92947284fa2a4e46d8b71328686595626e2765349c92f484be84122a3ccb994126a4341c4418f312327eb98e92d650cb792d25e106908ab1214f45399e5782c64fccf25a5347b865982166478b71caa9860a6e2ad1f13f3ccaf1765f42a55312d1244b88114f3a44c8a71661324888f27a32c728a310d15e264b51564385c49a88716a4fcab4ac086ab28a85525e254958db24442cc11151769c82a8c11764d4248691022cd1f27a5a4d50c123e2dc438818f733c6595a21607125c4d4a913b2d28a8f312f2ec26a86a4614a9c88691e2b41749912314a9689192142c6a99e1765b89a92f25a7484c96a394518db2064d85d8ae99e106858b71ca36c658c123e4cd29)
(br 157
(br 87
(k 8 24 0x1293cc5287997348c608e9314978890a92522952b1034dc9993d14636c4782a48f04492a2fa728c527a4ac47a525342dd0d2d6152528489b626d2116f21a4851709e9372666093f2565a4a09392ca8a93513a22a0da86808636a1aac8868ea282b683a8a336ca0937454c29652aa10c5491e0754d5610e648c99903079484368e936a6242a4354d4b79411f41e44346b1521524794a22a27a528520ea2484789b1521b49d0ac9414549594d2ca5849993d1524d4538a55cc27c4584e96f2426d8aa2824549098a2de2ba90a526489e8548729122d5212820fa9c92d2524344d9352ac324ac92f25a2a43cd292e6574418458ac9e655c55d2114e20cc18418f3454a181cc458f31c4970c96249687995748c5640a52326426450c9b1ac48d5d4344d44e52140c2424d48aab2244ab045d632529a93f25e294ab92d3a4cf)
(k 9 30 0x968b188ba86152484c51167b8a7a564a45ac2a5354fc116314a916c314869292ba4dc47a4616325a23c259472525490d0c6a58a19aa17d25c9f94715685848cc50c53dcb50cf2cc24221a5498a81891937252534969210ae4346a9b613207925d592da1163482e956244e5097163354b713a0533148193513a354ac85516e648598c509f484ada424354b23e6589b2561652823995917421d5712b18a748570cf23c4d57d091996999371aa296538ad22c23c538a91668185484d4a91cc358ad11e15c998831aa564970cb36c32c3493a12e5b8458b993f1b661cad92b20651c389352a42a91f07a23e998a732440c1748b10636c449591033247488f0ae13e9989115a2dc6a8a708b20625cb516c2426593711e2e64d8aca5e3546d8ad25621a5b89d0a948c50cb526616e3151f09729c33c504cb324f71ca52816127e9089d26a56ccb05325a8694a4dc32c752aa3945a91f0cb35448d410a540c9783241183926e5294125e4b440cd51ca5549a8910de6d88f9d229c1926aa5213c53c90a2a25c354b7156518c1))
(k 8 32 0x432ba948e92d61bc1183920655c48814d3f3149c92b2aa4bc24c81a6e8b94125a08b11a28c3a982554a196b25e36c729732721c40ea59c7318a5ac4989b155210ab88f45c6296b28628c4d8f32821f97d14a26e8a9350459374d423c484a19b68b92b15526a154b7a460ea8a89f0da3141b46289226abe84f92114650c979654a4b99920c524c9a89b22a2526d90325c4a44589920628c978710964f4969390ea1469196f1e65acbe91514a4d44d96a1292544546089713e4b49c8c522c799412de59c978a90a922a28c4fa6a2526d89c9ca0d21bc3b2dc12a909031d23ccbb02aa2a45c64c4b95d4a4a18f32066784e490a5e40c8a92d26e0e295867a6a116918918c96245b82dc949372b62ed235741b44f9461ee4784d93218a4984992e252574b19b686828cdb11e2dc9d))))))
(br 116
(br 147
(k 9 29 0xc10c141427a264af8830e6204ae8b312e3648f27e2065c8af30c414c51414ac4e91f1474a453ccb1350b34e4928af25220c4487727a27c569551361226292b05798a7b88b15213e6589496a08732c5286f2742c2619290de22c4a4af305170c118a5b815a948a515e2751726e6d823caf14a5bc609751225f45c8c526e4cc5194724a47c5d99228e27e3bc3a8af0734d45d88b0fa1824f92b16a2dc304db18a176314a95849d89aa6e26e2a49d96f32c928479921b629e6186197627ea585d9362c2b689f9924cc4fca7a8e2ba9d8b796d0fa9ba522524ea2a0244810fe659462c24788b13a11e438b516f45c948ad2561464d89b8913142049709b2dc32cba92b2ec1469a97209f8a6598a912a574d90bb20a584c142cc88732aa3dc8f95b3325742a464a6a4bcbb28e22c9f89e89b45c1f4b0a2a10e9689297217698877a5227a4789707d25623c488a930421c64a460ef2464a4ae9764d44797b1162e49f8c928c5a8818b5286204ad9551172aa9a84aa2a4b450d9310349451cc92fa4c44d52923e618978959864a4648b92061dc4092328e6284d49110e11e419430a528c45cc332d1b)
(br 157
(k 9 34 0x1592ae4dd3115a314678a9192534a88678c94d44491f2444388aa7e4144e8569564bc28cb92c2146948ef20e4ac96883a4627a4d49b8c945c2ae3249d2563bc4f8a70952a4a390716e2a66289f9b2146365291722525a88aade414978ab26c173454ab0ae1bc52856467afa56c83aa62dc47853c9f0820ec2a85720e56cb898b09255448a6a60cb092f25a27427c9289ba2a4acb08a998a26e5284dd634d45a89d11e8b84fc679164bc4e9921532acef1534140cf2de9f86f16e3244e93e4acc18ef20a948ab8aba4aa185589525a584649294cc5bca3115048a2a1b43e84913a648b51521824f8b72866d8b185920e24ab792f2661b4ad9512624a4519725782a53122e1b2928454af4ac244c116a15ea186314e2dc5189a8a532c4ac9b88113a42cc9266272978a9a5a192564a692d26e4cc9795126222e6c97206495e8aa521612749a8d91824dc5c92b25291852a3e7b8a99631b628c3182549492f25a6dade3bc3bd050925842548b9561dca58b91022cc8f92330c48c5c8a52825442e48ba6a51c829250478c110e91a7a0c545c9b8912fe4d4649512b65789c93d4cc5d4928d94c445c9ea5e30648d2b0be8ad2a66188b3161825bc910c316c4ac711312a44e4489b21564d853cc3136598558c5a5662898a6e15e6489d45503)
(br 152
(k 9 33 0x17223c5a92f2a258ccf2064f4a088334a57492861aaa2b430cb8897a822c68188195748c48c8b26e26aaf88f87d33cbb0c325c5185d9ee4fc65c2e89911e48c8196a1b25c828c5d9b277a363064b55912f5344dd4710312f654a397523e2a4c105d98633d050504545352ec4c8a746c6190327a23c2388db4e1265c93716a26c968f719e53c9c95e02d4c34ac4d96d2c24f42bc8b19e5bd1b08d9863a88f9722b4ac92324a51c9fa521262bc8192d16a4f86c8c12cc30cb70af8a546c9f91f32c186609b61565bc4d48283e91f54cbe94b12627e4096f16661840a660914cc8f152266584b599e0293040a69a95e9b8458a910e4cc3e8cf11e1164fc60afa2bcd914b0c34fc28d331662bd5912b17633c779a72de07ebf8a32661dca58812b251c568b34a44a47b8b51565bcac8a311e4d81cc1525d99e9a95127e1534accb8512c24f49f9862c67b8779822b4aa96f46c30cb70959861865a93536c15227c6d97d2d65bcac91f29e489968a8b88454af8f7244a3aa61372453506d8ee9293d23e1433046da562a658c870204b31b6a794327a4ad3f03e93545467959152534ba90514a4dc5b852a46b084fd6114f54c9b048a2a4949a89519e47c5187d16a21c6595627e3dd290a30552ec3653f2e50b)
(k 9 37 0xb7a4a57a2e26a58ca589b2aa3dcd926628c32447aa68b89b1b24b46796b13a4bc5c9072862a44a8ad0b183ea2a274af3065046092d286254478b525652c9f0c628c4087553c26a4b96624a22e4f49792d256494af40ca3827c8a95e544948b310251c51a0a13a16327c9295528e6c92b42c1034d48589d0c26ca4613e2e4b70ad29e8f9162543a8cf0c620c5189b0ee4f4549631562744092d29650ca694725e2cc918918a79928194102aa6a58c3fa1629e8f8ef182414bb0454505372aa23c5c94353c5d93327a4149692f15240caf0ea2d49190b23eb688b8b30f748c1465c8bb2560f44888b20e9a8baa4a19ea0845a7a254828a916a2dca516f2c24e4db08b8498e60e6818492bcb18b714e41c6d8b304a4af53c959364941668b9ee24a408ab21648c8f8a914a628cb23607519227e4b4a59554d51715a28ca384f4a889690281a4622a828a9a5e0c14a44093f4ac454819761b25c84fcc98b91464b8bb47c45455c9688312a1dc3f8812fe52c4e4408b54fc4e4d915a8b894a462e43bca311f20e5d848ca892226a5792f1923049689297651d030b8a0659ab246c2a645c9f94f2aa9a95b04887319e254aa92b22ea9a4616740c5b9511769688ba0e50c2569a8512da1dcae8cf29657caa9432de16a4b51714148ca39050752569ea3616a3047792b28e22e0fe8d90725a0ee26c6ca46315030ef1365d8af5841851dc6088f2fa2b4952de564ad9232e62a2a594d20e53c9c93d22e4fd1f0bb10345c7797213f454b79462724b4a594316a4ac9a88336c48c9a8ad93d22e50ca594f36c578bb20a0b7254be9230864fc4fcdb4ac5ca521824acb358cc3))))
(br 108
(br 152
(br 133
(k 7 24 0x11526c948e24b44394112d244154a395f25a2be39ac60ba5597625256886ade264166a595d25226a5bc9b33c26a6792b3dc4ad331e605fc9b122678ab3268a92b4fc33486a4e0de27cae8ad27e5182cc9f1566089a8f71824785d92b26a5285cca78da0ba0fa114d78a64f886b065b44d49993f25225c799434ac164a51252b4b9)
(br 134
(k 9 27 0x13e15627c8a95e1d48191b1524ac2a4ab1c4519950cd4944690649c4884d49586a4bc948958ea21c4949488228e4dc95a2a2564a451d155ccbb05d0b88cf20c3599a3b8ab96d26a4ac1e8930f20de488949354545789a82a2a41165d8af27c26a388772561e49c8911264688a8af24a4ec6d0679251c4450958da3bc3187312e0544686784e27cab26c22a46c9299e2bc991712526549788a95e0ea5185793e15ea68870af2ac4c9420299062363a8913344f91e15e20ca388d853495a5e48c948ef13e49c9b827d3524620c97a9e5788728e2b22bcb7963246236d795122a4d88d8ee256969760af27c9911e4a866895a6a494a688f12a27ca70778cf1ee5bc4f87926c4892f27e264479392765983c83690618c0bc7114e0da4d8959572b651c4392f114508ba94b11e094678bb23408abf94717629c41a4a5c813ea68792be0ba5784d2e4ac88b1422345482e92a0ba20895956172518578d20f24782e8a6a9e1bc1687f25651c9103a8955345492d0da2ac9d95911e4d8818b925a22c8d93b12223d711475845b4770b91262a4299612b223c8714d29ce50af1232b272897827a4e5b4af93b03e2bd290e558c40d711254b43953f0bb4d457c9f84d8e54bd1b06f1ca00c48ccd3162bc4695f1265189d93f15e8a858c4d53f14c2182f206164319611665345445357324a4fc539ca246494be9351dc4952d0418ee8d8ba14f54452d292be49c9f91b22a4b52b12b32a454ac891264c3)
(k 9 31 0x12926a4ec958932de1f4ba8a70f22a6608ad0ee1869f84ad6314e2b4910ef0ae4589a83b9565485584b9865982ad2721c25c608439762484a4ef0bb2ac59a6e010cbb132248931de4fc57a522acb79361de30c8f13514f1747984591e26a2ed2918627e5799e0fa09a95e4fd5306d1e655952154a08790ae12677854ade0734d5373340730ec959270732a4669761bd350fa3cc4d52924a3889114a28207f0532bc954d4918f31354a45d1322b4478c884ab5a1a44ac910fa534919992aa2a4378a510e264479711367784d52b2e42a4a303999a5c4529291e623c5692329c3bc3bc8b09a99a578a32522b44ab4e14a48ca593d2de3bc1d52f0a517c24d2912321c539a712223c559ca15e26a9587724a264518952527b82e52313d1529a8ad1ee67867a7e16331e959152523bc3bd233040fa3992d1265044ace513529a28d1f13d5845f52919e1291cc4897d0ea334938514bc3952313d5bc3949b12b4fcc346c1fc1769184d8ea69c6789914e3045685c52f19e50c2b87d15220cb799a244ca93f46c4f52b15628248c4d89927621c569596443354f08e4e44f830cbfa6a2cc519a51825e4ca93b2ee5bca793713e4cc9c8e61332766689f25651c598559864e43797f1de53c4d53717609f5acbf99e1571cd1b454564ae84fa6a9282b53b2362cc4a89d9862764d94326e4bc9294d23c11e2ac9a99b0e6618a908e4e44f93b29e51cac82ed1b2b29b8b339430c5d85d95a15c6692b24a2a49d89713627c598a311e5284bc30c7f13e13e9d89a99e15a53a464acb91610c3534959331464fcad93519a494ae93929e1f4a189f1725645994749d03)))
(br 172
(br 92
(k 9 29 0xa30aa09d8a641c9ca1a2a28192f0555542454710d2aa584a18a51022cc83050c7b93e9c88145c23c52917575251172aa1665295115307486a5a10d5bc14cf72d22cc9794314652c434a890760c3c9472ba4cc4da521761732ec22e5da9e4b49193355c478a51460a6778388161020e9af1031de0da20c0293305f3bc478a6488228bb18c20c245391048f82ec710f25c4b18a52aa5985284887f34225c419792ca4fca8929246434578a624e8f84ec5340c45dc527c0da2ec598ef0aa245571465e49692914a27c9b11729d3508ba4a4e4a88a31364fcf312922e4945195711a2444984f94e41c5d95a07f15a5585693653c9982e91e0bb15a2996d2d61244988311e4f8478872cc2ed2320629c618af0ab13e29c9f95f0ad3dc8186f26e102494439371261447f06d2ec27c490c323c1862e8ad29aa783695e29e5cc6194d15e34a2e091584948252e64bc4d9461569c842c910da2b4248451461a49d9390a2134a6a0e09f41c5595f15e9295527e50c2694d26e1fc479221229386192709a4b45112d53c1283d08a29e948618d221c9c8491368685685d87314e2e86f2461ac8190715e4e4348aa05d49c948810fe0ba9289310e0ba4f8a7a4629e8182e8aa45c20c4798622e7989b15a3c89396d14e08a8b939294e5)
(br 102
(k 8 21 0x8f0b191629c618711634dc5da2e22e549550a5a6e9a97d033c5688d23d332461f5611174fc1369f9172864dc538bb0770e249cad2c2554ab11713f22d070a9a46324ba9432a25348b92f26e49c6145fc8149422a5d88319e29c4548f2f29a84894724e55a0626e2ac20d3542c24e13958414a2a7041b57128d6320c348a70f26a414939114979174d411e8baf21f4c895120e51c1760e47d2a21242889c8d220e3883b8f226424e2edaf30655c4893b51c22c3e9361864082e89c89914e228da1611f41488f14e3241501c48b2ec22cc928e1289d8c8a728aa4a1c5650a24bcb684932a1343482d07201453881272054488ca91523c4c97d5550d)
(br 97
(k 8 22 0x8f41c8a89da7a27a649752ca8b95115140c23d390c91532ec45cf330a166b08af28e929551250488835845d0e21065985299228caa91f4d44fc81881a4abe82964a8970f2574a693f2c65944991527211e648af45c9a8a34a40e62ac13c3f8af0aa21c3bac223414825c52d032722945d2860a62a93d0be54c5788d23c204951610922644a8a510411eb081492a94a2e2cc4d9ca27e1631062e9672869a849a464bc949252aa1224c8a306d27e648104469512462e93b5849f94f06a1ac3488114e26c3b92224a5192907f12e4a8bc8da4e4e50c593b5842292f28e654ba9551361f49a89520e28d2d09692a4d49495524a26c3e84322a5d829e4e49a976968e205f0d8b26a78a1a0e8b8b792f25aa9892b4624ab38a18a324abd81f45d2a228d3f05d614245612bd0d)
(k 9 27 0x48c731291392ba454198f31321e4488935bca192f26a26a7b89692f1f43053f0f717caba2e22e9b87793612a26a2de454bb1c4255791172444549b13532448d550913949787b9462650d1572524cc9691e07b8ba6791504599e4bc8f933064a16599072061e48a91e28c13523d171323cc9991525e28c7292327e57845ccf10423c9993f22a60854d1711e22a4d97d23e3bc9f903166388248f71462bc7787b8e694833c4d87d2bc1068a8412de2e8f725a4bc22c3dc9f4940da4192e0824a84792215e4c94b20628c26ca712539459a1a14a26c868b315d3b04b855d1720e5bc8691e2167b8779e640ccf1461144a85194e3942e8c120426ab19292de51c978551de23c408a90af4fc9b90b1ee15e4893316647c818c12ac5849f0e21f42a9331e62828a89713211e6088692a1acaf26e0c153c4c9372cc2ec86a162161025d89922e17694ae61662ec6087d28c08d304532ac3944a88a91e4dd3d0519763b85f4ab2b42c222aa793d1c4558e511e42c4c89495a21a9b90e22a8f85187d1828189192d27a2b48b94a0be2344a8a30b34949d95d27e124728f315a1ca2b85da0623c4c8ab26d27))))
(br 148
(k 9 34 0x61a2eb78a330e51c6a52311741c8f87526a09e9f96506f414858279172161868297218626a5d92321c20e5d93609f3944d486986a585d92350418657a2a1764dca393d13e4b4a092b2964fc27c69304458778e526a2e485a66172434f70af0ba45445c7787715a394553240aac891f2c212b2549a961136284379760d29f85da1a28c48c286a792306920cbb15628c27a9198228641d7d0553244785d90d26c1924d85a5782bce51862acb958c2e445499939236264ae8f71469184b0c324652c4d8a10f24b4b298f132274478f717249881045caf0eea78ef1466084aa8e324828fa12d43430c9996711e4e49b89b0c32ec56a2a0b797658d4f0de2b49589f38a63c2e8f72663049517247c8591b28e186828ab5b40f725e5c88f0e657c4593323e42c4c8a30fa21c4d82315a6654f2da4543a895182504649172cc4545f49526a28ca706193721a8a84d4c3254a08f319213c538ad33c928579412a621a2988ab76192d389a8cf24aa18619e623c22a64b0615e9793d06485d0fa20491ac651d0704da2aa58a59660b796311e4098622c548b313e518a38c93dc1ca4d50d0518ba2348388f1ee2757d10748c568552da5c88aa66172828b6a3e1ee4fc1ca28c4f13658c5696d256414b942c454c14ec2ec3cd152722b4778569ca21645c550a117446d470778fa1548f90b22e454455813249e80ba3ea1a45d850af30a434690919860d22e8ad0de186a38ab18f2cc2645696d21c63ca095d11e3e92a05986f4344f17d42c5691b23e4ec9195d2e42a44094128e8286191520a2ec5ca6a23645c45420c412bca087d2da0e6598ad30527)
(br 156
(k 9 28 0x2ca3a8594a09714544348aa1a22ab08b313e95a6a28cbe8f328e2de8f89d58c505551354b447ce508ba6a8288b97240c5843bd4129a41ca39372a23dcae8b94cc978959150e55043dcaf4551727e106bc943435351e651c2a69a8ef4cc2bc498e51721065489f4145188b96622e26a86986286c389aab61728185e50d0bb14666a5e22a50497a0e22aaa89aa5a20e8fa9e095a1a23c5192f4d47996d28651c4d52d2823949b01fc53d372a62e8a795a186d0a2e2a68389d13723e4bc968b91362cc4f91e26e1ee2b55320e27c4ea5628c819332941cc40c26ce516661845a6e3cc518ad48c9288681bcb95ac23d6116517256c978a919a52882afa51c58c4b4a32ba5a4a68b33022747b8c32fa4acb2933161415351171172e48694714a818534aa8aab0226ab9a1a2b6d09432562b49e9472c229abe88688a15451d2512f40c5296532426a2a4a39332f627c7791e40c958ad136554978cd2ba28c5d97d156a08b28bb4dc2745ca4647d270cd2fa2aa0fa4fd2b24a4bc61a1a19a8389f04ad0d10d4d4645151351b49984fa0e4bc4549992f24e5495e30cc910d192256a994715a234e508a92e2964389b2665988b89691e4d4a50a30c3434598ad274918b7a3e0a3a1a2cc4b98645c5589596122eb592311e25e48d7d26a2950310d04119a30d611de2a45989293653c4d52d26641c9788ba460da81845d2526a5f49194a47ccf10313e2a49994725e2568a91741456c8690313545c40cb7a462068385194a041aca8b841a1a414839473944951f2e53b)
(br 160
(k 9 27 0x8a8969570c94ec43899122398ad03e9924788a9462745588116640c8591b0c949411b1062ccbb29ec082564897653c478478ab2cd9526e14223c871321562cc9f89f2b432485829a0a1744c88f2fab689d16b25a5f4b295d22a494c0895091164494b0ae610611e5985d12b2744ac95644494918ee4f42acad37a0ee2b4478d2608598c92362c25d892a5640cae9372da4147d0a19761769e93b24a4142ed0b2943bcb792f2062bc4f88f0a32048593b1664144c89d1564da4e136294a70ad2e258caa9231e62bc2bd15236276494a39326785d9351e650ca3840a2a414aa92b27a4bc29492a5626c3689915e29451a3613d23d352462368a95d103284394a796f27464c9a90522a4a88a96609745c26c81a36254528a112528c554b313a48c8149c45d672a22debe84789d2e24b47992b2aa4153b13d25a4ec3f96d2362064ec49a2e4ad5312b206414969351271e65c4ad92b45cab11b2e24ad0713510341459d3d11b56c4d48ba862069d81dd1728696881a0e2a24f4a796127e9585451b04aa5a8b8ab26a5749f9272fa454b095e0cf1ccb311b28d6330c0a958d610da057a4e3cd1b14626422a7a6043a89a8a911624c9f858cc311624cc68f32a68baf2102a799d0ad5b4c885490322e22e9393510328ca7a0a4ec33c9a8a342c22e9a8a30ea644ce90b13254d2304091b22e4f5230bb15a9b86b5634cc49d3b07726e45c2294719253c938ab33a0ab5845d27a54850a6a8a83dc818a311654481494cd)
(k 7 29 0x13d2164fc4982e46697d2c264cc18991e65bd2353c4794325a2bc186a688f2ee554a78c92fa5949f8b941c13615e3dc9f963176cd94b1570ec4689f32651cbf9612f22e89d614144931229a848d3b3946a4990715dc478c48754b42de24c5d25a23cb88992550d09aa76ca8819532c619a85a6612d16315e40cbe93f30d0d5b44d52f13f19a4f51f04f445886b3619a818cd92a9aac64fc7992f2ea8d8618e519a2bc8589320682925))))))
(br 144
(br 101
(br 122
(k 8 24 0x254732d652c3f2ba2a6b09231264d46253713a19e3595f2ec9f88112723c558a708b24e2ec608ab27c48c559692524ec55533054ae29e9892fa4941161ac3791729e27c5495d2ec6da6e2c64fd314544c4a19372be4cca895517658c9a92213a08727c58cbb4a42755713f54c4fc58c3988714624cbb4dc4dd4b0cf17629c498550d64d41ad8d4cc224910a32ad0709d11e13a9388119e4a4a19372be7985fc4ccbc95111621cc49712453522e5bc50d291714f45bd690950afa86948f70de4f448ca593526e549172ed1b)
(br 117
(k 8 30 0x3a47a9e48c4fa2a21ca195f27e234a684794a11e7b88b08f224585510458b32bea09894dc2249509d917454d09792a21fcaf93f4d414a9e9352042253313926e2722b29d887454aa93547c4dd7d07d12a29e255152869484d53d14e5b43e822cc92942c84a92208b3245546c1332cc730ae57c4a8498fe12a1224388322c3249e98529e2ec8116e298af854d514fcb193922e60c8d96f1761175bd1514d2369989a97147c2544f4bb2821769a9370aa0fa9c8c94a50702a4594e4528951372448b83b129124b093d102106b18aaa3614a24414c9329e0bc584a916e41cc93145bca784090727cc48c52a21e44eca1a5212941c9b931276b188391b5c453cce9312c25c458d0713e2cd3915526e2544dcbb1372048b91b14d0511527648c18a839732862752914a55441cbb13e23d0d)
(k 9 23 0x5f2764dc8b8858b511a2fa8a9531730734547f1154dc7715347c42c8b9120aa5585a836a168685488f0de27c4488118247c8b8ab13a164951413141a423cf70868721ee4193322c6908b5049189397629c770730441cc3d23e13b53c86ae215228c5d9372240ee488bb13e4a94a2a64c4b7a7a4a40f40ee348a31ee1123f8a509f254224910348ee5a83f89f13d22cbb49c0ee3487923e1fc42c8696a4f53121c13d1dca546c54c266b081069daa6398931465281cd054dc438489171767b85da2a42ca9854a7e5444554b30a5555926e22a91852992534a0a1a10b204c110d24e2b848a3611221cab2520911dc3f8ab2d22244552727a1228591f16e33c4353929e4a47996a299070a30a32448b88707310255ca597f22e1fc8f91612c2163f9e60c642c545050734540de60a2e5d84089222a2a62be79916204cc95112250c4cd2323e4f48b8c105e20c8f1391150833cc408c123c8584097645d2710711e57c2a91715947cab05cc8b454a8907434272a98ab10b1fc1168a95f2465049c96f216106244ab2a42ad270a928c538591414dc47ca9a2e0e629c498a307649c22cf309244829cc493914a3cc98ab22b2459734353f1791412864f4245352a49f93124645ca6a3666851823c3f93a31451a4e10d454244b514c0fe4a5271465349694327a1c4b49512f24c4c111547c8289489d21a2ad070c918a33c5a92912a8d89f9272be534a09052f25a46293d10647c8b91b3341dc49c7f3ccc3)))
(br 96
(br 122
(k 8 29 0x45c3e84dcbf99d0e63cd892f24cc959551531792ad071691f4891153344782ad152a222a8f8832ae57ca199b31a58c5494b27e4491f12a8382a6448559061244aa8252c8f8a927e30c58d3b1c41cd2317f4c445c9dac210222e4f8f21862045d9333062dc5911705a4542a8b511266c45d5508a4785da6e20e97857d511560ba999ca2822be9993b0f25e4ab92325a2769895125e50c9b9e6ac89d2362a628c1531f45648f24acaa2a2965d89d1152ac565c52f250c654f709294345c9dad222a5645d9792864bc66afa2968d94102c85a9e88aaa2b889b9150ae1692248f13d22a408711151a47b89d12326e274b5a2e155504a8b324cc8f9312c246c75)
(br 117
(k 8 26 0x1061223983991222c1bc9191e0e6468711290949235bc7328c1ccc503a91e1acaf3945b82bc752eaae85b99a2749385ba9622e5d841cab13a07e9493e0c9554b30c51592243a8bb2e25b46488d129352be89485213e38931204126ca85d2a4b08790925d4999a91541c85928220c9594d2aa5745d8469526f45e43a8bc9524c43c96929a5843587111e3483a8795b44e82a56d3141569999a2450513d1051e45484fa665342455913a325030675071ee47ca8883aaa5e48194d1075b4192d222e2a89d2562da8d83e9521d4988378890920e4bc859152828112a89331644e8292623dc959224f495)
(br 97
(k 7 20 0xaa89892939492834929414504919572a24fc48af22363e8949de2526d83c96623e1a436c64a528b825d0515e9d87988d9926684a51709d3245196d2622449587d13b47cbea4e06920c48951125324bb12723641c3a8831e62ec9689327a5e49513f107254938f32462d472961276504989515640fa958951768183cd3b204aa8b0a7e2353b2fa4943cd310f2234731922ed5915648c8390505d5041489d2522c2958274598810ba2c88d4f515)
(k 9 34 0x988db1792ac4991527654c16a4548191224c5195311a0623e8491061e4a783518a2542c83c9660b523c2f17629d590f31763b92b1921924c53720a41c4ec50c9987d54c4ec44ab22a66492d29a192a0895a5e48c59c648b8ade29c499791764cd0308945c112818bb2ae3cc998792a632454d1727e664bca7a09f22422a449925842252b0e22a44a87d18a5e4324f71262a2ac9331769b88aa5211e2b25f4949562529b89eaf229a4fcab9851525b43e9592664dd6108f4944a54326219227aa0a062069582988911e2ad0549c8380b4830d21548a9031b62ec5188d12610324c7788b05a58c4f95725641c54883176454890c510322aac87516a1ca448050521122a8958e50ea2ed370831128285485d1a47308b4c424c910c91ee49c9588314641c4dd0308d2a47d08b08b45cac9052061544683990336c498a923c24cac9291121544882c91e4aa9e5784a89b85e2d44dc454792da50c81a4e1a454caa9172ec538ab28211a1492b20a41c810478eaaa92b0ba1b422855176574c287711a244499252c26489708f534a08712625e4114468478fa071454810aaac90503251520a478f3106082946b0902244204bb22441c8183aa7a5382823a8932da4c4b092b454928591e65e429d051761f43cca8ab223eb4a6e20a16e4088a91e4f49b9520f32a44144685d20c248bb0ea244ab0828830ba48c9b8db27a548a708925cac891314cd08b8c51334142285524a668b51791e4b4882a3e2663e8b49055b47b92946c23c9d))))
(br 103
(br 46
(k 9 31 0x29e23d6916f15554c9ea721125586297219a7791b0bb0f23348d93d2a22bc5c9862729889d89da2e086a9e40c832464c4c29372c21cc179510abade4d93311722c0a64f89126648d152bc3b85780948b12e2ac3f88907213c5393e47c2249109b254aa92f2a41b4c309da2a7a89793928622c8f93322a52c40a0e09b18a548b31068587b90b0f7216529511312549998523e2ac81825cf71222ac9186b2a222c4091224a838a5a2a1dc4bc5c9430955442198625a50c999ea5d89c9251630bb4cc819161554344d82f09640caf2a215520c918a914e26c5d90722e29e48a2a2767a8553343d42c8bb102244b5095584858a725a5d43f94312a2241dc8593919a549252aa868bca46244a593309b20442cbb16a1027a83ca5e1766182a8bb2e44cc8f13347c9b9e6ac867d590bb05db3e50c45563564599ea1bc4485a902176be84bb1a23c9785a8974e42bc26d151ea52c4b8b32664bc2bc4f4ec454f30f513327ca709717615e2797246d290b925a25ea78772764dc9e8b1a0630cdb87b9794e44f485a622724cd1f0aca728382e48927a26c278770a641c9f0a92b28a84888593622c5788f14e1dc4a93b22a22ab493d2521e422a5793e15e7b85d96a2722e4c30c42ecf50ab1520c49c91f26e4b48b8489ea2a25c8c3262aa83a93146d3506d05327c3b8a897622c434358ae1722a8911660ea1e4468910b2398869de04599a5d90223c5f51b0bb3dc3152910319a2bc5849b1761cc4091b2a4c9)
(k 9 33 0xa913698854a362bc998999062242945acaf4ec2c25793d0ee2cd2312314a5c82a88f92e26692844a0a21a57840a362b2919390772a48a99a12a1125796a2527a8434cd0ea2b24b96d2362722a83aa620ea7a8558d21065284485212e1c8528f2272948418f52744a852834a76a98890a54343f87512a1549193326e5ac1d4ab13522c1e486a623d4af1022864e89c8c5136254818812962ad0727c0890a64f88d0aa53c7a95e27427c9b14f2041e84d99a3bcb90299062941485520a18c7787718a46c408cd0af1163dc4e82f2364a47a8309721bc9712a2c8b312915e41ca59030af0cd20d391662548d986081254668a51862242ac752d42bc9888b2362d44e83d12a2cc669521234e4254b198612a9893516613e2749c8cca6a25e929721361069a8b31442946688b2244d529129112294918b92627a8b18f71563d42348b0352bc4f87f07b88b112928da2628a83d04b11248c1c80ca1a1a4529371de20495123096134aa86314a3bc4083d0de4948f9610ee1fc4189b30c334b556446c2245592a5497614a15e5a93713a26c5992934a1364a8b90a54942a5a909b414434c323e19a19a4da3610b5843c91b15e5444a88db2e47d3111b2529e89e9590ee5845d94b2664945995523e2b298a2a1024a4f53cc7110d2364ec548b3324488488810aa4543b96f0fe5448688d2522e43c8871361022724b8ea117133414869163dc7a8b925a528951662722e47a93a1664f89989d32414a434ba88120a25c9891622e919430c65542691512a2344384896626c1165293e54829454c868ab3344b8f722c4f92910e2e27a96a1520fe859150d62747a8b910621c868b31367982249891626c26d6f1ee25c3f8792d24a4b68b913a1d51b12927212e669860acade2cc5588328625c9113a0bc298af90e2242c64599a14abf9510c34f430c2748aa723a84e88927c2ccb940c8f))
(br 97
(br 138
(k 9 22 0x1d6649291762744192b1415a5a91531e415e3ca724fc45c0e482a6213a3c8c92527981063cd3b0692ec838812aa45c91ab25044ecc9174324be90d12a4fc5592910d252acb821d4929231063ad39176544a581d5394f44f5272622729f8c505215945cf30534ac4d42bd231d60d25d8f320e5bac227e4d44e49d11a1d44e43512b4c41e4292821d6648648cd1e629814976248918c91562c29c90d0f34a4274bb28c40c58cbb01c8ba3bcaf1d60d440c8f0af25c23cb50ef274434a31391e63252908f1762527989209628c798f229e82825cf34ac3ac9d95f0ee23ca0935146272918f320e20a8f8a0a4e20c2ccc92dca105d023491ab22e90743412d7108d3241e63e9461543c8649632a24ac7a8690eb1e49e9024149a89585da9e9489591f2aa4d49e83f7041428193a29e29e8b8eb2062448f8b4aaa30aac90526a23ebe89da4a2b27a87988313a1e49e94b26a9385455f24e8683cd6d4a447c649292a236cbe90d1468391e2be15e54ca7ab24fc9590524e29e9aa6219a4e44fd070ee2728192b0cd32420cbb12459)
(br 143
(k 8 28 0x176e98e516a25c9a92a3143a8b696a26a4184b0621bc58c8f12b2dc4d4470bb53d2913126a52cb98f529e9789114f29620e9a931097534de89d08e5c81d694a36bc89a93f5641d69a9923bc5982b24ba964fc838a7ac62a64fc7f1351d44d52915920c174c90ac8e258cbb45c1929e9852b229c4897d2ba5cc958a32be4bc46d4d14d4c4239e61d669ca993f1ca9d92705313f1464ac489532c6a787289d49c28c4719a0a65d83ca0e46d050a592e09745ceb2763cc5b96b2563bc938bb1465f539)
(k 9 32 0x46c3ac8d95332453c9189a89a9ca8d8ab1713ccaf92b24e15e53cb394329620455c9d27e4949a93529650cb68cd1a4af94f16f53493847b121923c8a11a13cd6909d54c36c5b4c91eab0852c798f25b4938cd2aabc89a9568b8478eb4ec13a64872846c9d15e6489515613aa9a2ea0a7a5f449455ab224a0fe9a97209d1568b92b2462dc175530af46c20492aa21025195909d3bc1c8490fa2e4bb0e509193f394a788d2e46690716a254bc8752aa6248da1a21a21aac89122e324c505c53527a6349291b262a88252f20d4528b512a66c349631414ac3249289114ab7849086ab21e4928a516a60c2ed6f0ea3245d09523c5c4c540c5bc758bb27e55cc392720e40cb58b7146584d0864ac64c4558f34e440d050728bb46ca894b1b65f4ac9272720460bb1ca8b92313c6d9391de236c189b50c20cb72763242d41c4bb12e2bc298c94ac46c5793b24e4e47793f2ce3249597d50436e7a94f2b250cae9851929784f4ef1663ac4089b0ee2d449ca78eb29619345c97a82728b1ada13545c2196d25c8f13d3cc09593a3954f2a226c504bb0ee1fc8d96e4fc24d7d09350c6bd3541445ca715f0e53d44795927649c978ef29e51810e9191703e5d88b9432c657824ca789eaf8418de16e4ac5a8c51ea978b1a7e4e46d8a709523c2ce5d89b30e2ac8d92f11e2bc5394614636cc941c3943e84a8798fa2c87513f1e64e89385a12a2485354f25626c96979142584ae8a0a964fc1b5390e51fc2548313f3cc538d21592544e9a5272614b08728ea7581f4af0954b4a89851ca3ccbb1391422744689b28229c7986d28c20c7289731428c5089d32418a2dce514e5b4308be8e22848387d11a23cb943529)))
(br 102
(br 91
(k 8 27 0x758ea13326a48c98a2a408a992b61c5857114658495a2a5c41c8a90d2234529310b2b183a85a13641c510814bc2051f1312bc4dc95a762a27994d09d8812a29ba0a1152bc1d4b0898a6a41c3cd3d0f3414bc9161121d5510a9881454c908a91641ccca3e2aa4ccdb23c2ec578922a23bcb9159079a764dc649272da554a8907256123505a92c28a83e8bb2d44e4c512b5c4bc8a525e868bc94113d0aa61d5520a4949a83248f3ac5d8c506947c26d2f13d2e27a90d0b54c51b13b0811462944da9e47c548458d2102c384d8ee2a22f8408fe1595450d09236d0b)
(br 81
(k 8 23 0x2727791e1068d88d8da2449797105d236798631022c646cbb0e62ac5442044b88f46ca793f1e65349d923272154538af2e41769b8ab11e3b8478ab26e2e55904315629c3b8750b28585c8891e62ac929392824bc52a1a1362365da060451ea5581f0c49ea4883186a26647c40a0a2d4504f31611569e879a16294a91630a0a724dd1520642c112418a52725043aa1a272559b616455224a788d0af23c40a2a2844dd2528653497891a0e0db544928754d44dd331031025bc7992329ab08408af4f44cca523e27622a40a161025c8204432ec47c2a4a746cc9)
(br 46
(k 9 25 0xf84311e077455593cc5388908a95618c918f320c3a85922c3cca0a1a4ac0ee244549563cca78a50de1d50b0751593cc5508b266648225152568182ad3f2561564ac77a665049703b88b2ac9594f2064985589f8ab1023bca7a2a4d85398a0b911e434558f529c3a89312e192958f35444cc819270b1a66136819271568a84da161024bca186318a24caf93307f2ad3f1412664b9b62822ac9a92f0ab3ac7a9171e64c45ca3608b42c2ad330ea0e44d8490c65bc779032a636c6491b2a23145a4591174e45ca9a192544192ac94126a584aa8754542494d2f21928d8aca0e22a558c51352e4324839520ea2629d8db14a2d47793518a534979791729c82ad1516a2947a96930a5e4a996124a4c4a1847a764bc5c94d3cc48ca086da4a2b230a928db1723243496d2c29d85c92b2ac4e4b198a1d4bc8a525e868798ac99232aa08a12da4d5172bc54440c869921dcaf8692c225c4347992322ea997909221a858a8ade26e9994d0818a11a48596f21a18c248772a2558579720fe40881a5e26a21a8a9173bc41c4495147c324a892516a47c7a96d46cbb)
(k 9 32 0x1b4732ec3597d0ee6144887d12e5648b09e0e42496f25e24c5484984b2ac20a55a3e0522389d96a116918549de1fc1563b9231121fc8108d97645c43a6e1363bcb9049a2a4ec4b94b236244ca92b26e1dc978a511549455a1a15625c4387f42c1fc106458439260fa798458ee22a4d88d0431240969c8aa12612c4091f21a758348ea558890de5441e65592e02595633e25c832a420d830d609618a4186f246224359160a52a56f08b5444153722e15c3a8db1de1063cc958a928641c978a52f28695e1021dc508a50f524c1e91f08925c3a854936534cc95146c41424a3690625c2b24ccab3cc319350de5349c8ef2e42064190d0832e49b8571b61f4590810ab1261124b83995e156bc83e8b245857077a2a86812e44ad22d55108124a5c85c8f546cbb1c453820a4d5391ea2aa4484555320a5c4590ab22aac89d8ab24e14ca7917246488b087d3242251b0de4589eade15e49829e8aa6a1bcb78539ea26a9e820d3546c4688391b2ac22cb514a2362bc44a0a1924984591b25ca90f522a4ec2a56f2864dc9e9271334144889729618cf305591b2729a9532965343792f20a3243991712e53c798ef1268f80668a91626a9e93711729c8f86f0c624cb783a9560e42491b1722a81d4af1d62ac49aa21161168a9052361aca88690eb0c43a902115564528632de24c408a915119220c9794e8684f452905172b19332fe14ca789340c22c58c9da723b84484917250cbc8932de2a4454f32a21dc839030c62449b0a891657c0b2324aa87128224d152bcbc94f28624654c4996112e9e88315641c9785449140c4549d94129a4bcbc94f2a23253336c8f))))
(br 152
(k 0 0 0x0)
(br 122
(k 0 0 0x0)
(br 100
(br 117
(k 8 29 0x2bc1d4948578911268a8a509358413ce51424789f09f14a5d8564b312249c5d94650c1cd2b0291163144995313e1b43c96e1ca15911e5b891454318bb0e65bcb089f224112519272564cd951362ec1a58110623c154b311a3b2aca2a3143e8a9352244b09431ca4085184d96e4e81bc28c7f204a688713e54c41894a6613ea193f0e54bc489171520a3274af0728d620c408a30c64784994f15227c7341c4d48b9291ee176aa93b18a5c82462e44087f4dca313a41c9594311527c274bb14a1242bd3318a8182ed6f2524dc4ea3e0c22bc3145b9525bc4d8579461cd1b)
(br 141
(k 0 0 0x0)
(br 147
(k 8 27 0x244a34a4628a124a13b4349ba2a2943dc7d2564f4af0a30f42491705d2e41748103c95e2445287d1724d827ca322a45c3e8872cc4a43f96e1151fcf308ba2a22e778631021dc8f09e9150da27caf0419ee868869b62045c9332163481fc731061dc6d93a0b91365b91728615e6d8870b924442c9494622e9e84ed171ee478f32662522768593f2564f43e9172cc2dc94a2ac385989988a9732c22942695e4790b13627c5182eb6636c4d4b70af314a910d1173dc8592b2661027994126a454455370af2dc4e97614f3dc435731122a4518b9aaa0db3dd4326a26c928c5266978598a797221d1f0a329e5349589aac22e503)
(k 9 26 0x488204a31220d22e9ca40c3c83f81121b481246534358b3272574a728c22e1fc348119363cc3996d10624ce5092244439760da5b892a06ac82165189120647c929552c255d5904a50c4d89329a45c47a6a1f453c8d18a0f21f4368bb11a3bc4387284ad0d0728ba949512661f89316e16e28c5510d57421a949160b72241d88308b4345091710d27d150948732a24cc5d36c45c919dea782945c94658c5751529a818949172ae1f44888311658c7789b083454a893d26641c3f86b23c7995e0ea1bc818524d49c8b70f2578910fa21c2e46d1264544f8bb14a18c458830ee3bc4093a2663dc5d8931de3145b8872a415136c8a94f11e57c8593d2663dc2791f13e5184d8f72dc348870a321a36825e4a4db26c9d18a1f408652c9f8a736c1e85318a4cc8f90b2065282241548b1cc4f88911e284468750e52443e8ef1571463592514a2984888f0f23493f4344dc0b28a8f723d1703b11e28c4da5e0fa1e4448c515329e8696126a29499a0611714c349330732848189204f61c2496327e55c2a8910fa10c9595126640c94850a2a4e83dcab8ef2ba868c526623c8197217325e868532c24aca893d3cc0d20650d056274218f30b24bc234e52c61f4279331de5b95e04f0b91cd0b20655c8a9170fa4ac28c9b2cc05d13d294af07a4bc4f91e1dc7993f29611e538b32660528590310d28c5b91f2a53b))))
(k 9 40 0x8902aad65784a8de6841364191b22a40c4989548c3dc8109f1723e82bc7d2a420ca50ef1e457c2489520645c45c551564ec529930ab55c2bd1b1023948b08aa5246c5596a1722244f820d152c624c9b8f70de1fc399333721f41128693725e50d0307341c08913d812e42664a5810de254a91391e40a83c89a5782c8812f25a83f84486d2bc3994d0726a4a08810f20aadc9551525b4eb089295590a915913e24c434e52f22b25c83cb424b8728ee598a68ab0fe3941f5292060525a9b602590e9382701685521c8114217c2e897014caa9372861fc2d26610d1140b46d20c4aab22662a82865448a88b2ae4bc7b9065555912a4dcb585753c8d8b58458aa9e8298fa27d7322e16c288950f221c3e9250e615c979432aa4f4434832d64dc8d8b207327d0716b08b60c948570fe4142a4eb266958458de57839825c99955206ac84f2bc9586f08948c3197226e4cc8691b29409f17c8682a9723022e48192f12a4b56d23611617ceb24a5784592b1de0ecd4881236548d494a0f43ac830ee498408434af1d6948ea1d62044a82e93e6842585492648c4aca50ea20c2953d2ae5985784a4af24c3f88b12920e255231395045a91b1027282a53b36c710e512f4ec8196d13e58c3e8a515e254508839032464cc9d9d62a42bc4a53b2c21fca59551529583f8595041d694a7a1dc5a94e1d60b43942e50b1de47c938892661ca7b8a584982a9d64b48fa9e29e938ef4ac4bc8290b22a4f4779292824cc830815544ac9f25c20c8594a1163948692723e454828fe1f44344d8552821bc958a51162ae21a7b94125e4b9630fa1fc4cceb12f08b4cd070531722789992614a24c57041a0a4bd2715148c9e9152bc57c4994f24626c2543f95e4ecac8e513e9b8838aca1a5a81e84992e8d96e6289d1223cc478a3)))))))))
(br 148
(br 138
(br 122
(k 8 26 0x1961663789d19251c8388732c298648ba1312a42989528e7b89b1329f85195a14649c9895f0ba23c4a8991ee4f8cb99e2ac5b92b02dd2b324eb02554f2cc4ac9f07a1665497630a27c989410cf1645d89313228c4e8a915623c5b95e25c3cc4096a0a3931132af9072ca4ec322af8792c61bc4190733e758af4ac2553f30c2ec8d95f2a649c9f94b12358cac89f98627e7982bd4132495a2e56cc90e624c5589b07f4949b9532c22541fd472622a4af8b30de1524945689d13629caf88f20c2f86592712a3dc4d8ab0e64f8838931321f4b08952a645c3988328e618a895b0ea578c9a5615227cb716a25cdb)
(br 117
(k 8 31 0x6d4b3324a097f1065444e9632c22d4838bb28e5ecae92305349c5783d53c2c61b4448c91662740f4971025b8598891066043e97629e2991b09b1fc274af1320b3176b896113a46c448a715e52ca94ac53c6902dca94d55b049d4f16a51c3f8f74d4cb0cb0bb2cc4ad054dc3242bc414b71669599131448c58c5bcb307a2e27b8918d22bd4f14f30652d5b06596118aa7ab20b9ae258d4f5b49ba2e0b713e9589b0971ee2343f9332ec9396f15e2053109716657c4d8ab16a2bc2f95911e2ec4f89ba2e4a89581fd2b2745d8af1322d4658a330c30c57c618ea64c838591562bcac89f15209f2dcb502e99520e2c98a0b2355630531864ac831371ee2d43e96310e234508b31022545789f13a5d81e46f13e1aa3f8af28c2bc2649f23c5fcb793b24e45c9b88f32d0d)
(br 97
(k 8 20 0x8b9632c252c3b97b14b176a39310fe2963242ed634ac4c41468396114f45d594fc4349fa4614613a9d92b25c53c585472762b4a0a4e13a8284a8a39312ec5653f16149c3c90515e9a89a85785199220e4e9172c22d4988f34342b52b0154ad254938f30fa28cbb0f2c8823caf8950b620c5a9874ec919172561a52c6bf90715a24a6484d8be29d3f0bfa56578af8c91064ec3794115a2bd2736c3cca384790d17621c798af49c92860a622dc2ed2b3bc58c938a39634d51b14b0c949cb3)
(k 9 37 0x16a1e653c4f8990da20c5985483ca4e16c598b731458d070de23c7782a53f1664d44199e15649c9d0fe0734ac4b8b319e1e4368f31069891b15a4d87989f32c9989393101532ca314f29625626ab1877126504a58cf1e65648d9272f62c6a996722e24e4f9363bcaf9072665d80a6869072be166ad94f13e5192b0be1274eca90fe3dc9991b09b2ec929923040f29193e25c1f96908665cb79391cc415372ba3bc1ccb1a2e1de0f30b51720e41822ccf2d445cf70f30ec3a816a563762462a2868918a7b3e1ac5395b56437a7e41c9b85cd592a25045cd232b61548295d2a6b18ac9ee10d3143a9072ba5a8918952c69a853a569d80f34ecb1ab25b43a93526e48ca9b3e6d41488b03f0b18f71ccad93f4ed7316f5744982e8f30a62a99215d0cf29e9f89b9ee1ad0d0ea192958574f345c5bc459de2b81ac9b26427c1120de2080504a1fc50a1a3687528c43420c094890a21d42a89b3245490725658cb713f20a584839730ae56cc39372c62dc7b89592628c7798224a15d25659c9c8e64148389f2be0731c5351465cc4ba9e3bc5ba6613e0ea1ccc912e1f45b9b602ca6a2a4868db09f9b624d2b09b69c7314615c5ba621422649d09595906290526ec9a7e3bc530ea36c8b9351e627e839560398a6254838cf53c41d1721a56c305412a229e2dcad96722e41d372462467988b923564254ef2ec3241d45d16e2743485516a254988ac9b64789593f46c5648d8a320a29e8b9370c52c2868ef1764cc645350a94c4584db49caf))))
(br 83
(k 9 42 0x1729d92507624c9e96d2ba4ac4f87d0ea314838d51de12532457851b023547b9511321645086106a1e4929723685c91a22c56d6120e4acb687513b3144a83c8b91f434852cc51e64b8b30ee86826d0d12e42c7b9331124d4478b316e18a6a9522da354838c536c04189b174af4ec4ed070ee4f4ae8b31de21c6a89f11e2b48594b33c10667a62107354988f710e5642c8f31ca57c2e9252161fc9988f19e5a898a0a1ee8f82bcc51928b85aa362c6608cb0b90a30919324d8732c23144a92b15e868578921460a34348ba728388f13132c5681caac93b2629f9233048f84a8a19412f64fc1d92d25e4ac8b9471260aa609ca8d88391719e26c398771660d4408ad23e27251959262574c28552362556d0cb2768298622e0ba41c7283953f28ca8872a660ba1f48ba962b4c90af4ac4a82de7289522e278518e66049586130c324b311b1464ec4a89f16648c968c31b65b8458564c91361cca312b11e20cc39ee1a44c8998922545b8ab42c27e5bc8386128cb90a9354132618db20e51c548b32162b47992e33c45cb53d422e20c9e98a30c544c126650c518618608c19269596f1474f422cd51914fc1ca61a6a1ca4d51746c45c608d528e255591172e420e64d1f27c23cb305f11e5b88b845a724cc8d99622e47c659ee19611e2846289725649a9622e13e65a4612b32252cc515e2464d88d12a0b75b44c9653523dca58951d49887d26a1aa5a85b93e2241cc8f0972e4164a316613928ccb0af13928cc313722e23c519ca8682545b95f186958e5414eb)
(br 149
(k 9 30 0xa789d272574af86d0f21f4918b32665b88b13e4343988709c8b753c309252a24fc9994b23e0ba548b313f42c6a8ad13a64847c9721a9883885485d13e1d4f525e27412e8587ab262960a65ca1a51c4c52f11f12e5dcb696925e50c3695d26658c458b946c919aa0af8f758d1b21a4e49996e0e545c59d1b266574af15a5d857c57d5112e15c3688b3265ecae9392664bcbb216434ab14b22e6d83dcaf27e4c48f8b912e494558b34ec0bb17c9b10e48c279252be4cc3f91f22e46c5796a2366085d91b41412a5d8931161921dc4089b46c3f892a662ac354b925e2d44ed3f1b625c9c8c141c17f2865791720a47d631564f4978b72362cca593331454d1b2bca894b12a25c4090d26a5f4a393b040a2ec18b7054a5e1aaa79370de1fc53caf22e17622cc90c552c3545d8e53049311b1ee52c868c52fa236c18b7276b18298860bb53caf87f153304648832c625e8b88718c45c978d506496e8da0e28e23662a862965449c8811724f43f8c92864f86a92f1cc5fc8392f47c35464d17306272978f72cc46c8fa7e3222e46a8f74cc4f45ba462a624c9a8b9102829d609d24c758810966046d8c926a1bc52cbb2be2626045d8fe2f61d652c7145c10d3947795f1c49f87e21a21a758b50f2264648ef1b657852c715a42a22ec9fa1a83845c71151276579071434fd630b18e24e5232ba14b3ac21a5d93b2743b9310c24e4dd8830972cc649690f23d4b196e19204e9d64aa0e8f8839232b425cf31172ca574c109327e2ed0513b4942fa45d9127a17667c3954b27a4bc52d3f09d2542dd7128e0e6a89ea0f31762ac9787912e21c408430e6594f522e4949a9612d44d48395e0af8e6c09d6302bd8b187d1722b48baba2fa24c368c516e12a7590527e574b2ada17d1321cc9a92a12ad19bd0de2e53146cc3)
(br 39
(br 193
(k 9 36 0x28cf50b718a4c4e512e2360be4f9761a43951f20a46d3d2b65a4b18bb2c250ca092d2da54498985276494a395908e32c5a97b1b66189991b17628c7d0cb48c9c85ca4e14f21672aba1ca30c8711b3bc216648d51764bc8f8c12ba3bc629052a446caf08911f4f46a85499212e7a9271962bc9c8bb30a5eca789f246758b78eb2b24dc5847d2d221c7b93924a2d4b694b0b512a6584e4eb314a184e49295e2043f8f713a4dc969432e456822c6498713217d4b16a4bc3f8b91ca25c4f9ea19628657a361892bc9cac61761167589717258cd50b90b52044e8ac9763244b43695e58c3251b1de6180bd231920ae628b912e1fc378f51d62b44f8630d635440a4e0af14c2bd431966da2e2361b6618c91d654ca6875a7228c5c95128e4cc9da0e15633e18aae9732a24b4a19232f615c9786b0e51726244f86b49c5586292626e3152512a2d424cb70753dcaf0a313a598578fa08220c2dd3b24645c579d615e8385c835a7213e22cd512a41c968b524a5d853c939073142bc5b8e53ac9d94b0fe3dc4e8d208258ca8a6224a6d86d8b72761b45bcc904127423d6308f5cc308498b61ca494a313941c978b1a8e1d64183bca312627497a9625e79853d2f22e5d83bd611fcc30eb32d0d)
(br 160
(k 8 29 0x32491907304be91b127156628b38f70fa868b724a1924953b13f33c5d86090d4c4af1aa32c6d8b30b78bb2c68b8972764c41065d87714217658c9512628e4b89fa6225ebd8350bb52c2ec7f0752da51a1a29e2a89191746c2868ba4e2cc434369b616e1c4658ab1022643f98a27e4c4bd95116645cc0a4a29e829868b8c32a64ec9989316e324a39372c257422862a962a445c838c93549792714f21a91854a360829e891a621a4314550c10aa10d23c690c920cb09ca186599053ac48d0b051a1622e10b28cdb5bc4fc951173dc28c611d62b44598107319e30c36c568f745d2d11752c4b82e291a5a24cbb13f3cc2ec7996651c2860fc978f311e8b84f992728838e512e50d330c916e2cc6d93f49cf5)
(br 215
(br 122
(k 7 26 0x27e2164f91b15a08b32c97889142174569510aa21c5b99211b32cf71ca1165984e9562e43cc971072bc5a84f9072ec2ed1f0649233949d92f27e25c408eb0365946594f30a5ec25d3515e5645a8db30c1929a99e619869f96726e41ca191b25e1926d8611521bc3b8811d63dc658ad15629e4b87296a2e46a89f061a5a354bb17133d17)
(k 9 36 0xf34341354ecc923c3589316f1735650d1824dc4a8a619249c918e556c1ca6491e05e9d862af62e67b88ba6aa781452718a4354313b11636c7bac611624c559351b64343596a09564ccf2bc598c9a164bc6a8b709d32c3248697624e988285392ba2dc498db11e3049e951176928ad0cf4145351f13b2ba2dc968610f25c4a399112e4bc29e4dc9695b12eb795d11e5b4a1a2e4c46a95113b13b29ea18b33dc9a86288b95e3253f0e518a23d630891fc395270cf47c315051931052ec64a1629e4e8ad2e43146795d26a53c9388b12a2a4778db25e32c3b8ad2464ed330c513b33c408630d61d4478b51822868b86789322c4394715a1fc13e5c9762dc658db41c3245c8e52c68d808b91e20c3793b12a17caf12ea78578b512a11e9a8871262043c86f12e298435271dc2b693a5e24653cb73942de45caf27e4bcc90e524e9e8cf13b22e7991f20a192838e1a8e2b42d4508ad27a5a43949509345caf8ef12f57498891ac647c8297624e48c2b2584e51564d4798c912e3b9971de4941dd1f27a2b46d8fe0f349c9884183b95323e20d632622e4e52da25c83a366182a4508991ee0b93248f45c4089512e2b647cb99512764c4c31594bca1872872a364e53d065a7226654a0e11b4d4b70aea3664c478c32865f457d3512a3548f9561eeb187b8ab2725645a89751c25e4e5172464c4ad97328e58ca89332862dcbb0cb0bb41c47c55a6a4f8b306284f96e41d590c5ab241cbb1616442b69c95e0b52ecc305653964c2dd3b26e67c479311763dce50591062ec4f94311e65a1a10232c9c8bb1264d4548af414eb))
(br 204
(k 9 29 0xe51e646c3cccb2863cc7115624c998db25e23c53d350e528c3151b13204fa864bc9f91b31a1f449cf31928b9372e26090710d24e4a88b8a31b624cb510d2dc3047997633caf13f20ea8825e6795e3053115a24e82837a3e1071635cc285595bcdb0ee2048f18262425d0728667c658f30712ec97a9e246b3a2e51c5193115945c9a8c512a2cc799472a2a78a7a7e2b2bd87f0af2d449c9d14f246b1850ca3a46b38a78af4bc1d4518978db2d47712f12f1dc8b97618a1764a82d0d20ee5a8db41d0d1270a34d4ad0648bb45c629591ca22e2f8b7166254519312c69e83f83a9352ed1f0bb24e828a38ad27e3045184d491ac657c978972627290746cc309d1ca85857858cbd9592864a92d3525bc9988d933286549372ec2169a9924bcc6864a7e20e5689a8c915a28c5b927196354548b89071929f93e13e1d4568b31566044b8bb16eb38b509719e7984685ba367288588593a1f442cd516a6d80e672a361ca5d94f2f62cc9198619e32c5bcc915a0a9634b897627e30c5654358c23c8d9ca13e32d2745cf512d27a58ca8855a721164e4409510fe64847a6e35498845ca932c14265a7e152998394c33268f94318f2363252f0e551c05522ccb09720507072ac64a8729462dc58c5b8a32a25cca394326654c4a92f2ec4f42e683a3e4f88b94749c2de8b92714f54c9b8bb1462dca893312a50ca38b19394fc98a4629e54c9395129a48c9994726e4c4b98e52863049f8a11321fc4b89513e22e558b73dc24645c6296318f51c9bab2394564a78891aa2358113f4c43946908332c2ec9f13f1d43e8f743428e2dd1b11b4d50514f2cceb)
(k 8 31 0x93817473324458cf1aa25c3e90526213a5c95d42c1b4919763144fcb51823bc5487aa3624e5649d94f1ea36caf10530c9c84fd0b10e1f49c8bb2362e457a0e08d9522cd3f20a7589f8bb2721ea7b8ad25e3cca191b2c61e69389f89f9ea6489706486f12e7598a1765c853cf319220e5c98d0c558c315711ea2d44c88f1765787a9711924e4cf13913f48c49cad2c625a798c930c4fc324af36d17021c971e66287527e3dc8392725ada8eb10264430d652c218a229810a21323685ab4a2a43c83a8ba18aca8628832c21dcb285110e2bc3c84088a09436b0a1689d12a0772c22044395d32a3a8ca92a6044116f24e4fc7b84fac251c2547511e3482045488b1e627cb51b621c6784515e32a4a8fa28e13e4a8bb2a2988758299063ccb90f70a61cc3e8b50b722c5493108358427c870eb41c21cc91e61523dc9c88b25e5d8773550d)))))
(br 154
(k 0 0 0x0)
(br 160
(br 122
(k 7 20 0x13a3dc998eb0fe52c578174bb29e4bc4089f27e3dc30caf09352c2bcf30bb324274db45cb39b615c5592f1e623cbd88715e2dc4f8d51862eca30bea7e4b85d83f9921a45592f1462bc2bcdb16e9394717122e3ccd698128e2eca5a4ab494b1ee63cb188b13e146858ab26615e938419332ec36c9528e27a9186da5a1b6b28ad1662dce5)
(k 9 36 0x17113b0762995e1dc3f88126649cc5014c9b39413b5b41cd632665794b16d49ca387f1b6628ab13a0af3cccf07f28c3dcb715a24e5d8cb1046080ba628ab2bcb18611021ccae94b15a2cc4e8f7176304478cf1540cf082548a19764d89d28e304d513b0a7a724b4c793d2ba2469384913223c5b8932bc7b9330fe2744b83a98218a6d8ad17632c691271961aa9d8ce9821564fcc51f429e4f44787f1662dc65a4e5b426c9726628c394bb19e3050b051c9533c9193d15a184b493324e32c6d8c14c42de324af13a52cbd87f2d228c658c12a242c5da4a15e2cd0505d99215e628b715a5c4608cb2a64149295b19e1969fa360950ada1a1aca18c12de2dc25c931566295e28c829251aa46c998db41c15e729712c60f50d28e1fc648356543b82d04ed7d394ae8da2ec53d2705f4f4b08574e54c42684e95a2fa45d230ad3040b45508693d29633ca8b024fc48c690255f4da84d192a686d97d5b452d651311ca5dcb18691394ec59cc8a4649c648c10aa3a89194617f2867293119e4fc57a3622e46c284648931de578f3196264b08771366284e45b8774345694709558c6d91b1468383bcbb15e1b42bc9524e36c598c10aa46c7d086a72304b497716645cbd9512966052512524e829860a7a1a574b997b2ec9c89b27a46c6482a620a7224645c8388129649c4b8b1b2ac193d25e3248d8b690d19652d3f0cb16e3e8c1314136b682a4c93149e92716e5986593e27612e3249b97345c499470a38fe9193d0a922e83897a4e2da8d9aa16d2ba2049b88f2cca193d28e27c8d8aa15630c3689d91725a5a4ae95b26e4bc9e84f4b746c6914b186ca89f1462cc5d89e99205210459937154b09ca18251c9193d4c40ea8d947414eb))
(br 182
(k 9 29 0x4ea4e54c4bc9396112a19953c549c13029689ca6e61c2bd5f0f324e1e55b12d58ca9858c798619921ccaf19642c6789397624c4ba861922ec6596f2ce2e4678eb25a2728f9533dc58cac8951ea54cadae227a3dcb198126eaea2e4c43dc5daa216a29e2861c52712e2cc618992e2106564eb1b64bc49c7596e1d6a38919e66285a99609398a579073245943ccc328c49c30cb50eb32cbb0fa314658bb10e2a43c89d0cb3ac2889b2d4be85d0da0da20875aca18a2ec5985d13a1f4b084111420c6915d2e5850c919e7b83bc9b22e4bc3ac67a765ec4386485917651cb189f49c2ed070b39462ec628ef2e4d505d96a32436c5b8bb354324f719e3147712715124e5d8af1b62745a8c318a32a5744105db76968cb12d3cc9543436d3305c9de828618a19632be56caea4e24c759332a22dc255312fa51d1b0c516a05d9aaa79391ee2744084ecd52c2314314b521c98a1a1728f93d10d41c568314b941426e4e49fa1a23c9394f14620c53cb3020c9516a8689f29e23ccb25e4f4608c90a947ceb0519aa2ec62ace083a1a7584b9064c4798ad1232ed530b510641c5d8519e6594a992327a1545691f20a324c305b848ccf16e5a9232864bc9383d2ce4dc5a864b02064710711045b85a9422544e5710f2628a79768685520a4f4af14746c0a10531c43c8550fa1acae91b0765c4c513223caf1562cc5d85d9961966a84c814d3920e4589d1422ac4783799627c5d8950bb10e1bc3f85516a25c559aa75864ace18a24c2bca11022ecb915a13909218cb5181254c345c4a8b72bc2e95d156584b89332365445989913a2ec478c126228c3b8ad0d233c2ec8b98620a5c8628b9354ef02bcb520e28c4a98620c648d526242cdb06786f1762a42b5271233cc1964a8a12b21e4b08ba36c64a2e12a2e4b88730f733c64953176858b08591762a53306a89345cb18ad2fa51c5ba3609719254c568bb42d513d40d)
(k 9 27 0xe51bcf71461fc5d8ab1532e4af94b42c9785712e47c2968f98609325c30d2717663c45849992314779630d54c4314a90fa32d1b08f9ea3bd2306d8f542c988c11aa0fe274b187926254cae97232c5993912e47c9f0f51864c4a78d51de27c6590e2de25ea99611435fc458a1abe11c8f93917653c4f9d62365783547a8ad0fa648b311a2644a89f25a204498a5a4a25c5a8579231261667598a1d6246a79821d61ee379960be3d453c971d61d63f9861160f349cb7a7a4944a92d12e204314b32965744c8ad1ee286608eb1963d452c2ec810af25c758cb30d590c31392bcdb45c3d42a4eb13d46ca694727628ca893341c49c72a8657a4e57479881564979470eb1a41de939562cc438ae85b95e4bcc30ad8eb2bc9b8791e651c9297218449c578b72ec3bca30bb1463ad4b1ee1e641c5594758c314db0ef13e9d852d3b02b83898aac86290e93849caf17c104519860ba7b8a5b0a1593944dcd4a4e59c9d9072e46055d14b4943a992126324a395d2724ec9288b1ee27cb18eb1b61e4548b91f40c32bc5c87f3943c8f71162a4b1a6218a25e5c84389f2ec28c5d8fe4b44587596a0f28383c80f9762a43f85b9163bc9b35441c6186912a22c7b88732d0d))))))))
(br 152
(br 133
(k 9 27 0xbb0c125a548a59ee16629e6083048126e7a8ad10e2944dc4099a26c12a5495619a828b502d46592250c9e8a52a4cf0f512d0ea4090515a33c6586594a2d45589b27c23e51c9e9271ea548b52d21d42a4c13553f1151ee4782dd331ee918c68bb4940f733d5912e5f4b08ab169354668454b993d20a5545299622a29ccd0584cb16e418d549c29d4b0d52ec4f84fd1f1ee554a199e2c65c5232a411e518a916a0e6668f29a82ed4f23e53c4393d1564eca09432beb187d1ee548548fe5445393327e2d24f8609661525a8558d510e26c5b9272644fc4fd7d266534b594f0b22ec5b99a2be22a4d43dcd52a44f866a7eb08408f29582a29597650c478a716e28c569230b34943f87919a5c82a4cb0911e633420d151dc20cb712a1265a8750a327c2a4cf0cf2ec24e3695f16449c9f92319e3485195924ea784889394b25aacb2e0a92466793619a1469a8a527e4b4b905d8cf2a26249f8a532c5988b12e28c48c9b16e3344108a99a5d45a84d8a35c45c8b312a5344f9321322942dc6909b32e33c2c97329e2dcaf8832a42ccb916348c29e5d947132938753544ecca9b93121a4af87914e4b44f94d2e24fca08994ad0d0518b32ba1d49129a16a3c9350d229cb48a393707511e8a96925a57c28d2713e2b4cb0d52642452b24a43428c2c8a10be1064b84915a4ac9a94d2a61e45399a147434478d529a5b83a8d50cd534a504ca7e51c9382447f3543c89fa6e12ea792b1022b44f88f26cdb)
(br 138
(br 172
(k 9 28 0x2ae2e281a1aa79a51ee36cb182dea7a1a58d3f09b68caa8b8895102558b7ae64f412286aba11656a7663ccc8b9a4e3bc07757d3b0c351c419992aa3bc58d3f13f62c4989da062069e84f93f53c40c9f8db1de68ccc98f24e58c58d5d2aa4e56f0ab2b45d8d215e5cc519952fa23c778c1296354c593d34e664c78b315a7989f8a38cb1aa2dc6789a95a34856a96634aa8bb1e653c9c8b3584354598ab27e16314ce0ac249c5789f9e6104cc93d15a3ad3313f0d54d4be8b347c3346593f3d43d455cb794f4ec3363c89d8c31a4208ab1365cc910cb1363345ad8d2b65cc9e9554e41a43d0cb19a5681664354f1523dc6d96319655d3b13b4f430cad0733d41b69d88727e40c0a8ad3345913b1962bc7588721a4f84fc57a66434669e60a7a7e0e2b795727a58d3b0cd4cc468f71033bc7a8ad1666786d85a9365cc5b8b32c24f42d4eb3541ea9f96b1ee4cd1f26a3724cc4cc692ed530304592fea98658c11a4549991763bc635030a951c2a56116315232c5da1a09f95d1a4c98993222cc9995623cb9a4e24e9a82c94f1362ac9e8c135541)
(k 9 26 0x13b2d4206398b530c4f8cf196174c136d412d21825b8b50a218653ca88511165a5471464dc51c5999e1564eccd16f1223691b05d3ccd683d54119a2bc4f95f27612ac48915f41372e2a391b15e244b6ade5450d12b1863347990d24ccd8cc8cf0721bc798b32821b4609aa4c84586186d40cae881169354578951664d45d89f196758818569991824c8b70991964a881ae22049aa0a2e21b64ac9993f1dea99610c89869a8b313e29e6589aa6e2762645999915e4fc9990526e67865a36434608f51e41dc0da3499620c32cbb13b1e64d89914602b26c5d8f328232cab0a7196b48659660d25b84d45d33c1ee6a86921c32c1964882a4ac7d0692bc24427c9b1061f45b9b613e0ba7998212b4d4d495531a5f45a99a0cb0aa99a4dc7d0544f93f1665a45d8c109133c1a4d541426c21a659224ac5b8db2540b992a1a99609132c7d08a1e64d8b090621c3ccaf16e0fa668b98aa99a368818ef5a413666846ccd3cc40d730cf27cb088188323e1b5350bb2d59904199a6d826cab0fa6a45b89f14e2cc8d90d12a654c49354ac1f4c113b13e24416e4dcf71b410d750ab6644ed3323e3129f85ba36304d56744685588f1824fc4fcf3236584f52a42d6798ad94714716e2ac658c315230e5996b5c45bcaf0995442e24789f15e6a4569b65553b0399261bcb793b16e5444794741451c5d90d20a7799906a93655cc692b17354ca789d9e6414d49512aa2b4cc93d2c29f89d9472662a44eca393333d0309128e32c668c30f222d1f0a93325b44d9614dd39))
(br 134
(k 9 28 0x9a95f29a234928e55444d52725a4ec5786a95148c7994b53caf9a908249c9289b27eac85da5609a6d89d959264b0853d2b34a584c697920650c9f93714a49c9296f2b29c8791372763cccb0e515e9789a95f08a2649c92b24a15e978f32de2943a89aafa6689787729eb8896a821a45fca787d2de3bc5b8eb15e584a912d0a52bca88990b588f2a291a061d46699516a2a25e535066ade9d8564bb49440d391513cc4ec972be29e5653f1394bc16f5ccbb1368d99e206127494668939362e45b8cf1e458cc31235446a8618a34b407c3c9d61034b4518cd24e30d970544eb4b43ca561364acbb05d8f312217c819a919e6b49c81f2a2ac92b2c6504b097d2e25346693553c28c3189b14f4b41aa93a46494679030a92724ecb89232826682c8a929e33cbb0a94ac8b1392b21b43c88b12e504548d519636cb089693728c26d5719a49426c9da962be0fe379d60ee58c9294b206b993f0bb122264618a694a196418618ea3352713f2be20c3a97119e4eca8a6a27e30c30d274bc2d4668c30cd2e52b10c0da0ba25424e92922235591714e45649395f2961d54d27e29cc32c24aca088b0f22a4e551c2ae9d89299a2ec9b93f12614a97875166504b195312a5341e51b1ca2c22eca88658bb24449d470b24ec3a89f4d416eb89474b424449ccd1ca27c579b6282a78cc939172958ab28e5d95b13954cd49892b257cb185c9464b49f9510b72569d828ca92d42ed4d2f22641364c9b61724b4a70bb32c2a4cf12d4dc52c9693f2764dc658cf2f2565411412de2944c8cf2be5343495116e2e51b11b2562ecbc9712a233d35354f7)
(br 141
(k 8 27 0x978a093257c488ba94b13d2ba55d2f34e644b783949aad2a09861414f4779e6132be82642d5351222b47999130d5b1414cc264cf2a219530c9e95714226d352a62dd712a24cc368af1163bc4c92b1823cc568f22824acf709915a3dc5d97d2aa3cc959411026687b89926a3bcd50b532c27a3dcc49572864d57124e4dca88cb2aa504668d51e62ed2308316a0710ab20c478cf33447c9f9222be5189589b27a28caa96a2565b9694d4174bb04da6a5c44c8ef0de23c9f92a15e6081ee55a6a48c488951352dc5d93f14a2d4b49333d44ac8f9e629619e2e28f9532be9a87bab669c518970872ac5384596e48cb79331de3cc9f87a98226a4bcb53542ec6795f27e47cb798326615b2ed730cf48ccb0eb394a90a883e9de9a8ad1aa3dcb90669321cc558c312a40c25e61a5611f395350c13dc254cf1aa2ec3944d9511ee354b097232d4d)
(k 9 32 0xb51251e49e8eb12a2b45647588111a2548f2862a5031251f453d2d27e3d4c128e9196b2be3dca594312e2b4b78549763cc9d8b30b53bc4d83dd2511e3cc4d93b1de5c93f26e67867ad20bb33d1f16e0a895927a17692a462a448d33286152a382ed592d43a83695a8194b2f25a49f877a3e6684fca90ad2e4ab0bb3544fc6a96116a2dca986a9729585488f0b22cc2e92d2e25646d94117548c5a8f512a15e6789b96e3545c93208f40c6d92b23e9c848c145470ad33c968b78ea1725d8aca7a0af16a919322a239a0657ca5851a3e07347d3f286172958ab11f29e2acab829d1f11c799412562bc2e8b51023aca195928e4b5690792a24f4a395f1ca52ca193f2d24b495ac22c255c5797d14a53482a7261815136d2327a1729c8a926e0a948ccd123304409691533062ec9b8b9574958ab40c8f95b028d1f1cca79910ba51c5a95927236d4b27e3dc5449c8990cd1e4a58ab12a4dc4b8a923e3dc5799e3552f0d518250c3c88f2de4dcb09791464e4578e51860c347cef0c1132166478a92d24e4a38a3939132574b48bb30c48cb92562ad0311f4fc4dcdb49c54ccb)))))
(br 156
(br 100
(k 9 30 0x16b2ae28c2bc9193e544aba765f415e9d9ca1b49f8db10330cb692b16158c51ca941c1b6395072ba2cc5492b28655caa8ef27ecc883a5e3dc9e85ca3e15e27454ade04f2e54f052a3e60caf8752762b44d8cb2de2a4478b715e2cc458872c275829a7596127a5549296508a206c188f48caf8cf1e62745491f29e9b828cdb33436cd504d88f19e2b43b9031962dc24c9f1662ec334eb28ea98a31225b40ae369414dc5cc4795230cc8828cc307736c4f8a927428240c598a1152759aa8a839866aae4dca58ab93729e758759371861d49594f24a625150a7aa6bc96d171282624a695d1522ec528919ca4bc22a6699e15e92ade1d6b089d09296f29e8aa7619a1d69ba3e19640cc526a14d4f44887f13e2ecb089d1b629cd50710ba33c6687f18a2bc8197215e29e2e88b14f2a69d81c5715846593513b3541cc4f84795e47cb08cb26a17627cb99aa758478551b62e4cd0cd2b42e49d3dd170a695d3328b88f1614f423ca926a56ca382eca68b913a28447a2e29a6593516e56ca38a33545652526e4ccbe91f49c2c2be8cd36a5cc4d96f312534d895532215b4fc3987f0cd49cb782994b172518e50af31450cbb4944ec9fb0a26a21d791475b4225810aca8eb189da0e28e505371474bc25e6293745c28e93a9e4ac4ec5b4244728a51aa2ed7329a9398113b5c4a78acac20b75752b048a56a082bd553349a84bc8bae64fca695728252cc288ba9e16720d2b0db11e33c538a91962ec51ac628228c6308b10666828c3188367cada6a276a18b30fc4d46693b51c9b9ee15b2b25349aa4e6183344ec114cd4ac4e8790d223426c61122b89553122fa44866a820daac89d89b2de6ccc490333e2ec3c93f494163504cd4dc245474550d)
(k 9 39 0x13533c594c5029cc32b21e4578914d453c2bc61ab249c6d25a12730d5509f12d12b544a38da1ee3e8a3976276679373543dca5061a6a2acc19371ee28c2652d12259849d4739451c7b8930f2714d09890e654c9b848a5a57c3f8cf07116e578a53150d0ad17699821aad99d26a57c679372a6ac98d2ba5a4c19792fa624b89473422b43552b266594a89034bc56c5d9de0e53dcaf94b2aa4d4528bb29e24c3e89d0fe3ac938a331a5e49b8ef2ca51cad93325aa68ac92f1767982450313e29c564c32863bc7293725660c2956d24e554126818e53143954d0a33547b8959d69182764d46d2fa49c9b8b8a5e26a49d4735a869890aa24e1354352b19e15463266534b29233340c52bd2519a8287296f2a61542987310e5c43888d29a3bc4f8ab1e60890d6628715943985510d3dc3e9791422e88711a66427dad0e56242b272873534ae84dae20e23dc4695d35a624a69710e6378f31de264af071414174b30f72444783dceb3545688693a12e5280ba368ad564aa96d09258c828d51d65d87989724a284930930a533cc30d54d44d47799a8b85586a9764cc7b88394e1761749116e2b458ccf0e55f49b89a9de1ca4e9271463351f))
(br 96
(k 9 28 0x4787a8a795b54c85933644ba9650fa6d4a1bb230c990d22dab487a95667440c8394f11b45c9f9675e41a48d8e227446c40d4f14f41c4ebaa0e22ac8d99d2046a96110b20e45c8d88122424c6d93b13a5a46a89515a205710c5266548999271b63bcb78a929e564979030b3072a06314af1032a22055348c5947a99a1324e8919d620e334ca92b2c23d4aa8c9156618ac87aaa64ec4e8931d61ea408cc99a2b2ae8acac20811d5371b61261caac8db30c3d41d53732423c5bceb20e50ca690313a9192b0f52c22ac2f9430ab2bc4ecc30ab3342ad2b49c3d45852d29e36d4b45c40c3d4ea83793232454a2e6a8aa8eb0c908145c4c97129a668352d2256549030eb5b45bce508b89313a324669951023490330c314448aa2546aa369e80e68389f1ee2ec918af2ee2d2122648f727e3149ba2e604e50fa0c942cb4a4e40c49c858819863d4649555643d5d513a0b49762bc489611a44c8abaf228e9f951206b888593b2b26688192b22418672a369283946686686598a624b48bb1ca4f4c089d2a4bc82a4cd40c2a89546ca781ee7589513225c538ab05a2cd8f0811322b4cd09b92f3acd08cd24d1703699a1d42c883af22dc569610aa24eb494f5b42541b4992449d849848a4e2dcb693d13a8581a48ba7a544c324a828aa88b87b91e2cc839373d4a797107511e36c4f8932b22b4c90ef64422ecc93f12225cb899a2b2b081f4831e62eca90a91ea152669563544e811e5498122eaa8751224f41529b88f2162cc40b121e620c5d8ef0ea2444799a11e6489d0893d46aa4e0752bc7989d1224ecce8a91aa2ac22448852334991631921543a89d2064dc2c8950554f43bc8b90312a4486492215e4c93320e2b51b04f4595bc5793f29e2ac8d9032e23d4a99072b61923525f45908f22eac91b48cb09861022248d9372ca5f4b09c913a1d43e8af3aa264245a949515)
(br 134
(k 8 24 0x13b5bca78d548cde81cc2492f2bd3f1152744fce514f5ec5654717642c958aa8c316753c4fcc52562b65284799e50c8594758c8a95d1e6534b695948c678bb2f242ca387f2f64fc204ae93f45c97a6e12b4ecf707ba5e2945946a8c520e53c548e525e56c5d95910242ca3a461fc81aae2ae1869f867a069a85651752c3264d51516e50ca396501b5152bc448488ea2c623cabb3215ebda465b448cc0a762c6818ab94a057ade40d152760c44995f286294a30518bb20656523574454b28a52865bcae93b0ba7b8aea5614a5654b0f74bc1468a8a383f99e2bd2325e29495a7e668449ad13a1f4624751225e4d49433225840ea44aaa52c7b8d51ca3149585494a41d1b10321630c4897d2e262451834a2a314a184ed4b0b21c42687d206ac89d9ca46d25)
(k 9 27 0x2c293a2e49ce517622c9bb661d66a83493b1aa4e8b7ae22dea9879ab6072a2e33491ade3552f06aa4eb489396619a3ac57a5625e50cb386d1761cc45c9d1aa2cc4595326eab8a32a22dab181d6d995b2a63349da2ea5933023cef14a938939525c4ad8b5a5e0ec19a2ecef5bca98a188703b30cad97114e728a31261ca2a45192b11633445caf3ac294d519e8d822c5d957574b489da4e52c9988ba563545196308b334599513d422c574af26628cdb12712745c369431272a46695114633c18d23127274ada162e209311e5448714e28c5b89f8ea2b4818b19de32d1b10330c5454f1ea5641528da0e07d1d50b0a511e3d48599e24e6a893951186334818cf0f758c9992f27a3d4a795957c0812ec59893b2e24c6d9ee294c58ad1361d649d3d14e1362744f9071224fc5d9032bc4f5370af24e65d1b0f733446ccf14f30c58cb99572b63dc5848f29685a2e9a826a8b88b9ca50d2719e5dc52893986102668a30e52bc9f845c8118a3951b081594ce88dab626e9788ba4640c42d5109ea7683881ae211752c5d92f362334d592715e4dc27ca58a315e4acbd92f0af23d5112b5c451d3f13f48cf54942cc5493f13f3349d84fd3749c49c571861d67a875b2215a4789fa4a15e2a49d13546c2cc0fe758cf13e5ec9d96f0863d45d53f4dc6185491e6449e8678c346c5545d93f08f5fc3b97313e53d2707113e314488571e617411b1a4368e65483fa4e33caf0cb0ad49c618551224e84f53724e9a8244eb15b4d48d9273542d25648115e92a2e15257c4795b26a26e8b9710fe0ad49c9d0cd24cac8ce9aa494a99b607591760445ccd1374ec54b3a26e4885d2de26e4d4d51714944d51b0d224aac93340d15))))))))))
(br 106
(br 128
(br 132
(k 9 35 0x2926088f2ce519530951cc7b98e52c4188727608958c2d88710a2745949936c498b68b712e9786d8c71c449c79063a7e5a8a70a38a307224cb50d2126988ac92a13749cb704996a979510955342dd4111a8682922652f2be1ec4595528658d0d27631c81044a7e31ccf09d21a658a09431824bc5395128a1a49c8b5137274988a09025d8a3224db2962742a89309617c388691ae54c4d86396e949490f232c4288d10e33c564b5176204ab93b14e85827ea486128ca089f0be57452c952725643043052f4a4265850a321a4fca99572ce564730992524384c9b624e204790c1252b096610211221d59296184348f725e16a3c8952ea1c44bc991662fa9894a04c89797650d0d28a6144289d1820c12cd3f09b36c42cc74a4a88a532428632d0d0632ec9112903d96d31a61460d4d14e94953185584978892aa6089499627e5a8658d2294488bb1022c2a4a661464bc2542ed0d19654c6492f50428c409b64ec5346494a33c3487909d13e62c368db1964eca18cf11a24c998b31469484e8b09b69c8978449b65384aa7e0c7146598951b616626cc90d651c3288929e4c84e47908928c9796a12a488638cb1764cc528f72a61666da6212912a5196f0aa12c4e89316a29c4f8519312ba5bcab96b2c2554a98b316a398bb1224bcc148c1dc1663b8ab0a33044a4519125c493881262638a70a31944dc979713062dc3494d2c64cc9d8859123054902ed4531cc9063982ae84a4a994d0774c4c19472a249c3298e29ca492a28e6149f12219224c529530a65643396b12214e9d859a462525248906532ca3a7e0b728c389530f232c408c916a1a425ca512633c438949764ccba94b2162449d92f53d1f)
(br 107
(k 8 28 0x11528cba8204a34d43994313b0ea1e533051a1a98844a7a13d40ca11031124384349e8790aa4dc4393e799532d41129d89129457c4e97609f9122ed0d2ac858950bb0b54345193f0f227d2903910d52c5183c90221c9e93326428c5cc8117697822d0321a2eccf051a1a2accb04f08927cb38932a655c9993d10a42c5099222a6284ecac90316e29d1517660814e94a6650c4d89f10a564ab9472824e49d93512211e5193f0912ac9790d0c14c4818a536c2925d44493520661c9385d05d0d640ca515f58c9497623c5089f1564fc4fc4f9962643c826c24a060ce5d93f09d93a9387108913e508391390725a43893d1422e89393214949c79087112948398814bcb509f304524948991421e49f8c107e2946792a1826489f90336d17)
(br 96
(k 3 4 0xab1b6a98db4545d903)
(br 147
(k 9 28 0x2d42044a91516a2862e69a92b14626e8696311a1bc9c9222be2545f252122858519925d8790b532c22a5196e292324b30409151925d87516e4cc5598a16a3143f9470d63dc4b89d1564c86389e96e059a1a4da5e16e3594326618e3984f1ee1a431cab18a32c4a9421351761f51713257c3796b2b24eca385d9561426289d9928182acf716a8f859a7e47ccb98513653c479420ea324cb13e1964e8248d61fc124ab09496a9786491a5643485a912196488598c9264274950b18a332cf70ab314324348be8819123246702052f20631c9595f12abe93d25228c9d0ada862543b9353dc26a50c4fa1a2acaf9411e6274948be17528d1f0b318e4348bac612a28c798b342c1bc818b322cbb21c216598225032ec40cc918a26a5b84d83c8a34a4aaa1a14128c3ca2a3dc2546487913d2cd171969182cc978a4a7a6443085db321e4b48a488b1424ec4ba822542ecf71993143dcab0b51224ca2e28c0329a8911921e41fca332a5f44a89942c31c5589e976276c194b28227c7bb1210b1166389f18aac82447ba2e23c4b8ac98a27a558cb11731c51a7218e57c40947135564a59831922649d8ab1668f86399727a26c9594125e48c42c694c448c558a327625c658811224bc31c31d4b1661463092f2d42acf719226a27c979172862867b9312465da1a1660a34353b13b42ca09232dca5)
(k 8 32 0x5a8538bb2169588311e53c678390d236c4a8a325e32c9184987b87b96e2aca125e1326d8cf14e2045986392a1663c88d18a11e4e90304093a8b863897216455590f72b24885a9120f2224a78b728c2cc979921025d93608a98e9892f0c545c999032b2262948c91962ed450bb19e28c65a3e1ee4bca993f2562664d53b12a5c44085a44fd491ee5a8c52821a45588718a36c408952442f93b0bb5043088f99626cb4834a7a33c3887927e2ac598a151415633c7ba762549919f2562048f93531d1704aa6a26463ab216a40c5b91213708fa9245d35514448b51464cd0b06f063932256a4897a725d43493547d3108907908928c9e96a53c5b8bb12a31c859793329181424b8691122ccb1a72132639032961e4b497917618a8b9492b228d0d05049e92b2ec2ed631b653c2cd2f0f28b92336a624a38c52b228c8f90d324a5)))))
(br 132
(br 134
(k 9 31 0x12d1460ea09124648a8e2cc7514a2a4a78838c65849ba5a12f29c5188b16627c528a95745c5390b1946988c1aca25aac8b19562ce56438a9a20e53d4b10e5d85356330e22cbd88f1d64c4658791662e46d8b554448d571614fc4bc2d54b2b212a1044dd310612244f8a58a20b74c52f28c16a4486d916388b093125c41c498548b71ae979910a920e9b86b0fa21cb08c911a2d4ac94b2e225e5c86d4952966145a87132227cb79652b2a881057329a27cd49614c422c572ed29044854a469495529a55ca493925a1f45a8a50d21e428d612e22b69893f132324c71610b52a2254144b713232c599711723252925e4c53b028812a3a86315621d316849131a5643c9651920e22446393f11e57c468cb2ca2cc3c8870bb292548c95845b898972264262ca9024ed27091a825248385f14d28252c1dc54cbb4bd470b8a5e21cbf9a917226d3112349caf93f46c4dc2b2948b321c2ba5da5e2e48d97507716a988638b90d65542ccbb48ccf09b172224a79273021842d4a38bb2aa4e430ac228e2e496a6233c51d372a20832c2548a89725c43c8950751062a4990b556427cdb0bb24e5ba52262276489730e654c4988327229c6792f0b5544244b916e5c54d05a9514eccb0a90a94a46d9372a65344f93b2e258c9f89b996264aa8a5504264418a315d2c6548c1ac22529f97331c0e20bea08812a4b8891324f7)
(br 109
(k 9 26 0x7503f946a39827b84493e2864d8a499625e27caf8a930a1bcd725a18235c4da162165987ba72166648544b52e20fe05f35c4f86f0f622cb399653ca9166a18f710e53cc993b30a514ae84113241c4e8550fa15c3a86b32429e35c9784a8a90dc2893b28c50c20ca927c50c5f07d2ac156a38d21322ad071712d442cb33042ac35ca303d9452ba549961d44ec790ab1f4a88b310a1824a81466b9824c8304ab41c614a4136214458ab11225c83a82538948aa93925a5ecf72e254c4188f2ce184a88998ae96107d30449cd71511e52910255d4f1490d74cca292f272184478772a24b4b89672a620c7f1292928590714e5b809521c3da822ac5a87513e0894ec7113b305291415443f90b10252420c60992554c71a10609ae58c9394d16e584ae93b13631c5986ba1628e35c3e96a16e53a5227e4892d29254531027d290c7266a39552aea78225295843587f1224e4648a520e1523054309f9526b4c286f11e5ec4a95d1964bc309512862dca708918ead84e94349c988192949524b453cc114e2dc488aea62858549411221461ccc10ea4b4948aa9365444a4b5054aba295310890be2a45546914a5b9ee2622526090b2cd23)
(br 99
(k 9 27 0xa327e7b85aa7627c4e47514163cad98317653d230d61e42a49d0bb33c5755109c9ee9887b8bb30a5842085d1361e46094521653d530c8aa69688720a1120e66090b2823324e8bb1922da28253cb096d5744dcb0a7e326d790b3325ccf70b9a7e5648593b50c51c4395914756ca187b99248c53ca324e286bdb0627e1ee9190509929aa38874c52904ea0a4fd1b09b92315d3dd4128a4b415d3dc51a46368aea16176939855d42da13e255552862829f94f0995443c89f8994e4ada4657c3dccf10e4143050b28a26e33a1fc2a537504c38b316a1a4a283e8f70e66085154357c48c609852641dc44ab62863050b08913a26e5b8b55442d51b4a5670574f72865b48287f0de27446d670c942c9fa52276968a52aa20571053d8320424e44a823dcbc89d27659cb88832724c4a890519ea480969485ba5ab89311535cc339850f757410654a7e262d088909b9124fc51c4d262415491633421c4ac949252c88448b51d43dd390948e22cc4e9922ce27c27c9d14725a518a694529e4dc3a9ee28e98851a161ee2dcb987d1661ac519474a41dcaaa0a1466498228e2cc438439762d45b8f55451f)
(br 159
(k 8 31 0x49a5294a526488512e4e4a493125a50c8387f266538609ae24427cb5044982a08948ba23e938c2204a79070f226c288710ce2944b87f1ae1d44489d1225049390e1922d48b28e25285853a460b52cccf1291827b859996060a3ec29432a65144994119e4cc9892d13622cb98c2a5242ca38a520e5585540e68393e608d72a22945592a46c3228f8412ca274a58890c94a44d85124e0c265830a8a46cac9490d71c4224b5161196514cf07126e50c4e8aca5224c459330be33c8d848a3e558969711922744891b29240853825d273dc9192d20e5248d8cf504584a58a4a3e274939661564a8244b94144a451cd72361ee558c2a0a4b42ad2709948c29c950b1a0a5998224e252c7882a3e2045296b09a554be92d27646d312a44cc166c28adae69492d20e51ca88f714749c5c4988f7172245430a72042745992a48d2f)
(k 9 39 0xa39371ee564a90b893303356cb68a4aba2dc305470c21c4989525642487526e979613d4cb89b26e21cb19852ea55c2ed5d32257cb4899a8a52c7b8cf0e2584acace23c21d4f105554a8830a7212f2ed4d0224c7b5258c2255736a674b695f10e26c5bd551ee549311ea65c9c96129e59c2fa4bc9c96129e5d4ac8f72ce54a6ea0898a861724f8c4a5a41c9d85cd2f27609a1523049f14a574c08390ac982449070ea53c48853c5c8ab112574489590d62ba839761d52f0b32765fcaa991132225050c14dd4914f25e5249da620a32e5510c11464bd4d14f20ea38b88b34b425e449514e458c41a528f8b292926241c969591ee4ec4785da9e27c8b08f1961ee488b309f0531565d86b0fe35c4c86ba8ea08a08b34bc3a94d0ab2822cc57d470f74eca68911331d42788b0d660851c6095253c7ba3e4c5270c1060941524409764b4a392912927c6b85da4e24417c8f87113223c9489f2ac266a096720a27c9d94d28a4c43a92d10247c309291361a43c96e166304a71473dca892a1761768285c89393325a5c4449762542a428c5997622c359824c4a8a921323a8d70d0a4e48a1625e1162a4528812164cc4f9766485d85d92a58523)))))
(br 100
(br 148
(k 9 37 0x6292f1b61b63141e49d1661843a855196216518f711215d09d1128b90d26a47c872ec26d5904d9763ea4e0eab88508a32dc5384f8a32e460c5c9152b6514498c50fe4ccb392f1ee21c538610e247c8391b2b22ed511820d61de5b9592c64d49f9170ba2643c8870ee49c498cb1361426282dc46ca7216a2829d454ccb0899ab22664996d06f0a74cc4391b45426c6d8cb49c304192a41263888a8b7304b095114e1125087d27c2a49e8552b253c4f96106044fc45224468a12368a8650d620c5399711e1121554f2865841893d0da6092f28c2364cca925e23c1fcb741c1c50d1726b86391a5092f27e0f42284d1ae1d42e86510e2143c86d0ee23c919171b611e658d78b712631c3d8870aa5b435ac2146a887d07526c1523897652423c3892f27e47c3692724645c890f724e4f814221c2486d2344d94908a134a929c4c82a561142598548870aa1ac978b72364cd071072e445d413d42ec21c8f0521d43589ea3624c4c8550fa2242a49b09b1dc45cc51ae4544fc5da961762244e93e54413a5d98222a26e46cc727a2a4b71630b746d0705da2e9785d9152cc5c88a91f13e5185e515564eb)
(br 156
(k 8 31 0x3dd170f74ac14e14cb98790d652c9147c638294912ba5cc4c88f3dc5088b45c9e92f2b2594ad9472661e46b8931467586b93628224cb30bb5445b87b88712628c53836c5193326e51c9e87913a549ae0a9514b70eb31c2dc43aa21d628d81171091544b694722e4f4a297617647d590a12cc5cc4ed4f505151ea0eb45cb90b193d45c4f87913635c5b8c72b236c5196526651c8fa4e15d2e25f49a93b2de1433dccb17226c6b8b345c1231d67ba2e1ee9386b60c45c7912326a2ccdb29628cac95b2a251c99ac205d94713223c4d93524430a4e26aad8db2e2504498a71662dcbc91511728e5c8489ae31d0d)
(k 9 30 0x4893a3bd1b142604449512965849d90b08587a9eebc91f45c60447d0b49c0b3322c48cb2c22dd272364ccb88d4a6a54ca68b0a7621c7582eca914e3d52f077a36c086d98141c3bc8d8a9a5e4dc9383a9660c1624b89760a1304f326a8b89d9895644d5510598a33ac83a3e0d252a7a14f22c939333023053b4ecdb0e632c498f32165c44793713607f4cca90d63145389da562848d8870b895230441a2e0b1946408913326053535c20c5498e24e5986b92b23621c598c754421cbb08b8ac9524cc2753b2046054704eb02448196369521743a8d726e5449d89d2444c854887146508518a1276599d68a8a39333424dcc085098246c638c52c25444d4b314a2e445cbb25e4ac93a0614d14d3dc9d8c51321f42a51714a1e4438db49c6b91b0b92f29a8ac8a14bc46d710b331d0d13d1274bc9188f0a93bcb394f27627c5983acbb25e27c5089b1ae938eb2ae2048d96f13627c3588f25e1d4398851121fc31c9d1812da59c4288b2ec22cd74f407f35d3d1ee53a2e14b14349c499532c69e85527e544a389128a4cc599b6304ac821c5d8c753ca993b11251c359792ce3ac3dd3714946c919330d495229cdb14f1ee624a388323648c999712ba54c2e86b2f236d970bb0bb13e29c639eeb982453526e4ed070a90a92ec598db56c20e21d5926a136919370c14ec182c09070c22148b937624ba91b4f515029445a7a5944984893e4ccbb166544a38b73d404fa7e2a464d33454d713648c5d8b712731c5988a9d60bc91b27e6445088728a4f4a9454758b718e2cc91a6a294978f528c1b6174ad8610ee53c638b32765489d28e48ca886b0ea22460c8b9762666092f25646c4cca524e8184ac519232a45b897a362ec4acf743541)))
(br 82
(k 5 19 0xa249d0d1848d9712ce4acb29590391c47796131a314448598d725e29c2c91f1768b9072060e24f881)
(br 96
(br 122
(k 6 21 0x1170a725c7584f97652c6b8ab45c4ac49ad29e91f09946c3487b91b2a45185391f2462cc8ba7e23e274c70a95845c8a48c756442c97959166a8879)
(br 139
(k 5 19 0x12923e758a14bc3aca711625c639612aa5d49eb1e52c4091512209163d0515636cbe96b)
(br 148
(k 9 34 0x1632365748f8b728e05ba5e3dc4489946d2b0ce11f52c5d8992b21fc519332368289da0e15611a418a30de26479a7e03f9065488917641c3e88f132368858778a116a0de224a912e42ca68994cc4cd530db63c525430115330de778a94dc9e85494e1de4cca894128a224bb953296264a18972fe8d828cef4bc36d051334ac0750f61bc508a72368a92b1de50c9694d27a4bc8916a53d471332364c49b8a30b71127790525e51c4794f2545243190b27a4bc3b885916498a789331e5fcaf88f41c0b796e454a90fa1ac37a920e6978752ec46c5643e9464145392f0753bc4c9070da2545ca7e6b85741b64ea92284b185196a1cc2f93f11a1bc1466d87125c274a945428d0518a2e429e5651516a4f4369e628e4a88f0f342c8f8ab03b9ae5da4e0790aa778db28c388a120e1deb8883ace0a94553b0778aa24c54a6e4c4358b517250cd72a604e9b62d45094f45401085a44a2a1934547f18a5eca985526eac8a3a9650c98a7e4ac1146d9712622a505014c224a310662c5c9ae24cc197b2e6a493120a52ca992b0ce17c4b96e2ac538bb1ee1b452c5195d24e20a9f8990da5251f27a2549f10707b9525384596e28c82846c932b251d3f16327c4ad5311b49ca59d60f342c9e8951b628c9986113a29c3a96322a2ecb30af90551cc71591464f46d999276254939150bb46d23)
(k 9 41 0x5cd3b2366144553d176254a2836ca4895176274a18775047994f276104349522369b8a0ac25348584990b2929588d9121490a32569886d8d259c514f7454aa99929a2549108aa5646d5108a94e4ecb394d13a2549e8c51ee224a7851a164c84ad315a41b6a48592b6554a296b2763dce09ad30a1b44088f0e22744a9992c215222a4fc3bcb08bb27a2a4b6a924ac3888f12aa089e8b73144c9ae1a4a689ea1611b4f5691669385a4a4a7a9786b94927e4eca7889256968454999ae818549d605ccaaa7e40d1b122254a7a8242c46d512e25e4b08b48d28289f8d72fe2ecaf854a6e23c4f8ab12a2446d94f25e4ec96a0e1154c451c36c5cc4b94f14e6b9312daa096513a3144c4f72a6514858bb52414936ca78f7256a0b32554a68eb2c231c5990310341c3492f2d22547d0998f32761f43994f17657416328d490c7897224989ae1c4b3840b3206da4e5198f0e255c5d93f1643597920660c4193b2e652c359031b6574d09bb2622443e87135c558b189149d33132a084c4db3dca2831a0e8a95315d382264839712ce614a98bb15240d0503e9b68589518e2cca695126e3ac9792d5642562649120a5651f0a92365c84882b29e931504eb21691879))))
(br 122
(k 7 33 0x47d3d58c519272dc38a622144e93f13621c07f4c51b31ca39611e64e44f820cb098e8b8799662e4a90cb18e3c85ca0e22409b31c3788f1264bca914e49c9187b854a5e5bca589b0ba1ac9396e0ce83895a2e1524b89a9461466b8751e61ee4f8959b616e59939116508cf14314b1ee98895a7a51c45845ace26a83893ac235aa48989462e44f8989660951c5171125d859aa2948810b926448941)
(br 92
(br 148
(k 8 30 0x2cc518448f708927c8392b0421ee388518358d72b224c9196d1664c5510a313e4c4499ee5d8518710c22089d83c86d25e4fc7126213e2645584fab228c498a73dc5b92e868c990b49c27c51a3e25e28c3149f2842cd610b341435c509de1128d81c54b25e1b477a2e19e3143d8509ee1ee85851a362160c451ae27ba1a758b723658c5585b0ce25c3cc7b0f721c6545a8f220c5d86d0e223662a562da4ac5105b8eb10a2ec9f99324ca392709f9954c50d0b331467a9e09314c4c4a29354ac46cb728e11e8289595d2ce1e47ba1a3080687910a51cb691b2724d48f8a70fe1c42345387f574284513621144ac611045b446c97a624d4ae9851949683c86d0e20660ca2fae21ec17ccf1051424aca390d59c9d8c514e4d88d8f714f285230599420f29aa2e22424cd08a32e6564a48439594d4ae88ba463bcb693128eb082844f94f2c633c9d9693022ecb6a0a4bc868a1a6a48c58d5941ca9)
(k 9 33 0x47ca78559a13dc67897a62779811e64ecb29692e2aa84e4284c52a4b2a921392a4b2a8a0e42a49316e5340c2594a930a26ca78894d447d6705d1e60244c86f07a4f84e45d91f26a5492f13e938b98f71c45cca326651c52d0b1661ee40828d311dea8840ab240c3dc97931142534779351022cc518b72369184e4629526344f9691465648196516e2cc3889caa22048da5a2360f74c451c9b5e49d87910e284c68413522e2a78488f7544244a70f742c4bc50d2731425e5d91714e25a6290b52c1ee93b0a5941227b91225ab381522ac2649f3dc5b8931e65345aa7257c5992326a51c27297a9642cb2a560f71425c4979734c48bad22a248c3c92f30a104c696518a225590468990fa1e4b38a2244be94d27607297917082284c68a8912314d49592caa48a89591b532a1e8212e24bc814344c45998d112114b68c0aaa664c295d2e2152a294d0f73ac388a309127c779592d242c81881236829070b29272460bb2a4508a72e24b4919ee8b95b26651c5e53116a40c595451173bc42c8126a564a889194641d61))
(k 9 25 0x13eac8bb3366345a8a3272176988a11b603fa364348a90b4c4a78a0a9e2145189393e51cb7831246989761ee20cab0b5284b381ea7616a504891412744c4b307b97636c338ab1664988a83cd4749c858a717613ec789311b48cac98a13e1764387b1561b4838992463140282131a24c9c8b32c2679362722ec6116e16e1fc4cd4b14626c4c89f20e21c46c891261cc4b93f07f1b61b44e94111221c4b93f4544c50d043a620db21c9787726625c692b22ac4c96a27a1325a99e14642c4f92f0de5646d8ef21a2652704490b2ac4c83f90e33c8d8792564bc71036c692d4a292745c4d442d3122a584c988dace2368b96f0b74bc519410a59154c43785f1314bc9689d11259c8393d22e585490c9a6217c6792f434bb04389b8ef22c3f8e22c23c98109f9470de50ca992d1c50712a4f497837947284455271414341c4bb0a1a7e27d17236629ae0da264518bb14e24c5b85a8f218e24645c8aa8222e8d8790c74fc45ca08a0a1a9c8559411669d84a95d13a4dc4d8851065045da561462827b87927e52c83ac24d4410bb27c2d5950958c717618ea3863a46176558499960424f8b55b49a98d2963888d91726a52c8699522a2d42aca135c3143149594220a5b8c898e2ec46d4130249c9191726aa289593918e4bc4bcb7156106b08c091735c604b514720e4bc8291f2ec6903c8c5126868f716625c2488b20aac82dc9307313f4aca705127c558b30b74146384ecc725626c458b31264184549b9ee5d84f8bb49c9191f4c4eb))))))))
(br 100
(br 128
(br 132
(br 144
(k 8 22 0xa68bb2d2564548a915e50cb8a764fc9989990b152a794a29aa895d4fcb89512fa57c2294b10e26ca1891a9eaa852842aaa2762bd0d2fa2aaa98c714c10e4e8820af11a91886a7e5a4a897d2da5745545797d16e4e8a1276214751614a434a53ca694a4a4aaa7a08697d2b25289d4ec538bb2161d4ae9531824a4651292a642caaa3e0ea4f49492349c2849e9ad2c255452852a1a5f46b8c14dc2ec408b31521d4be9534bc15e26c9385da9e5293731221a9795d0da2a4859551824f575)
(k 9 30 0x4fcac83dcad94331c5d959165574c586b15d28c264529b62144fd55059a7e938555950ea2ec9398d2d26b49d2fa00155428d753069b82753f11e2953b296515410b397148c6d98527652d5106daea166aa891aa2186a386b1d64fc859852ca1e4a593b54c2822a49b9811765f4cbb2a49cab8ad0ca544a79a530a50cbaa66246362aa9a52665d45bcdb3022344d9432ba074ac94b28e4ec9b9852c2a68a2a5e14710a564baaba2649793710e5049d89d4f429a15e9f88b0c2694b08871b258c595592aa15436cc70499525189db0217527ea6aba14a5d92748c294452965150d02047b9271ae1ee8692f36a548ca21c5083f92725e428290539232e20fa54ae621c7b98136a49caf09fae626c8696111a204c094b1ac32c9b0fe5f4509b6434468d73025a43a8b995e21a9391f07f27c3594621a1b63a9862dc15214e53caf1864ecdb11a2dc56897a7a2f64f82854342c8fa8a1521b629e578a910233c6b87727a4bc0ca549969f8c314f0a927a9f850ade29e4f8f729630d4515a2dd6705f4bc9b62297129a4e82649b12f27e35c0ba40a8a4dc9e8f710e2bca909d0a44fca28d61b66084ca1a296214a29370851365153f06521c9eb3e15e618b715ac286642490d1862a4acaca1524088f8af186a28ad2cc56ca393b0654349385185c54b2a43386b21a1527b8c10c11d453cdb4fcb093d574214328a906552c3a93d25e28a6b9d60c129ea289d0ca33c5389b2c230c568b70ea4345512f2ec16635c4d87b99e3aca90521aca38a293e50c36cad91f2b252c9b9952c21527589929a2344d94327a9f8a10aa28a154658a1304274ad16e30c304750852ec1949da1aa98ae873136504a198507342c4e96127a0aa54cbb0f72b44f4353022a49393731d29))
(br 117
(br 138
(k 8 25 0x3195518a2a44195f2824dd471967b8bb18624e9e95915e28c599031414cc90814d2116314f484690f72cc2cc411361eeb88349534f42b43492723e23c4f8f252c5c48fa8a266ac83a8a2a3e5184e9452a53514712b31c990124a90812cc4d8892961cc5149f09f23c6185498e13e819594d4c1814c65a6aa996d21c4d42a54527a08f11a28ca95bc6053708f54c28d7310a1d44c88f9732cc274509122422be5998a28a5688f94f4ac2b50309d23e618818c318a27c26e9093a56cb793316657a7613a54c998a78c490251caa9514f4d489b8ca13728d412ca09b2bcb890313e9a87308926e0ec6191e2e240d6d103132ac8a982ea9e55c4f52b2aa47c4f5470874dc4dc9931d23)
(k 9 31 0x978bb14128d3713e2044bcc31591e43995318e0c52a44f82ec4598aa984e83d95226c499020af2747534a13b15e1ac6194a4782cd3b4dc22c29537102ac8c712f18631c9f83913e0f654999081a864ec9e8f72bc598638a913c4dc9309d2ec5845d8a93b61d4a68b34cc2bc5495f14a30c3f86b1262c22a53329647828c638812962ec599b52ce9b94d266e28c08cc8ca714ca94d54d351611662ec62855102664c581d4c554c23da516d2baac8c721411a28cd38c713acc97129a26627c27c6395e26aa69592da146608f613ac18ed95231442839554584204a911e5644689f1460815648513b16e9a8a98c52b252854b163045bc4295d2b22a4af09da6a22c31a6e18a2bc818ea06e40cac93f25e11e45a9a2e2144a68e62a623cb798613d284328812b26144f88526a2945492b0c321c4d5270c14fc1fcb793f4dc53c2849f2ecc748c2343e9522be5b87b296152a18a312630c598bb14326ecc8b093a112e2a6a4bc2e83da9a60c1c92b050a56b694903e86547d5b4a908b274174552b25345098a2be5357d14d4f4564b680ca54ac2278c12d22742a5830720faa492b14252ca6832aba35ebe93d0b422c9a8891425f43e8ea94a425144a4c989a8c7194c88bf8720cab58608f62b6b68aca8a5cc7156726610a2ed4d1354ec1949fa9629e195831770f71165957f0f657cc494d13e2749da56146a389a8a929e4ec9f89929a60ca393318a3052312b1762b4a889d4bc2344e86287d26a5549795218e9588908928c3a82a9423052106b26a4ac4e8c72942cc638909422ec528a330d1f))
(br 107
(br 139
(k 8 24 0x13e5381934a54b1e4aa91526a29e26a9393b286554a987910a9084fca588d2828a93558ca913f21c26c2e88529a5144394140c9fa42a594926e5d48186928a434be95522a548852826289e9b20cf22d672b21ac20622c5bc9b2f62d63995f29e24ca9062a524d49d94f0de60ccb21a23c1368193a6d826c9d127434a988f10a4dc358a71b25281e47312626e45850d2140ca294109d13d1e52908b1ac4dc4dc9dad62424a4ae8a750c4799336c1cc49a1a16f4f49f2bc2f653c730a93cc1ac830ee204478d918221c4994b2a697823c3c89b49cc3)
(k 9 37 0xaa9461dc4589a9524fc52caf983216a29030a3564564c50c31745082bd2f1355642a4a30ea4cc2a89a92f27428cc30c551426629cb194342c3b89b26e564a393b25e4fc579b61735642093525e5a4891429482aa13514c8928c478a115227461a4e59c359532c64ccb70b75344a53d2a221415f49c4d47f252534b788725e4fc53827a9625e1bc2f86b0fa26c9f94311e20c4994d10e36ca58ce4e8790da1465083d0e640cae829e93a6a2a69f89d93a1fc4992926e5f4678872a652d350ba4590d0b88d252d3d08b0b0ac62dc499850f299aba4bcb494909ba4e26a9995325e525750438f324e9a92f55402d4a40b5490325544398a4f4a58f31294bcc28692ea5f4c4ada13e0fe1f94a0ca4d4a30cf14681952126142518ea13508149c5093a1743c83d2ba1d48907d1272dc5290a0caac89b89b8a524e1d53b29a10326e9a9592ba554db14f4bc2a48f16f14d4ec678930da4285753722c2f69b92f27e50c9386d1162a4678c510a5bc7309d3cc1b4294ac84f2e65753b17d2a479a1a13309d2a49393f4d4b68790db1d4ac81d44f285292bc1b6204a30a3294c34840ca5187b2ba5648184e986284578793641d48194525e5944bc9d95313e2a4db1450ca94982152296a295510a55cac9752a22dc9a82aa1aa084cc550ada76089275950ee6d851aea1354dc6909ba76a585d18349c152a09492e2624b49552a25956f17526a9e829c9b9332de9d9276045f44d93d5b40e23054556449c4589d89da4e578c50ba4fc549552828684f8a4a664f47919e24e5b4999593cc524a59752ae1a4c09030a34cc4ccdb14f59cac8ac8f226a9e899a6ea384f8a721c21a2923485d26a9d97d10d5645f4c116f53caa8a893d15727e544a59034d4a78934dc5bd3348515))
(br 97
(br 134
(k 8 21 0x12324224c4c9152ea364a28518a131c4c88731e3146cac653c06f28ca10fa3149d8831552706145c9582a840a4e294639291271048b92b274af8949b50fa124a996722e48cc284ea421b75146d14b1cc95a5e04d57549c90850a5e294a328213a8a92b2c61461bcc70fa314afa0607f4bc9d9352fe2424bca288f28c8b95f29c1d4638509025b89596624e24e518534948aa554ac8354bc228508be11a8a92102dca124e21d2f2426289794a0672947f2ec2e68a92125608710d4528611a284bb14553c514c7029a565cd630a325e11c3f88729e23c41a4e0a328a28a4385236c4989d94e20c2ed2b08f10c59b5e2462566d91725214693893a2a2ea90895966ca81952f2462ca9492112f4ac59af61426284792131a0f42a8871062ccac8c514e24c5187158428a4acdb294af)
(k 9 39 0x58c05d88126a91a7a28c7515e23c5d88715c62a425ec318931715854f30612155c93a7614f4d4938c134e624b6983276aa893ab61b6be824d212ccb289d9352c2ac89913b13d4555f0810c74d56703f98e11e9aaa626a53c9da5624e4ec24c21cbb18a2b4ad9a7306a79592ce2644855f07f54c2956f40c27aa782095e0feb687d0aa5a4ae95118a194ac88f2ee5fcad95709aa069d8992bea6849d150fe55c5d97d12b31ca6a9212b1d223d350a25644ed5b2aa28ca793d2de60d4513b2be242939531325354b14512149cf30628a30ba1fc4089313a23449d350d61e49d8a74542468a92b36c52a8e028d4f40c40c5687713629cae85f21cbf8ac91e535232be24e9e84554f11e4f4af9492ca5b4a10751274554729618e599452763145283fa56a084787f0c62346297b1e657c4094b2c64ec93a8625614a8195329e5145686527a2cca0a5e10225e5d8a198e24e578c116694828d292a61944c8ad14a364609451470ad4a4055284a32b223d3512722a4e84e99152c1e4939322942aaa79a70ba454b794b25649d2131d1f03a89aa5234ea285d2cc8f94f0ca13c318819b22943f83a94529a4acaa83f9b2584a586b14a17c8f88712629c771360234734bca12ec4a4a089924650c9d92b27a55c438ad1362cd530790bb58c81027a9e26c3c87f0a714f19cad24209e608608be2425791f14a32c4793a25e07328a978871354eca18ababa58c5852308f484af08f1fc3089189d0ee26c3fa2a1452bcc12562869485690213aa59b612120c106508ad0ca5543c94513a578a18760ea5984708317c4ac430d613a3f91f2fe2940bcad84328a58c948790d647c9a8530ca4786c8870a58be0f2248b329e47ab213a5d8358ad03f94ab785708f0271fc90aea11e1fc9d05760c55c9e92b24e58dbf1762849b31d17))
(br 147
(br 87
(k 9 33 0x7517d13f5d4ac8c71662a4bd98713a4a4dfa7a53c5d8f32be5dc53cf72665f42753b27e9a82e64cd9527e2cc478a92b29a8f32baaa84ea5e3124ec854840aa9097d0a4031664a325ea08a0aca2521143a89d292634529752fa594aa92b282628d928a06727427573074ae61e4c70652b25f4c502253531cd785f2b23144683a8ceae8798b3116304468992aac484487523c554ae8aca52234c490a2e6528ac8f75141b41f4b32fa1d4978c5083504798bb36517023c4e94532e9a88b2861d48188514a3cc2b89a89f1ee598a29368b9373021ec519332b40da57c909332b23cd351374ec5956f27e5042565987545c4dc998ca1371fc5d9452a45149f13f3144d45193d2d252426d892824e8a293f0992829e92b2be45c21d5909aa46908225173a448c7f31d150a522a4fcd695528a6443a8d92462ca15c22d5b08f57c5cd290fa294a2852932315590c50a62244d9452aa9784189a8c1a765d4979462182955909928c7f17611253ca194514514ac18a7a5e13ad69911895d44d5b52524384bd7d24655424879152564224a513a2be3f8c509d4a44a4bb484958365351664bc8a8a4ae62aaa193725627658c599554844ddb50d92e6a28af937574595293dd0d)
(k 9 27 0x2b44e8508a295222c398f713d1522b44e97d21a53ca34543484e8571f4ad15253c3988b27e28c9491f11a4ac819210ae2748512b0be4bc4d54f1ee2a82853522432847d9727a58418e8a8ada6a568569b23dcb29550fa3a89a8a32824ac9d94324640c4589d27c1ee5498a1452b46299608b2b4a18cb1fc1dc63945206206448f307e63c3144197d2a417d5f07a116ad87f08928c2a4a284e8be3144293d4bc58c51a3e1021f4328771d24acb28710cb22c2e88512422cb30b31160ee4e889146469762da10d31c749210a128c9ab3a18ea288311a10a28cb70b753c08221cad1a431c8912b24245c3f93a0fe1e48a8b30ce11e4e88711608f31ca32a42cc4393f146c3860c6f0fe8180ea59a1a5149a9470fe1f4569171529784fc458b731c398599b24f825e3990316e48c2d9150ae27c459592cc749213140faba88d0871d24e8a797322c22ca10a28ce4f8b714b14b286c389d4a4242ba89d5bc4bca309f20645453c8b0a145c511171354a45b88d16640d6308728a0babf93d1d213e5b84e9463185483fa420ee978b33ccbb26c0be639330de47c79903142364418751031b25192f0a300d8c2b782aabe0de6c8549ee21a1d52f033a2e4348f03a91e56890a3e5987b93e1524847f10b2064484d93a0f23dc4d83f2064dc3f959242364c509a9411424bc9982c8a7a6ada8aa17cc4843a460aaaf82aa164f47997323e1170fd210a12826c976528c1))
(br 87
(br 167
(br 139
(k 8 21 0x8524640c9d8bb326504979432fa4ac5ac97a6e0aa948a5103514b185d9e605567c555890b19571553515736440cad13715aae84989a9b6a28aba1a4ac64d291593cd61054836a5e418a193e0ea4d87b98e13e31ce909325e12c17c7336c20c7b92f0ec20c908f72ec20c8b12f15222cf35ec0e6b58572e613a8189314150c5ad2114517350d290a91062ec6706d93a2e29092b55c40c8b1231ee10e17855cf720c20d430f7242678399d20ea6086da0619e0822b8ce10605691ab66389a8ab9ee36c9495d10e8689e9592c679b2a0a14d436c8d2aa29424c8522a1c431c9b1e622c294a928a47814c7b9522524283393a27c4d8e908b4dcc5)
(k 9 30 0x2069b90a264b897d2be534b99751874f4a8b125c4368932ae1f4948ea0c74f4a52b604e8835bc4788b252908519ee9d9652069b8919466bcd998719e57ccd88f2e65f4948f72769a863b261234845d92958c4ec9498a09f17131d6f1262ecb297d2524d543014a584aa8c515217a4215c1f9431b2b78ad326574ad894a6e9f8f30c552440c6393b29a1bcab9972ca5f49f9490c54a47b8f34ac0aa9aaf61032aa909354bc2ae40ca500bc549712c2908292ca52a7658cae8aca521874a53f2f6123484ae94d2b2628484ca9711d4628a92f6584afaea1b655d350aba4236d2b1432527b8ba9211354fd550565214ed4909aaf63152f43412967c5846cd292865d55d1762944a4a91875cc5bc948c517620c9d18210681a42152a486da5e4dc9e97d1b22b53302da518a52b226449a0621d2310a2a46795b2c62b6ab97b18a4f45d8e91ee21a978d92d24a5410f306f0dd45090a1a2c69b9491354fc6393304d52107519e9e862d9521cc72762b20a34d44cb2a86859d351e44ec8f2660aa9ba4632a24c999493062649093b4ac276819832e64ccb695957c4aca29e604eae29d98a32ab28a884135231cbc9451e623cb796d2d2594aa95918abe8628819752d255c5493d0d23dc9fb2a56ca294950515))
(k 9 31 0x1370b094a0e60d22b281a6a16e278c125e9b8ae95209d4d4750a5152478a68a694a4293f04e90a20c678a708523c9f8750732cc368a913613cae852a06b781aca515722da508f3cc26a4595d4a4234290a529a2a4ae98a90941047a421ee56467a6a40c5bc9e92f4dc2aec290a242a489aa7e26ea084e98a8b8bf92f11e1524bc9d554195651211a927a48c4e845c69504a8a6e554b89651215f416b4f45dd512b69b97327e9a82ce8189ea4659459a6e4fd2b1492fa9983989baa25548b9211412aa56d6930e1551525053755c4793f266e48ad97d5b42743298a1b24855945457caba9a6d4d08a332a5ccc995f5c4ce9033066349b83d2ca4fc195624b08b32865b4b994a594369931b22641eab256c278b38a32b6565350c52a43dc62a820db4852f052aae4d51714d1525b4228552c245c908a1574604ab95d55418a90a9215d0ea2a5650a94849aa5204391a4fd231321d4328a10f26a454949159302302218a94d427e9ab2a0508655743c8aa1b4d083cb2a5c429ca913a9084c9595b4524c507baae57d2b4550d05d8de154154730d657435e9596b18219c948f311e64c3c96f26e2561ee59a5e25e5487baba25ed3869cf72b46153f0b1a6e5746094103d2b44c8853065bc2b5292ae4bd5945c434979362ba55d730215430e62c259858d9f2ae958a195a8b97336c50c6d827a6a16b2aa8ba5e564a8a063a45193308707ba562568686b16360c47a7610a13ab186f07633c3388f45c434931672fe818b3b4e15aad8b39465bc30a56d3b4fc524b3abe55443440cb18a90f213a27d5127e5e46784e9269a89d9ee60c36d170d932a51a6e25659c498a35cc4fd330a31b64354111712b1d240c9ba6a504aa8cf2de26a9f8a326c15a4ac5993359cf31570651369d8c52aa5cd5945450c5bd2f1162cc7995b27655c9b9631465cc999654f545))
(k 9 32 0x1412a4308378308d640cb789f25e2146d8310f225e54a2e2ceac863a860a945d3f045ca90fe29c97b3e3dc184bb0369b88f065a2e23c428c72742a463a3e1960715043395f2863ccac84fa6a4bc4288b8d63a4bb0f222e1acc708756c9f84bd0d5bc2ed1f1542a4a306b23e858518a751c4bc9a8f31324fc4e96f29221451851952b98c094b2de6644292f2b410e638a912f40c3c84d5410f64ad4b1362069f819d352565d8a5a1628cd90a325e998978f7116654b98a32b251c99a7a08512f264a311a4dcb195710e17c4585398a2064e85191e45c4f94f0cb1332cc9194f23e14647c8f10d2069f85193e10e28cdb0d9214a511f0a321647cb31454cc18547030a426d84fd0b11528c9b09f8c21c89f08f364268519150be5148b9372ae1a44f92f0e65385192116f13e2969f92f26c26cd918314e43a0613608f26c959291026d93a54829c4588f484ce95b25e45ca283c8a926a52c47a1a196519ee09b29cb794f2a6544858b3246274ac93d25223c40c8a93d2ce53c4f94613c978f726632c8f95a1967b8711364548f9291025bcc393f0de1164f8a7052a965987b8fa2962d8531213cc2cc6709e05322c872861eca925e2b416654a06544cf16e9d8c1)))))))
(br 132
(br 148
(br 122
(k 9 29 0x1ee5098e1fc2b48b1ae32c8d8c32b2214998a995e2644d85792649ca585491b28e35c6189b2962bceb25e216518598af1326780e66389b196a988b15e3ac5193310a49c4993e29c3dc194a089318e518af0c733c31c8d2960932cc639d630c6442657110224c4284f0ca52cb90308a128224c3e96f2cca703dc32ca7204508870a32343e8850e6145613b66649794538a0a146d9115e2c20fe278e20cb584289790b22643893307e5ccb399110a47ca392f1eeb68b698e54a7e14242cd08571b4938f706e27ca33021ac2a4af09215ea084088a15e204196499461dc598a70a9704d48570ea0a4bc94d0d6328550711743dc7d09395e06550cc897d20e56c939521d42a85d1fc3c82a4519424282142041c4308a3194204930e62856505a15b0e62bcb98ca2857d32a548c358430a5185d10a42d51032ab621457851c3e952a792522c29e21cf731cdb05985189e4685d14e194a58852825d81c4418812a2438850a95645789f93b24e2bcdb0b34bc9e8548af26429c184855042ec3d89b08d29c4c94108f5442a51f13b1d415454a16518548a20e218e4089b0a342c3c8bb35e0ba6049c9372de2bca72e4e5)
(br 114
(k 9 29 0x15e979a30ea1dd711364ece284fb06518b78ba15e35822cb352ca68128870e630c47ac21266d93d059484534b709909b2ec410af0d91261fca2855234929592ba614b08490ee1942c8b71f41b21ac4124e1fc9c83d0da164da9a921a1164989f0ba2dd410650b7ae26c8f20991b24584d97636c610b09374843b88f13236cc28a30f226c3993d0af504a705d89326c328590e212c2794127a1cc2ec519861f4438db1960239466188f0be6149e89f1264cc4585d9360f4438730b25390216611a4d88f19627c3e8af242428169652fa1694f4a994f097b52869c128a14e2eca788111eada82097882408519362649c8250b76446384d94f21c1c8c30cab885055b30e2ca978420d610e30c595441cc790ef0de1cc4787d0d627c418c70811fc30c870ef13e57ca787d10e5dac214b29cdb07d1065145189b07d164af13d16f1023f88507f31c604010425443092f0b0a9a578bb099a6ebe8c6b3a2fab8a4216ebc93a09eac20fa3f94b10e56c6d8b09461ec0e6b091e4bca293a714cc8530ee099544590c31c42a2388850fa598a20438e25d8a72ba5c446c7d23e2345149d19f0c21cc4e94f28e6d8c68db0c4ac81c4db26623c4f8998db0ce1cc29ac249c1f4cb1d60871743e9760445b9020776449e94f2761744288d33a764c28714bc1cc5784d91b21c5387716e13c469261360fe1f4a70a725e3989f13d3ac584b316e194790991361fc4584d23e27c22c8709b30e4bca794523e5c56707324c2eceb0874ec5b88d28c0ba5d89315e1042c89d144a901449d544638b70da2143e88f1022c2299c506529c2864e88711e204195373221f4b890d484584711670114bb1948138a5c4c88250f20ca538a69614845cc6d0652645849d28c10a10e20427926274a68278c242d833221e44ed4704ea5ed78a696148427c438ba1760e84e882a784fca317653c478af10a1e4758870ce24c1849d26cb9)
(br 146
(k 8 23 0x1430c11425445d89b2c2204b30498d94fc8715d28c26c9e8a17142eca8ab252c3d8ac8b395948c8591b13c544616bc4f4a104f664204c10acacec883d8ba332518cc91b2ec5c4b087205d4f43c91b286e293f31c27e9e9591762e2518c70a1714a59161821ec1195d0ee26c1c8608ca2cca590b18e6d82ec4593723e28cb360c194204db03a5bc4f8af1b21466091b176538164a590e13a2b4cba5e142574579361764cd7314b58427e9788a11a1166089d1322bc228593229e84295108a11a578ae9b23c8204730fa31c438af1742cc539b677863851a7e5a49b9472a65bc51c9da5e5646d89793752d0d)
(br 178
(br 84
(k 8 28 0x17121a29c0c22ed6724e5c5610a23046795d18e514215912a627421a58cae8c118eb9885322604b88b896133e604428c10ba27c4c94536c1ee574db30a5c4a791f17633c468a5a1a1f8261b6508614a789b21a4bca287e50c9e9910e60b094e2649e8c123e1f89318eb98a106a2753f1430f221c9e96346c21c284db08733c5b8c123e1746385c45ba5e5d8a73bc2ce998cf14342c59ac21f4938bb1ee57477893a1a47c6516e1369d86b94b2ba6e4cc9c52c69e92f0a7304215450851cc214eb05d2844382083293f29e3bd612c627ea2838b5a2846b5b50f7434ae93d18ea080fe51a7e2845d8b319e574a98ef0778ca53c398851360fe389b63dc2ec8723e25e868b705411426c6509b1d61ae5192718e2ec398871ee1344687d5844e84e9420ca29cc10d481)
(k 9 29 0x6c8b318e3048d2e2b8a1a30c8f9663ac2e95928a08ac88252a627ea893d3021fc2ccc71824c860c28d0d11e24c9e953234350932a231cbb06128425e8697d27622c6c91b0da544508c31824fc9d19908694f0ba5649393d30276460932544b08ca29e639ad30a574428a093a284af02c95e04e94e4fc499462bc599860c43882c94257421cae8710ee5848699f0c232c538813dc14e2844986b2de2ccc30d426c8b0453043050b19931cdb16e0c10c12ec6529e094678b31322142ec9313628430cb71612bc2142bc8d9b2438609b631cef09d16710d25e4fc31d5b275410a21c4186b891f0da26c3c8b69025995309d3bc1c430b6a2de6d8c894b1764e41489b0e25c55114b0af136c889d0f22dc5386d2345bc2bd2f41c1b44090a176608b3a7a16626c248790a26443089d5e4ae85049f8af24e5a50d10d56c8f94313f31ca88b699954c4342c94b3bc29c5799936c64507059b229e84eaf227e25e46ca99632fe4e57308695e58c3b94b53c435070a33ac6b83b9de3688695b23e53c6daba304a10ad90260c49cc394b4349e95308708a4f4ef0ef18e4f4bb08107b284539b64e442ac23a83599f14632c598ef0c136c2bcc72ba1464090d15f18e4344e976176508a716e4f813e30c5792735a26c9d28a0d65d9de2cc2ccf70815742cceb08128c5c4c720e434b9))
(k 9 33 0x9783d32c908cf1b22ec399691862dca882693a1648113214328c2287b2e42e4392f22c2c89390408f653c6d95b0724e44c8c21514fc7b8af17609c299c532a484b305d902a985484ed612864cc8109d2e46c8af2f24e4ef03bd510ba264b907a4e4ad9532b25e42c93f0ef2bc4587713e2a4310ef16105d5b5210c24e58109093f15a2e57d09d0b2548c313e54c2424e9de1b6858b31b22eca109d0b22845115113213a22c6d8b09522b433cef05d4e44f1211462dc568a795252c9d8999de0ba9c8d91ec5b4b30721841519912f0871330aa6dafa6bc9f89fa1648d4f19d6544fca592f2b228c7b89f2b45c4530ef57453cc2aa60a79b65c53327eb6856cad24642cb698e27e0eeca8850a92345395d3422e225e509de3425c4ad05c86c91a2b4b6ae21f4451791d660a3e0c72349b0cca7e25e47c35887172164a88a79b6be82a4bcae22295d06dafad08a595d5043c95319417d2a57b2b208aa987b92f2b26c53f1911828f86cae2e28568654c734a734539b530a3bc328811b6b884694232a684c12daa184bc518a10204a1132a88c119ec994b15e4e4428db14e182328a9614645411754506c84e86519e1dc538610852ec6c9de28a4585095b2cc20830c9d1166d850932c288d18e1c4609415342faa0826c8d059c8d2da5045b862a78815c46448507b2842e94d2a21a8af2f2634d494d1ae15e5b9a1186564ad95d27654c9793913220e4bcdb1762b4284b31dec288d0e229c638352825842ccc14f486875)))))
(br 145
(br 160
(k 9 25 0x15e6d9611d649c9b91b2ba2cc9f95312f43429c3949328c655590a3174434cd1911caa88c714627c5995b2b2b197b23649cbf85f0d65bc2fe728c71fc579330395072663ac939751d4ce89b15246d2f2a65d8334a74ec4fc13eaaa0e2a4ac8a12a620e9b85d8b79ca5c5512762952115b1525ecb39532424384fc3e8c73346587510619a5d93314e5441d45295a15b59cb31222745149f88f10a544568f52ea4ccae91b20e4dca7a5e2ce4f8868d626611e32c97ade2aa3394f0115d52133c13f515552fe5bc31d212a62aa28c7507f33460c3aac23062cc654c74dc2aa6399e1ac2ec5186350cada1613723c2a26d95e33c5c4ba965091554b325e15e14663a861662a6b095d27c5d433cb99c51321dc2c9a9194a90aa9b67a830454aaa2646d9651ea9f823c2c93f25e3b83b90a57450975484f7056aba39453c51a8624c1667b95d54c5856f0871469f87b8a2ac2ac8b08e51742ecc88d615a294cd14f4bcd9)
(br 144
(k 7 37 0x15153c8695513a214729270555549d07214c479ad352604c896d25e5dc20553236284e484d10a1849d9a514f5d4555850a7aaa1fc1f97714e4ec6799f10246cca9272ce5b58d172236728a68ca2e22a453a0e2e2a8a6629aa19370a794a4349bb120774fc939892ba4bc9d8652a229419455449ae621440a867b85c94d21ad08266aa9b531ab89750ca0b72744f98119a6b4a896d30ab08cf152574d092710a2950b0b08cd55559)
(k 9 25 0xb09271612ecb784ec93943285a10a32c24bc5292224ebc8b399e0553655905d946c083053b06128c2b90b574679373262eca796531c554b888b10a564284b2b222b222da516f64d3f1592a44fd2f13f2741144bd6f14a29e678872f26c45495b3422de33c9f8391426844e94f5850d051a7e584ad8812aa53cea92f5441762b251d6143575179057ae231cd096f3644bc9f95332a388b88a32ec4e85c9022b22669791f0c2306a7973544e55146682cc579a515b4cc8594f0a130453d930a715b4cca9514095590b321c3a9b61a111f5c4aa8b192728ab08b8b027b82853f0b8aca6844d9912ba614aa8a331c5c4c0ac2b3859a5e0b895d5946791f30a6399a2caac830a7b89b15a4bcacade4dc2cc8532e41cb08b08eaa8841cbb0bb17254c9ba5e51c514a8a66604a19551672a22849d87527e31ca30931e4ac9ca0f72bc5092727e1cc4596710632c618a316631c5383dca958458555057ae6a884e8ee1ee50ca8a8e26c839b69c8a88a88e20c723e6e4cd1765d4ac93325e4e49d98359428a869222a221c838410f25d4d39832c24355d10b36c19a4085853f26e5bc5da1a55421c9f0b227e33c53aa24e4a289db062444fc63966342ba8b0ab21425445da5e36d8908f8bb2ba104a31894bc3886249789d2baa890210ed38791b64ece50a319a1b26398228a21cb28998d625e869552764e4434792c246c434a88b92c22ba8d9462ce4585190d2a64f8c10cf23e63821d2f4fc544639431793949d9392c229486ab209c98e6788108b4fc1c8d7aa227ea39830f630c5b8a312650c9790b18229c9999a14629cdb5c525)))
(br 141
(k 8 29 0x13f2aa57431cc0aca52cbe860d8924e50c9f99539448850a1a26e4fc93a9a17b624a68792ca4fd4513f304435712a22de4dc2bca714a1434dc518c72a65d85da4e5c4af93f0e53644fd470a356c2aa938a73341de5fcb095f29c9386452124e5d94b33a51cb89535d41264f521121294cf06c9de555650cf24286945504075334678bb122174275211422945c5650ca41cb08484bb394a3a8214a484aa8e530a5f44e8f52f25492528a0af22ca32ce2aa2a4d29071ea664a293d30a1aca68811ca32c90a7e1e53351cae9b92fa33caf94b29a2b46089b33a3d4c297f0e559c1ca9e9472a4a99512f25142a53f1225c420c2ec6695b2de52c6092629c998a32ba3ac6195147c364b9a1a27a4fc6ca4e2824349ea6e21a30aa89414852f)
(br 143
(k 9 21 0x5c8a51664dc668ad18259c6c8b714e1d6548cf021c8d15f2e4a68a53943a8cf14f1024849d2ec2ec26e729d628c2f8870a952c7f05f2964ccef0db82dd7167c3f97630cb788f54c28a23c5689954c9e8eb31628cb79371724e45389d3dc152668c089e2a2604528750fe51857551194498a88f660ca58a709298eb892f049976186186758a5152519370a34fc54cd0a7a31c9389c8f2728728c32441466398227a6045c93f3824e42a597142544569711711e42ec9325e77a8e6093d302102304c70f2334978639450a1394a30569b2ac89e8ea1c42046c9221d631caeaa2082494c895318e7043a9590e2364a79515c430c538c1152564ce95d24a9089097218e484a89af14e1ec358cd13a32c31c832662b4cf08f13a0e263a7232260490a4e1452a2638b70518a131c40aba0f69e95335e244998cb18518e908533dd3b0b393d28c544790e54944f4bb0e54dcb78639531ac624245594fc1e5270c724a668575532a2554545591255c453cb94850b)
(br 146
(k 9 29 0x172c9a6660cae8eb5c56118e54cb49452aa56c4293924e33454caab1201ccc75c4c498316e30c5199a2045995d1423044e8ef5943949097519ea586690e0672bcdb057a426846688b1460f66394b2ae304939334f4a1867ab20c19425bc57a1a3bc5685098e146608584a13945f49113324e31c528ad2ba2ba60ab26c85944edbd0814fc669395841887793f2864cd510ef5f43349f89313a60860d372864cc9393b16431cb289d5c419a77b3212731c9b9461461fcaf85193e27e498d918e14e6192705cb123c8b0a7a7285d849ca35844fc63a7654c9b87928633cb8a1a20e2665c4c136d4719114b28a2444094743450ca39575c47586ca6630a19e7aaa22769e8544b310d5c4b294756433cb29a52ba30cb489b1b21dca592727a3aca387f19a2753f03a971322a888719e50c8697d2765ccaca4209d16f4f44f54511a5f4ad9bd28e11c869a7276c48a3ae212299848ab2312909ca2421669f95f28e274c10b30b98ea166679760fe478b8a1a1664d95707f4fc11cad26e2a29e886a4e778a983a97127a49c6693b4cc869b6978b78cd19e57c538831262de4f89113a5ec9b8a391628c9393329627a2faa59511265545c45c5534ccb796b2865652115f0b328c6389b14a29cdb09e97613e5184689d93a5b8469661274845dade2a25bc992b224e4885184ea42544b93950b)
(br 162
(k 0 0 0x0)
(br 144
(k 9 28 0xb59270af94f14e60c57a6e16b4dd3d3dc137654b0a7a2e53b1416843dd510ca6146157116126e6957d07b8b218c209261ee14e578aa8d7504b894b0fe2e42cc3d89d106544c733c2bc9fa0e2be5cc9e94307541ca98d48a918c9d86534a2e4b094f4ccac83056f1862cca98532d61944d8a704e85094ac28b31825f53b09d1043dcca97f584334cf13b13a638c39720f714e9d9a54344cd07053d3b274838c34fc16460891136194a784121a499515353d282294308a30ee154c089f1662a49384ecc1152614ce9a92a29b97d07529c2445499e14326e3a98308226ca893d5842350d0f708d4f4838a55341d4930eb014c754ec1495e3045487f126328b92b211eaaaea0b22842448506731cce86388a52c644a52a64343297608393a564478b330a2e4a79614cc274604a5813d2732252c5dade2868383f10e4ec518b314ea082756f61cb0a7a2669f84cc0fcb58ef2ae9e891504ac8b31725853733a728728c5a9a2eabe9530ea29ec889b97d14a54d670c2a9a66454d333422a44098d34e62cc497d2ce2ce53d4117d30a9b8a8aba5656d1a10ee8683a9332ced28a88a7ace634434750815b4a593f26667a5e2be2fa3a93f16f58457d5107552c57c653062aa13a3a94f0ca998aaa7a11e9d8c6b0a684c485f47513354caa852cbb14150d5f27603f976afa7a13d4ecb7394136aa8a12ba4ec9e8b0955394d08a217d2a4599b533e574c486514e52c4cd8533c4f414e1cd3d5749f853a861ac5c97d29405dac2c69ca214529a15650b)
(k 8 26 0x3fa7a3946d82053d10e2949d0871427793f2fa2e4859573062dc478b315e9e8ef10e334ae8568c1364ba97d0fa1caacac2142d88ad9610e22bca793f2865bc77b2228e2dc5990b3dc51c9126631e4f47b9b119a1fca69590e264486a7215f161534408c151c9e8b30653944397603ba1aad96929e50cc893d0e25644087a9229781469f8ef5644dccd27a18e5294b1ea5d45489fa160b321ce501fcc757477887152478548e54cc9789b9ee13d1363bcbe89929a5bc998a515e30c7f36c4f49f8e527617b3945d855534be93736a13f3955527541))))))))
(br 144
(br 117
(br 131
(k 8 23 0x18c9d0ea24c0c64e935394ac8cd16d28c4888708107f3065c45094d1374bd512665d8a98a30bb4d49f14a1022864f97217627c6289e93a46cae95e1021cc628a7a5e5844ccaf172818ae8812364fc668a08c505a9983f2b24bca908110e2a4152a0abe60cb894b1335bc6689f2da56495a2a0bb1332bc8d93f4d4274c09522842ecaca2a8a87317627c1985d0f219c9f8af07e57435ada22a1f4448a113a4281e49f2e413a4e43993e2a8172b193f15e9b94325e5185094918a3a8c14a42ec4f8a69724ac9f9492964cc4a52f11e8f85b9031462e4478928bb10623ca129a08128c772ea5548a8a515e618b7860cc99524544d92609b1747f0af40c358751123942525793e3346085708747c284c30a7a0622a4084193729a4d4358af12694843a7a1cc6192f2ec27c72872b062eca509f2e517)
(br 129
(k 8 33 0x26a5d8c512621c4d4812de14c5085da4a1d42744f83f10e3d8a51522144582ecb92cc50c50d5f1725649d88734e45c9a8a94dc1745489993ea98204bb1724d864d3335c276339861663989198e2245529e27cae85d12252c9998b07b5bc498a7942112b98cca560fc458418a6256be8770c70f64d81f88312420c9b95229e4ac9b8ae1cc1365fcbb2564ecb789f2042045d96b54c10e9b89a8f66b88b93b31453cc31372824ec9989f2b24d44ac812cd150650bb274505253044ec2824e8a92beb78b31492ec5bcaf93b15230c812d61ccac8b90874bcb988ab0625e5244fafa52c939432c2534a3)
(br 139
(k 9 27 0x2152911a2743b88119631c50b2a60c3f92f0c55bc438af11a5f44789f18e4d4aa95213a618126948af314b30af11e2e4339831ae32c638cd66425235c3f86925e579120c2194509492ba2cc44832a6a5287297f16b2464bcbf8ce0ca4e99314b29a4f46690a13d174c989d19ab789789e09f394548b332c15eb58a6292b19761522844e86b10e1fc4789f2fa1662a657cbb2522bc5bd1b09323c66a7a1424bc6389d26c15e5d912a082823f818ae252852b3213c4f56d1022baac8ac8e51543945989f2925c8cd2aac681744e84f2ecc11220cb24c548598933144487f0e52ec20cc70890632ed630b308f58cb90bb1821ac4587f12653c4488313e1669489d1dc22c60ae61820fe1dca51664fcc347c1261fc22d3725219caf09115e1cca786726e0866399d15259863a3e15329631cb315c122498c21364486b0af2526289485791e6182149364c26e5496335c18e5793e1166584f8ca95221c9d17f29e27cac83f152334489932a613c6584323e0ae579768a8284b315223c9e88908f2943f8c512f0b991ea996334e59c9d88b2bc0ad6b14f08f4e49f93b2925c89e8bb1424083a8579ca60823cb99662957f16316614a4589127648c6716b25e1ac9d0bb02b2cc3393e10e2e219cce9662245d96313a2a6318830b9116224b991f14c2a53b0a1172918d794f34e578548b3304c708315f2c62983598e8d83985990223c3482049324e47caf8a51660c24795211e4e8c990661c47d3b09d3148d8c132cf7)
(k 9 29 0x14b504a888924a52449d7331cb39632725f42cc53c28c59aa2614b796b27aca9490a0ac65ad5f18f52d3716f13d57ccaa663722c6c494924a52cbe97354c505712da26aac92b0274891ee4f9a32560a6a98c319610613a6198e1cc2746391615e9b91f0b98d252431c9b8a30a657c6b8b726654c668c25485498a07331c3285326623c2deaf967146579812b22a43089f0754dcb34ec4dc6385b96f2744198f0ea18e4d89107517126c3293b11e1ac3c89109e164498a908f26e4ac6d2bc5bc9b98a0af2a487034ade6582bd4f30c1529b9460c72a6214658a307ea78af2ec0892bd6f2a60ee548a99762441ac8727d2314f1ee224b313624cc7a6e5c4b489f1525ec1129baa6050a6e1943c89f155510574a11d454a560410aa2156d1740ea6387311624c3fb1a26ebe88d0a989da9e2cc4dcf7154c0b2a26e54c275816c41122a22aa6e9189b94f69c322cea6a33a082ae99526a5f4b4a4e322604afa8229ea58b884eada9981156d11254d3902bd3b176a48c51260f29997d26a234d38c9a462fe429395652915f12b3dc3dd3d2a20ea9a86391222c3dd931861ee9189b1351eeb38a98528d64942bd4314624c4d92b18618e9f93709495eaf95103191e2821529e94324a57a66bb85496f07a19cc98b910230c5b891aee4fcc38579ae628549352e68f92f0af10a0c229252a7a2a259c9ba6625632d1f12331c20c4595f252152998b912647c9594d2924bc5189b9967bb160651123058b25e2e46b89b1cc24ccd09aabe0894a5431365fc5bd231551552a428c9e90a27a7284e889294a48b93dc5fc9494331457c2bd4d0de30c5293d2e235c4d9674ac31c9e86326626ca48d71725bc5ba6e2524f51f6051b))))
(br 147
(br 129
(k 5 15 0x5bcb0a9a4949a93a304548b32ba0d71d48107e1763189198a2e455d3b)
(br 133
(k 8 27 0x4ec4a47297217c72a525049a93d26628c5b88699a3dc4e9761161fd1f06757c9f86391e61c18e3dcb909b2665d89d10a4f82190d13a4884f99636c4d4b792907a47c3dcb90a361c6393d2cc2145d89d2826285184e8b92b25d89f0cd4ec4ecb72524f42e4c56cc11e4890d19a07f5bd1526a4ec948c38530ba6284093a5481669d9874349f94126a4f48b84487515d2ecc71e623c4e94a10253c2927992b2662948685f2761bc3184d89d266399522e4af86293e136669ae13a454b991f2561fc5b8bb0d7284548cd27a1529487d1ca31cc1)
(br 134
(k 8 32 0xb9ab25dcb785cd7d172ce8c517d4e4af8112d79ca5dcaf93f1862cd6111e2845489489b152244ce8b9aea234349390431ee32c638c31662dd7d1ae9d8b093a55cb480b76552913a629b10fa13a2284e8ae2441c8651765d4beada08aae8a313f054ab22bc4e89119a2ecb68c334a684ae99d524ab97d32e5a51514f30e35c3f88f32eb696916d3149c94b286949c536a1425d89d9ca2343487d19a2443dd751d4564146acade9282bc0532bc8928c408771865b45489d4542bce527215eb09972ae2cd891432b25285b9155ac13627c7b94b1b623d2916e32c598c7176244518a50e530c34a9a17f35258c5da9a574c69812d64dc4545cab22b2728692ae2bac497514a9195507b93a5f4d08cd24630c5196f0e55cc0a311a599ee2dc6b8c319a3a8a90e52942ec7f13629e1ca948651362a4ac98a27e2dc518a19b63346b8c19292d655c489552ec9189b22492a5e1ee5352b)
(br 151
(k 4 7 0x17d2de729434a430c8f14a5d49a925)
(br 107
(k 8 26 0x1125342a52912222c9a89f18608111e608852824ed6f2964ac9f88330c654a113b22c3049f03a9465cc5088311623c7995e2825d4aba6616e30cc50c313e8b84e9521824dc5cd291414cd8b13d26ed58448a356445ca793b2b2494aa92b65c9aa2a157115554a596d5049f95f27232e9a94d2b24a43084e9862a4a1949256be85788b0e6244479252aa4d44fac23061735056f2ae5f4aa894a7e2829988ab2e4e49a865a6e494618b70ca9332d2b793f2964d494a7a27ab094d12950c958fe26a528b9)
(k 9 36 0x6d9430c620c45885274398fe32c4f8b30a615e58c9f9772d2574a595f2fe18a6d89f11e2ccb78cb29e948548c195e5a59d0479292bc4f54f24a554ce8cb3941e89119a0891522341fc5d4a45c88526a554ba89114a4946689d2ec2de578db28632c4589f14a20c1fc8f15233469034a7a608608e52762a49f87f2d62044e89f09a9025d8db0a510e65850a8626a949ee0b99ca5797f1de4fc548a1aaa2eaa485fd5532e26d6f14a2522ec7f26a4957d09b26a5045496d29218208f30ca18fe14c948cd4f45998e2765b49e97724647cc797b29e5542cd5f11227c398c10f617cc18518ca4d4db13e53c8f96d0fe57c3188709f284478771960a113eae9761762bcb70a110e4087b84dade598438438fe5b4608812765484ecdb26a5a45088f1552dc5499a9b83fab20fe7982bc750fe8b826c504a113e1ec2893f26a4dc2b92b29e06955c532be15d29e5259b19a23c750ac912604aa89b27a4d4a32bc8f84d9761b52844d88f21c304a90552cc4d4a098d2fa5b4aa885256144ac8810c22ecc331c6285d8870892bc4f8831461360ec2f99f1e6284408cb1061dc958aa314624c10bb5cc284c30c126a48c3f883146638a90bd85248c6084532a3cca7ada4e84f4b99970ae47c438f319a494b4b12564bd88b0fe664b593f2aa57c9594b29e62c9ab0e19d1e61fc5dd635249a8c313530e1fc9db2a302c98c9ad24fcbe8578b6a9eaf8b4a961a12a42ec54b1a654be88526aaca528a8a0891aea52caf9932aa47c9292b2da53c3cd5926a4a533))))))
(br 157
(br 129
(k 8 27 0x1ecb90a61dc3a95310a2cccf0c507d0cf275750894945449a86514e48844a82578a10b32946d88b186334548c114614f07b27c4095710a5c8c115228c53c3bd752da5345488104629e748a527222c3595714e4e85c9a1524a08ab9490ea684b6959116204a88a95f42bd530c526a1d452966998418a714a2e4598cd4342bc9b1594dc9586287728230a9284ea922923a86b9510de634c8959152326a0a9e2be9598b0be8dda825796326a5a4af87729655c4f8349523145994f4dc122d49692a2654bfade614cd96311759c52422d675645fcb58862824e92b29e578ac98a2044dc5050d2b2314959ae4d4c591230a19f59c3a8c12825ac8b9511856d4af10227c5252b2ae538434a786b18a578910a620453cd70ee678a4a660af29ebf89d18e21c3b9a726633c30d9354d15)
(br 133
(k 7 24 0x8d5c4cf11e27e4887d1ca32c4189f0d64cc26c692a23dc4e88914e3145b84e83d93623c7988316e29c23d3316106b14e7294f0c721452935166518729225c85184d87a2744f87303d31c48851ae21ac4484d94e2a63484f96e4585484d98a3945c8a614f2e49f8a914e668338b713a3144d9ae13335cc1)
(br 134
(k 9 31 0x9e0e60894e4b091a274188538e66156f2e2314a09ca284314752bc27cd732632aae8cf07a9486115227e3943e86b1ae458b098331c1120823a95eba84688918eab8cd0690c7275251220a730c574349522dc564a497325657857b0608b284478a312214c3987b10e18c3b88118736c1ac9f08b26c07b11629ca325658c4195e204d7149274890ae95e2744793715257c518b31865c4c71b50af5cc26861186614b68b32baa78488a11862044d9932d632c4e8b70e61225398a27e06714f04a598db2bc4e857a7e0a15b4c70b698e5b85794f27210c9f9491a56f0a33344fc8b0af29c750306aeace2dea08b324a5fc59c29cae912ac83a89d5b4af0af4ac2ba57a9e14e9faae01e49b2344195e2746286b0af29c408cb11e1026699e8a865c30ca718b26c4fa2a53c1365b9125845c84e85194e7285498a5354b0a90e652815414a4188713a2241984f22a1cc7b18767cd386b25e5788b1020831a5532e615e6d83e9432441424bc4195e33c1a46523c338b899606b1152b2418a726e23c4495e15ec394633e1f44e98518a2a4b70c514a27c224a325613c409732ba1a4309721223183d0278e50832dc3947b146146ae88f25218520c518db09a1ac3aa2a5788119e184548cb14cf7)
(br 107
(k 7 27 0x9f8ee306204428d621c4d9460ee3384d9b618c5bc8311655cb1afa1d4b193f2ee59cda98b2ea55c9293d10a2440d21dc3a93a23c304810ce55d6f4cd152a65844cc0f65788128c9f92b22e584a988613322c309422940d28a95230c4cc9f8670fa214489570835bc3a94d31652c529612a650c6198a2922bc8b9572ce5b4548c52a222a9e8c311726c5288aa6e4acb094329c4cc4dcaf286678b9)
(k 9 31 0x4585295227c4495713a334488ba95e50c6599e2465bc0a5724638a92e6214abade10ac38cf13e4e8cb1712cca5855cc722c66861a3e2ded985987a9e84d8af1869f811eb795e538138b79575c4c512523e214728c528630c65b3a05c99eb791f14c22c8f95913e2a4489820e48e655c31d430855ac39453292578cb0398832941484799e29ca90a5116488c51022e4f70b68a796d31c218aa214c09590d222c61ccf0c323c4f89f9524dc628b784d92b29e20cc318a2a46789f274022519221828f8186244428aa3a88b3025643488918a3044f87a0a34fca70692522445389d21c0db1d4358a128c224b72b21a4c39532ae26c5489b94e4fccd1ee19d09d6a5292ae5d41ee2a8a4ab233cc71954949e84289d5b4225371533342349108d0ea4782fa2a98211ac09b52b233c730ba2845527a21c478cd1b62cc458cf14e314368a91221044289b36a4a44e9815042741820f2b88daa824959510a1945509b33653ca0ab211e2749108b36a6682213623c604db1160a71372de44aba4fc9a9392b29182a89f1161b4488a72c62a48309a93922e9193d2925649f8c71ac1cd7d0218aa0f723c7313a2926d8cf1222a55305fc7313ab795327eb984194114e618d21732a44897d2ae2749292b3ccaf04d89f1522cc3980bd3733cb9811ac09124787b98a09155c4f96f18a5cc22ca108b23cc387b146358674913525b43d92319a1124284494661cb188316626e508a918ada8519530ec3dcaf845a6e11ecea522527995e1244091f09b52c15e3a94b30c5345450c5c8db16697816692ade504a482bce92b25255317553c1552923e20533)))))
(br 107
(br 187
(k 8 28 0x7b33c458a98d63045c8b714630d1b0af29e5bc6793727e26e45a6615e15ea091b1332e46088713630c62a060fa5bc998a320626a9f8b913d19e9b899a5653851a662e43d8c118641d030d6634c198b2aa524478a72564fc9e9372deaf89a8a7aa25bc6093f26eac826c58ca327e6054116e31433caf10352cb89572e6352306a4a665646192b45414e5786d2a62e42bccf11e4dc46ca9126524a18772be564f313722a4fcb894d2964ad0d0b795e1528184f10e27c24c8a9161265086291529c1529e94a13a46cc10af27e6d8a993f18a40c8a8d627a798489862e517053ac64cc22d1b27e21c3b85b93352c45479902089454338610ee52c408f215e2663148b2362de3e9520732bc799720aa2844e8ea30c154ac98213f2b28a857a925849e9431522e45bd0728d2906794e19f4cc3308b3cc318770f636c4998728619c4d90d1725bd0b)
(br 177
(k 9 26 0xa98ef15252c9c9492864dc4cc1862dd6f13e8a8a914a14a62877a9a21d410b7a66af88aab2266455511724342de10222c54a6664d1512b43410cc10c22da4cc750fa2e46191b4a422c8aa2e838631e655c4387d29613a9f94325615ea994d1865842827994d46cac90d08309ca6e2dc41d332568a94315922a548c30a946c5047d09d1d52917213f454454af1868b836c4fa824348b94a3f83bca98a517250c658a34cc9497f13e57c9f88aa6e30c9c94b3562522e51719a53d350afa821392b2a0a663bcab8b909b534a58a6a8629450c455374d44f53f0bfa2a1951714d58495895a1a53845455d414dc528c317253c8d92b28654ca6a060428c52528d9152a4b383c93a3bc3b84f12921c1cd3f13e19c54ccd9672be53c9f8770ce564a686595311e99854a2e26e7990d2a2459031062243d84f97212222c2445293e282428a18850ce548999e65799e0538e61fcab8cb0cb274a90ea1ec11e999821b63389b0a795722cb7055294204cd21a2e50b)
(k 9 29 0x31422c8a8a31734cc818478a499eba899b5222eb095254428c9497230c40c8695326e22a8b9431de26a2928a87b2869488a8ef4fc54c4dd51624af05492918a99a1640cb996f20e1f4c388311e54ca192b1574fc22a94a664bca90ea54440cb919a13a4d82e50729a1d49794622a86899864cbd95f2828a897a0e5196e14620ccd93727e22ca087531e5eca192b13340c5855f12954c26a9999b14a1ecc194319a2143a88f2ae4acb7a9a62433c3a8573062de81a2e2526d8ef16f4344cd2f2bc16e2745089b21a61c95899aae45a1620661a9e17109fa8229e8b9571e642cc495f5bc5bccd0525855645d2fa8a87d15922e4f453d0b14eba92530441c4a4a3062a522144895321613e4a4c119e2945c8db19a3bc41ca91153cd330a4a528684e4aca2a2845293d2ae54c67c3055f31e5fc868cf14a8591621a4a54d0204a34cd2f0931734542948a8852ea504a692920e9e96f10627e7994308b244618b92168b84a50d0a52aa5489f26e4aca891504fa0e9989e9de22e459572bc2664ac868c15049ba06b691b)))
(br 102
(k 9 33 0x17422ca52ec1fcc30ca26e4882a902122478b794e1f45b8be822d17072614ae9611e61f497b12504a9063a7ad290d014a2aaa84d88190a54cb905b87f1de42c9993f10733d51292434aa88f05548b90d16e24c3390326cb9266c3883a3e26a8a8c3092a0653823c51a2a29c4d95125e50cb090726e2ec48d0d0931444288699e18e5c86d8fa3bcaf053867454579352c25484ccaf294112434af10a4dc4dd510b21f46790b23e2442bca511529c4cca9047a2a47c99b5226eb0916ac8af97125e2ec2bd532c22848f88a9e642ca693d30422a14a9b93615e478a098217630c538a322a4196110b43426cc710b1f45b8ea19e4dccd97f2e25cc679332969a8b72da19440c855445558d1372864bd8315229440d5315353417283ade2a2a093d27e23c40c45a2e19e50c5b8a914a61c294af27e4acc715347c2042e4bb2a63050b04099e5c49785b8ea868224a30930935cc5cc291065787710e23c5cc51976146608a89222a41524090333cda89193530c11e33cc721ab88a08a097108b204bb18661c174c10c22a4a10a591685a2aa791b11f05da3e2bca192b15252848ca54cc5f44d11f29c40d511332964fc608b916e29d0b075089635411712de6cc3f8c1152204a793f26e57c8f854a8241d3d04499e19e408c711e18e5789e9de1029f95f26e2a28f85da0645d3510b0530de5793323e1dc3e842ca32dc14c9e9230fa4d44095929a4cc428af0852e4bb11e10d1fca710d0fe29c910234a746c8b90d19e42c5c8c71022146912315e54cac95f22e818998bb10228c8f9822a55503f86106a4fc3b8db54c3d96f08b05d204a11220e65382994612428c5398219f2bc8f2e611f23cc301d4af1162ed412be4fc838cf2164ac9ca1a3366145396f2dc20440d3726628c50823c3f2bc26c5384d95e36c998a3256398409894342050b10d5cca945563)
(br 97
(k 9 35 0x252578bb2f657ca589193516e15e4787710e2cca493f1361acc195f17652cc71590274751662444da9e0ea0ea57a2a314be9252ce57c97ade2b2a18a7b3e05ec575bcb08b928660d4f55cc386388f2b2a58430d60672ecab91524c15ea78c51222045c8774fc3f85794e13a28453a3e8b8a7847ca08632521ac5531c3b8f33065ecaf95324a5249e94b176a88a5a561512046d93f13a83810283a52252081454478912b224cc79671965845c88726a61d232be534c197b2864bd4f0fe47c528e5296518c39590c0a9e2e45653f2c2284958a598e29eb689ca2a18a83a52246488a5434314339170f61dca595130a314c688d126244ac9552721bd4f1365bcb694920e8a97d24a584868b92562945384ea5e5350323628253c9c9432925842468aa7a20eaf8b929631c3943154146c4ac1766288f41c4281ea3622a598c118e25672a5207a504ab8ef29e4fc55d2312b4354d15f29e20ea990d2ae4558315f4d44f4f31152de1dca790714946c5b4c714a8b89a9172721534f49593546c9f89598e3bc59a3e149454a792b40d63)
(br 141
(k 0 0 0x0)
(br 92
(k 9 29 0x21a45c638918b7aa23dc285172aa1ee4e92b5c45cc5353319e61caa8c732e9a84348383d27c48cef0274fc3154b1350ba9983390215e61c9f933142598c71ee15f29a45d852e2644a49612a24d4e50c71ca2ccc390a0bb4d4979469482da8ba525a4a48912a228c4a4a889113a3bc7b97616ec28948e511248d0d31a1762a29aaba21aba85d9072343944690a5559d0ef0bb3dc18d332e234825e9a8ce59c2487b28618a998062a8a6a2045d9832aa104cf2a6174c68a510a5bc8ba0622e22e10297874a6a5d8b747c0c64fce51294d4628a510a1a44e91708133d0b0b3306394b686795f42cd49751074948f94d04d0812ec63808a06494a6a6a3cc2bc7284a04da16234999511348191f01d2ba8b88687ba2e42c8fb3e5343950714d1025f46510d21640d751333bd8d14a24a1062164d98e22e8188f1262dc5388390328c27c911173dc544818a717657863a1a10a18c27e8588331c4888b95e216798a8a9a21c5190d394574978b714641c81897ade544998f363427c266209ca15e678f316e062868da2a245cef01e9763cc4988d11e1ec5b8551252924dca791f2aa4bc9a87313541c4390328c8122445c2eca70fe50c9193f33a4ccb088696e408b315e1942244188f27e8b84098e042a68590af2142deca94908a674b08651e431c7d394ae829caf1469a828c5d8a729a7295d1262085dada47c15e4f93f14e58c5da0e94829a999430de5791710e2dc13c42a5233e9f857aa21ca3987f10252c1ca9492f24a5d44a4af2ae29c248910675448197620e8f82bc9f16e7b85da1625e524a531559)
(k 9 30 0x21a2829584553732a554348919292a23dcc588aac65acbd8b6a56a08aa09367cc1153256a493d07350c9f82aa661264e44a5332c25acbd9511334fd590598c71295c45511e9a814d3558cb49574dc148b7a7a2c69587d10a314c19491a9322524afa66266ac97b2c24e4529435745c44a4a09711222e2869534545b9432f63dcafae626e28267b122e2a682f8b791e2441f9371d2584a99432520ab91e48c949431cc548b3284b388b167214b18c49761241128a8ba15d1a4a994336a6245999e14a6281cca188323c4284193a4a41a4933667b826cd499e05d1d4f70b34a4244570f736c4982e9432ec628314a194267db30cf22c530c72a658cab9430aa48c5ad372c24fc39529305170149734ccbd8f72fe55cb08c72925345243e95726665454951076959431334fc5198961c2dab98868bb1522746d8a30e62e6c696b28654c1d4b710a0fa949ee48ca89334bc27c33615127d8f3524bc608754cc3142249f1a933d632829495705527424c8f1ca176868ae849a1a4dd6f013db52b24bc3a88f4ccb78a9083434b989b05221d530b7ae654d3f03f0a95749b88f18a24cab87513a155170bb2de11e72b128386082751728250cb193f2a24cc60ade77826ec182baa620c48ccf454a69432c22825ccc29612ba5245294d286b792b117314978a8845aa65749ba662664548b97626a1f82468aa828689a92f14ac48535bb34e5fc868873bd03)))))))))
(br 116
(br 138
(k 9 32 0xa48b689fae233cac9450d260485a761342b86112227c358890fe13e7b8cb09f2dc49846c911125d8c509f2b26089489b2ca4e4499712a22dc9d09d29c1429381ec311662248b88d27236885199574a10b20b41749f08d564288190f2045062c088914949cc117d70453c6090724a2b44289d26e525b10a7939285914a415a2ce55d7112626c9f937514a78650f2234449594d4285a109b96f6541b4552844c8932ee57c6089d146554ad94f1665bc9b8715149e93912b4fc1441915b5b4839595444cc5189b96645cb795313a4888b8c8a8a2b41d85d0e65bc4688914531cb69652b254c4289d1323050314518226423d5114e45cdb06d017559304890b24e451434a6a2642844c91705d2b2448790e6684608a20a11324a46d5c426e31c459892ca544892721046502a91238850a920a41323899e1365384386914940c9d15131436a9295d266174c492b32a4d49b83292b3025bc81aa248a765780ea45cc72b45b8b30c740c4fd5312218e9a83a9470c748cbd83fa9641d292c629c4a4a2a3605153f48d0327a58c8392523e29231c5794b23694946314142a78a70fe2bc838c123e5d84d8c70ea2849a8bb49c2522de66c8b8495b4752a619531d030c16a4ac851a8a146309810a7244428c50c12bd3b30c4dc2b454c918890aa46c9f87f20420826cad184c72c62bc398478e245c9985797124c15e4d91a1710a65a4108412b44d88f292234c08568c22bc9291b24e514a30ac98e54c498af2ec0bb15a458874aca39230c61062ec1cc4195e60ca3856a2e06abe98e1763b87b12612b2ec9b0bb11a519420a105126a2848daa26387911a2bc4998629c4dc4d54523626a9f96d14f2564dd3b2de276a99a115115e54d812664944d5590c745c4d42eca124a4eca38e21462b4458811364fc3fa468185188b10329c9110314e1428b8af304cd)
(br 131
(k 6 33 0x1765c9531822746288527c9f93929e264429570ea1e4398891262b4aa94710258cb68c313a9198b29a314be96f28254c6094915e4ed0307f36c9591b)
(br 156
(k 7 21 0xc28aa8da504928c52525841b44ac528ef15a58436ae2334b945ca3965246b88a125e584aa94f0af24a958a32b64cca89472529d8948c512251c518bb30c5c54524e0934a4618f724e54c5296528e56c9994514649466a6a13a31d1f0a115e494679372b64cc9e85ca5255445c61282314b294517628ca8aba24a47c518bb0af3dc9a95b2660f745d270f7554a39452ca54549)
(k 9 36 0x5792924a252a088b13b2243a87f24e3145c4a514219e48863885252554284710ea3145c861102244f719629e4989e94e8b9472665441fc97831aa25d85d85694e6189797f27e5bc4f8a52ca4ec4c8ad28e20462a8a17645c9e85698e5bc2bd3713b4ac18e4fd1728e2852524e584a28b73342e51f1552ca534a492518a18a3e85094e244528b923e2dc5d93328a5449d07ba2e47c235292ca2ec4e9453042eaa797f2ce5bc9994728cf72ce4dc939410fa63c3087511a58c6288923e57c4e8a28bb1672be47c93a526389489398e4d8639822442bca50578f723e9a87511a2444789926624c5189b334b784954523ea392309915308d4d4b911626e5799e0a1a524dcb49490ca684c69550ea5044488fa7a49450d2708f1f4c70bb2746089318a244810b924e5049a8730fa24e57933122304628a54fc658a70514a897626c57d1f0ea2249e8874d4c089911f49c2bc5d8a71362252914114a62826c52a6a22c4488d10a2446289a94e264c092933c15a5386699e918204938c54a49d1553044a44e8c114e4f44486914a594678811223349a923494ef0a0ac61428f98619a2949395b2aa224488c51322b4538c127a9789489d1724949a8f719624c538cf1868b808949d3528a174a892325e5d9173025bc62a068d85c85992949c53849d350b32843a9290fa13e40947135574449762141724a440966a9893a3e2748b84d52713a9d8659291721fc8f8cf22e29d3f12524e274528b72764fc8ba562b26085d8b728a564b086f2de4fc678a31726685989d0fe314538c136d0b))))
(br 108
(br 102
(br 160
(k 8 23 0x5493f2a28195349c7520c369530d224c54a365653511e1f44c8519222365092732a48c9e83aaf2554348168da0da2a4aa87532a2bc8f075245350fa1a84f51b063a6a8b9c511b65446d6507549c2e89111b2a44d4451631dca5046ca3152115351ae1524d8912ca1f42e88f132408594ef22e3288d90a2c2a28a484793f0c72bc228a515a51c3ba4e1029d967246564a2a4a3224953908b92524e4cc6b8834d49f92b42c32e8b9030f635c678a712618e519450ca14e31c771495bc1426388b1024d95909aa362b6919332ce5141b5370811dc194310a110e65ca2937174148a4932554bc8692a431c328810da29c4d83b9321d4448c20da194be85d17655419d4f0ea488639171062bca28651362065384930c0da508990c21a444a7a2ca0923686911226a3a8652b515)
(br 168
(k 7 23 0x9b1350caa7a0e22b5355143694948ca388f08531c819432deb189a92228a409a146ca795927617618e5094b2662444c89327e85892853c9fa461bd032164ec999460aa494a70a314524a8d98615940d2f2da13230c488a72765b4a796f2b226a9592547c83939)
(k 9 33 0x11b08d9221b48f95322e122679374542a87524e4ac11e9a93626a174a70f21f425e48a1a0ca448990a929445c95886a3649ca695323e294c305da6a6384548b8c31944c9654f4928af175102102454bd88ba9e35c9990d11522e53c9d933256b8a6a04ab292f030c613526648d06aa2927045a2a31c8d95329a47c95b2211535a0d45d494256b292734a3dc5794330a6246649d84a45c9988ba8a47c9797d29ad08b18c72a63cc488990ba5dcb694f28a4bc9d87720e0914d5172942343694d14e1ec5189905d98e30852b12594838a924a20426a7a5084acbc942634c18a29429a96d31a4f57111e5545195b0af063a2a9a98d4ec4f591057a1a554639ee14ad098913559415e959e626aa694709a89da2a214a112b2445c5910af3cc4f4b28ca23ca3aa62569f8ab84f5453225ecc48a3454a393f1154ec779432aa9188b93b5bc4d42bd2b4cc2a47786d27630c9f850a1a978a290d49c645250c308b9766386547c594a490d4dc47c8b95521a494b2a0e9c8a38aea7646c4996d1272a4c28a50f75142a4f310d24451d43048a7624cab94319e5d48da7e2362bda111b5f458d711654dc5c53d053a6a9c82452541c27692aa626a9989a8a90ca1144688b10a4dcd095328a594b89331c4434a3a561634d43ba9a2b48592358419e86854a2a1024f4378690da1e49c88511a1f48698e35c4d48f0a924c48c938a911e4fc49cd710a22ca3022a2a4c848851a1a6188a94e41c29c9a95326e3bcb0853a46998a525e04888122a0c49b1e657c5292f14e5da4a22a2451f04995229c8393d18e084288890d71c442a2e02d4544d5612b404ca2a2b4c72a65ecb088f2863bd7124a1243e831d2326a1f4a926641c7992f29a28a8b9372bd59)))
(br 107
(k 9 28 0x40c5389b0e630c40cad26a0a34a499939129124b797526e194a918349c57854a7a26a5642e8870d64789f90331e27e28a5498312959ca494617c3785499e2bc28d3d051a6a40d8113d16f28cb39531454a4628c11862bc9995158c1b46b29a2963041a53d1525d4998a52c65349b95326a2b41accf06b2bcef0a58a1206518ef49d1b17132213d3bc568a514651d1b2763c8284ae9392825794724e2369f95f13e0d68183c92630c9d94f4ac5d4a584ed2540c3688f23608f065564a314a2bc8189d2c254ca916d4f44f454a56535070a294110a548c515e1ac3d92b1261b46196d27653cac9390ee544928c14bc4545643290240cb088d0c1494a713e53479282236359390893143a8850a727427ca105094e529350790af24c5094314f3ccad09133c54ca902b4a72a640c9e91623c4986721c2bd2f03f86d2ea5344193546c938a527a08f2947730d170af24e46c9b94726a4e461857a5e26a23c44a9615e4e8244c32062642053b26e3229788312f29c2c88913722ca32561022743b88b22a4942e87925e315290a31711c49585110e4f80ca9f94b3222743ea5224ca98c50e61fc9b90315e514a389fa4e46c8b92b25e54a1a1161e50b)
(br 97
(k 9 27 0x792cc4288d564a38508af14e4e49926a0fa4886b1ca0e63f8399022145294b5644e5670ee8b85089289f94e48d4508731ca989d07930452a0605390e8b9760f20b315c4287f2e61dd1718a40ca588d13a2ec528a149c45d2b13f24e294608a11172ed1f0a712526a11e94a96544a093f24e284578c746c0811822ea8a104b688517624a508931362749a828545139564b688d1761dc8f90e1821fc468870af236538bb35224a3c8a12728a85d8af1ac2eca08d211e2bc4e8850a747c599ca08a33e8b8b8a721e48f959294a8a7a14a1425da0e27e1611252769387320e1dc8191b1761d41c567244b29290fa176308488bb2044d85794211e4e90e8689594112b24a21aa4941142274b6a0610aa793b08184308f45ca789b2521e4399669389489b14e5d82cc8f0a12ecc114f544494aca0e1422deb98a7810ca149c728874349f859a7a166a084988d12260886a5648c839512bc5451f09494e2445293521a26c579510da8da5e1360c753c30515037a7652caca4a4e50311557c5147f09fa2a939290c123c4fcaf28628a978244b68285255849a923103126235392b29f841d3f2464bca704895511a9fb0e1fc4fc9913b0ee47821d3f31c60c4c95528a1749f85908f2341dd6318e48c928ce1224bc92aea0ea264af1272520aa28a9294248c4793a8689f89109148c428a527a4d4979ca28e12f1cc4284f27e7290309b54452851c8f0aa2949193f31c83a3614a284614e547ca3)
(br 147
(k 9 31 0x3958745cae8c12aa47c24535302534244f72faac8ad2565a4508518c12565f5830a326c1228ba8218228aac93f22e5f45692b1428a8568acac2494a091f21c1255148f93f42c9aa9628a978b09491412946091f4f4514514f74e4296305152b29b88a89b0e615c3c87d1ca4cc6091f1ee42d2912f13948d030a49420ba534ca853591276be8650a3067564514f7584195352449584fc911523149b0a318a948518489420e521c418a12a42286d13ec088584389b2a47d0a289b24a524276acae6114b4929256c888726407d18a4885d29eac935312594958612d24a4794345645688911716302b8a686ab20f2b992b1120ac966b087f1949b89d05350c911834a4514510532ca4dcb5929284106508e613a514aca7a0833dc9ea8216f6444ec730de2e6a0a5e1432fe9485aca7a2e398890f20ca4892f13a4dd230531950995644d0713bc3dd810ce194958f614248c9e841a828d8a0821ca14f41668ba5e1ec45c4f1171e4f313d083394929824cc0e6a288f2361c49489121a8a83f936086a2a4949996626c189991824fc448731ee3229795d27a2b42294111a1944e85914a21a9a91b28caf08a84d84493eac93d23e46c2a4af09f2344f4a509b1842890e0ea2942a49b10a234a309f2b24947787f08617c5792223640d2f0b191b28c224af25627c2bc52a7a394a10a1304bb0a313f504214a913d06d284af0750c452c578e224a216dd9a113a47ca52062863484a434a7a3986253d4e41522945188a95e2088f56445460ca32de5648190b26c284a08fa276534a29392c627428d4b144234448a52923c88a88a8654f49483a8f26085d89b0f21522843fa7e2c6398e511a1f44e8c1204c7)
(br 157
(k 9 27 0xa918e13a679471221cc31c628f24a42cc454cf14e19c8b14a13c2e8ac88745c95863852a824a4b195111521d3d09b4bc29c5044793716653d150a615a2144e8e510e14cc38a50bc15a4da060a74546f13e13caf92f2b65184dca71464a4478ad41c41d3318207345c8b9231ca5c45186d5bc5c55d0e54f5591656044345095207156563072a4a624a6971286274b1ad22b69a92b1254a404f252b083d26a45caba1a5a46092f2565c53f13d50424427e51ac245c3495725e5344a5710a24acb29412469c848886935032b0a11a19479245590871cc9589ba7a0e628821cab95b2deb898e08f0d6ac98227a4e49496d12223ca10ca94127a5649c894b0a524d78915bcc18430c71ac2fe949162b69a94617324a1e4448a1122b38b3a46434a99352569fa2a122304509411411749f86b152998434871223044797522e4949b92b1362b24f93d13d4cc394a325e839512bc31c55cb784785f0d62a4ba92531c348518de27c18e3c99e2949b09e1749591718a4cc60a160ba18e1594d49e95e08696164cab95d1825a44e95e29cb593d4ac54d4945c3d8632162049b93325e28c4e5292a27b8184519223dd1f)
(k 9 32 0xa58a3043a822f29c92b286104c885924a6a43c96148cb88f70b309f3dc5493f13f4bc3f90b09f29cb786b0b333c214bb0f72062a44c8c71762b44286b272ac8a08a1292292928f71744d47945c23c7b86b0f64cc5d89d1462b463a3e15a28c928c50f24bc548cf1ee8d89791f15227c678a324651c929952b29e89a92926e2b22b29a891a8223d152f6146b1848aba1164dd3d2d222aa49392862b228c6093d28252472957122838f725e2521ee244949732ea9a8bb2464dc25e5d9631eebd88692355c55d5b0835bc574791572ce8a852863aae5648aa7a27a6089e891142182ae9151169fa2e1494549a8a91ee4bd3304e52927e4550d1972526545d9750f2454aea2e9583c8729321f415a45454a7a3894d05690e509750a14d421d2515968415250ca795d4a49a9591ca3049289b2469789788bab248821c1ca508914bc6396326e6849a84145cb989eab24cc4f52324a9c8ac871152574958a113d4e4a6965266b088b88ba5e5bcaa8aca2aa08a0a7223ca49790ca4f49a8ad2c22a6388c112260c2cc3d06f574395592b68b839a862864f9731774cc6156f26e2722b29e92b08e4bcbf95526e5cd233dc46c455232664e47988aa6a584a194d25e394a30b0892961244a193f152ac897ace246c09691355249b88b9423dc4d51b19725e95a1aa295e22a4aca593d25e5044bc9e87bafa534d095b0f24fc2f613e174ca96f2ba1d52927e2728693753cb08c99432525d4b386b1162ecaba5612959d151591e4294a087122a564b8a7a57a2e252998a497147c454a29362526094720642d6d077a36a8881))))))
(br 148
(br 131
(k 9 29 0x928e2051544b08389ae5189faa627ea485190a1ae4084093a26c438b8ac64ac5394114227e9e85193d2ec58c8a9332a6214a08a127e2b2579d604e92528d3f3022ec7598227ac185388d91f4fc5b93b34251d3d2724cc23eb3afa2b4f513a5b45b49fa2a3044294118a08732a9e8d74ac35c7595b1821e4a794910a2e828cd705f1461024393913f26c1e92323e3f88a95e33c5d8c997d27654c9f9d6174c08c510aac821d351d646c7d2a427451851a7e3ac2ed3d0d713f21c14640ab213b4f479046ab24ad150af6044556d0a494617c5d86b9d61ea8d828cd759c21caf1b459c9d0ba146429410af1d6629520ad28c7a89b18a29c5d8a10791cc551861762bc9597226a15e9f8578e23145387a97635b220cf8c51c43f1126d42a8ad2ba196408a71726048d8a11592142bc438cb59c081314a91962e8c308715b58cbb11b142358b18eb1ae4e89ea8227a60a2e15e284609653164ec519512665242a45ca7e9781b567059c6d2bc9f8510c218c3b89b10249465859d3f30ca316e33a13e5197627e9788a85187530c5d96118a4956f13b2a42742a4af35c2e22e5631e427e28cd73023fa1a10e13e26c3e83d3d45388913a59492843832a4e83d0e25643aa7e1ea4994324661c479862a42249f01e49dae23794726c2992f0731fc4fc18623d1524a4e94325e224d708a88311250d3f21648cc128c4bc27873216224ae98111e2a4b789f5ec4354f115314db)
(br 133
(k 9 27 0x14b06f28c5b93d1b617129c4f8cf0ce24c4e8a11b6548584cf08928c3585725636cc70730e52cc638cf14c106548fe06f28cbb061052c9f14b174b0ab224c8f86129c5994f28c93917256408ad0e233c544af9490a30f23d9610a313633c27a8a49c2b5af27e2b2b68c09322cc9598e0c71bc4f89321a4d45385390d10a31c4991210c938638c25d85194524a4ac6294218e2b4939170a3184a790d25627c9d09593e2dc514c715a0733949f9461424e90d3dcb913f2961f4678bb0fe0fe6d94550460823ca90a794336c4493e14f09e23ca90f2a5865ace33c1e436d33256538608ce13549d3d05388f24e2b4db2744349596e266434b695d2a24acac96f1b6358b935c2de1dc1e95b1161c46584114e3a8930fe2344f83e8939b629c4f832ae20a6499ee0663f89f93614e518a792735c811716d436c428931465089a89b12727e4cc6110a1cc3e8f20b09b64084f9421e4428a20a18fe4d93311623c1fc1949332c2563f9ae1b43dca11463884d8a32b4a908111a1844989f0fe194205351544482f94b0ee5044595305226c5685510a5449e852cf72cc9596e1664fc5d0a72e424e52427d512e250ca59453dc4d82a59f28cbb0d60a111f2c6448a491a2ce4294623c2b48b2a613e3992708b12c2f87d02a8f728cb3057d630fe1f48a82b2924f94b24e5d828d612869e82cc5da9207b52c51972284569360d62244789f36c27c454f716e2343dcb30f727e508ad08128ca931c24e9e89f9270b25e4a489907f1f44288f266514db05213d0a70fab08329260265c4cb11a549453dc2a899966544358c711218e5c84483091a2a4b891f0fe5d842a8209f94e31c4789f29247ca798304a0d6a1863ade5c8bb282102468b30812a4a3394f5)
(br 134
(k 9 35 0x5509d2ec1263145b8651cabe87f33a4fc6194d2ba194728c51542754b1762cc4113b1ae3a82085aa088a9955c445cf709b2a49787913208730c5787f0f215e6b8d4a5e4d46d8f71f42ec518b31ee9384c8225645c8b88f7172126548929152ca35c3292f27e678c0a821ee28c359761ee938939813142a80a359c4589318136c5d87904d3dc5507bb5eac8b9a4e5785d98a4bca5857b422e4890728b90924698624a2e43288b0ea49c308c51524c8e204391a2a5810612763e9410b08a92ba6a4412bc1c4d71954542a4c50a95641047b8c71465942bd4124a1f47286116e29c890412645c8420c093a112498a31045492f1324e411a618d70469ee36c5195e4ac2a8b714e4bc1b4b918a1d44eae21ae504548c2302ae93f24e1889c9273021d42a84e4af062634c096936a2ec638a31ee1f4ae8aeb2aa0ada1520b74eca307931422ce51b62cc52c8a9865b4bd92f0518ac9352564bc209ae394a91122742a8b34fc36c7d1592c65d89a84d8b31461468a8c36049f851ada1f42ece51b62643c92f49c1fcf713524e13e3dc518958ba29c4997626a3e87911a4949f9724082a4811663143e8710f20e25c862a5e36c7b84e84e89b0d6574b8967604204b908130c328750811542e47d21c28c5c91215219eb087d2e2314448b927e4bcd70811464c828c9d0d713a1143a8b70aa1f45d925584979710a31ca5c8978a330c60477132c88a20ea0c0a4e64c1852326a4e51512650c9f961322045b022cc638aa5749f86124e23d3b05a2a4a313f1274554b1812ce4fcce83e8eab28538ae95e6d8ca861494154b909d927196438db31449ca78a90fa2da3aa5e0bf9350468769c917154249610fe4bca187d041594af0af0b4548b93dca1)
(br 138
(br 122
(k 9 31 0x5982bd8510a46ca38eb276112cc94b102276519590a32cd510a330c5386d84f8518812ce3dc9b98e102136959b6a883c96614620831c81184d69172b452428c7590229c578db22ed08e49592925d8a90fe204f71ae46c31c9b16615c678c314e11b27654ab62dc2048d0f73ac4e49d947704d48b38f72bc2bc4d8a71ac22c9c87a1525d846aa20614eca79465e41d640a4a07b33659c5b9590a9234c087588a1ac08710ca70e61ac498770fe27ca78c328ca890216e289251762bc1ea920a3204551511020f48b9491763aae2051a7e52ce092728a1d43f94f2a65c48b95a2cc428266389b6524af0638af2a2568cb0f62dc4594b59c2bcf70412ec45ceb5041ee548604549025186b2361fc678b713b30c4487115a0a913e3895e1e49901d4d39632de48c939670f65989f3dc3f89314e2565b82ba4a136358d718616329e544199532ee57ca083b2367b96f27e49c9988f2bc58c31d532662dc8b94b4dc0d65049d95f32e5bc4f87354c919913064cc498d716614f2cc4789b13e35c9b8af45c619253ac2bca783993e5e4a092324e4cc57d370fe494bb0a28d70feb394b16753ca30a3057912638931d62ec28d4f0fe0c431ca90922de51c9393322e3795356ca1)
(br 42
(k 8 26 0x26a758c30e61c45d9671022cc608929492bc1e4d72da49c2bc6092753ca098115e6395f2f658c3f83896645c8d8930c229c4088d93a2eca094b09d176618a4a4e14b45cd71253ac8714b1d6304c0a6e15e0ad93b60cb38b3a4a1825153f26e3368d95e2461ac3b89b30c5d98e27649cc09913062b4d712715e598b69593aca303144e8c70fea294f16e10e6bace10e5d84f98229e75a5607105b98e5cca114e58cb791713a28c54d1b28248c2cd272bc256654a091726e2244e95e4f81249c8871165087f13e2bce09b10959452855110a2a2449411460812cd370ceadaa49d618253d590a10af14615eb888728a63863b4e2049c83d8b74ac3b92719e4fc658a74ecf701d4ad4ecb887253b274498a4ada16335c56982314538b30c130c4ec538f20e2ac84ea8a292305270a295a26a1c49b85d126518b30ea3082290a18528cb99591ee2144592b18e26c618b3204db)
(br 32
(k 8 25 0x4398ec08a4936292548a48a4ab23dc628a715a675450f74dc2cd2b173302d08aca4a408a4818ab23dd6d05188153c9292b14f3dc3a849112274204598a93ac938758a95259103589b28e134409595c40f54924a4dcadace08118a4e4ce9953522b53b52c0be6a45f53c9b9c1302174c895b10e759952de4fc9284e83f8da22c438a92bc18e5788906d604248810ee3585793608d1fca7a965082fe1fc9b204db0a79525244489324a4dc9585193a1521025693633a6785496e15a2849398145c28ceb054ab2579ae145146508b714e14246c3c89d2a46d8c23260ea2753b13b1e4b692b1ee1e6a994704e88ace85b428d812bd4f0db1fc524ac899ada4dd2714952c8d9250a115e4ac638f70e236d4506b18e49c3b86513a36c5f30420436ca329618e60436d27304565230db1849c91b11749436d2b30c5cc57857b0224a4d8bb1912a4619271d652c28d4f1172ce4fc6d9c1112574549ee52541)
(k 9 27 0x13329e18e14f1740d63295e22e618b9a4e608c28da0ba4d8c55243045114908d5c5250c15b42a492b2203d604428b20314814ed8524aa884484c8c3195a92722a229e0a7b2636d59304ce93916d33a4d47124a4acaf0a71523144489d0a64081d5710af2cea8857ac62743f90e2ec8d8ac844982938c295152c2bca49491824096733a6549c899a9e29e38ae22b2a88a4a4e29ed88a8a6e1b6928ac8892a221c9a99d13ad492b2366b8ae97d26a52c9187f28e4e440860ada276a892b2367b85185b5591c42e8c511a52cd892525627428cac91b176314a589d112495513ac24e6d8d6aa26182b5590ea2344e84ecaf2daa882255926c4ed812561aed892529246c654bc92525675875a4e30d910b43094114218e0fe2fe518c707ab884e923163525510812ec7b82059146c28ca58f707a46ceb059d5118652c54a92ce8c09510a45b4a4bb21662dc628bb49c52453c28c9d10a29e15e69ccf93f4acf703fa9233e95a960a94acb395d15ad09420af284628a7152194308d724e30c4ad4b16408528c8bb22604d88a8acead80c29585684a31445d4f284b6ae20c26d8568f256405002a3686193a0287915a18e4699d184e48990610ee52cc88578509d6a89b10921e4468311b62e9596a42fe7b93323624e4cc8da962749f9670ba1264d86b342bc851d4f1462a6ada7227e102a897d2ce2bc2e8b394252c28c569ae3ad2517108153c578b99422a4568408eb15e52d5b2baa081749915224c1a88d1020ba234d713a608710a90c75445b8350793041482bd91147236549591662e2194791821ac71151144302a48c11522e83698a01d644a094718a0a42893a182194ad035d4b10eb88b317629c148c1302292ac8519360f4a08468e21323045d15a0eb524650eb1646445198618e2a41754936c2dcf707b89b604a799d0f2505270a9314810b545))))
(br 141
(br 122
(k 8 34 0x5d893153284a8a567b93315a23c309272c62048b2865242bc9b1ae32c2bca71862dca396f2962a68f95f13d4fc318b90af3ac978a306505b9024bc368be2345687d2de1cc22cd713609329c8715e026a7a7b8e214e51c9f8790fe8f8438388ca1b4bb0a12c24282dc39ade4d442946548b88ad2964fca48af15256c3dc7b2ce26c9384394b2ec2be35ae617647c1ec8f1125356307f30c3064487b0af3dca314b1e449c20ca918626c5da7a1ee29a2ed83584c700c23eade548929860743587518e2ec2ec5189b1c414b28c812e4234a693f2d20e49592f2142e25385496e184a494d24e22c4293226a7149299d31a654c299129a594a49670aa1b43a8c31721743e86b0f24bc638a2224e5)
(k 9 23 0x72872872a4e1ca24e2a48fac61d4870449ca6157d12728c49ca39432a22253552c358519ee26a5782a8b91490a11523e8a332a50c614af0e52e41721c44095f11e394a38cb1462990a1728f9ee758438409866285ca4a04d8a95dc478c116e30c51a962e428d271d62bcd70759ca4ac639170a74d445ccf0e52a67785198650d3d077aee32c9e8b72de0b88c08b70f21f47f0871841f4c1394568a118eb193f30c23e5bcb8ac64fcb92be1ae578f759c5342e472a4e9785d89b0b709e2ec429021722e86049b1762dca90a93ac4bcaf0a5a56728548af1e4087604811942e2978ef2be49c57a821364bc5d89354414935ca723e494938cb17630c4bce53045fc1026287f1064cc4eace49c8b2e25d8d71525ec429271164d43586095e504918cb302544758e55cc0ca5c8eb15a13c6b92713618c35c8b27e2bc429460360a959cad24e5cc2b54b0ef27e4d8518621745c47914b1fc2b45319e48cc71430af08b59c5b86148b5dd2b19e23ca392f0ca1327285c8e526a22d1f0af2ba5684ea9649cf711f0dd95e4fc5192f0512a4308a48cab88d094215e4fd430bb302284c705d95e35c6b0a71522ec288af3bc5c4e50a4aca5a45d8af24e694e89952f2e288f92f24e19e29d3f2965a4ad96364414e28c6b8ca1522e8c706a30cca8e5304204854f545))
(br 96
(k 7 18 0x52c6589918e22cb38a70eb4bd7d2ba284a097933e2922de265854bc2047915a1325389d5145243dcbb13a938a184c9452ba24ce54f43ac3ad2f49429c578bb1426045149d30c132578a115222c7288924e6d836c928fa3a81842bca705152c4e86da4ea28751d6224d7)
(br 80
(k 8 24 0x1ea56927112314548b314ea58538ba2ec32c439d66645781745798a534ae8c309a234568c70ea4d4428a59ea28a1047aa4e2da15aa293a9e8629251723ac4488f0fe35c4d8ad16629c2748503e952578579ea978578978cb2a4a58b30cb29c29c54ac21434f4c74fc28a568928f524e5b4a287a94e1bcaf09d2a4628cb1262ccdb0b32e54f1545a4811125d88f1261fc5148b08b274438db069d452ba23cb89692c2c295e5249e89795a27a93895a6a29c36a5c8eb10a1a8a911f03925653d450812a4b396127a296d385da86176938639b6172478a705da8a69cb78a92824f4b09632bc2a52f3d44d4568bb24e3a85cceb32cf7)
(k 9 34 0x256a59432924fc1eaa79ee1ee9a87a94e36c3acd706b93a60d2718717656c4fca753411a7aa7a1d692843856c89306ac85d9354f414f6bcaf29649c639b658c6789a93d0ea6542787d1662e43f9ee1ee52c9e97f1e635d2b13f32a2ed6d1ad08727cc507b9520d64fcaf0af1f43a91f0af172678469761ea2bc3ccb90ea35c67cbb0bb26c3f0af1767785d9661251f45516f0ea4fc2a8612c652c6389b23e6183c8993142a4b388d1ee126458750f5494ad5c4710b90931946784f17615e2cc5d8e52967b859c8d1ac31c5da4a1d42a4c50aa18827d4b0db22c6b8732ce56c8f92f28a3acf511a21c4f89b0db1fc638c9ac61f4679521d431c4d95a30c3ac9d04f9522be7b89f88f136a596328630c5c94e49432c628c313e2745c9ca13a29c4d8711725d8c989d152b48198eb14f5140e92513a4f4514c75bc2ec674b92da314548d70b2ae87a832c20ca70e652c469ea33c448ca98a1eea78459669f92b0ad2742a4b689d2c64aceb16d5a44fcc70b69d6ae8639862965c8618eb2ec6f453d4326e5a4bb8a4ac65b49eb060fa35e9f94918e30c468b31723d49a8ad2d293ac212626c2ec638650f54ac564959ca0ca758a5ace4389d0eb0eb2e49389e5b42a4459b61765385483593e14b2cc6389f3d43f83d4a923c1527a89e1eab182a4b349c2ec890850fa4c89d16f29cf714324e9eb024086048104a29cb689d15e1762bd670c536c3d4f70ba08128a4bc7b8af1c4a916d5242ec3687d18e27ca18c310a154b997913a29cb08f53945b456b5a63413672a9a152ae8578c712f3aca48a71452ec4ea4a05d2a43289d14e6b4a69612921d4c695d11228a3e9250993d4274ad1841327aa7a14e1364dc9eade1543e826cbb12621cb085793a1f46786e16635c1f8ef0aa33ca68bb14ed18a28a93dc132578d614e2fa5d9861d4a48514af32a2eca4a4a13a494890c71525683f8890c72b4f510541))))))))
(br 156
(br 139
(br 158
(k 8 29 0x17153cb080e28a97931a6d4c294d2c21d4394a55c4aa8c524a7585c5152ba5e4a494f29a1944487510a5545399a11e6b8b693a302c4850a4e06d0e51c4a72943b1521bc6689d6d4af9cd2da1042955d37a52492852ac2142e28284a50e2bc8cc88a6257118935c2e959514515371590564453aca28309250f747c7588f1674bca55c46b8a2a4e2749b866b121d5a10b78b8abe55d451ae53c4484d10a49c2e9ad1155643a94d0494711435146788a8ea18571312224a7850a4e638184454715c4a585d0ea6b4c48508eb5b46b82ea9e1eea692723c515816445842e21154510a224a685da9e35c668cf24a398750921424e8a2b1228a938294d68eb29eb884ea9a1743aade1ee53c8f8d718949cac838a2a33c8f1894dc51)
(br 123
(k 9 27 0x758ce08208b584c8a563344484c94e4d5411962144684295a27c29425e9595e60427c5e4a54d44689d9521663148f98d25e32c4994f14ab9886a9a18e5684c8a515214a2bcad29a1acb98b9aa6134c68750ae1ca8685299621a62ae218e224cd1c414f5054549c2e65796126a514939891965741986719e27c574a50712ccc28ad29229c8f0a50bb14a2bd41274564a29a113516d1c45795909a3341c47531ab8857b02274c48a20b32a41ac07d0d11e5bc555272bc5cc5717354cc522a554c688d3224ecbe94930a15e2e86b2e621aa98cf10a32c4aca71541ac9d06508336a53c15545434434570d6274a514524e5cc731350af2a5890bb11e11e599d607729ccd244224308aa8b30630da628852442e25298e2c2728ad17d574c49721122cc4984554f2ecb68a2af227c6d8cb15229c568bca8622aa489a873584c196f23e0890ea9a8525814543e88a8755b42948514329e7288a8a515e23ebca8a6389588f49c62831c59a5625650c3a84d166578be94328a9389394f5bc49d3519a0a64d515434104d693a0478da10e4284d126be9ad0bb14e2ccb0ae22fa4e87288223431ca52e4a1)
(k 9 38 0x23e22c5c4579351525e4c086394222ccd0bb2e231c4490e19a47c9a8e52e2ac8438eb19a1d46798d2ae2bc81ace03097947d711e422c4393a23e2ec818af29c2b22e47290e26c6b93b2ae40c5485d1d62bc5c47921a5e4a098a36c26436c458ea3f99a0d22e9361dcb685791e20c498eb0a921ca28448d632c21cc51c41743593e0a931c8696d28a3143ab22137224b892b60461cb19452ec0fc851731b624c3589f2344e8478f228a36cb314e14136c6104989b1b61d44f9711d6a08852da514c89490f22cc468a715409b08d19567145246224b79b62d69b95313a23ca795e0db2bd731374fc53cbb0873ac4fc359733349108b2a621a9f93718e2246289d14f5042a8bb1d6a58644a917114b6445d8a299a3acb3839aa64dc911454344d55910d122c0b12282554b694511a7243b95311e4dc4e95a067d4555cb790336c4d94f2a62ec3b826459922a58579d6176668c70c22b4c30bb0870ce2a8932de214628579524ec5389f19635c4e93f2063ac5988f18e1d631c1fcbb52c2ecc308d2b414ebeae618e3a85d89f2061d44e93b1d610e578d6038a8acf8c32e62fa9d92517d434d68b3b02504569496840c726e54ca298533443822d2b43492afa5245d28515048824caf5049f8b92763bc5999e1845094f1d639481a5e296b0927)))
(br 131
(k 8 26 0x14618ca39430e6818518735649f125274678bb2c69994f1354542747711e5bc28d3715905da46519ca16e33c4394d1764d54b1152663d49a9632da53cb794d26ea488a94b4fc4ec5650317653cb69631594fca19374344d451d0d1ea5484346b8ad14a3d45b8c329a504b08b959cb29372664952b09f92b434a392524666848ca14f43947a8a11ae3aca793b4bc172be83d4438eb394bb15215c4787712229eb78cd1868f89193d21a4943f94f25e4acdb)
(br 151
(k 6 27 0x14226a5657329a36c418bb30621c958cd30a4ecf7112166a08930b889319a574b995b3dc448a9146634bca9e0f749c9d14e51c4da1a5945353319e5449e91f)
(br 134
(k 8 29 0x14f18a07709aae63aa2a274a089299e2de1c4d78ef27e142a08339430fa294778cf1d49b0cf2bcab94b0f261c7293f0fa274a495d30a2945c947494539122aec0867a9e0cd33d6114b2b22b25798a9d8bb29a2c22b2a389d1b6534bc93549c0af4ec67d351669389d87f184b78b6b1259cab98529e2922769ab022e62cd3f29650c67850aa6534b89413dc32ea09152965b4b18f729e5353709d1125ac8a8a7a9a27c4d8b31412dc184a51ae2e461850cab8a92bcb0850c8195ec189b13e2e46b8a796e5fc618b34ec13b33eb395e2e4598c31ae24cc7b421413dcdb1351ee4dca189da822dca713549c2822a45289f6d4418b8a2a584d085d13a5d82dc3893724e2e4d091533e36c5d8a731e5fc4c8b30b927cf71261fcc51574fc58c9fabe32e4554b1353cd2b)
(k 9 35 0x17135a15e5c4678eb2a47ba82614b68a127a53c4cd491372cca58c714947c9f86397d12211f2841cd330caa2831d711c42844ccdb23c494628911422a4448b71eea9856533322334229892fa31c38b0233a2a4a2a829d831d1f26e19a9daa20a947cf34545c96129a15e15eac8c703a87f27663ae22b2b28c514e5fcaa8910a12749b95e5ec2bd034544dca996535a59854d71276244818a28f536c9f01c53d2862e57113d14e3ac5caa24dd3f185266b08b896528a584b688aa6e555410c513e51c2e215e5b4cd31c4e94513d4dd151b9614488f3664c48579710c759c4f4eb1533dc1ccf50eb4fc31c555411e64eccd2a4a68578b5976314ab93f574106514a38bb31c5993b2065e4448a5172274ae826ccd2e256c659431122749eace3dc2ccf52c26785ed5719a28c4f9471525b4284a3a7a55454d3723c21c9d93f19e51c4e8c73bc5fc9f93b18a728758b8a7e274a2a3e9180f731ca1122564142a789d99a19a8f9591ee2c6918db13b40c66cc397b1e6564c497956d45030cc73341ee8f9331b6674a395b5c5991592763dca58b31b659ca49032462455113f30248d5317d28aa0a2a584aa92517250d3502bc711522ec1c4f709d95e1915c41ad3b1c44ec611864fc7305098e2b863b6a0a74ec490eb2764880e2a99455c46513514b1223d89916e4e8508cd66454c1ac539834ed510ab8f71c42bc4e8c30925093b34e4f45c55131e60ccc8a2a3e2e29f95548c5440eb12145334538d716e30cb693b2f629ea593f14279a2a16548ca593d2da5a4b58e52925747793f29e494af97d4dc5c96129a5052b1590ad36d27)))))
(br 160
(br 138
(br 102
(br 134
(k 7 24 0x16953d6922e1fc2bd6315f5bc6045088b23c3191251c2494b0cf2c65488b8ee19e858578b1a2e7b8b98549429f81d5234ec2ecc30449465b82ec8929c58c5d9451022a4918c316e8d84587518e18e5b8770c22364093f18633c53833d672365480d48d952249361a93324484928a185250229652b220c388a711211759c7548c3b8a2a4a0ee31c928a11247b8b98c327e2dd1b26428c9d8d71b6264264a70a72a491)
(k 9 34 0x1a314954cbf95b24e554b397d0fe53c919452761452ec8d8d706333c22ca715e12355d670810ec18c7745c21c679831263dc4c94527653c939172364cd3714526e26c7593b13246c4dc4c8931e6578cf186c082846b8ad0da57c4c8509863047ba2e22e538b71242a42a499a6e5f47a93b29e124ac88304d8ad2a4519355142b46b89b2042a4539821162bd5311b30d3f06d14f0cf45c8d9272665489f94528c46cc316eb782a4a294e2c6564b79451524ecaf13724c1ec5786526c1ccc3063186a789b8a9204678a7835d1b654c695528a236b293b1371d4c0840a6a4ccad13f10254c9286d31e304af94f19e21c618a112453caa925266244d497308126c678a794629cbb40c28426caf26e49c9f84918229cb78408b89355150313720651c618a314e49c99a9228a1cc818c627e206a293346c5b8ae1ae30ca48eb15e10214654a4e5f44597111b102564a788b4d453caa8c11862dc57a8a26a19e91aa60c345c91a7610222d2505d60433c7994532e56caf9372762b53323c9b99926a5c49293f24e4ec4d899952136b385528e18c711330ec4dcd70220843b8832922765184c84cca92bcc10a31321fc418821244dca711715ca2821c6d2e223c4495a07f26c3dca70ae1ac7a8892442245686b1ee45c349532042b4539866d85089b1521849d87724e46ca793507110218c5091215e2a8278b72364d44086328c2464ecf726a154490a142c56cce9030d245c59c48ceb264750a126a3583a9861526783a87f2061a44388309b33c1b4890a126a4784483a0c21240681d0d21b45083d236194810890ea4d48d9462ce4fca92b445c2a23f9421d47b91b1171bc678b72ecc7))
(br 123
(k 7 19 0x253c2ba548b727e08f53cb31b62bc2ec65a2e0b345d7314f515270c71951969395f2fa514b88cf27e15e55d1721a54ca7a761462a44e96f27a3b89185788749d5911746c5bca39832c652cad9492fa49c2a4c0a6e13e306638aa24e488a392354c49d450ca863b029ea3622e4ec0f5235cceb1c55543aa2e36c5086516f14656caba7a57c9d94b28e4fcb397d11753ca4893a6e31cf5)
(br 109
(k 8 24 0x24e448912925c4819672e615a9295b20e54d3f26a18a4f85691e4cc5989309b1fc26c2653b06d02a5f4d69490a49122e9224949a848a4e0674ec8715928a2cc210b4a769e85653b2a62a4498e209d4ec4588511224a9395111e5695e02ea765798228a6444494922e1fc38856a4e20c83abe26a5bc5795321a31c2bc9d0c9ab6b194927a41c13a92839a2e2153b12529256448877106938b318a618515252c62669d959051a76b785693b49c20e32d171256449994913d6b4b293a0569469290e18a8686449d28a57c4484e922564a490d27a22e57a6a6b8478c70c2146409492e245c4d86508a5f4a285d0af29c5bc9104895e4c85790a30c4949316f2ccf5)
(k 9 30 0x9b86cd532cc54ca91170a91fc4491e15252440844982544b393b09b1d4c703cc695245397b2a658ccaa362364cc5d80d25795f45c9985789d4d43a831caf2662b29a8825fc4c8553ac6093f12540c524296929334f4c09234ec45c4588b95e16e9b93f0a7204569333d46b0819822365d92224aa289d8d74345fccc8aa8cca4aa99512c62a62ccc69634dc48827d3553c2a263a065f42250d15b2aaa289293d41c3d53f1ae0af4fc5c5254ec2b44481fcc74f49fa4e18f19e2046946c53c92858d4f28a9395321a24ea48428a795a6b8eb11b4f43ad070a74ec54c639eaa586389d9171d626c3f8cf55cbd8aba0627463ca78f652c5653f0af0af48d3519626e6b829d2324a798494af41d6721c06d0de15c3d88b104af14e1d45d8b313e0411b45683513a2843a8850c24382092624e5482083895223c1265485a27c5787535c48c209525442b86b3022b2538b714253c4483d35c4287318e2cc5d8750da0d72a4638b30ea938c88c213e4990209ba6aa29232de5248d9d613a46c60d4514f3029d92730c514938ce886a4ab495532228a4d49d93754499807ace332428b784a15a3084f94f24c206ce95524a759490d729e2929d8c324e4d58119d13727658c93955166c089196f31cb491b24aba821a57a464d4a594718649c759335645513f266524154264652bc3a82a93a1266191b30409e328750ae24ca28d710623c4cca70ee18c0e88119626c2b29f98621a8d88691b26e22cba89f4d416f48c9291b2bceb0d72a43acbb0c115293852c8f29e4fcb395928a4345d89f2cc910638a49832b252c9f98230c4d8851ae3cc4c95b5bc2be3cd6f494488a71761fcb38aea8a24e4cc6713f5c431c8b13748c498eb3d4a3))))
(br 134
(k 9 25 0x3141662dcf70f73140f67b95e276a18c34ac22d5714b19cb718a2bc4486728630cc69792ae27e8595920e3f87b8c50f72bc978672f255ca195916e51d372de15ead828a579ee638a290b28c4fd030af0a531c4089f1662744fc8733c438a93dc31943112564c697928e28c3a95b1e65bc858cf20e40c2bc3aaae574bb0d70872be958a2a8e9a83dc2a53b26a5a52f07b95ea28db30228a9b8b38f75742cca296132a554bb8c72c653d6f0f752c56d250f742c3149b09d979136578a1216634538858f72a45cc85b4266833caf2966b84fd2f1764d4c304f9ee52c4d8d718641ca18f309a1d44495d4ad17067a6a2fe2d6b98d71653143dc8712f52c51d8b32228e4fd6113626a678a5af21ee335550cd2e6ada8a50cb78449651ee6b4a29730af4acb794713a32c4d8c515f28ea589a98664483ac619e0c252d454944bc7b93f24a294c08c317651a360710ea6684194a1163584d90314a1fc3b86223c5851b13e1de4395d28a27426c810294a9106264cd2ce1ac6119610e598548a3057976528691321523e8910a321c6189d14f4bcb38a2ab211b2ed070cd4ed5b067a9e19ea2af205d99aad89b256564a70c30c328a4bc14a6699e27cbb052aca654aa8e50ba244bc89d1462eca951c33c33cbb12232c3a86694e2dc598e513a1ad0b0b336c28a2ba9f95731a59ca195b4bc1652bc875646d91b31523)
(br 146
(k 9 25 0xb7a8e40cb889e9ae27a7585151b33c7a93b2b2ab93d0cd46cb395928a3ac8189f24e52c52c204cd236304979760bb1ace50ad15e4bc6793a2cc2842feab91b2ec9d8a72e25147293f21c3945d12736d17014a4ea7a56c22d4b14e24e8d8c127e8b8a1a8ea48b794719e4ecacaca13a46c9a8eb1b652c9594328e4f446c6baee3d5511451513ac398578bb2926784112328c358acaca2969e88f1493161f44c94519e4e86693d35c4f45d9ea36c35ca714551c9316111b52c4f89b2ca35c9d89794b16e2bc4f93a4ac939472a22b249c3951b2a25a53d0ef1cc2ce5da4636cc506284f9767595727e1ca8d85d95e27e6188b99e19e9d8978cf40c314db41c2be7a945182274489512ae50c20445d2763c28c9389d64c3d47d0992be52893a7614617528c60a4e55c4e9535fc52c528f51ac27651863a8a55c628b312228a5d83fa4e54c8bade2e257c5bd172563049d92714a29c518db33418e6699e24e1742dccd35d0b)
(br 154
(k 8 22 0x3a829e55cbb0c64cd0315119e3bc5197642c9f8a931ca988f34e6685b9ee216c88f73342857514a6d4585671225e447ae210321c998a941c21cdb0cf2ee544a78c31d621d3d48c40c9d0f71033343d9526786793a20c6589301b99ea2867857a8a5d80b25299e3dc6b16e2863dc35c7d1d45145d9460a7126668bb10e3dc4e8c62c661821caf3ad1b0334cf5147a8f74bc1232362e6e39b1654b29331d42b4a92b2938a28a299e1ac438a713a39461866a4652c9e9432ce3d4ac94f0cd49c5992f3cc1766694b24e21c2b4cf16624e518a72ce36c7b9a313e5649eabe17621c478ad15209e29ccd16620c334eb13a1d629e5d8d70bb46c2bc5d94e116ac857c9d246939374f41d69eace0a73342a4c742c4f49393f09d31c8193736c56c1769ea36978a281b49e9ea1d46694224c4884f4b30892eca512f46c152758a523c24eb18a112250c918db27453846d9f28a134af3dd17)
(k 9 30 0xb08c7524598b09ca09d27cdb49cb896720e2f65c4b38f7296a78cf15e54c498ef0bb18e30c799531ee52c918af4aca18eb09f1b318231c4e9570fe2bc619231e613aa18ef0c153c66a4e0ef49c4ea7631ab483dc63a8641d2b17b54c2bc83a6e8b84ec938af1ee53c14a56c5994f3dc8f20e33ca6847aae8b84ed2727445d531175a45187aac652d6f16f2a631d5110b2be20e959430bb3d4a98af1835bcab8eb29a2cc678ef4cc1ee0a55cc9d2d656cb48932e220eae8bb2ce3ac9bade2ae798ef25650c5195126648d2f0ad1825445b8691025543394b2b64dc3f8855bc294bb18a21cab8318d72466d43499513a2ecaa8c52a4a1ac61523dc5d8cd49c17699aa60c195e548ef4ac18a52ca197313223c4ea4e60449c8715a0ba5386b1823dc2046b99a24e658cf45c3bc3dccd31c4989b93325626c1d4b705496f2bc4395d1362dd9524e35c668cb1025342a52f1467581d47993331613c358d208c168c52c61044c8a30931cc2585f11663c4d8ef0ef25e5d88714e7285d8a72562bc3952f30d1b)))))
(br 134
(k 9 24 0x24e9d9572865c460ca528e30c668f323654ca688da6a1b68b8494cd33c4ec9a9ee14b454678c51662e48b8928a3a4e22cbb14b22e51d1b09d36c45d2f0d718a3c93f09785d972939ee0bb604b28f73225c4cd1252641943dcb298a334aa92f22a549021469d8db4fc579ee50d27126216539532f23cc30d4d19a2745d8be8e551c4ed1509d91a3154511541c564a68a79ee9b8a3a360ca3dc3dd5b0ea49ca695517226e2bca19172ec2a8a514e1ee4497d2c24945e50b28e9a89d8c513624caa93513a17d3dc77376494538d728a41d2f051a6a3dcc097b2a65bcd697d14a534c695720622e978b1a8e50c4d51b0a2a4a6282bd3b25e53c6d9632965342bd3526c4550b5c49111528e216454668bb20641ccc96926a51d252c660445d371ee534224a28b2ac249483a362764548596329a4dd3f09d9ee97897ada1ee36cc98cd2760c68a9472d25747294d14a224c096526e5bcc693f216a785c85d2b6584c097d1222a4ba8b7976394528c517d17223c5850b0ee5141d54722a594f70a533426c6256121c45450cf745c22e5d8598db0f6314f74bc5d4979152caa78584f73022eca3a6a14f4bd4d49ca1)
(br 138
(br 184
(k 8 25 0x2ee4fc64d3320623caf885a96a290709d0a7053b26998b98f5714c188f514858cf1251d4615350cd4ac838f729e3153b060d2b13530cc493f27a495450ca67c959632be4d54510226aa594f2ea4f4c695b0cd4fc08cad88b4ec8d18a6b43a97345c4cd4709d93d0f292907296594a7847a8e36c1ccf31ee5441ee6093319a2dc334f329636c9da561ee85aa61d628c4f96f1528f99e4d47596d2ee62cb79692b66b44f96729e52c9f9512ca2561dc7ba762de54c8ba3e3165bc928ea26a19c45d1f2a22dc818c127e28cb3b5e256bd89f8eb2760c66196f51c28d0b31c3349a8f715f0cab18b1a5635e9e82fe958af45d81066a5627aadb162b64ad7b23e2ae47d330cd4fc30c5195331c27a548992aa4949f9330f74ad471452563044d92540d1b)
(br 196
(k 9 23 0x40ca30a31b622e5d92222c28c9f1ad0a32764696613a28c510b331c0a5990b31e41225d91226a579652444e88930229c47c9a986186668f50cd6b430d4730615ea989a9760a2204f30bb42d5108f04595e49d350b245c208811a92cc204f518e1a4b68ea11f24a4ac27d35216408af1e6146598412dc14e6681e9650ea4091711a2bc9909d9023d42085101d244599592a624ab28d6932166798b7a2e42da10913143d48387713642c6585118a23ca904ad9111e4dc929530ae51c91302314468990b2122264245171812ec5185d8a330c2ed0b14e2a44ac515272361e49eb2209b45c9f8c714627c9d8b718a264a990b494811741669b8c328a27615e448b311e2ec54a4e40c34254a361322a44e8f70d627c0f84fa8e47ca298e256b5831d275644f49593b54c2a4a993b3cc28a4ac638a926e7a8939ae54c4ea162d616632c498a75bc4f93f12b5144ad5318e08129c9e8b34dc2cc5389f1634dca596f1374fcac859a4e26e564a98ae112638ba2742cc23caf36c31d1f45cc1)
(k 9 23 0x9d9272043a95e4f47a98240cb498e27ecc8608c224458cb290333a5acaba8a1b6564448c520641d3335a15213b4cc7ba8a1ac508db13645c594c742c644619751ee36c818a2a3e4e84ed9f0eb2045089b1866b4b991754c3042cca98cf18a11263848a8a9d9ad0b32ca31c6d89b42c5093f13a928334d0a4e4cd3713b2a62767b94b18e4cd2b066a760c73351f26e33c4e8db2ce495511591254ecd6840a7a4fc3053325628aa88359427985485b4a32b2639532061ee95820a6e26e14e95aa21524889d51c5144ac799a730621ce09b115e514cd19e4fcc890346c61c19361c9994266c57dcf165674aba8a28a7b975066a8acc8c795f2d619675a365642283dc838b32f2af875ace102ac88daea28ee58b191b2e659c65a2e15e6d863861a2e9e8819452a62cc57a762a699b0218e3a85e49111b2a4638bb33c2ce46ca108da7a4095726618ead88db6251cb28cdab2276a98750cd1ae67b822762bec084eca114e26ccd1ae24c7589b80b4a3126669032e623c89066b3651cce8cb13adc8a2b521764ec668c32444ec2cceb72c4ac9b93d6644ec4ecb754c57c489751d42ec6699e2be4ad1b544564a89811812ec5188b9421942bcb33cd35)))
(br 146
(k 8 25 0xbb28e27a47d2718a33ca2872b0635c5149e9611825bcab9431ae4ad5311f27a54ceb0f352c6d9772b24bc9d82753b58466a6615ea998f2fe57c4bccf0e54f4b48b0aba2ba8f9572a26643954707a9cab78be8e54fc4f52b1b646d0702bc4e99eb88adac21e44f8528669bd30e2244f8f50ba5d8c7166102cc82e95e1453d0b099e23cbc8a113e175b117918aac89e8b796911e1e57114e2bd9102ec8d4f4669821592044f48f1a16245c89d09fadeb8a3e1661769394b3622e4b8a6a8b811e4594e1454cc939662965b8c70a72941e49a9592e4594728912a22e84786f12241c5b9471422744ec3994b24e5c87f07f26c8f85994a518a88f5122274608728c149c8b8cf2ed0b)
(k 9 31 0x5d4b08a72ae544959670a924e7b95910b36caf94d19e21c668284498a73345cc839915e4528584f715e7a88392230c6b831cf73ac16eaf8a38f695828ab2952b384acf72741425489152c21c274f73942a26695726647c4e88face778bc8c09ee938479472be4cc66883a3e394a58af28d1b1512e626c959471ee3d4729270ee36c5991f2b253d2f16324e1e449ca30a71eca594f27636cac92b2668184399119a29c5e51f2ce23e659811b629685846c9111227c538af18e23c4e8813dc3dd6145c2ba5cc1486b1de30c4e9d114aba96130a5ac09d49d450c131c256608c526e408a312714a938f528aaf8671de2bc9f8cf5845cc9318619b49cf36242c693a8e216c0895a6654c49d3510747c625512e23ac6694d2de4bc4ac549892e230c23eb88a51ca15ed38cf1269a99113524e2bd612a224e608b795124e7a8c091f15e304b79832e2545530c11425446b8cd26a20467893a3e2bc9f9e60a6ac6668a915e304ef0a91ee4fc4489b18a2dc478872a254c578c73ac0d249cc10f51675c4a926a54c958a52a23bc5da5e1e6127394a10e51426095130222c5296118ea2a360f56bc9f96f1911765bd454bcc794d31a052c597713e53d712ba296535810a2aa63b8a294d6844adad14f6945c4b7a7632c29c479a11743d52711b314186938c158430c50a3e4dc0a71862e8af1761e4f531a6649f95d2da2a43084ec9915b54cb6a8a1525084089a5c41846091a27413e7aa9a11b1121ae4c90231c5788d0d2274508611d42a4cd2eac482e65292b29ab8879332256ab852a365e49b8295716842ec453123043047594d15e334b689d14a3295d6141ea8d85da4e4ac584f315e31cb888da964dd3545c24e35d0b2e2314b795329a3349789b859c9b91a3cc30499514c291f18a6043cd3545c728a55653d))))))))))))
(br 130
(br 116
(br 97
(k 9 33 0x29c20646c4aa2a1fcac8b708a554a30a728249c6925e42492856a2e4ac2823495114649856a3e122628cf14a4d4bc9a1524a187f19e5bcb692f24e5a4ac9312a20b65690904a9422442551524e7780e6b19425b49385b2b24c46d05d2c657caa9252b24c4bd93911b56cb284ad5f4550308a0552a2142488312f69a85127a1bc9c88da5e0772843e897122bb96d16e5649890924a2784bd0325626cac85092a2dc328c626224a77a520d2252a08b21226297614a388539150c2214b19490b220c3a91f12e3145093209495e2eca6a562ac5395916e24e16e8f9030a1063254559767781cd1f2364acb294f2529f8958b711b40c3c8ab27a2e8818ef2524688a91f45c15a2bd1536cc105712621455909206294678a72cc2ec23e5692b18a779172e44e423caf2921d42c8630da424a897f1394fcb891f2522aca5849c5c89cab28b9512124b8478fe28a4a449d352825448492a55c15b45c4aa4e4ac8f9350951fd6312b12549c8aaaa1422bc12293a2e8d8a31271150a14d5632125d8929512562568d89ea2e53c14a9a83fa56b18929612ca4ac5c9392b254c46d2f22a5da066c832249c379450954241751b11f25c25c7d29a50820d1f2ac2849b2b221cbb19e12a428590f255445c8f83498115e1ecac8cf1468a8590cf23c5447912a568478cf2b22ec5ca622362e43e85916e2bca887912a1447f0308854c41f4a10da468710830a12e43a94115e53c3d87f11e4e4949711361f4174851461a426c450a2067284ad87f0d24242c8752a225c558a312a4685087512abe82e5392562344a88f212379552b26c88a820cac92958cd92622e4aa8db264234958ad0ba2ac5188aaaa1e44b85691503b4ac8b92a19c174b9304c7)
(br 132
(k 9 31 0x58ca38aea7a2ecb398e2ce5b8a515a176779431222244fc0af2345da4e9e8913046584f53b54ca289fa921664986594e17698836aa217267971127050a4a114409412e2304559762b4a38b74bc0bb2cc51899116284558c126e2e46c9550c151c5c4a3a7e65c44a4a53c56a662664a8658b727e548a993b2fe504a287f11e50c989372be53c569472c655c518950c14fd0b0c299710e4f4448911061c4ef11e53c2e4970ab0e6608ad0ab2d69f83989f28ca89271470ad20c9b8a4946182a284fa4a4f4644678a65442044190e0bb204730299765fc3d88f11a264678b91822e8568c1564c71452922acc2889254304a709e95627a348409761f46789109f2e4448a514e6c81f49dac625c9388927a544a58932665b80c12053d58cc69252fe5149897111253ccb47c2e454c9f851a6e49cc714e292364af11226e31c529512c2224538ab0ea658639822451b13d0608b31de4e9432662bd272a24ec31d4714e244db)
(br 147
(k 9 27 0xd915d1b2508ad16e6449f9434a45294d12240c95863a6a36c4dc949750f24fc8d89d1722bc188510c2534c51911b63bd790a115b27a8b9470d94543a89109f2ec4484f8bb42c4545110b15e4f4c694a15d244528c720650c5794d3140bb21cc7184204db0c518e5bac21022949a8a132c31c5ca4a18e1724ac54b023889e95d2864ecca8aea8a6149a84095a1765c89aa9a172c4822e9e9471b6408b71962ecaf87d172554ae86d8995141de9eb4210258d153122baac94d60457ad227a5b4b095d116494a513e5d44e9764cc59852a164a49f82951b2c64cc2ec54966628ef03f952564c710b36c27a4e857a3612b364c745c5685488d98e2bc5693218e314b75042e42452528251c9e8a515a2249984f941314584db16e32ca29294e426e9a9032564fc948af1720f24fc4d8551162bc8198e988454832525344091f0d625c5192521627412556445c5d1122e49495e47c9f05c90b27c9592f27a19c2583908656c998572d62b4b305bcb188d0ba4f9664aca691f15a22498922057aaa4a4988c7454db10b13347c4c5152dc5eca78b71b64cc81943112a38cb12b09f2528a92f2d642c819412365d88a8951d4c1)
(br 92
(k 8 28 0x1570ca27e959471765e4b894526e28a59a162bcad9472ba5649b9334a4a686ca722e29a8ef0972a43644087f2e22ec4d98e5b42564f93b146b18608a326a3654f0bb15e1fc7793f2065249a8a914e26cd0a6228a26eac94f18e67898a5e2b44fc9aa0e0c1176c683648126233c32a8a4d4629790c72562ec20d633426b44e99127e1649889594f30628c5f53112b3bca98935c41e46ca6a948959472764fcb995f1464d4569a1262314bc95227618e949350a34fd590b1ab22b5330b19b2564a989314e244988cf1564cc514bb18a3bd490be9472b229c51a8a54c4cccf26a4fc28d3b29e315070c74951f02b21fc9f4a4b18a34fc5686110a5a4a389108a2ecaa94d26a55c9d8a3a8ab08ac856d63057a6a27d4f0a1494959b21394ed650d91424e89c895a9e6289c94e26a8f84ba162b260a2e32224c5295b26e584568910a395b5fc4793f25e2bd031321764e93313514a8f8524a933c204c10994a51b)
(k 9 39 0x26629c4a94f1032b4304b88ad2cc9c96328615f0fe51cc14ac42c539460941c9513421849e8991369886395221c948b71421f49788913a3648b8c50c522a4bca892911e1b42785b0f222cad96f29618a4bc9f96f2b6494b30c71cc454db12524440ca711525e54853a160b198e4d96e28c568a7a624cc1d4959829d84ac9ba6242c428891422743e88718a4a46c9760ad13650c3395125e9882b4a7922144388870f25943a93d136584a095125e494b318a3644e92918e6789299612b4ed070979764d4a39790e2176a097b27e58481a3611b0b3a2a678989825e49e89d1125353713545c4fd412860bb454cb8db1264c44888a9826348b97b27e534449414ac28236c5154922e95aca14529e9b8988db2aa3653554428cb703046da62a99791123644e96328a4d4b28a12822ce57ca516e264a69514cc33c4e94127a22e508bb2a2152988514d911a224b28912c624c999314ac528db16e50d3905b8ab2ba59c6ca665144f94d2924e49a8a299e5f4a09610bb40c45cc71324dca894314aac86094f14f2a4b694d2b219e45d4913329e2249b9552c220d352a222e4f8b727e8384549a93d2de4ccd928236c5296315a2dc4ac9d11254498a7608a9223053728620c0694e4999893420e42895d2c62dd150ba584b48a529a5949ea56504559512366284fd45182244b795127240c628b320e2dc9893b4bc2dc1bc99a9e24c9a8a4ab22569889da7218e5689899e2ec4d45d93325e1f45b94f2de4f4a195920e24c46ca793f0da4f4a197d304679315145149b9612926d9414a42fe594999821fc53999132294c693918e274a493d2a25c44993517633d252bc5bc09526a10695979514204ef142224bb294a893f15a53c4ccb718a0a54cd3b22e31d1f)))))
(br 108
(br 96
(k 9 30 0x14f12535c9990b3421864bc8b8ae830d815ac8ba4e5e44c8691120be4959506953c122618a21746f12a0eca183908a22458428cd720449d6d1321a4102a195625ea791763c4ac8d91524d410671252566b93d29e40ca68c751c2d6a09154ec24c928820d72de93893a2e22e978690c730c9991b11a47d4504992711b5ac8a86908a1742257904bc9345ce550431cb5ae224eb4824d1722ab0831d272c26152511a5797d1722aa204ab8bb0da5c44596728e50c9d9332ba41c858e51725349b91708108149c4c95523e574b889522a54c3957326611658477514a882cd150c747c50c61a2e9e850d3d1762e4538771865445190722a6b89e8c340c2aa5c8bb1ae2bc4c8818b30fe22c538411321dc448af1142ec1dcd72aa368c7099194a3a4aac80f2599721943991b27a1dc8391f22a4943a8a70bb072ab24f48f82fa9e5148109223e3c86d0ea25428d1527c2548d86d1ca494af08d0d727c5797d2842cc5192515e23c3a87b23e9d87284f9ae938a293229e46c6b8632765f4ac8e50ea49cb093f0ee2745c88224e1ae5384695e1d44c8bb0821dc690e512523e4ac3693e4f43b8410ea2745094712655835c4085a6145146b8e51662084f8d219c41c92ab2458959250a30a65c98e27e31c5c87113a59c368d72862ec979712363948391f30d2908d09f2aa3b85928627ea78c1b5a13f4a53b0531660a663aa61271dd2507725409f0d22cc50ac2265292d624c5d9556144fd71092966998b0a9a29e4ed1f0a7a52a2863848a4a51c5d9335cc2d63bace25228e6389912a2085d94f11a28a489251ae51c6516122413f5ac948a116651cc795731c57859a6624c928d71769e893a364bd09)
(br 160
(br 97
(k 7 18 0x494495271ad126574b892f2b25253f12a53c49d2b2863945aca484d9434d435d3d081ada4fd2f126136a28b29271ca95a362764fc97a1241c4bca5394b09432a65c44f51b2722ee9296328a56463caca9e316584cb91516153c56c9d1714f53512f41c14a9391b4ad171091092cd29)
(br 99
(k 8 23 0x27e32226e272a792b514a497327a2569da2e2e653c85863106bf9572d628c9293e514318bb19e2bc4188f14655c9c98f26a53c8195926c4d51528e12b13a5544d966142578730fe18ca384d90615ec18294b31367285297640c42cbc93729e4f4b795928e2956349c4ec395274a429460cb98a517628d2720633d1b08325660cb896314a362156418af0a91f51b1155cc28d0b07d07d3147529e4e411e39a2e16f18a529766689f814cb30f623c519ca2b2b185916327cb896729251c339531272ec27ac78ab28e2ed290a54ed09)
(k 9 39 0x4ac890da194a985d1321f443952584728b32bc1744c9591ca3cd3710a254478669222744f93d0514cf45ca59032864bc95a9e2368388aa5242c92841a4e0a92bc488891325583484c99a6b85912b152508528a94ec19a548891ae1644f93b1322ac5094e1844bc8128e1060993344b95642c9492513b15e458870ab2a646c9b86312f205170a922e4982952727c49c910559632a44886f13e4ec5288b26c0a28b91524a245590b5a4e14a9589295e0822e9530de24c49d590a24a427c9293658c585152cc42c9d92f04e95e63d17256334a3a9e19a15e2952b1364a4a704a95e4542749f24e1cc4fc971172644fca705d14ea59512ae14a2551b11715e339ae62859a1228c26a644a5256142b08bc88b24e20c5985f15e7284514516424c394af4f414a93a4a20eb68839431ca4f86b98a0af2ac499031caa484a8e5206244538b313e2bc9490e24e51492ab22da368439020af2844394506f0fe1d43b8732c62cc999732560fe8587285e2664dc9f12f33c4dc8d8b1a662f84a95e26642d0708da4e9294a236a384dd175646709508da4e45407d0b2d618c5583909a1b4a1081494112408ab35c10246d271561843f8ea28a49892ab25444582447f15624c598430da3944b82a93e22ca889392b1ae24c2286d1ca578928d7564408ba28a678a624e45cc896722a4a446caf2862241569389322e42c94a5615eaa94927a5484bc4f92949c578579ae4d857c4ad17294b785299e14aac92f2724cc929150d708913e4ac9290b28a2362c8b329417ca90b321d270d7254949512142bc8d9e60ba07740cb982ea565297108a14236833ac2124284630fa0fe48845d63156514a89733021f44b85d1224089b1e6155244228399024299a236236528a12ba41c8588d92a58c598a9252394a303391b17b50c5990b1465095910e24cad9550a16fc28549326174a888b2e251444967122334a9929424bb)))
(br 168
(k 7 33 0x9d1565651f1292129d90b2ba2ac4293d2d6204e50af27c4e94b08126caa98e24ca18cf2ae2124894705515e56448a6a1669988fa5e41c18e30d0928e9286194e4e41568f99a2526b80b1a6a3b827a7a5086514e8f92510e2246b95720e4cc578911264bc598e5286564bb1253140cd4d4a288910219d1f0fe4bc6789d0bb35c2846395e186335090c74fc538932865bc488c546c1869286ba6a4f44dd5908f58c30d2f2725b4a78b32664ed03)
(br 80
(br 132
(k 7 21 0x398e547c948ab2ec2ec9f2864ec31c43a7a2924f52f14a55c3d89108511e264a715e09f2e43b9611324f4498a50e531cb30b918e9282e49f2164ccb185ca3e4bd3f0e50de27a5d85d09482331d3f29a2949287b12293846ca49ca6b8638bb25224c6b986147494cd)
(br 148
(k 8 24 0xab27c558b690e29ec895d2fa214b91391722aca316d1d44c8558da1663b81ec7997210e598991364088b12a27210e27e559725f42ad4708d3cc4f95210e13f49cab13262851d4529c42c49d631164f4575612ec2ac4e93f04f98a459ae14542c8a8ab17646c9314f05d5f49a89911525663862a3618e9395e17224c4d4d705a21c3696d02a5452e4578931f442c9b0812cc3a89790b1aea788a98ab8831d633425b42087d0e241cb091b34e26abd89a8de0b4c8965272494598512fa264c3)
(br 156
(k 8 23 0x2d62baa284da761d4529350489721b4429372ba514224a91374bc31c4ad451442249d0a524a4dc751ca235a1092b42dc8638b30f714a959252864dcd582e952275a127e16431d910a54f49aa2e24e40cd7143394391451864dc92a0e1ee27c3dca524e4fc2ac93ade1ee9a93d2b651c99ac60c8a5665c4ad3d0b941d451ae63cbe8a4a6a25e47875302b885156b1534d45153d20e56ca389aa7615627cbea662c24782cd454dd150638870f60f6598d713e24c668d5986186b7a2e32e9a95b28e4cc30cad88f2de27c5193b28e35c629334554f0628c70b78ce6183346f14ad68528ea20c6d58513e8b9330a54942ace511749c99)
(k 9 30 0x15e47d3d2c252cbd965136244a198653c30a8f95728e53c9ba5627c548b327e5749787d12b0a5a5658d1f0c3274438579ae14a6454f2c250c9f85291f2f25bc4f94f1669ba8a1535149a89727e3dc4494f5dc4f49aa7623e685331350548c74d44087d132b196f2864ec4388da6e4fc818a2a5e668548a28d72ed070ab8b092f2560ba6ba8a5d89d10e53c4d48f8b7a5e46c4e94330c5486385d2cc4d44991f18e2a45391e2da244c195727e28a9792b2ca57846cd71b31765954503931c6253b4f450c4dcd712663c4e89710e3349a94f15229c479020c34ac6686190635c990b32de4f48f89f0fe234548af1ed1714f171594b79730b325640c8dac256c6cd330e53428f872afa2565c4b08a51662344f88fa9e2753504f926294728c341c3425c428c7d1a12ba0ba3e91b6a45741d05d104b9858d1741c47c87514810f727e3425f49992f12b2eca9a3e46c728998c25e44889d10724c4ad612e6c88409366c4b913b083a3e53c4389113f1765985da6e18e72a8a176999711462566ba1625646c9794f15226cb88af3142de6b89ea061f48598f0b9274668b315729646c998cd4ac6394717692857c1865da3e4fca39454ac22d3512e23c35ca71355e42ed0b09311e3353711f28ca7855a7628e514c713e1860fe5d93618e4dca90c323e5993309914f63cb893d27631c4f8b09564cc479352bd15))))
(br 72
(k 9 33 0x2c29a8b0a4a4cca79751ee5c8771161332e4a29272065bcaa8852ec578bd986040a069290b266668990da574548951036444dd5312541ca389a8a797222e929a91256148388947c23e5ca7e2c253c839555c42a440ccd4545845c93f16154cc502e4d294b30659c9b8af31a5d4beac25b4c28f7116265173942b66b94b0bb0cd47d451361352565da16216a793b13ac08892ee5b4ac8b313e53c838f721628a958d09c52a65f4acb06206b793f32222e9d8605454cc6852f2ba20e2ec19d2b1ca2cc44a3e6c4b90b90c26c42cc3086791b1f45d97d19a166528a314e2ac2ec295141ee5c9361d422e5c9aeb889915b28a4fc9585dade61895861ade578c50b7a7e4d45985190326a4acad9473222c26c4a3a7e9d9531031669988191755c8da4a0a94ec29ccd1761869a8458c558427d330cd33c2ac519ae8aa9205794a2368b9cd4d42c8711362248390b075554da96d1176449384fca4a2e5bca59372064ac8395d5849788193a26462a9a08f2069295326e5649993519e58ca792b28a454454a92e2152668585251ee5bca79452a658c9f95d11a644b88a92e49784ec2cc92ade5354924e56455d5d18626436858cc31dc4dcc50f75c430ccd17640c4586456f2e2548b89614549aa2e9c827817d1b0812cc4ed2511a534b917125e6185995e22c494bb061a3e4a89909f49d09)
(br 176
(k 9 29 0x5988497640a4a534a794526a1769589e98a6e4c49710a51a48385da3618a294d7081224494a498d2c65546b94d08a59cb893528a3946790320eac84091a2bc6185789a98652c498d70713143c8a314e35e6796d2b22ed29093a4a24a24a9f9371372ec564f31ca2b29a97112535cb190253ca189385d2ac4b8a197628ca58849af54c60cc7204194c1aba0e52047b042459a7e40adad796f2c628c3989d11a2ec3d8c7306b889b93f49452d491272ba9a84f94e948292929025c4a99432ae52d2b02ad4324a4ad2929230d1b0712b2aa82052541ca687292b27e4242089a94931c42812640955212859661248395d2ce46d45093902554a593b25650c4e96329e234bc94728a819721351ee53c4b9552b24ec44831cb913624d2520e42c458a51454ac8114e66833d252ae4ad390ac92b26e29c20903334235492528a86bd350599632ba4fc9385392e1ae92863a560bfa56a291b29e66cc69711ca7b8a290a5c8858b911246c6b9272de2b29297626e4acc522a0a50a5635594f4810c7274578c305d26a26a1d5714e5170731e635ca786328620c478932365142949591b30c44863a1233c2a6529451861124988314e26c799762724284794640c16345c8d88f07a3949fa9234231c12b525a12ba1e9890c4a567294d3720beb88ada6a51d452aa28c1466b833a5624c799554944289292b4e4938638d25c91515b2ca5bc9f9091374949d92b29e41c2351521649c4286933427e5589b94e1c49587d20e494348a34a461)
(br 68
(k 0 0 0x0)
(br 184
(k 9 36 0x28e8f84ac2a4935146b82fa1256c24d4f1a951d292d6212be85f4a941c4cd551091260e82fab20330d70f63cc8111a23c5195b2a60752942c1af53d592be51cab99318635c9591b2f2514979552d29a88f94f45c23435c4689f2563885512f1023e854a0e0cc28a9594f15e554b49e60f20e91759c26aaca9a14f4d5392e43a81ae8b83e92b53c7120e51c418bb13629c519552664248599a4f4334194a392b05f14c85832ac626c17cf30f628c19822a360be1f4b18331eec98949ae59c3dc9f96f28e4cccd0336c4b90c74243a93d5242f24e40ca9c86b9094a54f0ee1729588ba7a5547105488151461a365249d054a5205d92b1e651d490a335c17d4f05f47c4a4b191f5f4335690e5424425672e43688b1092348129a1529c93d0ea3084d4c321241c8595529a21c2288d12633c4093328e45c5d8612b24a84fc8f8c70ea1dc9e9071169489525e1ae9589b186554a686115e2fa9c98a54c8b85529651cad93d2de4fcc087d25215c3b9032362047111e1d45189a8a799a638b312a1e4d483144788713642ca922e40c5995b29651c5191f12a31d5905216430895a920e26b8a717630d1512b26a2b24fc9a84ba9e1764585910931c53d2b10964c41d670ea8f85d9ae2126688fa7a314a5)
(k 8 21 0x1169284f9ee51c2e4a39355cca98e088b0e28f98d1ca33a0e28fa8a2a6a78a2b2222e838c89032a63948b9330e226d3d0cd1328a89d9470a64ac4ec58d474d452c928c513a61cb1a3e12b514999532aa51c4e93b14e8389990b53c4ecb18bb4f411a66a2a11b494494bb26a6ba9224e338a5a165c8a712a26453c9b25647c559724f4468951327289eb324cc8a90724a05f24e548c514629c4c96346c24a3f8bb35c2cc8b10b24e53c8f9472761ec538a2a362344a93d3dc49c6b93a1ae18e9287723e41c9e94f2a61244589533d2916328e3946b8a72d65949d95527a2526789497655c2ec4f8931ae55d251634cc3951b06733509)))))))))
(br 132
(br 144
(br 68
(k 9 29 0x2a4b18a30e61821163ac9f0fa2142523e952106468952ac1a4912a2196274538850a2234a11555ac27c4892621c4cc20c1a49f3044995121629cdb0cb19c4d83e8205333ac468a32dc52820d632aa2dc3384d2e42864ec4b8ab27c5395e1632e44b89d0b95546599e0609d621c6d86927c488cf1641b61eeb191f0de20439849961252204a709f2dc4cca09292bc8598221475057a6e5644dca1a4e55c8d95325e172558a5afa0a329e948af23655cb728225e4fca1957122254a0aa20c150cc697d2ae544a72ea534aa94909d33cd70691550b1a668d85cac2418cf1ae6682e4be95529a4bcd72d636cba8512b2524a891f11a2444a8a114a72832d8512630aac89d554559252e65dca58b918f54c664498b70935554d32219a535494cc5255d2d20cb614b3953082b589b8a6b42d484cc8131a50c3b94d0c58a51228f89d28649cef15239428a5e0c124eaf9a90de5a49794d155104a49ee05549d2a646cacb1e999ab08220c4dd9d133524bf8ef25e33541013a4f99b1162dd85304da8851426444bd5d2826a5291371434a56109f29a196999272c22ac50d2529247d0b0cd5444d812a998f750c9284faaa46c978a50c122c4e822952214a89491ca57821c5b8cd544ae8aeaa612aac97529a50450d0b14349c2e55535c2c65aca9a925343495d2a25646589994b2ce32ca9881294295610ef3342a49d0ab25e14c490a9a662a43f099a5e564670b94a455499899a9252d4133cbb)
(br 168
(k 7 26 0x412526391f2964fca08a326650c4dc932d665c6d9870773341dd2f0ab2cc2c25d98625247c9993b12230c7bae65084d99e0811fccb0b71962cd4f05598e2dc2ecd719625c1e84bcbb174244851661663681d4c71963885095e0e42288d11f30c30c7919e2982acb58931222bc5383b885a9e29e6596e234144949865092a29232959)
(br 148
(k 8 27 0xc714f2c24f8d7186126678998931525d853c5d1421946d893286584174d709a2c22a9711861b5850bb13e286b98d70ca26c950a799629e6391f3425c467959204b4842c9f05b52725e5e4998af1d44cc9353c14e4fa6e2e63b861a3e15d584205432ec26e4f95d2766846d8c316e24cb987729e1b4e0861af22ba509630b747cb4b0a0831fc538558b713e204bb0e2549821361dc58d612765a4419735f453ca593b2342fa194d714d3710a23424ccf2e242c63b1eb091b2c662c2057325e26c24d4f1675a49993b06511a1bda11a120c5b8a7a3e5c8a78c28938db50c614211766a43a94b584a095315247c9d040a8624ca789d2d22144d95318647ce5)
(k 9 27 0x7f0ee29a5549d2e6658af0ea2446345d9530a72ac9b85643925e4ecb688129a2858509faaa57c5b967142644bc8a6b0a4ec979572864949d02dc772744109119354c4ea9e6089b95313a53c610a68ca174208a73425b4b90b90fa194528a707720c508a9334564cb29629c498b72e26349f8cd2aa4bca6b0a1346182ec268911dc554408b7274c109d061634a1091126126a9a9e12229a619a1077274274410f6194304b718e2ac538ea16e31c9d92f19a5c82a5bd03b9862ac598a919a1825c8e64ec7295d13f5ec4fcc732218ea79595cd1f11f24a15e2e54f2362920832e448a9e999590174b953c2514d29ecb81965db0a35c618c719a53c770a49722d6a786f1021725d8cd2b22687533c2be9bac226c23c488a69720e51665c8ab5e4cc93f0b90b91944d0c6ae6a985c88208319e5c936131276504aab1a1847298e30a5e5b535228631a9895529655ca4ac2141304938a916ea78a184889f304294b927613e929692aa2dc2dc7713631c5d8d714f0bb555412742a622cc10c124e1429f8b32d64eca4ac2166b9836c4093b584a9ac6554728771412624cc5591f2ec4d87911f1766385d99e1225286b99a3aa1609558c31c1bca093a2bc979761c43c89f0ea24411eb983b8b99022e6468ea31c2443295618e4182ed730945483baf2102c28af94130a0e2a693a2aa20858d372aa25ca18599b6564a6850d4d49c2753b2f2b082445791a32c204931552e25184ea4e106ae8a11525e54f30432c2bcc114f5e4b70c70a19762944989f1435846529e1022cc9108226cb90bc89793a9b94d26255ca793f21613a4f88590612299832c9d20423c7533c274bc8a19491222924e8a53222865c8a18a64c42451f58c2459b07727c50c9b1316344c454ae2d082443bb0a4c4b494129a55438865ae61e44d94f16e584214639721d453855cc728431cdb184f7))))
(br 141
(k 8 24 0x19a0cb2e22e4b98a315e999372ecbf95f27e4bc2ed471371654909d2b408e56a521674a44a54708328e28d3d2ae2926f53715323c5785699e28ab88418c34fc2ec6799327e5049b8ea2826684ea4e6386585d91f31ca197125e4cc9485d899a8231ccf186338a39411429493d4a4a48872a4b08472de1cc31d3724a2bc9797650c49863aaa176a9842a7e2824a48904198e608a75746b85048924412616f2ad3324e28256854a52659470a14bc584791415c49f856d292e429499852a3e14a5196b0f651c478a214246822d332be49c978a328e4a48f89b2dc24c4388d1363884493226e2ec47d3d0b94a42753f0a6638ad91f0ad4a4c3133244e5)
(br 143
(k 9 29 0x2e41cc1d44896b13d2d610248a7e56453c93304b30b59065489ea8e294304ba976166538549312aa1d4419911121662ec54953245491856843049e84e93d524b98a328ec08b589f1472a4a10ab16633cad13f122174a29a114e564a38932542ed5105985494a9e95118253c4389f1122b4cb05ca92668658891724c4b727e9885090e604308cf0ea2346689d0ba10e3262844f4bb20420567166278438a91e42ed911475c41429ead605f2044a9672762742e8720e2ac82047d2924c4b714a0812ac458b316e1065486114a07558d830b359cc88a993a4c8549311661dc4e97315a1d43c9911315c47b16d055ada2b4ac925204b58390f651c5b89d54419c5184ec8319ea789d1532ec398b30f72842b5732e42a4a38ad0ad2641fc9f0d62743a8a98812eca88ca1634f4b597329e0e44e8b595a13a28d470f72dcc131c2b22e45b93b14a63856a4e574a495114229c4994b19a28c488509766185d81f4bb18e29c2ec83122548a31861335c46395a28e4c4990990eea884096e11e31c4099a1262ec31c6189e2445b98314e1ec4f94215a15a30d45262524b90b90a11465349e9290f6a8912296514515711564dcc693f1222645b563159554a685392f12f63c5185f1569e85192f29619ca98a751c2ac1a52512e28ca68915ac2ec4ed3d4c41fc3498e2dc5acac85990627428cb70a62b4c3304ef050a7a4a44e85095a51c2e824d81204468a50460e4b885096e09eb985093225253cb909919632840843996a883a94e0f214c9e97130c16e294c71023b8528ad2241fc938ad244e5)
(br 147
(k 9 33 0xab304a392f11e21c4d8ad1465ccc1937058c58cd72c29f9825cc3d9832da9493909d3945289f95e13a5b87297215e4fcb08ad14a618cd16d10215eb08c32ec2c25549ca7e32c729592cc5845d83064e9552aebd93f4f49d82753d51cac98e0254bb15e20c598c33945286198212a9f83108a9e871172a685941ae2ac978af0e530c9d316182a3a7abd8558c32aa5d8cd11e0db4f4b69b12b26384f4b18a3112bda6e1fd41063a7a2ac578870bb2a4528a30a936c224b91863345993f0c18b0ac6644ab912504478b92e630ca195529a2cc63982ae85d98114252caa9592ae6b4ae87b306928910bdaaa14631cada7e2ec18eaf8db15f58c28d3f0c153d3d09116e2e4c28c15343045d8a94dc1423a8cb2aa2e43954f13e27e2b4c1176598aea4a8586d828e6d90b5bc9baf6102c588f24a1ca3052919a2e5330166b188929e66c65947304db08927e27cab0b325c4fc0ce9f97d58c9994326eaa8598db266c78a1af622c0fe6d89f12257ca792f0de51cbd9461f44382ac58d3d304929370ba204a10db27a22c1cd250fa21cbd94d6144d8b714a0c127e6d99a1569c8ad0c12bc4782a4ab2e45d9ee27a166b097317226cc683a93d252639431ca2bc6b8c34c44f4408b92862cc6d8509865549295929a574a089b9610ad94f13a5bcd79990fe584d727a4dc4193b2f62faa396d4a41144088d2b4274b29611d435d411835744dd4d24a608b1a664c4488cd0598af1566088b15a56454860ada5f417cb902328416660937494aa94d2722525853116d31c574cd1290954f4c30a12523045495919a22d4115b2945d49f0c31564dc4e9221592824c4a39653045652917256c5292f4ccbb0c10b292924a4ecc128e4bcb58a5274509412625b4488cd4fcef)
(br 148
(br 133
(k 7 24 0x22458d7d0a998e2a40b9a763c26cb926613ea1a7e574564830c733c304a71322e4810de4ec4389b10a284569672ba0e4458a718e5989316332cd08b702649d1261ac3f88b0f2214a18499422a49e8771124f8b70fa26c538c736c106599332be5d82a4bb0714cc4f4c727e7282dcdb13750cd7)
(k 9 30 0xc1564558af15a9f8cf14c5987591e2fe3387b07b59ca584e88929629c5c8cf0e433c2856312cbd8639461423055d15968431ccb0b32b25d82e9ae2fa544989ca28218e17267aa63acad94b306274598a70c72ecd097b2ce1ec31ccb05d98e5185d8ce93a7281cc8915629c678a1132304d720428c4e56311252c6b8a7176a38274e52ce2e4a58c11ae29c5996e166272678d72de51c9316d2c259ce29b31363949c96328e6849297928254465a8604e9ae2254b2be5ec5796d2de1766385d99e326a985793f50c4fc679267785493f35e60c5b84dc3995b29e57c5798e1ee4188735eb389e94f2fe51cb39b650c304d08db2cc27ec298609d36c9b9471525385449d2ce52cac8a09b61d4468952ba32c549ca15e31c3086b11619c53c830ea27ca39431b652cef09f09d3dc7588b2b66bccd89b15e18e9c8b315a30c5c8e554c1b63bc9f2960d2a38a99725744f4a18ad172b19912a24e4728b72253b03bcbb564d494b282514b28c699e59c674ac8ef13f53c5d8752a259c57c77a86b8865c569de6045595b0b92cc9d94b2a226450a4a58c53c57a721392a4cb08f28654c55a8e28e5b851d4f24a71cc69b31462cc5793b2c64e42c95b14e2dc3e9b609329e6589896e234578b3172264569ca9986796529e26c438ad9562cc9c95117b14f2a4930bb1bc28e60b662bc4fc36a9f926618b983057d52ca896719e2ecd09ae28254460aba27e30c950598c32fe35db30c128e35d3f54c1ae574c10a94fc4c9672664e4a888763c17135cb93665f4ae94f0ee4dc4288d12a5044e95127a2a4a388939424a51c56939112254b8877a9e4dcae87f52c7596f1ee2cc549332dd2f))
(k 8 28 0x27e122678608b33dc4bd492a21729c93d14227a619471ae2dc554cb19a2e21269789b99e584bb0ac99e12660a1621635c9915110b4dc2cc4f949276554b88a113f664f70a32a65d8598f61ee41885ae626eab8cf1866385453722406914260a6642c9e89b15e2945b89d99a19a9c84e53b31c4cca71ae30cdb2244f8d70e21ec5587d11e2cc4d82b4c11565a498a5e5444f53f04e9226795716e21c578a51b6112544cd0f213a4c85686b89e26c08cb71122446d87b2ae4fc598c128413a998872c235c6794e28e5fc66a761824f4c30a131cef))))))
(br 96
(br 144
(br 92
(br 123
(k 8 20 0x1e4a916626e5cd7911e0ba2ec0f2ac8890150565d851b1e4ac4d06f5c44793e13e224479572660e45493b14e409592665bcb49271594dca98aca7e2348f89daba284c793e948298b331e6284a48106911f194929120d620c7111e04d1749114227e54ca68492764684b88910426ea9af218f2fe4f98a16610272ad6081134948c54acab12b29a4a4b705096e58c9588f122a78be8b72d64e853c9d09a2865d8912f25340be409ca04d394578a92244a47288913a2a894ada0be1764492b27c93)
(br 133
(k 7 25 0x54c27d3f56543146d988f2e667cab31658c8f8b7276286a68b30c51ca55cb18890e6a78d70565631ae55d432ec224a7a4e31c534a194f18e2cc5b89319a2a52b0a79c91065dcb7859a525b4628a11e64acb189d4fc25d3b1432ec2accd13b49c5b8c758454c2054313b52d2508d0b0b1a53cbe96b08d2cc4d3926d453ca925620531)
(k 9 30 0x49c97844a9a41c5e46e4bca9e5f4d09262dc5396d27618f554225a929a2dc5089f14f57cbc93b3141e6328839ca2ce2a43f89110640d435f4408a329a0ccc59531070a593e235852a628c52cabafa9b89bb521566697613e32e244b39763064688f5545b84f84fa0e55cba94d15e2cc418792f2554388378812ae1fc9f83910619c489122dcc502f93e23c8384f9e62a441cc52e22cc7292618ab682e979163204838cd0e22a43c95711e24c469a12de2cc5b98b16f52c9dae61562dc57811aaa9124f85da0e928268549123941522e98aa7ab20afa9e5cc4d2769889794f0b749c9d93a0ef1532ec9f27613e2a94f1072be0d218550c6506153b17450d5f1064f81eb2a15683ab22760feac8de15ea7953224224224a72a454c598a310620eac94f57429e0832249f02a2ac8d92f12e4ac8396d204dc96e0b60ce5d8c71061fc2684092e2bc6a4a70820e4204a931413e448570d612e2e94f2a652c710c58ac8892f249ca78ba4f8972c65b4ae85318a3c86294223c13ea194b15d17654cbcb5e53c3d92b16e3cc0bb564ce8f36356118e2cc5091a30c29ed492b11a1045b81cd932de25caeada1a4388a78f20d2e282e87a36a1988386911a5087589bab2be8be94f256314a914f394930810f218a2ecb185dace838332a62dcb7872a962560cc3c88f2a62dc5088391a5bd612364bc4cd5d5c463c27cb727405231abe9125848d8b713b4ac4e84f9671560cc618b72b254d0706f67424cc512b0812ac3896d0c61e4548c71ca5e44e83c98a53c6188a575694a4b5823559127534979531594944ad5d2da1569d81d082152668c30cd2765389f8cd41c4dd292622a64dcb1844a764bc9f96d13f4a4a69312563286688d16e534728b31864c49304d0895e494a9e1021025cd5926e4ec31d4f14f1761024f9525342ac24cbb2243c8a1314112aa8412e62ec9b8c7a56194839252751f)))
(br 148
(k 9 37 0xbe9ca558a911aac84914623c6195e5b41e87513a285272bea195125e54ca59412ba2dcb391f0ee41c5b52b05b821ada5643a8c32bc8f90b1ee1a42b8449ca2754f14f24c12713ea188f11653c509412ba4acd496d22a2cc5487518a1065b8c326629caf17d3cc49da14ec2a69d84ecb48a92da27c50a4e50453a862c2618770af4ac62d1f12641c4ac1d4931664ec5649f53c2e2a189d68473004d27cce88a4486922a112499710fe23caf1424ac338c50ea15eb688313a6d88107f0891070372dc4996d052409461024591b0a725c0b4bb0c2979254ca86d2d2544ae8052c222c3d82d2bc27e5192b0369461749589727659c2f84909622c9f0e513e57824ca318c224bb0931bc28c7b3422280a31941889316e455592246292b36c14e4a8db10414623c5b89514e46c811d41d46d83ccaf2961fc3993e46c5d8d214e6184fc5d0c5112a084d0da5f4539511411d41a55d17614e6189f8a5a9e4983a85d6f417441284584348349b624cc6941274d70ae9512a650454cbb4dc234408b718a1d4618930f65054f0b8b1e544a0a8611ac684134226e17d224bc9ca54c419730f715ea789f093979614b989bac21ec41d712c61c4208d718654d4314b2e627d5d5642961762bc6bc9f14b29ebcb0a5ec3b9072e233653ca918510438ab22b2c695114254ca0b7a29e5752b04aaf21c46288b08230c2663c9262dc2f24a951116288478950e43685d15d1d453c4f849a560f2b08ab2865f4a15b4eb)
(k 9 29 0x8112a54493834a1647c61ad22bc24ca111a2c24544955325e5a4a895529a5f49b92b15620531016af2b6829c8a8d712a3c92b0ca3142085513ac489112509f1e44a828c4d0fe26e538bb244b08b0af231c5586909f0693dc5d95e0f28584dc4d47c2ac4184a684126a98ab11e31c249414542dc5d89531423c47cab1ca2dc638eb26e286bc8bc976122d089549c54c5388591e4dcd70235151a4518b314e1e447986ac8554a093b1768a979052104a78a114e16e2c99a0afafa36ca986da9e2c2499692362044e8a727642c8f8d211e4dc25d4114e46ca6849aa666834862d3324ca88a89023343348d18a2dceb11b6842089102ac9fa6e54d1529e24c978ae9d65d40eacea82093a6e8aaf25a4a68caaa20f63cccd18a19a85849a3e19a504b76241761272ac5d1333146d86d12a29c555152bc3148a90227635d530db126204730af23c674188aa1760282e83118a454410d724a62cb09072ce54ca793b0af454408a721647c690b711e4dc6d8693344cca98558934dc9f95109a26e9d893a9e13b2bc9396121647c9f8aa906204732342a65448394327e558b729e081195610bb1569b8408ae13f2ac3d9031162549985f0ce584378e60ce1562bcf723c628d73ac0eb174b095633432855aba4943983118a254915640755749289d1a4b082a8cd03a90b6a466922274468c50cd47d891416f462599091179504498c5082544668552fa5759516e509122820c6a86578772e21d6aa94f0449c32acaf2a65d88f09f3dcb889329e24eaa85914e4ed330bb0f718a1680a0545545d8d2ac81293a14e2ed150820815cd311a94ac093254ac8b311e5545395e284284bb0691b418a508ba2056d08aa4e798998f319620c4549596f1fc448a31b62dc478a733423c8d8b71564ac9f94b14e8f8a792b1b62dc538c542ca9)))
(br 148
(br 117
(k 7 26 0x5f446d2b27e27e4945fc5b16e4bc6058f12a28463d6312531c57d7929e1169baba17d50c9f93d2a24bcb69452624ec6394f26e41d6f0a71262dc3f9331464dc4792f52c27c4ad3f2ccae9812822844594518e4949ea364ec9b86725e35ca79072964fc3a8a32623084cd4728250cca9312a24bcb797628693816e2652b09328a5797919628cad8388b911272895aa68d8b318e4c45d89f2a449559)
(br 107
(k 8 25 0x92850c8393e9f8499612b44186f1261ec6188f03a2dc578950626d82b29fa0e4ed5d04fa7e2345098112a104988ad4dc0a127d3f59ca7a2a1a927e274b28af95e8a9071322dca28db172604b48c328658d2b25e2964fd1b0c328e56449aa610254c938b742c5743f92b19624c8d87527e2365393115e30c519ca1372343792b15e15e5b8932ec12a1cc509b63144489f0a35cc30cf317229c5b89914b24a22495a6e2b2a195310612e9d89395e4bcef)
(br 97
(k 7 26 0x23eb296ea286712e54c24c732b22bca89410932ca9f895a861ca5f52f2c213f3957b1a74c4658b30932de56cac8ef4544ac57a9e12b2dcac895a2a6382544788d2ce3789596e32ca98ef0da39451a7627e4c45d93d0da3945751f2869389d93149420c569252ce53c729b625612ab18cb29e56507)
(k 9 37 0x26633a4dd3f0b34c4b19732c20e65150717d4ec2a459ace2dc1cc9899d26e7789d98e276929430ad4bc0c524c508ad093264468798de574605371330ec6cd53454639a125e41c9d84915629e5b889286958548778a59522e62b53f18e8f943085a8a9585dbaa0e62bcb789d31a234979692fa594a1ae228ab18568a926e2257913f2e2b085853f6b413e4aca1a7ec282053f2b22bc5d89598e9285cd251665fcbc9711262ec4ad3713b5b4ad832a8a3cc31444ac6ae85cd3f30a27e9b94716e23c978af2b62247795d276998b98b68b315e28427ca74fc11a9f8c62a4cb8a394b14e584af8af1434cd2b08d31c77a620f747ca593f1e651c4fca31123bc5793353c2ec42c998671469f8b72de2bc9294f12b58d072e45f45d8b895e71431e9f895a8a5494b24a1dc2bca1a761b4126a7945102ae85bcaf24aa98cb0af31c77841ca1a7e4ec3dc9bafe52c4cc498cb296a999913f58c4cc53a621565686d2ba494454ef176ac8ac8aca7e3cd1f028a49a5622a7795e18c368771024c44fd0b08f1de2651f0b929c6585798ed98a78ef18e2644fa8e348be8c709313250cd48549722752b46c0ba3987911e57cb995b09653c4fca7b166042057742c9588592614f42d6906c55942c55050cab42c5dac61761988596e51cb9282172ae83c8712c2204a39412d2124458412b4989510bc86547c47c550ad5fc988a7a8e4cca192f0b94ac3ba8a04f95a859472c22c22b2a59632824cca89451749888b4ec4ad1b0da1d44a88d27a728224255454ac9288f14222a5693d1ca50ca79b61592bc2245595b0fe9f947236274658b7040906638448ae95e32c5b87f2361de3386391f1cc3ccb31ee275a90b71d427e5795a16d2cd0b14b2eca182cc338c715e1fc4b8ab28e50c6151b14329ea288f2e42e47b11f5749893d332504e516336d27))))
(br 152
(k 9 30 0x4dccb9990ae59a7ecc97113f2e4b49b529e094619ad1162540811349b94d634e50c21a45481e4e50d2bc8a98ea15930c7b98e3351f1515844ccdb0752c6099634134a59728f899afa172b08a598e1b6a18eb14f2a4ab9454ac17631cb78a59868f94528e29cab93f2764dca79432b6584ef0204489a929e4dc4ca3ea587b9663bc549791561dea28af1d62e69f9574bc176bca4e28a4fca989313e36c72861a5655ca196125e204548af1ae9e8a095e998e61242b94f2b25449d94b21647ca387719628456aa60992bc8594713e2a48f14f152152958ad334b0854a6e2565585584ca569386198e1a912b13e6e5a71ee4c9410a9334a78ad15356411a54ae228a1d4558ae1529b96118e51d3f12b0ad2a48105643c91a36c2b86b27629caf26e134408550a9142568990ea1646903293211ab89222b24fcb89ae8a88a8a08932d64ec9e86d1ae4c94709f94e1b4a88d712a53c4794727658cbc8e518e4dd590af13e548928a92ec184b92d250c9592729a4bd03)
(k 9 30 0x22e36a2eb0a4a6443994f0921b435c9290b22472ab22161b56915917428c5d88f12640c5391715666844a5e2e2388349171d40eb664598db18e4fd252da514b194f0db49c9d8499ca5c4ad11712506935c858b32761b56916e4e8759631ae53ca10a2a4e4a85643aa2e36c568950a25ac5b8c72f2514b885d1ca27449d696240d2c789f12535ca38e530242ca2892ab22dc4aa0e24e574d693f0e241cb88e512a1d4c49690954bca88c728a2b4af26609e8d242d6916e2e2928952ca4cd2b01a4c7a2e31ceb3425ac818e512a5b46b8cd16e8d89392505798a6d4691564bc959452364cc4e87524423c4955930c2ba1a4d689d2f254c398ab12a448932662bc488c32365c5151790911470e627c939513ac99839a0e0e6a28a6a160d224ca991b16e2bc229451466b82c87a09135c9713d2668187582f9120c915664a793b0a29ee24c8b95127a42c3a88b95e244e50859155149992b25424c4e893a8a618958891862bc5087714e40cc48a3af23bca799a4c85b8b9a2a05d4547b8a72f214e9b99a0ad49d0b12b59ca18b191b56c334408732365cc3689513a42d951336044ad2f0db4f483883a761126244795318e27c4e89327a4ec9790753c28a23c4e9262044dcdb13e8b88a828aaaa2a57857a6e22e8594304b56c4dd4f20e1655913d28e45c9d92f10231c598a315e2365588bb1e0d2b588ba4e2241568b8f728e2b55911727c4accd08da8a5b9d60ab24e1d64089916e2f2a2a3653c9d9595b4a9))))
(br 92
(br 144
(br 148
(k 9 24 0x24c7110e2841887914f0448810722ec210821c55916315eae8a11265485096e1262dc3385797675895a362743dc9b8a998a2ec298418bb49c8591b16347c1ee2747596e9593f09b29e24eb192b1492ec4291b5b4c710b0f61849d88516e49c3889d23ebe815d4f4d42764bc3ac9309313553c958d24e95d2da27651851ab21363f8ab1591d61fcb791f23623ca707912629ca10c71764686396e185274b318a41cc30c715226a0d21cc3f89711a31d5908a4f85256723e4dcb08b33cc1ee329762721bc27c27c50ca91948f88f0f653c9c8971de31d591873cdaf15915261c810ac9710ce5497d26a18c41881166114628ab18e2749c83a18e176b18a90e446cc308395220e2bc5988125eb399709f0cc499a918e25c4e82e85790a5249f8c712e2757d0bb074564549e62782bcf329ccf29e25d3f3261ec4fd87302574478b72bc758ab18623c4195330e6ac39ade13ea58a1a4e12e49c6704f1262742c946097926519020af14668c7598f27e2aca195310630cb6ade10c174cf58c2dc274ef18424e4dca327e1e91b0af2a61bc53cc307327c4fca31351c428c7916e11214e5190215e49893a1672851828c9f0b72bc5d0d22843944f93a3f8b185589d0ab12663445102729532ec0e525cab19e30c3e8872ce58c3889d83d28c3f94f16e0a72045d9420ba4f84f8a314e33c8d8f2176348c518cd7)
(br 107
(k 6 19 0x17627ce51e613e498ab19e19e538859272c630c5584b94e55c7318a19c9f91b1611264fc439972e64ac9387f29e224cd1373bc758a195e40c5b8a3)
(br 97
(k 5 14 0x31c7d2ed2b15628c12252d4f274554a79351a424d792b23151f0a641c8189b)
(br 103
(k 8 31 0x9a18e204c526a5ac9f90b0922242de4cd6318e2bc5484d91a152bc99a19a31d1f09160453c69044a7e2bc9c9032244b91f1de1544780b49f0f2468a714a4fc428cd0c608514a44952176408b19669988fb2e13326e1cc929071de54c528812ae40c27c818812a64dcbb13965c8904a1356f13913e152194528ef2fe4dca18812164fcab91f2254f13f0bb19a9b9570bb3bc81ac2059caf27c9f83507a2443c83914a5498a13e20c9a98e09a18e9a936ac84f8c7156294488639761a4409b534214a6284f92e1365481522e82e976152408970deac8a50810e40ba23c9988327eac8972363192f1591a4229127b8a78a793624c4b93914a29c348f318412e234bb1e612219aa78710d21e44689a2a4204a78c214f42c978cd26c3dda14c431c564408cd3156d07b0ce0f64199325e2444ccb8a061249d)
(k 9 34 0xf22e813e29ab243b1a274134518a914f5e4478830e46e4418bb18481843819d3b2ac3f8a713a29e2dc5585d2043e89b1121bc730fe54c2aca994f29a2286307d2bc4e88313f31c389ee25ee885b94b5c447d6f16b5e427eb5a161de9993908127c4889991f16e2d69589f2722ece29260a7256558b715e5347790b13a31c106a790e29e4f93923e2458f026641c2696f2bc9f0b212c339570ca3ac7118e057a0661c8385327e4f82e8c61bc2c87796e12e598eb02e92e6389b0e61fc490bb0e44381062ec3992e16cf718e18c2c9031d62cc538930fe1e84d84f98e3ac3f89320409e2e86f0e25b41bc812ae31c2c8a192e47c59827c8920c1c8224f721c5385d9390de21d0707b9332049c8ca0ce4d82ecf70868589f86724ca904193629c4b84d1e46741748110427c91564c508712b27c29c4b89104098a4f8a311e214f704f98e8f84f8912d60e492ade4d427c8589d11e244174478a33dc308395cc1ee6645794b2364dcc509d42c478a71e628cb709f03c8913dcc516e2749b20e1ee2b25d9750f246c4e82e95e16e758ef12240c891264cda10229560930fec688f91246c810ab12f27657c9f87b21653c4889b4acc50b212f1745b94e372204b8a2e1e657979057ab219c9596d276584a78c524e6644d9630fe21cef047cab58c2c97915e4ccbb09b17653cc72066682b244a662a41090b163204b8885853d71274339352b25bc09a95a3e20420c9f09d2ecc70bb40c488ab2340fa6386296e23c428938c747c8586b09b1fc166628a650c27ca30d093a14ce516314654c759431844990313923e5585b8a10fe4bc92859ab20e440a661d6538549123cc1593664e5332ee5f45092b2965ac8b93513a534b88ab25e4c45b51f19c518e505d42c7988f90a46cbb29414f14f4dcc70bb47c0e483112bc8728f710ee49431e624c778a720604995e284a79de1848d8a94cc5583193a20469)))))
(br 148
(k 9 26 0x1592a49f98e52d1f2562568d8b1966394518af15624c92ae2236758e22169d885a4e1ca5d8858eb322104a28bb2c649c56ca1a36524ae85935c778991631ee28a2e28f98e18ea792f0a94cc29d3f0f725c27e67ac21367288f86623e938b196e19e2ec328891262b4558a72c259c5ba364943dd3b09311b2ecd70c71662ec778e521413660cf7112758494c713653c3287f12629c7788928c81099a6a1026b91b146838ac98727e06625c4d85f16ea78599d612e2ecb4ac203fac62cc1e93e29c498972663ad8105c4c727635c5d9023ac511121d64e86395e2b29c9271713bc3ad1b132628bd8c72ba18ca5847c8da6a24c2c89d96631452cef1c44c92720e618a493926a2cc30c2643c8af2be4fc4ac9d0732161896f0c22a54526e56c3dceb11b5842765c52b4942ed271814e4c70c987931a69cb898e2bca39392c2a79071ae28a7794218e3dc9b9612764bc31d3f3064ac778e50a996d3dc678ef1ca2ac5d8b18ca24c31d3f47c538a394f49c4fcaf0790c216e728ef132214c313f35d31)
(k 8 33 0x1ee4942cc24cb198e7b8b71669589d14a1173146920630c6b89dab65097913b5bc2844ec66a4a40c498c31ae28863a9e276998cf14f2aa388b0ab214931cb0a8a302494a6871152564a794926633d370629429789da8e1810a1684c50e2394c485105956c5b947266565270cf155315910b324a1bc308ef1524880cf2a433af265c409a12568f92512b1060c29f8a2b4225653d492ae4e4c715e1764ac9f028cc724a5658d0c7684a68af2662cc7ba4e26633d030638c27781ed2b0432b4ca94f28e728b992b1362ac759392ae2cc5793f1ca49c47cab93924e26cbb4bc31c9592517650c9386725e114498c98ad16e728b32761ca2eca7206618679ae9887b93724a594ad9472b249c4c93322411f31c7785514e40c728d736a30c4c4cf27e309590a7a620f247ca7a4e51c47ccf131524538e5112bc8af13a45c99a6a276514a79912de4bc3095b1ca8391b)))
(br 68
(k 8 30 0x1a1315411b632c2c6545290af1422042a52b106544858d73343344108f1025388f88314e42c8aab21391373cca913e35ccb0b71968d82044791b2a242cb7196b09530a90eb102668d72b221cbb02c855334408d20fa05535cb712626c7b95126621c4695919647cab00b2ca9ae20c548e52845d93a2540b22de579561366d86327c4185597615e3388f8c224c204711497541c44119d32c6682284fa925741e84112a2748d92b1445095235c5b84b8af0a22a82a8621d4c50c515618a548cd24449c758d711e3dca793b23e36c11b32ca911b334189611ae5b89995e19a488bc9892d256428246cac95358c9599931a4e492a660cea682ed5342c28448a3e35cc529427c4e88f102164558cb1e62eccf48456899)
(br 144
(br 84
(k 9 33 0x10b1064ac13329299a524dc9f35231cc526a1a44680b44d9532c6274a196727c5999e2ceb789994226a7b88f1154c426c54d2b1fc1fcdb14e5783d0b226e54c5592b0725d82a69989c9ee1dc4a8629664ac4289b14636c47a9e2626397d1022ac8591f1760be8ce22cbb184a51e6026d154c45399711e614838a533c6292208a04d897b065588631a3998a1ee4087bb2e29eb78958d21ee3088d09b18a43855a1628c2ac469660c73dc819431464dca48b32944fca7a662724882925592f13e14d2b47c26c3d94e4c479a7613e1594cd3920e33c798bb32c11f20c818a30a12ec9c98e22c998f704fa6e53c979430ce1ee4d88113a5a4d48d4a5620c4cc9b90b2f253caf8c723e4bcb68db62c4ccc687bb0a5e5390db09b564a78871432ec8f8814a46e49d91f2aa2ec555a9142b798a18e47c4f99616648a4e13a2ec9b92b25214a2ecc720e29c499152dc8d810e3f8439ee638298bb18e214a50af26c2bc9305d12b24c8196f13a0fc4194e1022de4a45d13a29cb5849a2a234429312cc20c8f1462aa14a20c49a721ee1dcbb0a511a2990732c31c9989b0965cc9f8a311e2ccab0f729e41c2ed2b27e50c5193314e24c9f09d2c64dc2993b0a74e44ccf716628c5792f2364acb7071244eb04192b31420c2c96e31c24c19c2ac8312612647937454af03f927454f30c711619d0b15318e18e418cb14f6ad1f16f16319c31495a3e2fa8594310b1735bca19b6256998438b20fe798a34fc164a704ad1f314b186131226d1b122236164558c733ccd)
(br 156
(k 7 21 0x17d17d60431c4fcc31815f42dcd72928a86b12927e1a4458b324c50c978d7196bc8a70c092b4a4a495d4ec3aca31f4752bc9b89f1260d26d93f05b8770fe639560fa2a94325e244539ee14f31c7594a26a3dc27d2922e4948394325e5d81eebe8cb54cb78b0a764949794d4c41eea79432ae53452a4e09d2dc5da661331de5d85918631c21446b1a2946d99a09f1b631c57541294948cd22a274c5)
(k 9 25 0x29449416e958258b78de618958f23cc40a2a13731d792fa02e976a995f2762627baa22954912b24c524a70b193b524958e513e2ec40a3e0a55250b07b8af0fa2949589d12224c598a7524db24e4cc14c14cb091f29e5444ea9222a3e93b0b321c21d271562c66199609326e29c4387b10246c4794f13ea48ab0790b22ac479272365b8db26a294579ae10615e26c5285289b1d647d2b0af30c2bcd713a08b124bb1b12a24bc6b86d1764cc294ab0526044cc63a82275a9122a48413146b8920b49393318a454a78c312620c0c296e6b8c352459042b3a52457aba043a922e87f13a02821481584799710254bb12e3dc6d09227c3f88b0ba05d2dc4f84f86189f2ec5752b116176498da1e46d98a176428a307b8ba3149385b9760b46180b4b71563a8579b65c44f98e1860da5d9aeb68798c2a924685ba6a1d64ec518b18790c563caf0c536c498b181c90636cb708b0ea2bc9a8970b7124d708116425c5794e14b4acb30b71ae29c2dcc51264d4454538930f2ca98607330cf315408241d8110a3cca188711a1ae2a92715623c14c9f23e53c35cc332c13b524c712e1bc579532663cca094314e2a650d8f0bb26a6b8db11f13a4ac638db30c35c9309f53c6907512b31c4589f04f98e8591f16624c5389a8971b624cc3171024368205712ec184690d732c47c4d4c2ac232cc89412924e8850af1e42484ac5d96e13e174d71372c26592704196e15d4f0db30c2ec5389d6544bca792629e58465ae229e2c22ecd74d42969aa7e12707b96e2a83110a58d5d50417613e3a96e0b446c8107535c9f8579b614e368a78d216e6188d9262156d0b318e3cb523ea5231e5e4b097d2a23124546286bafa2c8418d7282454a890224ccd)))
(k 7 20 0xef27e9396d13f3ac505150ab5c4284a091b0fa4f49d95e4e449cb8ab2628ad0c25149889584ed6f20cad90b2362362624dac622a7b8a98af5cc22a4d89895e3984d96628c26cbb09d28e46ca996307d4e44f8bb2b249ceb31c0ce6293b2368384689317646ccb065a3624ca79592764c46d90b0989d636c40927454b70f3292574559632b24d49c93710b10b2ec6294715a5749c9932ce4d838a0e4bc8d99e1762851f))))))))
(br 148
(br 64
(br 132
(br 114
(br 92
(k 8 19 0x891564945b8c311b24c1ae53c9989b9de519d653c8d97b1ea17499a5e1e49385aa3e2a65852160c0da21c90b06638448b518e30c7b167146858224a328a214b78f512e4cc758bb10d4844d94e02a86d28c8924e1844b86b27e54c5a8b71832ec2ec930a72ca1b460cb527649ca198617685a9605488253c498c7b021aeb39270be48d7d0f24ec1fc174bb25e48ca8a4a47c8588916f48465093060d7d246214d090e4cc53c9f9262ace294623c4f80d64f8c32a649c418872dec18a60bb5bc9b14f4bcd9)
(k 9 35 0x16527a26c1ec8913d1121543a8c31365d86196e50432844ab259ca58a707f1142f95126629cb50a305396a439450d2809464493a0543088314e0d44b9560ab2ac3f93f266908935f48693d1542685a8b2a02494a282d2423e815643a025447509f9562082ac9d1ec53d410ab27e2de5a8d615628c9f1010892869e9672b223c5198e14b1262ac938975f4b88ca2ce47c9398627a5b99627a9783b8c713d29c4589f1461b43287d16e26c992ba0cb4f4b2871136428b188f1264fc458ac88949c8d89909907624c61b02186a58850a598631c4f8831814f41682b8d24cc4c8d617613d2f032a021b42284d10a5186392716a5bc21cbb1671ac30ca715d10a5bc9389d16ad68b70f652c11d2f654494f50a327a52c9b2b408732c57d0113e5a890a6626c4c8830da0e62ecc308225c0a32accb1de51c4d87f16e0a32643887b12e1cd2f0bb24c2d44c92f21c32cad09916a50ca392121a26cb08cb30c9d35c13a1cc458b296a26c4b8994041e86d0aa214328195011d4585a109d1641d5210b5114988f209f9216bd0114e0cb29d3d05599614c3486b60c2dc7b0fa6049895124a0fa638ba196264988b713e24ca584c86396e1cc498ab27404f224b528c4184b94e27a3d4a78279270e652c6b9712625aa7e26c2dc6f11e1469784fc938b52745b9862664295d36c174478830fa05f2ac2761cc890961123e86906a23cdb16e4c442c7110614e5185b882658b296132a3d44d10a1ae2249d0412621f52f0b711216e9e88513a1464f97616e1265387308a264988db1063c89b0afa5e46c9b84121c2dc658872b4a905683c95230cd70ba5641f43999911619c4b93f28c9092518e468264b084d022434c31a926c4985915920c1888f0fa1c4469230ba53c4f8bb3642642dcc70b395a5649b93121a2025a9510c31766c8f56544488d1961d495))
(br 122
(k 8 26 0x224659521743587514249c4b899ace15a5183d8ab4f42b4b70ab2549784e820ca931c2b86b1ee4f428c7f12a24d2109f29c31ccf0a113e5a94b0539522b4b31650c72869094516e71448427aa624c9f820cc7216b684b8ca12e558a70c72cc9794b2e42b4c309f1ee4cc498a70c759c6189710a4bc9394b51c0a3284309432b216e284a913e25c9f8870a730d210cb5c42dc8b0b6a424a8cf2ca494a288d09f2b4d7067a7e27c990b70830a3284ad82ea8e0fe5598e2d4a5933044ace24e5b9472a65c49f9ae1ae3582844e93f31ca586510a25c5a9ee24c16a9988329c29624cd730c274274b71d431c5a8150a330c228cb2b25c4950c324e284990cb2ccdb)
(br 146
(k 8 31 0x16a28cc72365bca284b1262d45586913e41c27c650db02413d3f0973bc28d3d0e66089b13d2744dca70c116a5687594216a678b38638cf27cb91231b28685099609e16f31c4fd7b1d621aa58b795a46d471713bc4387330c26c568850e61ec538eb2664bc6d82749f5c46393d0c25983bca29312a27146095909d4bc4f2fe2c2b895d1362e44590d2960c34bcbf8ef18227a4fb061b25381890d0ba21c5a8891944ccb308689e29c609ee5d832c8d89f2745d86119e25c7584984e97627a9f9821614fc29cc12d43bc6d8a731e26c208870f2275710db5743046189d3645c46ca1a1de2d4ad10d2e4d7)
(br 90
(k 9 29 0x9f0399322de9e8b7ab210e4b85d9ee49cc70bb1233dd8b07b98e07f31c992a432d331ae30a2655924e5bcdb9632e630c97ada2e44498b0c1704305b11420cf27d511655842ca8096126654833ca935c544afa8e202988ac880abe4bcb091b09f35ca3a7a9f81327b8af95a2da998d718552d3f25e4c48082b392be8b88cf0cb2ec4fc9e9510ce53c5693127649c2ec751ee63835a8e28c25c7b0ca22c538d715c4dc3b9a914f17d236b094b137404cb89dae627e4488dbaa1aea88a5b52af85858f30a50cb19812369e84fb6a1615f5951594b45a49f8d089ea0271444aa61014f4d489352c1d54f05d5642ec9f94f5444046b8cf27a1758b04ea0222c25ccf1265445195f1822285d9015c42b29d99b2a25b49f8d75f4571612e20a78a66b8a71261949695107d1421cca88d725a2accb19e2e46a49693f2a217680963174544751376542e2a79a114257c405592a23b880a5e1768dada27ebea66908196a78998bb27c4fcd7112285211211d435d951615f45a52f0be97630c45895544ad890aa64ec0cf63ca19a135d3d13d5945694741c1f42763993e2664bc5853f24e4844a84ba161ac60cab2da27c146066b68733041eca107f22c5589396e2641cc9f2749889993f29cd710721c14cc70509ae1ae978950ca1dc6385f30c1824f8f715224c539714b4db1610508ee0a832abe4c44a8791310b4255590cf176158509310ca4c858d6d14e7544a8eb41ca881dcc305733ca78be9a941c405711322fa98b6a1862ec449071325c43c8a72be19429d511d42b2b6b8a2da57c1eccf0310545cc2b29e19e4c86517d41ca888a107654a3a5a0b91462cd3731214b2dc59a5e5849182b97627e6190728619e9db0a19e4ec919431764f8a3953286544b893b1ee58c4f9b614b0cf5649fa0250c6d95132d0d)
(br 86
(k 7 29 0xbb1fc148590d211e228610ce53c448c10f75144044b11a12a518808996d412a2ec358a130c3505a1eebe8790bb1d4c70c72a41a4cb080859c5d92a23c5988a6382d19e2843687929628c5482cccf2141ee638cb24e4bca5afa1d4618a721c3285497235c1451326388a0b45394b1264cc3c88d16628c3a8c10ca2dc678b927c28233c6395113a50c9ea8a0d4ca82e545182228750d72245088517f584ef)
(br 162
(k 8 23 0x1963062a69e8a99ee1425d85b8b91412ec80ace638398bb0c253c4f89e8bb0d931c5c8c10f62296641c4bb822e4a08bb13a2a6808b38c16143dc4fd6725e4f431d0128250831d6764cac8aa08098e32c9d19e234b28a09b2564614c16645054b08d0d41b431c9520e4f4684d91a127a6092f2b2ae86087b8a31826383b8b927c3dc478772a64bca588b19629c5b8951e41e44a9325645b4d920eb8825cac94b3045d8ca0a1ace4393f27a52c1155925e2dc508c12a42cc4fca91422e4a390a1522e4ac9ae19531c31c618ca96e28ca593a2cc3e8989821ee254638ba5944fca78b72ba3dc4590a1ae328329072ce53c4d88b2e229c508b7166214609526d83294110e2dc174c10a7ae250cd089b0ba29e988b72a25c86091a2145c4c292a28e5089d9661425c49d09d4f4ef)
(k 9 31 0x558ef18e26c5b8ba5848695d16650865afa30cb884a861a0252ca889f0ee2ec6b9072c25f46582ec1501e8ea63aba17431c908b35b420cd92fe27c174d713d13731cbb0d7286674b4931302658364772342022ec5343458d5110d1512c69089d41c3646253d13e5fca19072da2daa8b0a4a84fac25f44d942ca85d85d8ba5482e8bb33c4484484f5b72fe1760be4fb1636c29c6d9ae1ae27d3313d20c36c5c47141cc2846912ca9820a912a23caca025c4a388314635c32c890cb31c6185d8513043687d0bb1122e90d2fa1075b47503f234164d91143646081ae4a9b22da4b4c16542850d11625c4e8a92fa33c80932176186608ca1762745981533a614ae854cbb166548cf1861766c8639321961465d85916e30c639a913ad8835c5d8b3584dc9690b26a46389d2ba30c451610a12c26b97f08a2648f88933a6155111a19e32c9795d1b6134368c316e31c4688f93ab886d8b36043ac448634a90ea574a984528224c5d8b714e42cb684f4778932245bb5227411b24e3bc891b21d4652162745d8c18a70ca518b75842c23282a6b80fa6b84d0ca2ec751deb886d852176598c73046040a935d3d1763dcc116627eb68290821642a571065364a88b893a285630db0bb58416e2c26d8ea58c5995909214e549820db5847b93d14ed48290b20cb5b4b09421766395d0cf176ce8498ef364350538d92ec850a318e47c979271233acc2842a7e22c548bb0ca27e6b8a993f2ce4b4b894b2642ec450b333c4695940420c32d010cb2a4328a19230a94bcbb0852344484bca13644044f93213ab884e8b712f2a4d70939521526585935230c6c9512e21a8b188d1765644543565028c498eb1855f4608b38be41cd72462dd6509f574b18f710613e598a58f716e4bc98aa6434908551651510652a2518a71664dc279de48cae867a421f44f93105914e8688d2ec4859528e31cb9)))))))
(br 92
(br 131
(k 8 23 0x35ca3085982434509251869f8214a318a494329452ec21a758f60d724a518ad13e3d4628c112ec1835d3f54c15a9f9631632ec58d6745c12e35c438a145c9f90d4bc0f261a6a1864bcb18eb0eb45d2b05146ba163d4428b518a51c9592f2a5330a908f35d1b0b3a561e44b91b16e2849d8610aa214b79330c54fce912d1332d49b95312d16a10e6b88f11ab18b89434d453c550f212ec38678c346c35cacafe09335d3f14f20c5bb1e5ec8586f2464bc9989f23e4dc9f8bb9562dc419591d229ca3049873156628d730458c9fa5615218a4b8c30c12ec5188f1362a24f8a12fa20cb188d3ac156ac8eb25a61c3c8b723628c58cc32a64fc850c33d521)
(br 133
(k 9 29 0x58cbb29eac87915a14c398a796d49c3653f11e4d4871820ab2ec6508729c3d8638bb2a2958ac8971262dc5b0bb24e31c4f0611ac13614c9389321c5b8ab1823f86c8a74cc49c4690d22e4d4a88bb2566b8628d90d92ec6b8c709b1ac3984b8b714e2cc798f6a58394bb2fe5bc20d6309f16c2ec730315612a2d7a7e23c2ac7f2662dc3d93108330421ca704990d1e420d3335c26c6b0bb4ac26cbf8b310e4ac5d98e2e83c8d91821fc2c8ad022a925d860831d3713663c31d6729ec184c863a962ac498f626e53c5da6629ebd9ca1eab684c94e0c12ecb309f29e58cd292715252c27c6393129e2245494b1ca9da7e0ad1ec32a6a2da869461062b22cc4d8d915931c7906b8f62cc6393f52c50cbb14e67855813e24c5ba92714b898216316e1e49dada6b8a9314518ac93f29e35c50d4b2fe29e9385994629286821976112638ac8399ae2ec32889314b51c567412e05f57c4b93f32e5bcd4ab22157d24e2dca895310d4ec8f94f1360ba1ecb795f16a629ca2342a49f8d71c52ec638a34d428c35c638870662dcbb98b2d265cd493b10a434bf96733a1f4c294f25672b1a0ba4d52d484256598b710629c4284f8b32ec27c909461b22c8ad13f33ce90729824fc2f8b328612c7a85915a1bca78539762564d848c60c5311e26ce52562d49892728a3d49f02993e2ce4fc90a564eca296f2be1bc4784f31c53c938f51662564189594e2142c8ad2dc2ac14e4498210a6395f29e4349f94604f9ca264c10832ac5691710e29c4989b1461829f84f9662fe4fc4f8bb4ac5252125a3284f94314b4945d9213a4194564bb29e4ec1c88ba4a13e2c89b8ab13c53d4509097627c830833d45688f33cf7)
(br 141
(k 9 24 0x608a30a30a347c1fc4d51f2ec584d915f3144498e0ce5b4cf2de18e23ceb1454bc12eb39e61b217663a4e09e514b68b9a562dc5686518a6b84994710a314c88892c22b4a8898a964d4929234fc25e6b814e95a5ea298f07f08717635da131e25c6096f296b382ed8f49c1ae4392f171264b288d60c0e69792619e20cc792b3dc4bceb16748d170c310621c4c8a49463cc978ab14e24cf507bab64ac8fb422dc919352ca0f27aa8a49cb792f1450f53dc3d52f2c6a38ada6612610e9a8b718a35c9792331e5bc93b222ba25ea99354c424aa38f75842b48f97311f1eaa287a8d749424c53a6226c182b293524a5752b2de2e231e98a5e262b0a96053a6a92849a5e63c639234fc4fc7a94b14b24c29cf750ce5047c310fe2ca468991453dc678c524a638c13a44bc1c4ab0f21d24398f1122642ad2719e29c514f324628ca88b709b59c304ad12f04490eb38b3b764c463d6d07316c1e47b18f6945b9ae778ae85b85d8a9112304ca9ae30cc52e2055a566b96a186c688d0eb31e9a8638c320c96895a3e2c679830d2b3d430c6b93f39521)
(br 134
(k 8 25 0x1830a1262978eb0bb0aeb06448a132e2cc468799862dc4fc4489325c314854840ba5dace0933147913f36439425e5d912a586b835cbb60c3c96d16d4fc2eceb26a12e242938f328e35e5a44c8735c456d630bb54425d3f12109e7598aa7844a962dca889e5ecae9871d62de58d3b25a29e6184990a5b49192727e2ce4bc919270c65ec5993f13e5a93528c2a22ed4f26a4944499e2964843c96326a2dc6293f25e33c4c8f326c25c4c82796a0d72d54f2ce26c598a91273642d46b0c328c1ac27ca3224678f60a62242ad833dc5bc5184da7e33c2762ec2a9466b83793f176b185d83a1e62ed7713b65cb693109b3ac7b94e12e4bc9d8a8a7e51c4bd5d0b4a42c8875b064c4b292526a08725e1fc4683326a4944d9862241fc6b0c314f4bcbb12f1e425c5d8eb35d4b1631ae4bc9f8b759c314989522a26049d9b23dd2b)
(k 9 23 0xa29ee21cc38ad1321ec4b83286392b3dc2d52127e13f21c7b94e2c63d96d043ac6b3afa024d4529ebe9611ae3cc3d889174c10a28f70d921ca7afa104429654bc48c628f226a2eca59831952fa6296528a27e5a83d9361d69583893f2425949a8d61e61d6958d74bcb386385d8ab14e428a796a7b9420a59ee508ad1562245383099e1e4b38a924e7a8b38628c313f3cc8708735cd48be8ad30421c319671d65943dac62fa3cd2109f1e49aab216313e194ac97d36427cf71822b4e914b4b47289093712152ca192f13712714b3947ba8629e958a5a6a438831562d4619271ee29e979352465d830ce52c6296978f72467586385d0e9594194f70e64847a9355257d0e954c21c6b85525e1eeb88c29ca3026084dab22da568429eaa289a8631e49683f8439762b249ca28ad256594c10d617635cb19d60bb484c70c72567485a94910a7b8598c710e3c84f9ea25647c498a71769a8a789092f13c1ecc711f5143ad2b2b625eb784f8f22b6938958fe3dc1e47ba8672b261421424f86f1323269388f10e182394f70f719c748fa25e3cca78f51861863f8d7132182a187b59c3312f1ea3dcb48ab2e259ca188719e30c18152cb09ca27c418ad10a1fca48338c135e1c4599492ecbf9711eeac853a7e1362929597115a30c3c8f51d615a52cc727e0f22b4c151415aa593f35c5fce94942144b87f2fe3a43c8c12be1ec4ba563644482989727cc708f1ac4acab09388627cc514b16a5b47a95909e5ec9092d18a1cc3f93f1d64983149f25e1644d94e0c74ac4b98618a1e47a94f1363ac21c538c50fe31cc31b259c1944d9ee1265485386c9ee4f8a1956286939ca0791066392f10a1fc5a99e0c1564938c326e54ca796718a1acb19e61d62ac9792735c5f)))))
(br 117
(br 128
(k 8 34 0xc9aca5a89913a3142a94712a36abe92d30a1a410a2ec328a707b31ca3a9627c558f7196a2897b2a29e30ca30b515651462a7e16a9a895ada5d8c50da1749b9893aa57ce29b534a0bb4d4af9525a438ab4aa652cc6854aba13ac285ba9232a2252d07b1a41a4951955f41f48d0a798a50ca49420c52544e9351d431465031dc52962094f176584d288f36a28c4f89311a2844a99519642850822ca11860b42289d166629bd2fa4d4550af8fa4b42a9ca9085d89093a29c31dbd352234618a796e2847289912a2d4519652824c4a3a463224b4be88d26a27c3f88b17661452c9d2ca2a4ca8ab0bb35c52c790d72dc6544aa422622084a8d2276194f704c94630d6d0548b703227420885484348953150d0a5a6a2d2154951525b4729490321053d07923e50c979331372dc12e8691f2d21dc5cc9504a96aa78869366284bcb530c50c5a88fb3acc89f09798a4c89191223559)
(br 96
(k 9 26 0x4c4959ee22c3b83d2ee20c54c8f14747ca48b1a7a2ba908614a1838a7a56ce50a32423f8c323e106a4ade27a3953f1810b73dcc70909ca1567b8e615628d27047a7a6b84f4e51ae22493a5e5f4448b51ca4b446ab25941692b17d2b2a288b0ea1f4a08af8bb1122d47288f1ae2ad2f24a12f5653d0538c311a2cc791562245d89d2c6504959810fab084e8b308f1f4449610a42a44dd3d25e274928d233a2cc1c87b28246c54872ac22ac5652f24a388be89527a5246288b0ab1a45495d0ea13a3ea4213d35c5649e9371327292b17646c5586b85d9129782a45b5144dc5512f1c45656315d161564bea420aa1c49e87b09223c8d8538be14c4692f0ea4a84a8ab17612630ccb60430c049211f44f1a92c2524c096529e292292a7afa54c53c5154927a5f4c99255645ccac9232a63985da5624a4acca93d11a274a994f152348928ea0be1243a95d24a6844492112a3e9ee8b8ca84f5175143a84789e93e1aca9aca1126288ba4a2645bc4ad2f2d4558449462562664f9214fc254558a3302308a48c52a507)
(k 8 24 0x24cc304f22a30c3791f2a23dc1697648c1865d90612b30c7903d1763f829e9587330c9705b8ea26c4791f1062acc711625624cb301e8f530c9988a8ea4282a8bb05a5c441d9508b4348a827aba12b176b68ea2da4198a1764f88391731a5c4b185523620c6189f32d1f0fe48ca393311250c3d88d1212b24cc4594725e3dc4990610e3147b95626c4f44195b2961fca70c722e4bcbb11e236658a305d98a12c4787f43418e418ab0f44fc1e4cb17623c3151b1ee4bc249232624ec32d0d146234e509d07b3dc4388f156194458e514e50c9989321a28c5a93e11a2ac43a0e12141c46c999ca52c598a325e4ac8a96e08b06546c1a87908b2e216c5582145413e23d1524cb708a2d42dd0d1333941e49d27e45c43841cab0de45c86855ae2274a588ba5e1fc45ce503f26c53943072956584539213021fd1b0b8a426598a24e57c28ce50e54bcbb35ca9)))
(br 122
(k 8 29 0xb898e53c6b94331a22a31d6d14618e9a895a3614ec588da7a1e64f51f26618627eb189f2568386188511645cdb0870c725626c3e8b5224224e50891963f88b0db24628c0a320d632964bc3f92b46cb715345420c458b71ca4e8c18cb1123949e9732864ccac92f24647d4708a88b8da42c3398e18e3e8790c7274919331ca22c5a93e0f279827c3f91f11e28c5948931c31c6911a1845a83196e22c9795a16aa491b224729352a650c9594711a27c49d0b0f24cc3989b12e28e5584fa2e4fc9788735c2364ac9796e20c9689b0f227c4387312e3dc9f93323e48c2dd0b22e5387b9331332d42b51b0e64f4518792464bc4d88714247c9091524c28c4f4b528e1e44192b25e21d0707b90621c498f3256599521464c8cf)
(br 107
(br 108
(k 8 21 0x9512625e3bca311e2c228c2e94f20e49cc10a9234236389630fe4fc459370f221ca10e51824b85193611b2ec7791527e558549350ba1e44a8a733c24c2c241c7314651caf93f1366194f15249c9d08a9461dc4fd672a6146a5943256494d486922e4f49f0a30a34fc2756319e1a44f85d95649d0d13d2ac9787f13d29c25e5097630ca3a3614e2ed2529e27cac82e85d91624c3794b0b61765387f04730c2ed4f09327d1708712f2ac6193712f4ac3795f0ab494a789313e5647312e0bb1364389f0e649c9991b0b230c3cc3d91b2ac194a70d64ad150ab17629c97a1a09729c4f9821822644e8f26284b8bb12a274608a124e1e50b)
(br 128
(k 9 26 0x52cbb14217627ca91562d410e1bc6797649c7d0875b41f49ea7e1272ac4988f132093274c30f22d4538cf27e97832c8b36c6bd351a43e87514b30c498db16e286d089ab32296ce853cb0a6ac4829634ae2c298d18a16353c2d5ab26e2a4a98caa7aae9492d21351a57d0c50a11740c44585097628cae85a7540b59d04985a2297d05b86b2665a8cf1261f41a97d176a483e8c528625c25c5198629c750a90f64d83e8ca05a2d451832508c510654c6d94312e4fc1e85b9961cc498cf0b730c5389b0ca2a8a4a7a1a56d01a49d2ecae85508928c9f8cf0892d462865255210a595d09fa6a518950e55f49e8b4aca1352dc5394b02a594b48cf18a1683f8a32ca57c3993e5a89b16d26a4b9450b526446ab24c4186a48c293a58c16a4a9413944f88d0b524e5485aa6a24e9f84bcaf96a4d4cf0c3264575651471761562a45da4e0795cc9715924e9d853a966289092f0c32764d4798935cca09532dd0d04e93529e9995d099a422665b96a12a284279762864389095212a2ecb0a7a0b72a4db13107327c4d95914229c3f83f0a93cc53cb50f623d4b0bb08b1765b4b50c5484418cb33d0b)
(br 96
(br 133
(k 7 25 0x12736c5fca182244b8a65494527a41c3d8f327c3f9310f217d27c9511a0d24987d0db20c2348f09993e116418f308616c4689d152254b78448fe1ec4992b2dc4cc9724a514b495d0fa694c585313e2748393d106544db24258c3589511a6585848b2565684cc499172ee56d9f13220c9898f2be25ca704f06f2dcbb)
(k 9 32 0x14923649c2ec8d8a71462d428cb729e27d8f0b722e1488d8aa04f3145f49524a4ec5493a126274629252ce0a49e94716e565450b08c546c498891764ec5b0bb14b0f24588f0fa6043cc954dc18620d172ca1e45f5590a71a41a53d58c46ca28e21526d8032aca2e2ec27c691521263ea420a72645b92128e32c264b524e2a4388ad5b413361c27ab25040f4ce9411546148313a1b6349b514f24e0bfac69097152c799472b624cb8a9eac95114f5746153704eb2659d810c2b02484550775b413eac9651772dd330951d423c3f89316a042448a71766048b93f1214cd730b68775cc4494b26e59d8903cada38ac0b3a30a8da9229e594c2b7626630a9db2e0fa266ac88b8ba4fc9087519456848463d6d524a88972fa5c49d9472ca7046d93f23659d2b12729e0db65424d3f23632ac69171f4358dc8f22424dc29c652e2544ad811e9993f4854f0ee0ea9391b5b40f4628a71125f43e8d20a5a92909a537249cb982d8d636c53d47117176b186dab613ec7ab2053d33484a38795b44853f4ac0db5642d2b4594564a36056107d0a3585250c9ada544a09472fe0d2ce9810d649c8b9370694ac4a87d19d1545d91b11a2ee45d251c45245cca316e194cb95b29e2b4ce82924a59c175bb14e2754545428c13e4bca30fa4f4a992b0b508924d3f484348c513209e27cb73022b418ab08613021b42e83d15a274978890fa4f4a911518a5d8b38ad51427c99a4a28e1fca18454a30731fca98830a315c20c519269f94515a13a928b736c2b24f8c345c2dc2a52125623d1b41c14936c39ac653c498b097d30261cbb97f1062dca2963306574a7b763bcc784a8ad4dc2c69993f4ac4dcbb02d9634cca794934a63cbfab20754fc9998130665cc79492e6938c789546c2d52f1ca4f531))
(br 84
(br 98
(k 8 25 0x13645c1ded392e27e658bf8cb1369384f27ea494f2b659c9b96f132274939172c626c4183f64c25d4311712e43821c959167992f097266654c089b27a21c2668a96d1364f4b7a42838a38b699e2c69e8a12ce5f425d2f087302a2a361de46ca183f2960c44e8b513620c438a129e156978a71961bcbb19303899341c9d8830533cd152861e641d330cb17d1c4126998ce858991335944cc1f54b2ec36d3d0338d23c92f04fc7122c19d4b08757405a298fe2b24c8b6a8a296b393d15d32c1364383161c6556f2ca08a1fc7925e0934fcdb45d7109089b1121e4538f330220c6849d16a51c8b2fa064368bb25e8686d83f8971764cca5ab25144cc7d1171c49d8bf90e3028d84f5810fad08208d210e5149ea8226653c21d175c41fc4fd1b65432c2e8f206721d0d0714bce5)
(k 9 27 0x2751b11b14e5189310b1fcb712e21616a908791ca28c4e9414cc0b746cb565413d2d51b5b446c53a7e08699e28cb54c44cc2424496a42d070770a31634cc58d070b60429b899a1626230823c41ac6b7893011d211124593a29611a5942e8ef1636541959d4cc3089d1e428d1b2dc4b855a7e11643a2a14e4ac4e89315620c194db20e5649e92f1ca0fa85a8a0fe16a6d82e9411069093525e4f48d8e521a93823d311143bc7292b26a4fc8d84b0d221c4d8932b446d170871672968a8144871149396f26603e8674549eac654c4988928646d2101ea42634568ca0ab0668d94614658c6788d2de8684588708717c558cf2d40de3bc27a424e85146516a484a795921a9785195316f46ca28932862868588301fa2e51c9b93121a14ca18ab11ab184da4e146999ca22a5041fc4e8cf2b6564a190e2369e88d9464bc5144e92f5bc5689ea6a839761169096a4c43e8a1072134308831211fc539452ca3944f89311a27441c999b62363c88d833a6657ca788b2dc45d4b05b8f2868224ab28c46c458a32b445c8583fa363948688307f28c3789d2eccb))
(k 7 24 0xc78ef2662ac47a2a2be15331eb1a9e3bc9782d2ec30d3f0b71468b9de8a89b0de224b79764f46558505a4bc9f8cb0c31764bc378ab41c2dd0b1350c316e8a8db49c9d09fa6a8d85b8f226a4542a8691fc4548b0c30c32fe8a92e2c632c8d98111e4cc3f82796e29ca590b0b749c30d170c34542dc5192f0fe22c2e97627cb501687518624cd689d23626c55827b2a2dd6d30232aae91505d104c5)))))
(br 97
(br 116
(k 8 30 0x25a2842b4a7a6a1f455873062604968452b221446a3e2368a98e0d62554908d98e9f8b18856949285d857c674042aa4208a21cef0c71de47c958a730428647c9793510a908b1a3621cbf88d2a64fc5694711b4ad070ad07541c3f89336c09526a6f49391510e349590ea59cad24a28517028d6331c21c9514e6c89e89b27e24c8b8870b61cc9087f19e0ce8085da0e02a4288d1c412a24cbb2b251c338db1de6288a8c11b216c5588d12a29c498c52cc202254928850ea364c70ab1f446ca320e4c88f8d91764fc838928e645c8d88d18a51c97)
(br 108
(k 7 23 0x1ca5da8a1bcbb0fe19c47ac64ecac92709908546c9e9472ac8a84389928ea588392e4fc2d9350b192a6388d0ac9632a651c9db4a48ca792727e4f42d87118e6084ac9e93528e16d1b09525c9f85598e18e3592327653c9d16118228445c9d27653c3385b24e31c790b38b3a9657d1b28e49cb694f2b24fc9d863a46135284bb25e41ca309596345c4b9660b0a7e72850ac61cca78c192f49c4fd2b1062cc52c3f92f2ed0d)
(br 141
(k 7 26 0x5152f0ad0b62647922a2145a89893f28a2b42c89913641c8a94928c60afaa293d19651c9194e20c4d8ab15a1c4428b513124c394bb0d24a8614caac6514a391710a5945689922ab68cf18a0490524a8a127e584569470f226c728992744fc4ea4e12a4844c96524626c568a317633cc718510443935)
(k 9 30 0x9f8524c125e5d9931b64ecb7a9e4fc79a425642be9092f49c4785b0fe21a919251ca09796f2fe1c497304418ab0a74fc358850a72425d89b10e14f02f2ec3f9821e69393f0f23949d45c13a6da8e33c05552c5396724657c77a566288b87f24e22a4e95a12a29c9185b12b4c4728b737612e5993225611722aa794521a6dcc39352fe4aca397633c4788741c4ac17cbb2c22ac47816e5d94226c558af94e1069f88f12b1fd2115f4f429c9907f1e42ece510e33d6313f0908ad2465d89d1ca61c598990c14fc2086b10e5b51709094b27a5dac64c493a3e2c62b49283bc6da4e41c9d93f09d2b47988714f265151074d43bca7a1a22a41c590c147c729460ee48c20c2acc14ac9a94524e26cb393d2b20ea5696317611e8f9251ca33cc70c7062a9293895a8613a499a129616e9e8e2882051a9e154b71266849e94b61425a3e97d254468be9ca2766a47296d1a41fc5da6a24e31c518931763941fd3514e26d5913113b312b19211452925d8ae9651915154b13b15d52c790d0ace28a3154b0a32eca992d14f48415aa5a7614f4853514b2cd9312d15a32d9d0ae98e484484bea924d52706395a16a4a8c50ca53c4b92156452c4aca7a8a5652f47c1dc47ca788331c484bb0c72c64c4a0b2629e9385998a2debd89948c6d825a6ac199591ca1ad271564acb512a26c5386d11a1274bc9d12117c378cf09d1fc11a3389093a1bc49d2d0fe33cbb0ae8fa0fa4eb620672d449c9d0d236c3f8622560ce2ed2758c53c2d47708226c3288d24e4d4b289528c4c8968a595f4d44a89b1322342d4e530a594614344ac0ea5689b1b627413ca10ad28a2848f2422ac53c9731c13a5a8e610e15a978570b50472ac7f0ee0ee4b82a8a118e10c8f49c31cb1847a4e36cb314529c47c61c6284928a4852f14f58c538568fe14f274b184e90e1fc53ace33cbb45d01))))
(k 9 34 0x428972361e44e87f24613a808075170ca1694050d2424f4bb0bb1664582d9122c64c850cbb3a42a4db0d91d4c508b2025098d11e2b41568089f1432ec6d8ad11618c14d1f23622e748bf89f42c8a8c98a1a0258d230c52cc2a48f31c404558a909d2ec7788595a22c9d8991b64bc3f90d28c2c21fc4a92f17650c988ad0bb53c9e88f0aa8085d9122c650c629421528a8a189e2426d8651465a85d87bb2647ca091b2964f422c990c519c9792126236c479ca08f95620c3a8570d61e43f92f0ca4f44a89d0772924f445976152728b5142628890672644789715a484519e604f98a17658cc712e9392f2a623ca1850a3620c2ec9d28e5c4314f314339449ca312636c958cf1151b60bb124cf2464b44989d2b431c558ad45c1ee0f49f32623ca19310ca17658ce51461b25598d03993e8a85dae224c634cf25e1272ed1b12751c36c27cc722a24c8308b262274b38792427986792f22e5981b48722e1846d8e50ca22c4c89314533cad13f0c29595225e25e4c4bb1e6254478a311a274a089925636d0d0a91564bc3c93d1ee176142638550ea3dcbe8e526a9084ca1a3a41ec5d96628c5688d1374c42144a99e216a985593a36d0114e0c50de13e5d8f349c4b8f72a252cb395314651c7792f2562345689924a15a8a856a8a46cb720e0d915a858d9152564c19150668587b13a53c258631d22cc478454a92b4418ef31c4b863a8e0a7a164c49592526a1aca389515a9f9e613a6d92f14e10a274b70a939433c5994b1ca36c7ba1a12f16613f5b52113a3ccc52862dc478ad1ee8085994627e83a764d85a8a189194316a9e9af28a15aac8aca3e52c2b4f74045b4b30392ec2ec4b89f19427c559ca13a2b6518b317652d0d10b142a08e90b5254404508890fe2742ccb5286242558ac9e6394c5236658c1)))))))
(br 52
(br 96
(br 114
(k 9 29 0x1262de5b9ee22c398bb27a32c4f4d746c3dcaf96324ebe85c93d15a9187b8d759c1268d8d91762acc30eb16715649ca7a9a1f446c4514523e2ec5b11b1c43ad7d09930c9b9254bc4f8af2b20af27c4981f8af126558c32362029e8a696e35c3c87d16a2e48f94148427cdb09096329e56ca6a862fa56d3f14f5645c8992b624c8d8ad2f2a191f2a64dc9fb0a1f429e4bdaf4b456493b061eea092b09389eae92504689e30c4589913e1ee5c8a90ab5e5450bb04f30d4b0af1ee3526245d1520bac08b3a4251456a7a09924215e5aa9e22cb19452961dc30d27106314658a91566d8468f212613eb788f2c61d42244994336c2bc8b29632c8d8bb08b234619ae1124f47b92b08f11a5487d16a0ea3c8c30ab26409e578c3156978a58c59594bc9e84126e48c3ca4a75a2e10609f11e45822c9f2a4498cb0fe24e4b9ae4fc638bb14f3dc2e48917f27e5585ca562822aca595a13b27c2765c92d29ea188b19631c8f92b0ea36c5a92316e09f534790b924c3987d282908938d4a969e82b4792350b)
(br 98
(k 8 29 0x4588913a31c938a129606b3a45094b23e4044e93e02e9522749286d16e4cc934bc27c9e92f2962a439a761d23e8db2925487d13a19c928631e650c4187b0a924c2a4a79964ac2dc939de16e3c89594e24e9e84fa2e11510650c9e8f32024fa7e0a936d071270d64545b95e4bc5d91b35c284638730fa08b42c9f0d724c7509994b0ea534be94716e4f92b24a48c9f91f22e46c04536c95a162a43b91b27e2e54918e0923c87d28a4544992f12f29c9908b95e1129d9010ea29c498a10af4bca389d1b6264ab04bcab0f28b86b2362645b8c708b404eb)
(br 138
(k 8 21 0x469d227c389230ea2841764596306b20c6a5332242eca11561fc5a93e9084185b9314ac5d84489e1f4f714e23c4c858c892fe0f4b886f1ee1e45a86717629c4788a17629c028f707927c3387ba565489589f24c12b14c9f0fa256339b61b62344995a2c23362feac8934849894129e2b4959e629604ea8ea49b6574508bb0c72b29097922e1424ac5d8af58c5648b9e60db1d4ad30c13a998a10a718c176998832a4654224548ba18c3a97d07920c9f14f16aa382bc5d1122745683c93e4985644193e16e4e89315a3585649f28e2ec3a94b15246c4787d0bb2744507730c2a4478af12e32c2249f0b730c3188312624e569b614913e3c831234d7)
(k 9 26 0x2fa84942564ae86b1d2194418af06a1631b4ad0e225c4587906552436c990db2a422c2fa2dd4917648c9f0ee404638db1961568486d0a7284498711742e44f9010ca3bc3dcaf06542417277a5e25e5487915a4685c92b14b194458638f2264568a90a136caea161060bb174a91f40c42b46d1761f45389312e2641548d0db20e46c798bb2c6a488b8bb3bcc31011723a54d0ad1072e44bcaf09352c1dcf7116274748db0f72962eca090713236d09057a5e2e44ad1b10748c7b8809b649c24c6da16e28358f70f27582746d8823ac6189f11e14e27c9904793a1284f8e21b61c4a90c33a57d09793a30a77a9a1d6292d486b1ee3a46d9090eb4043accb0e22e88a18e0e922e95916126618b91e62b4ca8459ae0fe31c988af1ae49c9f12b71430c49cd736c12e6d93323e3cc658ab14e4ac7b93f18e24d0b0449b615a4fa120ab22c4f8996d427425c4f93b36c8f92b0af2dc2b90723615e8b8cb15613e798931591265c81ccd71dc35cc312b31d212d42bc22e6b83120e2b49d9810eb06b28e8da564243bcbb4f49988b9592fa2ec8f94709f4254b0758ef212ac89927e4acc785592651c5b8830c62bc998794bc4ac52c59d2b14e2aca38b727cf71d222e3dd0b14b2ba114919310e65c4508b515a5242b4a593708a41cd98830fa5ec7b98b28a8592b1862bc2bd1736d25))))
(br 128
(br 84
(k 8 28 0x18514e1dc3e85d2623dca588f21a2422465f4871ee52c5098e4d40fe1849e90e2845da4e0bb2544298328a4f4509413ac26c84a8e19e2ec6148510629c9f11a1764982e8c9a6a4244284b2565b4c189328a4ecb395612a1065d96e10e28a7593f2461d69a88d12629c350af4bc4bca59311ee51c651ca18115d08f5f50925a728d3a422868b93f0952bc484485af4d449d0d05da6a5385399e5b4d706792a2ec9588d126194978f709345c2ed3514b49c5b8a1276394ad099a1227c9187b10e20c7b94b27e1cc4d87295e5144291715a24cdb05ba422ac678930f21ca8591715d1ca84899a8a31c468328a72824c4ad94329251c9f90d23e5145d9d61332ed4b0aea6a31cf715a658ae8aea964dc95855a664bc36c3f25a5145f53b18e01fa5e2bd7d13e9388693b48ca391f12f1322acca9233acc5)
(k 9 32 0x9d13e1b44a84e8610ea4c8848d6214a295a15a424a293614f2124e9b613a3c8aeaa60994245795622c398c531c9893b12635c224eb1211334d4ac93109d26c9784ea12112428639ca51431c790c7314ae8ac96725e8684c84852331c6295e2567b872a3e5b84fc27caf29e61cc71123dc3989d1321dc8f93b16e22c988db28a4844990b3a4212568569563cc9989311f3a45792e2661326294e0b735cb69590fe47c4f8eb10a2bc31d0908515a7293128a24c6297623422e5684a8892bccf09d8db2245b855a1216e7582750910e234850ea434989450f2314cb0b7020c991965754509d3943c88d0ea15e9a8a28af26a3f852c9911a36c3b8ce1ca3895a2ac498a70e525c49cc508493a8684e9d618e4acbb2426184e814c5d98619c2bd2b09a92b2ec7718a4a80bc6295e868628fe14f22e29cde90930c1dd7b1364e44489321a1744c88715a4b9330c502a9861ccb795e1741a9b61ae4f89989a976458a78934fc15435cbb186658659ee02992a748970ba22c2ac9ea1232c3f88f0618830fe578cb15412e61a9e1863b82493218654c2bc84a460bc2552b2721fca2874a3e42cb71121231b62bc552b41ee185351b630c4485593a1748706d26a4ac748c326c6298e0f212124e21c4f84795e26cc70c71cca593f2662727b87f05b98e2244989f0e64ec9994b1ee4b8a74d42bcd70c332cb496d18a424750a985d89d31c30d2b2543a83b9ae4fc4589f21a32c52cc53aca1))
(br 80
(br 116
(k 6 22 0x20d45136a99170fe49c4e89da4651ca189aac615e8d89093930cc712618e45cb90c347c838a70c316346c3789d1ee236578931124944589f2ec112639b61126590b)
(br 132
(k 8 26 0xcb0de1744d8891261fc53cb735c4fc730a93ac274758a7434549a512654c869b61b44694d1d619cae87527e9c86b86d986928f70b71965582dca920c30caf05322c2dc9f15a0ee1f43a88d1861ae4589f2ec36c9ca8a176176568568a930a6b8af14e1fcb08893bc4f40ee5d92a1d444830c4f9762c63a96a26e5145a93132e53c4d87f07536c30d6104f47c4348951c0b25a95a0a92d42d4449b69c80dab3b422a4d28a2a622c690995121584ce85b8ab24224e4187318621c9c8db5b45858516753460d7d0f71b61644a8c35ec4853f3d4c7)
(k 9 32 0xa78ef03f8ce1064547596e6387110e0f72ec7308316e4785d92311e4e8970578632dc9a9360f52348b06396e3dc2587f0b749c9982dc0ee4a8ba6b97613931c9988d8fe7a88f2ac1764e89715621c4498727e1747592607a98e5b8af21a22c4396a16a7987b0be89aae61bc318792c68a89aa2e1764354308347c31d0b1e61b499857a4641c4993e0ab13e6389fa166d822cbb29c1b62dc459ae27c13e8a9761d66384f956658638af12a50cb392f20e4fc9a96324e47c8b86f2362ac58c578c72ec23e5b85d8de1ec4993505798e17c672c632c4788a8b523e49c499351562ed3927452cb788f2824fc8b94323e4349d9de0952744b89a96a6b83a8d720e23c4193536c3ac5789da6a2dc5d94e22e4fc8f92b29232c5a86f0af434f330c2541ae26cab28e4f43d82d0d724c918790e66b9471064cc978bb0fe5743c89d092514ca94e0ce48cc793d09657835c9352cc513d2461bc3f8a71263ac3e93e32a4682bc954d420c5593925e5b84983e8a79061e43f96e06c3982d073156be88a8de27c43a4222a1768583d0fe21d3109097629c4387313e24c559ea2b421c1f4b71265a8f71330c549c919211ee25c478ab15a4c47a8af07b45cdb08708f2461bc4188d19c1fc710ba0de629270389ea5d88b9b61b6568758832dc20c568b70ba23c2981f1764f87b8731365798e0f73ac2348f89f2ec6d87315631c24c6d9670ba27cc51951b62ad350f72169884fa8a2b435cb532ca9053846caf1746b9470fe18c7586b0aa1264e8b50932ec418b713227cc526213e9a89a89f4843146d11b1766184fa4a3d47b84f8908a6a2e1b49c9ea0aa2354512b4d42d45d9862642969aa1a08752cc531cb9)))
(br 144
(br 84
(k 9 28 0x434798ab2361e432aba29c4789b13a1cc9c85d08687911e1fcde89d14e4e4b708a26c328262367a85596a1561f88d89aaba4383f89d36c5749f35c12a3dcb710e5049a9150bb4ac578db0f61764fc9b10942c18c9d11e1095749f0f722a3d48fa720fe12a5d88d07a1644789f0fcc707d13610627c5d89531c3d88f09f2740ee839263883f89f13a1941c57310b2343d4b715629c4997215613a4acc714e4b823422cf52ec3d89d0a708b1ee5d89f13a4348f90b2dc07f1162344a9767aa361069d8f309a83792a5b8f537a46cd727e16e27c970830653d48b9b61ae20c4f9561e62ec2dcd72d416e50c9e9412ecbf8378f535c4b8db1561ec25c9f424cb0ca92a4cc3e88f1065c4308f314e1c4329492c21ec4692b27227c15e5643087d2dc4693f454439231b61fc5c9de09f1e64d8b195328652c4e9ae1dc4784799615e638ac96a1072bc6b90e1e6574194972e41ae4597d24c50c5c9de1568d85a8d7424cf)
(k 9 29 0xb19390ce2bc4b98610e1124f89da72136958448e610957ca49760e54245788522a4e44f92714c2bc8b986638504b735c16a7492602dd090e25d9352724ac4f8932244e4c30ba5585a89313e15e7499e0b73a48f0e923449c578f219e2ecd49712724ac7589311a1e46194e3cc4185a92620caf88f11a0cc318ef12b3ac939860665784b8932ac24c6513714b3bd350894ec998f714e1ae5d8104af0932d4cf09719e2ec4992326a106a79612562344da1613e5246bd353d43bc7aa3611253c4f8428af10649c5589f0a626c448f74349b96e09d3948d92b2765645b90b47c26c2e63e93e12c2a81fc9f2d44e84191a13a26ccf05a99e4acc30830a6104618de1ca42cb709d47c1ca3d8b711a20c5d8e94d44ad1b09f0c3394b68832764e45b92b3d4c705a9ae2ec5b8c31ea8397202d89727a848ab1b62120bb1262dc9ea12a682d1335f457d073521f49d8ac9ea524b522a5749a9123acb88c30c34e43c8f3106234cb))
(br 152
(br 84
(k 9 31 0x7b8a713e659832b23cc328d91361ca7a8ac95e1563dc758f52ec9585aa5e145364b905d8b7574a38b90ba2d452d352121727291b04525e26c5cada6b846ccb1769e84f852477afa5b44d97610a3f8792124341e88da6a5149e93b1b26388a8c716a2ac919271362bc1e8e536c15eac89a8a9a2a6386cb063ac979090bb5144cd4b099a965c8f514539421c979ae17633c3dcc72d42ec559962763653d0af17632c6b89522c31cdb1c5711563ac4d86d07ba56638870ab1ae8d85a9764bc2d53d0fa28e2ec9e91a3cc2ed270ba0f24f4ad07a0cb574e507b0933950913d28e1b4778992924bc558a72568f8d919e2c646c8486ca7a4bc67a8a1ee5c8c49151ea35d350c748c35c25c3d4f71dc5590917210cb087b89aabae489a8f20f2a289a8b74f431c7d14b2345146591519e5f4b08ba8584bd7d26a868c214f0fa3ac2f93f2547285bccb10a4fd1b0f62ac6789913612a848af10b0cb2dc4fccf4f433c7b8cb1e41ca6b95921c33d2323e0cf5643e9631065844d92b1ca18411a3c8fe3dd0d15927a6c8ca8bb14951472a5e1961f4398931564244389b2462bcdb08721a48c9a93d16e0721849507f0b74545790923e1567a87a91a7b84247a8c25fca1a7624658c3e85917651c58d27364c710435c12a6b84d9b25d8ac95d4bc4f85c95e2129d809243863564c70b908331c7288b1e49e89d8bb0d733ccb06b86b91a498478831fc3091f1722126392f2dc11e6389b09b27c26c9915618e5b90915e18e2c25649191f4d4f50ad24c6785791626a48d3b0cb4f45c87a9ca2166c9ee0831fc6589310b22c9d92336c51)
(k 8 26 0x4acd389727e0af3dc2eca389f08715e56a2a2e449d5927a1e430d1f31c30c4d9ca3bc2dc49a1a29c31c5c8b533c395250e919e91827e618731165bc939372662545396a6d8a789335c0f2639351e620c498a71ea4f43b88b12a35c6da1635a254868d7186848748c315e29c858cf12648c5d9251ea35c388e512a2086797246c9588da2a4f44548d03a95a5798e51c27d0d0ee3bc26ce50b93cc434728612961d44290b22a4985c8e50ee4f43a93522a31cab05598e4a830a1222c31c2bd092161b4ac85d15618e8a8651de24c4290d24a4c85588d2466182e43129c12a2ac33c5592f0de4d897126568a71040e25c8ad35c2568591527a4bc4589f07346c779766c8cb))
(br 160
(k 9 30 0x704952725844c95e214a389f1273a43086384ca2e6193b13b42c6584a8e91de27430c7495e1843a5b52ec2744c9ae3ac29e638cb1862ed092924340c327509394424868a736a3dca28350aa1944a8cb1761744286da0e5b89e8aea4e33c9194f2ce3dc6d82bcbb1261d60934bcaf29659cc50c736c3dccf1968b857a7613618a38a162fa5e49e88bada5745f44995d28e264938cb13e18a4390b0873942de859b612a5bb2a6b8728cb0e24b4274c719e5f41c41c5675150909507f0c08e2b398a3dc848a5996296638eb43412aa293d1ad28abc8c209b18a4ec3287b9d6c08db25a4bce889515e434678c722e41cce96d35aa489388bada24e9e9c90fa4344f55d1b114442d3b1177447592d584a904a98a1d46b8991d61845390d36a574890a295245c51497837ace4f4a59470c2678ab0a92dc2552710b36c2dcd70d732c31cc30bb1963284a8c71d24c84246394b24e4ec9189da7a35c9c89f704289b51d2584d909788a36c5b8c336a654d49ca18631c4f8d735a1329e8db12f33c6585a0822ec388ea0e24495a1b228e6b93b4942bc6c87114f2bc568c72f64ccb7ace52ca38cb16e2ec3584dc8d95236cd714f49d951d62e27b8c32ba17159c6b94b14f49ca38b70d615a6d8eb0ea30d610c210e5487109226c498450ba1b45b843ae24ec289c9654618993321616550d0c25143a8951f4c09a924a52444a2a0ad264f5)
(br 68
(k 5 19 0x1849d9591d629c3b89f11641c6d8cb15e1273a4b521a30a848d72924543a8c5)
(br 132
(k 7 18 0x31c6b94b16e29ca913f3d4358498b50ca214db1de4943a95d0658b54fc468ef176152728752ba4948685a93215a3642c86d12a3bc6d97914e2ecc31c50b36c4c90d2ba152a288d0aa1d47286b0752541c84b49d93f29e584be8e2514d931c5bae2152d0879)
(br 134
(k 7 21 0x9f2a48713a578eb29615213a8a8c531c33cb50c535c3a8a71866a44d49d1ca22c3287524a33c2e4c5099454558e257453ae2629a530a23c4d87d12e3ac9a8f707118a20cc7352494538851743dd2f12d15e4a8cb0a91e45b8db)
(br 56
(br 216
(k 9 31 0x1ee4ecad0870cf2b4b79432961b66b86b8ba2e45cceb12b58c9982f88b2869384d5430d74ad1b07a2c64ad3d1b51152c63acd59335f4918cf27a2e43e9bd1ea9c89c8f51b64cc6551527a33c1ea0e4eca925a494a682e917172d689d8d601353927e3d46052b0f5194a90aa2b21956754f36436cb5159165172764cc6b8f51e69f9531d64e4998992761ac4a9b53525e5150bc8b91b2beb8a1151eabe8b9256585ad1692c64ec9ca3e0955f4e904e85a9e84fd7d3943a44545c843a0e15495afa3d54503e85a3d4a28b512a4ed2d1392d24f45a8ea18e1967a8b0ac622ea28359862d48f9331d64ec32d074d44ec27cb949459c5c8d92c222c096548c31321bcf512b3ac9287513f35d1b05d8991726c8f51ca514928cb22a46ae22fa35c674950b94ec5852517951432c6789510e7a8564b91ac5c49ab0218a2e45d0931966d89fa7a1b658cc1a4e1724c8e929a85818e7a8cb1ae54854afa2bc254cf1862145a9992f27146289912f2e44d4caa8a2f2728b8a4a0b95c5ad11b27260ca995b172394928b520e2658125a1969e88d94b2fa7548593b25a4947a9ad1720f45d0b0b2a3d4a29253028a8274b9234584751d2535a1)
(k 9 31 0x24c4b4314ef1ea5b49e9070bb46c2bd2321625c9a827c7f31c8719604598a26cd720e4f49190b11e4b43d88715e3d41fcc72766d86393a2da4f4cf2a4d484fc6787b15e13c4e8932a49694b06390e1991b27a4ecad11a1d492849c115152da4b42b48aa6a1f445dc109341c8d88aa96152d689da7a1543285691a438cf0ea2149289d1866c85d8ab1d626c958af13e1b607f2a49f13a22c9d85731c4eccf0af364a687524a7b8618b91ac2ce33e5d95a6943e85c93a58c255450b95849e9b28b86ba2a22c10e31cd90d718e2ac5b4a2a2a58422d3d2ec31cf713e5485145c98e4c81bc9507d24c21cb928e1172e52309518e458558a92743a8993144544c9470ea2349e9230b931c9a9d20919523a5172d445c5c8bb12641c978d726c21c978c99ee6a49e88b11a1d42a86b3ac0d94f4af94b2f2a28399ae2d474a3613318e514a58f753cad94325e4f43141ed4b22a22a4d88d1153645b5450ad4f51713d46ccf033ada3a4559610cf26c6b9531de3949a94325e4f45ca76172172ac8e51d635d250b69592f218a678639ee236749252e49e8364bb41c2ad3b47c25c28a52cd92ec9986b0d733c604e90679727b84687b1364fc4a95f1326393d42c2a48387f24a1d44b83f9366d85c8b48a908f36c4a873106639250ea22c24cd71327a82b44f9ea0f44787f0ae1ac6288b09d31ca283dcf52ec2a85499e1525a84a9d61d44688732c2bc978729721ca6284995a2d4ac82e4e52642d48f9d21767785ca4a2de25d0709915a3b8db30d71))
(k 7 27 0x32c36cd72a44d8b524e0db49c6b8f621c6d9271362ac6b85d2a4c095d29ac185da561529d88d9d616a2dca68f2234618553521d44292505b94b14d59cc714e18e8586ba6a3bc929720d72a4758f52ba6046189a8f28a85c8d941c2749a88f27e1e4959a915a3bc6187510a4953d0cf22a2d45d88b92e32c5b8939de24c558a711a19e4e90721618658cdb1164ece9)))))))))))
(br 76
(br 96
(br 107
(k 8 29 0xa946d590ea5943d8a90862d4af1ca23c45c8311b3ac46d250ee2744b94713312e45851d4517235857a0e0f212a29c4ea2e4f8538a295e8084043930c1d68b8a724c1473949f87524a274578b546c7794604494622cb194546c22ce516a4eca79370ce3ac958af24e27cac8932025b88b97328e1ac6292529624c4f8a312e4ccdb0a74c44f422450851a026d8a71521b64e89f9715941866d8da13a2025498f2a652c8dace1b63a86d9314940ba51c952e236c378b71420bc928b293a2e42e44e8da2a4ef0db1724c4538539521868391b58c12a5188f0f6274a08752da29c3789f2fa24d370399b61442e93716e274b542423c564314a90fe2549f20e22425408d3328404f105270be5b85ba5645c4989594e2e50b)
(br 117
(k 7 24 0x8092b24c5c96d1062a41f9311831745b58f2c627c1ca8b889152296cf8b92624955928e15283852d472da4c43e86f15ec08578d62964fc5494616627e52c950a928d090b3296395271092dc13eac8e515342495a4605147739432a5e4ad1b11711724cac86f23e156808a8a4653c52c548ab1f44fca308bae65988d95e2b207e598c74241ac9887525619c448c716652c9390129e5b8958c751cf7)
(k 9 40 0x13e51c3dc4481f9061561121c87d1664cc2185718a24d590fe49c4786f29e48c5cc3788f2dd0b23e7284198e4c427d0917351c779720c728c7714516a11632a020a91f45142e8ca51c5087524a6d827e29c29ab2424919471732dc779724c43b88b18536c36d011ac4248083a8d6a02314798fa202c28ef29245c20c499ca212358be1ee2dc6393127695815672825c5d3cc3da2e1724996d11753c998772764c4a38a92021526d8809462dc4251f4bc3943985322e5b4449272622126388b1521dc3aa361e41b68091b1de0c49298d4f442458cdb41c8a834e7b94345c36d270e5494bf8b711719c1128a93e1b63587b82286d404a68b318e4dca98ef4241cc8a9461151b65987d11e28c790524988f25985f03a27c5489d94e50c468b5172284808e50fe4ac13c890ea798368b318529e49c5997345c5492b16e97816aac9ca1aca48a70f3514395232565c45b8a9276284929632621d53d0779e62a51b13d41caf03a90107215c4486b236398b514e24c5b8ef28e0931cc5cca782245d2569d8790521443e84f8655140ca2e8ce16a2b8be9590ba1d83dc4fa76505c912b31c47a2a14e96853af66541cc499ca2fe84827e8489e4b4999632562dd0116346c8395e1160764983f8e60842f8831ca4ec6295213e19d4b1011843dc2b2778f71b658caf13120c4fd0b0423144247509f47c8d879a2e4047294749c9514b0c74547783cc955643585a9b6296728932864942ce4aa464bc22a6d94b1ca10610653ab228a4984a9e62e5170db20252c9287516e4ecb694726258c93a7a15e25c9393f08d0951d43686713a638ef42445424c6249752c9e92f2f62e52b03b92616e958bda8e27a9183f8a39b2394c713a8d84b91741cc3)))
(br 128
(k 9 31 0x10d16321612a86a4e25c7496710d52c5385cc93a163a4448974cc7b83e94610d56429ceb0de25ca79450fa2a53f05d24e24c8704f96a24caf04f50924e524548e91ee25cb7216214438af1122d49d159296604af9672b64dcda89d0fa4cca28971d65982dd2748c2cc2995329e27c5b8ab47c1668f96729e27c558b726642d2b1094c44cc4b854a124acbd90d10a3dc918b327e6d86b9421ca47c0e423e759262dcb505a9d6958558b52121cc9d07948c4bd3d0772123f9671d224e26ca30a70f257884849a8a3685a909254274434af36c2d41d49188d0fa2bc6d86d4344a98528a314a130c2129395a0ad14e6d9232a647d6f0c66194b10624c3785d0ee254558579661b6b189394227c36cac8c51fc1862bc9e94f1562244f85d564b510a2a40ba939364fc49cac8af35c21c4d9163dd1713d0b50f20ba4388313a10448ca912a8f84ad7f09c524ab14329252ca794526c1d4ad091a4e1d44a9452f62acaf14536c5186d95923e2845a9861865647d16d14b3a4519270ba2a441a8e10636c598de1ca2d44e96e29a515310eb26249c565650c23944481e45bab236c958953142d4c313a24e52cac84513a224728fa8684d86643c93d49c2f87d2a65144b8a3564a194d2ce36d0b1230b5564a697d09a19f225650871b43e8728ba12a548728ea1ca4e85c49515a1525a9ee12a394a30ad12a2745089b27a50d4509b13948cb29b68498e2b213f2d47b8c726e1ac53a1251c31cc32621f41bc91931186328a395a27e4a863a8a5244e459caca8a1743e92345c16a579ae0a945d4b06ba1a628a590910a0e6458c547c16a848a942ccf)
(br 80
(k 8 26 0xef24c748b32360b524d2b1063ccb18850951d65393324e454558ad15e42c4487f1ee27c4585784953910a256a38ad16a5148a8579d246cf704d9ee1d54b27a1d61fcbf9492e24eca792715a30c959471728f820c3f97230c4a93d24e2b5170b90f72bc758b31bc1fd0b06d0a31d47587d2565248a8852246298e11242c459ae22e434a788b0fe3bc1865592351c2f87310e1744ac6198112e63c9387904a21ca28e925e4f49895e25651c6f10927c538f31312b42cc930a71366288b9ae6c81865a92512a3d44f8854242dcd720e5c4a48b314e4ac858ad22e314db)
(br 152
(k 8 27 0x424b992727a4f8c724628e5a99e20c3dd2b23e212598568421065b8570ea28c2d4e90d624c5385486727a4947a89314e1d4568c22562b4918ef46c07f2a51536c246848a38c7454758a303fa2a6d8a71de434c30514c726c9381b65a93e2b4498b74250b058d592bcf310915e0db10649c5a952234a692f24a46cb714629c3a8ad1866b891897a1a28c428928da3cc2b51b292194564c314e24c4352b0a498e2d50b1ae3bcb907f054a7e434959152bc2ccf71de3ac518db0ea0b71092b44b8631fc4ac830b71f44288499e15c3a8eb31c748c329a494410a3952194928751564f48f91b14e4245785790d48c12f19c5387551ca58af236618578c33cc51c63a562a633c49caf23e4249295a24a46c5692b35c3cc418d71663bc859261e64346b909174d9)
(br 160
(k 9 29 0x938869ae25663863a4e4ec8393336c4788b144498f714e18e104eb14628a42c3f8a31ee4ac9e89794522a42c6d9365584bc9b1d629c499662b42cc8a95e0fe3154909191512e46c7b92f2bc628a293651ccf1450b314731c174af19e41c48d3b1042fa41cce98f0ea4f4a396d292628a315a6b9b2224d48578ad1b2748639270af24e19e288a729a918c52964bc558729b66a4448629d251c498a39d60d94bca59471b627c5590d1466b8fa1452864dc8594921a4f43392b0ea4947288aa76639a914e35c61012a57a2e26c24ca736451872a8e1b255851a0e454868db15a6181746d9470cf4bc35ce512a3dc3ac85a8a4f4a911e49c36ca294724e1d4928f727a5586796615e5685793628c26ca28af1272b4a39251ca1d44e8439d6638c31c412a8586b1de46c4b8ad2462142a4af29a1d48a86b9b64944d8c51865b89184e84e8a7a8a6385bb5208a5984d04e98e3a8850ca1075946c9862084f4a716e1343e97129e4b44589f0ee51454c3788b13e4b4269ae27a1cc438f71262bc2693720e194a9028c9d56ca784d13e4dcb30e50c435c9536a2c830c5b89d1045786c9ae51451c450531522dc9b9a9395950a90b24344f94727a31ccf0194c31461ac9d1ee1144bccf28e1866b85d12a38889018e4ab2a25c328cf1aeb394b1de4bc30ce52b50909d036c3887310e2dd2f2a648ca193a41cb18eb1466182c99e1144a88913e0c4f5)
(br 168
(k 9 31 0x12b04e8b528c9584489d18a1d45a8650f26f54b0b2ab21d4f712a0ea3145aada869810b946c4948da8a2368f86785692b1566387512a2cc5a89342c6d8678af18e18a9d8c33a43144e8b50b541c92a7206d96a0c46b8b919e3ac4e4451265146c9592de0e64aada39477872a4a52c0cf494b29591ee2acbd93f28aed8db12a31d9d09324a3942cd2319e86835d6536a6045192f27252c434c31de4947285d12a328928d915635c4950d0639ee5c89d1650d62b49285d0b2644b50ea0e64a8ef0c34bc25e278650b935ce509d2164bc838ab1ae6db5e10e21a52c5cd2528a2d43c89b51c28c6f0ba5644a90b1ee24c1bcb30c31ca26cd90b91561e88689536d83424594be89f89730c3b84b96613a869251161465b88699e35a5a842a3621a9585ba160de4245594716e514214a30ea2b4c712a30628e868771232cc9786f1562165b89323e28a8d8970ea254458a30ca29c3d9ee11b514e90e941c4246b9b630820e4e98610d3640ee8492f1ee42ce51120f725e24ca5a12568db063a4a5a8d712a5b42cc6189d16a65431d4512a52ccf10d4ac7118a18e30ce91092dca484216a8a82e4c708a48cb90e6494b6945136194378b5126564a30ba2b2678c88831e415e2d50916e46c59a5e2565b4328b510646cf7013cb90a39721c8f7166c185d2561cc498cf52c4e4ac92f0ee166a58328e62968692b0a341c8d9860c32d4448cf1ee28c3d0268c32d42e85b9ae6d88395a11e126398174918e65986187a2b4a58618af26c9c8619ae6c81465c93a1dc598b719e2345685d1161466387906d1ca1e44685f16a1cc3d8651167b8db18435c6192a1092cc728b73821b228cc312a428869591b61728d98a4542761de61a2a3145151b23e52c5c90b3a451)
(k 9 27 0x16d1592d4a995948c3989f98660c97a4a67428e67a1a3bc7281ca1628e6b8a3055a8e3dc9d424274ac85a2123e823456a8a5f4b693d0b7ab20c21f4398b35148a8aca1a3a430c4f4e528d2308d2fa5588491b27a5b42f87d27241c4f91515aa385154735cd90d905b50931c4e9151094ecbca463946b9521862cc4fca327a17c45895a3615e9986ba96454928f71d249863857a722b43287989f1162b43f89e25c208610af394518639152a44d8d71bc1522165aa1235c599b61ae1cc4392f28e4f43f93b24a48c8f90721a4546393f16a628564c714635c619d609b42430d232b21d44994f27a1bc838db1163dc8591515645c959ea09792e1bce513e26c8b8af16642c3949311b21c6383699e1ca3985188d29e2a6b294548c21c8f9071260c4778a321aac8848cf24642cac92b27e45c8689f10e358a292528657ca784ea8e3d43295916a1ac4b8a312624a558b33dc5644e82f92633c638f752c2465f44995928e52d813a4b9)))))))
(br 58
(br 96
(br 132
(k 8 19 0xb08ef10451c7b8d693e36c36c311472255d171094216ae8ad0a131c4ba7a17127d6905795a598a991b11222c7b93329656cb49432ec3268093e63a165742d8b6a823bc6d077b624696109f5c4101664891ee22824d012e23e85b9762ba5c4b306b8731b4a59271764eaca1ae2e92105b89313e9084489f0a22ac499b60e65086d96627a5f47b8db31c1f4478a751c568492d42bc15ea191227ca092d2da0964c4770ad95e50cad23e0c727e568931b6484299a926225ca585699661827e44a9a15aae96d4dc53446c8917c4dc4f8931cc4845da0e0735746b9a129a63ca384b98e28e779790399264484b49796e50c3989206735cdb4f495)
(br 152
(k 7 20 0x1262d4b718631c39a2a1bc31d3d1152bc454599ee1f412a7b93f15e284be92718e7585b8619268f80de8a9252bc6191f12652cd907316a174578ad4bc2cc379d20933ad01035cef11654d15256534978f727a1b4728b551c28c579531061e423c4b98613e5a8ab11624c2a85f0951cc3e9b624e3bd230b515a24c9288d14e2ed0b)
(k 9 38 0x484af023d3735c558c709f1b63982283156c485413321aeb8a2a22a8d90b23e1b683846c896d41ec46a020d74849191f21646d4d05329a404c315a27418624c108515741894714e41cbe8771ae2c2728db2d436c468b30ee104559411861ca5a856a2a274cc8920932bcb886b9426286389f1561ec539710ab0c423c4489f28e29c6b8510e241c188771b65a86b8da16a24a7a202748b88e5494314928b52e258c9088ba7a2745987129a404eb17d1ca454d90e50ee5344594912e35c258b31561bc2e84e8358ab12e448459464947588098e4bc2bce51665b82dc1ae8a87b2bc8907b45c839b60d723641ccc857859a02caaba5a4c692d0e236c8a92a0a33ac3785b0d61044b9152560b46b8394eb1ae104730ba1dc11cdb0764997112312a1aca584b28e14649925166274d91d212a0c7082248151d28a92f2020c73a490a3e09277890a0e45c22a4a84a9652dc6c8ab16a2cc9286b0b74bc778962ca2d42994724a1dc229692e2574418a314215e4a90736c51c6b8b31d6498808db242729863e86b8671865242dc1d28e3dc1089311e27c2e8b321636c499423368d90709f1943b88b08a2568a82a8c318e2cc258b70ba195490424b4b51a525e75822a178aa188ae8312562cc2388338a5042294920e1dc510168a121635c458db27a41c8a8770a25a8120930fe4b4790642d4e904543bcd7154a120e3ad950315941a86d1a52740e4710484350ca2d47493a5744903914250c498228aa1c42499d25a5943695a25441c12a3c87f25a50c9e92f23e41c4548315a6188b0b198650c1892d29e484458a136c4545b93a42c80861aca32a0c8e915624c7588212609f156508930ee2a8710fe064458410923ac46c951d26283789084a96e14e748270de314b285d0954bc4588d9d63dc4904128430cef1072bc454db1263e84f8838e930c7b8933656d)))
(br 108
(k 9 29 0x2ec2469893b14b49c2f85192f2bc21c5d9660a795e6393e1f448cb699123e49493865236146b090730c42849d9531451c9189f09624c1e8d70ba21c9394b26232a5d8f70fa848e21261262b4da8e5254918a328e35c8494911e27c3e89d50422a4d47290d29a5942f8e90fa388c3234254951e64e4a493f2ca46cb194b34a454c31ee3a424661a5617443820d652560c3254bb21645c30d152963a43a44b0ba1ee60c8b87f1d212cab31c26c579de15e3dc558e927c28e8489512510e1b48b98649824d6d2121269295a13622e5791f2123cc9787b13e21248ca59865983a4638f76548d95d12a262a5a6a1462ac5786d05e2748588727e4ac8b9ae0aa26c4f86f05d21c4994b2466294208318618e5996d2844e9471261424d9091ae314468f2082154b29b132214221d8f0a124659828d151cab885091a1e4594929090f23945bc9d27252d510af4c42bc9195a26231493074a629a8d714726a52c4249893524c618e516622c4f85098a186748af0ad21cbb0c3126274504e511a3142ed090c74c47d14413624c3688d1562b4a12124940a392684897106214b38c72c65088d22e1949586d1d2524939711865d85d9ae1424a85da6a39461)
(br 78
(k 9 36 0xdb0a33d4338eb2a62dc578bb21a48c5684fd0941c8591f2361de36c6ba4a1ae5a94106d86d0ce2547b8a304e23455a125994224ab097113e4ac8b9152923949a82ec538b71465443e8870f62ac9b867254f521616d30c8397f26a584ca86b4549c80905a0c31f4ca9512c247c4d91b276778378b712e0bc2f89b05a21c7787f11e234291151862a8ca9234343d49a82d21a3c86b9230ee3bc41a1221441c9c93536c749420839864259511e21c559231263cc9c86321a2ecb511611530c5596627c72a421560b70fe909271062ec378db28230c30c5d9350ee36c4192a21c2dc505090724d4ab14114130d470c32b449ce92841173d415e90b2a1644849f95128eb691f16d46c3c94242c84ae20c312a2149293b15609c578f5109246a084b2841c93522a1ec5b8eb56c2422b62550924a4d448515284534ce8e91ca595270f63098e0d728436ca792a1848d83108a434b097122a45ca48e526a27c7a99614b30c9c9a50920648484d4a103b92a4d47492b6547598e1966b8851ca10501)
(br 97
(k 9 29 0x808c520e4545b8ab25c66cad07f07931c9b12a104498a716d20246c4a9492421f4a317621a2c66393d0b527a598931b60aa0a43ca6a24e6289509525e988eb1350731f54b26a3e86f072524838db0da32a538830b727e29c9712622a2c8339d62144a84b98a0592d42d17605318eca90118a3bc6d9350530e45d8ab12a578b0aa23b9231231b4598af98e6d4d28ab25e35c544bb0b5314e282d11527e4989196345c27ea892f2725345d89b28245ca1949082be84346d2548f8919270932cc3786d1d628d0110d36d6d0a31661466d8c713641c4a8f21764544acc71075f448d170c72cc6d8254a312e499ea90826a1887315e5d8c516a3ad1b0a58db20e48c8d9460970da5189b10658d3f1ae2149386d95e29a3c91f1663ac908ad1de16a242779762ac32c368498f21c49504aa422ccf50bb23e2ce2ed2315636cc74242cc9796515620c428412a247c4a93f08a935154a58439151063e9271494fc5b48512a2da3c98e22a4b90712b46c3bca712623e41c77976494e928407d31c3692501bd212ecf5109654598870f526a1468a8aa11b31ce90bb21a5388685ba4242830a620531545595e262809421fc2487912e3948d)
(br 48
(k 7 27 0x1463d43b88f12a1e4438ab13c424534f520e495410460e43d92b26a4548b8a70ab2d40832ec539ea0e4b70e63a43c89729a48c4387b1560958fa63c9393531cbe879454868b52852112124c7283dcc736c4583d45b95b1b62acc721418e212598b52842c86529e41c2287711645ca497122a3946b8f511a254cb03b93d2123ac558b70e926c369170f624c424db2846b88d12a22c72a0216e3a4ad)
(k 9 29 0x24e13304f1f4890b321c6389f404b889307954428c592d424e7495a18e9880fa6d90d1462cc41936314498d71c435c639ca0c709198e4bc8b9390e65a4b28fa29c4b8932d46d95e09f224bb0c50aa4286391f3ac18e2dc9189b08f202908230ca4bc568a314e25aaf8af434d28871ca5f4398972ca0e49f8711b66b843996202484932d436c65a4a1047789f0da574a0a122024684492a3d42d457860caf0a349c3dc4d8b345c4c4ab23e1ee654eb09b42cc71311392bcdb07318e42c9e9171b6658d707796e16e1ae5d89f02d07241c8b91b0f64f44a8418850fe4f44a8da5782a9561e426c438a717635cb508dada4998a4d42ec5189312e2acf50438b715c498a711e2147b8ab15e3d49a9b608395e3dc3d8f322a404538bb13e18a5ab2a448558bb13e1cc868951f45986d8086c3a2a50c8b93f2de164d293923658c3c95e1fc2462dcaf15619c8d8db31416e4549b2d44a85786282995e278cf8fa0fe5a89b0b75048aa4e2ec2ec9c96322e50c5991b2021cc4182ecb763c4f88d1561060f47d0b72541557d115694eb08922a1435f48323612c8f8b314613e5d9391371065b88da7a1361e846cab16e2cc57a6a15e3c8db3d4c748416a868ad15e1dc7785a863a1a2725945a9b62964bc43ace4fc7789e09e90850c5da427a86d90a1b65384ccdb23625c2d46db326b810d31cf727a29ca58a313c21a929764fc3b8311de13e1192f1ae14632c639b61b6428808c76549096d57416e1ea5589e42c9f82bc4f36c868b320224c9088514e3681e827cf524e52c3e95d20225cb728e2b44389327e43459891996215410cb1de4347b0f715e42c8087d10e24c6d87b14e1ea5d8578909766b8658d7176d292a8489c843856b2a1f4a391b1760c45b8db49ca88953a4a1))))))
(br 96
(br 114
(k 8 34 0x2bcae92329663d1725e4fc9993719504f50ca99652baac8f728a56c9b94b04d4bc3ca2e6840aa1043d95e134b288095d6743c8f748c1545d123041484eb124a389317d1561992ac7b8a91261269f89f26e8b853ca19450f2ac86b0aa7594b16651c5f02bd592968b91629a5b8978759ee928378c31269582b2a295e2ac61b0204bc6f1261014bc892428b92b0ba584af296524d08b314651c5b8fa5442242245525652d3b14516f4bc9f94b13e5849287935c988125010be59c9093b28e31c5b95124e8f8a58928d728c59c5d26248c1f4b70989ae97861a4e23e759211ee1863dc908b72ad1b0be95214c358ad296664478ac8de24c3d92b09f2dd0b)
(br 138
(k 9 23 0x17646cb796726ea495b29624ca99512660b30e249459d2b2f21424f95e28c3b94b514c685d99324620c9f9591ed21194ad8a312615ca88a4afe26e49cf70a15bc6553f0f72cea28c711e5784dcbb41d4f0c78f74ac549270456cc27d5914f28ca5a622fa48ca991727e29eb392b2622a449857a427980de4a87b9523cc6188b0f72cc2eda114623c9095e1761161ec3796e52c4787716619c258fa0af20c5b9311272ec4490b266544a5ab208953ccf9652b63a4a89452b23dd230c20e92bc9f86315652c518773644eac613e2fe3cc8313a41c3b8a91661ee95a760b62754718f2b2654219311422b2619a10f748c6ed47296494b095a1592a4296508a2a921c4a88548a49766046c8713522bd592622b2778ad1312920a4c491b142262a5af24a8568d612a25c328731524f89d05244495252c950d624c4f8c313a228584228ba116ac9251591864ec54a7e684a487791e15c1049d0951525b89328c09da924fd931933bc614411592249585793325683839a3630c950c4d7)
(br 146
(k 7 16 0xf72bc31cb90d630c308e6839d62ec6194b11757431d091ae0b31de224a39429787b89f2bc3105991b29631ca49a90c48390b28c27c790448ef424bf91b20e35c13c55a2e1ae308b30778b313c7b86b2ec08c46c711166a44f50727642cc0a563689f8a5a2e1123c8a318e1d6a38d70a33bc45c7b10b08b46d2b0650ee2cc7b8892a29788a12604f4bc639861ac5c8578b33dc3095a22e46ce9)
(br 74
(k 9 29 0x12745c4eca78c30f666428c578a91765e4eb28eac83c8fa0413ad1b1172b26b875aa213b30cad2e21ae0329392b1d65e45993712745cac93b2429e88b9c141c404575170ba18315e808d91420a4cc92b342a68b1b02544534b728ed490b06391b15249c798d7126524808bb16627a85b3252c2e85b947246779170b728e2ba5791717348c638d72169585784992315a8b8eb21215ad0884a8e2e2c282b90940445cd72a20ba85b06185042d98b8ab2684d4877a8e3dc51c95a0249c3ac2849331275d170d754422c6c82d92615c5087141c6149393f16631c7b9b33722b4ce9992e20a4a8a162622869e8eb0a94245990b48daf51405d2ec618f324e28a548ef46c0ba51ca89765c49894f13e4fcd71b2634808378f70963024045d05d52c3d8209d60ba5e5271868b852c5d42c25e28aa590745ca38b70f759c9d895a1622e61937262d4861a4622490829244b0a31c388b3092364548ad1ae032112c2a2e6649187b1071dc85947262ac9b55f4364498ac98127646c5b95e5f4859d209209246c8485311e60c4f0ae41c208ad4bc9e94d0fa4c4a29530be4dc7784108913c15ca31ee22c6c82dc4f24c2a6448fe12653c278a65442242798e0928388f2bc1d65b8f60f62b2c18ad28e25c5186b33215e7786f16e24c4795135c2a25d8b309620c2cceb14604f4843e8552a2574a29310bb2cc778f366413d2712e32c6388393e35e1ecd71cc46cdc8a129e41c80814a2e1766c95127e3bc599862024cc3b8a691f1de42c8b91b25e52d5d2fa51c4f9313a595)
(k 9 23 0x2a4ac84e8ee0de2bc8d82a4af45cf72a20fe4f88b14623628cef2961672a44f8b31463bc391591093bc6b097a2e4fc3dca91de4249e8ba15e1672ec7991b2a43dc9f2962746b84e96630c3bc6b057ace4fc6198128c2a41bca322c310af18674845caf1d627e518c30d618674a4620246c7796e14b45c8d90b20e4f4918e911730d2b1171060bc5c86b109202166a487b8af1721e51713d27c4242cc9f2362989e09e2dca39590b6424599de13e8388d83c9262965b8ef09f51c41d2318e3652b020931216d490128e202ac94d2a262428c5c92f1ee3bc20879166b88721561568b88b91b0ee4e877a12534858f6a38b911e184a59230ef2ec3e8359ae32c49cb706d52427caf12e1673bca30af17428c8b1092cc651091de1ac31d1b15941c59d1714715945c45cb32a297851a460421c4478b33dc45c7b859a3e51c84a02228938af2922e459828cbb11e17c5c8611148585d93a0844993d2a42e459c5189d9ee48c498770f75444ad4b0d622c4bc490b91265488a4f43c95aa2921)))))
(br 92
(k 9 26 0x31c9389c86391b212b890e4fc328b30cf145364f708d9ee9589a8638dac08139830ca3648d93a2b23dd0d01b22fa2e42d35236494e910a1b2a2a6e9283db0a4fcc70ca1ee3652b2ba52418e3ca6a2744285da361ee42cac86547c21cc18cf41c538859d218618e7b8f31d25984f831c9f8bb4d4871ee11221c6392b494d48a7435510c710d27ca28f527e47c8d8e29595907124c42831c7160c27c6396e07b1c4b30c193e328c18ba21a1c4f7019d351c4e912b0e23a56114ea58a58a2a3631c999272121945d90d0da214ef1521db52c09b1ed4b0932369588711b2b446c6524621ad791f4d430d8310a29e4ac53d1f5143650914f13624c4b8bb0fe14c5486515629c8d8cf0627b84d4c716674a621b22cc3bc1650d4c47589293a24a42884aca0be549851ea5452f0ef1663dc14520c9d1b242c598c32e61ee1748592709651c9b0431fc4ad352c256c3dc35a962a253ce931c30c7b94f20e5d8365451661b25da5e2963dc5990917d45c9a8a91264bcf50929863d4548eb1ec2ec7b8af2c2494208eb1ea3a4a70550fe6b9420b225c4190d1de6544d89a84d56320c8588931c31c9c89730c1ec9c8b33d44e47b8eb12e538539761860c73d4978ab614bf9710e248d830c29763284d5af0f541c498bb24e2dc8490d14e60c9f0af1ea79831d5131a53431c7f32a47cb091b1de27c549492e22ac858654ad21)
(br 80
(k 9 32 0x1210ee2a8392ca59c3e8351152964ec3b9de6188a95222c1553d25e27c1522363393728e48ca88532ec5192a0a92542a4a312630c2188aa1a27ca885493a0b42c66187793a2a96e04597654c778a713e154a893f25e2bc619ae46c86a6202930c9b10121c1b4399370ce1fc4f88b15209510e77a8a8482c83b9864f430c6d13e928c28550c64243b90a9a86b2964ac4785726e1ec338a722a16e5490b24e224146548fe4fc4e8870a911e1bc9f85d13a1ac4392f26e4ac9387f45c4d88511627cf504589e5681bc3995e13a279660a314716e5d88522e274c316622c4f9d63dc2cce9024e5153d1de2a9312a25d84a8e247c8687d0bb0bb2bc9d87159c24c61a965942c6b3a2a0b43585494615e74883a6e1465690b13a0ee4289e8a31162bc559363dc4384a8c327a2b50936408221c48c7f0ba4d5210831f4154a328e4f44a85b8d61634844589b2ec13ccc92b31e12a869472462b49289b08f1d64e44acf524a8a9ee13f3d51f1472422547b86b1161525d890a5626c928550a93ac8aa3616e2ec2a8a892a6185d8759ee98863cf524e23c4f8ad42c28c8589d5143d44392112a2ba25461cf52160b73d461976062165250f52b428a3ddaf30621ac3a720624342dcf5594484a38961bc514908909ead289e848a384dace13c5693504b52c3b84da7a21421c5d08727a35861b5e0d6958579353dc26c8a86a0c31dc95095424d905b88f26cad87f2c62545683e88a8aa5789385a46c28c3e98647ce931c0a907d2ec98a2a1125388a90a1eceb13d59428d4526a13e558ad0894042548a8ad0f66b8e9186494cb)
(br 97
(k 5 19 0x714249a9170aa2ec5386d16e3d43e8412622543b8ef16656490901)
(br 116
(k 5 17 0x2a25795a1843098e2cc85a62214b285792a49c90844b0217c3887316e4943e8cb)
(br 74
(k 8 28 0x371161f4298f314648c9e9760ce6b8af23e12cbb21648c7996e18e2f93b12b1769082e83f96e808808421471fc568a30ce7b8b30ca95e1768082fa2a0842bc5114f484478c70f66787788f15e45c399072de4fc2bccf1d64845992607a92b21a1745198e08731cbb1e6405211ae3945691220222c498770f62cca70d70ce53c908f714e2360fc3390d20e3dca78652ecb393b1121cc678f315a3943ac2132c2ec6788b364a913614b51c364f70a925c5385d94617152c3993d32cdc884a421ca2e8659125ec1484390914e23c6587d2ac614b30651128081f9361526794d1842b45b8b30c732c4350120e1267a8570922244d8f25442e246c8590727a33c4c52b22a5647791f22e5d93b24e1e415e6c98e1047a8b319640471)
(k 9 29 0x6b835c4c48b1ee214ad12f49cb384da761b4868e223c31c610c733c2a85f0e61f431c0a3544ad15652cac87b3943685bd45296564a88f727e1b4ae90d2ca145710a298e988544369312e2d799e262564ae86d21a14599424184a70e51e41880d931cad1ca4ac21d1725e41c6b89319e434368851c41b2394ad25e4555104c4ad1164542a86514e1f43d883126084d913133c429591642e88a8f20c4af0c7484808274bb32c242848d72dc5988d8c2262208ad13e5185f09223c398ab2162629e85b851a364ec3b8ab12623ca192b216b893f07d41c4e91709896e434398f513a4f4568ab039a6251851ace65828d314244c43f84913a17cc709e85da62638a32ce2cc4590e1ca4352f02eccb6342ba8a9d64ec869092e2394458872562b4f70790834bc7b95e0568871e651d1523647c30a62194429852ca51446d3d29659c4c50925e6787a81fcb713e6583acc720c2984284f9ea558a70c71cc20c659661564387a8ce2c646cae87a9ee22c778872ec46c45c33a7227caf09eb068484294f4ac104f313b22a6792f484212579830af19425e57aca51c728b712f21a4fc4d52719627a8b90b29621c3c83c95e6b8849660b331e52ccf28a28c2585d15628a5d8e528e2dc850bb0a793d32cb723e424eb2568086b93d1ee176978a324e15e63821364a9)))))))))))
(br 82
(br 154
(br 116
(br 102
(k 8 24 0x54c9196119e2a68597108b2169595b1ee4e4a38d09372544ccb1af228e47828d0b26656ca38f72be23c5795925e40cab1592629294903aa62336b49852725244995911223ca9a3e51451481aca0cb42c488932a4262859590d24bcc293d312204a097924e524b093911e2bc549252e26c8ef0ab20625c5788f27252c7b94f24e8b88b8391224acaf8710a212a3a92105d537152b09792e29e8a9a3e3dc4f46844aaea156ae98929256c6789092e2865257113d32d31081594244959031020944a9b11421c41c57951440d470afa622c26c8a949c25c24c249b232c4f5212622a5410bb053ac62ed411215842bccf19645c484b52251b)
(k 9 38 0x28c25d1b2964e4b286b27a53416329aa28810fc28a80a3e1fcac9b24f49882f0fa3bcab284bc82f12663c2d94d2ee4bc9b9591022888fa462369389b0191d457d4f2ec2c28089797690829a3b9760bc9b88f27a484a711b21c2ed2504387536450ccd86cae28d9470fa26ea689711b2be548a9a424cd0309391f5150b10b10257c9f1a706c91b2ed231ee47cac89709ba3e30d0121627cad11b2025a82464397127258c7b9252021e47793f2be1cc478ab364b30af813328ea29028d94f262b889f15a6c99102051b364439230a2b0885af25349c8712425c8a7861a062a44f88b1ee42d3b1010bb13d1ccd38ad12629cb29332f63dc5aa365785a91b0a58408fe49c4ad1b30c4f880a7a4ec5845596612a578ad3644988b1521728f855a164dc7ba2e10b58489099a162ac4eca98ae9562a4bca422c228a27d0b49c51d3724a27e2c69094546c2243a88f1564a89ba2e166619962b247c5793b41c15215e56ca793d13e2b49c9493164dd174ec3f88f12e1566194b2a648c8d94723e32c53c9c8b313e22c448a929651c979372b25d88d82bd1b1de53c979372923648f9472ed311172e49984a91b27e3bc5c8f7196236bc94115e276a988327227c59a8a22e928808bb94b2b24cca29761768f9170f74944ba1628a30c4ccaf2361d50733c42ca9923028902124bb0cb2d4518af20e49419d371562e4b70af1462a4db))
(br 128
(br 139
(k 9 38 0x4bc255410c255c288651571a4408e51166c8f3514cc89d10e4f47b97648424e5d49f897272104be8f73644e92f242578938811d449c7114508131d5901acaf31ca59031e620c4989b0af2ac8914516449c2bc8b1e43565590b1ee2f88f84a9b25cc979a32421b29395215655d6705515e12a15c9190322c4f927102488524aca4e2045496a0a131c28a6386e18e9c8712b223c4e89108f2045484796a28a2c89f346484b301f12e2bc408578ca5393b0a29663dc498a70d64ec4f89197653c568a288f2ac2be938b32866385254f1524f4908de2b28f9961032c64f49097661c53d4b24e1ac2f90d13e23cb993f13f3cc558af35c2bc9c87729625ca28cb11e184224b50972042bc590af28a136a1952067176a286b8ba6c89d93f48c4f49783c95e818cc8f727e29c9e93715b40c514af2825983c8811522249e9210ea6399e057942638a70b21fc23ca92b24bc6b8911666d8b98a49270d92ea62c6b89b16a2e89715e9794f2c60ba53cc08ab3422b62bcd921a5e49504b85f515590952c647c4e9394ecb081c49729629e819270ea2d46388f92f2849c897b32274791572b249d3d06b27658c1649d1ae11eac8e536c584408b9a9e47c9e859484c3)
(br 134
(k 7 20 0x67a5a548a70bb35c4b4b8a5e244cc8b28eb0d22cc5bab2152658c31034e4d08b3961342a495f09125e30c518bb12f2ac2cc7510e2a5271392825c43c8a918e57d4b1272be1fc4f8af2ce26ca78bb26e4bc678893dc10e93893a5e3dd3102a487186638951ee6645992f14e2dc5d8b52e220c40a56196186969b624e48c978db186524a1)
(br 133
(k 7 22 0x3993a798a3585270d72ec2dc7f2962cc56d3f15a06b32cb5055a766789f9274c459c679431ae969370bb51449cac94925a55c9b96711227ea59472a650ca68cf31c2d42ad2116e1fc458951662926386597629d1f06392747c31d3f08752cab9331274b49d8d73644f4b38d94ac6d831d270891d46c9331b633d23)
(k 9 36 0xcba9e6d44089d2ca4bcdb98b2b64ac9e85da6e534b893b0a92b65e57d1061526d92d27e4cc09996e6b89d99e2aca19530b35cc5ccbb18e16e31c35cbb3ac2ac638931ec53d2706915654c2ad3d4c4a929a29ccc844a7a5ccb189e99e2acda9ab604308391574ec978d7a7e2c2a68ab90227a5394b2fa7544f45b94f1262ec534ab1025f46925a26e4882aeb0a7649c9782bccf1769b94b12f5346e4812621ae4ec798d2cb8ab94f5c4206d78ab09554d7962449c5781129999613e2bc3f976246638cf27e25d610cf18ea1844b8211233d370638814dcc486b1762863cc9d8d232c4bb4212232c2acc727654c5a8b319e1c857cc74c42bd79564204c30639521531cc539612f236cb389715eac867a6e1a41026396e03f98e549535d4366b0a660c754cc329a29e4c53d0a94b415e49cc722430c9d1e4122ac83dc57ab2679850cf6ac659b5266274b894d1125f45906391235cbe8bb266204a148413350c35ca78bb14f49c618afab236c5582745589f2a6664b70f22cc2a4cf8af2d4394bb4cc9fac2908a13124bc54d4d342364a39652824b49595b4e4a49450cb05904592a2ac378a30ae3dc4b88113e19c7289d11e4fc939b22424e4cb2445b81f98e0ca31c790348812466387329e2dc5a8f60bb53ca103643716ea28559532466381bc9133ca90b51562cc5d9d60ca24e3d9212a60f65b89096a4fc7584a99e4bc99ae618e5cca79332fa2ec6c93f0b501ea4e5592310624c9f89f15a654488b729e365af1e6534a98cf224242548cf13e1dcb98ad1ca254599371b29d8176a2aea5649098b13a59ca982047b31c1e4eb30c08725450a8a2cc758759862249b8cf29c21cb18eb2a66249894724e5245a93b25e1b24bcc34ad1f))))
(br 134
(k 4 7 0x14e21c6113a2852f2b260451965)
(br 108
(br 156
(k 6 16 0x17627e21d4b0a095e4ecf724e1790b25099a175451ee2ac5e4cd082274911671ee8f84954156453cbd8b8a3e4ac5ca5e8b95328e56c998a3)
(br 133
(k 8 21 0x5052729a4fc9d8cf0c70cf5149294f276ac8a4ace12a6b8408d62965c87908715a2452724610e6386b09233c3485d062116928408f2ac92b5841452ec8709135c358791464ac6391f5d433cf70929175042c93f256282b091f152668a4859a4a4ac9fa6615645ca68f327624420d5919e18e18e669770b22ac9d91f1725694f08735c410bb29e1ec4789f1ae2cc3c8f727647c5c94215618ea286694949c9b8b312729e9f8f713f33c3dd2509f27e5d4a789152d31)
(k 9 26 0x15b09e8acaeaae92b082a78812f65044e92736e24e418a7866a625c5451414fc5d5571532ba55caca5e2825c5651414cc1864ad710bb584458ef0bb2c2638a5b462e28185d9522bed88b099e053ae24ccb0b3671c58d431262a4d8895b462c64899a14d3bc679ae58d5723e30c4889328667cb39473ae52c548c72f217b58cd8b1257d811a12ca4cc2d89d2f2104508d6145204514a11446c4488951464bcaf08114559c4cd6124a5c847cbc94715ec08cd1a12444f56149c0874f4939472ec9f8254ab30caf84389527e57c9b8c713a6783bcbb4cc584bca8a2f203a19e288ef0ad2f25d92b06929cad8a1ac2152c4ac608b55d331376c49f854a8a494938933345249593d4bc25428cc71361fc978cf3dd4104f44f54d2ec4bcc32060a2549a71cc254ad13d48c3bcd38a936a52c2b4cf56c15265cb98ad74d1f1720bb4f44bd2312229c5188f1ae7285792b3dc0a22ac5086915ec094b24e2a45c8d3a5640c618bb31d3146c2f2b89651250c32064dc928c7176ad981067067604b1879594244f356456c1755959c61cb08c24ac30c638bb10e509652ec378cf11e4ec9b9b11122bc638a910253c29d792b20a15e5813345245643284911e26e678c30f60c4308ac9675c4be881b5ebc91b18e4ac951272565652f17513a4dcbb9a913e3349f93b1ae53c578c7336394b8a7a0cd2ecad0913dc2925d8af29e27417627c28a8a46c65da31451acb989d5e4514c712349c2ceb989bb2e15a639711021dcdd94f246668316bcae66186b8cd494156b3ac22f27288d9272b220c72a7a28a50c978b329e52cb18c74ac3343345d1667ba820b8976ac8c71424fd1f0308835e49392b0b2ae64ad4913a2f2348f730a58414b35d414f4ac835d3d2b22e42084e8f659c6049513d1e42eccd0c73dc7990213d5245255b25e2b47b9595c431d1f5a517)))
(k 9 29 0x10b10b2f23082ec8faf235d1b1065644f45489d83088f13b4f4a91414fc2a4810ab6642a45929e85832d3d15f2ec9d0f71d4538418a79962ec578419ee1aed08572be36c2ac5d8f731c8908313e2bc3a8ab8db394790bb30c46c174519ae27c4193b089334598c30f213e53a06176216bb8f51d630cb889d14e8385d84988da0650cd72e24b42ecf71e6678858bc8f32063d48956409eaae5649db525e4ab28653c928790ac85da7a57c3a8ef1b62cc72aaeb090313d54c0bb2f259cb8b523bca6a7a50caf8751ca3cc92a362763347b0d729c35c5db329981ec7999653c3a8c319a31c4f8bb0a741d1f1e620c47a16184758b316e28c728930d229c979712362ac394bb15309333ca689f2be3cc9d86b09f29e23c1ac7f102858ef35c27653ca6a163d863a3e0d61e4598bb1464b4a999b156818c32e4184578668559964488116628652c9894f102216a98a7a3e5d9370b52e233cf70b51e481875186274914841d632cac96324e4ec6697d1032a6678751869095b18e51c9591f4e459c2843d4759762465cc8193e20c2bc8f0bb2049b8ab1e62742ecb312224c24cb50db176858236a090b2ecd7079a7a5e48d8a93343ac5d8ac99a8f85d91f2e42e4c304f4695a43c91b1ea2e46593915947c7b94e0b942c6b93d25a15c4189ea0e4949b8f523e1d4cf484ada2e06142c42d1f2ce4cc8389d2c245d490a12c241d65)))))
(br 172
(br 128
(br 139
(k 8 28 0x157030ce54e4af2962cca2857a92204ad88f206206057acea283a9b87288115652c7b94549c53c2052750c4dc4bcba9371663dc428cb075410d90c31cc9b86795628a408bb13e584a78f74f414149c5783a9193f1ca58ca698654c3793f1274e43b89f29e26c568578c52cc918358c5434428b511212e21a2acaf2c66786c8db1ca1cc3b8891364f4568b53dc15e979ae1664fccb26e9d863847a4e2049d8911ae26e678c098a18e5689bace5344ec49d3932c314e90bb18e4b8a290316655c9d8cf27a25cd922c5142ec591868f849c8b26e1430aa448971432444785da6e164a491f06183a97afa186a682d4910f23dc448579ca3149ba76908a09270c519e8698115348c4e54d059a8a49d3d13d36c6b85a99613223c6b9272c23645a89b1127281e5390e62145a94b4dc4dd1f0e529e5844b8c326e31457a421730e61e527073364264b31965345352112e0c55b4909021212bd232a61326191f31c5f)
(br 145
(k 8 24 0x21ab79090bb64c93863a6240d572e221abd86644ed8d5044a8b79ca49cb8ac619e54c488b34fc54c49d0d2ce5ec9fada3322ec658e92d42ecc5157694c28395032e65b4ad94f24e584799852865ec9f9715d44fc9890917621267a1611e4348593f212a6881a662aec08979a91362b44f8db2d633c6e5651a956c3956f2e63cc9d93113154ca19612da9c82649993b18623c59a728f86384098620c598db1370e6578b70af1865d93306932c40cc506918a102618c716e32c790af1865d45d93129e4dc438c749c2d5390999022bc448db2152116729e204938bb10636c658b72764bcb893310354cb793f2c23953d)
(br 160
(k 5 16 0x5844c8d9394afa924f41f430ce5112b288b16e4ec6b8729966545b53f13f314a2903)
(k 9 32 0x176939732de2ccc716e59cc597d296314a68cf13f05bd091ca4fca78852052129a3142ca762fa4fd530a98ab1ca215214bc5f45f48913b49ca696518a4f463a86061840a9233cb190b18ab0a762bc6389da7a5d49794d1e430c72a8e14f4ed03051a124bc819431864c81e52f2126544853f11616a14c5b8138eb314428ab2065242dd2f18630a67a760f24c828c815942429395727e40cc09692961fc30d2f18a2bc638d2102a394d16f1b610359d3b33a584a990b2b650c9f8e5296594639470e55248943425e51c679a529a448c518e4f4395092ca54d3905a99e49c5d90318a5d44c8c72ca2b49e94d28e14685a6e034ac23dc5587f09f224a797515e4bca68979769085844f94d5f5391614f45693728e0f26289920699833c7b98d1564bc61a424dc5789097640c3c90b29a24e639472ea5949c8c510d264710cf24e35c4c94f13e0e6254598a72665789092e30c6254d10d2164fc9994619e978939765d4b28c527a7985982da4cd852aca9a423143c94729a4e49b89913731d1f04589d8cf35cbc8b34840d65a8b349c9b89525e3dc518eb29a2ec4bd750cf2bc6d89913702bc594ec9f93708214432879434614291326743491f097204ba8bb29242cc5086a5e2041dc8f19e2acb08990994e43291f0db50c5f57530c32c618b321653c3b85aa1a2545d8c529a2bcf3055861a7247d2751c4fc1acc319e0c3484b994d10a9790b13e19e5994f13f36c5794710d4e432c97976848ad2444e4a993f09d8af434204b72161326387f1861ae978bb15a93859a7a18a998f35140679025f4a48979763b8ab1369094713232c6389094f2c64fd1f03ba424354d08fa9eba83cd212c64cc8f8af1764e4a68499532fa2ac5d922242ba8cf18eb989f95a29e5249f8791b6242a990d42c9ea620c52cce90b292f30a4fc79a92514b689f94930a8f893a764cc4249d93354c9c8c527a40cd9))))
(br 108
(k 9 26 0x4948384493d10a5145692f1ca18e2b64f4ab0d63dcae8b19ca2083996348c58c8587311e5e4ae8d208251483a722727489c9634dc92a2e11231d0904944954531ca493327e2550b31a53c6692f2e24f4548ef09f1ee33c5d8771123023dc584ab8f75152531a13e9d8638f32829e94f08f18e2549f963335170bb27a29c4a933146604a09ca0c74f45d92528e28c5998612545c979ae25a1ae186968a59e64ecbe8cd45c2c28bb2225ae295d3023dc45d6326666ca38c993d3944f45d8c748c8fa4e09f2cc4bcb888598e11253d1f2a648c42976106618619ca849022820bb28a4dc59a7a91893b42176998791394bc1d222d235c45c45d8ab1ae6294d17217f20e6641eb026141897527292a0610e11615c9292710a0ee6180ea721864084b840b0259c4a9391d21eca698a1027ba2e0569168b93311e54c618a315e11730d250d727c22e9693b5249f8e541c1672ed2d1ca2cca19330be494ab15324627c47c48cbb2cc1dd254241cc54c438ad2ba214748d72eca793f21239447a1613945c4b94710a1cc4094b1373dc9991f24a22e254bb13923c28a5d844a1225d0b1171068389282e92a61892a066783148b2c63dcb093f1522b4b8941206254cd24418747cb18f733635c9c8f32822e55d056a16938baa5a2bc49d3f1864bc779711ca19e9d9933522544598d2fa1dc2089129a818a718626466896aa64f456828eab8a32a64f50324e4e4778e52ba638aea3e494b08af48d31)
(br 116
(k 7 24 0x14140c26ea093d2b68b881a6652422eb8a4a22e8f8674a92e49192f1562dc5689f27e47c548db1663dc65a7a33c6291720445d2702ed454f46691742c2a649c8f9493148b93f2f24888380b94e5171321457124e534c098a206a29491022fe858d8af20941c965139505911271b61547b8af2ea4fca69852e23bc8bac217647c6194d28a23e77877a4a4e4978a0a4636c5049e99128a59451139244bc97142454d31)
(br 152
(k 6 24 0x42c7b8a329a51c9795d10348cb88ad0b92a65485ca3e1764885d497a42e28711494945a8f532a3940a63dcb94344347913250579)
(br 76
(k 6 26 0x2462b54114e40c5950b15249c8b91f14723e21cef1b6214598a914958cc692727230a9189384a8497120e40c8bb02394798d70825e462891)
(br 160
(k 7 23 0xcd42cc71de939c51664cc498a718633c49d6525e1762bc5b8c31b628e63975166918a4a4218e7a9451271970a4a1a85885a9e5b442c8697617665cf726642521123594654314868af18e5b49ba422127b843aca10e6b87b99e4f86d95f2664bc66995246a386da7a21aa29521ae45c6550b6a42a4e50869124f416735c478816549b9491795d4b69a90cf53c758f51ca9094518683835c8940c584ad8591ca5147a9912da9c925)
(br 200
(k 5 17 0x11f314919271ea6848684f9122cc224b50892ec618db0af1122ed232446390d04a605091025949e94d)
(br 158
(k 6 20 0x2ae1943d91241cc494307255c568a724a7149f893851943224a293727e30c96a8e2c6a9902176728448f24e4a692f)
(br 178
(k 5 18 0x5da123146b9a915a3cc40ac242c7126e40c8391f24a21a28e33448cbb12d634812c63949c9122862092f)
(br 144
(k 9 24 0xcd1172eca90914cc928848ca3d42a49f14e152838978e212a2a46589f2c645c830a907b31c7b9270cf50c558a71664bc779331465c866899972818678af35c45ce506b9523c8f321a0bb4cc6b8a1b0a49c7b87921a31c9288fa5a1729f8799ca8582bc6399e2a45192327c429271261cd0b14e4cc558b50a318e45c559961ee24c538b52662dc559b633423e848b916e3348325e0a6b78a91094cc8594333ca68ab20645c42c8498e08106242c8f99e5c8b18d0952ab8a710915648833d4f2867b845db30cf254cb2ec33248c978af20e398a721a45c7b88517672840d251226948398929a0c72a50d1ea9c8668548bb33cf326c3287f26e4fcb79990d636c3d891156334518cb1263ac33caf13315d42c5190310e534bb14e216728f535c890b1a3e19629e8f98524e50ca904f9432a49f8431561542e52d12e3350b0b91769989d8ab1764ccf70f222e47cb499b19e0a92ac5d8f730e47c358cf12e8594d24615e4f90320c47c4952d4bc31c4ecb09522aca593f0a94b45d91f25e435711251529c82bc4d8cb116678998bb21a5348b94b0a94b44f8969222669394319a4950b35cc5)
(k 8 32 0x48c6150d1e64ec2094922e0a49454242450d19a254778db1ca31c548f50e49d8411e640c5cc83a2e0e2534a49690323941e8b506233c3c8111092a4d48f327640c8b89b1ea1052d02cd0921a51c6d8a91ca31c391ea3cc9d90322e10496b9208499e21c77a461047993b29245d6111f1394b58d19d19d2a48692d0623345a9751ea534255c409123eb887918e3945493721640c9d8f322e63420872d0883b0208f9251de36c728c721ab88659523cc85848b1a2dc6693b0e41290322e044c08a220418e42c8f8ad2a65e4a395d2de29c679611de1cc810ef4cc4a8a92c624a8f98d2ead082d45d87a634488a24fc3d49293b122968a3a1a27e918e51475349c8245251ea5d46593327e18e9694d21647c5689510238a123147992f20645c89)))))))))))
(br 166
(br 116
(k 9 26 0x4cccd6154515e5a4a58c34acab98f2ce5ec4ed391014fc509612e214127e4e498933146614b316e30c6691f42427295a9223eae89c89193e8384e9b617647c618cd12e2bcae94927e97830c858bb2cc6d91f28a26e95a4e066a6e1455c4c514530c47a462bcb495d2922ad0311f3021474245ca622626789d112644b094108248c6292b3bc1cc53d39256246b191f2c213e4ed3d13752c3f8579ee116658970c32d454c4593d2564dc4e5690af58c4e5492063bc4a99a16f2829ca4e0fe5ca2e1614ec8b2e636c778cf25e1a44b93a2065387f13d30c9884f4a7986478578c34243dd7d0399666583d08f91e5184b96e2663dcb190b2561d4b509d12a40c254cb18a5d89c8979032c64e92b0c52ed2708baa62c68f8c51764ac859031de6684249519e4e44c48b22e3bc4f4b52021764886690b2847b84f4cf2bc2543909522419cb713a0ee6583f86692a30c4b88b3144ccdb0cb2ccab17107a14c978ab2122d4519330d233c48cef2e521)
(br 108
(br 128
(k 7 23 0x10959c6194f31c9992b27a4e42ea5d8a31672cd0327e2129b8a718a4ed2310918e52c4b8852746b94515623c62c4cd2b16621c2625d89d28e60c3c88f1eeb1848a121042565d8c730c18663a9e2249d86399e4fc31cc289fa7262a3e11253c9585da5e59c819412c24f5490c72bc53c61895a7a274614c50c31ae4fce51432964fc9d94914540d2f13d31c33ca79ee1531caa289fac635c9d8a0ad26145054923e6049515728a31c9591f5c517)
(k 9 24 0x11b10324e31c6b88f1565242ec678c51865241425da06394638e39168d88d926a089383942acbb18e938cd2e252d4119e53cb59372468b89792751c27a56d2309153c9b8489236046393311727a3dd2b08739448c9796f26e2e248d791463354104c94145c3349149c22445d4511430a694b293745d494e4524c88cd1ee58c938a4a56d084fd170a0a925c434a36b085bd1704aa46524b59431362ac5251b0f74ad411496a446d850b7a92b49370e529230d6117231d2d0d717649c478c7172858225470728a131d2712622c52d3310654cb883dd4548c4f87292213d504b3046ce512a4f4ca94519e27d411725c4ef17561419aa48ef11659ca989f26633c5c97128a9d893872a364f52f053d27524c49472f21765089f18e2e46695d28a614b89231442e42552342c2c2938c74b5091790f64f40f210b0a1452a69587b6444f56d1396c41cc5589526654c9b92711e2e48d872176254728a498a48884989272b4831d4923619a8494508a4c8690c727e52c8d93d20e19e3c8951463dd71083ae25152d2168f854c7293b424cc90315e28c998a7976ba8a3a5e47ca985799a18e5c828d7119acb8f748c54d0b0bb0c728c6792f19a42c5bd532963dc9b0cd2e2b08a9a5a23e4ec8595315630c819a9342504b98cd5241768188216f24e81a7a23e2124f94f32248c209de57c668622acbb42c2c885a9219a2085d10b1ac3c9612a65c4728d714e52c978af1862e49ea560b7976728a9ae258ca485da3e57cb0826cd3a5e958939ae0ab254cd1031142eccf11e2a65c858d530f62ac679a72467782c6afa82458b095e1727b87b92331c15f1dc918c32562e47312b524f346d31))
(br 128
(br 80
(k 8 26 0x14127a4c49c9092ec4b83b8c51d62644387f0f229d0d26e4fc4acc526248c1887905e869371320f48493d2bc4285d83d95e4589d83b9865583b86195e1e49f88b15c0ee27d0d2dc2bcb313f23e27ccb07723c44823d1735c1e45b8ab3942426182aa1a0e6658791164fca98771365149587f26e314db08487f2e22146282ca0647c21a2991f2545d84d85da9e1dc1c96d2869089c912918970d652c43461a8e1215b53d061ada55c91a2e2624fc8f94b22e8586d94751445c4354b3125d49e89ca464fc59d1f292484858894acc7)
(k 9 36 0xa593f12131cb994f13e5844a90d2864bc908db10a2dc2aa1232c424bb2065e523008948caf53d891b61e465a5a21aa388594b28251c9baee5b422c8194927254c4789d1664b49794b21651c518ab1b69d89713714331c558e51765b49197912e2cc65a2e0852dc388770fe4dc4a8e52060d65d89da5a176858146579032257319651c4b9ae12f21a4e9730a626c858950fe3dcc50978cf45d450c53ac282a796721a51c6b96d28621a9d8b396d2864ece527a524a289713b21a4f4a4a2e52c48ceb1466188493f1b635c3c8eb0d72bc2ed2f0894b44b94728a4dc818c52f22cd3317501b1066d90d16e4f44292f21654c9994b28a35c4b93929298822430c639ca2cd392661669f8312a65a42cd4913f53c2926392a14f30c30d492a622c9f8c51962ec538b34b42ec9f0c345c31d310cb4851f04589747c9b89f10a5c44b49c95727e514a593d31c2647906218e29c9e953262504b093715e2ace51b618e4bc9d8871163dc31cc52be27c9b84ca9e4f51708f98645c7103098652c7594516e55c624618973149893f28e594b89610626050d1761372645d94127a4c54914542c31d692429584e44c9434ec2994112a25c758968918ca1dcc32c24c4a28a0a6e1862cd1f14942c4847589b9212bc919311ee8683b8b31b6275090db1321b6289462065585792133c30c17549121314848a32ec33c890af12f28a5994f03c8b26188512e1866d82993e2544e4bb1122ad2b1490bb32a9086da5e26498844a5a6b84e89f09723c299450bb45ca089f859a424e4a2a1a2245599607712e2aca296130c9b92d20642c4c83ba3e35c8b8a4a5622e5788939491))
(br 76
(k 7 21 0x988a9ae20b2ad97320e4dc8f8674e4b388928a9189d21a18e8d86d9ca0cf12b4c45587b12629c3592f1de1ca61867a923088493a224b911b21648d410ef1ca36c8189511628c46c5599a4ac830e51b619e5a922142628d7)
(br 129
(k 5 17 0x176504b198f2e227c958db0e623c50ca727624c3c92326643431d39)
(br 139
(k 8 28 0x9d0c21e4c713e50c938d721646c448e511f1ac53c4189f1ca224539ee908628d7104665651de18e18a6b9569c8e513947c1a4bb4f447c891b942c6657d13954c314792360f25ca4227ab096528423e52431d3d13d2162bc8d9b92ec6d879484958a493a33c4858d0b8a427b9655a42429c8af1d62e2958cd1ea50c9384b8bb1d63d4728933dc8d96527ad093705957113a38a8a13e2ccb28c74b414223ea7ae2bc82744bc8f8d719e1ae6287b91f2cc3145f1de908a12e41eeb8a8a2e2584858d71de2cc958e54b4b287511f2be6848393729249cc0af209f1ca908d725a2bc8d8ef25e1643b88b224668db12a4f4210cc95748436d0b342634b89372ca1949594513a5843c92d2f23dc510ab2442929ea821ee8695b)
(k 9 29 0x85a6233c998591de47c4f97123659c96872b1a48c16a8582d50b0c28586931c42d6f19a30c4f48f9e624c97a920af31c7914112f524a71720f24f4c2b6a0658cd2858d23e5c4389b54cc3cccf1ee12b4eda1034a1633c9193f04a144a09b93326242c8794343dc18e5ca1622c5787f18646c2e4d712f3ac6698a1a13dd394841862e422ca998b2c29e9a118a4bc8f96d19e90a0e09d8f342c47cc519e9087bae230c07f42c9c8b323e5cc61a4263947236266434ef3121449d2ca21a48c31d1b19e4b48f8c520ebc8236629071caa48b521a6d43492218714e35c5193319e0d27b8c3a3e1ca3cc6596f07e23c7b8a31b633cab0c71fc3dd392464bc2ed4115e1964886399a1421726ba0e3bc2ee6ba36908951ea4486789f12331c57833d2f23619a4844e89f19659ca7866a4e2366390b1ea5fc96a822e62829392d30e56c388c6a36b086395348c41ca79b9296144a192726e8697624e0e652c939962bc42cbb26e1c4ad91f1de434dc95d2364bce50714e41af31c61123145470cb07b9968f94125e2543950b0b529c23c274cb0a61fc4a8349ca9091b0729965584595e51c1ca3b86513a584a394130c49d0d059a8210a28d2325e5144a8491564341dcc328e5d84a8e513e4345791226642c9192713e1fc978af28e6d92209519a3987291646c978771b626c4b87296e166759471de11b29cc30fe2bc4f90d0399432b61bc9b93116647d0b12123e9191b2721235049f31c0e66384cd1b3bc8f9231664bc8684485399a47c8587510b31c86a4214149c7784da364bc6191f28e3589391b2464e4998932965145986391b32c7795b25e51c484c312224e86b06266484a388da1a2cc4f851cc748c4888d996242858465d9422e24c4728598a30cf1233dcc70ba1ad5c5810a7394611a12242ec31c8924616441a4218e0b46840ca38ae2242b099e6241645105d98e728ad90e4e8a12e509)))))))
(br 160
(br 116
(k 9 32 0x5d44f99625c7792f0cb1373bccb425752423dd1b13e53c918909662422ad0b04251b3bd2f2ec9f84f4ae94946d65033c834853b123262a2898a4a176a3898a564e446c2257540c4fcb290328a8088d93728a524859392ca4ad070b32028b82129089ca4a5849789797646c6554f28a4c4cf1093bc95901206578999b627a4949c90128a23c998971162bc8492127e5d49d89922e36c7b89d49c3dc425211b64bc3f8a315e2647792b20e5b85750321628c4c88920e4e48493b24e23c9f89f1de2046d8b722e568144af0af877a6e4bc4392709225ca9a36102919764ac5593f12a0ee22d31163262549450811125c5251962dc2ec54a1627a11b2ae4953d1032544dd7d0ab42cbb0832a4424b74849c87b91b14e23c568810772ac9294912a48465a2e6689888397652445d2520249c1b23b8851252044b8cf27e16c51a36202578ef21236c4bc9292b15640c918812cc58c2122bd3d12a5d8250724fc479390db5d451a422464843b92b27245c678af1de27a3bd09334c312125652c4092312e41ca78f710656c6188b8f74f4978bb28e4cc15e57d632fe51c3f8cf27e45d1b11719a4ec9c92149c58c9e89728e27c5d89d13d49c6ca162e24aca98c324656ca38bb13b42d25085a56a28a4832d2712654cb2a2e4bc9d9692ea2564fd452661964ccb89671b64aca9873176918c3404c5)
(br 132
(br 141
(k 7 22 0x3343889d14221c6c9762546185da8e1763645698e18eda82ecae99a33c6185b19624e4dcc70bb21c38aea0bb3bca395d5c43bc4989d2c25c4b28d91525257b05d99a5acab97b19648cad92f15a51c6189d20c5d431d3d54c264a9a8a28a9f8678c31964881dcbb28e41c17d3d2c22b43588118e1862eca33521c431ca10bb32c5249913d2a430cb73943940cf58d75296394a9976244af97f2e25f52115b0cf4bc2dd372c2176989451464850d)
(k 9 29 0x40454a7a638ad17b2bc2ac9d0c722431cb72fa05331ca30c736c6855d1431fc5d485a8e52c9f8f70af27e6686694b14651c9c872a022be6d8f72861bc3f8ad15e9986390113a20c9b8e53643942baa18cb16e13e5198e274bb1b527a52c669331b639431d753bc0a14f4bb0930a74f44489d1ee0ae8a24f8872ec2757132c0f70ae976b18af4dca79572869e92d2fa5fc1ca3dc4095711e1764fa868593f0e54ecb884493a63a421332ec598ab19a6784846c8ee27a1ca808cd0ce2b45d97131c598db25a3bc9c93f2a624c5396719e2de8395b30c2e2908b31b63bcc595b29e4e4549370d926e5d8cd4bca28132618af4b4838a392227c5989095225e7b858d2d224404db1422dc27e41d2d2ce524508bb286659b518e1229b8cd2723950d02b4388cb1de20cbb49c6189913d364ab885a964fc9d95b26636c978cd2a65c45d4f712629c26e2ea63a4e21c7b92f35265c6d9532e22b49ea0233ca2a622ce25422cd916712d2de574c89610d649c998832a66c8cb1121468688694229e9f8ea12a2e8c98868ea4fd2f0578bb16e4fc7528a4cc419ee0c71d521086a8e4e4909312e2668489b62ca2eca910d0a98808e60ce54aea56cbe93928a5948689d31c9f8eb0c328c364cd05f1d62bc6189d27249cb708f15e2cc5b92f27e3d4f70d929c999321ca514389651422245396127e2a46d86511e2741424f94f27e2ce5789d2ca1b64084fa162a66c98e1ca484ad8db32c8387595311e51431cf713a24c858a72642ed0d21c2b67293f13f40431c5b9ee152869214ec5d4262ba89b3dc2c8b3aca18e4085493e4cc4dd3f0a915b654cd0a38bb3350d0f71ac3349fa5e1767a87b90d4842054533d23))
(br 128
(k 9 31 0x28e56cb28bb40c2c64c9861ac4396126e5ec59863aae3ac9d93f18a2963642064a93f31c57828d0360c5246c9ca2923653d13d30d271ee186152989831664fc9d88936c4b4a79570872ecbf89f27e315671492625b8514c509505e394629651b612a9f89fa8a53cc72763ac618f72962bd2b12718e4fc9714535c59d3912d0a9952a298914652c8188904395218ea588f13e5bc21d0315628ceb16e099152244af166918d7021c95ace5490314652c598db4ec5a42759930c29e3ad2318a5a47b8971ae42ca294b27ebc89189f25a2844896f0d652c6b8c30a25c47b9761caa4859ca595f31a958b72f65bca395727e1b69b89d93f3066d4bc9611ca56cb79472ae2dc5d8b326e57c499ee40c6b8891469c82dca9102244bc92317930c31cbb2fa5253143449c628f727e18a958db25a2b49c8af4cc18ac19731262cc5184c94b2ca284b496f146618508b32ec9889c90d14e2b4599a716e60c4393718a918892923652f0a4a4e4fc449750a93dc9194b1b66587b86113b04c9a121c434af19621a4aa5a51c6b9525d424654a622ce4bd69054a069e891097a4632cba9692245a46b27215340cd926e524a599e2ce16715e27d2b1265bcad863a06a289c9862063589702fa9ea585d4d9050cd92ece514f10ab485d956524ad89d10336cb7a5e25e2bcb188f3dc1acba94515e5dc3f88b2c636cb995309540c26cc335c4dc5d83dcc518e9584d92f0bca496629e30cad9731125bc538b31b6ab864cc74fc9e81392752f30c448a912f17c4f55716f1bc4797f13e5a4458ad27e35c599374ec10a2965f54527e2ac478b326e978d0ac663c9e99e1b60a92546da9e1ac9d8f727a918cb13f0a15d4448910c72a44e8ab0ab186978548c318a5789794f27a2b4579393943944a9ae10e27a359961662bca29ee03a204458cb1ca2bc22d3d2c648c4a8509b22c2559390cb3dcbb49d17)
(br 108
(k 9 32 0x2e2a28351471a5750c74f44583290626ea98812ca1864e89ea564fc4c4619ca31a928254ad24e5245492b1ca5bc39492a7a1cc488931064cc978d714e26e1164b49b9031ca5589ba4a57c40ccf13d21c4cd2f246206a289992318e5cc9595b16f60c2853d2969897626228e51881a7a2069793f25661867b3215e779312da6f4619b118e0145698d4f4af891aa627a0a9ad2921522465689e9de5ecb089e98e57ca982d9374ad75095a7a998b7afa5144c4a2965149256515335c44ad3f14924e9299a8d8958c310e33c30ca2a063944f54f27e8385793119e7b8928a48958c74944accd1265145152d2be4bc918af92b4cc4b55327e6d51b13e30cb893b29e2ccc507f0de4fc1fc918f712d4fc9398e23c24e9295d26e4cc9183a89597698859a8a256af93e292a78574ad2c62accf15d27e314bd8812ce54c9399a14f4acd71273950b103256495390a7a6e59c53d2f13748c21d0704f8c53dc3357125e64472a5625ea585b49599a17c5989f1ee1274ac6789f2bcb889d17515e126bb88313a6b85d9ca26e20e6b9162da6189bace166584ba9531ee33cb88a49714bc95a7626e40c8da462aea7a7a07b3dc3149592219c9793d12b49c595390b89ee52c4393d31c31c9f13d2b430c46d3d25e3dce50c30ce28a0c9ae27a4bcc98190671d4bb16724629e41d4b27a4bc7b93933d2d0af27a27c40c499430bb21c678409866b86b99a5cc5ec9391b2162926692f28a958a29ee19e5693949517)
(k 9 25 0x1ae38a7295329e4acb18c515323627a4ac9297f225750638d285858c92912394b888126eca8858e56a430c44afa6343ad5d0f70cd42d910ab10b2ec8dada2369984083597642d070752663951b2ac4f87310223c598cb24e31c6194f0639ca224aea160e549d5f0e54ec46d2519a13d3151752423622e2e8c3122214389762c64ccb499a818618b18912923125794f2250d0cf1766b86ba0e1c49d8db14332d3d1ee1764f92b16e0db40cc70f75a42f22dc1689d0fa2046590626c3b953326574958b70fa5f5c12d21c4d746c868cd1793124b48697d2d28584b8b32064348d90b19a2366792624415f2ce6ba7a1565b8c72763340e253d7933cbf92b1ee5a43ad0d1791eebe88b8ab42c46c8b92719a4344096919eae9121562e68b8ef12e28c758b31ee27a6392b16e12e292aea162565e53310b18e2dcb694326e4f52713709d31d0313d0679764cc33caf2fa2dc51ac621c4f52b2fe57c499711ee31d1b5d45e49e845c9ba7a5dc49865a0e27c4f4a48411745e47135c6382bd1713d35d4f0d729e8582f85bcd733d0d11721a27a4bd1b3ac256434eb0be7b842cab49c2444350b2864bcb794909f33c38863a2e5a49e8859892566d44887126eba9712669d98a54825e2ac9989f4ec1e9370fe494be8bb1ca7b825e62a1aa79271ae3346185589b0f76d4cf20e40d3916909f3dcc48811662dcf5)))))
(br 128
(br 150
(k 8 25 0xa794714e55ca193f3162e2b0a464ecb78ab28a4dc7985d5272a685828663a46c18a7a5e306728b3a56216a58568a390931c52d531e653c449692722a6918a7a5e10e95a3e0eb48c9e94b24e5149b8ab1ca50c958cb28e4ec679ee05b9464ec978f2424b49613022cc5d9890a318e428629020a6658bca96102188c309918a1e4c58cb05da125a451916394610264c559c4bcd709d98a7b8f321652ca384398e18e5185196e1466585844c98a24ca38b718e224792a50d0610f23022142c9612a691863a122cc9c96910932c548638a9314959b613d49c6192f2a64acd9)
(k 9 36 0x53c8ba5e51c85885ae66a4b391f1b23a49d82a4ab13b13f19e30d2f1ca869a930a25e8f95314331c35d0b30eb98af29e3ac4f88b1ca31c5196327e40cd490b2a647c6ca8a24ea388f90b5d447d6713f3a46da9225e2ce8b90b6444bccb94313636c27e53d1f13650cbaa92364639035c41ae0952f27e42ca3b12189524a98b728e9b8ad10b25e95849d5f29e35c618af1ee3acb18cf27e0a145d431174dcb3861a064ec45d570bb42449c818cf19636c5b9b327e68c5197b2e658ca59672866256f0a485f5148496726e624ab93f16e978a4a8e22ea982cd032ee4ecb78db16a63c658c7296b8a7a1564fcab9452ce2a45191f0c54bc9b9e627e9182868b8cf1273648193b1b63cca395304ca4e2f6c491748c45ce91574253d21a18e49c798c51d640cb194b28e57ca79234ac48d7123ec0851c729832562129d8c51ee93854b525e4276849b22966446d8f72ce53d8912b55c4f53f26e33c7997112729e52c6c8c30ea144296d096f2865aca79752cea49791b64ec4ed372e25f5172a63a445d23584424b18479ca27a4bd2727e50c59cc715b66451d6126e36c424ad9611b936cb692726e4ed2313d0c751d0308499ea98979e624e5152b07498a36c6782bc819452964f4a91b629c1d85735a664288a11492cc5db42156c28890b1a6e2bc2b93b35c5682ecab1ee1e5271a11ae284e50cf2d447861cb18f71caa289e95e26e6d8d091248cc70c713d3644b8892e64fc7b9850c749c4acaf1ca24e5689388b35c33cb526449c6b8b0a8a48ccb1450b30e51b21da5e0e6a5859a4e5cc51563036cc715e4c9610b23c82653b634144e912f35cc345d39))
(br 116
(k 8 26 0x2e2494a19791c4458d4aba654c59912ee56ca48970658cd25e24654ae236c449852ba684364a3a9284828d25266314a384b98648c6696315a644959022764ad0b26e142256408ef2a65e581050a2e4bc6d90b2464cc9b99141c5c56d14753c0a7a3e38967116104ae8599025b57128656ce09811b65a4a490b26e2b495a8a15228a9cac22d2514a4a0624a25e7791746c11f30295a1648c8191b0af45c9c92f048d454bc8f89da2e58c48d4f24ab88334812764bcb491f14240c4ad8127241c6d909109494204ef51d3d)
(k 9 31 0x1251250959253dc5154b5c41c5d10c726472a2e49c998d3a3e2ce7994708715624c4188512e57c478592964dcb38d720e2cc52c62a3e3cca393324e5082a5714bc27d8914613b2922864eca58d0a6e5244093f33255ca132226e4f4d714926e664ab8f73224952f45c9983bc97a8a9585149b942b489293762cca89e92b20ebb84dd232962567b895ad23cc3c8a328e64499ac62725c497ada53c2c225e50a7a5151b08da922ac9b80d7205175256130227e7b8b09a1322a288b99a19aa38c8a5e132918a349c969b21392464bc2e97524e644b9236818a5a164341ca49427693a8e52c3bd332fa1ca8d850dad176af88faa6c086ca5a3521714945933a395231a714b494be91b332d884f49dbb26149f8792ba54c549a16244b52f21a13e4fc6c9811de7240e50d1ca224b907bae6274419971729289f09f9727a94321a3945d8812961ee2e52d2661b68388f95221a8dae253c4348911b24e5ec395574f47112f14631c9c8e50d64b44d8b3a1a41ca18919ee4ec6d9750f72646ca8a2c6176a38cd30625e6c8db52431c778b3152286969532b652ca785d9392ea4b4c194b15256ccf28a5245595f27a0a32be52c918f7266a39952ae4b4bd98510e60d270db41c2eca3a1a0b88c29c8ada4630640852ccf1b2a384094e1ee86a760bb494918a3a1a8d851d3d3956105d89f48c5850d24e3942ed2f112494ae94927a605910a59761bc4794f10e50cbf93b25a36c9f87510627c24ac096f0ea2a4418f714e53cab9271324cca494b27e48c32cdb204525911613942a54513d58d0b021663aae47c9988b19a2767788725e928cb16660c29cbb2c649c49ce505ca924947b0c746c2ec2ed4743414e8fa8a28a4bc5d98121a918928a98b23949789fa3e49d3928509)))))))
(br 154
(br 70
(br 116
(k 9 39 0xa128c4e43dc186a792713e8a88b0da2425791b0fe508a90ad56449ca187d0492bd311272e4c71221865649389b08b87f2e4af2622b43088b0ea2548a8a30ad881a2a27c108951161cc9e9470f2988b90b92365087109b20421d1f0a3ac246cc331c5648f94b14253c938c313e4ac7b9472a66c4d093122a1dc4587513628c2e51b2442ac56aa213121c618551ee22c4889b236919b215e46c4f88b24a4847b91524c24d072661066950b0a340426c8b94b26e2ac4b93323e46c1286120242c9092522a1d49e9070c3284204a31121dc7b88b12a538638f72cc1265c9571ee5949e88910627c45a2e4ec3895e1723988111e0b920cc72a6242919312a21d49985585795a8a88093126648c498831f431d1f11521c9284cca913e838568ab2542bc5c931116494909360b912e1e43389f2021f4a942c5445c9710be4f44587546c1729890112225c6c9866784ec938b312a4c4ac98e2a48396e2a6186638579526d8618ab26e54c3c8f70d222cac8972621dc448b718e65846d470b18a920c46c41a066392f1124cc4984197208f9b2455632aa53cc89331ee938aaa4a186918418a933c455210d915623e348932663dc458cf0f226c750b2206204549220f22e44894e1154ed070559212a6b19372aa3bc5c8c70b25b82e4832a233c4589142c2c227e20463a7a57cbf8950a65585912222ca78454832dc619960a9a768a9592c64cc538b712220e9092f24a49c5ca7220646ca58f712e22c9394f0b24dc1d4c70912e440a2e2c24c44a86713631c9393708946ca889ea422368188da0e49419c8aa2e5789d9631ee0f70fe579612665dc309470d62244b0c611b58c8316340c4c4b920e49491822e6395622499a3e08958cb707f42c2bc1ee6c9564989984196e93824caf53c2045c8b20e21e4859370422241c8931d4144910d90fe47cc34accd)
(br 128
(k 9 27 0x2443646927a104388ad30c30d592421963b89f11604936421c8b13d40c909491961cc868519ae27cbb0578ad30cdb0bb1d63dc518591ca22c6c8c21221c86c99e13a35c2f87511e4ec559591b63643e84119e448584cb1462ec5696609f35cb705589b1d630cbb2541a46c89b16e16e448eb1961f4988b32b23dc2e92112a33c8114b25e59c9e8af12a07f1cc454af0b223c5314e1f4408692424ec43897848d2f12a9591523e176b388f14922a47c8b95310e2bd4f0bb26c49d3d242618c34bc8591f13e484818a711e21c9993f0fe3dc7289d27649c770579b2568618392cc2545196e22e4ac9093f2663dc7287f11642c989b62241568a88b97627c5792f16e54cd728433c49ccb0c32746c8f207d4dca989d14e3dca28d25d8a2a5e1ec4553b26219e91898a4228c0f65792223c1ee20caf2b44850b13d4ac28c3c8f72426585da3e0438d232c9f88f05a9e886a5e2742084f1461e47b99327617c90a4e19628a578a312a2b49589d2e259857ccb15a2cc2b51f11e2ac579d613d35c579372a61669092b2464348f92f2dc16e2acd736ca9)
(br 108
(br 152
(k 8 25 0x2e6434a88734bca58970ab14e8197228c1534bc2847746c4d8ad2b221aa88ba95940cbb10d0bb4bd2b12f1272ed471530519422bc9395926e12a568872ed150b8839a3648cbb11e9e89e8b947c2a44a92b11e1e44b93f24e17255a1614212356cb92f212a49c51a3627aa585652742c729470b915e95843a3e2a62bc8184f1564f4b889528e2a51531c1561e4518af0ca26cbc93d29e48d2f12b12628c9513d31c4354b10d28ea1891ab212a8f8638d2394c30ad1632563944889f1465649395d2bcf70b947ca49990b90e52b1ad6e4a38cfaaa56c4ed7d08e574938d0a465e4454919360c25e4ad93f28eb889595126e3bc9f97928e6b4938a95846e41cd714f40399428d8cf23e1bcbb13623c4b93f24e29c818c71dc0e64d8aa98e2e491863a06d3835a959754549f9371864bc939432aa2e491a9e2c222a5450323eac8af8a1a567b8b18b907731c418f742ccd)
(k 9 28 0x152176254559a922e49c6b82c661c952765944b94f1ee0445499ab889b21a42c5390227c578618050672c62c68d8a926e06ac48d0a3e3dccd10b39430ca290e17606ac49a313e4ec4390b35c084a71150722f213472ae2578309b10b43a819a0b56313e4ec8f90b2fa53d71092664e6899852434a292718f17146c9d91726e49c85ac22a8ad899ac624ed48a71ee2a48190d216409420bca8a6393a0cd18649cbda3619c2a89f1160b42ed0d10233c3c8f71ca194578578a72563dc9990b23e4e92224e14f302508491164f43588715e5d8a22c21022964cc979455cc5097b13e40cba9615c45e49b1122669594723e49c8690b08f99a45c85975142c08bc90e5c86b8a313e4ec5685d90e4dcc094f29242cb38430aa2045c4cd45c3c9721764d84f4a29492a62acaf8ad22e5da2a22e2542e49f1525547288a98e57853d150af45cc308599a45c1c4ad0c72bdb10af19a2e53315726e5fc818ef2be2bda103293b1c42b50b30240c548e50a230c4885f161176156668af0a235ca597225527145332554b393d4bc45c859152965947b84912a172c0a1a0712e420ccd1868fab22760c745c5c85ca1a438b9a5e40cad94734225e959330c728c9388aa460ada063890d2660e28aab2053a2a1452b0e250c58d7914623cac895a764fca395b14511e2a5332aa12b455230912e49792733431c548c327e19a8b95925e8f8568a13dd3925695a3e6b4d889b19e57c478c333447d7713e27449866aea52c538f727a4bc5143865186d0e66695529616c3f87906685d0b2b19720f253830d0327452c9113f0c747c8b46c59cad10b4ec16340c2ed2f19e3945689f2761869e8f348c8fa9e0b92ec5151b1ee868554142b1a565dc86a362744b8b926e4fc978ad0cd25691838a9e27c9d8e52725744895e13d0b295e668ad21a2065ca3619a9789327653c859ae0338e22287919a2545691f27a2bcaf94b2664bc6b8e556551))
(k 9 28 0x2242bc2bcc753c8582a8e52729391b0c73d422ec4a764c42ecae98e1965d892196bf87aae235233863a620fa274439152841fc7a89d0b225c498a717c1225d91611f2ecb70914ec3ac7a93e1a13dd391390baa367b95e22a9985784e976938538871226d85585f51f4e4538bc922668585313cc3343cccb0ab2450b2a458c9986b24a24c93893a3e3dc7a8e23ac519521f42b86b26627c8a89316e42ca88f30833347289b14e2cc2c8bb3322444a90222a1e67a8f215e2ec4f8578cd20e1dc911962744799e0c72a64ed1520e61813a8f9310aeaf241d5b4bc6384e92b22ea5867a662048589288190d18e989675442369799910b5448191f0e44bc599812063ac9393f2c62a4a8aca0cf21abc90b18e5c5750cf5841035448721652440917296ac824667a06434958d714e51c9992722e47ca591216631c8581cd3122e47c8d94b152678811ea3c8818532161047a91711241ccd0a8857820d33274638bb32e21d4f14f4c4d08f52f2678b1863af224c9d97b2e68f89b063ae229c3485315649c274bb0911745ba1626613a5da361565cc53c3935e1fc3d89123e29c7a8252c213642c891de2a42a5790bb45ccd0b094d274a99a14e4152678ab14e42c939171de2cc2a4bb13a4ecf30cd2363ac13ca58b8b3e1766681c90225d5111219e9c99b1ea2745ba0e11f46c4f82ed1b684348b32fa20481858cc745c9d85da160f619c348389765e49d1422e2a88859e62682ed1b20e23c5b8a104a47c3587f14e24c778b317945c9388ba723ccc3484b9))))
(br 64
(br 116
(br 102
(k 9 33 0x10b24630c9093323e41c9d86390b33c8b89713128a5f4309852ca15a31c2441d83d0c21243e8eab094908b5a42ad210278ea2b4b49990fe5188d92e0931565d94219e2c23aa7e1e5151961de1de4588f23e564a09072dc15a6795211b0b718e48c22cab2c6165152861568b9332b43e89114225c09b31cad1425d9411967b86388f96e1c43b87d19630c4788594623e5d8309de176819070a916933d1707d4549088a19b26c4783c8cf26247c8b92124cb90bb0a3284068a92ba5045c841855972229b2186504ae989172b193b24e5092322e21c8f90b1ee1fcac9550b924cc887912e184908cf08718624cac9364c42c87516e2a89e9314940ea49897136564509212245cca495b18e51cc89070ab4ac5b94f0d2262be8d930a4cc909a92ba55455490890ad24cc8395d6d4644a110b2360fa12b1f4ab14f106518691631565b898afa6c5150cb2aa8bae22363dc8ba8216e14611c6390322e26c8395919661cab186d08b189b96e44826e5149f91b6e5312e2504da8152b495)
(k 9 29 0x730fe2cc5d818445c818614ec9087d2362ec9298e25c5188d88d98e25cda9472024ac9192708740c9090b24a9880926395a3a9360ad1524548d9471169391213e0d4518cf28a1743a9b21542a4524cf24a41c858550fe558a708a842c7d16615c91976988a71064cc6c92512e28c2a8752446d4930a714253c939252464b42d87510e5da0647c2ec8da420e6484490a31842b47907924c4049191f2b23f8cf2eca34843584915a23e5593b0be1bc9f9310f24b4ac8cf0fe15a15a8d9361844548091e638d08c9a2a564b39220bb6549710145c5148096605511758c389016548d9b261846d6527649c5c51f2b24945088da6206130c67a8e23699854a1615407e2ca66c33d332b6b09693421b51b2b24ec4f833d630f285830a5a11b21d270652368f8a12ba3425749691b0aa49c5855b0934ac4ad1f45c929b226690972236404338969761425185d92242c9985a4ad3dc2ec970c33644492a22a0550551630f23aa2a1a4539865145c93b26e1fca1266224968f71162ac859071525b830ca1262254cb))
(br 128
(k 9 29 0x24231c55830c912c22cd2f23e5844bc7d0492c2b388f98e6b44f96a26c454a30938ab32cf70c72249ea9223e1eea492f2dc0faa487229250843835c8762c35c9b12616a7589f1062ad95095afa42c1c9552e26b5310b09964c4790b703c93a23e229863dc59cc70c324432a8a16e45481873142664a593d32a644c295d2e228c09d4bcc327a14ea58b307e27c4393f02a284968b216a1c85a8f23dc9084d8eb1866392a14b0c721a7588a91735c4d92f095067164c30911741253115128435c488308f70254527aa49212ec47c8b86714f4bc9e85527e48c969211ee1e4cf0971962acb09931761248190b21a4549189123e19e9882b08926e9385998622a12221a1e4c31d6c584102a49c590919d650c598c331c2ae4ec3ca2e15627d272964dc8589396e54c758f72624bc8fa921612dc659631ee544c787927e4bc9189323e62d3356418e52c8f8cb0ab21c56c9391f4bc5c52d2c212745d3d0eb3dc98a9213a9095d2b234830c49c618fe22c519330cb3dc53848879296758930911ca5d81144a9d622c5b93b22430ccf564309032b410e2ae9083128a5249694b13a1ed2712727c524cf12232c21ca31273dc9796704f857cf72c64393f0f25244851f0826383eae218e1981c4ab1769894525e28c4888b126434eb08b19626e52ca198726654cbb13a216558524bb4f4a285d94613a9788ba1a3944bd273326b85a9031064cc519452e25242ac1569093d33cd713a3ad3b12106bd612aa4dd2114e504d72922928a99925e5149692b24631c31cf723e5b95208f90d22a6188935a4ec5453d362594369492ba52c9394258429c6912f2444d89e8b313e42c5391f2ce186a58d71524e8f719e564d9)
(br 108
(k 9 30 0x2b215905a49c9791b1425486935c3029d8a328a49c9b05d1540da0ba2a86b21a51d8130c2ec9106c499a56508509ae1ac478509361c44490b12e6845481420a9992c6a486108a244208590e22251533417429889145194bb93b29e4ac96866a2e25a85927032927266518aa0d45152f13b4944cc2a41b51759c0ba1a8a491730e47caa88a9d821d0322ec095d15d042c6d1148725e654998be25a6050d15b2c622e9f87923e6685d98119a4cc554ada062c2938aa2661e52556419a604a7a2e28c5951b32a1749792725665cae92526651d4b043ac257c3294b14b49c518a5a4a4b4978b0a66574aa9ca0b24bca12e43347503d5645f21a23c9795648c3f94f0b2156508618822244999a08725e5d9ae171524cf0cd25c28c9b27e3dc4889f0f229c5992d2541464bc95a8a12b0cea295629c28c510b924c4f8a293657432a5c95f1e64ac47c9f18ea784a94f29647cc309b6c412b2e4cd27a9d84ac33861a9e1ecab99a5743353b1956041a92f1ca2e43a94528452cca8f727a29c8f91b25e2ac334a1224185334bb05d27cbf8f31ca4f497ab20869728d88da0652c2e59525e574ac9ae14e43495a5a15724647c9f9472ce5842c92b25e554b92369282e8a324a614a596125a4ac4951b10365453d2f19a13e2cc61a3e1d44a922a8867853d810afa364955123e22e48c9389b40c5452f095a92a29861a49d0412663dc30c30c7793f29e52ca29231ee1768bac6236498958d71363cd370639563948728422ea49152c24883a8b213f2850b01464a99a5d91208913621c3697623ca90a927c2c66194e12a1eccf0c319e4bcb38f711227ca790b1524e8244c32cd41)
(br 80
(k 7 33 0xb210e6ad0b27665c4194b29e2a49d14646c9890713e31c13d1f0b22cc498f50d72dc31c9b0f51967b857cd72ec46c65a6612a1765a99a29e42c8185b9eaa882accd17631cb90a31763a82d42acbb2664fcd70ea27ca78b310e19a63a2a18e2745b8930f629c8a8f51523c827a47c174a71a44989ea0627a83ad2124a88750b522a3c98690949)
(br 74
(k 0 0 0x0)
(br 72
(k 8 30 0x20e5a84d0aa194438a314e06a17642c7987b134928b535c86898952066ab229c9f952b09a901119aa48678b20aa46cc309f14e33c618f50ee2ccc49610b214c564b507a5243e87210e17630c2eccf0b242cc4a423347b8c202692d1e63ad211ea4ac41cc321a5c861b123dc3e85919ada85a8859515449990b0de23c4f8b314e33c33c9b5cc3391f0614acb93325640c26b8cf20e27c8684102223c7b8ca11f30c859ca0cf2e4f5153454b0b421762485d8d219a28e618f2103544ad28232c3a89d)
(k 9 33 0xb306b96e2cc9d07f42c268f710e26c2666b9762d48f89fa2a0f527c5d98e22a668658cd3cc5ca4213c539150f632c1aa421b44d8c709a2cc5d8f313a504a387d28a678e52a4cc8c315a164a489994f14f27cb08b88ca1764d8a70484652eca31ea16a5692b28e15a3d51f1ca14f1d6cc8931062dc4d89f14f33c7a8a741c3342061ca42394838f51fc06d2ed2128e26c484eb25a24c598e513e206998c71344845d8cd312352eda962362ed6711b52424c27cd713b33c5985109352c568a32563946394925a85851a1aa8817616e2be329ae3128a8830f23dc4d8af88331c1944e9893d40fe4bcd710435ccd0cd3cc5ca42549991862b4a48d210b29e54c8d93f4f43e8f505d8d71364ed211e649c46d5b21a45c5fc4fccd42cb911b524495470e51761949e9492568f8b30544b9484c70bb3dc2ec9d0a8897053c971269096a31c484a92922a24d97256ca38f733c4c466a2a25e2366695a06aa08c217642c19e2ad072e653c3ac729862dc6585c8bb2c6668a7aa60c32e51f0a7972494729271861dcb51ea332989a72861ae2ec5389b2e61e4a997f1e658c91927262b088f98e2c69ba42554ad8639ee4f431cad22e434a4941564b287502090b33c1686b8ab13f42c35d511e65c8998d21563e8a88d724c35c551ca0bb156154928830d64fc4599e5447293e1ae2ec5a84929c30aa88a728c42d270cf26c2a4eb0b92765b85d91b1365448198e06726e4fc8d9ae658b197f2aa104f7083a16c48584b54f413c4393a1724f48d8570d61fc2c9413323947989314e4cca88b720e33c6b9ea0d72d4b09251361262a82a88333c638bb28266826a2a1d489)))))))
(br 116
(k 9 33 0x3f93f0b30f2284a49550d627c4593921c9f9730b54c434a025345b8db49c26ca7ac65944055106b24e9d81c51551c1cc989ee07793646c5595f2d4bb16347cc70730a892e184a695f22e21c3d88f2c62cc3c8ab0fe11e2b4358b324e1f42089b0fe80850a7622a9898e24c538910a122a2ec4b92524247c9f92d2861fc499070c2035a02638db0c60c43989320e4fc7d0b25f448863a365188b85091520225c5c43c947262a793f31c1a4ad0a11cc13f26c692ac5188a84f2a62ec9111728e41ca792723628c2844b92f14649c5523c2844780a8d28f85080eca11a43916124cb530c2ac61831ca149c9692512745caf91f23627ccb0404c726c43849cc71b62aca896a24c31cad14e4484c52726624c31c56a7e2dc969510f219c4dc9104fa024bc498a7276544858a30de1fc9b16622c7b8891964a843820cc72362aca08bb24e0e4c312627c0871a49b26620c4593708728c284b312650c30859156568939126c83c88a9b267845858d731463229592307126c2ac6398625626c089712a239826cab2441dd370f725c8392a1564785906192253838869216484489174ec1223b9961532554f09b14e244890c349c26c8596e26e3c86c4510ce66c8b88916e30c23c6908f24c072989412665948b8b091b2ca1449992b23eb18a72e26449c9512acad061814cbb2ac910925d4176b0a2a2c653848996372639410b22dc6d4692d2224b28fa09623e4bcab15a1e44488191e25c518cb08929c77848903146618558558e228c4487624226e524692dc2ad4314f14f22d0708aa622ac349261564dd0b16329240c9e92726e23c5391b1963bc4b94f1862b5172d4cd)
(br 128
(k 8 27 0x12e2ac3b96a2cc50875a722544d8af10d0a116e654188d25444344910d4e420839242578d2509211364e44bcab09228259877097254378d71461b61c9221d6a98624910d228d610b21b612a509950ee394518591f4584790244b325e1c87927a28cde9951ca114b88770b25a98612222e5a8b72064344d8eb08b2bc6d93912a364890eb0a8a1a4bc2ad1f12f48c2488f3120debc869322484c31b61b26b93d0ca9883495a06b4844a89d1263aca9a6e0518fa578971561420725790e12449c410c21392bcb88cb1a4388b31491e42dc5091f2b452d791272541a49d0f724e6c83c8a7869364aa92107d12e2b44786f0f249c51a72142bc8490820a11a49516a6189186c95e57c8a93f23e49c4354b11524649caf91f124c888a9ee5541a5213121f45a93d4c42aceb31c1126b9310892bc5590d1ee3646389b09b254cf)
(k 9 32 0x25454c4f51b1e447c8318e23e5597f16e39427c7f12611547c938af20e9c88a93b3dc45c8a97924e1568f8b522430c0e4f31ca5055112742c9988b97d20624c5911f1124bc3f89f0f71123e84e8b22bca793114e24449883a725d8a88af22a2dc9d939144544859b604f2ec4b8e51461bc7793f11e1fc578db29e2d4224b708f42c4f9ae2961272849791b2c25e4aaa821e4a489527212a1449f87919b19c778e51162cc2edc70c32bc8585698e21a30cd395d29e48d430c315aa585587321a6b85794b1764f8518bb2361943487321621caa89b13e2bc934c42ec348c32764e4a489559c09b435310d24b49191f29e45c8d9393dc35c48c7b90b1ae40c8fa626781769393b0deca89305135c679392926843889522431c3493b272282938d716633ca493a12a22e4342551b30c9c9611de186818e51121dc4589f19e1e450d4b0519862bc930a121c4bc4a887262584519660a795d30caa92d2669789f49c7b9222ee1fc4b93719b31cad1ae09441856a864e48688f1c4a48488c729222c8699e21a2ecc30b20670c32441d8f74c42c83895a2e2b485592615a24ca48ab0b2a892a15a20989143504248b08d22c609b28c339861265693b0bb21c12469d3127615a858c306731c5c50d2921cc1289117750c8f956308638f211f2b44891208250c23d0d2c64ec9382ac47a6249c10949272504368ef0951e4672bc189504ab0f21648686b2762245787145c124cc91728224c488591122899a6c8cb)))))
(br 160
(br 64
(br 132
(br 141
(k 7 26 0x448448c719eaa82ed213a433c9912129c618b72d623cb895f2fe575552c22645695b28e608b89b215319e90a9219e2dc638910559826c8a48912ec304731127786c89915a428a10ca18e3654515528a3350d0bb10e33c31d45342334449520ef31e5d8d92923349382ecef1b260854aba48c65860a7e176618c18cd27a63aca04ba5e2544bc9e94728cd711e2de4bc7f12221c4993f2be52c24e4c986296186979b20a132d210bb31ce5)
(br 145
(k 9 24 0xa927c3a9630754fc5b9072ba214868678990c72ba2a4a140421a678cd182574bb09b09527456ca10cb224254d918221ace823c956a44283aa624dc4dc32d0d1824c4770752428389fac213a33455152ca8809221634dcb28db2ba41c988c18db4354508094f19e6384aa7e1943a57d15212ac192f19a569b62dc1f88f21a26c3684d98e30c3e83e89d276574ad90d0c71cc618ea09d244cb0e9214549662a46387d02e5641f8912ba14c4786b19630ccf0a91072ec8709d1662ec868612ba30cac85d182a286385393e6c83e8c70c11d4990b70aa668748669832de3a9432b22a44295a27e18eca83f93f0e65ac938a7176b789bafe106a78b7a8a23c15aca93f54c59cc18cd5744fd3307b89b216244448ea30c31a42182838618c136c112908ba2028692aaa8bf8b29662aa5b92f0b360c568cb10e16632d0b2b6242678cd28e16e6d8a11867a82ecae9810e6184b292721c4a85d28e1d428cb70bb48461856a5e13a6d86da761769989f95215a2a4990c3364e5)
(br 152
(k 5 22 0x40501186728b31225f4aa93f13251c5550b1de525272764cc394a91014bc2a4cd12629c67945)
(br 134
(k 5 10 0xbb4b4658cf152544b188333c44907186b2867932284728cd)
(k 9 33 0x2c6254f72664b4b6855aaa65cc12962b2c18b0a7a1047498d25e21cb328e0f75bc254c13165844c86510a574db1421066686d8b735c36c6c9862aa3044a87f0ab27c2c84a9421655249d1b62927a8b731c08a334a792a304bb0ab1952c2132b28cd1766c8608ca2446188536a0bb594428350aa4dca13bc2cc0eaae8a327e32a7495931c3288529e2ec6b9614041330b4229963a441c9e8cb29e224168559ea3165394b30452d7d2ba3ac6381cc4b8cb095245330730a653c4b93e27a7582667a97129e4e9b626c554998612964fc4d97f2fa36cb88eb2cc63ade14e508558c735a174ae87509d2dd51058ccb9ea0e62242ac59a4eaa97128653c6553d13d36cc1163284968608ab32cf7025c5f11e4bc4a94f1d62a6a595d09e3dcc12a228493127276618be96f2fe244650f71864281fc97982668488f713d13a1074dc779270838ea9eaaa0b41f89e95624ea78a989a608c703a87d5544e91209e8ea64d552fa668939372665092f09e96b2b20eece8452555105086307e5647b8ab34226c2685d6549697d0ea244850ca5d83a9072b230c244639ea67a4217b0a12ed3d09e1746587f0bb574979591b64fc48831eb69812ec27c2b93f276638a71b61ae7a85093d14e2dccb08a174be9554842ac90986728558808d71072dc850cb3944c97110e19667880a7e1ca29d3b1652cc29e9394926e4fd2f0bb3042ed2d10131c6695227e25e32c43895394548b32664b4aa8559de3d4ad0a918e19a6089112a68c568639ea35c20cbb16e26458cdb0c71522b4428950c6c189f8db6d458c3996f2fa1ac6d98326e554c9855a7e728728db2aa998638c10c74fc6d9661ca10e2a66594b2ec1d4c71b629c274b30ab2dcae84a99a305210955c432cc192116e5bc8095914e27e568f50f53046c85499a56ca187aa6e59cb895329e9d84e99e196304b2a5a85945)))))
(br 122
(k 9 32 0x3347b89f0d628c4a9952c654cb88e52fa4fca29070890ab9561244e9712462cd17624a8844a8e27a5452d0d222e90827a8b9231514844850713756d8929e4945993f4542dc554519251ae27a5b96d20e27ad49324b42dd2115a1a45908a9324b5b91b50b34553113d153455330e258445427c9e94b19a4c56316135cad9252e224ed693325e2447987ba5626e19149c9f95326e24d212864ecad93119a5949592f5544ad2d2da1564ac9f92f22e27e8a94b12a8382249e8d7484b697118650c22a9092631cd092f1e64b4b094617131c599252a650c758f72da4b49792b5ac55499afa35c7b89730262cb087f4546384c87f2e65acc59832a64ed5529e5b4be9652e22429293114e52c7995b1d624c9692f2565b863a8e1632da31ca993e5c49b93125a5f431d250f716ea5863a8e156358d71652be574989254ad0b5241233953d18e45c2287ba425f429292aca216a8827c5696658c348891e63328b8bea421ee928928f716630c9e9572961acc728e8aab2608cf)
(br 116
(k 8 27 0x20213227d2726459863a021364f95224e518a124a1f44a89090b2ec10b49cc52026d810e9398a2ec55080a4ea2854a3624246c690bb4c44989091729c25e29c808b32069d8d92ac2ec45c9b2b448c63862a424bca395514e5145d9251b21fc4b91b33c31cb712132c6088b88ba7a51c304494d946c40cbb19e132808678bb236304ad13113146c9511b514214c515518a909860c52ac2ac9e86f46c46ccf0c530c2a4991de27a63854a061569283f90b152518a105da664ac858c31822849511b2b442d7d04cd2b46c634ad1de4f454a6224aa2833c549032fe4bcaf92b46ca794527eb284f4928f7152aa89ea568b89596e66845cc3117554a28b1a364cc8592113e2a507)
(br 128
(k 9 32 0x4c89d9232ba1fc53d4514f27617c489992ba95a2e2c231c55ab20732749714f2b2519862a430c9187f1b26c4cc8c717662861a924b4449372662b21562ec918f72b22a44389f0d916613e4fca91564bcaa821cab6642a549145164c511e22427421cb3264264ad45c13a619464dc22c5d84315227461845a7a22eaa89fa8a4b42b4e515628cc749c2b2244872d2224b38db1523dccb11733c5b81d49d0f73125749f9510525641c8590fe5a49b9233145d8cb1128689face5cc4989b29623ca789f16e2cc55a1a1ac6199925a5245195925e4cc9393d112514638ad3ac33c61a6208913621c5096727a0fcae86f2064ecb187f0c54dc58c4bc932a44789f1964fc6da2e33c539511462dc9993135c17f1594fca790e2ca9e8ac9ca28a6585b4c72b42ec9e8c52ac21c4f09535c32c6b08727e1544a8911492eca30d72dd2713b4345153125659c4fcdb42c28c5d85da66314a893f10e2644fcc70639593ad23054a6231ccf1b224635d171591b6364af91712e52cb494930c12345cc52926f4988ad0f7564274c727a13a13ca30c73ac2acd707f18e5149893d30c274b749d15)
(br 108
(k 9 27 0x1ca5183a9761764d8cf14e0ab35c5d89319e3042969393f12a4ac9196330c3bcb0a5a13f24e6192224e18a49d3d2aab689e8bb4bc7b828cb2a0627e638ef33428c3355327e5c44a9732564bc7b9275151b0e54ec4f84bc7792d13624449c509764fc478a312633c6397d28a8d95215611b21c9e98625c30c93b1e24e2289f0b64dc54897831487394489761764582ad250ab30ccd13d33c3942acc331c35d3f0caa7a0d22e98258c10e244ab14e4accb94f0c35152d1633dd1712527608198227cab85d2a6929ae2a46294f1254ac8b8619764cc2ec518e513e2a52d10333c9ba0e27a1e60a13cc971ee1ee4f8938e64ec8188b19e5c4639631768b95514626cb31251221274949b12559c18ab087f28a264b69632e625495a2e1566683f94623c49ca912b35c2cccf0a31666093324653d0b137524d593f0ca1642091b22e21c4788927a2544c8b193f08732e4949e94f564c51421764d84398e938cf14e02f13627e59a4e40c26450a4624e46ca598a61809540ca30fe0ea9386927c278c522e19c8d8a798626c29ca11172ac4f4a91332969f8cf35c4cc9b94b28a264a79232a633c598a318e458584d71562843f8992062a4438bb22e54ca78cf18e2cc91ace18e20661828cc34fc46cbb2c62247782e9491324ec3792327a53c7786ba2e236639520c719e25c618bb5846933515)
(br 204
(k 9 31 0x5543e8f736a5a4bb8eb304ca819aad98235c979513121d64850711b2642cc1f52118e25c6295919a104a288513a7b88715126c33490a1633d2515253cae8d48a912f2ae58c9193320eb28628ea2c6256b28e52aa4bc6796946c33423c9b9ad42c6385ba3619a758730aa1043489d302938d690e0ea4d88b955242594668ad10a2548db2a22e46cca90726422a7a13a524525592fa1d4a2831aa2264a38c519e6183bc95a36654758a91ca564da9454c40893ac4a9270e636c4e87d13d30c224cd1951a448c93a8e2b27286b9322aa999822a4a28cf40c2a44b99a6b49093d36a2ce24c6253d36a6b490b2a41c9992506527a988c313f09ea625f4b999a0a4329512ca27c839321ae4c4710c56442cc54a9e1272258105499a2b461a8a0e2314668448ca4f40a8989322542a8c30d72b5590450ea35c2a4890aa2484c879883564638ad1762cc4e9531ee2c8a78d712722e312908a9334838b1ab2574564a7b8a24e5749eb5a24ec08c0a662e630c5ba62a48ca95915a2b22b4ab0ad2a42b5450ad4c42b4c30ab1862a47d1a4c110e26c758caad28a81315f44847baaa394acb1a2b2ca90730429290b9224a1684cb6a24ad089099a5845682caa218aa2869062a424e8a4aba4892d)
(br 96
(br 164
(k 8 25 0x494348495593ac2ca236168a335c565173029e81561151b092b297d0ba1549099a13d4950316530c2ca8d8772c253c5d903092334448f71d4584a385b8b32064852b29e4ccae96d2163e84848bb8a42d2d035832246ceb5f4ce9593dd2529e28cb68db19a5748185d244484154eb2b64cc8583e87535c4894f41c5cc909072b64ec6192b28e25641cc096d46d5508d90722e53c9d8b6a16908cd27a4a88da620d75bc9086191b08f35c4486921627490ae63342e88f14c4f93f242564bb93b0be62c149a702799a3b84ca621863286b5731a4548892ac1149daa628e6393702eac61aeb291b2be1569391724a31a488c32e21a4aeac2262644d6845cd75bc4e8c318e4854f02746930c27cd739a1deb08a918d564ae9c54f515)
(k 9 33 0x6509ba624f436d1723632a9090b0a9314b6898932c48e505193122e25589514b2826e5548924e5b8751762ac49ac2604d494f624ae9453b25b49e83f832a16b28b083a9122485d8a940c312aab720440ca8a88a875264b69232665745d92b27a9899a19a15223626eb09aec489909932a1f495155604b681323a99a9e80a8654c472832961595c90448ca99a42cd496d242c497d08a4c4728d20651b66686ba423886544e89f27e40c519b908a394a2952224909d627629c93893052194a794525e4ac8388aa3645c4e9a91ca6184ec8390324e3dc9912b42c9184d22e5742a8eb2421a4568e516430ca89331761a4448c52165952d24a0f74944a94f2b651c618e515218a1861641a4713953d13d5944c8928fa11b4f47287d186114a890332a2543aada584a280b53d21618a4ca5a13d0d28d9254c5690c69ad4c496991244146548549ae31cec9a91663dc5b8a712a5744846b86b91740c938c722436c0e2af91735c538b326e48c9d85525a49561053b5a2c818cd74c42b43494502c91e5396130c0fe548c313e5586b92128e22eae9d609322e669452462ec5395125a4f44a8c31155749b9211667989f8988f31649299d2da50ca79a92c22542492d26e45c9095528a48818698a2a45c2c9321320d74f459152584909ca242494495450921f4488992864fc9d88b94e1a45489695d1b6254aaa7a2aa61890a2a51c1d69093b4cc91a0e14f454839251253946393711719a57c2ea7a51496831d150994fd3142d59))
(k 8 38 0xcd039aaa224a796f10b1749f8f71066295d15d2aa41d951272149d8eb26ed48aeb5a33ab4862a1a4b433d7d1556d4216aa8d752419a13d6a42d3149386b8eb4cc3e9692fab69520ba2a8638ea0aa0da62a4a29231459029e6349e95531444b8a5f45092d1ee548550ea494390c521a4cc1a13145d90321a0d4de8b7116aa9ae3ac20e22aba27eb692d1e65f55910b09a05ad4861156174911590ea15448892026cd7196548c719ad493b1d6624b48552b2224488d21590cd33a734b39b5314c88c8aba5f426e6b96e2c6798a7ae24f42b26baaa1765986699e1d663952604314668c71542ec5fcc72aa36c448970bb334c48cf1a42ecac9890aa5c4679ab16631c3ab7a0d242853d592e20279522e8690ea33c79a929f95103e9526249d0d71645249145418a1d54930c22aa492a2fa0b4e5))))))))
(br 132
(k 9 31 0x2cc518953642ccf73044282ac9d394568858c112a6d89e8750b33644a87f27e3bcc3060aea4e45684532a5f45cc9e855b0626ca3840549284404ad14742ce513a0ae51c9e97532e1145499528c53d3f15515532a809d22166d98e0c32922dc9c97527a36ca198e15a778a910a66a4e29c51c8399e1864982e65989d2ce56ca18891367b8e914e4bc3f8eb1461ee12a9f95e1aca389795a30c2248590113629c598af36c27c4796e0cf2bc51a1a15219e8699a28a15a4e9ca0af59c6188309f29e3992d1737050154ca39552f65c4952b21667485d02d2b43dc6c82d0ba5f4508c21862ce5699ab7885885aaa2c8aa8568af3353f01ed6f2da20c9516e4c4a38f715a3344505d2aac089d19949c9c829e4a8ad1d2b7a8a12a12a609b61120ea6c9270b22746506519a2aa51480ae22b67baca12a2de6c8ad0d949c9c8579b61744e8a79467283dc598ea1d2a299e0c22544f89d32a15aa29521ca2a43a8b319a28d0d31d230568c125e3a94b2de29c4a93d2661b22b44192630c334d70d951c4881d4c733c254679521de4284fca951435c9985d10e56c6c9232961360ea28ca9a7a619ca123554335474351b)
(br 116
(k 7 31 0x45c2a480857236919364fc8b95b2ca544448cf1ee0f65782a456a2e5153b10127425c8b31c4988d94222e6d85494649419e8b95629c2364d9012a64dc3497124a514678ab3148386384a820d175249388524641c368af3642bca88ab404254c530c31c254b295515549c152b6a028b99524a5149896616612e93a162dc28a0ea3dc9529251cb1a36256858d6a2e15a31c31c3f88b0da818a924a5142b4af12545c5b8c55c4cd)
(br 108
(br 145
(k 8 25 0x3289d8808ca368808cc87d12236a2a0569423699a122429250c10c2195450b32e23045683a3146789f2565449f92d2764549b9366d433cb3066a364dca99310ba4ac8395e1665085790128c1cca70988ea20e8d857a026183998a0fa206989821034c4608e08c3564650a119a4c4959071712b461a8a4a84f4ad0638af3351b103116598c10832566193907d19a2b29ea2a4942cc6698a11b18229cc30ec454910c12aa4e46185090618e678a70f32cc454ad0568750da3087f2b22bc4485d182229250cd314488ae1881011fcb393b31c3092a12a5989da2a0b426d651464bc1361842f9670ee4f44f52731c9d86395a1cc8390e1662e84d98a18a1f4c89313344c45f4cf244a90af1453dc28cc32740fe3049b95e404ca89125e28c5989b18a12a8390b2362a4e5)
(k 9 27 0x28d1b08b0c746ccd25e3947b8d72020e549ca913e2368194f0cd4c44943e98222a838a38598988b2ab28a93928a2749791b5cc46d3d165644524b293945c35a9891b1941947295a22e454a3a9e18e46c4f8a94ac565070a393f24e674b39b52364dc929072e28a8ad2da4e4c8832a2ebe84c55918228e6688a0af21618647a4e5ac9b93326254ca28911ae262214cf25a4ac3aa021c94d0619662ac9b93920231c31d2518a40c9792d1ae12731c166799392c6618c51ae2fa4a95325a2729b880a8a8b8ab30c5389128a53c4f9371162f2609070c340c2ad0108b11e514c729228c599ca1ae8586b861a628d821c46c73314a9098afa4e44890b18640c638833349586193d29e514858928ef272669030c14c44f89588f1223349c9312e653c4f8972026b88aa0ea385791b09f0ee1b4c111531c46d2521612b304b30c725661830d1524a8185392f1522cc5794f18a4f4e50d740420d075ac5d03ccaf3042bd1b22a3dc4888b21621c5489b0c12cc41c53cb322e4f4a38d71063bc8186b33c394a304a88b2bccd05097d3342482d11511e549451221944e8e52b449cb38692361063e88b14627c3d8f70a313920ccd0b5a4e8088da8e0b321c3da0642c9598e378618538ab15a22a15a988c31221d44299a20660a3622a6293925a08f10a669de262928439662e6ac8a3a9e2b253d0720235c25e5791b1164ac2bcd71ee2846285684b98a668619822028a8578579ae92a2e22e0fa5790129226c5191b2662b4599ca27e3dc518b342c93))
(br 96
(k 9 29 0x9d4f4628a90e527a27aa58b9a7e35cb189ea4e5144f45788b1062cc6385d25c3dcdb091156628c789315e36d2d1de13a61a2e20e4f5370c319a5644986713e20ca78539ae3ac3e89124e54cbe8c740c51d310eb20e4b46d93f2a65247b8c51ea2aca292b4cc2aa9e85aca71564c4a29253343dc9124e1ee5b89e98a39425e5388f16b2249f94d31e4c4458af2665f45b9ae27e2a49d18e0b73dc9993f2562bc5488b1464c4eb0e50a713a57d2b27e2248b8c520649840c8393f25645ca730d1b12b22e16e514e507b93d1ccb31454942cc9d09e96e3dc9182d2624fcb78731ac5483f8a29ee25ca70b32b24dc9112714f244a3045cf73d48388911624c1cd3d0be2a4ab0e50951ca594f51ae45c448a91f44f48b92324a4fc598a336c22c9b854956668c742c13a164f715624c799551161ac3e87984513e3dcaf09f564a582c9861126d8c50ba9e8ef16e36c818890ce31ca28770a224c8b94f2b646c839370b749c46cc305d5542b2798fa2b230c639032ce1f48388926628c8d9064a81f459262284448ab1e627c22a8e0fa0e64a8c316e514458af1b6114559170939de799593341943a92216319a45c618ea19c938af18b20e4894f1172624f84f891156594938ca2a64e89393327e45c4a8b31461563d55515e22e12a5793e2a632837a4a29ea389d92730c1248392511e6b43280924449c3e86d9864eade0cd53c7b88927a45c7aa6e12728e24cab262798b387d07530cc70b720631c98a36a4851c418ee53c5789f2a515)
(k 8 27 0x1b61122747b87f11691815e918a327e9893652ca893909522e28d271275b424e9ba8a28e49d2b16d2625984aab20fe2e8d48ad3ac2552d08b09d36c4183e9465aca589716626c48c5d12a0ea2153128a51caca1a22e14e2cd032ea31cc693d28a568a6a1a72824c9d1d440ca310359436d152920754349794222a988b2a5a0ca96528e72a4693872ab214e1f4a28ba0af28a174499472b254c8a8a340c9692a61875893a2a45c6d85095e186598932ac27e4ac56a4e36c8b95115624eaca161b63dcb19392a24ac22c7b9234c4969272b242c9992f2dc156938eb12e52c9f90315e4bc8b9ae1674342541529890e51c9ca2a564a58919861524889ba2e0a92bca5959186978918d615a30c972160de6b99e2563dc2a45b85587f27e2d654ae69392d12748ca387b9274544b88b92730c2cceb11522e21cc70b709f9ee2acb795929e7591725e27e3acd722a48c3acc3434c5))))))
(br 76
(br 166
(br 132
(k 9 30 0x12f23e4ec488f7202364578b913b2724047a89b20e50c9e8a89011423049fa5e2bc9898630a6788d8c122c1ae30c9d0979de6c93f1ee2445ba4e0ea11213d3054747ca291b13d2dc7287113a5c4285391455448089da6e28e37851d7133c51d310d93dcc70a12a21cc989011b22e46094312220c6b8a719e1bc99a1616a4f43645ca3e42c51a8e3945b9892721c4b886f13a27a2dd5105d3dc8094531c146939de11f31c53a6223e9989999e27a6b93e12716aa4893a161c4619532863dcb888f9de28e9f93b1224bd2d11f2162165b90127230c5388fafa3dc6798f25e244b308f85793e364a58a71224ccc11492cc668d708a59c614939de1829692f2e24e438848aa2404428f528a3955906194b1d618c52d3f1664cc7b94f1568f8af11625e678cd21635c930d70a8a36a39392b22cc5a8b72763dc808c74342923dc9894327a4ccaa8510b793a6b861272435271221c4618cd1ca2844795328a5c4a889314e404db0a898e2cc9b95525a3644a84aa022844bcc10c72b650c13e398b34fcac9475141667ba621b23dc7a96d202c08679311b2554c18b72b24048524e0755c47b8b528a25412a285011cc254c311229c5c49d0c36145ed2710a2029c9b62ea5646d9332aa11280885972364e501666c92ab789d0c22145389799e21c2bcdb28e10a518c996a0c713c9791b2dc5c9274344c436ca994f27eb890711246cc288533523)
(br 141
(k 6 19 0xa7206989491ae1bc458c112731c95850a2e186545470912141d4cd131256a28e506f28e554428e52a248d3d36447cb512b2dc5ccb9)
(br 128
(k 8 25 0x28c9718e5995327e29c274639ca1ca488558ca1caa788b13e0ab3644e92345c29cdb0b8a6252425e8fa5613ec2863a9e28e9d959304448a7a7a0a4a726194f2565786193613a5bc95316194488732ca29c4e84d88f0ea9e97109d395232920fa4c53718930a214488e525e4e47489b4b44c5531565150309c8559372b231cb889524659a3e2068b88f98227c45c9b29e628b789712a5b82547594f0b340c358579b62449d8a7986919451ee52c30c62a2e1d6a384c55127e518758c32ac55c4c442a465b94914f1465644acc716e51c98a7215e1869586f28e4c43c94f1463dc5b95727e48d2f43447d0b09184c50d0ba1dca594f254429b221c489530ca23c5594512e51c96863a3e42ccf13d2964346190b12e51c519332622dcd7)
(k 9 30 0x498b21ee63a7212e7794b0ba304b916e28c6d86d92b4cc4a86382c98a3d4998a30c52cc6093f1b6a280453dd392ce304599726b4a58b726628c6d8954ec4ad470be9ee3ac5793f4bc4e433d174344cd3d0cc8f74acb989b1ae2728696518a5c497aa20c347c869512b651c998a33944c43dd0d49c062922434a89a54e49f89c9de26c1c8c12f25c8771ea5144a8e51124f55916719a4bc49cc121a4f54905952b31e2dca38ef0b526c448f52e43c8a330a4bc2289592a262ac9511b63952d07b8e2b48728d719e838578a72e68189e8a10c505098a1c53926e2926089ca8a6044f43a8a118a7288545c18e3aa621863349f93325e29c728af2a623c559692922b2968d72e24a89b8c151c4ec9888942c5c4638e512a5149994724e4c4858c11314b52b0988a99864e45392d15e91aa22163149e93924e8f88b95313a42c9b8e511e8382a220cc316653d231424c44b9692922ac9c92709b2442bc791474ac31d4b12b3dc30c0e5271426282acc51224fc579652aa4ac314e54bc256489312922244f895a2e5386193122e6b8308555231c49c99e869b22b20c540c2d50b15ea89171721724892702d4598b748c558b95c46792d35a47d310cf18a47c5b8c719a4ec979472e240c9e90752422e8f8d914e42ca113114e27c448511ee33cb88a123e31485917254e9))))
(br 128
(br 138
(k 8 21 0xc32625a9230b523ca885398a9d8365314e444898a7a59c4353f0a318a5b8b7a3e2b407f30c8f27a28c4596727e2bcc104491e2acdb04d9b264cc1594af15a5d4ab94748c4f5512065f49c84da621868f8579ee27e628eb31c2d664d6f27e5ecb19752ae52cbe9491034c40e29d9172ac628eb62c4fc29d0d27251c7b94b12e524488ab0ab0af434568c714f4fc79a62314cf292599869393f2ae1b29e8a314e2dc49cc71d626ca393915a33cb38db206a289d91f21a27cbb94f1563dcb3891a8e26279891a2e3144c53f28aa986089d95e4e4409530b73ad33)
(k 9 35 0x1661745198650cb193f29e254ca89ca8e554ab8913321e47b9652ea22c4485a90d19e4e4488ab92730a5ec9c87930c30d670ab96729e81aa63dc9f853c6790d1228190a2727289393927c364ca88d2caa88869463ac53a4636c254d715308931c8693d2e259c5994b1b629c428cf4242ea618e513658c5993b04793631d0912f614448849ae17c9e93726222d490c31a54e4bc93b15658c429672a64dca893d1262a29896e3cc10e93893a7a24c31c9f0952ac4b96729e36c4893b14e28c5b8d742c04aa4e30c5397f2764bc479652ce5d503061a7aa88caaae5ec9fa4652c5586389fa7a50cc997d2764bc478ab08a52cb89671b68495302d394c109e97335a2ac7296730a52c4b93f29260a6624e2166393126652c6d95a18604396a644d697b1469c8591022548594b2e254cc709533c212639a95251f0c710d25e5244f85f2fa3dc458f327e2dc85a4e4f4428db1ae4cc2de8f982a281392dc2d4c710a3644890b039a5e1491cd3b2cc2ae59a8a0862767289721622cab24686a4e54c48c9d94928e9b85aaaa544608a705947c9998a10316755ca49930fe52ca195b2fa6194f2ea3dc9f82e9550359862ac57a7a0722f86911627a378a798a18e4d8278c320527056986a984f846966608302a798e50cc988d2fa59c5398b27618e64cbe97518a5556f48c50c628fa0b248827a9396a6b8514c727e18a8194b07f1ac408914dc16a3646ba5e3149199e039102174c32ca2725588512a20c4f8b30f222cb18f72ae4fc364c70c5514448db0b533c16a9389f15e22c499ae15e5389f8c74dc2555513648d0d07947d17))
(br 108
(k 9 31 0x938c32124dc9285993e29c998849ee0c34254714615640c859332463bc8b99a22e548969093525f45548f9811de52c4b50d2862a4a7907059906618e205aa48c519a40c41d3d0c54e47980ad2bc6689fa7254c81979106638f31025b44790d2162ac628e230ca4a2a0ef2bc8492d23e315330b32124352f11f21a23e4f430d2d7142ac8d35a5d431cad14f27d175c41094f4ab15241c9992f3524345392d39442454830d2d5c4d728a4949c879644458429ca194515150c522ad892d35a68453c5d127604454cf11f25a48c168cf26622c2eaa62343948695e1453948a90d1de22c3b947136204b882d0de27c8f0c8986848618c535c1dc5788d0ca518454c50514348f88d11e54862a6e05d02a24ac09863dc5195622a5686293926e23ca482d11a2b452462a2a6692205699a2bd252c6394408911ae30cb88a392333c51d3b29e2460e261a5a21a778a1a7e24a99884a3e4e49e84f8e541c25a3dca993f27a4cc8f8d74ecc51e61663952f1451234349b8cd1065fca194f28e27c4795326635c55a06a8848c454cd2a41e9532664dc2c6454c70f25444593f26e54d0324a12623cab06733c4549125e1270912cd1524a5443c92d12648c1f48689128c4189530c48c8a93729c31d0b0c72464f89b9e60cd31cad09f16f13e3ccb193327e2ac9e89b15a0fa638ef12649d152bc454568b30b330c93a3e103434939ae9886181944aa124186914924481885af222a8b8849475c42459102cd1f0de53c3f88b0e648c99a2a4b4779e620645ce520e12d45c228c52aa494a38951e63bc8a89ea0641c9b94e1064486289527c31c48a6222e41cd7032a2e27a18e449ca27c9989e9152a21aca188914e918939562de9b845c7341c479550e524425a13c7324e6b8a9a6225e848978f724e4248a9550f235d252bcc1)
(k 9 32 0x24c2ad3f09fa166d82aca740c3d53718e23e5c9a104fd0b36c6392314e4dc5c83053f3ccbe92f060a4681af211e49c819de22a2444a87f1ae29c9b88224a86a6241c6451712331410d23eb898a42cbc9952ea514928391ea1b47105c44d21a45c928c530a41c7a9450da394609722884fc2d50b1ea60885a4a4b4568d724e0fe7788a95214e79853a064bc3052319e684869021eec096511215342c869032c64e448d852ea59497886a0e1ad304be9652f6614b896747c42c9527a35c20e5c97112a6552d1312b43dce5107314a2aa22a642c6d88d2be0ca488772762bc938ef27e8a8b93041c8d713b30c454c711553c9b8cf11547c9690325e5f4d089b21aa48031d0b49451d1f2aa9eb0213d555b10892ca52cb78a48ba5b5a11c95f447d8d27e26e47d330a4a7a35c6d8ad0c33949f95610b28e63a5a1336055316548c8109a4e4a299108307ba3e2543f98e24c9987a9525145552513b2cc216929b623e14e419de04a98e8f8af1663dd530a948cb881942527a6544697d08a15e2688f883224524f56342d4d73044f49393f24633cc68893222cc728ad2729790d16305a8b22245bcad2e292863b225d41973349eb2a35c4a9752c6634c89651c4b68b296d0745ad1b4714e4be840a8a272868a75442aa5244d28a35c938e510a4949142419e0812a509206638a716e36c2d4c50a72124183892e19e988a3125091a8e20c7790315528e47c518a38a91469198e8a92f0a4a4a8490b22e66827ac0889205270cf15a57885892a2e41c545312e409f99a10493a2a6392d24a524978db12e2ac8b8b30e61c45c86b20e24c818af14e1066289393b25e40c8b96a28cc30ab1152a66189d9230fe4cc4551f25e2bccf1514944cc92af236c25c6698a2629b85484d99a2b5450cd1868388b8c54b449440c6293f1dea884d2e433d09244e9))))
(br 102
(k 8 36 0x31c478c12363ccaca421b21123484114e5e595046cab92f29e2368193f5c49388db7247cd9082144ac9170d22245652120e624bc890917216624a49792b25c4989d2aa87919529242c608a89d2664249421895242561485d11631c79a36574d90a123c5b8ab0821248591f26e142289792b212a3c98924e988db1313048baea1b2488304951943a4451852145548b8891429c84e4e9182545651ea12b09540c7797911b49c42d1f122624c29b2594a893f0d25646d90715d45d450959612e619490a62544a39592ca3d474829cd94e48383da165c848c5d8908ea4ed55142574182858ab26e544ba91b2e224631d312544c46511f3bc254909714bc31d47121114242aaa920c123e2854918b5c5651714e45448511b23e7a84c52f35d09)
(br 96
(k 8 26 0xca92a6c81ca48c5b8af2065452f2f228d1b27a16e7b86c9492466e49e9894046d9754c45251704aa022928bab2236524890ef2e43644887b9724044493f22e61472a16123404e91490c30d21dca994b0e628d554048f86513e2627b91e2444ec8095629e5acbe9a12ee58cb08b78ab5643a91f07252c4cc892a272858cf731c1d49d10327a938349d62928d88d9721ca85a4218e0f72eaa98a28a113e584a79b627523063a8a5cd0b15359c5653f1473bc8d816e8089d0c70b63a9a9554d290b0244aab1a1045093314f1ccd295d17654c978eabaa422aa4485549528e1ae8591b4f4099ae66a521262ba9a12e25848da9212a5d44853d2f64fc2284f5750a2a496149d090891953d2026b4cc997424b0957072d0937322554e898124623e1d4b0820a366045c8b31494046d8795c47490325645cc29892a239565)
(k 9 30 0xc72bc9392104d8e5364c30cf2cc15e849d224630c6910918e364348ee0d91c48f0651ca4482066c92b0921a4c31562247587b29c29cd70670ea4bcb28a89ae404798eb28a30cbb0c30e2428aa8e92dc3accb11b1e624c4f9072564e451404672a125d890895069514989790db2c22728389b0d209e244774247a98610930c30c80a7242c518b72cc28c2ed4727e4ec8d90322e1215249191742c2ed390bb3d442459d2347c42d2b31c4057104e98e1c83594b13110d2924052f27214ea5814c4aa1a3cc8091f2725198610ab284a94b4ec1cc5193b2162ac459362366b81a12eca8a8e978d727e27c4aa1210329c8717510d4bcb090913e6149c91710e4fcb282f13649c778a32bc1dca393910a60c9389b21209e5194b31c1dc43447d0924651c798852ec4d86b14e244439ca2ea654289652e29e9b20af05128d092564843e8090d223c9e83910e404538d71ea1ec1d4b7082174404db2242545c44a98e7484a93910d49c758e911235ccb284ac890a1a638ef2b64cca3859a1647c8d89098635c8389f2f25c4b28b88236b89a5434ea99936a6a4a785d35a6547136427243842a5e484a111218e46c6518d58410d62485047c45236a28c713a2245098124e388a88ca654908554242720248d24285f2744bc3926614d2116e5944493b1ae1446caaa0d90a62a84848513a42c86867a8a598d72440baaaa920d25641c89f0a2544508713a42467b91b23e4ac3bd2f171554749492b24842b246c4d03948497961634435510ca98852caca1a4248f89710e4bcd092713a18e909490c4a62c697909f22431a2a9de24621c7b8712f2224a892146c838909d2574b2aea2461c4509072364ac8b8593d4b9)))))))))))))

set_option maxHeartbeats 0 in
theorem closed1 : ClosedState 0 238 (0x2060004088000000000000000000000000, 0x4920ba000000000000000000000000000) :=
(br 135
(br 102
(k 7 25 0xac9251ea58d352ba514a693d173264aa9252d2564549450fa2053513f2945a8b714e2342149297298840a2e1434d49e9e21e25847a97128a4f4a6aa609b564c91314043250906c8888624a87d10a2e4848c911a0fc3ba3e27a4949a8d9166404789861b24c4408b71e22148894515f424bb)
(br 123
(k 7 18 0x14b2764fc5293727a6643da52bb9291492e4969a30ce354c189694a2dd3109b26a688599920b94b4365251aa454f51311521526c8c60a52524ec9b09b45c5bac60532625c83f16e4ec3387b34c0b9525295141a29694926213e9d925326574af8bb30626cb996312d4fd09)
(k 9 27 0x16b5141e8f64fc3383c4f530617cc99530ee528698d223e4b4c306758c4d8364b910a4444a4529652ea5349aa762922529da8a27e618f52aa09fa6a6c9111114ed3104fade54d2d0428972942cc3d88d16a7a97128a2dc5483d97212e61a3e1112e406ca6e299652e25143daa65448884c9a69682b4b30e69d894a2a2a634d2517b1a62dd310969664c583096a7e57c2f9252d6454c18b719c34ca9ac615a27c4b9af0be4b49298604c4d9294b315a264b189713e2ec5c96b0c38a661a3e43ab210e574688a92e23545a9350ba65ca28b297145c1a4ac9511e232488ace0534d498a4aa184d8ac830d3f50cbb93b01758c27c3f12e358670c90cea2852b5656c0d6b18f62ec5b8549661ea136538d118a2e45d8992a62dc1f8339661ec8b0b8a522ec9b925262264a18ad16e2cd510550b930c26d511322785d88b1362dc3d93a2222e4b395526e07c368949661f48f8d510e16a4a4c312919c528a296e2e2a183494545c514f514556c7952c2921668a9360a627e222b9888a8658c9b0a51529684c8ee34531052952404688fa25a8b84ec7347c10a598ad1a2a988bb060ee4c4871a623e1b29f8989a21b24453506c9323454322e2ea9686c9434ecc311f14358caface1014a4988548a52e2194ba9e24d43ba8a15a2745a87882ecd9564a52a22a26a86aa5a5145a51529a7a92a25247c949932025982d4734249685692e136548f61ea538515011ea528298b65ec4247ab8614e4584a97618c98898b4e68c25a4d43b88b0d247ca583c4953d4254e3a6223ed38848c610cad86b0a63d917176295730425291ec8f90125a22c5293f262b189a986186186989451ea4549287725a34e8f89fa2e12a9d95b19c264809a615d2e288888a022629a8c922e4954308896656c7a8c909aaa652c9d95b344424d310940434d631153c452d312dd3d)))
(br 128
(br 139
(k 7 30 0x9b94332e4fc1a83f09a5842d84f16ea291f2aa574b69530d214a908d306996b1761a6a586cac6152ae8b74d46689aa428984d4891f452d8113514a8682cca510a4855714126cb98a5a922c6584328d116a2b44d8cd30c22642a7a2920854f44fd59322a29612e634d29)
(k 9 35 0x2b24b44082653f52c9e8d32b65445495d13515952c1d4a094b124b6a5a59c338b68c21a64b8989529f8a58be12d34d6b2fa64c25cb705b4731b21f4ab28252cac8c5326a1896aa21354b4bb2ba8982ba554a08a94fd311315346a8c92141d44d52d29a3546497d16e5749eaa614b2aa54c2c8c52de56d2d2c22a4a697d1aa324ae93d2b236445b0227e9489aa4214d4b44fd291a2544ae9214242a235214acc87d0c550447a7e332598bb09e8989fa7a2a258ca997b2b659d591436bc4c58324229cb68b38a94244fc96ad6222c08b748c2262269f94d2e24c48493d29654d2d51409b2da9f8672d62a614ab396d2d64d4a69514b44d5af18760c575410ab13c27cd316e27e5bca59532b659829465192574a098b2ed1313d4a425a4ca12b282824294a21a88abe5cc193484a0a12ab89f89ba82102a88a0ac62d45388915256caa9213025dc4856d0a54344453d21222227e528a9324324772965142a66ca625cccd02da9e8890ca534c497528252d3f12e5846c983294889731a654cab921212a48c306cca5262484c9937156664a8866a7e71cc58e668c13255ac660c322264d395d0560fca88892ac4f88f12ea98528c60a2aa65b4889211524c4c1889294b18d10d643898a462422a4648991a22244b854c59b329a8b68c627e4c4aa94d2965b51114d4b41cc2b2ad95526e54cb985f5fcab1552965349a8a68e64fd631350952adaf16d35e61c58c44b323580d554d7f2eca596d0994c43b9451662781b56311ec1a261669482b23c84cac62aa2a2514aeac6484432269a8408aa57c4d549296149514c0a5a19a0ad2055d12e52496a6226a26a569a2618918398acb3e21c6293725232431a8a14a988d122c11323c3186b52cae84c94e6044285692e3c46c84a9662244585f0b31f452c6718a2dcd30f60b50770b74a56721c648a992d35214aa6a2627e9084c8aeab2a48564b5192569730d54c4688cd4251f))
(br 100
(k 9 23 0x28a8f8d121a4549a8f7564ab82052924a4d5492e4218908d21dc26c949b244454c4fc5c9661ec5b890aae5542945993745cc197312941c4d45252150c2ac908b926e7b84585ca4292852a3e9d82749b9632e25d4aa90d0b655c8893524a5c8a602acf729459892a0e2a29b84d06910d3b11716c8891f0a618c9fa7a12923e444b948c4fc1cd3b26e1ee6c890a3e1a24853d14523e48c268d94a41668f9232de8889ea4a8481eea0959117344a9a6a5bc47d5d17621426c4f11f4ec2e8a5aa22829b826c26c7352c298f707927c5c4bb13f2943dc4316e22e5587b96614e2ac29d3f4f52913727a8481fcb34444f45c4ad035a52a58a71668a82525c8b713e2ac6b0aa10ca1971166425253d426e4ed0909e8d91125055114a4ec549a132241d25125125205171914fc3d4838b95c45050d026d713642d99114158c2ac469ea47c28a4d8b354445d771254ec365154d41169187f0e64544d90d29650c9d82daa8a469b94126a8889b98b27a494af90d29641c7bac21592cc55d3b0a519c849110af8c6b18b70f623e29888a862229188fa0e9099a11e234222429170ac3c850c569360ac298671044e86f11202b222ba96e1ea5d87a93e2ced089f8ae13a8f85b89f11e3684d4d90b348c689092e62e4888688a547c4dc530672dc4f85b2645444ed211ac30e8f8b1a829286c9152125cc3786b1122744f92122e3d4f70429411661dd451a24f4a890922210a3dd152421114857f0fa4945fd1f0a2a3e3dcb72ad13)
(br 93
(k 9 29 0x2522222cc4b89d14a224899672424a54d1315246654516764c48525084abe2dc54a7a07358c2314d252554b392d1315ec9ea460776bc528b752c52ca49452a24f4294d513a15a5c86ca222dc919095b454448c0e4908b928acc8b758ceb8a9890b3230c5cb6e69c54d6712d0ac19d872aa52411a6a0a5364478ad0f53449189d2925b44d54529626ab297115210e2b4b91354842e4a2875494564344b91ea52c9ea5a292274a89aa19a5251155c0cd17b5fc530662cc5c829aaaa996710e14a4388d27ae388913a1bc0181712e27c4d9410e62dcc5ad609290e8493117273c7a83337613c3989b18c5fc8f08f52c4a4bf8b3a5a52c3359b28a57ca48478e6a184b450d2925492ade2a226c47cb70e6918b786c91125aa19b7316424b395311152c27d7b28214b2f62d4d11092a44b96e26a4448491e898102929113342cd2d2aa23e494889ea141294669355149e94b55d371350d9334428d524a2d45688f09528223c9b0ad4a4334a5863166494568e219ab8866986274234b92c21164b466a420b91ea9a9a21869e86c9521252966c94529a47c5c8d511f4851345c08ba867a8b5254c18ad13a334918689862b29084a49509e2143f88f16e2d48689d242334928ad58c4a44b494ab23d49b9452e422e4dd4129618c61915172434929b20ce54a0e292292252969721dc9a86a94144c5254519a0694a45294126a4c4f504b5132eaa995d2c657ca4925424102948ad27a5045485b2264d49695d19a8b8a28848b94b52303aa5a42498a422b258c9192155cf7)
(br 86
(br 184
(k 8 29 0x988d912e20475564a0839332624bc86d18641c209812422965c8a91592a25045c99a9a94511f2ee494b194b22a104408c32ae4fc52cb922e41c545210ee2a4a091a1b23489a8a0a6216d2629f91f2ce57cab9513648389aa2e3329e8b924a4c85c86ca82b28282689321a29a96124225c928751722b298a5a14b564a892508241ca09ea2be2824ca1211f0f65c94310e2cc2e49b0814fca082ba6c8ae9883dc6c9153d45986f0f259491abe07b50c9f95f2b647c9927a1366dd2111f0f248434cf74243d44d4b9242838908f545c14e9f94b3322542e4d32de41c8b92527a504ae91530d290ac97d26a48d3f2ba42447cd12c210947d551594c44c5770bf932968918688e6a18ac8d94542b2329155bc59c9e8b357c3169fa42332454538b906a6688f92d55d11)
(br 198
(k 8 25 0x2a49910a47c26452a2a44c9296d252a085130214a4a4928a930255459094959294aaaba4242a5611251c4d930a1310b24caa20f72b24c8cd2041d452ace19a44c9e91f1028b84253b48447cc3052ab27a84b43d57d32a949132ea11a8a9251b222a10294a6256caa9722a2186564669133325c85ba82b288b9132424245c859d5930cd105912319a4c8c289919a44d3f0994c421c4daba27e4f51f04e27e2be139a219b2269f86b12e2dc6692d14c344ae95623e2be9b93113144c688cd0f65c89f8a548511)
(br 191
(k 9 28 0xac86d13122a9a8d30c887f11e5e4309322da529a90b22344689913a1fc9f89f286495350624549681e4a0a263344f8872542ca622822ad6102994a18435a522e44d48a8c5a7e2625c8612de6141855d01559c5455720e4d826c59a6a1672269a93234c7136412a529410f23348a9810da252b387122e5845b96530a3486c84d5810fe50c5596d0d24c88d09ba62a0889a5a2828b89a972214d11291ee62c8993111a0b64c95711f25a55caf92520e214ae91730c4a4a51665044a8cd1a62ac810378a094a6c912052936274b913b234448510d21d4989890b947c558cd2829081b28989626a3986f2fa18c3583910a2dcb09211720b34ec989132048f8cd11a548b18f723e55caa9832ea2a226e92ab225a5051313f484688a0a62184264cd4242d6b38c315526ea59611cd2144a5092826846649494150cc5884a423d452c44d3f4ec5b46119a2524d4aca2a1614fd3109ba5aab859d3f2ca5b4b19832420ceab8c0ab22aaa593147c564cc8b51ea5ecc89612aa5b4539832e6594bb94118b454cd9852de4a4b19212ae50d5d13757d11)
(k 8 23 0x13528250c2829f8c314e9197310a3d42de62d3f16b0f6b3891aba8883352355cba81189ba4655c8d13f57c23488a2a212365251092829084d4d909fa6a988d12ae334a288895d424344549594851f088ab22a4668f52762a26c9152a6495650751ea7b84d52145c3446ca0e2ce55caa97b27a54c90839a12514265311835745749a8b70ce44c969093444b420913214574439932965ac889233643644c9560c329c359211b22244399a0e65486c8d94b4949322e42864c9a2584ae95710a33426a24a6227a55cae91362c26a98aea1862b2594ae955444448d947c5d5211110b94844a52357c11e6c87f14e2e4d309193262c428a7276484265292a53f0a50811b44d896972082908909a22f64b49919a8b8a89312864ec50d291022529e84d4529b21cd250d91291eca915945c4ed210a51314a4b9135594564d13dc3dc54490a524f4668a541d63))))
(br 79
(br 184
(k 8 26 0x9fa26156969490f22d44792114e52c3456725221c14cb92e64f425a4ed291354c4a08ab2420ba6885c91a1d44a84c98a172888a194e4d82e48b17f44d1f05304c9728f8f616a6989f8b5094a7e5c8a724226cc30b09732e4ae94522a494558a92ca3dc424c32824a49eabe0d14b49093d24a2429d868a3e186a287113544ca0a2e15222e5c91f2521d4628b512a78854cb1965159514b918a1f452cf108d5343a9410f12645a89514b345071352221af3dc8491f1a61ec5588f4a49e86892a12a3e9411352743a8a73d41e452c8d22a1f4948531172547b85c9362528384a8ea5042549909b2a4d9)
(k 9 28 0x1864843389d21244498967286504a88b505490e1212a51312109b22a8997219c4c489a8629c23c5a89915229c7912122609a7e09b9362db0e2268f95f15341c15836830c8993126c30cd14fcc18c2a3e14aa98c2abe5cc4490752c3d48988487a972398c514a41cf7113068a7e44dc933a61cb995f22ebd8888a584c9311cd5923e0e27a95d10a1ee13243a2a0d61a53b02990e2645296a5043c4a70994248b0c316a4a8158849211e23647b840a624d43444d9612be8897320e0ba7a8a71cc64cb798730c17c61af622cab13b0f129c4e8b518616a5cc4a932364d31090b530c908c51123c4a287a97207373ca705361cb387a97311225468afe2fe34ca58ce1871eccbad61fca194a224538f514336430c670875742e4c527a27a8485c9323326889d0672543648504a9864c49686b24222c5293b1723d4444d12d53f04799d2945a899282514918955bc186bf95328648c989090b55741f4850673d43d95627e2644089f87b54c468a52861369195212a13647c4394524a4d4c095128234c4794b1524c85494a3d4368b944c424788848ce4f43d8339a248c44ca913c3c43289a8a0a523654b09934430d210631ec5587a8d9254224d309924229890a268b81521eca8881132ac8f516a3145c91728225aa59e21866c87892a34424a5ca428385c9513024249195312a52c4e9351a2484ae84d9522149d8848f63141ecb522634cf758c2e45589929a172132558619171134dca1a6a41c4f11623c3d45c88512a4ec348631ec3c45494e5b48a8c50a70a93c4689250993649aa821724ec918c328a11a849511161ec928950b929cb691518a2e86884a9b2314750b91a2424b508494e296618873265ac4f47b0a65bc4fd212465b49b890a2a26ea189fa268885a8c534d55))
(k 7 29 0x30d152ae52c9287d0953448f88aa261ac2829a99a2aeb98871353dcb084d8d1234839b2095364f10b22b2348890d12dc30cd50b34846287896a2964fc2cd132ae2d49095f4440d2668b529c132558b711e16a4b8a099a30c5984794e364b086c91a2266a85393a3dc1ccd12ba8486c9091e24b45388909d47cf5)))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro c hr hb p hm hl hrt hp hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  subst hm
  have centre : ∀ q ∈ ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] : List (ℕ × Bool)), c q.1 = q.2 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hrt, (hp 0 (by decide)).1, (hp 0 (by decide)).2, (hp 1 (by decide)).1, (hp 1 (by decide)).2, (hp 2 (by decide)).1, (hp 2 (by decide)).2]
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, true)]) closed0 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm
  · refine use ([(113, false), (124, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true)] ++ [(115, false), (121, false), (109, false), (130, false), (133, true), (103, true), (99, true)]) closed1 (by decide +kernel) (by decide +kernel) hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with hm | hm
    · exact centre q hm
    · exact hq q hm

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2.result
